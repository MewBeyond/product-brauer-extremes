import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`ProductBr).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "ProductBr").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("ProductBr." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    if modules.contains mod then throw <| IO.userError s!"repeated module {mod}"
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo a =>
        unless a.safety == .safe do throw <| IO.userError s!"unexpected safety flag {c.name}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 251 do throw <| IO.userError "module count mismatch"
  for key in [`ProductBr.rate_zero, `ProductBr.rate_one, `ProductBr.log_plain,
      `ProductBr.log_cubic, `ProductBr.entropy_cubic, `ProductBr.rate_deriv,
      `ProductBr.bit_yes, `ProductBr.bit_no, `ProductBr.bit_nn,
      `ProductBr.bit_le, `ProductBr.bit_sq, `ProductBr.bit_mono,
      `ProductBr.bit_not, `ProductBr.bit_and, `ProductBr.bit_or_le,
      `ProductBr.bit_prod, `ProductBr.bit_union, `ProductBr.sum_bit,
      `ProductBr.Law.ext, `ProductBr.Law.atom_le, `ProductBr.Law.cong,
      `ProductBr.Law.mono, `ProductBr.Law.const, `ProductBr.Law.nonneg,
      `ProductBr.Law.upper, `ProductBr.Law.lower, `ProductBr.Law.add,
      `ProductBr.Law.sub, `ProductBr.Law.mul, `ProductBr.Law.mulR,
      `ProductBr.Law.sum, `ProductBr.Law.abs_le, `ProductBr.Law.pr_nn,
      `ProductBr.Law.pr_le, `ProductBr.Law.pr_mono, `ProductBr.Law.pr_cong,
      `ProductBr.Law.pr_not, `ProductBr.Law.union, `ProductBr.Law.pr_atom,
      `ProductBr.squeeze_zero, `ProductBr.squeeze_one, `ProductBr.log_div_self,
      `ProductBr.log_ratio_one, `ProductBr.ratio_zero_of_log, `ProductBr.ratio_chain,
      `ProductBr.near_one, `ProductBr.negligible, `ProductBr.round_up,
      `ProductBr.Normal.constant_pos, `ProductBr.Normal.phi_pos, `ProductBr.Normal.bar_zero,
      `ProductBr.Normal.phi_deriv, `ProductBr.Normal.bar_deriv, `ProductBr.Normal.bar_limit,
      `ProductBr.Normal.phi_limit, `ProductBr.Normal.down, `ProductBr.count_numbers,
      `ProductBr.PrimeList.two, `ProductBr.PrimeList.pos, `ProductBr.PrimeList.cost_pos,
      `ProductBr.PrimeList.level_pos, `ProductBr.PrimeList.factors, `ProductBr.PrimeList.injective,
      `ProductBr.PrimeList.scale_eq, `ProductBr.PrimeList.count, `ProductBr.PrimeList.count_supports,
      `ProductBr.Form.subst_matrix, `ProductBr.Form.const_matrix, `ProductBr.Form.product_matrix,
      `ProductBr.Form.product_det, `ProductBr.Sylvester.entry, `ProductBr.Sylvester.sylvester_table] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Surface.cross_map, `ProductBr.Surface.cross_zero, `ProductBr.Surface.four_factors,
      `ProductBr.Surface.paired, `ProductBr.Surface.order, `ProductBr.Surface.bound,
      `ProductBr.Surface.order_bound, `ProductBr.alt_succ, `ProductBr.alt_closed,
      `ProductBr.alt_none, `ProductBr.bon_even, `ProductBr.bon_odd,
      `ProductBr.bon_gap, `ProductBr.bon_loss, `ProductBr.active_choose,
      `ProductBr.actives_zero, `ProductBr.continuous_rate, `ProductBr.rate_slope,
      `ProductBr.rising, `ProductBr.falling, `ProductBr.upper_root,
      `ProductBr.lower_root, `ProductBr.Rate.congr, `ProductBr.Rate.power,
      `ProductBr.Rate.const, `ProductBr.Rate.exponential, `ProductBr.Rate.mul,
      `ProductBr.Rate.div, `ProductBr.Rate.pow, `ProductBr.Rate.root,
      `ProductBr.Rate.log_huge, `ProductBr.Rate.huge, `ProductBr.Rate.small,
      `ProductBr.Rate.less, `ProductBr.Rate.expand, `ProductBr.Normal.below_limit,
      `ProductBr.Normal.mills_upper, `ProductBr.Normal.mills_lower, `ProductBr.Normal.positive,
      `ProductBr.Poi.zero, `ProductBr.Poi.one, `ProductBr.Poi.nn,
      `ProductBr.Poi.pos, `ProductBr.Poi.series, `ProductBr.Poi.total,
      `ProductBr.Poi.mgf, `ProductBr.Poi.restricted, `ProductBr.Poi.pr_nn,
      `ProductBr.Poi.pr_le, `ProductBr.Poi.mono, `ProductBr.Poi.comp,
      `ProductBr.Poi.atom, `ProductBr.Poi.sum_le, `ProductBr.Poi.union,
      `ProductBr.log_factorization, `ProductBr.div_factorial, `ProductBr.floor_factorial,
      `ProductBr.prime_log_sum, `ProductBr.PrimeList.weighted, `ProductBr.PrimeList.block_rate,
      `ProductBr.Law.map_E, `ProductBr.Law.map_pr, `ProductBr.Law.map_ext,
      `ProductBr.Law.map_id, `ProductBr.Law.map_map, `ProductBr.Law.pair_E,
      `ProductBr.Law.swap, `ProductBr.Law.pair_mul, `ProductBr.Law.uniform_pr,
      `ProductBr.Law.family_E, `ProductBr.Law.family_pr, `ProductBr.Law.family_map] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Quadratic.unique_bit, `ProductBr.Quadratic.horizontal, `ProductBr.Quadratic.total,
      `ProductBr.Quadratic.bc_one, `ProductBr.Quadratic.bc, `ProductBr.Quadratic.matrices,
      `ProductBr.Quadratic.all_matrices, `ProductBr.Sylvester.stair_det, `ProductBr.Sylvester.col_zero,
      `ProductBr.Sylvester.col_next, `ProductBr.Sylvester.row_next, `ProductBr.high_spec,
      `ProductBr.low_spec, `ProductBr.low_zero, `ProductBr.high_unique,
      `ProductBr.low_unique, `ProductBr.low_bounds, `ProductBr.below_low,
      `ProductBr.above_low, `ProductBr.Poi.push_E, `ProductBr.Poi.push_pr,
      `ProductBr.Poi.weight, `ProductBr.Poi.cap_mgf, `ProductBr.Law.family_sub,
      `ProductBr.Law.family_eval, `ProductBr.Law.family_swap, `ProductBr.Law.separate,
      `ProductBr.Law.separate_prod, `ProductBr.Sylvester.value_det, `ProductBr.Sylvester.value_eval,
      `ProductBr.Sylvester.value_next, `ProductBr.Sylvester.expand, `ProductBr.Law.push,
      `ProductBr.Law.push_eval, `ProductBr.Law.push_pr, `ProductBr.segment,
      `ProductBr.segment_size, `ProductBr.Normal.hazard, `ProductBr.Normal.log_modulus,
      `ProductBr.recip_telescope, `ProductBr.recip_squares, `ProductBr.PrimeList.squares,
      `ProductBr.harmonic_sum, `ProductBr.Mertens.product_pos, `ProductBr.Mertens.mass_nn,
      `ProductBr.Mertens.expand, `ProductBr.Mertens.harmonic_lower, `ProductBr.Rate.ceil,
      `ProductBr.Rate.logarithm, `ProductBr.Rate.lin_exp, `ProductBr.Rate.mixed,
      `ProductBr.Rate.product, `ProductBr.product_one, `ProductBr.Rate.sandwich,
      `ProductBr.Normal.drift_zero, `ProductBr.Normal.log_norm, `ProductBr.Normal.factorial,
      `ProductBr.Normal.stirling_mass, `ProductBr.Normal.phi_log, `ProductBr.first_two_powers,
      `ProductBr.symmetric_step, `ProductBr.symmetric_bound, `ProductBr.Form.addR,
      `ProductBr.Form.smulR, `ProductBr.Form.zero, `ProductBr.Form.zeroR,
      `ProductBr.Form.sub, `ProductBr.Form.subR, `ProductBr.Form.Sim.ext,
      `ProductBr.Quadratic.incompatible, `ProductBr.Quadratic.partition, `ProductBr.Quadratic.discr_iff] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Quadratic.roots_square, `ProductBr.Quadratic.character, `ProductBr.Quadratic.exceptions,
      `ProductBr.Quadratic.balance, `ProductBr.sum_budget, `ProductBr.union_loss,
      `ProductBr.Law.union_bound, `ProductBr.Law.union_two, `ProductBr.Law.inclusion_loss,
      `ProductBr.Law.pr_pair, `ProductBr.Charge.nn, `ProductBr.Charge.one,
      `ProductBr.Charge.sub, `ProductBr.Charge.against, `ProductBr.Charge.mul,
      `ProductBr.Charge.product, `ProductBr.charge_compare, `ProductBr.Law.refresh,
      `ProductBr.Law.condition, `ProductBr.Law.vertices, `ProductBr.Law.pair_test,
      `ProductBr.Law.pr_condition, `ProductBr.Law.wing_bound, `ProductBr.Poi.add_rates,
      `ProductBr.Poi.weight_below, `ProductBr.Poi.plus_event, `ProductBr.Poi.convolution,
      `ProductBr.Poi.row_cap, `ProductBr.Poi.row_event, `ProductBr.Law.variance_nn,
      `ProductBr.Law.variance_eq, `ProductBr.Law.var_bit, `ProductBr.Law.markov,
      `ProductBr.Law.chebyshev, `ProductBr.Law.failure, `ProductBr.Law.cov_sum,
      `ProductBr.Law.var_additive, `ProductBr.Law.abs_diff, `ProductBr.Law.difference,
      `ProductBr.Joint.left_pr, `ProductBr.Joint.right_pr, `ProductBr.Joint.map_left,
      `ProductBr.Joint.map_right, `ProductBr.Joint.rows, `ProductBr.Joint.cols,
      `ProductBr.Mertens.den_pos, `ProductBr.Mertens.average_insert, `ProductBr.Mertens.average_bound,
      `ProductBr.Mertens.small_mass, `ProductBr.Mertens.product_bound, `ProductBr.uniform_permute,
      `ProductBr.disjoint_tests, `ProductBr.orbit_bound, `ProductBr.witness_count,
      `ProductBr.Form.count_frames, `ProductBr.active_bound, `ProductBr.Pattern.empty,
      `ProductBr.Pattern.atom, `ProductBr.Sylvester.deg, `ProductBr.Sylvester.head,
      `ProductBr.Sylvester.next, `ProductBr.Sylvester.minor, `ProductBr.Sylvester.step,
      `ProductBr.Law.law_restrict, `ProductBr.Law.on_subset, `ProductBr.Block.size_reads,
      `ProductBr.Block.U_reads, `ProductBr.Block.gap_reads, `ProductBr.Block.empty_reads,
      `ProductBr.Block.empty_upper, `ProductBr.Block.sandwich, `ProductBr.Block.gap_eq] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Block.empty_eq, `ProductBr.Block.rate_nn, `ProductBr.Block.no_hit,
      `ProductBr.Block.gap_mean, `ProductBr.Block.gap_bound, `ProductBr.Normal.enveloped,
      `ProductBr.Normal.envelope_nn, `ProductBr.Normal.envelope_small, `ProductBr.Normal.slack_small,
      `ProductBr.Form.shear_apply, `ProductBr.Form.shear_coherence, `ProductBr.Block.choose_cost,
      `ProductBr.Block.gap_cost, `ProductBr.Block.upper_cost, `ProductBr.Form.toDual_inj,
      `ProductBr.Form.toDual_onto, `ProductBr.Form.outside, `ProductBr.Form.shared,
      `ProductBr.Joint.zero_col, `ProductBr.Joint.zero_row, `ProductBr.Joint.bridge_nn,
      `ProductBr.Joint.sum_z, `ProductBr.Joint.sum_x, `ProductBr.Joint.paste_error,
      `ProductBr.Mertens.log_lower, `ProductBr.Mertens.reciprocal_upper, `ProductBr.Mertens.reciprocal_lower,
      `ProductBr.PrimeList.reciprocal, `ProductBr.Pairing.mem, `ProductBr.Pairing.size,
      `ProductBr.Pairing.ext_edge, `ProductBr.Pairing.wing, `ProductBr.Pairing.distinct_leaves,
      `ProductBr.Pairing.leaves_read, `ProductBr.Pairing.at_star, `ProductBr.Pairing.at_near,
      `ProductBr.Pairing.neighbors, `ProductBr.Pairing.degree, `ProductBr.Joint.parallel_E,
      `ProductBr.Poi.transpose, `ProductBr.Poi.grid_event, `ProductBr.exp_small_drop,
      `ProductBr.lower_empty, `ProductBr.telescope, `ProductBr.prod_with_error,
      `ProductBr.error_prod_sum, `ProductBr.Sylvester.base, `ProductBr.Sylvester.degree,
      `ProductBr.Sylvester.evaluate, `ProductBr.Sylvester.product, `ProductBr.Sylvester.root_product,
      `ProductBr.Law.second_expand, `ProductBr.Law.second_transfer, `ProductBr.Law.centered,
      `ProductBr.Form.Frame.ext, `ProductBr.Form.Frame.skew, `ProductBr.Form.Frame.transfer,
      `ProductBr.Form.Frame.transferR, `ProductBr.Form.Frame.scalar, `ProductBr.Form.Frame.self_adj,
      `ProductBr.Form.Frame.trace_adj, `ProductBr.Form.Frame.kills, `ProductBr.Form.iterate,
      `ProductBr.Form.unipotent, `ProductBr.Form.det_shear, `ProductBr.Form.direct_special,
      `ProductBr.Form.dual_charpoly, `ProductBr.Form.adjoint_charpoly, `ProductBr.Form.align,
      `ProductBr.Falling.exact_bit, `ProductBr.Falling.upper, `ProductBr.Falling.lower] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Falling.desc, `ProductBr.Falling.expand, `ProductBr.Falling.approx_limit,
      `ProductBr.Sylvester.change_ring, `ProductBr.Sylvester.embed, `ProductBr.Sylvester.reverse,
      `ProductBr.Sylvester.root_square, `ProductBr.Form.Frame.transport, `ProductBr.Form.Frame.gram,
      `ProductBr.Form.code_size, `ProductBr.Form.degree_pos, `ProductBr.Poi.amount_nn,
      `ProductBr.Poi.dist_le, `ProductBr.Poi.dist_self, `ProductBr.Poi.component,
      `ProductBr.Poi.digit, `ProductBr.Poi.encode_inj, `ProductBr.Poi.total_encoded,
      `ProductBr.Poi.encoded_atom, `ProductBr.Poi.support, `ProductBr.PrimeList.log_primes,
      `ProductBr.PrimeList.large_drop, `ProductBr.PrimeList.omission, `ProductBr.Block.mem_support,
      `ProductBr.Block.tag_reads, `ProductBr.Block.Partition.clean_eq, `ProductBr.Block.Partition.lower_bound,
      `ProductBr.Block.Partition.exact_word, `ProductBr.Block.Partition.event_lower, `ProductBr.Falling.probe_expansion,
      `ProductBr.Falling.mass_expansion, `ProductBr.Falling.Mixed.test, `ProductBr.Form.mem_fixed,
      `ProductBr.Form.enlarge, `ProductBr.Form.fullFix.difference, `ProductBr.Form.root_frame,
      `ProductBr.Form.Frame.scale_inj, `ProductBr.Form.Frame.scale_eq, `ProductBr.Form.root_twist,
      `ProductBr.Form.degree_hit, `ProductBr.Block.Partition.clean_mean, `ProductBr.Block.Partition.upper_mean,
      `ProductBr.Block.Partition.debit_mean, `ProductBr.Block.Partition.clean_reads, `ProductBr.Block.Partition.lower_reads,
      `ProductBr.Block.Partition.outside_all, `ProductBr.Block.Partition.relative, `ProductBr.Block.Partition.localized,
      `ProductBr.Surface.Lists.push, `ProductBr.Surface.Lists.test, `ProductBr.Surface.Lists.result,
      `ProductBr.Surface.Lists.detect, `ProductBr.Surface.integral_order, `ProductBr.Surface.genus_one,
      `ProductBr.Block.Partition.cost, `ProductBr.Block.Partition.tagged_cost, `ProductBr.exp_loss,
      `ProductBr.exp_markov, `ProductBr.Block.laplace, `ProductBr.Block.laplace_bound,
      `ProductBr.Block.rankin, `ProductBr.Form.improve, `ProductBr.Window.mem,
      `ProductBr.Window.covers, `ProductBr.Window.upper, `ProductBr.Window.lower,
      `ProductBr.Window.Valid.product, `ProductBr.Window.Valid.width, `ProductBr.Window.Valid.ht,
      `ProductBr.Window.Valid.pos, `ProductBr.Window.Valid.sc, `ProductBr.Window.Valid.cost] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Block.half_factorial, `ProductBr.Block.half_series, `ProductBr.Block.loss_nn,
      `ProductBr.Block.loss_sum, `ProductBr.Block.loss_exp, `ProductBr.Block.loss_ge_power,
      `ProductBr.Block.factorial_gap, `ProductBr.Form.fullFix.isotropic, `ProductBr.Form.fullFix.half,
      `ProductBr.Form.fullFix.other, `ProductBr.Form.equation_descent, `ProductBr.Form.simple_witness,
      `ProductBr.Form.zero_T, `ProductBr.Form.complementary, `ProductBr.Form.symmetric_T,
      `ProductBr.Form.perpendicular, `ProductBr.Form.frame_T, `ProductBr.Form.frame_eigen,
      `ProductBr.Form.root_linear, `ProductBr.Form.linear_recurrence, `ProductBr.Form.compatible_twist,
      `ProductBr.Form.linear_twist, `ProductBr.Falling.one_difference, `ProductBr.Falling.bounds,
      `ProductBr.Falling.integrated, `ProductBr.Form.extend, `ProductBr.Form.factor_minpoly,
      `ProductBr.Form.factor_vector, `ProductBr.Form.char_root, `ProductBr.Form.frame_eval,
      `ProductBr.Form.char_root_iff, `ProductBr.Block.locate, `ProductBr.Block.half_index,
      `ProductBr.Block.budget, `ProductBr.Block.dyadic_member, `ProductBr.Block.dyadic_min,
      `ProductBr.Block.dyadic_card, `ProductBr.Falling.outer_limit, `ProductBr.Falling.Mixed.inversion,
      `ProductBr.Form.Plane.row_ok, `ProductBr.Form.Plane.recover, `ProductBr.Form.Plane.generates,
      `ProductBr.Form.Plane.recurrence, `ProductBr.Form.Plane.T_eq, `ProductBr.Form.fullFix.det,
      `ProductBr.Form.multiplier_det, `ProductBr.Form.complement_eigen, `ProductBr.Form.selected_eigen,
      `ProductBr.Form.scalar_root, `ProductBr.Form.root_trace_eq, `ProductBr.Form.scalar_generated,
      `ProductBr.Form.Twin.ext, `ProductBr.Form.Twin.inj, `ProductBr.Form.Twin.diagonal,
      `ProductBr.Form.Twin.gram, `ProductBr.Form.Twin.direct, `ProductBr.Form.Twin.witnesses,
      `ProductBr.Falling.joint_nn, `ProductBr.Falling.cube_covers, `ProductBr.Falling.normalized,
      `ProductBr.Form.in_high, `ProductBr.Form.high_card, `ProductBr.Form.in_linear,
      `ProductBr.Form.linear_card, `ProductBr.Form.high_target, `ProductBr.Form.order_lower,
      `ProductBr.Form.code_ratio, `ProductBr.Form.root_upper, `ProductBr.Form.two_roots,
      `ProductBr.Form.block_apply, `ProductBr.Form.block_T, `ProductBr.Form.block_injective] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Form.linear_plane, `ProductBr.Form.good_kernel, `ProductBr.Form.stabilizer,
      `ProductBr.Form.reciprocal, `ProductBr.Block.dyadic_loss, `ProductBr.Block.decay_nn,
      `ProductBr.Block.support_bound, `ProductBr.variation_of_lower, `ProductBr.Block.slices,
      `ProductBr.Block.support_union, `ProductBr.Block.kubilius, `ProductBr.Form.evaluate_quadratic,
      `ProductBr.Form.nonsplit, `ProductBr.Form.adj_relation, `ProductBr.Form.representative,
      `ProductBr.Form.single_target, `ProductBr.Form.two_targets, `ProductBr.Form.Plane.invertible,
      `ProductBr.Form.Plane.enumerate, `ProductBr.Form.Plane.cardinal, `ProductBr.Form.Plane.slice,
      `ProductBr.Form.Plane.hasSim, `ProductBr.Form.Plane.trace_lower, `ProductBr.Form.assembled_hits,
      `ProductBr.Form.stabilizes, `ProductBr.Form.recover_assembled, `ProductBr.Form.rel_inj,
      `ProductBr.Form.fiber_count, `ProductBr.Falling.push_total, `ProductBr.Falling.scheffe,
      `ProductBr.Form.lift_eval, `ProductBr.Form.lift_zero, `ProductBr.Form.lift_top,
      `ProductBr.Window.Valid.error, `ProductBr.Window.Valid.chop, `ProductBr.Window.Valid.charge,
      `ProductBr.Window.Valid.sieve, `ProductBr.Form.small_trace, `ProductBr.Form.factor_test,
      `ProductBr.Form.root_ne, `ProductBr.Form.common_linear, `ProductBr.Form.common_iff,
      `ProductBr.Form.complement, `ProductBr.Form.shell_degree, `ProductBr.Form.shell_top,
      `ProductBr.Form.Fold.mul, `ProductBr.Form.shell_fold, `ProductBr.Form.Fold.strip,
      `ProductBr.Form.lift_mul, `ProductBr.Form.lift_linear, `ProductBr.Form.lift_map,
      `ProductBr.Form.lift_prod, `ProductBr.Joint.excess_nn, `ProductBr.Joint.excess_sum,
      `ProductBr.Joint.excess_le, `ProductBr.Joint.defect_nn, `ProductBr.Joint.swap_common,
      `ProductBr.Joint.swap_defect, `ProductBr.Joint.symmetric, `ProductBr.Joint.weight_nn,
      `ProductBr.Joint.weight_sum, `ProductBr.Joint.diagonal, `ProductBr.Joint.matching,
      `ProductBr.Joint.mismatch, `ProductBr.Joint.optimal, `ProductBr.Joint.attained,
      `ProductBr.Joint.from_variation, `ProductBr.Form.fiber_sum, `ProductBr.Form.uniform_factor,
      `ProductBr.Form.plane_probability, `ProductBr.Form.plane_lower, `ProductBr.Falling.event_sum] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Falling.bounded_sum, `ProductBr.Falling.event_le, `ProductBr.Form.trace_rank,
      `ProductBr.Form.lift_factor, `ProductBr.Form.lifted_root, `ProductBr.Form.Fold.ends,
      `ProductBr.Form.center, `ProductBr.Form.inner, `ProductBr.Form.Fold.lower,
      `ProductBr.Link.increase, `ProductBr.Link.reverse, `ProductBr.Link.chain,
      `ProductBr.Link.observe, `ProductBr.Link.match_law, `ProductBr.Link.bound,
      `ProductBr.density_range, `ProductBr.Profile.hits_symm, `ProductBr.Profile.hits_total,
      `ProductBr.Profile.different, `ProductBr.Profile.accepted, `ProductBr.Form.hits_total,
      `ProductBr.Form.lift_event, `ProductBr.Form.real_factor, `ProductBr.Form.linear_test,
      `ProductBr.Form.quadratic_map, `ProductBr.Form.distinct_trace, `ProductBr.Form.Realizes.linear,
      `ProductBr.Form.Realizes.common, `ProductBr.Poi.vector_mgf, `ProductBr.Poi.vector_empty,
      `ProductBr.Poi.vector_single, `ProductBr.Poi.cover_zero, `ProductBr.Poi.cover_one,
      `ProductBr.Form.lift_dvd, `ProductBr.Form.cofactor, `ProductBr.Form.same_profile,
      `ProductBr.PrimeList.price, `ProductBr.Form.raised_cons, `ProductBr.Form.Fold.present,
      `ProductBr.Form.realization, `ProductBr.Profile.Regular.frozen_high, `ProductBr.Profile.Regular.frozen,
      `ProductBr.Profile.Regular.duplicate, `ProductBr.Profile.Regular.both, `ProductBr.Profile.score_eq,
      `ProductBr.Profile.Regular.frozen_score, `ProductBr.Poi.zero_one, `ProductBr.Poi.match_value,
      `ProductBr.Poi.pos_left, `ProductBr.Poi.weight_mono, `ProductBr.Poi.weighted_gap,
      `ProductBr.Poi.coarse_cost, `ProductBr.Surface.reduced, `ProductBr.Surface.coincidence,
      `ProductBr.Surface.divisor, `ProductBr.Surface.mark, `ProductBr.Form.bounds_single,
      `ProductBr.Form.regular, `ProductBr.Profile.Regular.product_main, `ProductBr.Profile.Regular.score_mean,
      `ProductBr.Profile.Regular.marginal, `ProductBr.Profile.Regular.double, `ProductBr.Form.raised_lead,
      `ProductBr.Form.raised_sub, `ProductBr.Form.unique, `ProductBr.Form.raised_map,
      `ProductBr.Form.unique_lift, `ProductBr.Poi.constant_nn, `ProductBr.Poi.small_exp,
      `ProductBr.Poi.residue, `ProductBr.Poi.cheap, `ProductBr.Poi.cost_bound] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Site.multiplier, `ProductBr.Site.regular, `ProductBr.Family.prime_power,
      `ProductBr.Family.q_lower, `ProductBr.Family.bound, `ProductBr.Family.enough,
      `ProductBr.Family.grow, `ProductBr.Family.good, `ProductBr.Pairing.event_read,
      `ProductBr.Pairing.end_bound, `ProductBr.Pairing.center_bound, `ProductBr.Pairing.hit_bound,
      `ProductBr.Pairing.adjacent, `ProductBr.Pairing.density_bound, `ProductBr.Pairing.marks,
      `ProductBr.Form.trace_exists, `ProductBr.Form.trace_spec, `ProductBr.Form.trace_unique,
      `ProductBr.Form.target, `ProductBr.Pairing.mem_mask, `ProductBr.Pairing.mask_rate,
      `ProductBr.Pairing.mask_pattern, `ProductBr.Form.factors_degree, `ProductBr.Form.frozen,
      `ProductBr.Form.root_iff, `ProductBr.Form.totals, `ProductBr.Form.colored,
      `ProductBr.Family.good_iff, `ProductBr.Family.bad_char, `ProductBr.Site.reduction_poly,
      `ProductBr.Family.Extension.odd_degree, `ProductBr.Family.Extension.squarefree, `ProductBr.Study.W_total,
      `ProductBr.Study.W_nonnegative, `ProductBr.Study.W_reads, `ProductBr.Study.exceptional_marks,
      `ProductBr.Study.size_order, `ProductBr.Study.zero_hit, `ProductBr.Study.divides,
      `ProductBr.Study.local_iff, `ProductBr.Study.count_bound, `ProductBr.Study.Presentation.sign,
      `ProductBr.Study.Presentation.vanishes, `ProductBr.Study.Presentation.order, `ProductBr.Study.Presentation.local_mark,
      `ProductBr.Study.Presentation.marked, `ProductBr.Study.transfer, `ProductBr.Study.chance_actual,
      `ProductBr.Study.actual_update, `ProductBr.Study.frozen_actual, `ProductBr.Study.ideal_update,
      `ProductBr.Study.ideal_inserted, `ProductBr.Study.given_bound, `ProductBr.Study.frozen_levels,
      `ProductBr.Study.letter_actual, `ProductBr.Study.letter_pattern, `ProductBr.Study.letter_rate,
      `ProductBr.Study.touched_size, `ProductBr.Study.letter_levels, `ProductBr.Study.given_nn,
      `ProductBr.Study.chance_range, `ProductBr.Study.chance_bound, `ProductBr.Study.mean_range,
      `ProductBr.Study.center_main, `ProductBr.Study.center_sum, `ProductBr.Family.Arithmetic.point,
      `ProductBr.Family.Arithmetic.total_factors, `ProductBr.Family.Arithmetic.includes_p, `ProductBr.Study.remainder_nn,
      `ProductBr.Study.two_cost, `ProductBr.Study.fluctuations_le, `ProductBr.Study.two_primes] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Study.fixed_auxiliary, `ProductBr.Study.pick_prime, `ProductBr.Study.fixed_zero,
      `ProductBr.Study.zero, `ProductBr.Study.center_model, `ProductBr.Study.transfer_cost,
      `ProductBr.Study.center_squared, `ProductBr.Study.drop, `ProductBr.Study.one_error,
      `ProductBr.Study.center_error, `ProductBr.Study.fixed_drop, `ProductBr.Study.joint_drop,
      `ProductBr.Study.observed_sum, `ProductBr.Study.reference_pattern, `ProductBr.Study.word_variation,
      `ProductBr.Study.fixed_sum, `ProductBr.Study.coin_rate, `ProductBr.Study.fixed_variation,
      `ProductBr.Study.coupled, `ProductBr.Study.coupled_center, `ProductBr.Poi.max_le_gap,
      `ProductBr.Poi.joint_exp, `ProductBr.Poi.joint_error, `ProductBr.Poi.identify,
      `ProductBr.Poi.coupled_grid, `ProductBr.sign_square, `ProductBr.abs_sign,
      `ProductBr.sign_inv, `ProductBr.sign_change, `ProductBr.Link.upper,
      `ProductBr.Link.lower, `ProductBr.Poi.grid_tail, `ProductBr.Normal.twice_sign,
      `ProductBr.Normal.translate, `ProductBr.Normal.cube_diff, `ProductBr.Normal.displacement,
      `ProductBr.Normal.deviation, `ProductBr.Normal.central_index, `ProductBr.Normal.log_prefactor,
      `ProductBr.Normal.local_log, `ProductBr.Window.mean_estimate, `ProductBr.Study.sandwich,
      `ProductBr.Normal.cell_point, `ProductBr.Normal.cell_pos, `ProductBr.Normal.cell_log,
      `ProductBr.Normal.lattice_log, `ProductBr.Poi.exp_markov, `ProductBr.Poi.chernoff,
      `ProductBr.Normal.prob_eq, `ProductBr.Normal.far, `ProductBr.Time.positive_log,
      `ProductBr.Time.restore, `ProductBr.Time.grows, `ProductBr.Time.log_rate,
      `ProductBr.Study.Level.weaken, `ProductBr.Regime.budget, `ProductBr.Regime.index,
      `ProductBr.Regime.pull, `ProductBr.Falling.count, `ProductBr.Falling.mixed_count,
      `ProductBr.sqrt_huge, `ProductBr.Depth.scale_top, `ProductBr.Depth.log_top,
      `ProductBr.Depth.wide, `ProductBr.Depth.valid, `ProductBr.Depth.log_length,
      `ProductBr.Depth.mean_error, `ProductBr.Depth.relative_mean, `ProductBr.Extreme.bit_all,
      `ProductBr.Extreme.choice_expansion, `ProductBr.Extreme.expand_bins, `ProductBr.Extreme.differences] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.fiber_proj, `ProductBr.fiber_all, `ProductBr.fiber_sum,
      `ProductBr.Normal.upper_round, `ProductBr.Normal.lower_round, `ProductBr.Normal.lattice,
      `ProductBr.rare_of_bound, `ProductBr.Rare.mono, `ProductBr.Rare.or,
      `ProductBr.finite_union, `ProductBr.Rare.negate, `ProductBr.Law.replace_one,
      `ProductBr.Law.replace_all, `ProductBr.Law.transpose, `ProductBr.Falling.choices,
      `ProductBr.Falling.falling_limit, `ProductBr.Falling.choice_limit, `ProductBr.Falling.choice_sum,
      `ProductBr.Study.switch_left, `ProductBr.Study.switch_right, `ProductBr.Depth.weight_top,
      `ProductBr.Depth.light, `ProductBr.Depth.depth_light, `ProductBr.Depth.save_rate,
      `ProductBr.Depth.penalty_rate, `ProductBr.Depth.cost_log, `ProductBr.Normal.interval_mass,
      `ProductBr.Normal.compare_exp, `ProductBr.Normal.interval_est, `ProductBr.impossible,
      `ProductBr.ProbLimit.of_rare, `ProductBr.ProbLimit.proportion, `ProductBr.Falling.allocation,
      `ProductBr.Rate.rescale, `ProductBr.Depth.negligible_Q, `ProductBr.Depth.residual_small,
      `ProductBr.Depth.zero_small, `ProductBr.Depth.price_small, `ProductBr.Depth.fixed_small,
      `ProductBr.Depth.payment_small, `ProductBr.Study.switched, `ProductBr.Study.multi_vertex,
      `ProductBr.Normal.Tube.pos, `ProductBr.Normal.Tube.one, `ProductBr.Normal.Tube.pow,
      `ProductBr.Normal.Tube.scale, `ProductBr.Normal.Tube.std, `ProductBr.Normal.Tube.small,
      `ProductBr.Normal.Tube.center, `ProductBr.Normal.Tube.fourth, `ProductBr.Normal.Tube.bounds,
      `ProductBr.Normal.Tube.band_size, `ProductBr.Normal.Tube.local_size, `ProductBr.Normal.Tube.cubic_diff,
      `ProductBr.Study.OneVertex.level, `ProductBr.from_one, `ProductBr.Normal.Tube.mesh,
      `ProductBr.Normal.Tube.powers, `ProductBr.Normal.Tube.stirling, `ProductBr.Normal.Tube.upper_exp,
      `ProductBr.Normal.Tube.log_step, `ProductBr.Moderate.mesh_pos, `ProductBr.Moderate.width_pos,
      `ProductBr.Moderate.mesh_cube, `ProductBr.Moderate.width_sq, `ProductBr.Moderate.mesh_rate,
      `ProductBr.Moderate.width_rate, `ProductBr.Moderate.depth_rate, `ProductBr.Moderate.pad_rate,
      `ProductBr.Moderate.mesh_top, `ProductBr.Moderate.width_top, `ProductBr.Moderate.depth_ratio] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Moderate.scale_ratio, `ProductBr.Moderate.valid, `ProductBr.Normal.Tube.separation,
      `ProductBr.Normal.Tube.phi_bound, `ProductBr.Normal.Tube.normal_rest, `ProductBr.Normal.Tube.poisson_rest,
      `ProductBr.Normal.Tube.step_upper, `ProductBr.Family.Arithmetic.class_test, `ProductBr.Family.Arithmetic.restore,
      `ProductBr.Family.Arithmetic.on_type, `ProductBr.Family.Arithmetic.transfer, `ProductBr.Normal.main_pos,
      `ProductBr.Normal.relative_bounds, `ProductBr.Normal.residual_small, `ProductBr.Normal.lower_limit,
      `ProductBr.Normal.upper_limit, `ProductBr.Normal.stirling_relative, `ProductBr.Tower.uniform,
      `ProductBr.Tower.along, `ProductBr.Moderate.Pace.log_top, `ProductBr.Moderate.Pace.relative,
      `ProductBr.Moderate.Pace.rate, `ProductBr.Moderate.Pace.center, `ProductBr.Moderate.Pace.sqrt_rel,
      `ProductBr.Moderate.Pace.sqrt_close, `ProductBr.Moderate.Pace.pad_top, `ProductBr.Moderate.Pace.tube,
      `ProductBr.Moderate.with_sign, `ProductBr.Moderate.cancel_width, `ProductBr.Moderate.div_deviation,
      `ProductBr.Moderate.Pace.inner, `ProductBr.Moderate.Pace.shift, `ProductBr.Moderate.Pace.quadratic,
      `ProductBr.Moderate.Pace.cubic, `ProductBr.Moderate.gaussian_shift, `ProductBr.Moderate.Pace.moved,
      `ProductBr.Moderate.gaussian_rate, `ProductBr.Moderate.Pace.cube_rate, `ProductBr.Moderate.Pace.main_rate,
      `ProductBr.Moderate.Pace.shifted_tail, `ProductBr.Moderate.poisson, `ProductBr.Moderate.radius_ratio,
      `ProductBr.relative_sandwich, `ProductBr.Regime.moderate, `ProductBr.Moderate.sixth_pos,
      `ProductBr.Moderate.sixth_cube, `ProductBr.Moderate.scale_eq, `ProductBr.Moderate.margin,
      `ProductBr.Moderate.cube_limit, `ProductBr.Moderate.cube_small, `ProductBr.Moderate.within,
      `ProductBr.Regime.joint_tails, `ProductBr.Regime.gaussian_tails, `ProductBr.Moderate.sixth_eq,
      `ProductBr.Moderate.third_eq, `ProductBr.Moderate.width_eq, `ProductBr.Moderate.width_root,
      `ProductBr.Extreme.lead_pos, `ProductBr.Extreme.log_constant, `ProductBr.Extreme.front_balance,
      `ProductBr.Extreme.lead_top, `ProductBr.Extreme.fringe_small, `ProductBr.Extreme.front_top,
      `ProductBr.Extreme.front_rel, `ProductBr.Extreme.mills_equiv, `ProductBr.Extreme.scale_identity,
      `ProductBr.Extreme.intensity, `ProductBr.Extreme.lead_fraction, `ProductBr.Extreme.front_lt,
      `ProductBr.Extreme.ordinary, `ProductBr.Extreme.simple_pace, `ProductBr.Extreme.front_near] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Extreme.adjustment, `ProductBr.Extreme.ordered, `ProductBr.Extreme.offset_shift,
      `ProductBr.Extreme.corrected, `ProductBr.Extreme.Bin.ray_intensity, `ProductBr.Extreme.Bin.interval_intensity,
      `ProductBr.Extreme.Bin.positive, `ProductBr.Extreme.Bin.ray_contains, `ProductBr.Extreme.crosses_mono,
      `ProductBr.Extreme.common_side, `ProductBr.Extreme.Calibration.weak, `ProductBr.Extreme.Calibration.split,
      `ProductBr.Extreme.Calibration.apart, `ProductBr.Extreme.Calibration.disjoint, `ProductBr.Extreme.Calibration.pull,
      `ProductBr.Regime.rare_columns, `ProductBr.Regime.rare_bins, `ProductBr.Regime.occupied,
      `ProductBr.Tilt.point, `ProductBr.Tilt.bounds, `ProductBr.Regime.factorial,
      `ProductBr.Regime.poisson_bins, `ProductBr.Tilt.Profile.slopes, `ProductBr.Tilt.Profile.approach,
      `ProductBr.Tilt.System.left, `ProductBr.Tilt.System.right, `ProductBr.Tilt.System.mid,
      `ProductBr.Study.empty_rays, `ProductBr.Regime.two_counts, `ProductBr.Regime.gumbel,
      `ProductBr.Regime.expanded, `ProductBr.Regime.critical, `ProductBr.Regime.corrected_gumbel,
      `ProductBr.Regime.plain_gumbel, `ProductBr.Tilt.System.pos, `ProductBr.Tilt.System.upper,
      `ProductBr.Tilt.System.lower, `ProductBr.Tilt.System.rate, `ProductBr.Tilt.Laplace.of_weights,
      `ProductBr.Tilt.poisson_laplace, `ProductBr.Normal.continuous_cdf, `ProductBr.Normal.symmetry,
      `ProductBr.Normal.project, `ProductBr.Normal.interval_bit, `ProductBr.Regime.poisson_tv,
      `ProductBr.Tilt.chance_unit, `ProductBr.Tilt.factor_min, `ProductBr.Tilt.factor_pos,
      `ProductBr.Tilt.log_cost, `ProductBr.Tilt.one_factor, `ProductBr.Tilt.bernoulli_cost,
      `ProductBr.Tilt.coin_mgf, `ProductBr.Tilt.bernoulli_laplace, `ProductBr.Extreme.Cut.member,
      `ProductBr.Extreme.Cut.next_le, `ProductBr.Extreme.Cut.disjoint, `ProductBr.Fast.mesh_rate,
      `ProductBr.Fast.relative, `ProductBr.Fast.depth_rate, `ProductBr.Fast.deep,
      `ProductBr.Fast.light, `ProductBr.Fast.heavy, `ProductBr.Fast.saved,
      `ProductBr.Fast.few, `ProductBr.Tilt.Criterion.pull, `ProductBr.Tilt.Aim.pull,
      `ProductBr.Tilt.Criterion.moved, `ProductBr.Extreme.Cut.covers, `ProductBr.Extreme.Cut.includes,
      `ProductBr.Extreme.Cut.partition, `ProductBr.Fast.Track.pull, `ProductBr.Fast.Track.ready] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Fast.Track.rare, `ProductBr.Fast.Track.loss_rate, `ProductBr.Fast.Track.radius_rate,
      `ProductBr.Fast.Track.close_mean, `ProductBr.Fast.Track.mean_pos, `ProductBr.Regime.cumulative,
      `ProductBr.Regime.process_tv, `ProductBr.Tilt.Criterion.laplace, `ProductBr.Tilt.Criterion.rate,
      `ProductBr.Tilt.Aim.poisson, `ProductBr.Tilt.Aim.bernoulli, `ProductBr.Tilt.strictly,
      `ProductBr.Tilt.at_root, `ProductBr.Tilt.large_aim, `ProductBr.Regime.log_columns,
      `ProductBr.Study.squares_bound, `ProductBr.Study.fixed_limits, `ProductBr.Study.middle_bound,
      `ProductBr.Study.mean_square, `ProductBr.Tilt.quadratic, `ProductBr.Tilt.remainder,
      `ProductBr.Tilt.normalize, `ProductBr.Tilt.shift_bound, `ProductBr.Tilt.medium_identity,
      `ProductBr.Tilt.medium_aim, `ProductBr.Fast.tol_pos, `ProductBr.Fast.tol_rate,
      `ProductBr.Fast.tol_top, `ProductBr.Fast.tiny, `ProductBr.Fast.exempt,
      `ProductBr.Fast.log_small, `ProductBr.Fast.Track.bias, `ProductBr.Fast.Track.residual_tiny,
      `ProductBr.Fast.tol_bound, `ProductBr.Study.rare_center, `ProductBr.Study.center_typical,
      `ProductBr.Run.pull, `ProductBr.Run.speed, `ProductBr.Run.single,
      `ProductBr.Run.double, `ProductBr.Run.center_mean, `ProductBr.Run.fixed,
      `ProductBr.Run.rarely, `ProductBr.Study.event_reads, `ProductBr.Rate.bracket,
      `ProductBr.Run.margins, `ProductBr.Run.pairs, `ProductBr.Run.sparse,
      `ProductBr.Run.pin_limit, `ProductBr.Run.uniform, `ProductBr.Study.M_nn,
      `ProductBr.Study.total_nn, `ProductBr.Study.total_iff, `ProductBr.Study.sub_total,
      `ProductBr.Study.total_eq, `ProductBr.Study.total_mean, `ProductBr.Study.empty_upper,
      `ProductBr.Study.upper_count, `ProductBr.Study.Estimates.mean, `ProductBr.Study.Estimates.entry,
      `ProductBr.Study.Estimates.row, `ProductBr.Study.Estimates.variance, `ProductBr.Law.lower_event,
      `ProductBr.Study.Estimates.low, `ProductBr.Study.star_mean, `ProductBr.Study.leaf_bound,
      `ProductBr.Study.star_variance, `ProductBr.Study.Estimates.weak_mean, `ProductBr.Study.Estimates.weak_rare,
      `ProductBr.Study.Estimates.conditional, `ProductBr.Study.Estimates.high, `ProductBr.Study.Estimates.graph] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`ProductBr.Study.Estimates.one_center, `ProductBr.Study.hits_pos, `ProductBr.Study.hits_nn,
      `ProductBr.Run.few, `ProductBr.Run.absent, `ProductBr.Run.many,
      `ProductBr.Run.present, `ProductBr.Run.abundance, `ProductBr.Study.nonempty,
      `ProductBr.Study.peak_spec, `ProductBr.Study.peak_bound, `ProductBr.Study.extremes,
      `ProductBr.Study.extrema_bounds, `ProductBr.Study.minimum_nn, `ProductBr.Study.peak_hit,
      `ProductBr.Run.upper_peak, `ProductBr.Run.lower_peak, `ProductBr.Regime.density_pos,
      `ProductBr.Regime.nominal, `ProductBr.Regime.big, `ProductBr.Regime.big_up,
      `ProductBr.Regime.big_down, `ProductBr.Regime.large_abundance, `ProductBr.Regime.maximum,
      `ProductBr.Regime.minimum, `ProductBr.Regime.simultaneous, `ProductBr.Regime.unmarked,
      `ProductBr.Regime.mid, `ProductBr.Regime.intermediate_abundance, `ProductBr.Regime.leading,
      `ProductBr.Regime.intermediate, `ProductBr.Regime.orthant, `ProductBr.Regime.select_orthant,
      `ProductBr.Regime.signed_box, `ProductBr.Regime.joint_gaussian, `ProductBr.Study.band_extrema,
      `ProductBr.Regime.gumbel_window, `ProductBr.Tower.tails, `ProductBr.Tower.gaussian,
      `ProductBr.Tower.gaussian_cdf, `ProductBr.Tower.totals, `ProductBr.Tower.colors,
      `ProductBr.Tower.corrected_levels, `ProductBr.Tower.plain_levels, `ProductBr.Tower.process,
      `ProductBr.Tower.critical_process, `ProductBr.Tower.two_counts, `ProductBr.Tower.gumbel,
      `ProductBr.Tower.rate_of_size, `ProductBr.Tower.large, `ProductBr.Tower.at_zero,
      `ProductBr.Tower.joint_limits, `ProductBr.Tower.abundance, `ProductBr.Tower.intermediate,
      `ProductBr.Article.split, `ProductBr.Article.inert, `ProductBr.Article.omega,
      `ProductBr.Article.one, `ProductBr.Article.order, `ProductBr.Article.marks,
      `ProductBr.Article.excluded, `ProductBr.Article.char_excluded, `ProductBr.Tower.corrected_window,
      `ProductBr.Tower.critical_window, `ProductBr.Tower.intermediate_abundance] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
