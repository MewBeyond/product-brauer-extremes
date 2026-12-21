import ProductBr.FrozenBound
import ProductBr.LocalDictionary
import ProductBr.MainGumbel
import ProductBr.MainLimits
import ProductBr.ReductionPoly

/-!
# Prime divisors of Brauer orders on graphs of random curves

Fix an odd prime power $q$ of characteristic $p$ and a finite nonempty list of monic squarefree polynomials $f_j$ over $\mathbb F_q$ of degrees $2g_j$ with $g_j\ge1$. Let $Q=q^n$ with $n\to\infty$ and put $T=\log\log Q$. At each level fix any finite simple undirected graph with $M$ edges and any assignment of list indices to its vertices, both chosen before sampling. Independently at each vertex $v$ of type $j$, draw $t_v$ uniformly in $\mathbb F_Q$ subject to $f_j(t_v)\ne0$, with replacement. Use the smooth projective model of $y^2=(t_v-x)f_j(x)$. Count distinct rational prime divisors of each product surface's Brauer group order, including $p$ when present. Use either these counts or their two regular trace marks, separately. Joint tails concern fixed numbers of distinct columns with arbitrary signs and nonnegative thresholds $x=o(T^{1/6}(\log T)^{1/3})$. The corrected extreme laws assume $M\to\infty$ and $\log M=o(T^{1/3}(\log T)^{2/3})$. First-order extremes also cover $M\to\infty$ with $\log M=o(T)$. The large-graph laws assume $\log M/T\to\beta\in(0,\infty)$. All results are unconditional.

## Interpretation

The ground field, polynomials, and graph layouts have separate types.
The extension index in Family.n omits a finite initial segment. The
field and the value of Q still vary. Family.Extension.available proves
nonemptiness on that tail. A layout is chosen before the draw. Types
can repeat at arbitrary vertices. An orientation only indexes the two
arguments of an order. Family.Arithmetic.point is the probability of
one joint sample. No distribution over graphs is used.

The interface to classical arithmetic consists of paired Weil and
integral trace data, full orders, the unsimplified Artin–Tate product
away from coincidences, and finite symplectic coordinates with compatible
Frobenius characteristic polynomials. The geometric estimate in
Tower.Geometry concerns just one type at one squarefree modulus at a
time. It tests matrices only through their characteristic polynomials.
The construction and the cohomology of the curves are treated in the
article. The deductions here are theorems with explicit inputs.

Use Tower.totals and Tower.colors for the two uncorrected relative
tails, Tower.tails for the larger cubic range, and Tower.gaussian_cdf
for joint distribution functions. Tower.process and Tower.critical_process
treat arbitrary finite sets of levels by comparison on moving events.
Tower.corrected_window and Tower.critical_window allow both labels
of the marked experiment separately. Tower.two_counts and Tower.gumbel
give the two ordinary directions in the unmarked experiment.
Tower.large, Tower.at_zero, Tower.joint_limits, Tower.intermediate and
both abundance statements apply to all graph shapes. Tower.along gives the
underlying results on arbitrary cofinal selections of levels.

A direction of true tests the upper tail. A label of none counts all
primes. Labels some true and some false test split and nonsplit roots.
These booleans are distinct arguments. Every count uses a finite set,
so repeated prime factors are ignored, independently for each label.
-/

noncomputable section
open Finset Polynomial
namespace ProductBr.Article

variable {K : Type} [Field K]

theorem split (q t : K) :
    Quadratic.mark true q t ↔ t^2-4*q ≠ 0 ∧ IsSquare (t^2-4*q) := by
  simp [Quadratic.mark,Quadratic.delta]

theorem inert (q t : K) :
    Quadratic.mark false q t ↔ t^2-4*q ≠ 0 ∧ ¬ IsSquare (t^2-4*q) := by
  simp [Quadratic.mark,Quadratic.delta]

variable {d F : ℕ} (S : Study d F) (e : S.E) (x : S.sample)

theorem omega : S.W none e x = (((S.B e x).primeFactors.card):ℝ) := rfl

theorem one (h : S.B e x = 1) : S.W none e x = 0 := by
  simp [omega,h]

variable (D : S.Presentation)

/-- Use the conventional monic root product. The library puts the
lower powers first, so the second polynomial is entered first. -/
def resultantAt : ℤ :=
  resultant (D.f (S.graph.r e) (x (S.graph.r e))) (D.f (S.graph.l e) (x (S.graph.l e)))

theorem order (h : resultantAt S e x D ≠ 0) : (S.B e x:ℤ) = resultantAt S e x D ^ 2 :=
  (D.order e x h).1

theorem marks (r : ℕ) (b : Bool) :
    r ∈ S.factors (some b) e x ↔ resultantAt S e x D ≠ 0 ∧
      ∃ hr : goodPrime r S.Q, ∃ t : (S.site r hr).K,
        ((D.f (S.graph.l e) (x (S.graph.l e))).map (Int.castRingHom _)).eval t = 0 ∧
        ((D.f (S.graph.r e) (x (S.graph.r e))).map (Int.castRingHom _)).eval t = 0 ∧
        t^2 - 4*(S.Q:(S.site r hr).K) ≠ 0 ∧
        (IsSquare (t^2 - 4*(S.Q:(S.site r hr).K)) ↔ b = true) :=
  D.marked e x r b

theorem excluded (h : resultantAt S e x D = 0) (b : Bool) :
    S.W (some b) e x = 0 :=
  S.exceptional_marks b e x ((D.vanishes e x).mp h)

theorem char_excluded (b : Bool) {r : ℕ} (hr : r ∣ S.Q) : r ∉ S.factors (some b) e x := by
  classical
  intro h
  obtain ⟨-,_,hg,_⟩ := mem_filter.mp h
  exact hg.2.2 hr

end ProductBr.Article

namespace ProductBr.Tower
open Real Filter Topology ProductBr.Extreme ProductBr.Moderate

variable (D : Tower) (H : D.Geometry) (G : D.Graphs) (hm : Tendsto (D.M G) atTop atTop)
include H hm

/-- Corrected thresholds for each admissible label, with closed inner endpoints. -/
theorem corrected_window
    (hh : Tendsto (fun i => log (D.M G i) / span (D.T i)) atTop (𝓝 0))
    (c : Label) (z : Bool → ℝ) :
    Tendsto (fun i => (D.studies G i).P.pr (fun x =>
      let m := density c * D.T i
      let b := cutoff (D.M G i) m
      m - √m * b false (z false) ≤ (D.studies G i).minimum c x ∧
      (D.studies G i).minimum c x ≤ (D.studies G i).maximum c x ∧
      (D.studies G i).maximum c x ≤ m + √m * b true (z true))) atTop
      (𝓝 (exp (-exp (-z true) - exp (-z false)))) := by
  simpa only [one_mul] using
    (D.uniform H G).gumbel_window (D.corrected_levels H G (density_range c) hm hh) c rfl z

/-- With the ordinary thresholds the two Poisson intensities skew in
opposite directions at the critical scale. -/
theorem critical_window {γ : ℝ}
    (hh : Tendsto (fun i => log (D.M G i) / (D.T i)^(1/3:ℝ)) atTop (𝓝 γ))
    (c : Label) (z : Bool → ℝ) :
    Tendsto (fun i => (D.studies G i).P.pr (fun x =>
      let m := density c * D.T i
      let b := front (D.M G i)
      m - √m * b (z false) ≤ (D.studies G i).minimum c x ∧
      (D.studies G i).minimum c x ≤ (D.studies G i).maximum c x ∧
      (D.studies G i).maximum c x ≤ m + √m * b (z true))) atTop
      (𝓝 (exp (-(exp (Normal.cube true (√(density c)) (√(2*γ))) * exp (-z true)) -
        exp (Normal.cube false (√(density c)) (√(2*γ))) * exp (-z false)))) :=
  (D.uniform H G).gumbel_window (D.plain_levels H G (density_range c) hm hh) c rfl z

/-- Logarithmic abundance when the log of the number of edges is
negligible compared with the prime-counting scale. -/
theorem intermediate_abundance
    (hl : Tendsto (fun i => log (D.M G i) / D.T i) atTop (𝓝 0))
    (c : Label) (b : Bool) {s : ℝ} (hs : 0 < s) :
    ProbLimit atTop (fun i => (D.studies G i).P)
      (fun i x => log (1 + (D.studies G i).hits c b
        (sign b * (density c * D.T i) + s * √((density c * D.T i) * log (D.M G i))) x) /
          log (D.M G i)) (max (1 - s^2/2) 0) :=
  (D.uniform H G).intermediate_abundance hm hl c b hs

end ProductBr.Tower
