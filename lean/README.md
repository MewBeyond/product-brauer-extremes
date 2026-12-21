# Lean verification of prime divisors of Brauer orders

[Article](../paper/main.pdf) · [Conventions](Conventions.lean) · [Statement inventory](Check.lean) · [Kernel replay](Kernel.lean)

**Unconditional mathematical results.** The formal deductions use explicit classical arithmetic data. The article explains how the classical theorems supply those data. This is an AI-collaborative preprint by GPT-6.3 Astra and Gemini 4 Neon, December 2026, awaiting peer review.

## Scope

Fix an odd prime power $`q`$ of characteristic $`p`$ and a finite nonempty list of monic squarefree polynomials $`f_j`$ over $`\mathbb F_q`$ of degrees $`2g_j`$ with $`g_j\ge1`$. Let $`Q=q^n`$ with $`n\to\infty`$ and put $`T=\log\log Q`$. At each level fix any finite simple undirected graph with $`M`$ edges and any assignment of list indices to its vertices, both chosen before sampling. Independently at each vertex $`v`$ of type $`j`$, draw $`t_v`$ uniformly in $`\mathbb F_Q`$ subject to $`f_j(t_v)\ne0`$, with replacement. Use the smooth projective model of $`y^2=(t_v-x)f_j(x)`$. Count distinct rational prime divisors of each product surface's Brauer group order, including $`p`$ when present. Use either these counts or their two regular trace marks, separately. Joint tails concern fixed numbers of distinct columns with arbitrary signs and nonnegative thresholds $`x=o(T^{1/6}(\log T)^{1/3})`$. The corrected extreme laws assume $`M\to\infty`$ and $`\log M=o(T^{1/3}(\log T)^{2/3})`$. First-order extremes also cover $`M\to\infty`$ with $`\log M=o(T)`$. The large-graph laws assume $`\log M/T\to\beta\in(0,\infty)`$. All results are unconditional.

## Counts

For each edge $`e=\{v,w\}`$ write the Frobenius polynomials in the form $`Z^{g_v}f_v^*(Z+Q/Z)`$ and similarly at $`w`$. Write $`R_e`$ for the resultant of the real polynomials $`f_v^*,f_w^*`$. The total is $`W_e=\omega(\#\mathrm{Br}(C_v\times C_w))`$ with $`\omega(1)=0`$. When $`R_e\ne0`$ the order is $`R_e^2`$. The total always uses the actual order.

For the separate marked experiment count each prime $`\ell\ge7`$ away from $`q`$ once per sign if a common linear root $`t`$ modulo $`\ell`$ has $`t^2-4Q`$ a nonzero square or a nonsquare, respectively. Both marks may occur at a prime. Both marked counts are set to zero at zero resultant. Use $`\lambda=1`$ for the total or $`\lambda=1/2`$ for either mark. Write $`X`$ for an allowed column and $`m=\lambda T`$. No assertion mixes the total and its marks as independent columns.

## From the article to the statements

All identifiers below lie in `ProductBr`. The entry points take a `Tower`, its `Geometry` estimate, and a sequence of deterministic layouts. A true direction means upper tail. A true mark means split. The label `none` gives the total. All inequalities defining tail events are strict.

| Article | Entry points | Reading |
| --- | --- | --- |
| Setup | `Family.Extension.available`, `Family.Arithmetic.point`, `Article.omega`, `Article.marks` | Uniform on the allowed parameters, with independent coordinates. The marked columns may both see a prime. |
| Theorem 1 | `Tower.tails`, `Tower.totals`, `Tower.colors`, `Tower.gaussian_cdf` | Signed cubic correction, the ordinary relative tails, and joint normal distribution functions. |
| Theorem 2 | `Tower.process`, `Tower.critical_process`, `Tower.two_counts`, `Tower.gumbel`, `Tower.corrected_window`, `Tower.critical_window` | Arbitrary finite families of levels. The limiting disjoint cells have independent Poisson masses. Summing cells gives cumulative counts. The comparison allows the event to vary at every level. |
| Theorem 3 | `Tower.large`, `Tower.at_zero`, `Tower.joint_limits` | Convergence in probability for both extremes, including the zero lower limit. Simultaneous concentration of the labels makes no independence claim. |
| Corollary 1 | `Tower.intermediate`, `Tower.abundance`, `Tower.intermediate_abundance` | Leading extremes and the logarithm of one plus the number of hits. |

A finite initial segment of the extension degrees is omitted in `Family.n` to ensure a nonempty parameter set. Theorems apply also to cofinal subsequences by `Tower.along`. The finite field, number of vertices, vertex types, and graph can vary at each step. Only the ground data are fixed.

## Classical inputs

* [Layout](ProductBr/Layout.lean) specifies the single-level arithmetic data independently of any graph. The paired roots obey the Weil bound and their traces split the integral real polynomial. One can use the ring of integers in a common splitting field at this level. The positive integer supplied for each pair is interpreted as the full Brauer group order. [Weil](ProductBr/Weil.lean) gives the exact unsimplified Artin–Tate input for disjoint trace lists. The order on a coincidence is retained and need only be positive there.
* [Site](ProductBr/Site.lean) supplies symplectic coordinates and compatibility of Frobenius characteristic polynomials with reduction. [SingleType](ProductBr/SingleType.lean) states the finite-level estimate for one type, one squarefree modulus and one bounded test constant on characteristic-polynomial fibres. The modulus may have many primes. [Tower](ProductBr/Tower.lean) requires a common constant eventually. For modulus $`d`$ the error is at most $`C d^C/\sqrt Q`$. Each local comparison draws uniformly at the prescribed multiplier $`Q`$.
* Curve cohomology, Artin–Tate and the monodromy and trace formula furnishing these inputs remain in the article. The Lean proof derives the multivertex estimates and the version with a fixed endpoint. It assumes no statistical information on prime hits, edges, counts or extremes.

## Proof guide

1. `Surface.four_factors`, `Sylvester.root_product` and `Surface.integral_order` evaluate the cross product and the polynomial determinant. `Surface.genus_one` gives the trace difference squared away from equality. `Family.Arithmetic.includes_p` retains the characteristic prime.
2. `Form.extend`, `Form.multiplier_det`, `Form.reciprocal` and `Form.trace_spec` treat symplectic linear algebra and the real polynomial. `Form.degree_hit`, `Form.plane_lower`, `Quadratic.balance`, `Form.frozen` and `Form.regular` lead to the local density and collision estimates.
3. `Block.kubilius` deals with the labelled word, charging a prime once. `Window.Valid.sieve`, `Study.fixed_zero`, `Study.word_variation` and `Study.fixed_variation` implement the comparison and control coincidences. `Joint.attained` gives maximal coupling. `Study.sandwich` and `Study.coupled_center` pass to the tails. Finite caps of Poisson variables preserve the required tail events.
4. `Normal.stirling_relative` compares lattice cells with Gaussian integrals using Mathlib's Stirling limit. `Regime.joint_tails` keeps the signed cubic term. `Regime.factorial`, `Falling.Mixed.inversion`, `Regime.poisson_tv` and `Regime.process_tv` treat allocations, mixed moment inversion and total variation.
5. `Tilt.System.rate` uses nearby tilts. `Study.rare_center`, `Run.uniform` and `Study.Estimates.graph` combine the low-degree variance bound with the conditional star estimate. `Run.abundance` covers both logarithmic speeds.

## A finite inequality behind the graph limits

In the notation of Lemma 8.3, let $`D`$ count successful edges, each test reading only its two endpoints. Suppose every success probability is at least $`l>0`$ and each pair of distinct incident edges has joint probability at most $`J\ge0`$. Choose one maximum-degree vertex before sampling. For each incident edge separately assume that its conditional probability given this vertex is below $`l`$ with probability at most $`\epsilon\ge0`$ over the vertex draw. For $`0<K\le M`$, the formal statement `Study.Estimates.one_center` gives

```math
\mathbb P(D\le Kl/4)\le \frac{8}{Kl}+2\epsilon+\frac{8KJ}{Ml^2}.
```

The low-degree case uses independence on disjoint vertex sets. Above the degree cutoff, Markov's inequality limits the number of weak leaves and the remaining leaf tests are independent after conditioning. The proof permits different exceptional sets for different leaves.

## Independent verification

Use Lean 4.24.0 with a built Mathlib v4.24.0 and its dependencies. Set `LEAN_PATH` to their library directories, or pass the same search list via `-MathlibPath`. Exclude previously built project modules. From this directory run either command, using PowerShell 7 or Windows PowerShell 5.1, respectively.

```powershell
pwsh -NoProfile -File ./verify.ps1 -Jobs 5 -Threads 2
powershell -NoProfile -File ./verify.ps1 -Jobs 4 -Threads 2
```

Use `-Lean` to select the compiler. Each full run starts with a new empty directory under the sibling `work` directory. The script checks the source inventory and compiles in dependency order with `--trust=0 -DwarningAsError=true`. It compares the complete report with [verify.log](verify.log) byte for byte and checks all relative digests in [files.sha256](files.sha256). Use `-HashesOnly` for the digest check alone. The maintainer option `-Refresh` regenerates both files after a successful build.

[Check.lean](Check.lean) prints definitions, statement types and the dependencies of each named proof. [Kernel.lean](Kernel.lean) reads all project declarations, including generated entries, and replays them in a fresh environment importing only the upstream libraries at trust level zero. Duplicate theorem entries must agree in parameters, type and proof. The combined foundation list is `propext`, `Classical.choice` and `Quot.sound`. See [third-party notices](../THIRD_PARTY_NOTICES.md).
