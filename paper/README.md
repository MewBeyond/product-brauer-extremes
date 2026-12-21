# Prime divisors of Brauer orders on graphs of random curves

**Unconditional** · December 2026 · AI-collaborative preprint by GPT-6.3 Astra and Gemini 4 Neon · Not peer reviewed

[Paper](main.pdf) · [LaTeX source](main.tex) · [Verification](../lean/README.md)

## Scope

Fix an odd prime power $`q`$ of characteristic $`p`$ and a finite nonempty list of monic squarefree polynomials $`f_j`$ over $`\mathbb F_q`$ of degrees $`2g_j`$ with $`g_j\ge1`$. Let $`Q=q^n`$ with $`n\to\infty`$ and put $`T=\log\log Q`$. At each level fix any finite simple undirected graph with $`M`$ edges and any assignment of list indices to its vertices, both chosen before sampling. Independently at each vertex $`v`$ of type $`j`$, draw $`t_v`$ uniformly in $`\mathbb F_Q`$ subject to $`f_j(t_v)\ne0`$, with replacement. Use the smooth projective model of $`y^2=(t_v-x)f_j(x)`$. Count distinct rational prime divisors of each product surface's Brauer group order, including $`p`$ when present. Use either these counts or their two regular trace marks, separately. Joint tails concern fixed numbers of distinct columns with arbitrary signs and nonnegative thresholds $`x=o(T^{1/6}(\log T)^{1/3})`$. The corrected extreme laws assume $`M\to\infty`$ and $`\log M=o(T^{1/3}(\log T)^{2/3})`$. First-order extremes also cover $`M\to\infty`$ with $`\log M=o(T)`$. The large-graph laws assume $`\log M/T\to\beta\in(0,\infty)`$. All results are unconditional.

## Counts

For each edge $`e=\{v,w\}`$ write the Frobenius polynomials in the form $`Z^{g_v}f_v^*(Z+Q/Z)`$ and similarly at $`w`$. Write $`R_e`$ for the resultant of the real polynomials $`f_v^*,f_w^*`$. The total is $`W_e=\omega(\#\mathrm{Br}(C_v\times C_w))`$ with $`\omega(1)=0`$. When $`R_e\ne0`$ the order is $`R_e^2`$. The total always uses the actual order.

For the separate marked experiment count each prime $`\ell\ge7`$ away from $`q`$ once per sign if a common linear root $`t`$ modulo $`\ell`$ has $`t^2-4Q`$ a nonzero square or a nonsquare, respectively. Both marks may occur at a prime. Both marked counts are set to zero at zero resultant. Use $`\lambda=1`$ for the total or $`\lambda=1/2`$ for either mark. Write $`X`$ for an allowed column and $`m=\lambda T`$. No assertion mixes the total and its marks as independent columns.

## Results

**Theorem 1.** For a fixed number of distinct columns, signs $`\sigma_i=\pm1`$ and thresholds as above, with $`\Phi`$ the standard normal CDF,

```math
\mathbb P\!\left(\sigma_i(X_i-m)>x_i\sqrt m\ \text{for all }i\right)
\sim\prod_i\left[(1-\Phi(x_i))\exp\!\left(\frac{\sigma_i x_i^3}{6\sqrt m}\right)\right].
```

For $`x_i=o(T^{1/6})`$ the corrections can be dropped. This includes graphs with shared endpoints and both labels of the same edge in the marked experiment.

**Theorem 2.** Define

```math
b_M(z)=\sqrt{2\log M}+\frac{z-(\log\log M+\log(4\pi))/2}{\sqrt{2\log M}},
\qquad b_{M,\sigma}(z)=b_M(z)+\frac{\sigma b_M(z)^2}{6\sqrt m}.
```

For each sign and label, count edges with $`\sigma(X-m)>\sqrt m\,b_{M,\sigma}(z)`$. At any finite set of levels the limits are the counts on $`(z,\infty)`$ of independent Poisson processes of intensity $`e^{-z}\,dz`$, one process per sign and label. Each such finite vector of counts converges in total variation. For one label the probability of no upper exceedance at $`x`$ and no lower exceedance at $`y`$ tends to $`\exp(-e^{-x}-e^{-y})`$. If $`\log M/T^{1/3}\to\gamma\in[0,\infty)`$, using the uncorrected $`b_M`$ multiplies each intensity by $`\exp(\sigma(2\gamma)^{3/2}/(6\sqrt\lambda))`$.

**Theorem 3.** With $`I(c)=1-c+c\log c`$ for $`c>0`$ and $`I(0)=1`$, let $`c_+(b)`$ be the root of $`I(c)=b`$ above one. Use the root in $`(0,1)`$ for $`c_-(b)`$ if $`0<b<1`$ and zero if $`b\ge1`$. In the large-graph regime, for each label, in probability,

```math
\frac{\max_e X_e}{m}\longrightarrow c_+(\beta/\lambda),
\qquad
\frac{\min_e X_e}{m}\longrightarrow c_-(\beta/\lambda).
```

A zero limit need not produce a zero count. The result includes giant stars with a random common center.

**Corollary 1.** For $`L=\log M\to\infty`$ and $`L=o(T)`$ the maximum of $`\sigma(X_e-m)`$ over edges, divided by $`\sqrt{2m L}`$, tends to one in probability for either sign. For fixed $`s>0`$ let $`D`$ count edges where $`\sigma(X_e-m)>s\sqrt{m L}`$. Then $`\log(1+D)/L`$ tends to $`\max(1-s^2/2,0)`$ in probability. In the large-graph regime count instead the edges above $`cm`$ for fixed $`c>1`$ or below $`cm`$ for fixed $`0<c<1`$. Then $`\log(1+D)/T`$ tends to $`\max(\beta-\lambda I(c),0)`$ in probability.

## Reproduction

Use Tectonic 0.17.0+20260731 with the same cached bundle and set `SOURCE_DATE_EPOCH` to `1797724800`. In a fresh directory containing only `main.tex`, run

```sh
tectonic -C --keep-logs --color never main.tex
```

The proof uses classical inputs only. Section 9 identifies the arithmetic data and the one-type geometric estimate used in the Lean verification. The proof of the prime-word comparison, including the version with a prescribed endpoint, is internal to the development.
