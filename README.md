# Prime Divisors of Brauer Orders on Graphs of Random Curves

> **状态声明 / Status:** 本仓库为 AI 协作研究预印本及配套 Lean 4.24.0 形式化开发，**尚未经过同行评审**。本工作全部结论均为**纯无条件定理（Unconditional）**，仅依赖经典算术几何与解析工具（Milne、Yui 含 1987 勘误、Geisser、Hall、Kowalski、Deligne 界），**不依赖** `P1–P4`、`V`、`R` 或任何 2026 年 12 月预印本假设。
>
> *AI-collaborative research preprint and companion Lean 4.24.0 formalization (**not peer reviewed**). All mathematical results are **completely unconditional**, relying solely on classical theorems (Milne, Yui with 1987 erratum, Geisser, Hall, Kowalski, Deligne) with **no** dependence on `P1–P4`, `V`, `R`, or any December 2026 preprint.*

---

## 论文与源码 / Paper & Artifacts

* **论文 PDF（15 页 A4，Tectonic 零警告复现）**：[paper/main.pdf](paper/main.pdf)
* **论文 LaTeX 源码与编译说明**：[paper/main.tex](paper/main.tex) · [paper/README.md](paper/README.md)
* **Lean 4.24.0 形式化总览与核验入口**：[lean/README.md](lean/README.md) · [lean/Conventions.lean](lean/Conventions.lean) · [lean/verify.ps1](lean/verify.ps1) · [lean/verify.log](lean/verify.log)
* **第三方许可说明**：[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)

---

## 核心结果 / Main Results

**共同适用范围 / Common Scope：** 固定特征 $`p`$ 的奇素数幂 $`q`$，以及有限非空首一无平方因子多项式列表 $`f_j \in \mathbb{F}_q[x]`$（次数 $`2 g_j`$，$`g_j \ge 1`$）。令 $`Q = q^n`$（$`n \to \infty`$）与 $`T = \log\log Q`$。在每层预先确定任意有限简单无向图 $`\mathcal{G}_Q`$（边数 $`M`$）与顶点类型分配 $`v \mapsto j(v)`$（抽样前选定）。对每个顶点 $`v`$ 独立有放回地从 $`\{t \in \mathbb{F}_Q : f_{j(v)}(t) \ne 0\}`$ 均匀抽取 $`t_v`$，取 $`C_v: y^2 = (t_v - x) f_{j(v)}(x)`$ 的光滑射影模型。

对每条边 $`e = \{v, w\}`$，写 Frobenius 特征多项式为 $`Z^{g_v} f_v^*(Z + Q/Z)`$ 与结式 $`R_e = \mathrm{Res}(f_v^*, f_w^*)`$，定义 $`W_e = \omega(\#\mathrm{Br}(C_v \times_{\mathbb{F}_Q} C_w))`$（不同有理素因子个数，包含特征素数 $`p`$，$`\omega(1) = 0`$；当 $`R_e \ne 0`$ 时有 $`\#\mathrm{Br} = R_e^2`$）。对分色实验（与总计数分开进行，不混作独立列），当 $`R_e \ne 0`$ 时统计素数 $`\ell \ge 7, \ell \nmid q`$ 中存在共同线性根 $`t \in \mathbb{F}_\ell`$ 且 $`t^2 - 4Q`$ 为非零平方（$`W_e^+`$）或非平方（$`W_e^-`$）的素数个数（$`R_e = 0`$ 时置零）。令 $`\lambda = 1`$（总计数）或 $`\lambda = 1/2`$（分色），$`m = \lambda T`$，$`H = T^{1/3}(\log T)^{2/3}`$，$`\overline{\Phi}(x) = 1 - \Phi(x)`$。以下全部结论**无条件成立**，且对匹配图、完全图与巨型星形图等任意图拓扑一致：

* **Theorem 1（带符号三次修正的联合中偏差相对尾界 / Joint tails）**：对任意固定 $`k \ge 1`$ 个互异列 $`X_1, \ldots, X_k`$（可共享顶点，含分色实验同边两色）、任意符号 $`\sigma_i \in \{\pm 1\}`$ 及非负阈值 $`\max_i x_i = o(\sqrt{H}) = o(T^{1/6}(\log T)^{1/3})`$，一致有

```math
\mathbb{P}\bigl(\sigma_i (X_i - m) > x_i \sqrt{m} \text{ for all } i\bigr)
\sim \prod_{i=1}^k \left[\overline{\Phi}(x_i) \exp\!\left(\frac{\sigma_i x_i^3}{6\sqrt{m}}\right)\right].
```

  当 $`\max_i x_i = o(T^{1/6})`$ 时指数修正可省去，且任意固定列族标准化后联合收敛到独立标准正态分布。

* **Theorem 2（双侧 Poisson 过程与 Gumbel 极值律 / Two-sided extremes）**：令

```math
b_M(z) = \sqrt{2\log M} + \frac{z - (\log\log M + \log(4\pi))/2}{\sqrt{2\log M}}, \qquad
b_{M,\sigma}(z) = b_M(z) + \frac{\sigma b_M(z)^2}{6\sqrt{m}},
```

  并记 $`N_{a,\sigma}(z)`$ 为满足 $`\sigma(X_{e,a} - m) > \sqrt{m}\, b_{M,\sigma}(z)`$ 的边数。当 $`M \to \infty`$ 且 $`\log M = o(H)`$ 时，任意有限组阈值上的超限计数向量在**总变差距离**下联合收敛到相互独立、强度为 $`e^{-z}\,dz`$ 的 Poisson 点过程计数；特别地，对单标记及固定 $`x, y \in \mathbb{R}`$，

```math
\mathbb{P}\bigl(m - \sqrt{m}\, b_{M,-1}(y) \le \min_e X_{e,a} \le \max_e X_{e,a} \le m + \sqrt{m}\, b_{M,1}(x)\bigr) \longrightarrow \exp(-e^{-x} - e^{-y}).
```

  在临界尺度 $`\log M / T^{1/3} \to \gamma \in [0, \infty)`$ 下，若用未修正阈值 $`b_M`$，各强度精确乘以方向因子 $`\exp(\sigma (2\gamma)^{3/2} / (6\sqrt{\lambda}))`$（特别地 $`\log M = o(T^{1/3})`$ 时普通高斯阈值原样适用）。

* **Theorem 3（涵盖巨型星形图的大图极值律 / Large graphs）**：令 $`I(c) = 1 - c + c\log c`$（$`c > 0`$），$`I(0) = 1`$，记 $`c_+(b) > 1`$ 与 $`c_-(b) \in (0, 1)`$（$`b \ge 1`$ 时 $`c_-(b) = 0`$）为 $`I(c) = b`$ 的根。当 $`\log M / T \to \beta \in (0, \infty)`$ 时，对所选实验的全部标记同时依概率成立

```math
\frac{\max_e X_{e,a}}{m} \longrightarrow c_+(\beta/\lambda), \qquad
\frac{\min_e X_{e,a}}{m} \longrightarrow c_-(\beta/\lambda)
```

  （当 $`\beta \ge \lambda`$ 时下限趋于 $`0`$ 指归一化最小值，不声称存在计数值为零的边）。证明通过统一的有限图不等式（Lemma 8.3）同时覆盖低度图的独立方差界与大星形图的典型中心条件独立倾斜。

* **Corollary 1（中间尺度极值与超限边数对数丰度 / Intermediate sizes & abundance）**：当 $`L = \log M \to \infty`$ 且 $`L = o(T)`$ 时，$`\max_e \sigma(X_{e,a} - m)/\sqrt{2 m L} \to 1`$ 依概率成立，且超限边数 $`D`$ 满足 $`\log(1 + D)/L \to (1 - s^2/2)_+`$；在大图区间 $`\log M / T \to \beta`$，超限边数 $`D`$ 满足 $`\log(1 + D)/T \to (\beta - \lambda I(c))_+`$。

---

## Lean 4.24.0 独立复现与校验摘要 / Lean 4.24.0 Verification

* **工具链**：Lean `4.24.0` + Mathlib `v4.24.0`，全部模块在干净空目录中以 `--trust=0 -DwarningAsError=true` 从源码编译。
* **规模与覆盖**：**253** 个 Lean 源文件（**18,322** 总行；**251** 个证明模块含 `Conventions.lean`、**419** 条其他具名声明、**1,145** 份具名证明依赖清单、**3,002** 条独立声明与 **2,125** 条定理条目内核重放），**0** 个 `sorry` / `admit` / 自定义 `axiom` / `native_decide` / `unsafe` / 警告。
* **全局基础公理**：全部 3,002 条重放声明合集仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
* **算术边界说明**：Lean 形式化仅将经典算术几何单点接口作为外部参数（配对 Weil 根与未化简 Artin–Tate 乘积、单类型单模数特征多项式不变测试的有限层等分布误差 $`C d^C/\sqrt{Q}`$），在内核中**完整证明**了四因子交叉乘积与 Sylvester 行列式根乘积结式定理（推出 $`\#\mathrm{Br} = R_e^2`$、属一公式与分色公共根等价）、任意退化子空间的 Witt 等距延拓、从辛相似变换行列式与互反性直接构造局部实迹多项式 $`f_F^*`$、非退化辛平面计数与共端点 $`O(\ell^{-2})`$ 碰撞界、支持任意字母表与固定一端的带标记 Kubilius 筛（`Block.kubilius`）、最大 Poisson 耦合与指数误差矩、Stirling 三次修正相对尾界、多档下降阶乘矩反演与任意有限阈值集的总变差过程收敛（`Regime.process_tv`），以及统一低度与大星形图的有限图不等式（`Study.Estimates.one_center`）、大图与中间规模极值及超限丰度（详见论文第 9 节与 [lean/README.md](lean/README.md)）。

独立复现命令（在 `lean/` 目录下，将 `LEAN_PATH` 或 `-MathlibPath` 指向已编译的 Mathlib `v4.24.0` 及其依赖库目录）：

```powershell
# PowerShell 7
pwsh -NoProfile -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Jobs 5 -Threads 2

# Windows PowerShell 5.1
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Jobs 4 -Threads 2
```

校验脚本自动检查全部 **258** 个文件的相对 SHA-256 清单、在临时空目录以 `--trust=0 -DwarningAsError=true` 编译全部 251 个证明模块、运行 [Check.lean](lean/Check.lean) 与 [Kernel.lean](lean/Kernel.lean) 零信任重放，并逐字节比对 [verify.log](lean/verify.log)。

---

## 协作说明 / Credits

本仓库的 15 页 A4 论文与 253 个 Lean 4.24.0 源文件（18,322 行，1,145 条核验证明，3,002 条内核重放声明）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。

*Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: a 15-page A4 preprint and 253 Lean 4.24.0 source files (18,322 lines, 1,145 audited proofs, 3,002 kernel-replayed declarations).*

---

## License

MIT License. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
