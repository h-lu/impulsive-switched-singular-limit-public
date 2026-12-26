# 一般脉冲切换快慢系统的极大 Lyapunov 指数

*Singular limits of maximal Lyapunov exponents under arbitrary impulsive switching*  
Haibo Lu, Shanghai Institute of Technology, December 24, 2026

The [English paper](paper.pdf), [TeX entry point](paper.tex), [source comparison](SOURCE-CHECK.md) and [reproduction guide](examples/README.md) are self-contained. From the extracted directory use `make verify` and `make reproduce` with the versions below. The analytic arguments in the paper cover all admissible signals. The programs provide exact matrix data, specific enclosures, figures and finite checks.

**一般情形不能保证极限存在。** 一个固定的有理系数模式配一个固定的幂等重置，只改变脉冲时刻，就能使最大增长率随 \(\varepsilon\downarrow0\) 无穷多次变号。两种降阶的指数始终都是 \(-1\)。即使完全去掉脉冲，四个有理模式仍可产生同一聚点区间。

[完整英文论文](paper.pdf) · [LaTeX 入口](paper.tex) · [原文对照](SOURCE-CHECK.md) · [矩阵和复算](examples/README.md) · [文件校验表](MANIFEST.sha256)

## 先区分三个问题

1. **极限是否存在，等于多少。** 一般情形由定理 6.1、推论 6.2 或定理 6.4 给出完整聚点区间的两个端点。它们相等时就是所求极限，允许 \(+\infty\)。
2. **传统降阶是否精确保留指数。** 若传统指数有限，可以直接用式 (6.6) 的迹判据。在快乘积有界的情形，§5.1 还给出完全基于极限数据的范数判据。
3. **是否保留指数稳定性。** 全部充分小的参数逐个指数稳定与对参数一致指数稳定有不同量词。推论 6.7 解决前者，包括极限为零。定理 4.6 解决后者。仅看极限为零，连增长率最终为正还是为负也无法确定。

## 原文的严格负条件

沿用 [Haidar 等，§§2–3](https://arxiv.org/html/2507.02446v3#S2) 的紧模式族。快慢维数和坐标变换可随模式改变。设
\[
 \operatorname{diag}(I_{\ell_i},\varepsilon I_{d-\ell_i})P_i\dot X=\Lambda_iX,\qquad
 \Lambda_iP_i^{-1}=\begin{pmatrix}A_i&B_i\\C_i&D_i\end{pmatrix}.
\]
每个 \(D_i\) 都是 Hurwitz 矩阵，即所有特征值的实部严格为负。区间右端施加离开模式的 \(R_i\)。每条信号在有界时间内的标记数有限，所有信号之间没有统一的切换次数上界或最小驻留时间。允许相邻标记区间使用同一标签，依据是[原文图 1](https://arxiv.org/html/2507.02446v3#S7.SS2)和[脉冲 Berger–Wang 公式 §1.1](https://arxiv.org/pdf/2507.02434#page=3)。允许从此不再切换。原文的指数先对固定物理时间及固定参数的全部信号取上确界，再取长时间上极限。

写物理生成元为 \(F_i/\varepsilon+G_i\)，令 \(\Pi_i=\lim_{s\to\infty}e^{sF_i}\) 为慢平衡图上的投影，\(M_i=A_i-B_iD_i^{-1}C_i\)。令 \(\chi\) 表示快时间下**只在标记处**观测的最大指数，由 \(U_i(s)=R_i e^{sF_i}\) 的有限乘积给出，分母为各段快时长之和。记传统和增广指数为 \(\bar\lambda,\widetilde\lambda\)，谱横坐标为 \(\alpha\)。

[原文定理 2(ii)](https://arxiv.org/html/2507.02446v3#S3.SS4) 要求 \(\chi<0\)。取单个趋于无穷长的快区间便得 \(R_i\Pi_i=0\)，[原文备注 2](https://arxiv.org/pdf/2507.02446v3#page=12) 已指出这一点。纯重置乘积也必有界，否则任意固定总快时间下的完成乘积已无界。因此定理 1(ii) 的两项有界性在此自动满足。两种慢跳跃同时消失，交集内已有
\[
 \lim_{\varepsilon\downarrow0}\lambda_\varepsilon
 =\bar\lambda=\widetilde\lambda=a,\qquad a=\max_i\alpha(M_i).
\]
本文 §2.4 另给带一致常数的直接证明。若纯重置乘积无界，最坏范数在每个正时刻都是无穷大，\(\lambda_\varepsilon=+\infty\)。若它们有界，记 \(\theta(z)\) 为 \(F_i+zG_i\) 在快时钟上允许未结束末段的指数，则 \(\varepsilon\lambda_\varepsilon=\theta(\varepsilon)\to\theta(0)=\max(0,\chi)\)。因此 \(\chi>0\) 时指数趋向正无穷，**关键边界在 \(\chi=0\)**。

## 同一聚点区间的三个实现

记 \(\ell=\log(1/\sqrt{\varepsilon})\)，定义连续的 \(\pi\) 周期函数
\[
 P(\phi)=\max_{u\ge0}
 \left(e^{-u}|\cos(\phi+u/8)|-e^{-2u}\right).
\]
下表各例均满足 \(\bar\lambda=\widetilde\lambda=-1\)，且 \(\lambda_\varepsilon=-1/8+P(\ell/8)+o(1)\)。三例均有 \(\chi=0\)，满足 [v3 定理 1(ii)](https://arxiv.org/pdf/2507.02446v3#page=9) 的两项乘积有界性，均不满足定理 2(ii) 的严格负条件。所有输入矩阵均与参数无关。

| 论文定位 | 总维数 / 慢维数 | 允许的变化 | 已证余项 | 原坐标数据 |
|---|---|---|---|---|
| 定理 1.1、命题 3.3 | 56 / 28 | 同一流，两种幂等重置 | \(O(\varepsilon\log(1/\varepsilon))\)，另有小参数精确公式 | [oscillator.json](examples/oscillator.json) |
| 定理 1.2、附录 A | 112 / 56 | 四种流，无脉冲，共同平衡图 | \(O(\ell^{-1/2})\) | [continuous.json](examples/continuous.json) |
| 定理 B.1、命题 B.4 | 124 / 62 | 同一流，同一幂等重置，仅改变脉冲时刻 | \(O(1/\ell)\) | [timing.json](examples/timing.json) |

令 \(v_*\) 为 \((0,2\pi)\) 中 \(\tanh v\,\tan(v/8)=1/8\) 的唯一解。推论 3.4 给出聚点区间
\[
 \left[\left(\frac{\sin(v_*/8)}{2\cosh v_*}\right)^2-\frac18,\ \frac18\right].
\]
[有理数证书](examples/certificate.txt) 把左端点夹在 \(-0.123297018873169599\) 和 \(-0.123297018873169598\) 之间。沿 \(\varepsilon_j=e^{-16(j\pi+\phi)}\) 取 \(\phi=\pi/2\) 得到严格负聚点，取 \(\phi=\pi-\log(2)/8\) 得到 \(1/8\)。[相位图](figures/phase.pdf) 对应解析极限式。

产生相位的原因在于两个相反方向上的非对角项相差因子 \(\varepsilon\)。重新缩放后，损失 \(s e^{-2s}\) 和振荡增益的包络 \(\sqrt{\varepsilon}\,s e^{-s}\) 在 \(s=\ell\) 处相等。增益还带有 \(|\cos(s/8)|\) 因子。极大化所需的快时长为 \(s=\ell+O(1)\)。把这样的快区间细分，实际标记数可以随参数增长。证明的上界控制所有局部有限信号，下界只用逐个参数合法的周期信号。

单一模式尤其能区分几种检验。对每个 \(0<\varepsilon\le2^{-48}\)，在全部等间距脉冲列上取增长率上确界，结果恰为 \(-1/8\)。每周期至多有两种间距的周期率上确界也满足式 (B.1) 的 \(O(1/\ell)\) 估计。每周期的标记数及两种长度可以依赖参数。实际例子在 \(\varepsilon=2^{-70}\) 依次使用 \(2^{140}\) 个快长度 \(36\log(2)/2^{140}\)，随后一个快长度 \(\log3\)，物理时长分别乘以 \(\varepsilon\)。[该周期](examples/timing-period.txt)的增长率超过 \(0.07\)。在 \(\varepsilon=2^{-109}\)，对所有信号有 \(\lambda_\varepsilon<-1/16\)。

## 任意紧模式族的检验

以下设纯重置乘积有界。把每个区间的流和右端重置依次相乘，得完成乘积 \(Y_w\)，其物理时长为 \(t_w\)。长度零包含空乘积 \(I\)。对任意固定时长 \(T>0\) 和实数 \(b\) 定义
\[
 D_\varepsilon(T,b)=
 \sup_{0\le t_w\le T} e^{-b t_w}\frac{|\operatorname{tr}Y_w|}{d}.
\]
令 \(\lambda_-,\lambda_+\) 为小参数下的下、上极限。定理 6.1 的定量误差界只依赖维数和时长。推论 6.2 对每个 \(b\ge a\) 给出
\[
 \begin{aligned}
 \lambda_-\le b &\iff \liminf_{\varepsilon\downarrow0}D_\varepsilon(T,b)=1
                  \quad\text{对每个正整数 }T,\\
 \lambda_+\le b &\iff \limsup_{\varepsilon\downarrow0}D_\varepsilon(T,b)=1
                  \quad\text{对每个正整数 }T.
 \end{aligned}
\]
分别对符合条件的 \(b\) 取下确界即得两端点，空集的下确界取 \(+\infty\)。

- \(\bar\lambda\) 有限时，传统降阶精确保留指数当且仅当对每个固定 \(T>0\)，\(D_\varepsilon(T,\bar\lambda)\to1\)。若 \(\bar\lambda=+\infty\)，要检验全系统是否也趋于 \(+\infty\)，充要条件为 \(D_\varepsilon(1,0)\to+\infty\)。
- 定长检验保留任意多个标记。只允许固定个数的跳跃会漏掉式 (6.6) 后所举的增长机制。定理 6.1 同时给出由独立模式谱横坐标与归一化迹算出的 \(b_\varepsilon(T)\)，有 \(0\le\lambda_\varepsilon-b_\varepsilon(T)\le C_d/T\)。
- §6.2–6.6 另给代数形式。取 \(I_n=[1/(n+1),1/n]\)。构造 6.3 将快时间 \(m^2\) 分为 \(N=m^{4d^2+2}\) 格，流用 \(I+(m^2/N)(F_i+zG_i)\)，用 \(\mathcal G_m(z)\) 表示合法网格乘积的最大范数。每次离开模式的重置必须保留，格间还允许任意纯重置串。定理 6.4 在 \(m=n\) 时用式 (6.11) 逼近 \(\theta(z)/z\)，在 \(I_n\) 上一致误差为 \(O(\log n/n)\)。物理时长 \(zn^2\) 和快时长 \(n^2\) 均随层数增加而趋于无穷。参数连续性保证两端点之间每一个值都是聚点。
- 最终严格稳定的充要条件为
\[
 \exists n_0\ \forall n\ge n_0\ \exists m\ge n\quad
 \max_{z\in I_n}\mathcal G_m(z)\le1/4.
\]
  最终严格正增长把最后一项换成 \(\min_{I_n}\mathcal G_m>m^{2d^2}\)。若传统系统本身不指数稳定，要检验所有小参数下都不指数稳定，条件为对每个充分大的 \(n\) 及每个 \(m\ge n\)，\(\min_{I_n}\mathcal G_m\ge1/2\)。若使用有限复位串 \(\mathcal G_{m,k}\)，负号分支对每个足够大的 \(n\) 要有同一个 \(m\ge n\) 对全部 \(k\) 成立，正号分支只需某对 \(m\ge n,k\) 覆盖整个 \(I_n\)。详见推论 6.7。常数与衰减率在这里可以依赖参数。

## 何时可以只用极限数据

若 \(U_i(s)\) 的全体有限乘积有界，定理 1.3、4.3、4.6 给出有限极限及关系
\[
 a\le\bar\lambda\le\widetilde\lambda\le\lambda_* .
\]
§5.1 依次对同一个空间上的范数增加约束，所得允许增长率的下确界分别是这三个指数。传统系统只控制平衡图上的慢流及其重置。增广系统还允许用零物理时长插入任意快转移。全系统还必须控制保持范数的长快运动上慢生成元的一阶累积。式 (4.14) 用一个 Lipschitz 函数把最后一项改写为单区间不等式。在每个 \(b>\bar\lambda\) 都能满足最后一组条件，等价于精确保留指数。在某个 \(a\le b<0\) 能满足它们，等价于所有小参数共享一组指数衰减常数。快乘积无界时任何有限增长率的共同估计均不成立。定理 4.7 说明何时仍可在不变商空间上逐块求极限。

- 固定分解、无重置且整个切换快子系统一致指数稳定时，定理 5.1 证明 [Automatica 2023](https://doi.org/10.1016/j.automatica.2023.111151) 的[预印本定理 9](https://arxiv.org/pdf/2205.07699#page=7) 所给周期响应下界就是极限。需要对周期平均所得矩阵再允许任意切换。例 5.2 给出 \(\bar\lambda=\widetilde\lambda=-1/2\)，而每个 \(\varepsilon>0\) 的全系统指数均为 \(1/2\)。
- 有限族结构对齐且无外加脉冲时，已有 [Lu，公开版定理 1.2、推论 2.3](https://hexagonmath.org/pdf/2612.06769v1) 的周期公式，包括模态相依速率。本文定理 5.3 在式 (5.6) 下处理紧族和有界纯复位积，给出极限 \(\beta_1\)。快乘积有界时它等于增广指数。例 5.4 给出 \(\bar\lambda=-1<\widetilde\lambda=\lambda_*=4/e-1\)。
- §2.5 指出增广指数的有限性取决于快转移在慢坐标上的可观测部分。例 2.6 是 [arXiv v3 引理 5 首项推断](https://arxiv.org/pdf/2507.02446v3#page=15) 的三维反例。式 (2.7) 的严格负结论不受影响。

## 判据的计算边界

对有限有理输入，给定网格层数和重置串长度上限后，每一步都是有限半代数问题。缺少额外假设时，完整检验包含对整数的多重量化。§7 和定理 B.1(2) 证明维数随输入变化时，即使限制为单一有理模式和一个幂等重置，下列三项仍各自不可判定。六份[实例矩阵](examples/threshold-examples/)可直接读取。

| 问题 | 给定的额外保证 |
|---|---|
| 极限是否存在 | 两个降阶指数为 \(-1/2\)，所有聚点在 \([-1/2,-1/4]\) |
| 极限是否等于传统指数 | 快乘积有界，两个降阶指数为 \(-1\)，极限在 \([-1,-3/4]\) |
| 是否对每个充分小的参数指数稳定 | 快乘积有界，两个降阶指数为 \(-1\)，已知极限为零，另一分支为最终严格正增长 |

这些结论没有判定每个固定维数的算法问题，也没有给出低复杂度的一般判定程序。[原文对照](SOURCE-CHECK.md)列明所用预印本版本和已有 DAE 成果的范围。

## 本地复算

在解压后的项目根目录运行。完整 Python 依赖版本见 [requirements.txt](requirements.txt)。编译还需要 GNU Make、latexmk、pdfLaTeX、amsart、Latin Modern、microtype、mathtools、booktabs、geometry、hyperref、PGF/TikZ 及 Poppler。对照环境使用 CPython 3.14.4 和 pdfTeX 1.40.28。跨版本的 PDF 字节和浮点输出可能不同。

```sh
make verify
make decisions
make reproduce
make portable
```

- `make verify` 核验[项目清单](MANIFEST.sha256)、稿件元数据、交叉引用及本地链接。它还直接检查九个原坐标系统，重算 [38 份有理数 Lyapunov 证书](examples/fast-lyapunov.json)，检验各模式的快矩阵。
- `make decisions` 从一对有理矩阵产生六个系统并对照散列。`make reproduce` 在空目录重建示例、证书、图和英文论文，逐字节比较并执行全部回归测试。`make critical` 可单独运行关于观测、切口和时钟的 6 项检查，详见[计算说明](examples/README.md)。
- `make paper` 编译到 `build/paper.pdf`。`make package` 对清单核对通过的材料生成本地压缩包。`make portable` 还会解压、复算并检查能否逐字节重建同一压缩包。新生成的 `artifacts/SHA256SUMS` 可用 `sha256sum --check artifacts/SHA256SUMS` 核验。

全部命令只在本地工作。计算核查限于说明中的固定数据、有限词和有理证书。全信号断言和极限定理的依据见英文稿证明。

## Reuse

© 2026 Haibo Lu. The paper, its TeX sources, figures and accompanying
exposition are available under [CC BY 4.0](CC-BY-4.0.txt).
The computational code and example data are available under
[Apache-2.0](LICENSE). The bundled outputs illustrate finite checks.
The original PDF is the reference edition.
