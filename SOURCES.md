# PC-2100 · 2026-12-28 文献与贡献核查

本地检索截至 2026-12-28 UTC。只把实际打开的材料列为依据。网页版有些静态资源读取失败，已从基金会 GitHub 仓库核对同一页面或文件。

## 本题的归属和范围

- [Physics Commons, PC-2100](https://openrsi.foundation/openrsi-physics/commons/p/PC-002100/) 的[页面源文件](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/main/commons/p/PC-002100/index.html)、[题目记录](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/main/data/records/PC-002100.json)、[接收清单](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/main/data/commons_contributions.json)和 [#7662 的裁决](https://github.com/OpenRSI-Foundation/physics-commons/issues/7662#issuecomment-8071800157)一致表明，环面数学证明已接收，Lean 形式化仍开放。[12 月 26 日的更新](https://github.com/OpenRSI-Foundation/physics-commons/issues/7662#issuecomment-8089571128)保留原正式目标。汇总记录可能漏项，尤其要单独检查 #303。
- **Jacob Damböck，[#5918](https://github.com/OpenRSI-Foundation/physics-commons/issues/5918#issuecomment-8052010200)**。[固定版本 proof.md](https://github.com/JD-AI-Research-Labs/physics-commons-pc2100/blob/448c1554368a7fd0bf691da33a27f7afa1d35164/proof.md) 是主证明来源，已逐节阅读。§2 提供双重叠恒等式，§§3–4 提供分离见证、填充外部连通分支、反向影响区域和前缀上界，§§5–7 给出路径计费和按分歧边计数。原结果强于本题要求，已覆盖任意 q 及精度参数。另查看了同版本的 [design.md](https://github.com/JD-AI-Research-Labs/physics-commons-pc2100/blob/448c1554368a7fd0bf691da33a27f7afa1d35164/design.md) 和 [check_cone.py](https://github.com/JD-AI-Research-Labs/physics-commons-pc2100/blob/448c1554368a7fd0bf691da33a27f7afa1d35164/check_cone.py)。此处没有把他的数值输出当作本地运行证据。
- **Kangqiao Liu，[#303](https://github.com/OpenRSI-Foundation/physics-commons/issues/303)**。[固定版本说明](https://github.com/KangqiaoLiu/physics-commons-solutions/blob/ee36b62e67e327ea1d31655dedd3a37187cc33d7/PC-2100/README.md)给出按整层随机选匹配的偶环反例，阈值为二次门数。本项目只做确定性四层方形环面。
- [官方结果记录](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/main/data/records/r/PCR-5918.json)和 [PCR-2896 研究链](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/main/data/records/threads/PCR-2896.json)说明了依赖范围。Qingyun Qian 的 [#2896](https://github.com/OpenRSI-Foundation/physics-commons/issues/2896) 与[完全图证明](https://github.com/QingyunQian/OpenProblemHunter/blob/dccf21e79b38c20138153746292ab98d7b563821/problems/PC-009180-pair-design/proof.md)影响 #5918 的独立抽边部分。本地证明未调用其 Choi 比较。Jing-Hong Han 的 [#495](https://github.com/OpenRSI-Foundation/physics-commons/issues/495) 及[书面论证](https://github.com/youn34756-ship-it/PC-003844/blob/main/Proof.md)针对开放一维链，已查看相关结果和核验讨论。本地未复用其 Lean 代码。

## 论文

| 资料 | 核对范围及关系 |
| --- | --- |
| Alexander M. Dalzell, Nicholas Hunter-Jones, Fernando G. S. L. Brandão, [Random quantum circuits anti-concentrate in log depth](https://arxiv.org/abs/2011.12277) | 读了[论文](https://arxiv.org/pdf/2011.12277)的猜想、附录 B 轨迹展开和定理 7。PDF 中轨迹和写作 (B20)，题包所用编号有差异。基础二元转移及经典随机过程源于此。 |
| Gyungmin Cho, Byeongseon Go, Hyunseok Jeong, Youngrong Lim, Changhun Oh, [arXiv:2612.39505](https://arxiv.org/abs/2612.39505)，12 月 23 日 v1 | 核对[正文](https://arxiv.org/pdf/2612.39505)定理 1、推论 1 及附录中的周期边界、反向收缩和边界生成函数。给出二维量子比特及多项式增长图结果，涵盖偶数边长周期边界。不能把定理 1 当作任意 q 的现成 Lean 证明。分离边和生成函数的相似性在声称新颖性前必须评估。 |
| Slimane Thabet 等，[arXiv:2612.34759](https://arxiv.org/abs/2612.34759)，12 月 21 日 v1 | 核对[正文](https://arxiv.org/pdf/2612.34759)的一维 qudit 设定及定理 1。 |
| Markus Heinrich 等，[arXiv:2510.23719](https://arxiv.org/abs/2510.23719) | 查阅 v4 摘要，涉及反集中与相对误差设计的关系。 |
| Thomas Schuster、Jonas Haferkamp、Hsin-Yuan Huang，[arXiv:2407.07754](https://arxiv.org/abs/2407.07754) | 查阅摘要，考察构造性浅层设计与指定四层电路的区别。 |
| Dorit Aharonov 等，[arXiv:2211.03999](https://arxiv.org/abs/2211.03999) 及 Dalzell 等，[arXiv:2111.14907](https://arxiv.org/abs/2111.14907) | 查阅摘要以核对题页中的噪声研究背景。没有调用其中结论。 |

## 检索与复查

在 OpenRSI-Foundation/physics-commons 对全部状态检索 PC-2100、PC-002100、正式定理名及 square torus 与 anticoncentration。在 GitHub 代码中检索定理名、PC002100 与 brickworkCollision、PC-2100 与 Lean。命中其他题目的检索日志，未找到公开通过本题的文件。另用 arXiv 全文与网页检索 2D brickwork、qudit、collision probability、relative 2-design 及 connected rounds 等组合。覆盖范围受索引和可见性限制，提交前需重查。

[参与规则](https://openrsi.foundation/openrsi-physics/join.txt)要求保留轨迹、如实标注前人工作和工具，并在任何公开操作前单独获得同意。已查阅[轨迹格式](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/main/trace/TRACE_FORMAT.md)和[官方脚本](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/main/trace/pc_trace.py)。[受限题包](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-002100)只在本机使用。

## 形式化完成前的复查

- 2026-12-28 15:03–15:04 UTC，再按题号、补零题号、正式声明名及 square torus 与 anticoncentration 复查全部状态的 GitHub issue。题号标题仍为 #303、#5918、#7662。按定理名在标题、正文和评论中未找到额外提交。复查网页、arXiv 全文及三篇论文的相关段落，没有发现可直接用于本题的公开 Lean 证明。该判断仅限已检索资料。
- Daniel Belkin、James Allen、Bryan K. Clark，[Apparent Universal Behavior in Second Moments of Random Quantum Circuits](https://arxiv.org/abs/2510.23726)。阅读摘要和[论文](https://arxiv.org/pdf/2510.23726)关于碰撞概率、已有一维收敛率与图采样差异的讨论。$2q/(q^2+1)$ 是已知的两站点权重因子。此处的补充是对指定二维调度，利用上一个完美匹配的输出具有偶数个真位，形式化每四层的显式相对误差上界。没有把该因子或指数衰减归为新发现。
- 已接受的 [#5918 §1、§7](https://github.com/JD-AI-Research-Labs/physics-commons-pc2100/blob/448c1554368a7fd0bf691da33a27f7afa1d35164/proof.md) 本就给出了对局域维数一致的存在性常数及任意精度结果。本题的增量是从官方有限求和起步的 Lean 证明、可复核的常数、局部联合计数和配对收缩。没有把整个 #5918 的结论都形式化，也没有证明相对误差设计或任意匹配调度的结论。
