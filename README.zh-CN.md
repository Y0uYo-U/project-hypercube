# Project Hypercube

**均匀分布下的布尔函数复杂度**

[English](README.md) · [研究故事](docs/STORY.md#从记忆到六枚硬币) · [六枚硬币的证明](docs/SIX.md#中文导读) · [复现指南](docs/REPRODUCE.md#中文说明) · [相关工作](docs/PRIOR_WORK.md#中文索引) · [AI 参与说明](docs/AI.md#中文说明)

如果有人能用三条信息证明答案，你自己找答案要看几条？我们把每个输入都看成一枚独立的公平硬币，并事先约定一套证明规则，每种牌面恰好对应其中一份证明。

## 六枚硬币

![A、B、C 顺时针排列，三条有向边上分别放着 X、Y、Z。](docs/six.svg)

如果 A、B、C 相同，就输出它们的共同值。否则，沿箭头找到唯一一条从 1 到 0 的边，输出边上的数字。例如 A 为 1、B 为 0 时，无论 C 是什么，答案都是 X。

按规则展示答案，每次恰好需要三枚。自己从头寻找，即使采用最优策略，平均也要看 **3.25 枚**。

接着，把每一枚硬币换成一局独立的同类游戏。从第零层的一枚硬币出发，第 $h$ 层的最小平均划分宽度和最优精确查询成本分别为

$$
\mathrm{sc}(G^h)=3^h, \qquad a(G^h)=(13/4)^h.
$$

两者之比 $(13/12)^h$ 可以超过任意给定的倍数。即使允许算法在没有完成的子游戏之间自由切换，结论仍然成立。这对应 [Köhler-Schindler 和 Steif 预印本 v1](https://arxiv.org/abs/2408.12995v1) 第 5.2 节末的问题。

[单文件证明](six/SixGate.lean) · [四条声明及公理记录](six/lean.txt) · [单层计算](six/six.py)

## 其他研究

$D$ 表示所给划分的共同宽度。前两行针对独立公平输入上的平衡函数族，允许平均错误率至多 $1/3$，也允许将多棵决策树作有限随机混合。

| 结果 | Lean 源码 |
|---|---|
| 两种构造均达到期望查询下界 $\Omega(D^{1.14})$ | [显式逐字构造](library/Hypercube/Words.lean) · [共享地址](library/Hypercube/Exponent.lean) |
| 期望查询下界 $\Omega(D^{1.155})$ | [七位构造](library/Hypercube/SevenPower.lean) |
| 平均划分成本与局部见证成本之比 $\mathrm{sc}/\ell\ge(196/195)^h$ | [局部集](library/Hypercube/LocalSet.lean) |
| 另一个函数族上，$\ell\le4$ 而 $\mathrm{sc}$ 无界 | [稀释构造](library/Hypercube/DiluteGap.lean) |
| 猜想 8.1 有反例。问题 8.1 中三位全等函数的最小正掩码阈值为 $k=3$ | [反例](library/Hypercube/Counter.lean) · [阈值](library/Hypercube/SmallMasks.lean) |
| 问题 7.3、7.4 的两级预览模型中，$1/2<p<1$ 时两个最大值均为 $2p-1$ | [临界费率](library/Hypercube/Extremum.lean) |

[形式化覆盖范围](library/docs/CLAIMS.md) · [有限计算](library/docs/COMPUTATIONS.md) · [核验清单](library/Audit.lean)

## 当前状态

Harry 发起并组织了研究，负责维护仓库。AI 深度参与了数学发现、证明推导、代码编写及复核。项目仍待独立人类数学审阅，尚未确认学术首创性。论文和仍待核查的独立推广不在此版本中。

## 许可证

在项目有权授权的范围内，仓库中的代码、测试、文档（含 STORY）与插图统一采用 [Apache License 2.0](LICENSE)。第三方材料沿用各自的许可条款。来源与适用范围见 [NOTICE](NOTICE)。

软件版本 0.1.0
