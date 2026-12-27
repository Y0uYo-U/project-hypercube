# Prior work and attribution

[Home](../README.md) · [中文索引](#中文索引) · [Formal coverage](../library/docs/CLAIMS.md)

The references below explain where the questions, techniques and combinatorial examples enter. They do not establish priority for the remaining claims. The question numbers follow the first preprint version.

## Problems and measures

The cycle in [the six-bit example](../six/SixGate.lean) uses the descent partition of Example 2.4. Section 5.2 asks about gaps between distributional measures. Sections 7–8 discuss partial information and composition. See [Köhler-Schindler and Steif, *A study of distributional complexity measures for Boolean functions*, v1](https://arxiv.org/pdf/2408.12995v1).

The uniform average partition objective in [Measures.lean](../library/Hypercube/Measures.lean) also appears as average unambiguous certificate complexity in [Arunachalam et al., p. 13](https://arxiv.org/pdf/1809.09819v2#page=13). Here subcubes are specified by fixing coordinates.

## Simulation and constructions

- [Ben-David, Blais, Göös and Maystre, Algorithm 1, Theorem 11 and Lemma 12](https://arxiv.org/pdf/2208.12896#page=12) give an online simulation for two distributions. Conditioning on the two outputs of a balanced inner function connects that method to [the composition argument](../library/Hypercube/Compose.lean). The shared-mass simulation has this earlier precedent.
- The four-dimensional edge pattern in [Matching.lean](../library/Hypercube/Matching.lean) is equivalent up to a coordinate flip to the partition discussed in [Filmus et al., §2.8.3 and proof of Theorem 2.54](https://arxiv.org/pdf/2212.14685v4). The cost of locating a cell and the conversion to a Boolean output are separate questions.
- [Seven.lean](../library/Hypercube/Seven.lean) uses cyclic translates of a signed support at positions 0, 1, 2 and 4 and their opposites. The polynomial $-1+X+X^2+X^4$ appears in the discussion of circulant weighing matrices by [Arasu, Gordon and Zhang, p. 776](https://doi.org/10.1007/s12095-021-00492-0). The query bounds require additional analysis.

## Local witnesses and related results

[LocalSet.lean](../library/Hypercube/LocalSet.lean) represents local witnesses through conditional weights. Pointwise coverage has precedents in the query partition bound of [Jain and Klauck, Definition 15](https://arxiv.org/pdf/0910.4266v2#page=18) and in the proof-complexity setting of [Braulov, Filmus and Smal, Definition 2.1](https://arxiv.org/pdf/2612.37676#page=5). For mean witness size, a face fixing $d$ bits contributes its weight times $d2^{-d}$. The objectives and admissible objects matter when comparing these results.

Two related preprints address a finite monotone example and lower bounds for iterated three-majority, respectively. See [Graham, *A monotone counterexample to a question on distributional complexity*](https://doi.org/10.5281/zenodo.23706655) and [Shmalo, *Bounds for the revealment of iterated three-majority*](https://doi.org/10.5281/zenodo.24905454).

## 中文索引

- **问题与定义**　题号采用 Köhler-Schindler 和 Steif 预印本第一版。六位门的三角形来自例 2.4 的循环下降沿划分。平均无歧义证书复杂度的表述也见 Arunachalam 等的论文。
- **组合方法**　Ben-David 等已给出两种分布的在线模拟。可以把平衡内函数输出为 0 和 1 时的条件分布代入，理解它与本库复合论证的联系。
- **基础图案**　四维边划分与 Filmus 等文中的例子相差一次坐标翻转。七位符号行见 Arasu、Gordon 和 Zhang 的循环称重矩阵论文。基础图案已有出处，定位和查询成本需另外证明。
- **局部见证**　Jain 和 Klauck 以及 Braulov、Filmus 和 Smal 的工作都有逐点覆盖约束。比较结论时还要核对权重、优化目标和允许使用的对象。Graham 研究了有限的单调例子，Shmalo 研究迭代三多数的局部观测下界。

上方按主题提供原文和对应源码。这个索引记录已知联系，不作首创声明。
