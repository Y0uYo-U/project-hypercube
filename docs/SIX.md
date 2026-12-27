# Six coins · 六枚硬币

[Home](../README.md) · [Lean](../six/SixGate.lean) · [中文](#中文导读)

![Directed cycle](six.svg)

Write a star for a bit you need not see. The certificate rule partitions all 64 inputs into eight rows of eight inputs each.

| A B C | X Y Z | Output |
|---|---|---|
| 000 | `***` | 0 |
| 111 | `***` | 1 |
| `10*` | `0**` | 0 |
| `10*` | `1**` | 1 |
| `*10` | `*0*` | 0 |
| `*10` | `*1*` | 1 |
| `0*1` | `**0` | 0 |
| `0*1` | `**1` | 1 |

**Why three?** Two fixed vertices still allow a nonconstant triangle with the selected edge bit free. Two fixed edge bits allow both constant triangles. With one vertex fixed, two descents remain possible, and at least one of their edge bits is free.

**Why 3.25?** Read A. If it is 1, read B. Otherwise read C. Half the time this finds the descent. Otherwise read the last vertex. Read the selected edge bit whenever the triangle is nonconstant. The mean is $2+1/2+3/4=13/4$. This strategy establishes an upper bound.

For the matching one-level lower bound, a partial position records each bit as unknown, zero or one. Its optimal remaining cost is zero for a constant answer. Otherwise minimize one plus the average of the two child costs over every possible next bit. [Exact arithmetic](../six/six.py) checks the game on a state space of $3^6=729$ positions.

**Why does the gap survive nesting?** A certificate must fix the outputs of at least three independent blocks, or the free blocks can complete the outer game in two different ways. Applying the table recursively attains this bound. For search, multiplying the costs of a sequential algorithm gives only an upper bound. The [formal proof](../six/SixGate.lean) also tracks partial progress in unfinished blocks. The target is an expected progress increase at most $(4/13)^h$ per query, from zero to one for an exact answer. That lower bound allows arbitrary interleaving. This is a guide to the proof, not a derivation of the progress inequality.

## 中文导读

星号表示不用看的位置。上表八行，每行包含八种输入。你可以试着固定两个位置。只固定顶点，还能让三角形不全相同，让选中的边保持自由；只固定边，三个顶点仍可全为 0 或全为 1；各固定一个，还有至少一条可能被选中的边没有被固定。所以证明至少需要三位。

先看 A。若为 1 就看 B，若为 0 就看 C。一半的机会立即找到下降沿，否则再看第三个顶点。四分之三的情形还要读一条边。平均成本就是 $2+1/2+3/4=3.25$。

为何不能再省？单层可以[逐个状态计算](../six/six.py)。每个位置有未知、0、1 三种状态。答案已经确定时，剩余成本为零。否则，逐一尝试下一步能翻的每张牌，把两种结果的剩余成本取平均再加一，选其中最小的值。

递归时，少于三个子局给出确定输出，就能独立补全其余子局得到两种不同答案。证明宽度因此逐层乘三。顺序求解能给出查询成本上界，但要证明最优，还必须限制在不同子局来回切换的策略。[形式化证明](../six/SixGate.lean)把没有完成的调查也计入进度，证明每次查询的平均进度增量至多为 $(4/13)^h$。精确求解要从零走到一。这段导读省略了进度不等式本身的推导。
