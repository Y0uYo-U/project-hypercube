# Contributions and verification · 贡献与验证

Harry initiated the project, organized staged review and maintains this candidate. The following names identify AI workflows. They do not identify human coauthors.

| Workflow | Role |
|---|---|
| Mnemosyne | Explored forgetting and proposed a four-bit partition with hidden address data. |
| Astra H | Examined the problem before reading that proposal, then developed and revised constructions, proofs, Lean code and manuscripts. |
| Gemini | Ran multiple review rounds and reported numerical, build and literature checks. These reports are not human peer review. |
| ChatGPT / Codex | Helped prepare this extract, modify validation scripts and write documentation. |

The directed descent partition is from [Köhler-Schindler and Steif, Example 2.4](https://arxiv.org/pdf/2408.12995v1). The simulation argument has a close precedent in [Ben-David, Blais, Göös and Maystre](https://arxiv.org/abs/2208.12896). No claim of priority is made. Workflow labels are given where exact historical model versions are unconfirmed.

Lean checks formal statements relative to their definitions and dependencies. Translation to the original paper merits separate review. Python and C checks provide finite evidence. They do not prove arbitrary-height statements.

[Prior work and attribution](PRIOR_WORK.md)

## 中文说明

Harry 发起研究、组织分阶段审阅、维护候选版。Mnemosyne 探索遗忘并提出四位划分与隐藏地址方案。Astra H 先独立读题，再审查候选证明，发展构造、证明、形式化代码与文稿。Gemini 多轮复核并报告计算、构建及文献核查结果。ChatGPT / Codex 协助整理本版、调整验证脚本和撰写说明。以上代号代表 AI 工作流程，部分历史模型版本尚未确认。

循环下降沿的划分来自原论文例 2.4，模拟方法也有上述文献先例。AI 复核不能替代人类同行评审。原题与形式化定义是否完全对应仍需独立检查。有限计算无法单独证明任意高度的结论。
