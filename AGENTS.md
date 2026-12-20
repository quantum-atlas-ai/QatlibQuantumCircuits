# AGENTS.md

<!-- qatlib-domain-batch:begin -->
## Qatlib 领域定理库

**快速迭代，主线尚不稳定。** 在独立工作树中复用缓存，只编译改动模块。局部测通并完成评审后直接快进推送 `main`，不开 PR，不等 CI。主线报错直接修复。

- 只收作者在固定版原文中明确提出的原创数学结果。背景引用、顺带提及和自行推演的结论不立项。复核旧 D 先核对原文，范围更正与补证分开记。逐条核查原文，将理论错误、证据和影响范围记在本仓 Paper 的 `errata`。反例、修正版与原命题分开交付。
- 推送前评整篇和每条 Claim，目标 A，B/C 写清缺口，D 不计证明交付。独立成果可先入主线，保留未完义务。
- 精确导入，只直接依赖 Qatlib。主线分别检查 Metadata v4、Lean 编译与传递公理。公理限 `propext`、`Classical.choice`、`Quot.sound`。无需消费者示例或测试套件。
- 按[本仓技能](.agents/skills/qatlib-paper-library/SKILL.md)维护可复现的发行标签与论文页。内部批量维护使用 [qatlib-domain-batch](https://github.com/quantum-atlas-ai/qatlib-dev/tree/main/.agents/skills/qatlib-domain-batch)。
<!-- qatlib-domain-batch:end -->
