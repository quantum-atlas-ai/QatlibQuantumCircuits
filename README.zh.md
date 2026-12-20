<div align="center">

# Qatlib · 量子电路与编译

[English](README.md) · [论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumCircuits) · [论文勘误](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumCircuits&tab=errata) · [依赖与编译](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=build) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

</div>

> [!WARNING]
> **快速迭代中，尚不稳定。** 通过本地验证和逐条评审的成果会直接进入 `main`，此时整仓检查可能仍在运行。模块路径、定理陈述和证明范围都可能变化。需要复现时，请固定到已验证的提交。

近似实现一个相位门，再把它变成受控门，误差会有多大？本库研究量子门综合、硬件连通性约束和电路变换的正确性。

[论文索引](metadata/papers.json)将原文版次、Lean 声明和证明范围关联起来。复用结论前，请核对定理的前提与尚未覆盖的情形。

## 使用本库

安装 [elan](https://github.com/leanprover/elan) 后，获取本仓并进入仓库根目录。

```sh
git clone https://github.com/quantum-atlas-ai/QatlibQuantumCircuits.git
cd QatlibQuantumCircuits
```

[工具链](lean-toolchain)固定为 Lean 4.35.0，唯一直接的 [Lake 依赖](lakefile.toml)是 [Qatlib v2026.12.13](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.13)。无需下载其他领域仓。

在给定范数约束下，若辅助比特处于零态的振幅与目标单位相位相差至多 ε，受控制备的输出误差平方就不超过 ε² + 2ε。

```lean
import QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError

#check QatlibQuantumCircuits.AncillaCT12.controlled_error
```

[定理源码](QatlibQuantumCircuits/Papers/AncillaCT12/ControlledError.lean)

[比特翻转示例](QatlibQuantumCircuits/Papers/SpinOrbit20/BitFlipChannel.lean)还展示了如何换算参数。光学模型传入翻转概率，主库的共享通道传入比特保持不变的概率。

只构建此模块时，先查看依赖，再获取所需缓存，最后运行 Lake。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
python3 -B scripts/check.py cache --target QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
lake build +QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
```

## 论文与勘误

本库只收作者在固定版原文中明确提出的原创数学结论，包括表述清楚的无编号结果。每项主张及其适用维度都要有原文依据。背景引用、顺带提及的用途、数值趋势和读者自行推演的结论不列为证明目标。综述、教程和教材只用于追溯出处。

**核查论文自身的理论错误是本库的核心任务。** 我们检查假设、推导和边界情形。发现命题不成立时，在论文的 `errata` 中记录原文位置、受影响的主张、反例或推导，以及已核实的修正。证明有缺口本身不足以判定命题为假。

合入前逐条评定主张（Claim）并给出整篇评价，目标是 A（完整覆盖）。B、C 需写明部分成果及其边界。D 表示尚未证明，不能算作证明交付。复核历史 D 时，先核实作者实际断言的范围。范围更正、补证、反例与修正定理分别记录。

每篇[论文记录](metadata/papers)的 `errata` 字段保留核查结论，区分已确认、仅记录和核查无误。发现疑点时，请[提交问题](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/issues/new)，注明原文版次、页码或公式编号，并附上依据。

### 获取原文

使用 Python 3.11 或更高版本，先列出[原文清单](workflow/batch-roster.json)中默认选取的条目，再下载对应版次。下载程序会核对每个文件的 SHA-256 摘要。

```sh
python3 -m venv ../QatlibQuantumCircuits-paper-tools
. ../QatlibQuantumCircuits-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumCircuits-papers
```

## 版本与论文页

[论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumCircuits)按本仓最新的 [`vYYYY.M.N` 标签](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/tags)索引论文、定理和勘误。序号 `N` 在各仓每月独立递增。复用时固定标签或提交，`main` 可能已有后续改动。

论文专属定理位于 `QatlibQuantumCircuits/Papers/<PaperId>/`。跨论文共享的数学接口按需放入 `Concepts/` 或 `Foundations/`。每篇论文的 [Metadata v4 记录](metadata/papers)关联原始主张、Lean 声明和勘误。维护流程见[本仓技能](.agents/skills/qatlib-paper-library/SKILL.md)。

迁入的论文模块尽量保留原有声明名。导入时使用本仓模块路径，查询时以论文页给出的完整定理名为准，部分名称仍以 `Qatlib.Papers.` 开头。

## 验证

[版本记录](workflow/baseline.json)将 [Qatlib v2026.12.13](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.13) 与 [Metadata v2026.12.13](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.13) 配对。[Lake 清单](lake-manifest.json)锁定间接依赖。

`main` 按变更路径运行两条独立流程，也可手动触发。[Metadata 校验](.github/workflows/verify.yml)按固定版 schema 检查记录、索引和网页数据。只改 Metadata 无需编译。[Lean 验证](.github/workflows/lean.yml)编译定理库，再复用构建产物审计传递公理。允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。

在工具链和依赖锁不变时，主线可复用上次成功构建的本库产物。Lake 检查依赖并重建过期模块。如需独立复验，可手动触发 Lean 工作流，从固定的上游缓存重新构建本库。

在含 `jsonschema>=4.18,<5` 的 Python 3.11 或更高版本环境中，将 `METADATA_CHECKOUT` 指向上述固定版 Metadata 仓的本地检出，按需运行对应的检查。

```sh
python3 -B scripts/check_metadata.py --reference "$METADATA_CHECKOUT"
```

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)
