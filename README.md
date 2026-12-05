# EthicsIR

[![CI](https://github.com/1105623876/EthicsIR/actions/workflows/ci.yml/badge.svg)](https://github.com/1105623876/EthicsIR/actions/workflows/ci.yml)

中文 | [English](README.en.md)

在手段、事实和其他相关条件匹配时，介入自己已经卷入的行动，是否比介入一个原本与自己无关的行动需要更少的论证？EthicsIR 用 Lean 4 把肯定回答写成一条公理，研究它允许哪些比较，又排除哪些赋值方式。

尊重底线主义提供哲学背景，即承认他者独立形成世界观和价值判断的资格。具体行为的正当性、可用理由以及现实后果留给实践伦理。本项目处理两者之间的行动结构。

## 行动与比较

- 基本行动保存内容、行动者和有限个指向对象。零个指向对象给出 `X_A`，一个给出 `Y_AB`。介入保存 `prevent` 或 `support`、具体实现、介入者以及整个目标行动。
- `t.involves a` 表示 `a ∈ S(t)`。成员资格只由行动者和指向决定。弹琴产生的噪声记入案例的现实事实，不把听到琴声的人自动列为行动指向。
- `L` 给带事实的完整行动赋值。伦理公理 `Law` 固定介入的种类、具体实现和相关事实，允许介入者和目标中的主体同时换名。目标的生成史和角色重复关系须匹配。`OneFixedLaw` 用于考察把比较限于同一介入者或同一目标时还能证明什么。

## 结果

| 问题 | Lean 验证的结论 |
| --- | --- |
| 自卫与第三方 | 同样回应 `prevent_B(X_A)` 时，A 的论证需求严格低于未参与的 C。 |
| 代理与先前介入 | 任意有限层代理都保留内层主体。B 阻止 A 后，在同一轮支持中，B 相比外部的 C 负担较低。B 自己前后两次负担的高低可随模型改变。 |
| 究竟能排出哪些高低？ | 对任意指定的两个案例，所有合法赋值都承认其严格高低，当且仅当所选匹配规则直接比较它们。三个等级足以构造全部缺失比较的反模型。 |
| 是否可以逐层累计？ | 同一合法模型可在连续两层上给出 `0 → 1 → 0`。在全可比尺度上，如果两个主体各自介入自己活动的对照都可用，所有介入一律保留内层排序甚至与公理不相容。 |
| 双重阻止、支持与阻止 | 双重阻止在语法上总与原行动有别。在两个合法模型里，同一例子分别与原行动同分、异分。支持与阻止可等分，也可按任一方向排序。 |

完整推导、数值反模型、主体身份加权的矩阵为何违反公理，以及两次介入如何比较，见[研究报告](REPORT.md)。

## 复现

项目固定 Lean **4.19.0**（见 `lean-toolchain`），只导入项目模块和 Lean 自带的 `Std`，包依赖清单为空。通过 [elan](https://github.com/leanprover/elan) 或[官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.19.0)安装对应版本后，在项目根目录运行：

```sh
lean --version
lake clean
lake --wfail build
```

以下命令查看定理的逻辑依赖，并计算一位外部主体阻止他人活动在二值模型中的分数，预期为 `1`。

```sh
lake env lean --stdin <<'LEAN'
import EthicsIR
open EthicsIR
#print axioms selfDefense
#print axioms forced_iff_direct
#print axioms not_all_interventions_monotone
#eval binary (⟨.intervene .prevent () 1 (.selfAct () 0), ()⟩ : Case Nat Unit Unit Unit)
LEAN
```

## 代码入口

| 文件 | 内容 |
| --- | --- |
| [Action.lean](EthicsIR/Action.lean) | 行动语法、主体成员资格、改名、深度与任意长度的介入链 |
| [Core.lean](EthicsIR/Core.lean) | 配对条件、比较范围、伦理公理与现实可行域 |
| [Consequences.lean](EthicsIR/Consequences.lean) | 自卫、既往介入者的相对优势以及全局保序的不可能性 |
| [Models.lean](EthicsIR/Models.lean) | 可满足性、基本行动赋值自由度、严格比较的完整刻画 |
| [Countermodels.lean](EthicsIR/Countermodels.lean) | 矩阵检验、同轮与跨轮比较、弱化条件及其他具体反模型 |
