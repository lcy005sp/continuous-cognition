# 人类思维的连续运转结构

**原型提出者**

我观察到，思考者可以在没有察觉一处未知的情况下，先行判定它不需要回答。后来使这处未知第一次成为明确问题的联系，可以在本人察觉它以前就已经参与试接。我据此提出一项直接的异议。凡是把首次报告的问题位置当成困难开始发生的位置、把初次报告灵感的时刻当成新联系开始起作用的时刻，研究者都需要另行证明这两种时刻重合。只记录终点的实验无法替这一推断提供根据。

本系列把上述观察及其完整前后关系写成同一个构造。研究者可以检查其中任何一条连接，修改假设，重新推导，也可以提交能将不同解释分开的观测。

## 阅读和验证次序

|顺序|工作论文|对应的 Lean 4 文件|可检查的内容|
|---|---|---|---|
|01|[人类思维的连续运转结构](Articles/Foundation.md)|[Foundation](Cognition/Foundation.lean)|记忆、简化、接合、校验、外围试接及察觉的关系|
|02|[已有理论各自解释了什么](Articles/Correspondence.md)|[Correspondence](Cognition/Correspondence.lean)|同一个状态经不同记录方式保留或丢失的区别|
|03|[流畅感、僵局和灵感的连续性](Articles/Unity.md)|[Unity](Cognition/Unity.lean)|保留占位符、选择容量、先试接后察觉的条件|
|04|[三级计分不能识别困难定位](Articles/Localization.md)|[Localization](Cognition/Localization.lean)|任意样本量下计分映射丢失的信息|
|05|[语义错觉的减少不能识别前提校验的成功](Articles/Validation.md)|[Validation](Cognition/Validation.lean)|答题类别合并与舍入误差界|
|06|[僵局作为单一解释变量的失效](Articles/Impasse.md)|[Impasse](Cognition/Impasse.lean)|混合比例与提示增益的排序|
|07|[高顿悟感解释的正误取决于哪些筛选](Articles/Insight.md)|[Insight](Cognition/Insight.lean)|从样本内多数反转得到的适用条件|
|08|[大模型复查的净得分不能识别校验能力](Articles/Revision.md)|[Revision](Cognition/Revision.lean)|改对数的精确界限及漏掉前提信息的评分|

## B 类研究方向

|编号|工作论文|对应的 Lean 4 文件|可检查的内容|
|---|---|---|---|
|B01|[在高质量回答形成期间引入异系统问题能否改变后续学习能力](Articles/Injection.md)|[Injection](Cognition/Injection.lean)|低质量问题起点、独立生成回答的首次达标、交叉比较与迁移检验|

B01 提出一项待检验的训练干预。先让模型自行回答质量较低的问题，待回答开始达到高质量时，保留原有训练并引入另一套系统的高质量问题。论文区分自发比较与额外奖励比较产生的效果，尚无该方案的训练结果。

## 形式化范围

`Cognition.Foundation` 是构造本身。以 `State` 表示当前可调用的内容及主思路，以 `Step` 表示连续经过中相邻记录的合法变化，以 `Run` 表示其有限连接。各类变化可交错重复，记录顺序不要求脑内存在相应的离散时钟或独立器官。空起点表示尚未接入的关系未枚举，加入思路后每条连接按类型保留一个 `Gap`。这是一种最小记法。

`Rules` 保留原始说明没有规定的选择、阈值与校验关系。没有指定容量数值、默认算法或神经实现。`Effort` 单列主观耗费与干扰的条件，尚未确定负荷函数。形式化会区分定义、输入的观测数字以及可以从它们推出的结果。只要这些假设能被修改，反例就可以直接指出结论依赖哪一项规定。

安装 [Lean 4.12.0](https://github.com/leanprover/lean4/releases/tag/v4.12.0) 后，在项目根目录执行 `lake build`。只依赖随 Lean 发布的标准库。机器检查覆盖类型、证明和录入数字之间的关系。实验数值是否忠实、模型能否描述人的思考，仍须对照原文和独立证据。

## 来源与研究责任

原型提出者提供第一人称观察、运转次序、对主精力的更正及 B01 的训练构想。开篇立场由 AI 依据该观察转述。其余文献检索、整合、批评、推演、计算、写作、Lean 实现与检查均由 AI（OpenAI Codex）完成。未公开原始口述或个人资料。既有实验及档案归各篇链接所列研究者。本系列是未经同行评议的工作稿，未开展新的人体实验、模型训练或代替受试者的模拟。第三方衍生计数按相应原许可标注。

## Continuous cognition

The originator supplied a continuous first-person account. AI carried out all subsequent analysis, writing, and formalization. Each Chinese paper is paired with a Lean module. The core specification separates activation, local compatibility, permission to proceed, reportable insight, and recognition of a missing premise. The proofs concern implications of explicit assumptions and published scoring rules. They do not establish the psychological truth of the specification.

For replication or criticism, identify the relation in the core, the exact observation available in a published task, and the finding that separates this account from its nearest alternative.
