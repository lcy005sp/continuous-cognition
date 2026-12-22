# 人类思维的连续运转结构

**落辰焉**

我观察到，思考者可以在没有察觉一处未知的情况下，先行判定它不需要回答。后来使这处未知第一次成为明确问题的联系，可以在本人察觉它以前就已经参与试接。我据此提出一项直接的异议。凡是把首次报告的问题位置当成困难开始发生的位置、把初次报告灵感的时刻当成新联系开始起作用的时刻，研究者都需要另行证明这两种时刻重合。只记录终点的实验无法替这一推断提供根据。

本系列把上述观察及其完整前后关系写成同一个构造。研究者可以检查其中任何一条连接，修改假设，重新推导，也可以提交能将不同解释分开的观测。

**从[先导稿《人类思维的连续运转模型》](Articles/Continuity.md)开始阅读。** 它把局部整理、持续取材、试接和重新追问放在同一段经过中。[增补稿 00A](Articles/Formation.md)继续追溯可供调用的整体知识怎样形成。有关小模型的部分对照已有研究，训练效率仍为待检验的猜想。

[增补稿 00B《连续思维的稳定点位与交错路径》](Articles/Positions.md)在一张图中标出哪些来路可以重叠、哪些先后不能倒置，并回查等候候选失去原位置后的去向及 B02 的取入记录。图上的点位是同一段活动中可追踪的关系位置。

[增补稿 00C](Articles/LostSite.md)继续追踪原位置已经消失、内容尚未取入的经过。旧位置上的一次相合、同一知识的其他来路及其此前已经引起的活动各有延续条件。

## 阅读和验证次序

|顺序|工作论文|对应的 Lean 4 文件|可检查的内容|
|---|---|---|---|
|00|[人类思维的连续运转模型](Articles/Continuity.md)|[Continuity](Cognition/Continuity.lean)|占位先于判断、两个新连接分别待判、交错取用及发现问题后仍可受阻|
|00A|[分散的因果知识怎样形成可反复使用的整体](Articles/Formation.md)|[Formation](Cognition/Formation.lean)|选择与复用、单处贯通的组合效应、延迟泛化猜想和总计算量的条件|
|00B|[连续思维的稳定点位与交错路径](Articles/Positions.md)|[Positions](Cognition/Positions.lean)|必经次序、从两端反推初步成功数、失去原位置的候选及人工系统的准入条件|
|00C|[试接位置消失以后，尚未进入主思路的内容会怎样](Articles/LostSite.md)|[LostSite](Cognition/LostSite.lean)|同一知识的不同来路、失去原位置的候选数量及提醒的生效时刻|
|01|[人类思维的连续运转结构（初版）](Articles/Foundation.md)|[Foundation](Cognition/Foundation.lean)|记忆、简化、接合、校验、外围试接及察觉的关系|
|02|[已有理论各自解释了什么](Articles/Correspondence.md)|[Correspondence](Cognition/Correspondence.lean)|同一个状态经不同记录方式保留或丢失的区别|
|03|[流畅感、僵局和灵感的连续性](Articles/Unity.md)|[Unity](Cognition/Unity.lean)|保留占位符、选择容量、先试接后察觉的条件|
|04|[三级计分不能识别困难定位](Articles/Localization.md)|[Localization](Cognition/Localization.lean)|任意样本量下计分映射丢失的信息|
|05|[语义错觉的减少不能识别前提校验的成功](Articles/Validation.md)|[Validation](Cognition/Validation.lean)|答题类别合并与舍入误差界|
|06|[僵局作为单一解释变量的失效](Articles/Impasse.md)|[Impasse](Cognition/Impasse.lean)|混合比例与提示增益的排序|
|07|[高顿悟感解释的正误取决于哪些筛选](Articles/Insight.md)|[Insight](Cognition/Insight.lean)|从样本内多数反转得到的适用条件|
|07A|[漏报以后，眼动还能识别校验吗？](Articles/Detection.md)|[Detection](Cognition/Detection.lean)|两种阅读任务的时间窗、同组记录的均值反转及校验次数的条件上界|
|08|[大模型复查的净得分不能识别校验能力](Articles/Revision.md)|[Revision](Cognition/Revision.lean)|改对数的精确界限及漏掉前提信息的评分|

## B 类研究方向

|编号|工作论文|对应的 Lean 4 文件|可检查的内容|
|---|---|---|---|
|B01|[在高质量回答形成期间引入异系统问题能否改变后续学习能力](Articles/Injection.md)|[Injection](Cognition/Injection.lean)|低质量问题起点、独立生成回答的首次达标、交叉比较与迁移检验|
|B02|[既有思路无法给出答案时，人工智能怎样扩大可解问题的范围](Articles/Peripheral.md)|[Peripheral](Cognition/Peripheral.lean)|两类问题的转化、有限搜索的保证范围、材料保留期限与外围检索|
|B03|[基于广域知识激活、显式思维空间与异题反馈的人工智能推理架构](Articles/Workspace.md)|[Workspace](Cognition/Workspace.lean)|异题引入新候选的条件、重复筛选的影响、已放行连接的重审|

B01 提出一项待检验的训练干预。先让模型自行回答质量较低的问题，待回答开始达到高质量时，保留原有训练并引入另一套系统的高质量问题。论文区分自发比较与额外奖励比较产生的效果，尚无该方案的训练结果。

B02 从当时能够直接推出和沿既有思路无法推出的两类问题出发。主进程保留可修改的显式推理链，外围代理不接收主任务指令，只向小判别器提供材料。主要研究增加取材、保留和重判的投入后，哪些原先无法同时取得的依据能够共同参与一次突破。总消耗下降是另一项可独立检验的预测。

B03 把知识激活、候选试接和显式结构修改放在同一个连续过程中。即使系统尚未定位到缺失条件，异题进程提供的材料也可以促使它重审已放行的连接。在固定材料、分数和阈值的条件下，再用主问题的原始阈值筛选一次会排除异题带来的全部新增候选。配套证明区分了引起重审与接纳前提。

## 怎样检验统一解释

先在心理学实验之间作比较。对同一条原理，同时列出它应当出现效应、效应应当减弱或消失、以及会推翻解释的条件。核对原始操作、分母、排除规则和时间窗。区分原作者的结论、记录本身允许的推断和原型增加的预测。每一项解释要能同时面对成功、失败和反常结果。若必须见到结果后才逐项增补互不约束的规则，就仍未取得统一解释。

[07A](Articles/Detection.md) 比较了 [Cook 等](https://pubmed.ncbi.nlm.nih.gov/27882856/)的语义异常与 [Staub 等](https://pubmed.ncbi.nlm.nih.gov/39276665/)的虚词错误。复算后发现，固定读者、试次和时间窗，仅改变平均时给每名读者的权重，虚词遗漏的追加阅读时间差就会变号。仍须独立测量错误形式在何时可供使用，以及一次局部校验至少能在指定窗口留下多大影响。

心理学解释能区分候选机制以后，再提出脑科学测量。应在同一条关系上对齐再激活、首次局部适配、首次能够报告、首次定位和后续修订，保留始终没有显性追问的成功试次。若两种解释预期的先后不同，先确定测量能否分辨这一时间差。涉及人的测量由具备条件的研究团队实施。

取得有区分力的证据后，再抽取算法约束。研究议题包括学习时如何保留与改写关系、长程一致性、难题与早期错误的回查、持续对话中意图与纠正的保留，以及权重冻结时的成长。比较时分别控制上下文、持久外部记忆、检索权限和权重变化。08、B01、B02 和 B03 属于前期探索，不能作为心理学机制已经得到证实的根据。

## 形式化范围

00B 以 `Cognition.Positions.Path` 保留每一步变化后的完整记录。它与先导稿的 `History` 给出相同的可达关系。关于首次显露未知的次序只覆盖先导稿已表示的受阻后路径。主动审查能否独立引出明确疑问、失去试接位置的候选能否退出，均保留为待检验的问题。

先导稿的 `Cognition.Continuity` 沿用初版的内容、来源和占位类型，单独定义同一个过程的有限记录 `View` 与合法变化 `Change`。初版在中间插入时沿用右侧连接原有的判断。先导稿规定原来一处连接被替换后，新形成的两处都重新待判。它还区分候选进入主思路、第一次定位疑问与实际恢复推进。形式化只约束这些事件之间的关系，未假定固定时钟、脑区或激活方程。与初版不同的地方以先导稿为准。旧证明仍按原定义解释。

初版 `Cognition.Foundation` 中，以 `State` 表示当前可调用的内容及主思路，以 `Step` 表示连续经过中相邻记录的合法变化，以 `Run` 表示其有限连接。各类变化可交错重复，记录顺序不要求脑内存在相应的离散时钟或独立器官。空起点表示尚未接入的关系未枚举，加入思路后每条连接按类型保留一个 `Gap`。这是一种最小记法。

`Rules` 保留原始说明没有规定的选择、阈值与校验关系。没有指定容量数值、默认算法或神经实现。`Effort` 单列主观耗费与干扰的条件，尚未确定负荷函数。形式化会区分定义、输入的观测数字以及可以从它们推出的结果。只要这些假设能被修改，反例就可以直接指出结论依赖哪一项规定。

安装 [Lean 4.12.0](https://github.com/leanprover/lean4/releases/tag/v4.12.0) 后，在项目根目录执行 `lake build`。只依赖随 Lean 发布的标准库。机器检查覆盖类型、证明和录入数字之间的关系。实验数值是否忠实、模型能否描述人的思考，仍须对照原文和独立证据。

## 来源与研究责任

落辰焉提供第一人称观察、运转次序、对主精力的更正、B01 的训练构想以及 B02 和 B03 的推理架构构想。开篇立场由 AI 依据该观察转述。其余文献检索、整合、批评、推演、计算、写作、Lean 实现与检查均由 AI（OpenAI Codex）完成。未公开原始口述或个人资料。既有实验及档案归各篇链接所列研究者。本系列是未经同行评议的工作稿，未开展新的人体实验、模型训练或代替受试者的模拟。第三方衍生计数按相应原许可标注。

## Continuous cognition

落辰焉 supplied a continuous first-person account. AI carried out all subsequent analysis, writing, and formalization. Each Chinese paper is paired with a Lean module. The core specification separates activation, local compatibility, permission to proceed, reportable insight, and recognition of a missing premise. The proofs concern implications of explicit assumptions and published scoring rules. They do not establish the psychological truth of the specification.

For replication or criticism, identify the relation in the core, the exact observation available in a published task, and the finding that separates this account from its nearest alternative.
