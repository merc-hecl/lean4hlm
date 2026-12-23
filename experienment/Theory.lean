import experienment.Intervention
import experienment.Joint
import experienment.StrategyCare
import experienment.Independence
import Hlm.Life
import experienment.Longitudinal
import Hlm.Terminal
import experienment.Daiyu

namespace Experienment

open Hlm.Text

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def lastRecord (n line : Nat) (k : Aspect) :=
  lookup (profile ⟨n,some line⟩ entries) k

theorem itineraries :
    lastRecord 3 748 .«行居» = some .«寄居» ∧
    lastRecord 12 2604 .«行居» = some .«赴扬州» ∧
    lastRecord 16 3175 .«行居» = some .«返府» ∧
    lastRecord 23 5123 .«行居» = some .«入住» ∧
    lastRecord 57 14192 .«行居» = some .«入住» ∧
    lastRecord 57 14297 .«归乡说法» = some .«说明试探» := by decide +kernel

theorem refusal_and_attribution :
    Fact.mk .«拒门» .«晴雯» .«黛玉» ∈ atLine 26 6165 ∧
    Fact.mk .«误解» .«黛玉» .«宝玉» ∉ atLine 26 6165 ∧
    lastRecord 28 6444 .«宝黛交往» = some .«误解» ∧
    lastRecord 28 6499 .«宝黛交往» = some .«释疑» := by decide +kernel

def clarification : List Action :=
  [⟨.askWhy,.«黛玉»,.«宝玉»⟩,⟨.answer,.«宝玉»,.«黛玉»⟩,⟨.reconsider,.«黛玉»,.«宝玉»⟩]

theorem exchange_before_resolution :
    ((project (world ⟨28,some 6487⟩ entries) clarification).bind
      fun w => lookup w.history .«宝黛交往») = some .«释疑» ∧
    (run (atLine 28 6487) clarification.reverse) = none := by decide +kernel

theorem no_double_spend (s : State) (a b : Person) :
    Fact.mk .«持款» a b ∉ advance s ⟨.remit,a,b⟩ := by
  simp [advance,Action.outcome,spent,protectedFact]

theorem sickness_is_not_terminal :
    lastRecord 89 22190 .«进食» = some .«绝粒» ∧
    lastRecord 90 22237 .«进食» = some .«饮水» ∧
    lastRecord 90 22252 .«病势» = some .«病缓» ∧
    lastRecord 97 23677 .«病势» = some .«危急» := by decide +kernel

theorem report_and_flashback :
    Fact.mk .«报丧» .«宝钗» .«宝玉» ∈ atLine 98 23894 ∧
    Fact.mk .«已故» .«黛玉» .«黛玉» ∉ atLine 98 23894 ∧
    enabled (atLine 98 23934) ⟨.serve,.«紫鹃»,.«黛玉»⟩ = false ∧
    enabled (atLine 98 23934) ⟨.assist,.«紫鹃»,.«黛玉»⟩ = true ∧
    lastRecord 98 23950 .«病势» = some .«已故» ∧
    lastRecord 120 28230 .«身后» = some .«送葬» := by decide +kernel

theorem death_requires_narration {c : Cut} {es : List Entry} {t : State}
    {as : List Action} (ok : run (known c es) as = some t) (p : Person)
    (h : Fact.mk .«已故» p p ∈ t) :
    ∃ e ∈ es, visible c e = true ∧ e.voice = .«叙述» ∧ Fact.mk .«已故» p p ∈ e.facts :=
  protected_origin ok _ rfl h

theorem world_at_cut (c : Cut) (past later : List Entry)
    (future : ∀ e ∈ later, visible c e = false) :
    world c (past ++ later) = world c past := by
  rw [world,world,future_irrelevant c past later future,profile_future_irrelevant c past later future]

inductive Level where
  | «公理» | «引理» | «定理» | «猜想»
  deriving Repr, DecidableEq

inductive Judgement where
  | premise (e : Entry) (f : Fact) (source : e ∈ entries)
      (member : f ∈ e.facts) (allowed : admissible e.voice f.rel = true)
  | auxiliary (claim : Prop) (proof : claim)
  | result (claim : Prop) (proof : claim)
  | conjecture (claim : Prop)

def Judgement.level : Judgement → Level
  | .premise .. => .«公理»
  | .auxiliary .. => .«引理»
  | .result .. => .«定理»
  | .conjecture .. => .«猜想»

def premises : List Judgement :=
  entries.attach.flatMap fun ⟨e,h⟩ =>
    e.facts.attach.filterMap fun ⟨f,m⟩ =>
      if ok : admissible e.voice f.rel = true then some (.premise e f h m ok) else none

def sameTerminalFacts : Prop :=
  ∀ c : Cut, ∀ xs ys : List Action, ∀ u v : State,
    run (known c entries) xs = some u → run (known c entries) ys = some v →
    available u = [] → available v = [] → ∀ f, f ∈ u ↔ f ∈ v

def jointCare : Prop :=
  ∀ c : Cut, ∀ a b : Person, let s := known c entries
    enabled s ⟨.nurse,a,b⟩ = true → enabled s ⟨.summon,a,b⟩ = true →
    ∃ t, run s [⟨.summon,a,b⟩,⟨.nurse,a,b⟩] = some t ∧
      ∀ f, f ∈ t → f ∈ s ∨ f = ⟨.«求援»,a,b⟩ ∨ f = ⟨.«守候»,a,b⟩

theorem policy_and_disclosure :
    enabled (atLine 90 22276) ⟨.restrict,.«凤姐»,.«黛玉»⟩ = true ∧
    Fact.mk .«禁传» .«凤姐» .«黛玉» ∈ atLine 96 23515 ∧
    Fact.mk .«听闻» .«黛玉» .«傻大姐» ∉ atLine 96 23515 ∧
    (run (atLine 96 23515) [⟨.hear,.«黛玉»,.«傻大姐»⟩,⟨.clarify,.«黛玉»,.«傻大姐»⟩]).isSome = true ∧
    Fact.mk .«听闻» .«黛玉» .«傻大姐» ∈ atLine 96 23516 := by decide +kernel

theorem club_and_lessons :
    enabled (atLine 70 17524) ⟨.pauseClub,.«黛玉»,.«宝玉»⟩ = false ∧
    enabled (atLine 70 17553) ⟨.pauseClub,.«黛玉»,.«宝玉»⟩ = true ∧
    lastRecord 70 17554 .«诗社» = some .«缓社» := by decide +kernel

theorem independent_care : jointCare := by
  intro c a b s hn hs
  have keep : enabled (advance s ⟨.summon,a,b⟩) ⟨.nurse,a,b⟩ = true := by
    simpa [enabled,compatible,advance,spent,Action.trigger,Action.conditions,Action.outcome] using hn
  refine ⟨advance (advance s ⟨.summon,a,b⟩) ⟨.nurse,a,b⟩,by simp only [run,hs,keep,ite_true],?_⟩
  intro f mem
  simp [advance,spent,Action.outcome] at mem
  rcases mem with h|h|h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

def acceptGift : Action := ⟨.receive,.«黛玉»,.«宝玉»⟩
def deferGift : Action := ⟨.deferGift,.«黛玉»,.«宝玉»⟩
def thankDonor : Action := ⟨.thank,.«黛玉»,.«宝玉»⟩

theorem change_of_mind :
    enabled (atLine 34 8279) deferGift = true ∧
    enabled (atLine 34 8279) acceptGift = true ∧
    enabled (atLine 34 8280) acceptGift = false ∧
    enabled (atLine 34 8281) acceptGift = false ∧
    enabled (atLine 34 8282) acceptGift = true ∧
    lastRecord 34 8283 .«受赠» = some .«收讫» := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem distinct_endings : ¬sameTerminalFacts := by
  intro all
  let c : Cut := ⟨34,some 8279⟩
  let s := known c entries
  let u := advance (advance s acceptGift) thankDonor
  let v := advance (advance s deferGift) thankDonor
  have yes : run s [acceptGift,thankDonor] = some u := by decide +kernel
  have no : run s [deferGift,thankDonor] = some v := by decide +kernel
  have endU : available u = [] := by decide +kernel
  have endV : available v = [] := by decide +kernel
  have same := all c _ _ u v yes no endU endV ⟨.«收讫»,.«黛玉»,.«宝玉»⟩
  exact (by decide +kernel : Fact.mk .«收讫» .«黛玉» .«宝玉» ∉ v)
    (same.mp (by decide +kernel))

def uniqueOutsideGift : Prop :=
  ∀ c : Cut, let s := known c entries
    (∀ a b, Fact.mk .«来历存疑» a b ∉ s) →
    ∀ xs ys : List Action, ∀ u v : State,
    run s xs = some u → run s ys = some v →
    available u = [] → available v = [] → ∀ f, f ∈ u ↔ f ∈ v

def catalogue : List (String × Judgement) := [
  ("run_eq_project 一般转移系统的执行与病程决策推演一致",.auxiliary _ @Independence.run_eq_project),
  ("policy_evolution 固定策略下连续推演与分段推演一致",.result _ @Independence.policy_evolution),
  ("reachable_iff_frontier 目标可达当且仅当存在满足目标的期末状态",.result _ @Independence.reachable_iff_frontier),
  ("no_record 材料表中未标注黛玉正式离府、聘任、受薪、自有住所或取得遗产",.auxiliary _ Independence.no_record),
  ("no_marker 局部行动保持上述五类关系的缺失",.auxiliary _ @Independence.no_marker),
  ("can_depart 第十二回登舟前已有赴扬州启程的依据",.result _ Independence.can_depart),
  ("no_wage_or_estate 任意截点后的局部行动都未推出黛玉受薪、继承、受聘、自有住所或正式离府",.result _ @Independence.no_wage_or_estate),
  ("authorized 联合行动须有文本依据且黛玉仍在世，事实更新与局部规则一致",.auxiliary _ @Joint.authorized),
  ("joint_run 同期多项行动保留每一步的文本前提及局部推演结果",.result _ @Joint.joint_run),
  ("income_invariant 照护决策不更改收入来源",.auxiliary _ @Joint.income_invariant),
  ("no_income_from_events 原文观测不会引入未经核实的固定收入",.result _ @Joint.no_income_from_events),
  ("no_subsistence_from_care 任意截点仅靠照护决策均无法实现经济自给",.result _ @Joint.no_subsistence_from_care),
  ("departure_with_escort 第十二回启程后处于旅途，尚未独立生活",.result _ Joint.departure_with_escort),
  ("water_and_meals 答应喝水、实际饮水和重新进食分开结算",.result _ Joint.water_and_meals),
  ("bedside 紫鹃独守时无法外出求援，雪雁回来后才有代守人手",.result _ Joint.bedside),
  ("care_outcomes 第九十七回立即求援与延后求援的六期结果，初次求援可重新安排代守",.result _ Joint.care_outcomes),
  ("cash_conservation 余额、收入、食宿开销和缺口满足收支恒等式",.auxiliary _ @Independence.cash_conservation),
  ("deficit_loss 食宿缺口无法靠照护或休养抵消",.auxiliary _ @Independence.deficit_loss),
  ("deficit_exhaustion 固定收入低于持续开支时，任意决策最终均耗尽体力",.result _ @Independence.deficit_exhaustion),
  ("unsupported_limit 清空第五十八回的家庭资源且无其他收入时，第七期体力为二，第八期耗尽",.result _ @Independence.unsupported_limit),
  ("funded_healthy 有独立住所安排和足额收入时，健康初态可持续自给",.result _ @Independence.funded_healthy),
  ("future_blind 补入截点以后任意观测不影响病程输入",.result _ @Causal.future_blind),
  ("stopped 体力耗尽后观测和行动都无法恢复生命或动用资源",.result _ @Causal.stopped),
  ("exhausted 正容量下耗尽的必要充分条件",.auxiliary _ @Causal.exhausted),
  ("reserve_bound 任意期数的体力都不超过容量",.result _ @Causal.reserve_bound),
  ("stock_balance 消耗的库存和剩余库存之和等于原库存",.result _ @Causal.stock_balance),
  ("budget_bound 任意决策序列中获批次数不超过公费额度",.result _ @Causal.budget_bound),
  ("blocked_request 转报受阻且无替代渠道时新申请无法获批",.auxiliary _ @Causal.blocked_request),
  ("decision_complete 枚举覆盖每一种调派和求援决策",.auxiliary _ @Causal.decision_complete),
  ("frontier_exact 逐期合并相同状态恰好覆盖所有等长决策序列",.result _ @Causal.frontier_exact),
  ("earlier_relief 示例参数下第九十回饮水和释疑后体力可以回升",.result _ @Causal.earlier_relief),
  ("opposite_outcomes 示例参数下第九十六回吐血后七期内有生死两种结果",.result _ @Causal.opposite_outcomes),
  ("relapse_before_bleeding 惊悸诱发假设下，紫鹃取帕离开与秋纹到场后求援条件不同",.result _ Causal.relapse_before_bleeding),
  ("delayed_aid 假定转报成功时追加用药至少延迟一期",.result _ Causal.delayed_aid),
  ("nutrition_assumption 同获续供时食疗是否有效改变示例结论",.result _ Causal.nutrition_assumption),
  ("timing_of_supply 第九十七回末立即续供和再等一期有不同结果",.result _ Causal.timing_of_supply),
  ("no_repeated_spending 支出后任意后续决策均无法再次动用该笔私款",.result _ @Causal.no_repeated_spending),
  ("stages_exact 逆向推演保留且仅保留可应对全部外部响应的初态",.auxiliary _ @Causal.stages_exact),
  ("guaranteed_iff 计算结果等价于逐期先决策再面对任意外部响应",.result _ @Causal.guaranteed_iff),
  ("outcomes_exact 联合枚举恰好覆盖全部决策和外部响应序列",.result _ @Causal.outcomes_exact),
  ("uncertain_rescue 第九十七回转报受阻时，可保五期存活，第六期有存活路径且依赖外部响应",.result _ Causal.uncertain_rescue),
  ("responses_exact 逐期转报、审批和常规送药的枚举恰好覆盖所有允许的响应序列",.result _ @Causal.responses_exact),
  ("regular_care 第九十七回仍请医的记录允许检验常规送药，在没有追加申请时生死均可达",.result _ Causal.regular_care),
  ("private_settlement 假设到账后方可私购，预支仍受阻",.result _ Causal.private_settlement),
  ("gate_closes 示例参数下第九十七回转报条件改变同一求援策略的结果",.result _ @Causal.gate_closes),
  ("all_blocked 示例参数下转报受阻后任意六期决策均耗尽体力",.result _ @Causal.all_blocked),
  ("stable_without_new_events 示例参数下第九十六回求援后可达无新事件时持续存活的状态",.result _ @Causal.stable_without_new_events),
  ("mask_invariant 移除所有待检验的表中关系不会改变跨回推演",.result _ @Continuity.mask_invariant),
  ("continuous 分段回放与连续回放一致",.auxiliary _ @Continuity.continuous),
  ("observation_blind 被检验的关系不会作为观察输入",.auxiliary _ @Continuity.observation_blind),
  ("independent_suffix 跨回推演独立于截点以后的材料",.result _ @Continuity.independent_suffix),
  ("no_invented_outcome 跨回推理保留受保护事实的来源要求",.result _ @Continuity.no_invented_outcome),
  ("relief_clears_crisis 病缓结束当次危急状态",.result _ @Longitudinal.relief_clears_crisis),
  ("relief_keeps_experience 病缓保留照护者的求援经历",.result _ @Longitudinal.relief_keeps_experience),
  ("with_experience 第九十回求援后可再次求援、另求协助及拒调",.result _ Longitudinal.with_experience),
  ("without_first_rescue 第九十回未求援时第九十七回仍可拒调",.result _ Longitudinal.without_first_rescue),
  ("origin 每个有效前提均能回溯到截点前的记录",.auxiliary _ @origin),
  ("mem_available 枚举恰好包含所有满足条件的行动",.auxiliary _ @mem_available),
  ("mem_paths 给定步数的路径与逐步执行一致",.auxiliary _ @mem_paths),
  ("project_run 人物状态推演与行动执行一致",.auxiliary _ @project_run),
  ("path_bound 任何可执行路径的长度有由初态计算的上界",.result _ @path_bound),
  ("mem_terminal 枚举恰好覆盖所有可执行且无法继续的路径",.result _ @mem_terminal),
  ("world_at_cut 后文不改变此前的状态和履历",.result _ @world_at_cut),
  ("itineraries 寄居、赴扬州、返府、入住与试探的区别",.result _ itineraries),
  ("two_journeys 两次启程与试探回乡的条件不同",.result _ two_journeys),
  ("refusal_and_attribution 拒门与归责出现于不同截点",.result _ refusal_and_attribution),
  ("exchange_before_resolution 第二十八回可以依次追问、解释、释疑",.result _ exchange_before_resolution),
  ("request_and_consent 求教、应允、呈稿依次改变选项",.result _ request_and_consent),
  ("no_wage_from_instruction 第四十八回讲诗的任意后续推演均无香菱付薪",.result _ @no_wage_from_instruction),
  ("private_aid 受托与持款共同支持转交",.result _ private_aid),
  ("no_double_spend 转交后该笔持款退出可用状态",.result _ @no_double_spend),
  ("separate_accounts 私助推演保留公中预支状态",.result _ @separate_accounts),
  ("drink_preconditions 第八十三、九十回的饮用条件",.result _ drink_preconditions),
  ("sickness_is_not_terminal 绝粒后有饮水、病缓和再次危急记录",.result _ sickness_is_not_terminal),
  ("disclosures 第九十六回婚讯与第九十七回婚礼分列",.result _ disclosures),
  ("response_to_crisis 第九十七回守候和求援均有依据",.result _ response_to_crisis),
  ("timing_of_evidence 婚礼与死亡证据位置不同",.result _ timing_of_evidence),
  ("report_and_flashback 报丧、倒叙、饮用、死亡与送葬可区分",.result _ report_and_flashback),
  ("death_requires_narration 局部事实推理中的已故记录均有叙述前提",.result _ @death_requires_narration),
  ("no_posthumous_move 已故人物退出双人行动",.result _ @no_posthumous_move),
  ("policy_and_disclosure 第九十回禁传与第九十六回泄露婚讯并存",.result _ policy_and_disclosure),
  ("club_and_lessons 第七十回忧及宝玉功课后出现暂缓起社的选择",.result _ club_and_lessons),
  ("change_of_mind 推辞、说明旧物、改口和收讫分属不同截点",.result _ change_of_mind),
  ("distinct_endings 第三十四回受赠与暂辞可达不同的终止事实集合",.result _ distinct_endings),
  ("uniqueOutsideGift 缺少赠物来历疑问的截点是否具有唯一终止事实集合",.conjecture uniqueOutsideGift),
  ("independent_care 同时可守候与求援时总能先求援再守候且只新增两项事实",.result _ independent_care)]

end Experienment
