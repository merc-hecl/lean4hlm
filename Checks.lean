import Hlm
import Hlm.Simulation

open Hlm.Economy Hlm.Economy.Action Hlm.Daiyu

def verifyScenario (sc : Scenario) (n count gap : Nat) (self : Bool)
    (expected : Option (List Action)) : IO Unit := do
  let s := sc.initial experiment
  let r := sc.rules experiment
  let paths := (economy r).paths s n
  unless paths.length == count &&
      (paths.map fun p => p.2.gap).min? == some gap &&
      selfFunded r s n == self &&
      (witness paths).map Prod.fst == expected do
    throw <| IO.userError s!"情境不符 {repr sc}，期限 {n}，结果 {repr paths}"

def verifyBoundaries : IO Unit := do
  let r := chapter45.rules experiment
  let s := chapter45.initial experiment
  let m := economy r
  unless m.paths s 0 == [([], s)] && m.run s [gift, gift] == none &&
      m.run s [provision] == none && m.run s [pay, pay] == some ⟨0, 1, 0⟩ &&
      m.run s [pay, pay, pay, gift] == some ⟨1, 0, 1⟩ &&
      m.run s [gift, pay, pay, pay] == some ⟨0, 0, 0⟩ &&
      m.run (authorized.initial experiment) (List.replicate 6 pay) == some ⟨0, 0, 1⟩ do
    throw <| IO.userError "结算边界或行动权限错误"

def verifyGrid : IO Unit := do
  let mut states := 0
  let mut traces := 0
  for cash in [:4] do
    for income in [:4] do
      for cost in [:4] do
        for gifts in [:3] do
          for supply in [false, true] do
            for gap in [:2] do
              let r : Rules := ⟨income, cost, supply⟩
              let s : Account := ⟨cash, gifts, gap⟩
              let m := economy r
              for n in [:6] do
                let paths := m.paths s n
                let feasible := gap == 0 && (supply || n * cost ≤ cash + n * income + gifts * cost)
                let independent := gap == 0 && n * cost ≤ cash + n * income
                unless (witness paths).isSome == feasible && selfFunded r s n == independent do
                  throw <| IO.userError s!"算术与搜索不一致 {repr r} {repr s}，期限 {n}"
                let actions := paths.map Prod.fst
                unless !paths.isEmpty && actions.eraseDups.length == paths.length do
                  throw <| IO.userError "路径为空或重复"
                for (as, t) in paths do
                  unless as.length == n && m.run s as == some t && t.gap ≥ gap do
                    throw <| IO.userError s!"重放失败 {repr as}"
                  traces := traces + 1
                states := states + 1
  IO.println s!"已核对 {states} 组参数与期限，重放 {traces} 条路径"

namespace StoryChecks

open Hlm.Story

def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def unwrap {α : Type} (x : Except String α) : IO α :=
  match x with
  | .error msg => throw (IO.userError msg)
  | .ok v => pure v

def same (a b : World) : Bool :=
  a.period == b.period && a.family == b.family && a.matchPlan == b.matchPlan &&
  a.estate == b.estate && a.released == b.released && a.promise == b.promise &&
  a.donated == b.donated && a.sourceKnown == b.sourceKnown && a.hasJade == b.hasJade &&
  a.vow == b.vow && a.society == b.society && a.manager == b.manager &&
  Hlm.Story.cast.all (fun p => a.person p == b.person p && Hlm.Story.cast.all fun q => a.trust p q == b.trust p q)

def chapterChecks : IO Unit := do
  let r := standard.rules
  let mut w := initial standard
  check (book.length == 141 && (book.map Scene.chapter).eraseDups == (List.range 120).map (· + 1)) "回目顺序"
  check (Hlm.Story.cast.eraseDups == Hlm.Story.cast && (Hlm.Story.cast.map Person.name).eraseDups.length == Hlm.Story.cast.length) "人物表"
  for n in [1:121] do
    w ← unwrap (original r w (between (n - 1) n))
    let t ← unwrap (snapshot standard n)
    check (same w t) s!"第{n}回快照"
    check (w.alive .daiyu == decide (n < 98)) s!"第{n}回病程"
  let w45 ← unwrap (snapshot standard 45)
  let w57 ← unwrap (snapshot standard 57)
  let w89 ← unwrap (snapshot standard 89)
  let w90 ← unwrap (snapshot standard 90)
  let w96 ← unwrap (snapshot standard 96)
  check (w45.donated && !w45.promise && !w45.sourceKnown && (w45.person .baochai).account.gifts == 0 &&
    w57.sourceKnown && w57.family.supply) "赠物与报告"
  check (w89.matchPlan.decision == .open && (w89.person .daiyu).mind.belief == .elsewhere &&
    !(w89.person .daiyu).mind.appetite && (w90.person .daiyu).mind.appetite &&
    (w90.person .daiyu).vitality > (w89.person .daiyu).vitality) "误传与恢复进食"
  check (w96.matchPlan.decision == .xue && (w96.person .baoyu).mind.belief == .lin &&
    (w96.person .daiyu).mind.belief == .xue && !w96.matchPlan.married) "隐瞒与泄露"
  check (w.authority == .ladyWang && w.manager == .liwan && w.hasJade && w.family.seized) "结局"
  for (id, n) in [("45.2",57), ("55.1",56), ("94.1",116)] do
    let .error msg := omitScene standard id | throw (IO.userError id)
    check (msg.startsWith s!"第{n}回") msg
  IO.println s!"逐回快照 120 回，{book.length} 场，{Hlm.Story.cast.length} 人"

def searchChecks : IO Unit := do
  let r := standard.rules
  let w := initial standard
  let paths := enumerate r w book
  check (paths.length == 192 && (paths.map Prod.fst).eraseDups.length == 192) "路径数量"
  check ((paths.map fun p => p.2.person .daiyu).eraseDups.length == 36 &&
    paths.countP (fun p => p.2.alive .daiyu) == 116) "人物终态"
  for (is, t) in paths do
    let u ← unwrap (replay r w book is)
    check (same t u && t.period == 13) "搜索与重放"
  let w56 ← unwrap (snapshot standard 56)
  let ss := between 56 98
  let ps := enumerate r w56 ss
  for (g, n, k, solo) in [(Goal.alive,172,1,true), (.dead,20,0,false), (.independent,12,3,false),
      (.lin,8,2,false), (.xue,144,0,false), (.healthy,96,1,true)] do
    let goal := g.test r
    let some p := closest ps goal | throw (IO.userError g.name)
    check (ps.countP (fun q => goal q.2) == n && edits p == k &&
      forcedBy r w56 ss goal == solo && remainsPossible r goal w56 ss) g.name
    check (ps.all fun q => !goal q.2 || edits q ≥ k) "最小代价"
  let t ← unwrap (revised standard 120 ["57.7=1","80.2=1","80.3=1"])
  check (independent r t .daiyu && (t.person .daiyu).account.gap == 0) "独立结局"
  check (same (continueFast r t 15) (continuePeriods r t (List.replicate 15 false))) "连续结算"
  check (independent r (continueFast r t 10000) .daiyu) "长期独立"
  let v ← unwrap (revised standard 98 ["97.3=1"])
  let later ← unwrap (revised standard 105 ["97.3=1"])
  check (v.alive .daiyu && !later.alive .daiyu) "短期照料"
  check (!unavoidable [] (fun _ => true) && !guarantees r (fun _ => true) [] ss) "空路径集"
  IO.println s!"章回对照路径 {paths.length} 条，最小改动与长期结算通过"

def informationChecks : IO Unit := do
  let base ← unwrap (snapshot standard 56)
  let r := standard.rules
  let other := {base with matchPlan := {base.matchPlan with decision := .xue}}
  let decision := branch 0 .daiyu "维持原状" [] [⟨"再习诗文", [.learn .daiyu]⟩]
  let test := fun (w : World) => (w.matchPlan.decision == .xue) ==
    decide ((w.person .daiyu).skill > (base.person .daiyu).skill)
  check (observe base == observe other && forcedBy r base [decision] test &&
    forcedBy r other [decision] test && !guarantees r test [base,other] [decision]) "策略使用了未公开的婚事"
  let reveal := scene 0 "长辈告知" [.confirm .grandmother .daiyu]
  check (guarantees r test [base,other] [reveal, decision]) "核实后的策略"
  let t ← unwrap (spendEstate base .grandmother)
  check ((spendEstate base .ladyWang).toOption.isNone && (spendEstate t .grandmother).toOption.isNone) "越权或重复发放"
  let a := {base with family := ⟨1,0,0,0,true,false⟩}
  let f := advance r a true
  let b := advance r a false
  check (f.family.cash == 0 && b.family.cash == 0 &&
    (f.person .daiyu).account.cash > (b.person .daiyu).account.cash) "多人供养优先级"
  IO.println "信息约束、决策权限与资源分配通过"

def modelChecks : IO Unit := do
  let r := standard.rules
  let chapters ← Corpus.read
  check (chapters.size == 120 && observations.length == 136 &&
    observations.all (fun s => s.alternatives.isEmpty)) "全本材料与人工选项未分离"
  let mut total := 0
  for i in [:120] do
    let some ch := chapters[i]? | throw (IO.userError "缺回")
    check (ch.lines.size > 50 && ch.lines[0]!.startsWith (Corpus.header (i+1)) &&
      !(history i (i+1)).isEmpty) s!"底本或事件缺失 {i+1}"
    let w ← unwrap (snapshot standard (i+1))
    let edges := Agency.successors r w
    let labels := edges.map (fun e => e.1.label)
    check (labels.eraseDups.length == labels.length && labels.contains "等待") "行动重复或缺失"
    for (a,t) in edges do
      let some u := Agency.execute r w a | throw (IO.userError a.label)
      check (u.period == w.period + 1 && t.family == u.family &&
        t.matchPlan == u.matchPlan && Agency.residents.all (fun p =>
          t.person p == u.person p && (w.alive p || !u.alive p))) a.label
    total := total + edges.length
  for (n,word) in [(45,"燕窩"),(57,"紫鵑"),(76,"湘云"),(89,"絕粒"),(97,"焚稿"),(98,"回光"),(120,"雨村")] do
    let text ← unwrap (Corpus.locate chapters n word)
    check (!(text.contains "匹配 0 行")) text
  let w ← unwrap (snapshot standard 58)
  let some ps := Agency.search r w 4096 3 | throw (IO.userError "搜索未完成")
  check ((ps.map Prod.fst).eraseDups.length == ps.length) "行动路径重复"
  for (as,t) in ps do
    let some u := Agency.play r w as | throw (IO.userError "动态路径非法")
    check (as.length == 3 && t.family == u.family && t.matchPlan == u.matchPlan &&
      t.person .daiyu == u.person .daiyu) "搜索与执行不一致"
  let some released := Agency.execute r w (.transfer .grandmother) | throw (IO.userError "移交失败")
  check ((Agency.execute r w .rent).isNone &&
    (Agency.execute r released .rent).isSome &&
    (Agency.execute r released (.transfer .grandmother)).isNone &&
    (Agency.execute r w (.transfer .ladyWang)).isNone) "移交未改变权限"
  let crisis ← unwrap (snapshot standard 97)
  let pairs := Agency.paired r crisis
  check (pairs.all (fun p => p.1.1.actor != p.1.2.actor) &&
    pairs.any (fun e => e.1 == (.eat,.tend .zijuan .daiyu) && e.2.alive .daiyu)) "同一期行动"
  let recovery : List Agency.Move := [.rest .daiyu, .rest .daiyu, .transfer .grandmother, .rent, .teach]
  let some endState := Agency.play r crisis recovery | throw (IO.userError "恢复路径非法")
  check (independent r (continueFast r endState 10000) .daiyu) "持续独立"
  IO.println s!"全本 120 回，逐回核对 {total} 个后继，第58回后三期重放 {ps.length} 条路径"

def commandChecks : IO Unit := do
  for (args, token) in [
      (["state","96","贾宝玉"],"认知 黛玉"),
      (["find","97","98","存活"],"不可达"),
      (["boundary","98","存活"],"第96回末"),
      (["boundary","120","独立生活"],"第56回末"),
      (["find","56","120","独立生活","--wage=2"],"不可达"),
      (["find","56","120","独立生活","--estate=0"],"不可达"),
      (["future","56","3","独立生活"],"贾母移交林家财产 → 黛玉迁居 → 黛玉授课"),
      (["future","97","1","存活"],"存活  1 条"),
      (["future","97","0","存活"],"初态"),
      (["actions","58","贾母移交林家财产"],"黛玉迁居"),
      (["walk","97","林黛玉休养","林黛玉休养","贾母移交林家财产","黛玉迁居","黛玉授课"],"独立生活 是"),
      (["pair","97","存活"],"存活  72 条"),
      (["future","56","3","独立生活","--estate=0"],"独立生活  0 条"),
      (["myth","7","76"],"已故"),
      (["state","98","--shock=3"],"体力 1/8"),
      (["trace","96","98","97.3=1"],"共同照料"),
      (["outcomes","96","98","林黛玉"],"人物状态 4 种"),
      (["routes","56","98","存活"],"并列方案 5"),
      (["routes","56","120","存活"],"并列方案 2"),
      (["routes","56","120","独立生活"],"并列方案 1"),
      (["strategy","96","98","存活"],"97.2=1 维持进食"),
      (["strategy","56","120","独立生活"],"需其他人配合"),
      (["scenes","56","57"],"57.7"),
      (["continue","120","100","57.7=1","80.2=1","80.3=1"],"独立生活 是")] do
    let msg ← unwrap (query standard args)
    check (msg.contains token) msg
  for args in [["actions","121"],["future","56","3","--budget=1"],["walk","56","黛玉迁居"],
      ["walk","97","999"],["state","121"],["find","80","50"],["play","98","57.6=1"],
      ["play","98","57.5=1","57.5=1"],["play","97","98.1=1"],["omit","94.1"],
      ["find","20","89","不存在"],["state","1","--cash=-1"],["state","0","--xyz=1"]] do
    check ((query standard args).toOption.isNone) s!"异常输入被接受 {args}"
  IO.println "命令行查询与无效输入通过"

open Hlm.Text Hlm.Text.Causal Experienment.Causal in
def causalChecks : IO Unit := do
  let chs ← Corpus.read
  let _ ← unwrap (validate chs samples)
  let p := exampleLaws
  let cut : Cut := ⟨96,some 23516⟩
  let base := atLine 96 23516
  let seen := samples.filter (before cut)
  let truncated := chs.extract 0 96
  let some ch := truncated[95]? | throw (IO.userError "第九十六回缺失")
  let partialBook := truncated.set! 95 {ch with lines := ch.lines.extract 0 (23516 - ch.first + 1)}
  let args := ["forecast","96@23516","9","诱发"]
  let report ← unwrap (inquiry chs args)
  check (report == (← unwrap (inquiry partialBook args)) && report.contains "期末死亡" &&
    !report.contains "期末存活" && !report.contains "23564") "截去吐血起的全部后文，病程预测发生变化"
  let beforeBlood := ["forecast","96@23557","9","诱发"]
  let atDoor := truncated.set! 95 {ch with lines := ch.lines.extract 0 (23557 - ch.first + 1)}
  let assisted ← unwrap (inquiry atDoor beforeBlood)
  check (assisted == (← unwrap (inquiry chs beforeBlood)) && assisted.contains "期末存活" &&
    assisted.contains "期末死亡" && !assisted.contains "23564") "秋纹到场后的推演依赖吐血后文"
  check (base.house.staff.isEmpty && (atLine 96 23537).house.staff == [.«紫鹃»] &&
    (atLine 96 23557).house.staff == [.«秋纹»,.«紫鹃»] &&
    (atLine 97 23572).house.staff == [.«雪雁»,.«紫鹃»]) "取帕、搀扶、归房时序不符"
  check (base == replay p watch (seen.flatMap Sample.input)) "病程使用了后文"
  check (samples.all (·.chapter < 98) && !(samples.any (fun r => [22252,22973].contains r.line)))
    "病程观察混入结局或病缓记录"
  check (estimate p watch ⟨120,none⟩ == estimate p watch ⟨97,none⟩) "第九十八回以后的结局影响预测"
  check (grid.length == 2592 && grid.eraseDups.length == grid.length) "参数网格有遗漏或重复"
  for r in samples do
    let c : Cut := ⟨r.chapter,some r.line⟩
    let s := estimate p watch c
    check (s == replay p watch ((samples.filter (·.line ≤ r.line)).flatMap Sample.input))
      s!"未来输入泄漏 L{r.line}"
    check (s.body.reserve > 0 && s.body.reserve ≤ p.capacity) s!"示例参数与在世证据冲突 L{r.line}"
    for d in decisions do
      let a := allocate p s d
      let staff := a.duties.map Prod.fst
      check (staff == s.house.staff && staff.eraseDups == staff) "人员重复分派"
      check (countDuty a.duties .«求援» == 0 || countDuty a.duties .«留守» > 0) "无人代守仍可离开求援"
      check (a.supply == .«无» || countDuty a.duties .«留守» > 0) "无人协助仍能补给"
      check (!s.body.refusing || !a.medication) "拒药时仍用药"
      check (!a.accepted || (countDuty a.duties .«求援» > 0 && s.house.publicReport)) "无求援获批"
    for t in frontier p s 4 do
      let some ds := pathTo p s t 4 | throw (IO.userError "缺少可达路径")
      check (ds.length == 4 && project p s ds == t) "合并状态后路径无法重放"
  let fluid := observe (observe (atLine 89 22190) .«水在手») .«愿饮»
  let dry := {p with foodEffect := false}
  check ((allocate p fluid watch).supply == .«白水» && advance p fluid watch == advance dry fluid watch &&
    (advance dry fluid watch).body.fasting) "饮水与食疗的作用混同"
  check ((available (known ⟨90,some 22236⟩ entries)).all (·.law != .serve))
    "第一口饮水后同次助饮仍可重复"
  let money := atLine 83 20834
  let paid := {p with transfer := true}
  let received := advance paid money watch
  check (money.house.advanceDenied && money.house.grant == .«受托» &&
    (advance p money watch).house.grant == .«受托» && received.house.grant == .«收到»)
    "受托、拒绝预支与到账未区分"
  let ill := observe received .«吐血»
  let spent := advance paid ill watch
  check ((allocate paid ill watch).supply == .«私购» && spent.house.grant == .«已用» &&
    (allocate paid spent watch).supply == .«无») "私助重复消费"
  let food := atLine 45 11478
  check (food.house.stock == 1 && (atLine 52 12988).house.stock == 0 &&
    (atLine 57 14189).house.stock == 0) "库存与转述供给混同"
  let hungry := atLine 89 22190
  let both := atLine 96 23564
  let alone := observe both (.«离开» .«秋纹»)
  check ((allocate p both request).accepted && !(allocate p alone request).accepted)
    "代守未限制求援"
  check ((allocate {p with renew := true} hungry request).supply == .«无» &&
    (allocate {p with renew := true} both request).supply == .«续供») "补给越过摄入条件"
  let first := {atLine 97 23677 with house.experienced := false}
  let prepared := advance p first request
  check (!prepared.house.experienced && prepared.house.covered && !prepared.house.pending &&
    (advance p prepared request).house.pending && (advance p prepared request).house.experienced &&
    !(advance p prepared watch).house.covered) "未求援过时应先安排雪雁代守，再行求援"
  let blocked := atLine 97 23679
  let relay := {p with relay := Relay.«园务»}
  let late := atLine 97 23779
  check (!(allocate relay blocked request).accepted && (allocate relay late request).accepted &&
    (allocate relay late ⟨false,true⟩).accepted &&
    !(allocate relay (atLine 97 23770) ⟨false,true⟩).accepted) "园务渠道或调派冲突失效"
  let atHome := estimate p watch ⟨58,none⟩
  let outside := {atHome with house := emptyHouse}
  check (atHome.house.living.residence == .«贾府» && !atHome.independent &&
    (frontier p outside 7).all (·.body.reserve == 2) &&
    (frontier p outside 8).all (·.body.reserve == 0)) "失去食宿后仍可无限恢复"
  for place in [Residence.«租住»,.«自有住所»] do
    for cash in [:6] do
      for income in [:4] do
        let l : Living := ⟨place,false,cash,income⟩
        let t := {outside with house.living := l}
        for n in [:24] do
          let u := project p t (List.replicate n watch)
          let loss := n * l.cost - (cash + n * income)
          check (u.body.reserve == p.capacity - loss && u.independent == (l.cost ≤ income))
            s!"第{n}期收支与体力不符 {cash} {income}"
  check ((atLine 89 22181).body.restricting && !(atLine 89 22181).body.fasting &&
    (atLine 90 22232).house.bowl == some .«白水» && (atLine 90 22236).house.bowl.isNone &&
    (atLine 90 22236).body.fasting && (atLine 90 22236).body.refusing &&
    !(atLine 91 22500).body.fasting) "减食、绝粒、饮水或复食时序错误"
  check ((atLine 83 20738).house.bowl.isSome && (atLine 83 20740).house.bowl.isNone &&
    (atLine 87 21658).house.bowl.isNone && (atLine 87 21669).house.bowl.isSome &&
    (atLine 87 21673).house.bowl.isNone) "把应允当成喝汤"
  check (!(allocate p (atLine 97 23591) watch).medication && (atLine 97 23674).house.taken &&
    (atLine 97 23578).body.despair && !(atLine 97 23578).body.refusing &&
    (atLine 97 23680).house.attending) "诊视、服药或求死意向混同"
  let pending := advance p both request
  let refused := advance p (observe pending .«拒药») watch
  check (pending.house.pending && refused.house.pending && refused.house.issued == 1 &&
    !(allocate p refused request).accepted && !(allocate p refused request).medication)
    "拒药后丢失待用药或重复申请"
  check ((atLine 90 22206).house.staff == [.«雪雁»] && (atLine 90 22226).house.staff.length == 2 &&
    (atLine 97 23682).house.staff == [.«紫鹃»] && (atLine 97 23716).house.staff == [.«雪雁»] &&
    (atLine 97 23788).house.staff == [.«李纨»,.«紫鹃»]) "在场人员与原文不符"
  let sent := advance p late ⟨false,false⟩
  check (!sent.house.drafted && !sent.house.staff.contains .«雪雁» &&
    sent.house.staff.contains .«紫鹃» && (advance p sent request).house.staff == sent.house.staff)
    "调派重复执行或已拒调的紫鹃离开"
  check ((advance paid blocked watch).house.grant == .«下落未明») "过期委托凭空到账"
  let last := project p blocked (List.replicate 6 request)
  check (last.body.reserve == 0 && (allocate p last request).duties.isEmpty &&
    (samples.flatMap Sample.input).foldl (ingest paid request) last == last) "死亡后仍能行动"
  check (classify p both 7 == .«均可达» && classify p blocked 6 == .«均死亡» &&
    classify {p with persistent := false} blocked 6 == .«均存活» &&
    classify {p with authorizations := 0} both 7 == .«均死亡») "关键条件敏感性异常"
  let mut schedules : List (List Decision) := [[]]
  for _ in [:6] do
    schedules := schedules.flatMap fun ds => decisions.map (· :: ds)
  let delivery := {p with relay := Relay.«偶达»}
  let merged := paired p delivery blocked 6
  let brute := (schedules.map (fun ds => (project p blocked ds,project delivery blocked ds))).eraseDups
  check (brute.length == merged.length && merged.all fun u =>
    brute.contains (u.baseline,u.changed) && u.schedule.length == 6 &&
    project p blocked u.schedule == u.baseline && project delivery blocked u.schedule == u.changed)
    "合并后的干预结果与全部 4096 种决策序列不一致"
  check (guaranteed p blocked 5 && !guaranteed p blocked 6 && possible p blocked 6)
    "可达性与照护者能保证的期限混同"
  let ongoing := atLine 97 23680
  let delivered : Response := ⟨false,false,true⟩
  let failed : Response := ⟨true,false,false⟩
  let approved : Response := ⟨true,true,false⟩
  check (responseStep p blocked watch delivered == advance p blocked watch &&
    (responseStep p ongoing watch delivered).body.acute < ongoing.body.acute &&
    !(responseStep p ongoing request failed).house.pending &&
    (responseStep p ongoing request approved).house.pending &&
    (responseStep p last request approved) == last) "常规送药、报信与公费审批未分离"
  for initial in [ongoing, atLine 97 23770, last, atHome] do
    let rec tree (s : Model) : Nat → Bool
      | 0 => s.body.reserve > 0
      | n+1 => decisions.any fun d => responses.all fun r => tree (responseStep p s d r) n
    for n in [:4] do
      check (tree initial n == guaranteed p initial n) "逆向推演结果与决策树不符"
  for d in [watch,request] do
    let mut traces : List (List Response) := [[]]
    for _ in [:4] do
      traces := traces.flatMap fun rs => responses.map (· :: rs)
    let bruteResponses := (traces.map fun rs =>
      rs.foldl (fun u r => responseStep p u d r) ongoing).eraseDups
    let mergedResponses := responseFrontier p ongoing d 4
    check (bruteResponses.length == mergedResponses.length &&
      bruteResponses.all mergedResponses.contains) "逐期响应去重后遗漏结果"
  for law in grid do
    let initial := estimate law watch ⟨97,none⟩
    let outcomes := frontier law initial 6
    check (!outcomes.isEmpty && outcomes.all fun u => u.body.reserve ≤ law.capacity &&
      u.house.issued ≤ law.authorizations && u.house.stock ≤ initial.house.stock &&
      (initial.body.reserve > 0 || u == initial)) "参数组合越过资源或生命边界"
  for (queryArgs,expected) in [
      (["responses","97@23679","6"],"持续留守 6 期  存活 0 种"),
      (["responses","97@23680","6"],"持续留守 6 期  存活"),
      (["after","97@23677","5","紫鹃为黛玉求援"],"期末存活"),
      (["after","83@20834","0","周瑞家的向紫鹃转交银两"],"私助 已转交"),
      (["after","96@23515","0","黛玉听到傻大姐透露的婚讯"],"忧虑 是"),
      (["after","96@23515","0","黛玉听到傻大姐透露的婚讯，黛玉向傻大姐追问"],"推演所得"),
      (["after","45@11468","0","黛玉一方收下宝钗赠物"],"库存 1"),
      (["after","12@2603","1","黛玉启程投往林如海处"],"居所 在途"),
      (["after","48@12055","1","黛玉向香菱讲诗"],"每期收入 0"),
      (["care","97@23677","5"],"后续 均可达"),
      (["living","58","8","租住","0","0"],"期末死亡"),
      (["living","58","20","租住","0","2"],"自给 是"),
      (["intervene","97@23679","6","续供"],"死亡→存活  1 种"),
      (["intervene","97","6","续供"],"死亡→存活  1 种"),
      (["intervene","97@23679","6","偶达"],"死亡→存活  4 种"),
      (["intervene","96","7","额度=0"],"存活→死亡  5 种"),
      (["course","97","容量=8"],"后续在世观测冲突"),
      (["forecast","97","6","续供"],"期末存活"),
      (["forecast","97@23679","6","续供","仅进食"],"期末死亡"),
      (["forecast","97@23679","6","续供"],"期末存活"),
      (["sensitivity","97","6"],"观测期耗尽 378  均存活 1656  均死亡 520  均可达 38")] do
    let value ← unwrap (inquiry chs queryArgs)
    check (value.contains expected) s!"病程查询异常 {queryArgs}"
  for invalid in [["forecast","98@23950","6"],["care","120","3"],["living","58","2","租住","-1","1"],
      ["after","97@23677","1","紫鹃为黛玉求援，紫鹃守候黛玉"],
      ["after","96@23515","0","黛玉向傻大姐追问，黛玉听到傻大姐透露的婚讯"],
      ["after","58","1","贾母移交林家财产"],["after","90@22236","0","紫鹃协助黛玉饮用"],["course","1"],["intervene","97","6","容量=20"],["forecast","96","-1"],["forecast","96","121"],
      ["forecast","96","7","容量=0"],["forecast","96","7","转报","偶达"],
      ["forecast","96","7","已故"],["sensitivity","97","6","续供"]] do
    check ((inquiry chs invalid).toOption.isNone) s!"无效病程参数未拒绝 {invalid}"
  let zero ← unwrap (inquiry chs ["forecast","96","0"])
  check (zero.contains "可达状态 1 种" && !zero.contains "第1期") "零期改变状态"
  IO.println s!"病程 {samples.length} 处，参数 {grid.length} 组，验证截断底本、资源约束和所有截点四期路径"

open Hlm.Text Hlm.Text.Continuity in
def continuityChecks : IO Unit := do
  let history := replay full empty entries
  let rows := deductions history
  let stripped := entries.map mask
  check (history == replay full empty stripped) "推演使用了待检验的原文结果"
  for r in rows do
    check (!r.source.isEmpty && r.source.all (fun n => n ≤ r.line && entries.any (·.line == n)))
      s!"跨回证据时间越界 L{r.line}"
    check (!protectedFact r.fact.rel) "跨回推演生成受保护事实"
  for k in choices do
    let paths := variants [k] entries
    check (!paths.isEmpty) "行动路径缺失"
    for path in paths do
      let reproduced := replay ⟨[],path.skipped⟩ empty entries
      check (path.state == reproduced) s!"跨场景分支无法重放 {label k}"
  let without (line : Nat) := replay ⟨[line],[]⟩ empty entries
  let changes (line : Nat) := (differs history (without line)).map (·.fact.rel)
  check ((changes 11468).contains .«另寻供给» && !(changes 11468).contains .«供给有报»)
    "私人赠予与日常供给报告混同"
  check ((changes 12055).contains .«评稿») "移除应允后仍使用讲诗经历"
  check ((changes 22244).contains .«辞访» && (changes 22244).contains .«求证意向»)
    "原有婚配预期未参与后续判断"
  check ((changes 22276).contains .«禁传后获知» && !(changes 22276).contains .«听闻»)
    "泄露与禁令未分离"
  check ((changes 22205).contains .«另求援助» && !(changes 22205).contains .«拒调»)
    "拒调依赖既往求援"
  check ((changes 23564).contains .«吐血再发» && (changes 23564).contains .«拒调»)
    "复发判断没有使用初次吐血证据"
  let stop : Cut := ⟨97,some 23770⟩
  let alternatives := variants [.«求援»] (entries.filter (visible stop))
  check (alternatives.length == 4) "第九十七回求援机会发生变化"
  let early := through full ⟨90,some 22252⟩ entries
  check (!has early ⟨.«危急»,.«黛玉»,.«黛玉»⟩ && has early ⟨.«有求援经历»,.«紫鹃»,.«黛玉»⟩)
    "病缓后的危急状态或求援记录有误"
  check (!(rows.any fun r => r.line ≥ 23950 && (r.fact.a == .«黛玉» || r.fact.b == .«黛玉»)))
    "死亡后出现新的在世活动"
  let witnessed := rows.filterMap (laterWitness entries)
  IO.println s!"全本跨场景推演 {rows.length} 项，见于同场后文 {witnessed.length} 项，核验 {choices.length} 类行动路径"

open Hlm.Text in
def evidenceChecks : IO Unit := do
  let chapters ← Corpus.read
  let _ ← unwrap (verify chapters entries)
  let rows := coverage chapters
  check (rows.length == 120 && rows.countP (fun r => r.2.1 > 0) == 99) "底本索引漂移"
  check (rows.all fun r => r.2.2.1 > 0) "逐回生活史存在空回"
  check ((known ⟨1,none⟩ entries).isEmpty) "神话混入人物事实"
  check (entries.all fun e => entries.any fun start => start.line == e.scene && start.scene == start.line)
    "场景缺少起始记录"
  check (Experienment.premises.length == (entries.flatMap Entry.facts).length) "公理索引与证据不符"
  let supported := (matchesBefore entries).map Prod.fst
  check ((laws.filter fun l => !supported.contains l) == [.remit]) "逐条回测结果变动"
  for (args,expected) in [
      (["life","89","90"],"逐渐减少进食"),
      (["state","70@17554"],"缓社"),
      (["person","120","藕官"],"离府"),
      (["why","48@12054","黛玉向香菱讲诗"],"应允"),
      (["why","48@12055","黛玉向香菱讲诗"],"可选"),
      (["future","28@6487","3"],"宝玉向黛玉解释"),
      (["walk","96@23515","黛玉听到傻大姐透露的婚讯","黛玉向傻大姐追问"],"推演所得"),
      (["axioms","98@23894"],"报丧"),
      (["terminal","34@8279"],"暂辞宝玉的赠物"),
      (["why","34@8280","黛玉一方收下宝玉赠物"],"须看后续表态"),
      (["why","34@8282","黛玉一方收下宝玉赠物"],"可选"),
      (["evolve","97@23770","另求援助"],"L22205"),
      (["vary","97@23770","求援"],"4 条"),
      (["vary","97@23770","求援","拒离"],"8 条"),
      (["ledger","90@22252"],"有求援经历"),
      (["contrast","97","22244"],"辞访"),
      (["theory"],"independent_care")] do
    let msg ← unwrap (inquiry chapters args)
    check (msg.contains expected) s!"查询结果异常 {args}"
  let refs ← unwrap (inquiry chapters ["refs","120"])
  check ((refs.splitOn "\n").length == 1496) "称谓行索引漂移"
  let mut transitions := 0
  let mut longest := 0
  let mut different := 0
  let mut runs := 0
  for e in entries do
    let c : Cut := ⟨e.chapter,some e.line⟩
    let s := known c entries
    check (s == known c (entries.filter (·.line ≤ e.line))) "后文泄漏"
    let w := world c entries
    check (w.history == profile c (entries.filter (·.line ≤ e.line))) "履历提前使用后文"
    let acts := available s
    check (acts.eraseDups == acts) "行动重复"
    for a in acts do
      check ((a.trigger :: a.conditions).all fun f =>
        entries.any fun source => visible c source && source.facts.contains f) "前提缺少可见证据"
      check (!protectedFact a.outcome.rel && !s.contains a.outcome) "推演覆盖了原文事实"
    for n in [:4] do
      for (as,t) in paths s n do
        check (as.length == n && run s as == some t) "规则路径无法重放"
        check ((project w as).map Hlm.Text.World.active == some t) "履历推演与规则路径不符"
    let results := terminal s
    let some (_,first) := results.head? | throw (IO.userError "缺少终止路径")
    if results.any (fun (_,u) => !u.all first.contains || !first.all u.contains) then
      check (s.any (fun f => f.rel == .«来历存疑»)) s!"新发现的终态分歧 L{e.line}"
      different := different + 1
    for (as,t) in results do
      check (run s as == some t && (available t).isEmpty) "终止路径无效"
      longest := max longest as.length
      runs := runs + 1
    transitions := transitions + acts.length
  for (n,line,word) in [(3,521,"启程"),(12,2602,"启程"),(45,11468,"收下"),
      (48,12055,"讲诗"),(48,12114,"评稿"),(76,19066,"联诗"),(82,20644,"守候"),
      (83,20738,"协助"),(83,20834,"转交"),(90,22232,"协助"),(96,23516,"追问"),(97,23677,"求援")] do
    let msg ← unwrap (inquiry chapters ["actions",s!"{n}@{line}"])
    check (msg.contains word && msg.contains "依据") msg
  for args in [["walk","58","贾母移交林家财产"],["walk","97","黛玉授课"],
      ["walk","48@12054","黛玉向香菱讲诗"],["actions","97@23952"],["state","0"],
      ["actions","58","--estate=6"],["future","48","-1"],["life","90","89"],["contrast","90","23515"],["vary","97","已故"],["life","0"],
      ["walk","83","周瑞家的向紫鹃转交银两","周瑞家的向紫鹃转交银两"]] do
    check ((inquiry chapters args).toOption.isNone) s!"越界或缺少依据的行动 {args}"
  let early ← unwrap (inquiry chapters ["ask","57@14192","居所"])
  let late ← unwrap (inquiry chapters ["ask","57","居所"])
  check (!early.contains "试探" && late.contains "试探") "试探消息提前泄漏"
  check (different > 0) "已知的受赠分歧消失"
  IO.println s!"终止路径 {runs} 条，最长 {longest} 步，终态事实集合有分歧的截点 {different} 个"
  IO.println s!"核验 {entries.length} 条原文材料，检查 {transitions} 个候选行动和全部三步内路径"

end StoryChecks

def main : IO Unit := do
  StoryChecks.causalChecks
  StoryChecks.continuityChecks
  StoryChecks.evidenceChecks
  StoryChecks.chapterChecks
  StoryChecks.searchChecks
  StoryChecks.informationChecks
  StoryChecks.modelChecks
  StoryChecks.commandChecks
  verifyScenario baseline 3 1 1 false none
  verifyScenario baseline 5 1 3 false none
  verifyScenario chapter45 3 4 0 false (some [pay, pay, gift])
  verifyScenario chapter45 5 6 1 false none
  verifyScenario chapter57 3 8 0 false (some [pay, pay, provision])
  verifyScenario chapter57 5 32 0 false (some [pay, pay, provision, pay, provision])
  verifyScenario interrupted 3 1 1 false none
  verifyScenario interrupted 5 1 3 false none
  verifyScenario authorized 3 1 0 true (some (List.replicate 3 pay))
  verifyScenario authorized 5 1 0 true (some (List.replicate 5 pay))
  verifyBoundaries
  verifyGrid
  IO.println "五组情境与边界检查通过"
