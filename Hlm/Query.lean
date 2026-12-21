import Hlm.Theorems
import Hlm.Agency

namespace Hlm.Story

def matchText : MatchPlan → String
  | .open => "未定"
  | .lin => "黛玉"
  | .xue => "宝钗"
  | .elsewhere => "另聘他人"

def homeText : Home → String
  | .family => "本家"
  | .mansion => "贾府"
  | .garden => "大观园"
  | .own => "独居"
  | .away => "外地"
  | .cloister => "出家"

def yn (yes : Bool) := if yes then "是" else "否"

def describe (r : Rules) (w : World) (who : Person) : String :=
  let p := w.person who
  let m := p.mind
  let status := if w.alive who then homeText p.home else "已故"
  let ties := cast.filterMap fun q =>
    let n := w.trust who q
    if n == 0 then none else some s!"{q.name} {n}"
  String.intercalate "\n" [
    s!"{who.name}  {status}  体力 {p.vitality}/{r.vitalityCap}  病情 {p.illness}  忧虑 {m.distress}  落泪 {m.tears} 次",
    s!"现金 {p.account.cash}  赠物 {p.account.gifts}  累计缺口 {p.account.gap}  技艺 {p.skill}  独立生活 {yn (independent r w who)}",
    s!"进食 {yn p.mind.appetite}  授课 {yn p.working}  关系列表 {String.intercalate "、" ties}",
    s!"宝玉婚事  认知 {matchText m.belief}  已核实 {yn m.confirmed}  决定 {matchText w.matchPlan.decision}  已成婚 {yn w.matchPlan.married}",
    s!"贾府  余款 {w.family.cash}  负债 {w.family.debt}  供养安排 {yn w.family.supply}  理家 {w.manager.name}  婚事主事 {w.authority.name}",
    s!"林家代管财产 {w.estate}  已移交 {yn w.released}  紫鹃知供给来由 {yn w.sourceKnown}  结算 {w.period} 期"]

def numbered (ss : Script) : List (String × Scene) := Id.run do
  let mut n := 0
  let mut last := 0
  let mut out := []
  for s in ss do
    n := if s.chapter == last then n + 1 else 1
    last := s.chapter
    out := (s!"{last}.{n}", s) :: out
  return out.reverse

def listScenes (ss : Script) : String := String.intercalate "\n" <|
  (numbered ss).map fun (id, s) =>
    let options := s.alternatives.zipIdx.map fun (a, i) => s!"{i+1}={a.label}"
    String.intercalate "  " ([id, s.written.label] ++ options)

def delta (ss : Script) (is : List Nat) : String :=
  let changes := ((numbered ss).zip is).filterMap fun ((id, s), i) => do
    guard (i != 0)
    let c ← s.options[i]?
    return s!"{id}={i} {c.label}"
  if changes.isEmpty then "按原路径" else String.intercalate "，" changes

def analyze (r : Rules) (w : World) (ss : Script) (queries : List Goal) : String := Id.run do
  let ps := enumerate r w ss
  if ps.isEmpty then return "无完整路径"
  let mut lines := [s!"完整路径 {ps.length}"]
  for g in queries do
    let test := g.test r
    let count := ps.countP (fun p => test p.2)
    let some best := closest ps test | lines := lines ++ [s!"{g.name}  不可达"]; continue
    let verdict := if unavoidable ps test then "全部路径"
      else if forcedBy r w ss test then "黛玉有保障策略" else "需其他人配合"
    lines := lines ++ [s!"{g.name}  {count} 条  {verdict}",
      s!"  全体人物最少改动 {edits best}  {delta ss best.1}"]
  return String.intercalate "\n" lines

def policy (r : Rules) (goal : World → Bool) (ws : List World) (history : String) :
    List (String × Scene) → Except String (List String)
  | [] => do
    requireThat (!ws.isEmpty && ws.all goal) "没有可确保目标的策略"
    return []
  | (id, s) :: rest => do
    let mut lines := []
    let classes := groups ws
    for group in classes do
      let some first := group.head? | throw "缺少可观察状态"
      let p := first.person .daiyu
      let cue := if classes.length == 1 then history else
        history ++ s!" [{id} 体力{p.vitality} 病{p.illness} 忧{p.mind.distress} 技艺{p.skill} 婚讯{matchText p.mind.belief} 核实{yn p.mind.confirmed} 财产移交{yn first.released}]"
      if s.owner == some .daiyu then
        let some (i, choice, next) := s.options.zipIdx.findSome? (fun (c, i) => do
          let next ← group.mapM fun w => (enact r w c).toOption
          guard (guarantees r goal next (rest.map Prod.snd))
          return (i, c, next)) | throw "黛玉没有可确保目标的策略"
        if i != 0 then lines := lines ++ [s!"{cue} {id}={i} {choice.label}"]
        lines := lines ++ (← policy r goal next cue rest)
      else
        let next := group.map (responses r s)
        requireThat (next.all fun xs => !xs.isEmpty) "存在无合法后继的情境"
        lines := lines ++ (← policy r goal next.flatten cue rest)
    return lines

def showPolicy (r : Rules) (w : World) (ss : Script) (g : Goal) : Except String String := do
  let test := g.test r
  if !(remainsPossible r test w ss) then return s!"{g.name}  不可达"
  if !(forcedBy r w ss test) then return s!"{g.name}  需其他人配合"
  let lines ← policy r test [w] "" (numbered ss)
  if lines.isEmpty then return s!"{g.name}  黛玉保持原选择即可"
  return String.intercalate "\n" ([s!"{g.name}  黛玉的策略改动"] ++ lines.eraseDups)

def outcomes (r : Rules) (w : World) (ss : Script) (who : Person) : String := Id.run do
  let ps := enumerate r w ss
  let states := (ps.map fun p => p.2.person who).eraseDups
  let mut lines := [s!"{who.name}  人物状态 {states.length} 种  完整路径 {ps.length} 条"]
  for v in states do
    let paths := ps.filter (fun p => p.2.person who == v)
    let some p := paths.minOn? edits | continue
    let status := if v.vitality == 0 then "已故" else homeText v.home
    lines := lines ++ [
      s!"{status}  体力 {v.vitality}  病 {v.illness}  忧 {v.mind.distress}  现金 {v.account.cash}  缺口 {v.account.gap}  婚事认知 {matchText v.mind.belief}  核实 {yn v.mind.confirmed}  进食 {yn v.mind.appetite}  授课 {yn v.working}  技艺 {v.skill}  落泪 {v.mind.tears}  赠物 {v.account.gifts}  照料 {v.care}",
      s!"  {paths.length} 条  {delta ss p.1}"]
  return String.intercalate "\n" lines

def alternatives (r : Rules) (w : World) (ss : Script) (g : Goal) : String := Id.run do
  let ps := enumerate r w ss
  if ps.isEmpty then return "无完整路径"
  let some best := closest ps (g.test r) | return g.name ++ "  不可达"
  let xs := ps.filter (fun p => edits p == edits best && g.test r p.2)
  return String.intercalate "\n" <|
    [s!"{g.name}  最少改动 {edits best}  并列方案 {xs.length}"] ++ xs.map (fun p => delta ss p.1)

def resolve (ss : Script) (args : List String) : Except String (List Nat) := do
  let rows := numbered ss
  let mut used := []
  let mut is := List.replicate ss.length 0
  for a in args do
    let [id, raw] := a.splitOn "=" | throw "用 回.场=选项 指定改动"
    let some k := raw.toNat? | throw s!"选项无效 {a}"
    let i := rows.findIdx (fun p => p.1 == id)
    let some (_, s) := rows[i]? | throw s!"场次无效 {id}"
    requireThat (!used.contains id && k < s.options.length) s!"重复场次或选项越界 {a}"
    used := id :: used
    is := is.set i k
  return is

def omitScene (setting : Setting) (id : String) : Outcome := do
  let rows := numbered book
  requireThat (rows.any fun p => p.1 == id) s!"场次无效 {id}"
  original setting.rules (initial setting) ((rows.filter fun p => p.1 != id).map Prod.snd)

def trace (s : Setting) (past last : Nat) (edits : List String) : Except String String := do
  let ss := between 0 last
  let selections ← resolve ss edits
  let mut w := initial s
  let mut lines := []
  for ((id, sc), i) in (numbered ss).zip selections do
    let t ← replay s.rules w [sc] [i]
    let p := t.person .daiyu
    let before := (w.person .daiyu).vitality
    let after := p.vitality
    if sc.chapter > past then
      let some c := sc.options[i]? | throw s!"选项无效 {id}"
      lines := s!"{id} {c.label}  黛玉体力 {before}→{after}  病 {p.illness}  忧 {p.mind.distress}  贾府余款 {t.family.cash}  债 {t.family.debt}" :: lines
    w := t
  return String.intercalate "\n" lines.reverse

def number (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"无法识别数字 {s}"

def interval (a b : String) : Except String (Nat × Nat) := do
  let past ← number a
  let last ← number b
  requireThat (past ≤ last && last ≤ 120) "需要 0 ≤ 起点回末 ≤ 终点回末 ≤ 120"
  return (past, last)

def selectGoals (args : List String) : Except String (List Goal) := do
  if args.isEmpty then return goals
  args.mapM fun name => do
    let some g := goals.find? (fun g => g.name == name) | throw s!"未定义目标 {name}"
    return g

def inspectAt (s : Setting) (n : Nat) (p : Person) : Except String String := do
  let w ← snapshot s n
  return s!"第{n}回末\n{describe s.rules w p}"

def sensitivity (s : Setting) (last : Nat) : Except String String := do
  requireThat (last ≤ 120) "回目越界"
  let mut rows := []
  for shock in [:9] do
    let config := {s with rules := {s.rules with shock}}
    let result := match snapshot config last with
      | .ok w => s!"体力 {(w.person .daiyu).vitality}  存活 {yn (w.alive .daiyu)}"
      | .error msg => msg
    rows := s!"婚讯冲击 {shock}  {result}" :: rows
  return String.intercalate "\n" rows.reverse

def boundary (s : Setting) (last : Nat) (g : Goal) : Except String String := do
  requireThat (last ≤ 120) "回目越界"
  let mut w := initial s
  for n in [:last + 1] do
    if n > 0 then w ← original s.rules w (between (n - 1) n)
    unless remainsPossible s.rules (g.test s.rules) w (between n last) do
      if n == 0 then return s!"{g.name}  自开篇即不可达"
      return s!"{g.name}  目标第{last}回末  最晚可改写起点第{n-1}回末  固定至第{n}回末后不可达"
  return s!"{g.name}  原路径在第{last}回末满足目标"

def configure (s : Setting) (args : List String) : Except String Setting := do
  let mut current := s
  for a in args do
    let [key, raw] := a.splitOn "=" | throw s!"参数格式有误 {a}"
    let n ← number raw
    let r := current.rules
    let h := current.household
    current ← match key with
      | "--shock" => pure {current with rules := {r with shock := n}}
      | "--relief" => pure {current with rules := {r with relief := n}}
      | "--wage" => pure {current with rules := {r with wage := n}}
      | "--rent" => pure {current with rules := {r with rent := n}}
      | "--basic" => pure {current with rules := {r with basic := n}}
      | "--treatment" => pure {current with rules := {r with treatment := n}}
      | "--estate" => pure {current with estate := n}
      | "--cash" => pure {current with pocket := n}
      | "--family" => pure {current with household := {h with cash := n}}
      | "--tears" => pure {current with rules := {r with tearLimit := if n == 0 then none else some n}}
      | _ => throw s!"未知参数 {key}"
  return current

def revised (s : Setting) (n : Nat) (args : List String) : Outcome := do
  requireThat (n ≤ 120) "回目越界"
  let ss := between 0 n
  replay s.rules (initial s) ss (← resolve ss args)

def continueFast (r : Rules) (w : World) (n : Nat) : World := Id.run do
  let mut t := w
  for _ in [:n] do
    let u := advance r t false
    let d := u.person .daiyu
    let b := u.person .baoyu
    let c := u.person .baochai
    t := {u with person := fun
      | .daiyu => d
      | .baoyu => b
      | .baochai => c
      | p => w.person p}
  return t

def Agency.Move.label : Agency.Move → String
  | .wait => "等待"
  | .visit p => p.name ++ "入府"
  | .study p => p.name ++ "习诗"
  | .rest p => p.name ++ "休养"
  | .cry p => p.name ++ "落泪"
  | .meet a b => a.name ++ "结识" ++ b.name
  | .tend a b => a.name ++ "照料" ++ b.name
  | .share a b => a.name ++ "赠物给" ++ b.name
  | .tell a b => a.name ++ "转告婚讯给" ++ b.name
  | .verify a b => a.name ++ "向" ++ b.name ++ "核实婚讯"
  | .mediate p => p.name ++ "为宝黛提亲"
  | .decide p b => p.name ++ "定亲" ++ matchText b
  | .marry p => p.name ++ "主持婚礼"
  | .transfer p => p.name ++ "移交林家财产"
  | .provision p => p.name ++ "切换府内供养"
  | .priority p => p.name ++ "优先供给黛玉"
  | .fast => "黛玉绝食"
  | .eat => "黛玉进食"
  | .rent => "黛玉迁居"
  | .teach => "黛玉授课"

def walk (r : Rules) (w : World) (inputs : List String) (menu : Bool) : Except String String := do
  let mut t := w
  let mut lines := #[]
  for (token, i) in inputs.zipIdx do
    let options := Agency.successors r t
    let choice := match token.toNat? with
      | some k => options[k]?
      | none => options.find? fun e => e.1.label == token
    let some (a,u) := choice | throw s!"第{i+1}期不可执行「{token}」"
    t := u
    let d := t.person .daiyu
    lines := lines.push s!"第{i+1}期  {a.label}  体力 {d.vitality}  病情 {d.illness}  忧虑 {d.mind.distress}  现金 {d.account.cash}"
  lines := lines.push (describe r t .daiyu)
  if menu then
    let options := Agency.successors r t
    lines := lines.push s!"下一期合法行动 {options.length} 项"
    for ((a,_),i) in options.zipIdx do
      lines := lines.push s!"{i}  {a.label}"
  return String.intercalate "\n" lines.toList

def jointReport (r : Rules) (w : World) (goalsToTest : List Goal) : String := Id.run do
  let ps := Agency.paired r w
  let mut lines := #[s!"同一期两人先后行动  合法次序 {ps.length} 种"]
  for g in goalsToTest do
    let paths := ps.filter fun p => g.test r p.2
    let some ((a,b),_) := paths.head? |
      lines := lines.push s!"{g.name}  0 条"
      continue
    lines := lines.push s!"{g.name}  {paths.length} 条  {a.label} → {b.label}"
  return String.intercalate "\n" lines.toList

def forecast (r : Rules) (w : World) (n k budget : Nat) (targets : List Goal) :
    Except String String := do
  let some ps := Agency.search r w budget k |
    throw s!"待展开路径超过每层预算 {budget}，未完成穷举。可调整 --budget 或缩短期数"
  let mut lines := #[s!"第{n}回末起  推演 {k} 期  合法路径 {ps.length} 条"]
  for g in targets do
    let paths := ps.filter fun p => g.test r p.2
    let some examplePath := paths.minOn? (fun p => p.1.countP (· != .wait)) |
      lines := lines.push s!"{g.name}  0 条"
      continue
    let names := examplePath.1.map Agency.Move.label
    let witness := if names.isEmpty then "初态" else String.intercalate " → " names
    let scope := if !ps.isEmpty && ps.all (fun p => g.test r p.2) then "全部路径" else "部分路径"
    lines := lines.push s!"{g.name}  {paths.length} 条  {scope}  {witness}"
  return String.intercalate "\n" lines.toList

def query (initialSetting : Setting) (input : List String) : Except String String := do
  let (parameters, args) := input.partition (fun a => a.startsWith "--")
  let (limits, params) := parameters.partition (fun a => a.startsWith "--budget=")
  let s ← configure initialSetting params
  let budget ← match limits with
    | [] => pure 10000
    | [a] => number (a.drop 9).toString
    | _ => throw "重复设置搜索预算"
  let comparison := fun text => "章回对照（固定备选项）\n" ++ text
  match args with
  | [] => forecast s.rules (← snapshot s 97) 97 1 budget goals
  | "pair" :: n :: names => return jointReport s.rules (← snapshot s (← number n)) (← selectGoals names)
  | "actions" :: n :: inputs => walk s.rules (← snapshot s (← number n)) inputs true
  | "walk" :: n :: inputs => walk s.rules (← snapshot s (← number n)) inputs false
  | ["state", n] => inspectAt s (← number n) .daiyu
  | "state" :: n :: name :: changes =>
    let some p := cast.find? (fun p => p.name == name) | throw s!"未知人物 {name}"
    let w ← revised s (← number n) changes
    return s!"第{n}回末\n{describe s.rules w p}"
  | ["scenes", a, b] =>
    let (past, last) ← interval a b
    return comparison (listScenes (between past last))
  | "trace" :: a :: b :: changes =>
    let (past, last) ← interval a b
    trace s past last changes
  | ["omit", id] =>
    let w ← omitScene s id
    return describe s.rules w .daiyu
  | "play" :: n :: changes =>
    let last ← number n
    requireThat (last ≤ 120) "回目越界"
    let ss := between 0 last
    let is ← resolve ss changes
    let t ← replay s.rules (initial s) ss is
    return delta ss is ++ "\n" ++ describe s.rules t .daiyu
  | "find" :: a :: b :: args =>
    let (past, last) ← interval a b
    let (changes, targets) := args.partition (fun v => v.contains '=')
    let w ← revised s past changes
    return comparison (analyze s.rules w (between past last) (← selectGoals targets))
  | "outcomes" :: a :: b :: name :: changes =>
    let (past, last) ← interval a b
    let some p := cast.find? (fun p => p.name == name) | throw s!"未知人物 {name}"
    let w ← revised s past changes
    return comparison (outcomes s.rules w (between past last) p)
  | "routes" :: a :: b :: name :: changes =>
    let (past, last) ← interval a b
    let some g := goals.find? (fun g => g.name == name) | throw s!"未定义目标 {name}"
    let w ← revised s past changes
    return comparison (alternatives s.rules w (between past last) g)
  | "strategy" :: a :: b :: name :: changes =>
    let (past, last) ← interval a b
    let some g := goals.find? (fun g => g.name == name) | throw s!"未定义目标 {name}"
    let w ← revised s past changes
    return comparison (← showPolicy s.rules w (between past last) g)
  | "future" :: n :: len :: args =>
    let past ← number n
    let (changes, targets) := args.partition (fun v => v.contains '=')
    let w ← if changes.isEmpty then snapshot s past else revised s past changes
    forecast s.rules w past (← number len) budget (← selectGoals targets)
  | "continue" :: n :: len :: args =>
    let w ← revised s (← number n) args
    let k ← number len
    return describe s.rules (continueFast s.rules w k) .daiyu
  | ["sensitivity", n] => sensitivity s (← number n)
  | ["boundary", n, name] =>
    let some g := goals.find? (fun g => g.name == name) | throw s!"未定义目标 {name}"
    return comparison (← boundary s (← number n) g)
  | ["myth", cap, n] =>
    let k ← number cap
    requireThat (k > 0) "泪尽阈值须为正数"
    inspectAt {s with rules := {s.rules with tearLimit := some k}} (← number n) .daiyu
  | _ => throw "命令为 actions、pair、walk、source、state、scenes、trace、omit、play、find、outcomes、routes、strategy、future、continue、boundary、sensitivity、myth 或 economy"

end Hlm.Story
