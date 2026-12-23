import experienment.Causal
import Hlm.StrategyCare

namespace Hlm.Text.Causal

open Experienment.Causal

def nameOf {α : Type} [Repr α] (v : α) : String :=
  let pieces := (reprStr v).replace "«" "" |>.replace "»" "" |>.replace ")" "" |>.splitOn " "
  String.intercalate " " (pieces.map fun x => (x.splitOn ".").getLastD "")

def yn (b : Bool) : String := if b then "是" else "否"

def parameters (p : Laws) : String :=
  s!"容量 {p.capacity}  药效 {p.relief}  追加公费额度 {p.authorizations}  食疗有效 {yn p.foodEffect}  日供延续 {yn p.renew}  私款到账 {yn p.transfer}  受阻后转报 {nameOf p.relay}  惊悸诱发 {yn p.relapse}  重症持续 {yn p.persistent}"

def parseLaws (args : List String) : Except String Laws := do
  let mut p := exampleLaws
  let mut seen := []
  for arg in args do
    let key := if ["偶达","转报"].contains arg then "渠道" else (arg.splitOn "=").headD ""
    if seen.contains key then throw s!"参数重复 {key}"
    seen := key :: seen
    match arg.splitOn "=" with
    | ["仅进食"] => p := {p with foodEffect := false}
    | ["续供"] => p := {p with renew := true}
    | ["到账"] => p := {p with transfer := true}
    | ["转报"] => p := {p with relay := .«园务»}
    | ["偶达"] => p := {p with relay := .«偶达»}
    | ["诱发"] => p := {p with relapse := true}
    | ["自缓"] => p := {p with persistent := false}
    | [k,v] =>
      let some n := v.toNat? | throw s!"需要非负整数 {arg}"
      match k with
      | "容量" => if n > 0 then p := {p with capacity := n} else throw "容量须为正数"
      | "药效" => p := {p with relief := n}
      | "额度" => p := {p with authorizations := n}
      | _ => throw s!"未知参数 {k}"
    | _ => throw "参数可用 容量=N 药效=N 额度=N 仅进食 续供 到账 转报 偶达 诱发 自缓"
  return p

def status (s : Model) : String :=
  let b := s.body
  let life := if b.reserve == 0 then "死亡" else "存活"
  s!"{life}  体力 {b.reserve}  病势 {b.acute}  见血史 {yn b.priorBlood}  惊悸 {yn b.agitated}  忧虑 {yn b.troubled}  求死意向 {yn b.despair}  限食 {yn b.restricting}  绝粒 {yn b.fasting}  拒药 {yn b.refusing}"

def resources (h : Household) : String :=
  let team := String.intercalate "、" (h.staff.map nameOf)
  let l := h.living
  s!"居所 {nameOf l.residence}  计入余额 {l.cash}  每期收入 {l.income}  自付食宿 {l.cost}  本期缺口 {l.shortfall}  独立供养 {yn l.independent}\n在场 {team}  求援经历 {yn h.experienced}  征调 {yn h.drafted}  已拒调 {yn h.refusedDraft}  仍请医 {yn h.attending}  已开方 {yn h.prescription}  药在手 {yn h.medicine}  上房无人 {yn h.absent}  转报受阻 {yn h.blocked}  库存 {h.stock}  私助 {nameOf h.grant}  拒预支 {yn h.advanceDenied}  日供转述 {yn h.dailyReport}  公费转述 {yn h.publicReport}  已批 {h.issued}  下期待用 {yn h.pending}"

def allocationText (p : Laws) (s : Model) (d : Decision) : String :=
  let a := allocate p s d
  let jobs := String.intercalate "、" (a.duties.map fun (w,r) => nameOf w ++ nameOf r)
  let v := balance p s.body a s.house.living
  let reply := if countDuty a.duties .«求援» == 0 then ""
    else if a.accepted then "下期获药" else "未获追加"
  s!"{jobs} {reply}  食宿缺口 {s.house.living.shortfall}  补给 {nameOf a.supply}  用药 {yn a.medication}  负担 {v.strain}  支持 {v.support}  病势减量 {min v.healing s.body.acute}  休养 {v.rest}"

def course (p : Laws) (rows : List Sample) : String := Id.run do
  let mut s := start p
  let mut lines := #[]
  for r in rows do
    if s.body.reserve == 0 then
      lines := lines.push s!"模型已在 L{r.line} 前耗尽，与后续在世观测冲突，停止更新"
      break
    let mut detail := ""
    for x in r.input do
      if period x then detail := "  " ++ allocationText p (observe s x) watch
      s := ingest p watch s x
    let evidence := String.intercalate "、" (r.input.map fun signal =>
      match signal with
      | .«离开» who => s!"当期不再计入{nameOf who}"
      | _ => nameOf signal)
    lines := lines.push s!"第{r.chapter}回 L{r.line}  {r.anchor}  {evidence}{detail}\n  {status s}"
  return String.intercalate "\n" (lines.toList ++ [resources s.house])

def witness (p : Laws) (s t : Model) (n : Nat) : Except String String := do
  let some ds := pathTo p s t n | throw "缺少可达路径"
  unless ds.length == n && project p s ds == t do throw "路径复核失败"
  let mut u := s
  let mut rows := #[s!"期末{status t}  自给 {yn t.independent}  余额 {t.house.living.cash}"]
  for (d,i) in ds.zipIdx do
    if u.body.reserve == 0 then break
    let next := advance p u d
    rows := rows.push s!"  第{i+1}期  {allocationText p u d}  体力 {u.body.reserve}→{next.body.reserve}  病势 {u.body.acute}→{next.body.acute}"
    u := next
  return String.intercalate "\n" rows.toList

def forecast (p : Laws) (s : Model) (n : Nat) : Except String String := do
  let ends := frontier p s n
  let alive := ends.filter (·.body.reserve > 0)
  let dead := ends.filter (·.body.reserve == 0)
  let mut lines := #[status s,resources s.house,
    s!"无新外部事件，推演 {n} 期  可达状态 {ends.length} 种  存活 {alive.length} 种  死亡 {dead.length} 种"]
  if let some t := (alive.mergeSort (fun a b => a.body.reserve ≥ b.body.reserve)).head? then
    lines := lines.push (← witness p s t n)
  if let some t := dead.head? then lines := lines.push (← witness p s t n)
  return String.intercalate "\n" lines.toList

structure Comparison where
  baseline : Model
  changed : Model
  schedule : List Decision
  deriving Repr, DecidableEq

def paired (p q : Laws) (s : Model) (n : Nat) : List Comparison := Id.run do
  let mut states : List Comparison := [⟨s,s,[]⟩]
  for _ in [:n] do
    let mut next : List Comparison := []
    for u in states do
      for d in decisions do
        let a := advance p u.baseline d
        let b := advance q u.changed d
        unless next.any (fun v => v.baseline == a && v.changed == b) do
          next := ⟨a,b,d :: u.schedule⟩ :: next
    states := next.reverse
  return states.map fun u => {u with schedule := u.schedule.reverse}

def comparison (p q : Laws) (s : Model) (n : Nat) : Except String String := do
  if s.body.reserve == 0 then throw "截点前体力已耗尽"
  unless p.capacity == q.capacity && p.relief == q.relief && p.foodEffect == q.foodEffect && p.persistent == q.persistent &&
      p.relapse == q.relapse do throw "intervene 只改变截点以后的续供、到账、额度和转报渠道"
  let results := paired p q s n
  let mut lines := #[s!"截点状态  {status s}",resources s.house,s!"原条件  {parameters p}",
    s!"干预后  {parameters q}",s!"同一初态和决策序列，比较 {n} 期  期末状态对 {results.length} 种"]
  for r in results do
    unless r.schedule.length == n && project p s r.schedule == r.baseline &&
        project q s r.schedule == r.changed do throw "干预路径无法重放"
  for (fromAlive,toAlive) in [(false,true),(true,false),(true,true),(false,false)] do
    let selected := results.filter fun r =>
      (r.baseline.body.reserve != 0) == fromAlive && (r.changed.body.reserve != 0) == toAlive
    let word := fun (alive : Bool) => if alive then "存活" else "死亡"
    lines := lines.push s!"{word fromAlive}→{word toAlive}  {selected.length} 种"
    if fromAlive == toAlive then continue
    let some r := selected.head? | continue
    let mut a := s
    let mut b := s
    for (d,i) in r.schedule.zipIdx do
      let showStep := fun (law : Laws) (t : Model) =>
        if t.body.reserve == 0 then "已死亡" else allocationText law t d
      let left := showStep p a
      let right := showStep q b
      a := advance p a d
      b := advance q b d
      lines := lines.push s!"  第{i+1}期  原条件  {left}  余力 {a.body.reserve}\n           干预后  {right}  余力 {b.body.reserve}"
  return String.intercalate "\n" lines.toList

inductive Result where
  | «观测期耗尽» | «均存活» | «均死亡» | «均可达»
  deriving Repr, DecidableEq

def classify (p : Laws) (s : Model) (n : Nat) : Result :=
  if s.body.reserve == 0 then .«观测期耗尽» else
  let ends := frontier p s n
  if ends.all (·.body.reserve > 0) then .«均存活»
  else if ends.all (·.body.reserve == 0) then .«均死亡» else .«均可达»

def grid : List Laws :=
  [8,16,24].flatMap fun cap =>
  [0,1,2].flatMap fun relief =>
  [0,1,2].flatMap fun quota =>
  [false,true].flatMap fun benefit =>
  [false,true].flatMap fun renew =>
  [false,true].flatMap fun paid =>
  [Relay.«受阻»,.«偶达»,.«园务»].flatMap fun relay =>
  [false,true].flatMap fun relapse =>
  [false,true].map fun sustained =>
    ⟨cap,relief,benefit,renew,paid,quota,relay,relapse,sustained⟩

def distribution (xs : List (Laws × Result)) : String :=
  String.intercalate "  " <| [.«观测期耗尽»,.«均存活»,.«均死亡»,.«均可达»].map fun r =>
    s!"{nameOf (r : Result)} {xs.countP (·.2 == r)}"

def sensitivity (c : Cut) (n : Nat) : String := Id.run do
  let cases := grid.map fun p => (p,classify p (estimate p watch c) n)
  let mut lines := #[s!"全程采用同组假设，截点后推演 {n} 期  {cases.length} 组参数，按组计数\n{distribution cases}"]
  let factors : List (String × (Laws → Nat)) :=
    [("容量",Laws.capacity),("药效",Laws.relief),("额度",Laws.authorizations),
     ("食疗有效",fun p => p.foodEffect.toNat),("续供",fun p => p.renew.toNat),("到账",fun p => p.transfer.toNat),
     ("诱发",fun p => p.relapse.toNat),("重症持续",fun p => p.persistent.toNat)]
  for (k,f) in factors do
    for value in (grid.map f).eraseDups do
      lines := lines.push s!"{k}={value}  {distribution (cases.filter (fun v => f v.1 == value))}"
  for relay in [Relay.«受阻»,.«偶达»,.«园务»] do
    lines := lines.push s!"渠道={nameOf relay}  {distribution (cases.filter (fun v => v.1.relay == relay))}"
  return String.intercalate "\n" lines.toList

def uncertainty (s : Model) (n : Nat) : String := Id.run do
  let mut lines := #[status s, resources s.house,
    "逐期分别考虑未转达、转达未获批、转达且获批。仍请医时另考虑常规药物是否送到，每期至多一份"]
  for (name,d) in [("留守",watch),("求援",request)] do
    let ends := responseFrontier exampleLaws s d n
    let alive := ends.countP (·.body.reserve > 0)
    lines := lines.push s!"持续{name} {n} 期  存活 {alive} 种  死亡 {ends.length-alive} 种"
  lines := lines.push s!"根据每期状态选择照护行动  存在存活路径 {yn (possible exampleLaws s n)}  对所有响应均可存活的策略 {yn (guaranteed exampleLaws s n)}"
  return String.intercalate "\n" lines.toList

def heading (rows : List Sample) : String :=
  let last := rows.getLast?.map (·.line) |>.getD 0
  s!"病程推演  取材至 L{last}  {rows.length} 处观测  按病程事件计期，截点前不追加假设性求援"

def query (chs : Array Story.Corpus.Chapter) (c : Cut) (cmd : String) (args : List String) :
    Except String String := do
  let rows := samples.filter (before c)
  validate chs rows
  if rows.isEmpty then throw "截点前尚无病程依据"
  if c.chapter > 97 && cmd != "course" then
    throw "病程预测截点止于第九十七回。第九十八回含报丧和倒叙，须选取此前的截点"
  let title := heading rows
  if cmd == "course" then
    let p ← parseLaws args
    return s!"{title}\n假设  {parameters p}\n{course p rows}"
  let token :: opts := args | throw "请输入推演期数"
  let some n := token.toNat? | throw "期数须为非负整数"
  if n > 120 then throw "一次查询支持 0 至 120 期"
  if cmd == "responses" then
    unless opts.isEmpty do throw "responses 使用示例参数"
    return s!"{title}\n{uncertainty (estimate exampleLaws watch c) n}"
  if cmd == "sensitivity" then
    unless opts.isEmpty do throw "sensitivity 使用完整参数网格"
    return s!"{title}\n{sensitivity c n}"
  if cmd == "living" then
    let [place,money,wage] := opts | throw "用法为 living 截点 期数 租住或自有住所 余额 收入"
    let some cash := money.toNat? | throw "余额须为非负整数"
    let some income := wage.toNat? | throw "收入须为非负整数"
    let residence ← match place with
      | "租住" => pure Residence.«租住»
      | "自有住所" => pure Residence.«自有住所»
      | _ => throw "居所须为租住或自有住所"
    let initial := estimate exampleLaws watch c
    let s := {initial with house := {emptyHouse with living := ⟨residence,false,cash,income⟩}}
    let result ← forecast exampleLaws s n
    return s!"{title}\n假设已独立居住，撤去原有家庭资源。食宿以模型单位计，金额和收入由查询指定\n{result}"
  let p ← parseLaws opts
  if cmd == "intervene" then
    let result ← comparison exampleLaws p (estimate exampleLaws watch c) n
    return s!"{title}\n{result}"
  let initial := estimate p watch c
  if initial.body.reserve == 0 then throw "所选参数在观测期内已经耗尽体力，请用 course 核对冲突位置"
  let report ← forecast p initial n
  return s!"{title}\n假设  {parameters p}\n{report}"

end Hlm.Text.Causal
