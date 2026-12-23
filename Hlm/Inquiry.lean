import Hlm.Forecast
import Hlm.Joint
import experienment.Theory

namespace Hlm.Text

def label {α : Type} [Repr α] (v : α) : String :=
  (((reprStr v).splitOn ".").getLastD "").replace "«" "" |>.replace "»" ""

def Entry.show (e : Entry) : String :=
  s!"第{e.chapter}回 L{e.line}  {label (evidenceLevel e.voice)}  {e.finding}"

def Action.name (x : Action) : String :=
  let a := label x.actor
  let b := label x.other
  match x.law with
  | .notify => s!"{a}见{b}发病后求援"
  | .refuse => s!"{a}再次拒绝为{b}开门"
  | .pauseClub => s!"{a}为免{b}分心暂缓起社"
  | .restrict => s!"{a}吩咐众人对{b}保密"
  | .comfort => s!"{a}问{b}伤心的缘由"
  | .hear => s!"{a}听到{b}透露的婚讯"
  | .draft => s!"{a}为{b}代拟诗作"
  | .lend => s!"{a}把书交给{b}"
  | .study => s!"{a}读完{b}交来的书"
  | .askWhy => s!"{a}向{b}问明原委"
  | .answer => s!"{a}向{b}解释"
  | .reconsider => s!"{a}向{b}表示释疑"
  | .accept => s!"{a}答应教{b}作诗"
  | .apprentice => s!"{a}向{b}拜师"
  | .share => s!"{a}将所荐读本交给{b}"
  | .borrow => s!"{a}借得{b}的读本"
  | .revise => s!"{a}请{b}改稿"
  | .join => s!"{a}接受{b}的联诗邀请"
  | .thank => s!"{a}向{b}道谢"
  | .examine => s!"{a}为{b}诊脉"
  | .decline => s!"{a}婉拒{b}的探访请求"
  | .fetch => s!"{a}应{b}所求取帕"
  | .heat => s!"{a}应{b}所求生火"
  | .assist => s!"{a}按{b}的神态尝试喂饮"
  | .helpUp => s!"{a}扶住{b}"
  | .discuss => s!"{a}问{b}读诗心得"
  | .visit => s!"{a}闻讯探望{b}"
  | .travel => s!"{a}启程投往{b}处"
  | .teach => s!"{a}向{b}讲诗"
  | .review => s!"{a}为{b}评稿"
  | .compose => s!"{a}与{b}联诗"
  | .nurse => s!"{a}守候{b}"
  | .summon => s!"{a}为{b}求援"
  | .serve => s!"{a}协助{b}饮用"
  | .remit => s!"{a}向{b}转交银两"
  | .clarify => s!"{a}向{b}追问"
  | .deferGift => s!"{a}暂辞{b}的赠物"
  | .receive => s!"{a}一方收下{b}赠物"

def grounding (es : List Entry) (x : Action) : String :=
  String.intercalate "、" <| (x.trigger :: x.conditions).map fun f =>
    let src := (es.reverse.find? (·.facts.contains f)).map (fun e => s!"L{e.line}")
    s!"{label f.rel} {src.getD "推演所得"}"

def parseCut (chapters : Array Story.Corpus.Chapter) (arg : String) : Except String Cut := do
  let n :: rest := arg.splitOn "@" | throw "缺少回目"
  let some k := n.toNat? | throw "回目须为正整数"
  unless k > 0 do throw "回目越界"
  let some ch := chapters[k-1]? | throw "回目越界"
  match rest with
  | [] => return ⟨k,none⟩
  | [l] =>
    let some line := l.toNat? | throw "行号须为正整数"
    unless ch.first ≤ line && line < ch.first + ch.lines.size do throw "行号超出指定回目"
    return ⟨k,some line⟩
  | _ => throw "使用 回目@底本行号"

def topics : List Topic := [.«家庭»,.«财产»,.«诗文»,.«病程»,.«婚事»,.«照料»,.«居所»,.«情感»,.«神话»,.«制度»,.«环境»]

def mentions := ["黛玉","林姑娘","林妹妹","林姐姐","顰兒","顰儿","瀟湘妃子","林丫頭","顰卿","絳珠","林黛","林姊姊"]

def coverage (chs : Array Story.Corpus.Chapter) : List (Nat × Nat × Nat × Nat) :=
  chs.toList.zipIdx.map fun (ch,i) =>
    let hits := ch.lines.toList.countP fun line => mentions.any (fun word => line.contains word)
    let records := entries.filter (·.chapter == i+1)
    (i+1,hits,records.length,records.countP (fun e => !e.facts.isEmpty))

def factText (f : Fact) : String :=
  if f.a == f.b then s!"{label f.a} {label f.rel}"
  else s!"{label f.a} {label f.rel} {label f.b}"

def Observation.show (o : Observation) : String :=
  let src := match o.origin with
    | none => "推演"
    | some (l,v) => s!"L{l} {label (evidenceLevel v)}"
  s!"{label o.field}  {factText o.fact}  {src}"

def judgementText : Experienment.Judgement → String
  | .premise e f .. => s!"第{e.chapter}回 L{e.line} {label (grade e.voice)} · {label (evidenceLevel e.voice)}  {factText f}"
  | _ => ""

def timeline (chs : Array Story.Corpus.Chapter) (lo hi : Nat) : String := Id.run do
  let mut rows := #[s!"# 林黛玉生活史（第{lo}至{hi}回）", "",
    "按底本叙述顺序排列。行号对应 corpus/24264.txt。环境条目记录同时期的贾府及相关人物。第九十八回含倒叙。",""]
  for n in [lo:hi+1] do
    let some ch := chs[n-1]? | continue
    let title := ch.lines[0]?.getD ""
    rows := rows.push s!"## {title}" |>.push ""
    for e in entries.filter (·.chapter == n) do
      rows := rows.push s!"- L{e.line}　{label e.topic} · {label (evidenceLevel e.voice)}　{e.finding}"
    rows := rows.push ""
  return String.intercalate "\n" rows.toList

def matchesBefore (es : List Entry) : List (Law × Nat) :=
  es.flatMap fun e =>
    if e.facts.isEmpty then [] else
    let s := known ⟨e.chapter,some (e.line - 1)⟩ es
    (available s).filterMap fun a =>
      if e.facts.contains a.outcome then some (a.law,e.line) else none

def ruleAudit : String :=
  let matchesFound := matchesBefore entries
  String.intercalate "\n" <| laws.map fun l =>
    let x : Action := ⟨l,.«黛玉»,.«宝玉»⟩
    let format := fun (f : Fact) =>
      let pair := if !f.b.isPerson then "甲、" ++ label f.b else if f.a == f.b then (if f.a == x.actor then "甲" else "乙")
        else if f.a == x.actor then "甲乙" else "乙甲"
      s!"{label f.rel}({pair})"
    let limit := match l with
      | .receive => " 推辞后须另有允留"
      | .deferGift => " 收讫或允留后不再推辞"
      | _ => ""
    let rows := matchesFound.filterMap fun (k,line) => if k == l then some s!"L{line}" else none
    let refs := if rows.isEmpty then "仅有前提，结果待考" else String.intercalate "、" rows
    s!"{label l}  {String.intercalate " + " ((x.trigger :: x.conditions).map format)} → {format x.outcome}{limit}  {refs}"

def historyOf (es : List Entry) (who : String) : List String :=
  es.filterMap fun e =>
    let facts := e.facts.filter fun f => label f.a == who || label f.b == who
    if facts.isEmpty then none
    else some s!"{e.show}  {String.intercalate "、" (facts.map factText)}"

def audit (chs : Array Story.Corpus.Chapter) (detail : Bool) : String := Id.run do
  let rows := coverage chs
  let missed := rows.filterMap fun (n,h,k,_) => if h > 0 && k == 0 then some (toString n) else none
  let cited := rows.countP fun (_,_,k,_) => k > 0
  let active := rows.countP fun (_,_,_,k) => k > 0
  let total := rows.foldl (fun acc (_,h,_,_) => acc + h) 0
  let counts := entries.map fun e => (available (known ⟨e.chapter,some e.line⟩ entries)).length
  let mut output := [s!"底本 {chs.size} 回  称谓匹配 {rows.countP (fun r => r.2.1 > 0)} 回 {total} 行",
    s!"已定位 {entries.length} 条材料，涉及 {cited} 回，其中 {active} 回提供结构化事实",
    s!"逐条截取原文后有候选行动的时点 {counts.countP (· > 0)} 个，多于一个候选的时点 {counts.countP (· > 1)} 个",
    s!"称谓匹配但无材料 {missed.length} 回  {String.intercalate "、" missed}"]
  if detail then
    output := output ++ ["回目,称谓匹配行,材料条数,含结构化事实条数,材料行号"] ++
      rows.map fun (n,h,k,b) =>
        let refs := (entries.filter (·.chapter == n)).map fun e => toString e.line
        s!"{n},{h},{k},{b},{String.intercalate " " refs}"
  else
    output := output ++ [s!"病程观测 {Causal.samples.length} 处  course 查看观测期，forecast 推演后续，intervene 对照干预，sensitivity 比较假设，responses 检验外部响应，after 推演行动，care 对照跨回照护，living 计算食宿"]
  return String.intercalate "\n" output

def explainAction (s : State) (es : List Entry) (name : String) : Except String String := do
  let people := (es.flatMap fun e => e.facts.flatMap fun f => [f.a,f.b]).filter Entity.isPerson |>.eraseDups
  for a in people do
    for b in people do
      if a == b then continue
      for l in laws do
        let x : Action := ⟨l,a,b⟩
        if x.name != name then continue
        if enabled s x then return s!"可选  {x.name}  依据  {grounding es x}"
        if s.contains ⟨.«已故»,a,a⟩ || s.contains ⟨.«已故»,b,b⟩ then return "当事人已故"
        if s.contains x.outcome then return "已有结果记录"
        if !compatible s x then return "已有收受或推辞记录，须看后续表态"
        let missing := (x.trigger :: x.conditions).filter fun f => !s.contains f
        return s!"缺少  {String.intercalate "、" (missing.map factText)}"
  throw "该行动或当事人尚无对应记录"

def references (chs : Array Story.Corpus.Chapter) (c : Cut) : String := Id.run do
  let mut rows := #[]
  for (ch,n) in chs.toList.zipIdx do
    if n ≥ c.chapter then break
    for (line,i) in ch.lines.toList.zipIdx do
      let pos := ch.first + i
      if n+1 == c.chapter && !c.line.all (pos ≤ ·) then break
      if mentions.any (fun word => line.contains word) then
        rows := rows.push s!"第{n+1}回 L{pos}  {line.trimAscii}"
  return String.intercalate "\n" rows.toList

open Continuity in
def traceRow (es : List Entry) (r : Continuity.Record) : String :=
  let refs := String.intercalate "、" (r.source.map fun n => s!"L{n}")
  let check := match laterWitness es r with
    | some n => s!"  同场后文 L{n}"
    | none => ""
  s!"L{r.line}  {factText r.fact}  {r.via.getD "观察"}  依据 {refs}{check}"

def effectText (xs : List Continuity.Record) : String :=
  if xs.isEmpty then "无" else String.intercalate "、" (xs.map fun r => s!"L{r.line} {factText r.fact}")

open Continuity in
def longitudinal (es : List Entry) (cmd : String) (args : List String) : Except String String := do
  let baseline := replay full empty es
  let events := deductions baseline
  match cmd,args with
  | "evolve",filters =>
    let rows := events.filter fun r => filters.isEmpty || filters.contains (label r.fact.rel)
    let matched := rows.countP fun r => (laterWitness es r).isSome
    let summary := s!"跨场景推演 {rows.length} 项，同场后文出现相同事实 {matched} 项"
    return String.intercalate "\n" (summary :: rows.map (traceRow es))
  | "ledger",[] =>
    return String.intercalate "\n" (baseline.live.reverse.map (traceRow es))
  | "contrast",_::_ =>
    let lines ← args.mapM fun token => do
      let some n := token.toNat? | throw "请输入底本行号"
      unless es.any (·.line == n) do throw s!"L{n} 不属于截点前已标注材料"
      return n
    let alt := replay ⟨lines,[]⟩ empty es
    return s!"撤去输入 {lines}\n减去  {effectText (differs baseline alt)}\n新增  {effectText (differs alt baseline)}"
  | "vary",_::_ =>
    let keys ← args.eraseDups.mapM fun name => do
      let some key := choices.find? (fun r => label r == name) |
        throw s!"可选行动 {String.intercalate "、" (choices.map label)}"
      return key
    let name := String.intercalate "、" (keys.map label)
    let paths := variants keys es
    let rows := paths.zipIdx.map fun (p,i) =>
      let skipped := String.intercalate "、" <| p.skipped.reverse.map fun (line,f) => s!"L{line} {factText f}"
      let used := (deductions p.state).filter (fun r => keys.contains r.fact.rel)
      let lost := (differs baseline p.state).filter (fun r => !keys.contains r.fact.rel)
      let added := (differs p.state baseline).filter (fun r => !keys.contains r.fact.rel)
      let ignored := if skipped.isEmpty then "无" else skipped
      s!"路径 {i+1}  采取 {effectText used}  放弃 {ignored}\n  后续减去 {effectText lost}  新增 {effectText added}"
    return String.intercalate "\n" (s!"{name}的跨场景路径 {paths.length} 条，其余行动按条件触发" :: rows)
  | _,_ => throw "用法为 evolve 截点 [关系]、ledger 截点、contrast 截点 行号…、vary 截点 行动…"

open Experienment.Causal in
def coupled (chs : Array Story.Corpus.Chapter) (c : Cut) (cmd : String) (args : List String) :
    Except String String := do
  if c.chapter > 97 then throw "请选取第九十七回或更早的预测截点"
  let es := entries.filter (visible c)
  verify chs es
  let rows := Causal.samples.filter (Causal.before c)
  Causal.validate chs rows
  if rows.isEmpty then throw "截点前尚无病程依据"
  let k :: opts := args | throw "请输入行动后继续推演的期数"
  let some n := k.toNat? | throw "期数须为非负整数"
  if n > 120 then throw "一次查询支持 0 至 120 期"
  let mut lines := #[Causal.heading rows, "行动当期结算一次，随后另推演 " ++ k ++ " 期"]
  if cmd == "after" then
    let name :: params := opts | throw "请输入行动名称"
    let p ← Causal.parseLaws params
    let w := Causal.Joint.atCut p watch c
    if w.model.body.reserve == 0 then throw "所选参数在观测期内已经耗尽体力"
    let mut state := w.facts
    let mut actions := []
    lines := lines.push (Causal.parameters p)
    for token in name.splitOn "，" do
      let some a := (available state).find? (·.name == token) | throw s!"缺少行动依据或已发生  {token}"
      actions := a :: actions
      lines := lines.push s!"{a.name}  {grounding es a}"
      state := advance state a
    let ends := Causal.simultaneous p w actions.reverse
    if ends.isEmpty then throw "当前病情、在场人员或资源与行动冲突"
    for t in ends do
      lines := lines.push (← Causal.forecast p t n)
  else
    let p ← Causal.parseLaws opts
    let initial := Causal.estimate p watch c
    if initial.body.reserve == 0 then throw "所选参数在观测期内已经耗尽体力"
    let paths := Causal.careVariants c
    lines := lines.push s!"照护路径 {paths.length} 条  {Causal.parameters p}"
    for (path,i) in paths.zipIdx do
      let (s,d) := Causal.carePath path.state initial
      let omitted := String.intercalate "、" (path.skipped.reverse.map fun (l,f) => s!"L{l} {factText f}")
      let refusal := if omitted.isEmpty then "无" else omitted
      let t := Causal.advance p s d
      let result := if t.body.reserve == 0 then Causal.Result.«均死亡» else Causal.classify p t n
      lines := lines.push s!"路径 {i+1}  放弃 {refusal}  {Causal.allocationText p s d}  体力 {s.body.reserve}→{t.body.reserve}  后续 {label result}"
  return String.intercalate "\n" lines.toList

def inquiry (chs : Array Story.Corpus.Chapter) (args : List String) : Except String String := do
  if let cmd :: pos :: opts := args then
    if ["after","care"].contains cmd then
      return ← coupled chs (← parseCut chs pos) cmd opts
    if ["course","forecast","intervene","sensitivity","responses","living"].contains cmd then
      return ← Causal.query chs (← parseCut chs pos) cmd opts
  verify chs entries
  if args == ["audit"] || args == ["audit","all"] then return audit chs (args.length == 2)
  if args == ["rules"] then return ruleAudit
  if args == ["theory"] then
    let rows := Experienment.catalogue.map fun (title,j) => s!"{label j.level}  {title}"
    return String.intercalate "\n" (s!"公理  {Experienment.premises.length} 条有出处的文本前提" :: rows)
  let command :: pos :: inputs := args |
    if args.isEmpty then return audit chs false else throw "请输入 audit、life、state、ask、person、axioms、theory、rules、course、forecast、intervene、sensitivity、responses、after、care、living、evolve、ledger、contrast、vary、refs、why、actions、walk、terminal 或 future"
  let c ← parseCut chs pos
  let es := entries.filter (visible c)
  if ["evolve","ledger","contrast","vary"].contains command then return ← longitudinal es command inputs
  let w := world c entries
  let s := w.active
  match command,inputs with
  | "why",[name] => explainAction s es name
  | "refs",[] => return references chs c
  | "life",args =>
    let stop ← match args with
      | [] => pure c
      | [last] => parseCut chs last
      | _ => throw "请输入起止回目"
    unless c.line.isNone && stop.line.isNone && c.chapter ≤ stop.chapter do throw "请输入顺序排列的回目"
    return timeline chs c.chapter stop.chapter
  | "person",[name] =>
    let rows := historyOf es name
    if rows.isEmpty then return "该人物尚无结构化记录"
    return String.intercalate "\n" rows
  | "axioms",[] =>
    let rows := Experienment.premises.filterMap fun j =>
      match j with
      | .premise e _ .. => if visible c e then some (judgementText j) else none
      | _ => none
    return String.intercalate "\n" rows
  | "ask",[name] =>
    let some topic := topics.find? (fun t => label t == name) |
      throw s!"主题可选 {String.intercalate "、" (topics.map label)}"
    let rows := (es.filter (·.topic == topic)).map Entry.show
    if rows.isEmpty then return "截至该处没有已标注材料"
    return String.intercalate "\n" rows
  | "state",[] =>
    let rows := (es.filter (·.chapter == c.chapter)).map Entry.show
    let observed := Causal.samples.filter (Causal.before c)
    let summary := if observed.isEmpty || c.chapter > 97 then [] else
      [Causal.heading observed,"示例假设  " ++ Causal.parameters Experienment.Causal.exampleLaws,
       Causal.status (Causal.estimate Experienment.Causal.exampleLaws Experienment.Causal.watch c)]
    return String.intercalate "\n" <| summary ++ ["原文各项最近记录"] ++ w.history.map Observation.show ++ ["本回材料"] ++ rows
  | "actions",_ | "walk",_ =>
    let mut t := w
    let mut rows := #[]
    for token in inputs do
      let options := available t.active
      let some x := options.find? (fun a => a.name == token) | throw s!"缺少行动依据或已发生  {token}"
      rows := rows.push s!"推演  {x.name}  依据  {grounding es x}"
      let some next := step t x | throw "行动前提失效"
      t := next
      rows := rows.push s!"结果  {factText x.outcome}"
    if command == "walk" && !inputs.isEmpty then
      for o in t.history.filter (·.origin.isNone) do rows := rows.push o.show
    if command == "actions" || inputs.isEmpty then
      for x in available t.active do
        rows := rows.push (s!"可选  {x.name}  依据  {grounding es x}" ++ (if x.law == .remit then "  受托后的可能行动，收款待考" else ""))
    if rows.isEmpty then return "当前证据和规则未生成新行动，其他可能性待考"
    return String.intercalate "\n" rows.toList
  | "terminal",[] =>
    let ps := terminal s
    return String.intercalate "\n" <| ps.map fun (as,t) =>
      let added := t.filter (!s.contains ·)
      let gone := s.filter (!t.contains ·)
      let trace := if as.isEmpty then "初态" else String.intercalate " → " (as.map Action.name)
      let gain := if added.isEmpty then "" else "  新增 " ++ String.intercalate "、" (added.map factText)
      let loss := if gone.isEmpty then "" else "  移除 " ++ String.intercalate "、" (gone.map factText)
      trace ++ gain ++ loss
  | "future",[k] =>
    let some n := k.toNat? | throw "请输入非负步数"
    if n > (candidates s).length then return "给定步数超过可执行路径长度上界"
    let ps := paths s n
    if ps.isEmpty then return "当前规则未推出指定长度的路径，其他可能性待考"
    return String.intercalate "\n" <| ps.map fun (as,_) =>
      if as.isEmpty then "初态" else String.intercalate " → " (as.map Action.name)
  | _, _ => throw "命令为 audit、life、state、ask、person、axioms、theory、rules、course、forecast、intervene、sensitivity、responses、after、care、living、evolve、ledger、contrast、vary、refs、why、actions、walk、terminal、future、source 或 simulate"

end Hlm.Text
