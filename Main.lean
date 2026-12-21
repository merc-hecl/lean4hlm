import Hlm
import Hlm.Simulation
import Hlm.Corpus

open Hlm.Economy Hlm.Daiyu

def actionName : Action → String
  | .pay => "自付"
  | .gift => "用赠物"
  | .provision => "领供给"

def resultLine (r : Rules) (s : Account) (n : Nat) : String :=
  let paths := (economy r).paths s n
  let self := if selfFunded r s n then "可" else "不可"
  let summary := s!"{n} 期  合法路径 {paths.length}  全程自付{self}行"
  match witness paths with
  | some (as, t) =>
    let trace := String.intercalate " → " (as.map actionName)
    s!"{summary}  无缺口  {trace}  余款 {t.cash}"
  | none =>
    match (paths.map fun p => p.2.gap).min? with
    | some gap => s!"{summary}  最小缺口 {gap}"
    | none => s!"{summary}  无完整路径"

def economyReport : IO Unit := do
  let p := experiment
  IO.println s!"黛玉的燕窝开销（假设值）  每期收入 {p.income}  费用 {p.cost}  额外财产 {p.property}"
  for sc in [baseline, chapter45, chapter57, interrupted, authorized] do
    let name := match sc.evidence with
      | [] => if sc.authorized then "授权支配财产" else "无外援"
      | es =>
        let source := String.intercalate "、" (es.map Evidence.source)
        if Evidence.supplyReported57 ∈ es then
          source ++ (if sc.supplyContinues then "（假设继续）" else "（假设停供）")
        else source
    let s := sc.initial p
    let r := sc.rules p
    IO.println s!"\n{name}  可用现金 {s.cash}  赠物 {s.gifts} 份"
    for n in [3, 5] do
      IO.println (resultLine r s n)

def main (args : List String) : IO UInt32 := do
  if args == ["simulate","economy"] then
    IO.println "假设实验，费用和收入均为设定值"
    economyReport
    return 0
  let result ← match args with
    | "source" :: n :: terms => do
      let chapters ← Hlm.Story.Corpus.read
      pure <| Hlm.Story.number n >>= fun k => Hlm.Story.Corpus.locate chapters k (String.join terms)
    | "simulate" :: inputs =>
      pure ((Hlm.Story.query Hlm.Story.standard inputs).map
        fun value => "假设实验，含虚拟财产、授课收入、病程参数和人工选项\n" ++ value)
    | _ => do
      let chapters ← Hlm.Story.Corpus.read
      pure (Hlm.Text.inquiry chapters args)
  match result with
  | .ok result => IO.println result; return 0
  | .error message => IO.eprintln message; return 1
