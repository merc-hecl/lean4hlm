import Hlm.Clinical
import Hlm.Continuity

namespace Hlm.Text.Causal

structure Joint where
  facts : State
  model : Model

def Joint.atCut (p : Laws) (d : Decision) (c : Cut) : Joint :=
  ⟨known c entries, estimate p d c⟩

def carer : Person → Option Carer
  | .«紫鹃» => some .«紫鹃»
  | .«雪雁» => some .«雪雁»
  | .«李纨» => some .«李纨»
  | _ => none

def effect (w : Joint) (a : Action) : Option Model := do
  let s := w.model
  let h := s.house
  let f := a.outcome
  match f.rel with
  | .«启程» =>
    guard (f.a == .«黛玉» && h.living.residence != .«在途»)
    return observe s (.«居所» .«在途»)
  | .«转交» =>
    guard (f.b == .«紫鹃» && h.grant == .«受托»)
    return {s with house.grant := .«已转交»}
  | .«收讫» =>
    if f.a == .«黛玉» && w.facts.contains ⟨.«燕窝送达»,f.b,f.a⟩ then
      return observe s .«入库»
    return s
  | .«听闻» =>
    if f.a == .«黛玉» && w.facts.any (fun r =>
        r.rel == .«传称婚配» && r.a == .«宝玉» && r.b != f.a) then
      return observe s .«另娶消息»
    return s
  | .«诊视» =>
    guard (f.b == .«黛玉»)
    return observe s .«诊视»
  | .«守候» | .«求援» | .«助饮» =>
    let who ← carer f.a
    guard (f.b == .«黛玉» && h.staff.contains who)
    if f.rel == .«助饮» then guard (h.bowl.isSome && s.body.willing)
    return s
  | _ => return s

def Joint.act (w : Joint) (a : Action) : Option Joint := do
  guard (w.model.body.reserve > 0 && enabled w.facts a)
  let model ← effect w a
  return ⟨Hlm.Text.advance w.facts a,model⟩

def performs (a : Action) (v : Allocation) : Bool :=
  let who := carer a.actor
  let onDuty := fun t => v.duties.any (fun (k,r) => some k == who && r == t)
  match a.outcome.rel with
  | .«求援» => onDuty .«求援»
  | .«守候» => onDuty .«留守»
  | .«助饮» => onDuty .«留守» && (v.supply == .«白水» || v.supply == .«现饮»)
  | _ => true

def simultaneous (p : Laws) (w : Joint) (actions : List Action) : List Model :=
  match actions.foldlM Joint.act w with
  | none => []
  | some u =>
    let allowed := decisions.filter fun d =>
      let v := allocate p u.model d
      actions.all (performs · v)
    (allowed.map (advance p u.model)).eraseDups

def successors (p : Laws) (w : Joint) (a : Action) : List Model :=
  simultaneous p w [a]

def carePath (w : Continuity.Ledger) (s : Model) : Model × Decision :=
  let holds := fun r => Continuity.has w ⟨r,.«紫鹃»,.«黛玉»⟩
  let history := holds .«有求援经历»
  let alternate := s.house.manager && holds .«另求援助»
  let refuse := holds .«拒离» || Continuity.has w ⟨.«拒调»,.«紫鹃»,.«林之孝家的»⟩
  let h := {s.house with experienced := history, alternate, refusedDraft := s.house.drafted && refuse}
  ({s with house := h},⟨refuse,holds .«求援»⟩)

def careVariants (c : Cut) : List Continuity.Path :=
  Continuity.variants [.«求援»,.«拒离»] (entries.filter (visible c))

end Hlm.Text.Causal
