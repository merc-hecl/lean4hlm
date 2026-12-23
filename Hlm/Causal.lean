import Hlm.Living

namespace Hlm.Text.Causal

inductive Carer where
  | «紫鹃» | «雪雁» | «李纨» | «秋纹» | «薛姨妈»
  deriving Repr, DecidableEq

inductive Grant where
  | «无款» | «受托» | «已转交» | «收到» | «已用» | «下落未明»
  deriving Repr, DecidableEq

inductive Signal where
  | «居所» (whereAt : Residence) | «备足盘缠» | «离开» (who : Carer)
  | «独守» (who : Carer) | «拒调» | «调离» (who : Carer)
  | «上房无人» | «药物待核» | «库存待核» | «交付待核» | «药在手» | «求死» | «仍请医» | «已求援» | «应允代守»
  | «惊悸» | «体弱» | «随侍» (who : Carer) | «入库» | «日供转述» | «汤在手» | «水在手» | «愿饮»
  | «诊视» | «开方» | «已服» | «公费转述» | «预支被拒» | «私款受托»
  | «听闻议亲» | «伤身意向» | «拒药» | «释疑» | «预期结亲» | «另娶消息»
  | «转报受阻» | «园务职权» | «可另请» | «征调» | «可代调» | «亲近»
  | «稍缓» | «发病» | «见血» | «吐血» | «减食» | «绝粒» | «饮水机会» | «间歇»
  deriving Repr, DecidableEq

inductive Relay where
  | «受阻» | «偶达» | «园务»
  deriving Repr, DecidableEq

structure Laws where
  capacity : Nat
  relief : Nat
  foodEffect : Bool
  renew : Bool
  transfer : Bool
  authorizations : Nat
  relay : Relay
  relapse : Bool
  persistent : Bool
  deriving Repr, DecidableEq

structure Body where
  reserve : Nat
  acute : Nat
  priorBlood : Bool
  agitated : Bool
  frail : Bool
  restricting : Bool
  fasting : Bool
  refusing : Bool
  despair : Bool
  troubled : Bool
  expects : Bool
  willing : Bool
  deriving Repr, DecidableEq

inductive Drink where
  | «食饮» | «白水»
  deriving Repr, DecidableEq

structure Household where
  living : Living
  staff : List Carer
  covered : Bool
  experienced : Bool
  refusedDraft : Bool
  absent : Bool
  attending : Bool
  medicine : Bool
  close : Bool
  drafted : Bool
  substitute : Bool
  blocked : Bool
  manager : Bool
  alternate : Bool
  publicReport : Bool
  advanceDenied : Bool
  grant : Grant
  dailyReport : Bool
  stock : Nat
  bowl : Option Drink
  examined : Bool
  prescription : Bool
  taken : Bool
  pending : Bool
  issued : Nat
  deriving Repr, DecidableEq

structure Model where
  body : Body
  house : Household
  deriving Repr, DecidableEq

def emptyHouse : Household :=
  {
      living := ⟨.«未明»,false,0,0⟩, covered := false, experienced := false, refusedDraft := false,
      absent := false, attending := false, medicine := false, staff := [], close := false, drafted := false, substitute := false, blocked := false,
      manager := false, alternate := false, publicReport := false, advanceDenied := false,
      grant := .«无款», dailyReport := false, stock := 0, bowl := none, examined := false,
      prescription := false, taken := false, pending := false, issued := 0 }

def start (p : Laws) : Model :=
  { body := {
      reserve := p.capacity, acute := 0, priorBlood := false, agitated := false, frail := false,
      restricting := false, fasting := false, refusing := false, despair := false, troubled := false,
      expects := false, willing := false }
    house := emptyHouse }

def Model.independent (s : Model) : Bool :=
  s.body.reserve > 0 && s.house.living.independent

def observe (s : Model) (x : Signal) : Model :=
  let b := s.body
  let h := s.house
  match x with
  | .«居所» place =>
    let living := {h.living with residence := place, travelPaid := place == .«在途» && h.living.travelPaid}
    if place == .«在途» then
      {s with house := {emptyHouse with living, issued := h.issued}}
    else {s with house.living := living}
  | .«备足盘缠» => {s with house.living.travelPaid := true}
  | .«离开» who => {s with house.staff := h.staff.erase who}
  | .«独守» who => {s with house.staff := [who]}
  | .«拒调» => {s with house.refusedDraft := h.drafted}
  | .«调离» who => {s with house.staff := h.staff.erase who, house.drafted := false, house.refusedDraft := false, house.substitute := false}
  | .«药物待核» => {s with house.medicine := false}
  | .«库存待核» => {s with house.stock := 0}
  | .«交付待核» => if h.grant == .«受托» || h.grant == .«已转交» then {s with house.grant := .«下落未明»} else s
  | .«药在手» => {s with house.medicine := true}
  | .«上房无人» => {s with house.absent := true}
  | .«仍请医» => {s with house.attending := true}
  | .«已求援» => {s with house.experienced := true, house.covered := false}
  | .«应允代守» => {s with house.covered := true}
  | .«求死» => {s with body.despair := true, body.troubled := false}
  | .«惊悸» => {s with body.agitated := true}
  | .«体弱» => {s with body.frail := true}
  | .«随侍» who => {s with house.staff := h.staff.insert who}
  | .«入库» => {s with house.stock := h.stock + 1}
  | .«日供转述» => {s with house.dailyReport := true}
  | .«汤在手» => {s with house.bowl := some .«食饮»}
  | .«水在手» => {s with house.bowl := some .«白水»}
  | .«愿饮» => {s with body.willing := true}
  | .«诊视» => {s with house.examined := true}
  | .«开方» => {s with house.prescription := h.examined}
  | .«已服» => {s with house.taken := true, house.medicine := false, house.prescription := false, body.refusing := false}
  | .«公费转述» => {s with house.publicReport := true}
  | .«预支被拒» => {s with house.advanceDenied := true}
  | .«私款受托» => {s with house.grant := .«受托»}
  | .«听闻议亲» => {s with body.troubled := true}
  | .«伤身意向» => {s with body.despair := b.troubled, body.willing := false}
  | .«拒药» => {s with body.refusing := true, house.taken := false}
  | .«释疑» => {s with body.troubled := false, body.despair := false, body.restricting := false, body.agitated := false, body.refusing := false}
  | .«预期结亲» => {s with body.expects := true}
  | .«另娶消息» => {s with body.troubled := b.troubled || b.expects, body.expects := false}
  | .«转报受阻» => {s with house.blocked := true}
  | .«园务职权» => {s with house.manager := true}
  | .«可另请» => {s with house.alternate := true}
  | .«征调» => {s with house.drafted := true}
  | .«可代调» => {s with house.substitute := true}
  | .«亲近» => {s with house.close := true}
  | .«稍缓» => {s with body.acute := b.acute - 1}
  | .«发病» => {s with body.acute := b.acute + 1}
  | .«见血» => {s with body.priorBlood := true, body.acute := max 2 b.acute}
  | .«吐血» => {s with body.priorBlood := true, body.acute := max 2 (b.acute + 1)}
  | .«减食» => {s with body.restricting := true}
  | .«绝粒» => {s with body.fasting := true}
  | .«饮水机会» | .«间歇» => s

def period : Signal → Bool
  | .«发病» | .«见血» | .«吐血» | .«减食» | .«绝粒» | .«饮水机会» | .«间歇» => true
  | _ => false

structure Decision where
  resist : Bool
  seek : Bool
  deriving Repr, DecidableEq

inductive Duty where
  | «留守» | «出差» | «求援» | «安排代守»
  deriving Repr, DecidableEq

inductive Supply where
  | «无» | «白水» | «现饮» | «库存» | «续供» | «私购»
  deriving Repr, DecidableEq

structure Allocation where
  duties : List (Carer × Duty)
  supply : Supply
  medication : Bool
  accepted : Bool
  deriving Repr, DecidableEq

def need (b : Body) : Bool := b.acute > 0 || b.fasting || b.restricting

def deploy (s : Model) (d : Decision) : List (Carer × Duty) :=
  let h := s.house
  let stay := h.refusedDraft || (d.resist && h.close && need s.body)
  let sent := if !h.drafted then none else if !stay then some Carer.«紫鹃»
    else if h.substitute then some Carer.«雪雁» else none
  let home := h.staff.filter (fun who => some who != sent)
  let backup := home.length ≥ 2 && ((h.covered && home.contains .«雪雁») || h.experienced)
  let attempt := d.seek && need s.body && !h.pending && home.contains .«紫鹃»
  let ask := attempt && backup
  let arrange := attempt && !backup && home.contains .«雪雁»
  h.staff.map fun who => (who, if some who == sent then .«出差»
    else if who == .«紫鹃» && ask then .«求援»
    else if who == .«紫鹃» && arrange then .«安排代守» else .«留守»)

def provision (p : Laws) (h : Household) : Supply :=
  if h.bowl == some .«白水» then .«白水»
  else if h.bowl == some .«食饮» then .«现饮»
  else if h.stock > 0 then .«库存»
  else if p.renew && h.dailyReport then .«续供»
  else if h.grant == .«收到» then .«私购»
  else .«无»

def countDuty (ds : List (Carer × Duty)) (task : Duty) : Nat :=
  ds.countP (·.2 == task)

def distribute (p : Laws) (s : Model) (d : Decision) : Allocation :=
  let h := s.house
  let b := s.body
  let ds := deploy s d
  let slots := countDuty ds .«留守»
  let direct := !h.absent && (!h.blocked || p.relay == .«偶达»)
  let access := direct || (p.relay == .«园务» && h.manager && h.alternate)
  let accepted := countDuty ds .«求援» > 0 && access && h.publicReport && h.issued < p.authorizations
  let give := slots > 0 && !b.refusing && (h.medicine || (need b && h.pending)) && !h.taken
  let serve := slots > give.toNat && (b.willing ||
    (h.bowl.isNone && !b.fasting && !b.restricting && need b))
  ⟨ds,if serve then provision p h else .«无»,h.taken || give,accepted⟩

def allocate (p : Laws) (s : Model) (d : Decision) : Allocation :=
  if s.body.reserve == 0 then ⟨[],.«无»,false,false⟩ else distribute p s d

def usedPending (h : Household) (a : Allocation) : Bool :=
  h.pending && a.medication && !h.taken && !h.medicine

def settle (p : Laws) (h : Household) (a : Allocation) : Household :=
  let grant := if a.supply == .«私购» then Grant.«已用»
    else if p.transfer && (h.grant == .«受托» || h.grant == .«已转交») then .«收到» else h.grant
  let away := a.duties.filterMap fun (who,duty) => if duty == .«出差» then some who else none
  {h with
    living := h.living.pay, staff := h.staff.filter (!away.contains ·),
    drafted := false, refusedDraft := false, substitute := false,
    covered := countDuty a.duties .«安排代守» > 0,
    experienced := h.experienced || countDuty a.duties .«求援» > 0,
    medicine := h.medicine && !(a.medication && !h.taken),
    stock := h.stock - (a.supply == .«库存»).toNat, grant, bowl := none,
    examined := false, prescription := false, taken := false, pending := a.accepted || (h.pending && !usedPending h a),
    issued := h.issued + a.accepted.toNat}

structure Balance where
  strain : Nat
  support : Nat
  healing : Nat
  rest : Nat
  deriving Repr, DecidableEq

def eats (b : Body) (a : Allocation) (l : Living) : Bool :=
  (a.supply != .«无» && a.supply != .«白水») ||
    (l.shortfall == 0 && !b.restricting && (!b.fasting || (!b.troubled && !b.despair)))

def balance (p : Laws) (b : Body) (a : Allocation) (l : Living) : Balance :=
  let help := countDuty a.duties .«留守» > 0
  let intake := a.supply != .«无»
  let nourishment := p.foodEffect && intake && a.supply != .«白水»
  let obstruction := b.fasting && !eats b a l
  let stress := (b.troubled || b.despair) && need b
  let effect := if a.medication then p.relief else 0
  let natural := !obstruction && (!p.persistent || !b.frail || !stress || b.acute < 2 || nourishment)
  let rest := l.shortfall == 0 && !obstruction && !b.restricting && !stress && (b.acute == 0 || nourishment)
  ⟨b.acute + ((obstruction || b.restricting) && !intake).toNat + (obstruction && !intake).toNat + stress.toNat,
   (decide help).toNat + nourishment.toNat + effect, natural.toNat + effect, rest.toNat⟩

def change (capacity reserve : Nat) (v : Balance) : Nat :=
  let remaining := reserve - (v.strain - v.support)
  if remaining == 0 then 0 else min capacity (remaining + v.rest)

def update (p : Laws) (b : Body) (a : Allocation) (l : Living) : Body :=
  let v := balance p b a l
  let relapse := p.relapse && b.priorBlood && b.frail && b.agitated && b.troubled && b.acute == 0
  {b with
    reserve := change p.capacity (b.reserve - l.shortfall) v, acute := if relapse then 2 else b.acute - v.healing, agitated := false,
    restricting := b.restricting && !eats b a l,
    fasting := b.fasting && !eats b a l, willing := false}

def advance (p : Laws) (s : Model) (d : Decision) : Model :=
  if s.body.reserve == 0 then s else
  let a := allocate p s d
  ⟨update p s.body a s.house.living,settle p s.house a⟩

def ingest (p : Laws) (d : Decision) (s : Model) (x : Signal) : Model :=
  if s.body.reserve == 0 then s else
  let t := observe s x
  if period x then advance p t d else t

def replay (p : Laws) (d : Decision) (xs : List Signal) : Model :=
  xs.foldl (ingest p d) (start p)

def project (p : Laws) (s : Model) (ds : List Decision) : Model :=
  ds.foldl (advance p) s

def decisions : List Decision := [⟨true,true⟩,⟨true,false⟩,⟨false,true⟩,⟨false,false⟩]

def expand (p : Laws) (states : List Model) : List Model :=
  (states.flatMap fun s => decisions.map (advance p s)).eraseDups

def frontier (p : Laws) (s : Model) : Nat → List Model
  | 0 => [s]
  | n + 1 => expand p (frontier p s n)

def pathTo (p : Laws) (s t : Model) : Nat → Option (List Decision)
  | 0 => if s == t then some [] else none
  | n + 1 => do
    let (prev,d) ← (frontier p s n).findSome? fun u =>
      (decisions.find? (fun d => advance p u d == t)).map (u,·)
    return (← pathTo p s prev n) ++ [d]

end Hlm.Text.Causal
