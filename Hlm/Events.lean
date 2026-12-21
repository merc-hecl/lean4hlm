import Hlm.World

namespace Hlm.Story

inductive Event where
  | move (p : Person) (whereTo : Home)
  | learn (p : Person)
  | upset (p : Person) (amount : Nat)
  | weep (p : Person)
  | ill (p : Person) (amount : Nat)
  | care (a b : Person)
  | bond (a b : Person)
  | depart (p : Person)
  | budget (income expense : Nat)
  | appoint (p : Person)
  | reform
  | confiscate
  | pension (n : Nat)
  | pledge
  | club (active : Bool)
  | jade (present : Bool)
  | promise
  | deliver
  | supply (on : Bool)
  | explain
  | suggest
  | propose
  | decideBy (elder : Person) (matchWith : MatchPlan)
  | report (speaker hearer : Person) (news : MatchPlan)
  | confirm (speaker hearer : Person)
  | refuseFood
  | eat
  | wedding
  | release (elder : Person)
  | leave
  | teach
  | period (priority : Bool)
  | mourn (p lost : Person)
  | atHome (e : Event)
  | ifFree (e : Event)
  | ifXue (e : Event)
  | ifEngaged (e : Event)
  | defer
  | ifDead (p : Person) (e : Event)
  | checkLocal
  | checkXue
  | checkRumor
  | rest
  | ifAlive (p : Person) (e : Event)
  deriving Repr

abbrev Outcome := Except String World

def requireThat (b : Bool) (why : String) : Except String Unit :=
  if b then .ok () else .error why

def living (w : World) (p : Person) : Except String Unit :=
  requireThat (w.alive p) (p.name ++ "已故")

def alter (w : World) (p : Person) (f : Resident → Resident) : Outcome := do
  living w p
  return w.put p (f (w.person p))

def connect (w : World) (a b : Person) (n : Nat) : World :=
  {w with trust := fun x y =>
    if (x == a && y == b) || (x == b && y == a) then w.trust x y + n else w.trust x y}

def hearing (r : Rules) (w : World) (a b : Person) (news : MatchPlan) (checked : Bool) : Outcome := do
  living w a
  living w b
  let m := (w.person b).mind
  requireThat (checked || !m.confirmed || m.belief == .open) "婚事已经核实"
  let changed := m.belief != news
  let hurt := changed && (news == .xue || news == .elsewhere) &&
    (b == .daiyu || b == .baoyu) && w.trust .daiyu .baoyu > 0
  let stress := if hurt then min 8 (m.distress + r.shock)
    else if changed then m.distress - r.shock else m.distress
  alter w b fun p => {p with mind := {m with belief := news, confirmed := checked, distress := stress}}

def spendEstate (w : World) (elder : Person) : Outcome := do
  living w elder
  living w .daiyu
  requireThat (w.authority == elder) "无权移交代管财产"
  requireThat (!w.alive .ruhai && !w.released && w.estate > 0) "没有可移交的林家遗产"
  let p := w.person .daiyu
  let account := {p.account with cash := p.account.cash + w.estate}
  return {(w.put .daiyu {p with account}) with estate := 0, released := true}

def enterHome (r : Rules) (w : World) : Outcome := do
  let p := w.person .daiyu
  requireThat (w.released && p.home.localResident && p.account.cash ≥ r.rent) "缺少迁居许可或首笔房租"
  requireThat (w.matchPlan.decision != .lin) "已有婚约，迁居需另议"
  alter w .daiyu fun v => {v with home := .own, account := {v.account with cash := v.account.cash - r.rent}}

def chooseMarriage (w : World) (elder : Person) (bride : MatchPlan) : Outcome := do
  living w elder
  living w .baoyu
  requireThat (elder == w.authority) "无婚事决定权"
  requireThat (w.matchPlan.decision == .open && (bride == .lin || bride == .xue)) "婚约冲突或未指定对象"
  if bride == .lin then
    living w .daiyu
    requireThat (w.matchPlan.proposed && (w.person .daiyu).home.localResident) "尚未正式提亲或黛玉已迁出"
  else living w .baochai
  return {w with matchPlan := {w.matchPlan with decision := bride}}

def step (r : Rules) (w : World) : Event → Outcome
  | .move p place => do
    requireThat (place != .own) "独立迁居需核验财产与许可"
    alter w p fun v => {v with home := place, working := false}
  | .learn p => alter w p fun v => {v with skill := v.skill + 1}
  | .upset p n => alter w p fun v =>
    {v with mind := {v.mind with distress := min 8 (v.mind.distress + n)}}
  | .weep p => alter w p fun v =>
    {v with mind := {v.mind with tears := v.mind.tears + 1, distress := min 8 (v.mind.distress + 1)}}
  | .ill p n => alter w p fun v => {v with illness := min 4 (v.illness + n)}
  | .care a b => do
    living w a
    requireThat (a != b && w.trust a b > 0) "照料者与受助者尚未建立关系"
    alter w b fun v =>
      {v with care := min 4 (v.care + 2), mind := {v.mind with distress := v.mind.distress - 2}}
  | .bond a b => do
    living w a
    living w b
    requireThat (a != b) "关系需要两个人物"
    return connect w a b 1
  | .depart p => do
    requireThat (p != .daiyu) "黛玉的生死由病程结算"
    let t ← alter w p fun v => {v with vitality := 0, working := false}
    return if p == .grandmother then {t with family := {t.family with supply := false}} else t
  | .budget i e => .ok {w with family := w.family.balance i e}
  | .appoint p => do
    living w p
    return {w with manager := p}
  | .reform => do
    requireThat (w.manager == .tanchun) "探春尚未理家"
    return {w with family := {w.family with overhead := w.family.overhead - 1}}
  | .confiscate => .ok {w with family := {w.family with cash := 0, inflow := 0, seized := true, supply := false}}
  | .pension n => .ok {w with family := {w.family with inflow := n}}
  | .pledge => .ok {w with vow := true}
  | .club on => .ok {w with society := on}
  | .jade present => do
    requireThat (w.hasJade != present) "通灵玉的去向与前文冲突"
    return {w with hasJade := present}
  | .promise => do
    living w .baochai
    requireThat (w.trust .daiyu .baochai > 0) "宝钗与黛玉尚未交心"
    return {w with promise := true}
  | .deliver => do
    living w .daiyu
    living w .baochai
    let b := w.person .baochai
    let d := w.person .daiyu
    requireThat (w.promise && b.account.gifts > 0) "缺少宝钗的赠送承诺或库存"
    let t := w.put .baochai {b with account := {b.account with gifts := b.account.gifts - 1}}
    let u := t.put .daiyu {d with account := {d.account with gifts := d.account.gifts + 1}}
    return {u with donated := true, promise := false}
  | .supply on => do
    living w w.authority
    requireThat (!on || (w.donated && !w.family.seized)) "尚无赠物接续依据或家产已被查抄"
    return {w with family := {w.family with supply := on}}
  | .explain => do
    living w .baoyu
    living w .zijuan
    requireThat w.family.supply "紫鹃所问的按日供给尚未发生"
    return {w with sourceKnown := true}
  | .suggest => do
    living w .auntXue
    return {w with matchPlan := {w.matchPlan with suggested := true}}
  | .propose => do
    living w .auntXue
    requireThat (w.matchPlan.suggested && !w.matchPlan.proposed && w.matchPlan.decision == .open)
      "薛姨妈未议及这桩婚事或婚事已定"
    return {w with matchPlan := {w.matchPlan with proposed := true}}
  | .decideBy a bride => chooseMarriage w a bride
  | .report a b news => hearing r w a b news false
  | .confirm a b => do
    requireThat (a == w.authority || (a == .ladyWang && w.matchPlan.decision != .open)) "消息来源无权确认婚约"
    hearing r w a b w.matchPlan.decision true
  | .refuseFood => do
    let m := (w.person .daiyu).mind
    requireThat ((m.belief == .xue || m.belief == .elsewhere) && m.distress > 0) "黛玉没有因婚讯而绝食的前因"
    alter w .daiyu fun p => {p with mind := {p.mind with appetite := false}}
  | .eat => alter w .daiyu fun p => {p with mind := {p.mind with appetite := true}}
  | .wedding => do
    let c := w.matchPlan
    requireThat (c.decision != .open && !c.married) "没有有效婚约"
    let bride := if c.decision == .lin then Person.daiyu else Person.baochai
    living w bride
    let t ← hearing r w bride .baoyu c.decision true
    let u ← hearing r t .baoyu bride c.decision true
    return {u with matchPlan := {c with married := true}}
  | .release a => spendEstate w a
  | .leave => enterHome r w
  | .teach => do
    let p := w.person .daiyu
    requireThat (p.home == .own && p.skill ≥ 2 && !p.working) "需独立住处及足够的诗文能力"
    alter w .daiyu fun v => {v with working := true}
  | .period priority => .ok (advance r w priority)
  | .mourn p lost => do
    requireThat (!w.alive lost) (lost.name ++ "尚在世")
    alter w p fun v => {v with mind := {v.mind with distress := min 8 (v.mind.distress + 3)}}
  | .atHome e => if w.alive .daiyu && (w.person .daiyu).home.localResident then step r w e else .ok w
  | .ifFree e => if w.matchPlan.decision == .open then step r w e else .ok w
  | .ifXue e => if w.matchPlan.decision == .xue then step r w e else .ok w
  | .ifEngaged e => if w.matchPlan.decision != .open then step r w e else .ok w
  | .defer => do
    requireThat (w.matchPlan.decision == .open) "婚事已经决定"
    return w
  | .checkLocal => do
    living w .daiyu
    requireThat (w.person .daiyu).home.localResident "黛玉不在贾府"
    return w
  | .checkXue => do
    requireThat (w.matchPlan.decision == .xue) "宝钗婚约尚未成立"
    return w
  | .checkRumor => do
    living w .daiyu
    requireThat ((w.person .daiyu).mind.belief == .elsewhere) "黛玉没有听到另聘的传言"
    return w
  | .rest => alter w .daiyu fun p =>
    {p with working := false, care := min 4 (p.care + 1), mind := {p.mind with appetite := true}}
  | .ifDead p e => if !w.alive p then step r w e else .ok w
  | .ifAlive p e => if w.alive p then step r w e else .ok w

end Hlm.Story
