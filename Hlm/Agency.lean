import Hlm.Events

namespace Hlm.Story.Agency

inductive Move where
  | wait
  | visit (guest : Person)
  | study (p : Person)
  | rest (p : Person)
  | cry (p : Person)
  | meet (a b : Person)
  | tend (a b : Person)
  | share (a b : Person)
  | tell (a b : Person)
  | verify (elder listener : Person)
  | mediate (a : Person)
  | decide (elder : Person) (bride : MatchPlan)
  | marry (elder : Person)
  | transfer (elder : Person)
  | provision (manager : Person)
  | priority (manager : Person)
  | fast | eat | rent | teach
  deriving DecidableEq, Repr

def residents : List Person := [.daiyu, .baoyu, .baochai]

def localPeople (w : World) : List Person :=
  cast.filter fun p => w.alive p && (w.person p).home.localResident

def candidates (w : World) : List Move := .wait :: Id.run do
  let elder := w.authority
  let nearby := localPeople w
  let mut moves : List Move := [.transfer elder, .rent, .teach, .fast, .eat,
    .provision w.manager, .priority w.manager, .decide elder .lin, .decide elder .xue, .marry elder]
  for b in residents do
    unless w.alive b do continue
    let home := (w.person b).home
    if home == .family then moves := moves ++ [.visit b]
    if home.localResident || home == .own then
      moves := moves ++ [.study b, .rest b, .cry b, .verify elder b]
    unless home.localResident do continue
    for a in nearby do
      if a == b then continue
      if w.trust a b > 0 then
        moves := moves ++ [.tend a b, .share a b, .tell a b]
  for (a, i) in residents.zipIdx do
    for b in residents.drop (i+1) do
      if nearby.contains a && nearby.contains b && w.trust a b == 0 then
        moves := moves ++ [.meet a b]
  for a in nearby do
    if a != .baoyu && a != .daiyu && w.trust a .baoyu > 0 && w.trust a .daiyu > 0 then
      moves := moves ++ [.mediate a]
  return moves

private def effect (r : Rules) (w : World) (a : Move) : Option World := do
  let d := w.person .daiyu
  let c := w.matchPlan
  let h := w.family
  let event := fun e => (step r w e).toOption
  let present := fun p => w.alive p && (w.person p).home.localResident
  match a with
  | .wait => return w
  | .visit p =>
    guard (present w.authority)
    event (.move p .mansion)
  | .study p =>
    let v := w.person p
    guard (v.mind.appetite && !v.working && v.skill < 2)
    event (.learn p)
  | .rest p =>
    let v := w.person p
    guard (v.working || !v.mind.appetite || v.illness > 0 || v.vitality < r.vitalityCap)
    return w.put p {v with working := false, care := min 4 (v.care + 1), mind := {v.mind with appetite := true}}
  | .cry p =>
    guard ((w.person p).mind.distress > 0)
    event (.weep p)
  | .meet p q => event (.bond p q)
  | .tend p q =>
    let v := w.person q
    guard (v.illness > 0 || v.mind.distress > 0 || v.vitality < r.vitalityCap)
    event (.care p q)
  | .share p q =>
    let donor := w.person p
    let recipient := w.person q
    guard (donor.account.gifts > 0 && recipient.account.gifts == 0)
    let t := w.put p {donor with account := {donor.account with gifts := donor.account.gifts - 1}}
    return t.put q {recipient with account := {recipient.account with gifts := 1}}
  | .tell p q =>
    let news := (w.person p).mind.belief
    guard (news != .open && news != (w.person q).mind.belief)
    event (.report p q news)
  | .verify elder p =>
    let m := (w.person p).mind
    guard (present elder && (!m.confirmed || m.belief != c.decision) &&
      (m.belief != .open || c.decision != .open))
    event (.confirm elder p)
  | .mediate _ =>
    guard (present .daiyu && present .baoyu && c.decision == .open && !c.proposed)
    return {w with matchPlan := {c with suggested := true, proposed := true}}
  | .decide elder bride =>
    let p := if bride == .lin then Person.daiyu else Person.baochai
    guard (present elder && present .baoyu && present p && w.trust .baoyu p > 0)
    event (.decideBy elder bride)
  | .marry elder =>
    let bride := if c.decision == .lin then Person.daiyu else Person.baochai
    guard (present elder && present .baoyu && present bride && c.decision != .elsewhere)
    event .wedding
  | .transfer elder =>
    guard (present elder && d.home.localResident)
    event (.release elder)
  | .provision manager =>
    guard (w.alive manager && !h.seized && h.debt == 0 && h.cash + h.inflow > h.overhead)
    guard (residents.any present)
    return {w with family := {h with supply := !h.supply}}
  | .priority manager =>
    let available := h.balance h.inflow h.overhead
    let need := residents.foldl (fun total p =>
      let v := w.person p
      if present p && v.account.gifts == 0 then total + r.cost v else total) 0
    guard (w.alive manager && h.supply && present .daiyu && d.account.gifts == 0 &&
      available.cash ≥ r.cost d && available.cash < need)
    return w
  | .fast =>
    guard (d.mind.appetite && (d.home.localResident || d.home == .own))
    event .refuseFood
  | .eat =>
    guard (!d.mind.appetite && (d.home.localResident || d.home == .own))
    event .eat
  | .rent => event .leave
  | .teach =>
    guard (d.mind.appetite && d.vitality > d.illness)
    event .teach

def Move.actor : Move → Option Person
  | .wait => none
  | .fast | .eat | .rent | .teach => some .daiyu
  | .visit p | .study p | .rest p | .cry p | .meet p _ | .tend p _ | .share p _
  | .tell p _ | .verify p _ | .mediate p | .decide p _ | .marry p | .transfer p
  | .provision p | .priority p => some p

def actions (r : Rules) (w : World) : List (Move × World) :=
  (candidates w).filterMap fun a => (effect r w a).map fun t => (a,t)

def paired (r : Rules) (w : World) : List ((Move × Move) × World) :=
  (actions r w).flatMap fun (a,u) =>
    if a == .wait then [] else
    (actions r u).filterMap fun (b,v) => do
      guard (b != .wait && a.actor != b.actor)
      let first := a == .priority w.manager || b == .priority u.manager
      return ((a,b),advance r v first)

theorem mem_actions (r : Rules) (w t : World) (a : Move) :
    (a,t) ∈ actions r w ↔ a ∈ candidates w ∧ effect r w a = some t := by
  simp [actions, List.mem_filterMap, Option.map_eq_some_iff]

theorem mem_paired (r : Rules) (w t : World) (a b : Move) :
    ((a,b),t) ∈ paired r w ↔
      a ≠ .wait ∧ b ≠ .wait ∧ a.actor ≠ b.actor ∧
      ∃ u v, (a,u) ∈ actions r w ∧ (b,v) ∈ actions r u ∧
        advance r v (a == .priority w.manager || b == .priority u.manager) = t := by
  rw [paired, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,u⟩, hx, h⟩
    by_cases h₁ : x = .wait
    · simp [h₁] at h
    simp only [beq_iff_eq, h₁, ite_false, List.mem_filterMap] at h
    obtain ⟨⟨y,v⟩, hy, eq⟩ := h
    by_cases h₂ : y = .wait
    · simp [h₂, guard, failure] at eq
    by_cases h₃ : x.actor = y.actor
    · simp [h₃, guard, failure] at eq
    simp [guard,h₂,h₃] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact ⟨h₁,h₂,h₃,u,v,hx,hy,rfl⟩
  · rintro ⟨h₁,h₂,h₃,u,v,ha,hb,rfl⟩
    refine ⟨(a,u),ha,?_⟩
    simp only [beq_iff_eq, h₁, ite_false, List.mem_filterMap]
    exact ⟨(b,v),hb,by simp [guard,h₂,h₃]⟩

abbrev Edge := Move × World

def successors (r : Rules) (w : World) : List Edge :=
  (actions r w).map fun (a,t) => (a, advance r t (a == .priority w.manager))

def Legal (r : Rules) (w : World) (a : Move) (t : World) : Prop :=
  a ∈ candidates w ∧ ∃ u, effect r w a = some u ∧ advance r u (a == .priority w.manager) = t

theorem mem_successors (r : Rules) (w t : World) (a : Move) :
    (a,t) ∈ successors r w ↔ Legal r w a t := by
  simp [successors, Legal, mem_actions, and_assoc, exists_and_left, and_left_comm]

def execute (r : Rules) (w : World) (a : Move) : Option World :=
  if a ∈ candidates w then (effect r w a).map fun t =>
    advance r t (a == .priority w.manager)
  else none

theorem execute_iff (r : Rules) (w t : World) (a : Move) :
    execute r w a = some t ↔ Legal r w a t := by
  unfold execute Legal
  split <;> simp_all [Option.map_eq_some_iff]

def play (r : Rules) (w : World) : List Move → Option World
  | [] => some w
  | a :: rest => (execute r w a).bind fun t => play r t rest

theorem wait_legal (r : Rules) (w : World) :
    execute r w .wait = some (advance r w false) := by
  have h : Move.wait ∈ candidates w := List.mem_cons_self ..
  rw [execute, ite_eq_left h]
  rfl

theorem has_path (r : Rules) (w : World) (n : Nat) :
    ∃ t, play r w (List.replicate n .wait) = some t := by
  induction n generalizing w with
  | zero => exact ⟨w,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, play, wait_legal]
    exact ih (advance r w false)

theorem play_last (r : Rules) (w : World) (as : List Move) (a : Move) :
    play r w (as ++ [a]) = (play r w as).bind (fun t => execute r t a) := by
  induction as generalizing w with
  | nil => simp [play]
  | cons b bs ih =>
    simp only [List.cons_append, play]
    cases execute r w b <;> simp [ih]

abbrev Route := List Move × World

def expand (r : Rules) (ps : List Route) : List Route :=
  ps.flatMap fun (as,w) => (successors r w).map fun (a,t) => (as ++ [a],t)

def search (r : Rules) (w : World) (budget n : Nat) : Option (List Route) :=
  (List.range n).foldlM (fun ps _ =>
    if ps.length ≤ budget then some (expand r ps) else none) [([],w)]

theorem search_succ (r : Rules) (w : World) (budget n : Nat) :
    search r w budget (n+1) = (search r w budget n).bind fun ps =>
      if ps.length ≤ budget then some (expand r ps) else none := by
  simp [search, List.range_succ, List.foldlM_append]

theorem mem_search {r : Rules} {w : World} {budget n : Nat} {ps : List Route}
    (ok : search r w budget n = some ps) (as : List Move) (t : World) :
    (as,t) ∈ ps ↔ as.length = n ∧ play r w as = some t := by
  induction n generalizing ps as t with
  | zero =>
    simp [search] at ok
    subst ps
    cases as <;> simp [play, eq_comm]
  | succ n ih =>
    cases prev : search r w budget n with
    | none => simp [search_succ, prev] at ok
    | some qs =>
      by_cases h : qs.length ≤ budget
      · simp [search_succ, prev, h] at ok
        subst ps
        rw [expand, List.mem_flatMap]
        constructor
        · rintro ⟨⟨bs,u⟩, mem, hm⟩
          obtain ⟨⟨a,v⟩, ha, he⟩ := List.mem_map.mp hm
          change (bs ++ [a],v) = (as,t) at he
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          obtain ⟨len, run⟩ := (ih prev bs u).mp mem
          have step := (execute_iff r u v a).mpr ((mem_successors r u v a).mp ha)
          simp [len, play_last, run, step]
        · rintro ⟨len, run⟩
          cases rev : as.reverse with
          | nil => simp [show as = [] by simpa using rev] at len
          | cons a rest =>
            have eq : as = rest.reverse ++ [a] := by simpa using congrArg List.reverse rev
            subst as
            let bs := rest.reverse
            rw [play_last] at run
            obtain ⟨u,hu,he⟩ := Option.bind_eq_some_iff.mp run
            exact ⟨(bs,u), (ih prev bs u).mpr ⟨by simpa [bs] using len,hu⟩,
              List.mem_map.mpr ⟨(a,t), (mem_successors r u t a).mpr
                ((execute_iff r u t a).mp he), rfl⟩⟩
      · simp [search_succ, prev, h] at ok

theorem universal_iff {r : Rules} {w : World} {budget n : Nat} {ps : List Route}
    (ok : search r w budget n = some ps) (goal : World → Bool) :
    (!ps.isEmpty && ps.all (fun p => goal p.2)) = true ↔
      ∀ as t, as.length = n → play r w as = some t → goal t = true := by
  obtain ⟨t, ht⟩ := has_path r w n
  have nonempty := (mem_search ok _ t).mpr ⟨List.length_replicate, ht⟩
  have ne : ps ≠ [] := List.ne_nil_of_mem nonempty
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff.mpr ne,
    List.all_eq_true, true_and]
  constructor
  · exact fun h as t len ran => h (as,t) ((mem_search ok as t).mpr ⟨len,ran⟩)
  · rintro h ⟨as,u⟩ mem
    obtain ⟨len,ran⟩ := (mem_search ok as u).mp mem
    exact h as u len ran

end Hlm.Story.Agency
