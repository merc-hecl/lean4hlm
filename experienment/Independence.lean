import experienment.Causal
import Hlm.Inference
import Hlm.Passages
import Hlm.Dynamics

namespace Experienment.Independence

open Hlm.Text
open Hlm.Text.Causal in
def dynamics (p : Laws) : Hlm.System Model Decision where
  actions := decisions
  complete := Causal.decision_complete
  unique := by decide
  step s d := some (Hlm.Text.Causal.advance p s d)

open Hlm.Text.Causal in
theorem run_eq_project (p : Laws) (s : Model) (ds : List Decision) :
    (dynamics p).run s ds = some (Hlm.Text.Causal.project p s ds) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (Hlm.Text.Causal.advance p s d)

open Hlm.Text.Causal in
def evolve (p : Laws) (policy : Model → Decision) (s : Model) : Nat → Model
  | 0 => s
  | n + 1 =>
    let t := evolve p policy s n
    Hlm.Text.Causal.advance p t (policy t)

open Hlm.Text.Causal in
theorem policy_evolution (p : Laws) (policy : Model → Decision) (s : Model) (n m : Nat) :
    evolve p policy s (n + m) = evolve p policy (evolve p policy s n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (fun t => Hlm.Text.Causal.advance p t (policy t)) ih

open Hlm.Text.Causal in
theorem reachable_iff_frontier (p : Laws) (s : Model) (n : Nat) (goal : Model → Prop) :
    (dynamics p).Reachable s n goal ↔ ∃ t ∈ frontier p s n, goal t := by
  constructor
  · rintro ⟨ds,t,len,ok,h⟩
    rw [run_eq_project, Option.some.injEq] at ok
    exact ⟨t,(Causal.frontier_exact ..).mpr ⟨ds,len,ok⟩,h⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨ds,len,rfl⟩ := (Causal.frontier_exact ..).mp ht
    exact ⟨ds,_,len,run_eq_project p s ds,h⟩

def marker (f : Fact) : Bool :=
  (f.a == .«黛玉» || f.b == .«黛玉») &&
    [Relation.«离府»,.«聘任»,.«受薪»,.«自有住所»,.«取得遗产»].contains f.rel

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem no_record : entries.all (fun e => e.facts.all (fun f => !marker f)) = true := by
  decide +kernel

theorem no_marker (c : Cut) (as : List Action) (t : State)
    (ok : run (known c entries) as = some t) :
    ∀ f ∈ t, marker f = false := by
  have initial : ∀ f ∈ known c entries, marker f = false := by
    intro f hf
    obtain ⟨e,he,_,hfact,_⟩ := origin c entries f hf
    simpa using List.all_eq_true.mp (List.all_eq_true.mp no_record e he) f hfact
  generalize known c entries = s at initial ok
  induction as generalizing s with
  | nil =>
    simp [run] at ok
    subst t
    exact initial
  | cons a rest ih =>
    rw [run] at ok
    split at ok
    · refine ih _ ?_ ok
      intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · cases a with
        | mk l x y => cases l <;> simp [Action.outcome,marker]
      · exact initial f (List.mem_filter.mp h).1
    · contradiction

theorem can_depart :
    ∃ t, run (known ⟨12,some 2602⟩ entries) [⟨.travel,.«黛玉»,.«林如海»⟩] = some t ∧
      Fact.mk .«启程» .«黛玉» .«林如海» ∈ t := by
  let a : Action := ⟨.travel,.«黛玉»,.«林如海»⟩
  let s := known ⟨12,some 2602⟩ entries
  have allowed : enabled s a = true := by decide +kernel
  exact ⟨advance s a, by change run s [a] = _; simp [run,allowed], List.mem_cons_self⟩

theorem no_wage_or_estate (c : Cut) (as : List Action) (t : State)
    (ok : run (known c entries) as = some t) (other : Person) :
    Fact.mk .«受薪» .«黛玉» other ∉ t ∧ Fact.mk .«取得遗产» .«黛玉» other ∉ t ∧
    Fact.mk .«聘任» other .«黛玉» ∉ t ∧ Fact.mk .«自有住所» .«黛玉» other ∉ t ∧
    Fact.mk .«离府» .«黛玉» .«贾府» ∉ t := by
  have h := no_marker c as t ok
  repeat' apply And.intro
  all_goals intro found; have bad := h _ found; simp [marker] at bad

open Hlm.Text.Causal in
def withoutHousehold : Model :=
  let p := Causal.exampleLaws
  { estimate p Causal.watch ⟨58,none⟩ with house := (start p).house }

open Hlm.Text.Causal

theorem cash_conservation (l : Living) :
    l.pay.cash + l.cost = l.cash + l.income + l.shortfall := by
  simp only [Living.pay, Living.shortfall]
  omega

theorem deficit_loss (p : Laws) (s : Model) (d : Decision)
    (h : 0 < s.house.living.shortfall) :
    (Hlm.Text.Causal.advance p s d).body.reserve ≤ s.body.reserve - s.house.living.shortfall := by
  by_cases dead : s.body.reserve = 0
  · simp [Hlm.Text.Causal.advance, dead]
  have rest : (balance p s.body (allocate p s d) s.house.living).rest = 0 := by
    simp [balance, Nat.ne_of_gt h]
  simp only [Hlm.Text.Causal.advance,beq_iff_eq,dead,↓reduceIte,Hlm.Text.Causal.update,change,rest]
  split <;> omega

def resourcesLeft (p : Laws) (s : Model) : Nat :=
  if s.house.living.cash = 0 then s.body.reserve else p.capacity + s.house.living.cash

theorem deficit_exhaustion (p : Laws) (s : Model) (ds : List Decision)
    (gap : s.house.living.income < s.house.living.cost)
    (time : resourcesLeft p s ≤ ds.length) :
    (Hlm.Text.Causal.project p s ds).body.reserve = 0 := by
  induction ds generalizing s with
  | nil =>
    simp [resourcesLeft] at time
    split at time <;> simp_all [Hlm.Text.Causal.project]
  | cons d ds ih =>
    by_cases dead : s.body.reserve = 0
    · rw [show Hlm.Text.Causal.project p s (d::ds) = s from Causal.stopped p s dead [] d _]
      exact dead
    let t := Hlm.Text.Causal.advance p s d
    have paid : t.house.living = s.house.living.pay := by
      simp [t,Hlm.Text.Causal.advance,dead,settle]
    have costs : s.house.living.cost ≤ s.house.living.pay.cost := by
      simp only [Living.cost,Living.pay]
      cases s.house.living.residence <;> simp
      split <;> decide
    apply ih t
    · rw [paid]
      exact Nat.lt_of_lt_of_le gap costs
    have cap : t.body.reserve ≤ p.capacity := by
      simp only [t,Hlm.Text.Causal.advance,beq_iff_eq,dead,↓reduceIte,Hlm.Text.Causal.update,change]
      split <;> omega
    simp only [resourcesLeft,paid,Living.pay,List.length_cons] at time ⊢
    by_cases zero : s.house.living.cash = 0
    · have missing : s.house.living.shortfall > 0 := by
        simp only [Living.shortfall]; omega
      have loss : t.body.reserve ≤ _ := deficit_loss p s d missing
      split at time <;> split <;> omega
    · split at time <;> split <;> omega

theorem unsupported_limit (ds : List Decision) :
    let remaining := (Hlm.Text.Causal.project Causal.exampleLaws withoutHousehold ds).body.reserve
    (ds.length = 7 → remaining = 2) ∧ (8 ≤ ds.length → remaining = 0) := by
  have seven : (frontier Causal.exampleLaws withoutHousehold 7).all
      (fun s => s.body.reserve == 2) = true := by decide +kernel
  have eight : (frontier Causal.exampleLaws withoutHousehold 8).all
      (fun s => s.body.reserve == 0) = true := by decide +kernel
  constructor
  · intro len
    exact eq_of_beq (List.all_eq_true.mp seven _ ((Causal.frontier_exact ..).mpr ⟨ds,len,rfl⟩))
  · intro len
    let first := Hlm.Text.Causal.project Causal.exampleLaws withoutHousehold (ds.take 8)
    have size : (ds.take 8).length = 8 := by simp [Nat.min_eq_left len]
    have dead : first.body.reserve = 0 :=
      eq_of_beq (List.all_eq_true.mp eight _ ((Causal.frontier_exact ..).mpr ⟨ds.take 8,size,rfl⟩))
    have frozen : Hlm.Text.Causal.project Causal.exampleLaws first (ds.drop 8) = first :=
      Causal.stopped _ _ dead [] Causal.watch _
    change (Hlm.Text.Causal.project Causal.exampleLaws withoutHousehold ds).body.reserve = 0
    rw [← List.take_append_drop 8 ds]
    simp only [Hlm.Text.Causal.project,List.foldl_append]
    exact (congrArg (fun t : Model => t.body.reserve) frozen).trans dead

theorem funded_healthy (p : Laws) (l : Living) (ds : List Decision)
    (alive : p.capacity > 0) (funded : l.independent = true) :
    (Hlm.Text.Causal.project p {start p with house.living := l} ds).independent = true := by
  induction ds generalizing l with
  | nil => simp [Hlm.Text.Causal.project,Model.independent,start,alive,funded]
  | cons d ds ih =>
    have enough : l.cost ≤ l.income := by
      simp only [Living.independent,Bool.and_eq_true,decide_eq_true_eq] at funded
      exact funded.2
    have next : l.pay.independent = true := by
      cases l with
      | mk r f c i => cases r <;> simp_all [Living.independent,Living.pay,Living.cost]
    have step : Hlm.Text.Causal.advance p {start p with house.living := l} d =
        {start p with house.living := l.pay} := by
      have ok : l.shortfall = 0 := by unfold Living.shortfall; omega
      simp [Hlm.Text.Causal.advance,start,emptyHouse,Nat.ne_of_gt alive,allocate,distribute,
        deploy,need,countDuty,settle,usedPending,Hlm.Text.Causal.update,balance,ok,change]
    change (Hlm.Text.Causal.project p (Hlm.Text.Causal.advance p _ d) ds).independent = true
    rw [step]
    exact ih l.pay next

end Experienment.Independence
