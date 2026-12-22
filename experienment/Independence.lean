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

open Hlm.Text.Causal in
theorem no_household_fixed_point (ds : List Decision) :
    withoutHousehold.body.reserve > 0 ∧
    Hlm.Text.Causal.project Causal.exampleLaws withoutHousehold ds = withoutHousehold := by
  constructor
  · decide +kernel
  have fixed (d : Decision) :
      Hlm.Text.Causal.advance Causal.exampleLaws withoutHousehold d = withoutHousehold := by
    obtain ⟨a,b⟩ := d
    cases a <;> cases b <;> decide +kernel
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold Hlm.Text.Causal.project at *
    rw [List.foldl_cons, fixed, ih]

end Experienment.Independence
