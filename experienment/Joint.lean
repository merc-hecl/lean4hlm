import Hlm.Joint
import experienment.Causal

namespace Experienment.Joint

open Hlm.Text Hlm.Text.Causal Experienment.Causal

set_option maxHeartbeats 10000000
set_option maxRecDepth 32000

theorem authorized (w : Joint) (a : Action) (u : Joint) (h : w.act a = some u) :
    w.model.body.reserve > 0 ∧ enabled w.facts a = true ∧
    u.facts = Hlm.Text.advance w.facts a := by
  simp [Joint.act,guard] at h
  split at h <;> simp_all
  · cases e : effect w a <;> simp [e] at h
    rw [← h]
  · contradiction

theorem joint_run (w u : Joint) (actions : List Action)
    (valid : actions.foldlM Joint.act w = some u) :
    run w.facts actions = some u.facts := by
  induction actions generalizing w with
  | nil =>
    simp at valid
    subst u
    rfl
  | cons a rest ih =>
    cases h : w.act a with
    | none => simp [h] at valid
    | some t =>
      obtain ⟨_,allowed,eq⟩ := authorized _ _ _ h
      simp [h] at valid
      simp only [run,allowed,↓reduceIte,← eq]
      exact ih t valid

theorem income_invariant (p : Laws) (s : Model) (d : Decision) :
    (Hlm.Text.Causal.advance p s d).house.living.income = s.house.living.income := by
  unfold Hlm.Text.Causal.advance
  split <;> rfl

theorem no_income_from_events (p : Laws) (d : Decision) (s : Model) (xs : List Signal) :
    (xs.foldl (Hlm.Text.Causal.ingest p d) s).house.living.income = s.house.living.income := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    have same : (Hlm.Text.Causal.observe s x).house.living.income = s.house.living.income := by
      cases x <;> simp [Hlm.Text.Causal.observe] <;> split <;> rfl
    unfold Hlm.Text.Causal.ingest
    split
    · rfl
    · split
      · rw [income_invariant,same]
      · exact same

theorem no_subsistence_from_care (p : Laws) (d : Decision) (c : Cut) (ds : List Decision) :
    (Hlm.Text.Causal.project p (estimate p d c) ds).independent = false := by
  have intact (s : Model) : (Hlm.Text.Causal.project p s ds).house.living.income = s.house.living.income := by
    induction ds generalizing s with
    | nil => rfl
    | cons a xs ih => exact (ih (Hlm.Text.Causal.advance p s a)).trans (income_invariant p s a)
  have zero : (Hlm.Text.Causal.project p (estimate p d c) ds).house.living.income = 0 :=
    (intact _).trans (no_income_from_events p d (start p) (inputs c samples))
  generalize Hlm.Text.Causal.project p (estimate p d c) ds = t at *
  cases h : t.house.living.residence <;> simp [Model.independent,Living.independent,h,Living.cost,zero]

theorem departure_with_escort :
    let w := Joint.atCut exampleLaws watch ⟨12,some 2603⟩
    let ts := successors exampleLaws w ⟨.travel,.«黛玉»,.«林如海»⟩
    ts.length = 1 ∧ ts.all (fun t =>
      t.body.reserve > 0 && t.house.living.residence == .«在途» &&
      !t.house.living.travelPaid && !t.independent) = true := by
  decide +kernel

theorem water_and_meals :
    let a := atLine 90 22232
    let b := atLine 90 22236
    let c := atLine 90 22244
    a.body.willing ∧ a.house.bowl = some .«白水» ∧ b.house.bowl = none ∧
    b.body.fasting ∧ b.body.refusing ∧ c.body.fasting ∧
    (Hlm.Text.Causal.advance exampleLaws c watch).body.fasting = false := by
  decide +kernel

theorem bedside :
    let p := {exampleLaws with relay := Relay.«偶达»}
    let alone := atLine 97 23682
    let back := atLine 97 23687
    (allocate p alone request).accepted = false ∧ (allocate p back request).accepted = true ∧
    (atLine 97 23788).house.staff.contains .«雪雁» = false := by
  decide +kernel

def careOutcomes (c : Cut) (n : Nat) : List (List Nat × Bool × Bool) :=
  let initial := estimate exampleLaws watch c
  (careVariants c).map fun path =>
    let (s,d) := carePath path.state initial
    let ends := frontier exampleLaws (Hlm.Text.Causal.advance exampleLaws s d) n
    (path.skipped.map Prod.fst,ends.any (·.body.reserve > 0), ends.any (·.body.reserve == 0))

theorem care_outcomes :
    careOutcomes ⟨97,some 23677⟩ 5 = [([],true,false),([23677],true,true),([22205],true,true)] := by
  decide +kernel

end Experienment.Joint
