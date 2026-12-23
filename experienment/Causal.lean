import Hlm.Clinical

namespace Experienment.Causal

open Hlm.Text Hlm.Text.Causal

theorem future_blind (c : Cut) (history later : List Sample)
    (h : ∀ r ∈ later, before c r = false) :
    inputs c (history ++ later) = inputs c history := by
  have gone : later.filter (before c) = [] :=
    List.filter_eq_nil_iff.mpr fun r hr => by simp [h r hr]
  simp [inputs, gone]

theorem stopped (p : Laws) (s : Model) (h : s.body.reserve = 0)
    (events : List Signal) (d : Decision) (ds : List Decision) :
    project p (events.foldl (ingest p d) s) ds = s := by
  have same : events.foldl (ingest p d) s = s := by
    induction events with
    | nil => rfl
    | cons x xs ih => simpa [ingest, h] using ih
  rw [same]
  unfold project
  induction ds with
  | nil => rfl
  | cons x xs ih => simpa [advance, h] using ih

theorem exhausted (capacity reserve : Nat) (v : Balance) (hc : capacity > 0) :
    change capacity reserve v = 0 ↔ reserve ≤ v.strain - v.support := by
  simp only [change, beq_iff_eq]
  split <;> omega

theorem reserve_bound (p : Laws) (s : Model) (ds : List Decision)
    (h : s.body.reserve ≤ p.capacity) :
    (project p s ds).body.reserve ≤ p.capacity := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih =>
    apply ih (advance p s d)
    unfold advance
    split
    · exact h
    · simp only [update, change]
      split <;> omega

theorem stock_balance (p : Laws) (s : Model) (d : Decision) :
    (advance p s d).house.stock + ((allocate p s d).supply == .«库存»).toNat = s.house.stock := by
  by_cases dead : s.body.reserve = 0
  · simp [advance, allocate, dead]
  have funded : (allocate p s d).supply = .«库存» → s.house.stock > 0 := by
    simp only [allocate, beq_iff_eq, dead, ↓reduceIte, distribute, provision]
    repeat' split
    all_goals simp_all
  simp only [advance, beq_iff_eq, dead, ↓reduceIte, settle]
  by_cases used : (allocate p s d).supply = .«库存»
  · have := funded used
    simp [used]
    omega
  · simp [Bool.toNat,used]

theorem budget_bound (p : Laws) (s : Model) (ds : List Decision)
    (h : s.house.issued ≤ p.authorizations) :
    (project p s ds).house.issued ≤ p.authorizations := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih =>
    apply ih (advance p s d)
    by_cases dead : s.body.reserve = 0
    · simpa [advance,dead] using h
    by_cases full : s.house.issued = p.authorizations
    · simp [advance,dead,settle,allocate,distribute,full]
    simp only [advance,beq_iff_eq,dead,↓reduceIte,settle]
    cases (allocate p s d).accepted <;> simp <;> omega

theorem blocked_request (p : Laws) (s : Model) (d : Decision) (hb : s.house.blocked = true)
    (ha : p.relay = .«受阻») : (allocate p s d).accepted = false := by
  by_cases dead : s.body.reserve = 0 <;> simp [allocate,distribute,hb,ha,dead]

theorem decision_complete (d : Decision) : d ∈ decisions := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> decide

theorem frontier_exact (p : Laws) (s t : Model) (n : Nat) :
    t ∈ frontier p s n ↔ ∃ ds : List Decision, ds.length = n ∧ project p s ds = t := by
  induction n generalizing t with
  | zero => simp [frontier,project,eq_comm]
  | succ n ih =>
    simp only [frontier,expand,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨u,hu,d,_,rfl⟩
      obtain ⟨ds,len,rfl⟩ := (ih u).mp hu
      exact ⟨ds ++ [d],by simp [len],by simp [project]⟩
    · rintro ⟨ds,len,rfl⟩
      obtain ⟨rs,rfl⟩ : ∃ rs : List Decision, rs.reverse = ds := ⟨_,List.reverse_reverse ds⟩
      cases rs with
      | nil => simp at len
      | cons d rs =>
        simp only [List.reverse_cons] at *
        let ds := rs.reverse
        have hl : ds.length = n := by simpa [ds] using len
        exact ⟨project p s ds,(ih _).mpr ⟨ds,hl,rfl⟩,d,decision_complete d,by simp [project,ds]⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def exampleLaws : Laws := ⟨16,1,true,false,false,1,.«受阻»,false,true⟩
def watch : Decision := ⟨true,false⟩
def request : Decision := ⟨true,true⟩

def atLine (ch line : Nat) : Model := estimate exampleLaws watch ⟨ch,some line⟩

theorem opposite_outcomes :
    let s := atLine 96 23564
    (project exampleLaws s (List.replicate 7 watch)).body.reserve = 0 ∧
    (project exampleLaws s (List.replicate 7 request)).body.reserve > 0 := by
  decide +kernel

theorem earlier_relief :
    let a := atLine 89 22190
    let b := atLine 90 22244
    a.body.fasting = true ∧ (advance exampleLaws b watch).body.fasting = false ∧
    (advance exampleLaws b watch).body.reserve > b.body.reserve := by
  decide +kernel

theorem gate_closes :
    let p := exampleLaws
    let a := atLine 97 23677
    let b := atLine 97 23679
    a.body = b.body ∧ (project p a (List.replicate 6 request)).body.reserve > 0 ∧
    (project p b (List.replicate 6 request)).body.reserve = 0 := by
  decide +kernel

theorem all_blocked (ds : List Decision) (h : ds.length = 6) :
    (project exampleLaws (atLine 97 23679) ds).body.reserve = 0 := by
  have result : (frontier exampleLaws (atLine 97 23679) 6).all
      (fun s => s.body.reserve == 0) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp result _ ((frontier_exact ..).mpr ⟨ds,h,rfl⟩))

def recovered := project exampleLaws (atLine 96 23564) (List.replicate 10 request)

theorem stable_without_new_events (ds : List Decision) :
    (project exampleLaws recovered ds).body.reserve > 0 := by
  have fixed (d : Decision) : advance exampleLaws recovered d = recovered := by
    obtain ⟨a,b⟩ := d
    cases a <;> cases b <;> decide +kernel
  induction ds with
  | nil => decide +kernel
  | cons d ds ih =>
    change (project exampleLaws (advance exampleLaws recovered d) ds).body.reserve > 0
    rwa [fixed]

theorem relapse_before_bleeding :
    let s := atLine 96 23516
    let p := {exampleLaws with relapse := true}
    s.body.acute = 0 ∧ (advance p s watch).body.acute > 0 ∧
    (advance exampleLaws s watch).body.acute = 0 ∧
    (project p s (List.replicate 9 watch)).body.reserve = 0 ∧
    (project p s (List.replicate 9 request)).body.reserve = 0 ∧
    (project p (atLine 96 23557) (List.replicate 9 request)).body.reserve > 0 := by
  decide +kernel

theorem delayed_aid :
    let s := atLine 97 23679
    let p := {exampleLaws with relay := Relay.«偶达»}
    let t := advance p s request
    (allocate p s request).medication = false ∧ t.house.pending = true ∧
    (allocate p t watch).medication = true ∧
    (project p s (List.replicate 6 request)).body.reserve > 0 := by
  decide +kernel

end Experienment.Causal
