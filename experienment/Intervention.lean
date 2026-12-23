import experienment.Causal
import Hlm.Response

namespace Experienment.Causal

open Hlm.Text.Causal

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem timing_of_supply :
    let early := atLine 97 23679
    let late := atLine 97 23779
    let supported := { exampleLaws with renew := true }
    let ds := List.replicate 6 watch
    (project exampleLaws early ds).body.reserve = 0 ∧
    (project supported early ds).body.reserve > 0 ∧
    (project supported late ds).body.reserve > 0 ∧
    (project supported (advance exampleLaws late watch) (List.replicate 5 watch)).body.reserve = 0 := by
  decide +kernel

theorem nutrition_assumption :
    let s := atLine 97 23679
    let p := {exampleLaws with renew := true}
    let q := {p with foodEffect := false}
    let ds := List.replicate 6 watch
    (allocate p s watch).supply = .«续供» ∧ allocate p s watch = allocate q s watch ∧
    (project p s ds).body.reserve > 0 ∧ (project q s ds).body.reserve = 0 := by
  decide +kernel

theorem no_repeated_spending (p : Laws) (s : Model) (ds : List Decision)
    (used : s.house.grant = .«已用») :
    (project p s ds).house.grant = .«已用» ∧
    (∀ d, (allocate p (project p s ds) d).supply ≠ .«私购») := by
  have invariant : (project p s ds).house.grant = .«已用» := by
    induction ds generalizing s with
    | nil => exact used
    | cons d ds ih =>
      apply ih (advance p s d)
      unfold advance
      split
      · exact used
      · simp [settle,used]
  refine ⟨invariant,?_⟩
  intro d
  simp only [allocate,distribute,provision,invariant]
  repeat' split
  all_goals simp_all

theorem private_settlement :
    let s := atLine 83 20834
    let p := { exampleLaws with transfer := true }
    let u := observe (advance p s watch) .«发病»
    let v := advance p u watch
    s.house.grant = .«受托» ∧ (allocate p s watch).supply = .«无» ∧
    u.house.grant = .«收到» ∧ (allocate p u watch).supply = .«私购» ∧
    v.house.grant = .«已用» ∧ v.house.advanceDenied ∧
    (atLine 97 23679).house.grant = .«下落未明» := by
  decide +kernel

theorem responses_exact (p : Laws) (s t : Model) (d : Decision) (n : Nat) :
    t ∈ responseFrontier p s d n ↔
    ∃ rs : List Response, rs.length = n ∧ (∀ r ∈ rs, r ∈ responses) ∧
      rs.foldl (fun u r => responseStep p u d r) s = t := by
  induction n generalizing t with
  | zero => simp [responseFrontier,eq_comm]
  | succ n ih =>
    simp only [responseFrontier,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨u,hu,r,hr,rfl⟩
      obtain ⟨rs,len,valid,rfl⟩ := (ih u).mp hu
      refine ⟨rs ++ [r],by simp [len],?_,by simp⟩
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact valid t h
      · rw [List.mem_singleton.mp h]
        exact hr
    · rintro ⟨rs,len,valid,rfl⟩
      obtain ⟨ys,rfl⟩ : ∃ ys : List Response, ys.reverse = rs := ⟨_,List.reverse_reverse rs⟩
      cases ys with
      | nil => simp at len
      | cons r ys =>
        simp only [List.reverse_cons] at *
        refine ⟨_,(ih _).mpr ⟨ys.reverse,by simpa using len,?_,rfl⟩,r,valid r (by simp),by simp⟩
        exact fun a ha => valid a (List.mem_append_left _ ha)

theorem regular_care :
    let a := responseFrontier exampleLaws (atLine 97 23679) watch 6
    let b := responseFrontier exampleLaws (atLine 97 23680) watch 6
    a.isEmpty = false ∧ a.all (·.body.reserve == 0) ∧
    b.any (·.body.reserve > 0) ∧ b.any (·.body.reserve == 0) ∧
    b.all (·.house.issued == 0) := by
  decide +kernel

end Experienment.Causal
