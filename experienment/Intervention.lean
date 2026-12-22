import experienment.Causal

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
    (project supported late ds).body.reserve = 0 := by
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
    let s := atLine 97 23679
    let p := { exampleLaws with transfer := true }
    let u := advance p s watch
    let v := advance p u watch
    s.house.grant = .«受托» ∧ (allocate p s watch).supply = .«无» ∧
    u.house.grant = .«收到» ∧ (allocate p u watch).supply = .«私购» ∧
    v.house.grant = .«已用» ∧ v.house.advanceDenied ∧
    (project p s (List.replicate 6 watch)).body.reserve > 0 := by
  decide +kernel

end Experienment.Causal
