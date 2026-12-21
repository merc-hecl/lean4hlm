import Hlm.Book
import Hlm.Agency
import Hlm.Stability

namespace Simulation

open Hlm.Story Hlm.Story.Agency

def result (s : Setting) (chapter : Nat) (actions : List Move) : Option World :=
  (snapshot s chapter).toOption.bind fun w => play s.rules w actions

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem minimum_care (r : Rules) (p : Resident) (missed : Bool)
    (cap : 0 < r.vitalityCap) (live : 0 < p.vitality) :
    0 < (updateHealth r p missed false).vitality ↔
      p.illness + p.mind.distress / 2 + (if missed || !p.mind.appetite then 2 else 0) + 1
        - (p.vitality + r.relief) ≤ p.care := by
  have limit := physical_limit r p missed cap live
  omega

theorem survivors_at_crisis :
    (snapshot standard 97).toOption.map (fun w =>
      ((successors standard.rules w).filter fun p => p.2.alive .daiyu).map Prod.fst) =
        some [.rest .daiyu] := by
  decide +kernel

theorem diverging_health :
    (result standard 97 [.wait]).map (fun w => w.alive .daiyu) = some false ∧
    (result standard 97 [.rest .daiyu]).map (fun w => w.alive .daiyu) = some true := by
  decide +kernel

theorem late_departure :
    (result standard 58 [.transfer .grandmother, .rent, .teach]).map
      (fun w => independent standard.rules w .daiyu) = some true := by
  decide +kernel

theorem eating_alone :
    (result standard 97 [.eat]).map (fun w => w.alive .daiyu) = some false := by
  decide +kernel

def recovery : List Move :=
  [.rest .daiyu, .rest .daiyu, .transfer .grandmother, .rent, .teach]

theorem recovery_stable :
    ∃ w, result standard 97 recovery = some w ∧
      ∀ order : List Bool, independent standard.rules
        (continuePeriods standard.rules w order) .daiyu = true := by
  have ok : (result standard 97 recovery).any
      (fun w => decide (Secure standard.rules (w.person .daiyu))) = true := by decide +kernel
  cases h : result standard 97 recovery with
  | none => simp [h] at ok
  | some w =>
    simp [h] at ok
    exact ⟨w, rfl, fun order =>
      secure_independent _ _ (sustainable _ w order (by decide) rfl ok)⟩

theorem combined_care :
    (snapshot standard 97).toOption.any (fun w =>
      (paired standard.rules w).any fun e =>
        e.1 == (.eat, .tend .zijuan .daiyu) && (e.2.person .daiyu).vitality == 2) = true := by
  decide +kernel

theorem care_for_baoyu :
    (result standard 33 []).map (fun w => (w.person .baoyu).care) = some 2 ∧
    (result standard 33 [.wait]).map (fun w => (w.person .baoyu).vitality) = some 5 ∧
    (result standard 33 [.tend .daiyu .baoyu]).map
      (fun w => (w.person .baoyu).vitality) = some 8 := by
  decide +kernel

end Simulation
