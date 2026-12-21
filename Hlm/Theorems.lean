import Hlm.Strategy
import Hlm.Stability

namespace Hlm.Story

def statusAt (setting : Setting) (n : Nat) : Option Bool :=
  (snapshot setting n).toOption.map (fun w => w.alive .daiyu)

def changedAt (setting : Setting) (n : Nat) (modify : Scene → Bool) : Option World :=
  let ss := between 0 n
  (replay setting.rules (initial setting) ss (ss.map fun s => if modify s then 1 else 0)).toOption

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem wedding_timing :
    statusAt standard 97 = some true ∧ statusAt standard 98 = some false := by decide +kernel

theorem one_change :
    (changedAt standard 98 (fun s => s.chapter == 97 && s.owner == some .zijuan)).map
      (fun w => w.alive .daiyu && w.matchPlan.married && w.matchPlan.decision == .xue) = some true :=
  by decide +kernel

def independentWorld : Option World :=
  changedAt standard 120 (fun s =>
      (s.chapter == 57 && s.alternatives.any (fun c => c.events.any (fun e =>
        match e with | .release _ => true | _ => false))) ||
      (s.chapter == 80 && s.owner == some .daiyu))

theorem independent_ending :
    independentWorld.map (fun w => independent standard.rules w .daiyu) = some true :=
  by decide +kernel

theorem gentler_response :
    statusAt {standard with rules := {standard.rules with shock := 3}} 98 = some true :=
  by decide +kernel

def leastChanges (g : Goal) : Option Nat :=
  (closest (enumerate standard.rules (initial standard) book) (g.test standard.rules)).map edits

set_option maxHeartbeats 3000000 in
theorem minimum_independent : leastChanges .independent = some 3 := by decide +kernel

theorem late_care_expires :
    (changedAt standard 105 (fun s => s.chapter == 97 && s.owner == some .zijuan)).map
      (fun w => w.alive .daiyu) = some false := by decide +kernel

set_option maxRecDepth 8192 in
theorem independent_continuation (order : List Bool) :
    ∃ w, independentWorld = some w ∧
      independent standard.rules (continuePeriods standard.rules w order) .daiyu = true := by
  have yes : independentWorld.any (fun w => decide (Secure standard.rules (w.person .daiyu))) = true :=
    by decide +kernel
  cases eq : independentWorld with
  | none => simp [eq] at yes
  | some w =>
    simp [eq] at yes
    exact ⟨w, rfl, secure_independent _ _ (sustainable _ w order (by decide) rfl yes)⟩

end Hlm.Story
