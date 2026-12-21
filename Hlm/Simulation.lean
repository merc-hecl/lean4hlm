import Hlm.Novel
import experienment.Simulation
import Hlm.Query

namespace Hlm.Economy

abbrev Path := List Action × Account

def witness (paths : List Path) : Option Path :=
  paths.find? fun p => p.2.gap == 0

theorem witness_iff (r : Rules) (s : Account) (n : Nat) :
    (witness ((economy r).paths s n)).isSome = true ↔ Covered r s n := by
  simp only [witness, List.find?_isSome, beq_iff_eq, Covered, System.reachable_iff]

def selfFunded (r : Rules) (s : Account) (n : Nat) : Bool :=
  match (economy r).run s (List.replicate n .pay) with
  | none => false
  | some t => t.gap == 0

theorem selfFunded_iff (r : Rules) (s : Account) (n : Nat) :
    selfFunded r s n = true ↔ Independent r s n := by
  unfold selfFunded Independent
  cases (economy r).run s (List.replicate n .pay) <;> simp

end Hlm.Economy
