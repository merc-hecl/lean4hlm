import Hlm.Economy

namespace Hlm.Daiyu

open Economy

inductive Evidence where
  | giftReceived45
  | supplyReported57
  deriving DecidableEq, Repr

def Evidence.source : Evidence → String
  | .giftReceived45 => "第四十五回·宝钗送燕窝"
  | .supplyReported57 => "第五十七回·紫鹃谈每日供给"

structure Parameters where
  cash : Nat
  property : Nat
  income : Nat
  cost : Nat
  portionsPerGift : Nat
  deriving Repr

structure Scenario where
  evidence : List Evidence
  supplyContinues : Bool
  authorized : Bool
  deriving Repr

def Scenario.initial (sc : Scenario) (p : Parameters) : Account :=
  { cash := p.cash + if sc.authorized then p.property else 0
    gifts := if .giftReceived45 ∈ sc.evidence then p.portionsPerGift else 0
    gap := 0 }

def Scenario.rules (sc : Scenario) (p : Parameters) : Rules :=
  ⟨p.income, p.cost, sc.supplyContinues && decide (.supplyReported57 ∈ sc.evidence)⟩

def baseline : Scenario := ⟨[], false, false⟩
def chapter45 : Scenario := ⟨[.giftReceived45], false, false⟩
def chapter57 : Scenario := ⟨[.supplyReported57], true, false⟩
def interrupted : Scenario := {chapter57 with supplyContinues := false}
def authorized : Scenario := ⟨[], false, true⟩

def experiment : Parameters :=
  { cash := 2, property := 3, income := 1, cost := 2, portionsPerGift := 1 }

theorem authorization_effect (p : Parameters) (n : Nat) :
    (Independent (authorized.rules p) (authorized.initial p) n ∧
      ¬ Independent (baseline.rules p) (baseline.initial p) n) ↔
    p.cash < n * (p.cost - p.income) ∧ n * (p.cost - p.income) ≤ p.cash + p.property := by
  simp [independent_iff, authorized, baseline, Scenario.initial, Scenario.rules, and_comm]

theorem gift_horizon (n : Nat) :
    Covered (chapter45.rules experiment) (chapter45.initial experiment) n ↔ n ≤ 4 := by
  simp [covered_iff, chapter45, Scenario.rules, Scenario.initial, experiment]
  omega

theorem regular_support :
    (∀ n, Covered (chapter57.rules experiment) (chapter57.initial experiment) n) ∧
    ¬ Independent (chapter57.rules experiment) (chapter57.initial experiment) 3 :=
  ⟨fun n => supplied_covered _ _ n rfl rfl, finite_limit _ _ (by decide)⟩

theorem supply_interruption (p : Parameters) (n : Nat) :
    (Covered (chapter57.rules p) (chapter57.initial p) n ∧
      ¬ Covered (interrupted.rules p) (interrupted.initial p) n) ↔
    p.cash + n * p.income < n * p.cost := by
  simp [covered_iff, interrupted, chapter57, Scenario.rules, Scenario.initial]

end Hlm.Daiyu
