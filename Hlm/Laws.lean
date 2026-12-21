import Hlm.Events

namespace Hlm.Story

theorem balance_conserved (h : Household) (i e : Nat) :
    let t := h.balance i e
    t.cash + h.debt + e = h.cash + i + t.debt ∧ (t.cash = 0 ∨ t.debt = 0) := by
  simp only [Household.balance]
  omega

theorem no_overdraft (r : Rules) (h : Household) (p : Resident)
    (chosen : allocate r h p = .provision) :
    h.supply = true ∧ h.debt = 0 ∧ r.cost p ≤ h.cash ∧ p.home.localResident = true := by
  unfold allocate at chosen
  split at chosen
  · contradiction
  · split at chosen
    · rename_i guard
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at guard
      exact ⟨guard.1.1.1, guard.1.2, guard.2, guard.1.1.2⟩
    · contradiction

theorem no_resurrection (r : Rules) (p : Resident) (missed bound : Bool)
    (gone : p.vitality = 0) : updateHealth r p missed bound = p := by
  simp [updateHealth, gone]

theorem physical_limit (r : Rules) (p : Resident) (missed : Bool)
    (positive : 0 < r.vitalityCap) (alive : 0 < p.vitality) :
    (updateHealth r p missed false).vitality = 0 ↔
      p.vitality + r.relief + p.care ≤
        p.illness + p.mind.distress / 2 + (if missed || !p.mind.appetite then 2 else 0) := by
  simp [updateHealth, Nat.ne_of_gt alive, Nat.sub_eq_zero_iff_le]
  omega

theorem estate_conserved {w t : World} {a : Person} (ok : spendEstate w a = .ok t) :
    t.estate + (t.person .daiyu).account.cash = w.estate + (w.person .daiyu).account.cash ∧
    t.released = true ∧ t.estate = 0 := by
  unfold spendEstate at ok
  cases h : living w a <;> rw [h] at ok <;> try contradiction
  cases h' : living w .daiyu <;> simp [h', bind, Except.bind] at ok <;> try contradiction
  unfold requireThat at ok
  split at ok <;> simp [World.put, Pure.pure, Except.pure] at ok <;> try contradiction
  split at ok <;> simp at ok <;> try contradiction
  subst t
  simp [Nat.add_comm]

theorem rumor_preserves_fact {r : Rules} {w t : World} {a b : Person} {news : MatchPlan}
    (ok : hearing r w a b news false = .ok t) : t.matchPlan = w.matchPlan := by
  unfold hearing at ok
  cases ha : living w a <;> rw [ha] at ok <;> try contradiction
  cases hb : living w b <;> simp [hb, bind, Except.bind, alter] at ok <;> try contradiction
  unfold requireThat at ok
  split at ok <;> simp [Pure.pure, Except.pure] at ok <;> try contradiction
  subst t
  rfl

end Hlm.Story
