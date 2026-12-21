import Hlm.Laws

namespace Hlm.Story

def Secure (r : Rules) (p : Resident) : Prop :=
  p.home = .own ∧ p.working = true ∧ p.account.gifts = 0 ∧ p.account.gap = 0 ∧
  p.mind.appetite = true ∧ p.mind.distress = 0 ∧ p.illness ≤ r.relief ∧
  0 < p.vitality ∧ r.basic + r.rent + r.treatment ≤ r.wage

instance (r : Rules) (p : Resident) : Decidable (Secure r p) := by unfold Secure; infer_instance

theorem secure_independent (r : Rules) (w : World) (h : Secure r (w.person .daiyu)) :
    independent r w .daiyu = true := by
  obtain ⟨home, job, _, _, eat, _, _, live, wage⟩ := h
  simp [independent, World.alive, home, job, eat, Rules.income, live, wage]

theorem authorized_payment (r : Rules) (h : Household) (p : Resident) :
    let terms : Economy.Rules := ⟨r.income p, r.cost p, h.supply⟩
    let a := allocate r h p
    (Economy.economy terms).step p.account a = some (Economy.post terms p.account a) := by
  dsimp only
  unfold allocate
  split
  · rename_i stock
    simp [Economy.economy, Nat.ne_of_gt stock]
  · split
    · rename_i ok
      have hs := (no_overdraft r h p (by simp [allocate, *])).1
      simp [Economy.economy, hs]
    · rfl

theorem support_other (r : Rules) (w : World) (a b : Person) (ne : b ≠ a) :
    (support r w a).person b = w.person b := by
  dsimp only [support]
  split <;> simp [World.put, ne]

theorem secure_support (r : Rules) (w : World) (cap : 0 < r.vitalityCap)
    (realist : r.tearLimit = none) (h : Secure r (w.person .daiyu)) :
    Secure r ((support r w .daiyu).person .daiyu) := by
  obtain ⟨home, job, gifts, gap, eat, calm, illness, alive, wage⟩ := h
  have paid : r.cost (w.person .daiyu) ≤ (w.person .daiyu).account.cash + r.wage := by
    simp only [Rules.cost, home, BEq.rfl, ite_true]
    split <;> omega
  have method : allocate r w.family (w.person .daiyu) = .pay := by
    simp [allocate, gifts, home, Home.localResident]
  simp only [Secure, support, method, World.put, World.alive, home, job, gifts, gap,
    eat, calm, alive, updateHealth, Nat.ne_of_gt alive, Rules.income,
    Economy.post, Economy.settle, realist]
  simp [Nat.sub_eq_zero_of_le paid, wage]
  omega

theorem secure_period (r : Rules) (w : World) (first : Bool) (cap : 0 < r.vitalityCap)
    (realist : r.tearLimit = none) (h : Secure r (w.person .daiyu)) :
    Secure r ((advance r w first).person .daiyu) := by
  have b : Person.daiyu ≠ .baoyu := by decide
  have c : Person.daiyu ≠ .baochai := by decide
  cases first <;> simp only [advance, List.foldl_cons, List.foldl_nil, Bool.false_eq_true,
    ite_false, ite_true, support_other r _ _ _ b, support_other r _ _ _ c] <;>
      apply secure_support r _ cap realist <;>
      simpa only [support_other r _ _ _ b, support_other r _ _ _ c] using h

def continuePeriods (r : Rules) (w : World) (order : List Bool) : World :=
  order.foldl (advance r) w

theorem sustainable (r : Rules) (w : World) (order : List Bool) (cap : 0 < r.vitalityCap)
    (realist : r.tearLimit = none) (h : Secure r (w.person .daiyu)) :
    Secure r ((continuePeriods r w order).person .daiyu) := by
  induction order generalizing w with
  | nil => exact h
  | cons first rest ih => exact ih _ (secure_period r w first cap realist h)

end Hlm.Story
