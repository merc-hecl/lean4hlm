import Hlm.Dynamics

namespace Hlm.Economy

structure Rules where
  income : Nat
  cost : Nat
  supplied : Bool
  deriving Repr, DecidableEq

structure Account where
  cash : Nat
  gifts : Nat
  gap : Nat
  deriving Repr, DecidableEq

inductive Action where
  | pay
  | gift
  | provision
  deriving Repr, DecidableEq

open Action

def settle (r : Rules) (s : Account) : Account :=
  let available := s.cash + r.income
  { s with cash := available - r.cost, gap := s.gap + (r.cost - available) }

def post (r : Rules) (s : Account) : Action → Account
  | pay => settle r s
  | gift => {s with cash := s.cash + r.income, gifts := s.gifts - 1}
  | provision => {s with cash := s.cash + r.income}

def economy (r : Rules) : System Account Action where
  actions := [pay, gift, provision]
  complete a := by cases a <;> simp
  unique := by decide
  step s a :=
    match a with
    | pay => some (post r s pay)
    | gift => if s.gifts = 0 then none else some (post r s gift)
    | provision => if r.supplied then some (post r s provision) else none

def Covered (r : Rules) (s : Account) (n : Nat) : Prop :=
  (economy r).Reachable s n (fun t => t.gap = 0)

def Independent (r : Rules) (s : Account) (n : Nat) : Prop :=
  ∃ t, (economy r).run s (List.replicate n pay) = some t ∧ t.gap = 0

theorem gap_mono (r : Rules) (s t : Account) (as : List Action)
    (h : (economy r).run s as = some t) : s.gap ≤ t.gap := by
  induction as generalizing s with
  | nil => simp [System.run] at h; subst t; exact Nat.le_refl _
  | cons a as ih =>
    rw [System.run] at h
    cases hs : (economy r).step s a with
    | none => simp [hs] at h
    | some u =>
      rw [hs] at h
      apply Nat.le_trans _ (ih u h)
      cases a <;> simp [economy, post, settle] at hs
      · subst u; exact Nat.le_add_right _ _
      · simp [← hs.2]
      · simp [← hs.2]

theorem zero_gap_iff_prefixes (r : Rules) (s t : Account) (as : List Action)
    (h : (economy r).run s as = some t) :
    t.gap = 0 ↔ ∀ xs ys u, as = xs ++ ys → (economy r).run s xs = some u → u.gap = 0 := by
  constructor
  · intro ht xs ys u eq hu
    rw [eq, System.run_append, hu] at h
    have le := gap_mono r u t ys h
    omega
  · intro all
    exact all as [] t (List.append_nil as).symm h

theorem no_deadlock (r : Rules) (s : Account) (n : Nat) :
    ∃ t, (economy r).run s (List.replicate n pay) = some t := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, System.run]
    exact ih (settle r s)

theorem independent_iff (r : Rules) (s : Account) (n : Nat) :
    Independent r s n ↔ s.gap = 0 ∧ n * (r.cost - r.income) ≤ s.cash := by
  induction n generalizing s with
  | zero => simp [Independent, System.run]
  | succ n ih =>
    have step : Independent r s (n + 1) ↔ Independent r (settle r s) n := by
      unfold Independent
      rw [List.replicate_succ]
      rfl
    rw [step, ih, Nat.succ_mul]
    simp only [settle]
    by_cases h : r.cost ≤ r.income
    · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]
      omega
    · omega

theorem finite_limit (r : Rules) (s : Account) (deficit : r.income < r.cost) :
    ¬ Independent r s (s.cash + 1) := by
  intro h
  have bound := ((independent_iff r s _).mp h).2
  have le := Nat.mul_le_mul_left (s.cash + 1) (show 1 ≤ r.cost - r.income by omega)
  omega

theorem permanent_iff (r : Rules) (s : Account) :
    (∀ n, Independent r s n) ↔ s.gap = 0 ∧ r.cost ≤ r.income := by
  constructor
  · intro h
    exact ⟨((independent_iff r s 0).mp (h 0)).1,
      Nat.le_of_not_gt fun deficit => finite_limit r s deficit (h _)⟩
  · rintro ⟨clear, enough⟩ n
    rw [independent_iff, Nat.sub_eq_zero_of_le enough, Nat.mul_zero]
    exact ⟨clear, Nat.zero_le _⟩

theorem supplied_covered (r : Rules) (s : Account) (n : Nat)
    (supply : r.supplied = true) (clear : s.gap = 0) : Covered r s n := by
  induction n generalizing s with
  | zero => exact ⟨[], s, rfl, rfl, clear⟩
  | succ n ih =>
    obtain ⟨as, t, len, ok, goal⟩ := ih {s with cash := s.cash + r.income} clear
    exact ⟨provision :: as, t, by simp [len], by simpa [System.run, economy, post, supply] using ok, goal⟩

theorem dependence (r : Rules) (s : Account)
    (supply : r.supplied = true) (clear : s.gap = 0) (deficit : r.income < r.cost) :
    (∀ n, Covered r s n) ∧ ∃ n, ¬ Independent r s n := by
  exact ⟨fun n => supplied_covered r s n supply clear, s.cash + 1, finite_limit r s deficit⟩

theorem resources_needed (r : Rules) (s t : Account) (as : List Action)
    (off : r.supplied = false) (ok : (economy r).run s as = some t) (goal : t.gap = 0) :
    as.length * r.cost ≤ s.cash + as.length * r.income + s.gifts * r.cost := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, Nat.succ_mul]
    cases a with
    | pay =>
      have next : (economy r).run (settle r s) as = some t := ok
      have bound := ih _ next
      have noGap := gap_mono r _ _ _ next
      simp only [settle] at bound noGap
      omega
    | gift =>
      cases hg : s.gifts with
      | zero => simp [System.run, economy, hg] at ok
      | succ g =>
        have next : (economy r).run {s with cash := s.cash + r.income, gifts := g} as = some t := by
          simpa [System.run, economy, post, hg] using ok
        have bound := ih _ next
        dsimp at bound
        rw [Nat.succ_mul]
        omega
    | provision => simp [System.run, economy, off] at ok

theorem covered_iff (r : Rules) (s : Account) (n : Nat) :
    Covered r s n ↔ s.gap = 0 ∧
      (r.supplied = true ∨ n * r.cost ≤ s.cash + n * r.income + s.gifts * r.cost) := by
  constructor
  · rintro ⟨as, t, rfl, ok, goal⟩
    have le := gap_mono r _ _ _ ok
    refine ⟨by omega, ?_⟩
    cases off : r.supplied with
    | true => exact Or.inl rfl
    | false => exact Or.inr (resources_needed r s t as off ok goal)
  · rintro ⟨clear, supply | bound⟩
    · exact supplied_covered r s n supply clear
    induction n generalizing s with
    | zero => exact ⟨[], s, rfl, rfl, clear⟩
    | succ n ih =>
      cases hg : s.gifts with
      | zero =>
        have self : Independent r s (n + 1) := by
          rw [independent_iff, Nat.mul_sub, Nat.sub_le_iff_le_add]
          simpa [clear, hg] using bound
        obtain ⟨t, ok, goal⟩ := self
        exact ⟨_, t, List.length_replicate, ok, goal⟩
      | succ g =>
        simp only [hg, Nat.succ_mul] at bound
        obtain ⟨as, t, len, ok, goal⟩ :=
          ih {s with cash := s.cash + r.income, gifts := g} clear (by dsimp; omega)
        exact ⟨gift :: as, t, by simp [len], by simpa [System.run, economy, post, hg] using ok, goal⟩

end Hlm.Economy
