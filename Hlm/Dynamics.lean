namespace Hlm

structure System (State Action : Type) where
  actions : List Action
  complete : ∀ a, a ∈ actions
  unique : actions.Nodup
  step : State → Action → Option State

namespace System

variable {S A : Type} (m : System S A)

def run (m : System S A) (s : S) : List A → Option S
  | [] => some s
  | a :: as => (m.step s a).bind fun t => m.run t as

theorem run_append (s : S) (xs ys : List A) :
    m.run s (xs ++ ys) = (m.run s xs).bind (fun t => m.run t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, run]
    cases m.step s a <;> simp [ih]

def paths (m : System S A) (s : S) : Nat → List (List A × S)
  | 0 => [([], s)]
  | n + 1 => m.actions.flatMap fun a =>
    match m.step s a with
    | none => []
    | some t => (m.paths t n).map fun (as, u) => (a :: as, u)

theorem mem_paths (s t : S) (as : List A) (n : Nat) :
    (as, t) ∈ m.paths s n ↔ as.length = n ∧ m.run s as = some t := by
  induction n generalizing s as with
  | zero =>
    cases as <;> simp [paths, run, eq_comm]
  | succ n ih =>
    rw [paths, List.mem_flatMap]
    constructor
    · rintro ⟨a, _, h⟩
      cases hs : m.step s a with
      | none => simp [hs] at h
      | some u =>
        rw [hs] at h
        obtain ⟨⟨bs, v⟩, hb, he⟩ := List.mem_map.mp h
        change (a :: bs, v) = (as, t) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨len, ok⟩ := (ih u bs).mp hb
        simp [len, run, hs, ok]
    · rintro ⟨len, ok⟩
      cases as with
      | nil => simp at len
      | cons a bs =>
        refine ⟨a, m.complete a, ?_⟩
        cases hs : m.step s a with
        | none => simp [run, hs] at ok
        | some u =>
          exact List.mem_map.mpr ⟨(bs, t), (ih u bs).mpr
            ⟨by simpa using len, by simpa [run, hs] using ok⟩, rfl⟩

def Reachable (s : S) (n : Nat) (goal : S → Prop) : Prop :=
  ∃ as t, as.length = n ∧ m.run s as = some t ∧ goal t

theorem reachable_iff (s : S) (n : Nat) (goal : S → Prop) :
    m.Reachable s n goal ↔ ∃ p ∈ m.paths s n, goal p.2 := by
  constructor
  · rintro ⟨as, t, len, ok, h⟩
    exact ⟨(as, t), (m.mem_paths _ _ _ _).mpr ⟨len, ok⟩, h⟩
  · rintro ⟨⟨as, t⟩, mem, h⟩
    obtain ⟨len, ok⟩ := (m.mem_paths _ _ _ _).mp mem
    exact ⟨as, t, len, ok, h⟩

end System
end Hlm
