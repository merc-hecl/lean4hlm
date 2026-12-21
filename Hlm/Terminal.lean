import Hlm.Inference

namespace Hlm.Text

set_option maxHeartbeats 2000000

def expendable : Relation → Bool
  | .«备行» | .«持款» | .«饮品在手» | .«持书» | .«误解» | .«请访» | .«呈稿» => true
  | _ => false

theorem outcome_kept (a b : Action) : spent b a.outcome = false := by
  have never : expendable a.outcome.rel = false := by
    cases a with | mk l p q => cases l <;> rfl
  have only (f : Fact) (h : spent b f = true) : expendable f.rel = true := by
    cases b with
    | mk l p q =>
      cases l <;> simp [spent] at h
      all_goals subst f; rfl
  cases h : spent b a.outcome with
  | false => rfl
  | true => exact (Bool.false_ne_true (never.symm.trans (only _ h))).elim

theorem candidate_subset (s : State) (a : Action) (ha : enabled s a = true) :
    candidates (advance s a) ⊆ candidates s := by
  have hin := (mem_available s a).mpr ha
  rw [available,List.mem_eraseDups,List.mem_filter] at hin
  obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hin.1
  obtain ⟨k,_,eq⟩ := List.mem_flatMap.mp mem
  intro b hb
  obtain ⟨f,hf,m⟩ := List.mem_flatMap.mp hb
  rw [advance,List.mem_cons] at hf
  rcases hf with rfl | keep
  · obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp m
    refine List.mem_flatMap.mpr ⟨g,hg,List.mem_flatMap.mpr ⟨l,hl,?_⟩⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at eq hm ⊢
    rcases eq with rfl | rfl
    · exact hm
    · exact hm.symm
  · exact List.mem_flatMap.mpr ⟨f,(List.mem_filter.mp keep).1,m⟩

theorem run_finite {s t : State} {xs : List Action} (ok : run s xs = some t) :
    xs.Nodup ∧ xs ⊆ candidates s ∧ ∀ a ∈ xs, a.outcome ∉ s := by
  induction xs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [run] at ok
    split at ok
    · rename_i hb
      obtain ⟨nd,sub,fresh⟩ := ih ok
      have h := (mem_available s b).mpr hb
      rw [available,List.mem_eraseDups,List.mem_filter] at h
      refine ⟨List.nodup_cons.mpr ⟨fun m => fresh b m (by simp [advance]),nd⟩,
        List.cons_subset.mpr ⟨h.1,sub.trans (candidate_subset s b hb)⟩,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simp only [enabled,Bool.and_eq_true] at hb
        simpa using hb.2
      · intro found
        exact fresh a ha (by simp [advance,found,outcome_kept])
    · contradiction

theorem path_bound {s t : State} {xs : List Action} (ok : run s xs = some t) :
    xs.length ≤ (candidates s).length :=
  (run_finite ok).1.length_le_of_subset (run_finite ok).2.1

def endings (s : State) : Nat → List (List Action × State)
  | 0 => if available s = [] then [([],s)] else []
  | n+1 =>
    let options := available s
    (if options = [] then [([],s)] else []) ++ options.flatMap fun a =>
      (endings (advance s a) n).map fun (xs,t) => (a :: xs,t)

def terminal (s : State) := endings s (candidates s).length

theorem mem_endings (s t : State) (xs : List Action) (n : Nat) :
    (xs,t) ∈ endings s n ↔ xs.length ≤ n ∧ run s xs = some t ∧ available t = [] := by
  induction n generalizing s xs with
  | zero =>
    by_cases h : available s = [] <;> cases xs <;> simp [endings,h,run] <;> grind
  | succ n ih =>
    rw [endings,List.mem_append]
    constructor
    · rintro (stop|next)
      · split at stop
        · simp at stop
          obtain ⟨rfl,rfl⟩ := stop
          simp_all [run]
        · contradiction
      · obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp next
        obtain ⟨⟨bs,u⟩,mem,eq⟩ := List.mem_map.mp hm
        change (a :: bs,u) = (xs,t) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨len,ok,halt⟩ := (ih _ bs).mp mem
        simp [len,run,(mem_available _ _).mp ha,ok,halt]
    · rintro ⟨len,ok,halt⟩
      cases xs with
      | nil =>
        simp [run] at ok
        subst t
        exact Or.inl (by simp [halt])
      | cons a bs =>
        right
        rw [run] at ok
        split at ok
        · rename_i h
          exact List.mem_flatMap.mpr ⟨a,(mem_available _ _).mpr h,List.mem_map.mpr
            ⟨(bs,t),(ih _ bs).mpr ⟨by simpa using len,ok,halt⟩,rfl⟩⟩
        · contradiction

theorem mem_terminal (s t : State) (xs : List Action) :
    (xs,t) ∈ terminal s ↔ run s xs = some t ∧ available t = [] := by
  rw [terminal,mem_endings]
  exact ⟨And.right,fun h => ⟨path_bound h.1,h⟩⟩

end Hlm.Text
