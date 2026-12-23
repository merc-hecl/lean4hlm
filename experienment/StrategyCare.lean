import Hlm.StrategyCare
import experienment.Causal

namespace Experienment.Causal

open Hlm.Text.Causal

theorem stages_exact (p : Laws) (s : Model) (xs : List Model) (n : Nat) :
    s ∈ stages p xs n ↔ s ∈ xs ∧ viable p s n := by
  induction n generalizing xs s with
  | zero => simp [stages,viable]
  | succ n ih =>
    simp only [stages,List.mem_filter,List.any_eq_true,List.all_eq_true,
      List.contains_iff_mem,ih,viable]
    constructor
    · rintro ⟨hs,d,_,h⟩
      refine ⟨hs,d,fun r hr => (h _ ?_).2⟩
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
    · rintro ⟨hs,d,h⟩
      refine ⟨hs,d,decision_complete d,fun t ht => ⟨?_,?_⟩⟩
      · exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr
          ⟨s,hs,List.mem_flatMap.mpr ⟨d,decision_complete d,ht⟩⟩)
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ht)
        exact h r hr

theorem guaranteed_iff (p : Laws) (s : Model) (n : Nat) :
    guaranteed p s n = true ↔ viable p s n := by
  have result := stages_exact p s [s] n
  have subset : ∀ t ∈ stages p [s] n, t = s := by
    intro t ht
    exact List.mem_singleton.mp ((stages_exact ..).mp ht).1
  unfold guaranteed
  cases h : stages p [s] n with
  | nil => simp [h] at result; simp [result]
  | cons t ts =>
    have eq := subset t (by simp [h])
    simp [h,eq] at result
    simp [result]

theorem outcomes_exact (p : Laws) (s t : Model) (n : Nat) :
    t ∈ outcomes p s n ↔
    ∃ path : List (Decision × Response), path.length = n ∧
      (∀ a ∈ path, a.2 ∈ responses) ∧
      path.foldl (fun u a => responseStep p u a.1 a.2) s = t := by
  induction n generalizing t with
  | zero => simp [outcomes,eq_comm]
  | succ n ih =>
    simp only [outcomes,options,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨u,hu,d,_,r,hr,rfl⟩
      obtain ⟨xs,len,valid,rfl⟩ := (ih u).mp hu
      refine ⟨xs ++ [(d,r)],by simp [len],?_,by simp⟩
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact valid a h
      · rw [List.mem_singleton.mp h]
        exact hr
    · rintro ⟨xs,len,valid,rfl⟩
      obtain ⟨ys,rfl⟩ : ∃ ys : List (Decision × Response), ys.reverse = xs := ⟨_,List.reverse_reverse xs⟩
      cases ys with
      | nil => simp at len
      | cons a ys =>
        simp only [List.reverse_cons] at *
        refine ⟨_,(ih _).mpr ⟨ys.reverse,by simpa using len,?_,rfl⟩,
          a.1,decision_complete _,a.2,valid a (by simp),by simp⟩
        exact fun b hb => valid b (List.mem_append_left _ hb)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem uncertain_rescue :
    let s := atLine 97 23679
    viable exampleLaws s 5 ∧ ¬viable exampleLaws s 6 ∧ possible exampleLaws s 6 := by
  simp only [← guaranteed_iff]
  decide +kernel

end Experienment.Causal
