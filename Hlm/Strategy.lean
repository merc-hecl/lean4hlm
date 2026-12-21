import Hlm.Comparison

namespace Hlm.Story

structure View where
  self : Resident
  released : Bool
  guardian : Person
  deriving DecidableEq

def observe (w : World) : View := ⟨w.person .daiyu, w.released, w.authority⟩

def groups (ws : List World) : List (List World) :=
  (ws.map observe).eraseDups.map fun v => ws.filter fun w => observe w == v

def responses (r : Rules) (s : Scene) (w : World) : List World :=
  s.options.filterMap fun c => (enact r w c).toOption

def guarantees (r : Rules) (goal : World → Bool) (ws : List World) : Script → Bool
  | [] => !ws.isEmpty && ws.all goal
  | s :: ss =>
    !ws.isEmpty && (groups ws).all fun group =>
      if s.owner == some .daiyu then
        s.options.any fun c =>
          match group.mapM (fun w => (enact r w c).toOption) with
          | none => false
          | some next => guarantees r goal next ss
      else
        let next := group.map (responses r s)
        next.all (fun xs => !xs.isEmpty) && guarantees r goal next.flatten ss

def forcedBy (r : Rules) (w : World) (ss : Script) (goal : World → Bool) : Bool :=
  guarantees r goal [w] ss

theorem indistinguishable (w t : World) (same : observe w = observe t) :
    groups [w, t] = [[w, t]] := by
  simp [groups, same, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

theorem shared_action (r : Rules) (goal : World → Bool) (w t : World)
    (s : Scene) (ss : Script) (owner : s.owner = some .daiyu) (same : observe w = observe t)
    (h : guarantees r goal [w, t] (s :: ss) = true) :
    ∃ c ∈ s.options, ∃ u v, enact r w c = .ok u ∧ enact r t c = .ok v ∧
      guarantees r goal [u, v] ss = true := by
  rw [guarantees, indistinguishable w t same] at h
  simp [owner] at h
  obtain ⟨c, mem, ok⟩ := h
  refine ⟨c, mem, ?_⟩
  cases a : enact r w c <;> cases b : enact r t c <;>
    simp [a, b, Except.toOption] at ok ⊢
  exact ok

inductive Goal where
  | alive | dead | independent | healthy | lin | xue | single | insolvent | informed
  deriving DecidableEq, Repr

def Goal.holds (r : Rules) (w : World) : Goal → Bool
  | .alive => w.alive .daiyu
  | .dead => !w.alive .daiyu
  | .independent => Hlm.Story.independent r w .daiyu
  | .healthy => w.alive .daiyu && (w.person .daiyu).illness == 0 && (w.person .daiyu).vitality == r.vitalityCap
  | .lin => w.matchPlan.married && w.matchPlan.decision == .lin
  | .xue => w.matchPlan.married && w.matchPlan.decision == .xue
  | .single => !w.matchPlan.married
  | .insolvent => w.family.debt > 0
  | .informed => w.alive .daiyu && (w.person .daiyu).mind.confirmed &&
    (w.person .daiyu).mind.belief == w.matchPlan.decision

def Goal.name : Goal → String
  | .alive => "存活"
  | .dead => "去世"
  | .independent => "独立生活"
  | .healthy => "康复"
  | .lin => "宝黛成婚"
  | .xue => "宝钗成婚"
  | .single => "宝玉未婚"
  | .insolvent => "贾府欠款"
  | .informed => "黛玉知情"

def goals : List Goal :=
  [.alive, .dead, .independent, .healthy, .lin, .xue, .single, .insolvent, .informed]

def Goal.test (g : Goal) (r : Rules) (w : World) : Bool := g.holds r w

def remainsPossible (r : Rules) (goal : World → Bool) (w : World) : Script → Bool
  | [] => goal w
  | s :: ss => s.options.any fun c =>
    (enact r w c).toOption.any fun t => remainsPossible r goal t ss

theorem possible_iff (r : Rules) (goal : World → Bool) (w : World) (ss : Script) :
    remainsPossible r goal w ss = true ↔ ∃ is t, replay r w ss is = .ok t ∧ goal t = true := by
  simp only [← mem_enumerate]
  induction ss generalizing w with
  | nil => simp [remainsPossible, enumerate, and_assoc]
  | cons s ss ih =>
    simp only [remainsPossible, List.any_eq_true, enumerate, List.mem_flatMap]
    constructor
    · rintro ⟨c, mem, he⟩
      obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
      have hc : (c, i) ∈ s.options.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi, eq⟩)
      cases h : enact r w c with
      | error _ => simp [h, Except.toOption] at he
      | ok u =>
        obtain ⟨js, t, hm, yes⟩ := (ih u).mp (by simpa [h, Except.toOption] using he)
        refine ⟨i :: js, t, ⟨(c, i), hc, ?_⟩, yes⟩
        simp only [h]
        exact List.mem_map.mpr ⟨(js, t), hm, rfl⟩
    · rintro ⟨is, t, ⟨⟨c, i⟩, hc, hm⟩, yes⟩
      have hi : s.options[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hc
      refine ⟨c, List.mem_of_getElem? hi, ?_⟩
      cases h : enact r w c with
      | error _ => simp [h] at hm
      | ok u =>
        simp only [h] at hm
        obtain ⟨⟨js, v⟩, mem, eq⟩ := List.mem_map.mp hm
        change (i :: js, v) = (is, t) at eq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact (ih u).mpr ⟨js, v, mem, yes⟩

end Hlm.Story
