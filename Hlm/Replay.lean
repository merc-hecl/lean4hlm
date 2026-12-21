import Hlm.Events

namespace Hlm.Story

structure Choice where
  label : String
  events : List Event
  deriving Repr

structure Scene where
  chapter : Nat
  owner : Option Person
  written : Choice
  alternatives : List Choice
  deriving Repr

def scene (n : Nat) (title : String) (events : List Event) : Scene :=
  ⟨n, none, ⟨title, events⟩, []⟩

def branch (n : Nat) (p : Person) (label : String) (es : List Event) (others : List Choice) : Scene :=
  ⟨n, some p, ⟨label, es⟩, others⟩

def Scene.options (s : Scene) := s.written :: s.alternatives

def enact (r : Rules) (w : World) (c : Choice) : Outcome := c.events.foldlM (step r) w

abbrev Script := List Scene
abbrev Path := List Nat × World

def replay (r : Rules) (w : World) (ss : Script) (is : List Nat) : Outcome := do
  match ss, is with
  | [], [] => return w
  | s :: more, i :: rest =>
    let some c := s.options[i]? | throw s!"第{s.chapter}回没有选择 {i}"
    match enact r w c with
    | .error reason => throw s!"第{s.chapter}回「{c.label}」{reason}"
    | .ok t => replay r t more rest
  | _, _ => throw "选择数与场次数不符"

def original (r : Rules) (w : World) (ss : Script) : Outcome :=
  replay r w ss (List.replicate ss.length 0)

def enumerate (r : Rules) (w : World) : Script → List Path
  | [] => [([], w)]
  | s :: ss => s.options.zipIdx.flatMap fun (c, i) =>
    match enact r w c with
    | .error _ => []
    | .ok t => (enumerate r t ss).map fun p => (i :: p.1, p.2)

theorem mem_enumerate (r : Rules) (w t : World) (ss : Script) (is : List Nat) :
    (is, t) ∈ enumerate r w ss ↔ replay r w ss is = .ok t := by
  induction ss generalizing w is with
  | nil => cases is <;> simp [enumerate, replay, eq_comm, Pure.pure, Except.pure]
  | cons s ss ih =>
    rw [enumerate, List.mem_flatMap]
    constructor
    · rintro ⟨⟨c, i⟩, hc, hm⟩
      have hi : s.options[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hc
      cases he : enact r w c with
      | error msg => simp [he] at hm
      | ok u =>
        simp only [he] at hm
        obtain ⟨⟨js, v⟩, hj, eq⟩ := List.mem_map.mp hm
        change (i :: js, v) = (is, t) at eq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        simpa [replay, hi, he] using (ih u js).mp hj
    · intro h
      cases is with
      | nil => cases h
      | cons i js =>
        cases hi : s.options[i]? with
        | none => simp [replay, hi] at h
        | some c =>
          refine ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr hi, ?_⟩
          cases he : enact r w c with
          | error msg => simp [replay, hi, he] at h
          | ok u =>
            simp only [he]
            exact List.mem_map.mpr ⟨(js, t), (ih u js).mpr (by simpa [replay, hi, he] using h), rfl⟩

def edits (p : Path) := p.1.countP (· != 0)

def closest (ps : List Path) (goal : World → Bool) : Option Path :=
  (ps.filter fun p => goal p.2).minOn? edits

theorem optimal {r : Rules} {w : World} {ss : Script} {goal : World → Bool} {best : Path}
    (result : closest (enumerate r w ss) goal = some best) :
    replay r w ss best.1 = .ok best.2 ∧ goal best.2 = true ∧
    ∀ is t, replay r w ss is = .ok t → goal t = true → edits best ≤ edits (is, t) := by
  unfold closest at result
  obtain ⟨mem, yes⟩ := List.mem_filter.mp (List.minOn?_mem result)
  refine ⟨(mem_enumerate _ _ _ _ _).mp mem, yes, ?_⟩
  intro is t ok ht
  have hm : (is, t) ∈ (enumerate r w ss).filter (fun p => goal p.2) :=
    List.mem_filter.mpr ⟨(mem_enumerate _ _ _ _ _).mpr ok, ht⟩
  have le := List.apply_minOn_le_of_mem (f := edits) hm
  rw [List.minOn_eq_of_minOn?_eq_some result] at le
  exact le

def unavoidable (ps : List Path) (goal : World → Bool) : Bool :=
  !ps.isEmpty && ps.all fun p => goal p.2

theorem unavoidable_iff (r : Rules) (w : World) (ss : Script) (goal : World → Bool) :
    unavoidable (enumerate r w ss) goal = true ↔
      (∃ is t, replay r w ss is = .ok t) ∧
      ∀ is t, replay r w ss is = .ok t → goal t = true := by
  have ne (xs : List Path) : xs ≠ [] ↔ ∃ p, p ∈ xs := by cases xs <;> simp
  simp only [unavoidable, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, ne, Prod.exists, Prod.forall, mem_enumerate]

end Hlm.Story
