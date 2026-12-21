import Hlm.Evidence

namespace Hlm.Text

set_option maxHeartbeats 2000000

inductive Law where
  | deferGift | travel | teach | review | compose | nurse | summon | serve | remit | clarify | receive
  | draft
  | lend
  | study
  | askWhy
  | answer
  | reconsider
  | accept
  | apprentice
  | share
  | borrow
  | revise
  | join
  | thank
  | examine
  | decline
  | fetch
  | heat
  | assist
  | discuss | visit | helpUp
  | notify | refuse | pauseClub | restrict | comfort | hear
  deriving Repr, DecidableEq

def laws : List Law := [.deferGift,.travel,.teach,.review,.compose,.nurse,.summon,.serve,.remit,.clarify,.receive,.draft,.lend,.study,.askWhy,.answer,.reconsider,.accept,.apprentice,.share,.borrow,.revise,.join,.thank,.examine,.decline,.fetch,.heat,.assist,.discuss,.visit,.helpUp,.notify,.refuse,.pauseClub,.restrict,.comfort,.hear]

theorem laws_complete (l : Law) : l ∈ laws := by cases l <;> simp [laws]

structure Action where
  law : Law
  actor : Person
  other : Person
  deriving Repr, DecidableEq

def Action.trigger (x : Action) : Fact :=
  let a := x.actor
  let b := x.other
  match x.law with
  | .travel => ⟨.«接往»,b,a⟩
  | .teach => ⟨.«求教»,b,a⟩
  | .review => ⟨.«呈稿»,b,a⟩
  | .compose => ⟨.«邀诗»,b,a⟩
  | .nurse | .summon => ⟨.«看护»,a,b⟩
  | .serve => ⟨.«饮品在手»,a,b⟩
  | .remit => ⟨.«托付»,a,b⟩
  | .clarify => ⟨.«听闻»,a,b⟩
  | .deferGift | .receive => ⟨.«赠物送达»,b,a⟩

  | .draft => ⟨.«缺稿»,b,a⟩
  | .lend => ⟨.«求阅»,b,a⟩
  | .study => ⟨.«交书»,b,a⟩
  | .askWhy => ⟨.«误解»,a,b⟩
  | .answer => ⟨.«追问»,b,a⟩
  | .reconsider => ⟨.«辩解»,b,a⟩
  | .accept => ⟨.«求教»,b,a⟩
  | .apprentice => ⟨.«应允»,b,a⟩
  | .share => ⟨.«求借»,b,a⟩
  | .borrow => ⟨.«交书»,b,a⟩
  | .revise => ⟨.«评稿»,a,b⟩
  | .join => ⟨.«邀诗»,b,a⟩
  | .thank => ⟨.«赠物送达»,b,a⟩
  | .examine => ⟨.«候诊»,b,a⟩
  | .decline => ⟨.«请访»,b,a⟩
  | .fetch => ⟨.«索帕»,b,a⟩
  | .heat => ⟨.«要火»,b,a⟩
  | .assist => ⟨.«饮品在手»,a,b⟩
  | .discuss => ⟨.«自述读毕»,b,a⟩
  | .visit => ⟨.«闻急»,a,b⟩
  | .helpUp => ⟨.«请扶»,b,a⟩

  | .notify => ⟨.«目睹发病»,a,b⟩
  | .refuse => ⟨.«求见»,b,a⟩
  | .pauseClub => ⟨.«忧妨课»,a,b⟩
  | .restrict => ⟨.«闻禁令»,a,b⟩
  | .comfort => ⟨.«见泣»,a,b⟩
  | .hear => ⟨.«泄露»,b,a⟩

def Action.conditions (x : Action) : List Fact :=
  let a := x.actor
  let b := x.other
  match x.law with
  | .travel => [⟨.«备行»,b,a⟩, ⟨.«有护送»,b,a⟩]
  | .teach => [⟨.«能诗»,a,a⟩, ⟨.«应允»,a,b⟩, ⟨.«在旁»,b,a⟩]
  | .review => [⟨.«讲诗»,a,b⟩]
  | .compose => [⟨.«能诗»,a,a⟩, ⟨.«应允»,a,b⟩]
  | .summon => [⟨.«危急»,b,b⟩,⟨.«有求援经历»,a,b⟩]
  | .nurse => [⟨.«病中»,b,b⟩]
  | .serve => [⟨.«看护»,a,b⟩, ⟨.«愿饮»,b,a⟩]
  | .remit => [⟨.«持款»,a,b⟩]
  | .deferGift => [⟨.«来历存疑»,a,b⟩]
  | .clarify | .receive => []

  | .draft => [⟨.«允代笔»,a,b⟩, ⟨.«能诗»,a,a⟩, ⟨.«在旁»,a,b⟩]
  | .lend => [⟨.«许阅»,a,b⟩, ⟨.«持书»,a,a⟩]
  | .study => [⟨.«求阅»,a,b⟩]
  | .askWhy => [⟨.«求解»,b,a⟩]
  | .answer => [⟨.«求解»,a,b⟩]
  | .reconsider => [⟨.«误解»,a,b⟩]
  | .accept => [⟨.«能诗»,a,a⟩, ⟨.«在旁»,b,a⟩]
  | .apprentice => [⟨.«求教»,a,b⟩]
  | .share => [⟨.«提供读本»,a,b⟩, ⟨.«讲诗»,a,b⟩, ⟨.«在旁»,b,a⟩]
  | .borrow => [⟨.«求借»,a,b⟩]
  | .revise => [⟨.«讲诗»,a,b⟩]
  | .join => [⟨.«能诗»,a,a⟩]
  | .thank => []
  | .examine => [⟨.«在旁»,a,b⟩]
  | .decline => [⟨.«避嫌»,a,b⟩]
  | .fetch => [⟨.«看护»,a,b⟩]
  | .heat => [⟨.«看护»,a,b⟩]
  | .assist => [⟨.«看护»,a,b⟩, ⟨.«似欲饮»,b,a⟩]
  | .discuss => [⟨.«讲诗»,a,b⟩, ⟨.«在旁»,b,a⟩]
  | .visit => []
  | .helpUp => [⟨.«看护»,a,b⟩, ⟨.«在旁»,a,b⟩]

  | .notify => [⟨.«在旁»,a,b⟩, ⟨.«危急»,b,b⟩]
  | .refuse => [⟨.«未辨来客»,a,b⟩, ⟨.«推辞»,a,b⟩]
  | .pauseClub => [⟨.«主社»,a,.«诗社»⟩]
  | .restrict => [⟨.«议事»,a,b⟩]
  | .comfort => [⟨.«在旁»,a,b⟩]
  | .hear => [⟨.«在旁»,a,b⟩]

def Action.outcome (x : Action) : Fact :=
  let r := match x.law with
    | .travel => Relation.«启程»
    | .teach => .«讲诗»
    | .review => .«评稿»
    | .compose => .«联诗»
    | .nurse => .«守候»
    | .summon => .«求援»
    | .serve => .«助饮»
    | .remit => .«转交»
    | .clarify => .«追问»
    | .deferGift => .«推辞»
    | .receive => .«收讫»
    | .draft => .«代拟»
    | .lend => .«交书»
    | .study => .«读毕»
    | .askWhy => .«追问»
    | .answer => .«辩解»
    | .reconsider => .«释疑»
    | .accept => .«应允»
    | .apprentice => .«拜师»
    | .share => .«交书»
    | .borrow => .«借得»
    | .revise => .«嘱改»
    | .join => .«应允»
    | .thank => .«道谢»
    | .examine => .«诊视»
    | .decline => .«辞访»
    | .fetch => .«交帕»
    | .heat => .«生火»
    | .assist => .«助饮»
    | .discuss => .«问心得»
    | .visit => .«到访»
    | .helpUp => .«扶持»
    | .notify => .«求援»
    | .refuse => .«拒门»
    | .pauseClub => .«缓社»
    | .restrict => .«禁传»
    | .comfort => .«询问»
    | .hear => .«听闻»
  ⟨r,x.actor,x.other⟩

abbrev State := List Fact

def compatible (s : State) (x : Action) : Bool :=
  let a := x.actor
  let b := x.other
  match x.law with
  | .receive => !s.contains ⟨.«推辞»,a,b⟩ || s.contains ⟨.«允留»,a,b⟩
  | .deferGift => !s.contains ⟨.«收讫»,a,b⟩ && !s.contains ⟨.«允留»,a,b⟩
  | _ => true

def enabled (s : State) (x : Action) : Bool :=
  (x.actor.isPerson && x.other.isPerson && x.actor != x.other && compatible s x) && s.contains x.trigger && x.conditions.all s.contains &&
  !s.contains ⟨.«已故»,x.actor,x.actor⟩ && !s.contains ⟨.«已故»,x.other,x.other⟩ &&
  !s.contains x.outcome

def candidates (s : State) : List Action :=
  s.flatMap fun f => laws.flatMap fun l => [⟨l,f.a,f.b⟩,⟨l,f.b,f.a⟩]

def available (s : State) := ((candidates s).filter (enabled s)).eraseDups

theorem mem_available (s : State) (x : Action) :
    x ∈ available s ↔ enabled s x = true := by
  rw [available,List.mem_eraseDups,List.mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have t : x.trigger ∈ s := by
    simp only [enabled,Bool.and_eq_true,List.contains_iff_mem] at h
    exact h.1.1.1.1.2
  apply List.mem_flatMap.mpr
  refine ⟨x.trigger,t,List.mem_flatMap.mpr ⟨x.law,laws_complete _,?_⟩⟩
  cases x with
  | mk l a b => cases l <;> simp [Action.trigger]

def protectedFact (r : Relation) : Bool :=
  match r with
  | .«取得遗产» | .«受薪» | .«自有住所» | .«预支获准» | .«聘任» | .«已故» | .«婚礼» => true
  | _ => false

def spent (a : Action) (f : Fact) : Bool :=
  let p := a.actor
  let q := a.other
  match a.law with
  | .travel => f == ⟨.«备行»,q,p⟩
  | .remit => f == ⟨.«持款»,p,q⟩
  | .serve | .assist => f == ⟨.«饮品在手»,p,q⟩
  | .lend => f == ⟨.«持书»,p,p⟩
  | .reconsider => f == ⟨.«误解»,p,q⟩
  | .decline => f == ⟨.«请访»,q,p⟩
  | .review => f == ⟨.«呈稿»,q,p⟩
  | _ => false

def advance (s : State) (a : Action) : State :=
  a.outcome :: s.filter fun f => protectedFact f.rel || !spent a f

def run (s : State) : List Action → Option State
  | [] => some s
  | a :: rest => if enabled s a then run (advance s a) rest else none

def paths (s : State) : Nat → List (List Action × State)
  | 0 => [([],s)]
  | n+1 => (available s).flatMap fun a =>
    (paths (advance s a) n).map fun (as,t) => (a :: as,t)

theorem mem_paths (s t : State) (as : List Action) (n : Nat) :
    (as,t) ∈ paths s n ↔ as.length = n ∧ run s as = some t := by
  induction n generalizing s as with
  | zero =>
    cases as with
    | nil => simp [paths,run,eq_comm]
    | cons => simp [paths]
  | succ n ih =>
    rw [paths,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hm⟩
      obtain ⟨⟨bs,u⟩,mem,eq⟩ := List.mem_map.mp hm
      change (a :: bs,u) = (as,t) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨len,ok⟩ := (ih _ bs).mp mem
      simp [len,run,(mem_available _ _).mp ha,ok]
    · rintro ⟨len,ok⟩
      cases as with
      | nil => simp at len
      | cons a bs =>
        by_cases h : enabled s a = true
        · exact ⟨a,(mem_available _ _).mpr h,List.mem_map.mpr
            ⟨(bs,t),(ih _ bs).mpr ⟨by simpa using len,by simpa [run,h] using ok⟩,rfl⟩⟩
        · simp [run,h] at ok

theorem evidence_preserved (f : Fact) (protectedRel : protectedFact f.rel = true)
    {s t : State} {as : List Action} (ok : run s as = some t) : f ∈ t ↔ f ∈ s := by
  induction as generalizing s with
  | nil => simp [run] at ok; subst t; rfl
  | cons a as ih =>
    rw [run] at ok
    split at ok
    · have ne : f ≠ a.outcome := by
        rintro rfl
        cases a with
        | mk l p q => cases l <;> simp [Action.outcome,protectedFact] at protectedRel
      rw [ih ok]
      simp [advance,ne,protectedRel]
    · contradiction

theorem protected_origin {c : Cut} {es : List Entry} {t : State} {as : List Action}
    (ok : run (known c es) as = some t) (f : Fact)
    (rel : protectedFact f.rel = true) (found : f ∈ t) :
    ∃ e ∈ es, visible c e = true ∧ e.voice = .«叙述» ∧ f ∈ e.facts := by
  obtain ⟨e,he,hv,hf,ha,_⟩ := origin c es f ((evidence_preserved f rel ok).mp found)
  refine ⟨e,he,hv,?_,hf⟩
  have onlyNarration : ∀ r, protectedFact r = true →
      ∀ v, admissible v r = true → v = .«叙述» := by
    intro r hr
    cases r <;> simp [protectedFact] at hr
    all_goals intro v; cases v <;> simp [admissible]
  exact onlyNarration _ rel _ ha

end Hlm.Text
