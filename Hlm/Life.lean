import Hlm.Inference
import Hlm.Passages

namespace Hlm.Text

inductive Aspect where
  | «受赠» | «母系» | «父系» | «行居» | «病势» | «症状» | «进食» | «用药» | «照护» | «诗社» | «授业»
  | «宝黛交往» | «钗黛交往» | «婚讯» | «归乡说法» | «家庭决策» | «钱款» | «作品» | «身后»
  deriving Repr, DecidableEq

def aspect (f : Fact) : Option Aspect :=
  let a := f.a
  let b := f.b
  match f.rel with
  | .«赠物送达» => if b == .«黛玉» then some .«受赠» else none
  | .«推辞» | .«来历存疑» | .«允留» | .«收讫» | .«拒收» => if a == .«黛玉» then some .«受赠» else none
  | .«母女» | .«丧母» => some .«母系»
  | .«父女» | .«报父丧» => some .«父系»
  | .«暂住内室» | .«寄居» | .«启程» | .«赴扬州» | .«返府» | .«入住» => some .«行居»
  | .«病中» | .«病缓» | .«危急» | .«已故» => if a == .«黛玉» then some .«病势» else none
  | .«迟眠» | .«咳嗽» | .«见血» | .«吐血» | .«气促» | .«失眠» | .«撕帕未成» => some .«症状»
  | .«少食» | .«减食» | .«饮食» | .«绝粒» | .«饮水» | .«少量饮用» => some .«进食»
  | .«服药» | .«自述久病» | .«取药» | .«拒药» | .«开方» => some .«用药»
  | .«看护» | .«守候» | .«助饮» | .«求援» | .«诊视» | .«扶持» | .«拒离» | .«到访» =>
      if b == .«黛玉» then some .«照护» else none
  | .«缓社» | .«入社» | .«主社» | .«社停» => if a == .«黛玉» then some .«诗社» else none
  | .«应允» | .«拜师» | .«讲诗» | .«评稿» | .«嘱改» | .«再评» | .«问心得» =>
      if a == .«香菱» || b == .«香菱» then some .«授业» else none
  | .«呼名» | .«持帕» | .«敬重» | .«争执» | .«误解» | .«释疑» | .«和解» | .«视为知己» | .«宽慰» | .«摔玉» =>
      if a == .«宝玉» || b == .«宝玉» then some .«宝黛交往» else none
  | .«不忿» | .«劝读» | .«自陈改观» | .«拟赠» | .«道谢» | .«来信» =>
      if a == .«宝钗» || b == .«宝钗» then some .«钗黛交往» else none
  | .«旁听» | .«认为未定» | .«猜测婚配» | .«避嫌» | .«听闻» | .«求证意向» => some .«婚讯»
  | .«谈归» | .«说明试探» | .«嘱归» => some .«归乡说法»
  | .«婚配异议» | .«属意» | .«婚序» | .«嘱瞒» | .«禁传» | .«缓议» | .«倡议» | .«议婚» | .«谋瞒» | .«婚礼» | .«同辰» => some .«家庭决策»
  | .«受赐» | .«自述依赖» | .«赏钱» | .«代请» | .«拒预支» | .«私助意向» | .«托付» | .«持款» | .«转交» => some .«钱款»
  | .«题帕» | .«代拟» | .«作诗» | .«联诗» | .«焚帕» | .«焚稿» => if a == .«黛玉» then some .«作品» else none
  | .«停灵» | .«指定送灵» | .«送灵» | .«送葬» => some .«身后»
  | _ => none

structure Observation where
  field : Aspect
  origin : Option (Nat × Voice)
  fact : Fact
  deriving Repr, DecidableEq

abbrev Profile := List Observation

def update (s : Profile) (src : Option (Nat × Voice)) (f : Fact) : Profile :=
  match aspect f with
  | none => s
  | some key =>
    if key == .«病势» && s.any (·.fact.rel == .«已故») then s
    else ⟨key,src,f⟩ :: s.filter (·.field != key)

def observe (p : Profile) (e : Entry) : Profile :=
  e.facts.foldl (fun s f =>
    if admissible e.voice f.rel then update s (some (e.line,e.voice)) f else s) p

def profile (c : Cut) (es : List Entry) : Profile :=
  (es.filter (visible c)).foldl observe []

def lookup (p : Profile) (key : Aspect) : Option Relation :=
  (p.find? (·.field == key)).map (·.fact.rel)

structure World where
  active : State
  history : Profile

def world (c : Cut) (es : List Entry) : World := ⟨known c es, profile c es⟩

def step (w : World) (a : Action) : Option World :=
  if enabled w.active a then some ⟨advance w.active a,update w.history none a.outcome⟩
  else none

def project (w : World) : List Action → Option World
  | [] => some w
  | a :: rest => step w a >>= fun next => project next rest

theorem project_run (w : World) (as : List Action) :
    (project w as).map World.active = run w.active as := by
  induction as generalizing w with
  | nil => rfl
  | cons a rest ih =>
    by_cases ok : enabled w.active a = true
    · simp [project,step,run,ok,ih]
    · simp [project,step,run,ok]

theorem profile_future_irrelevant (c : Cut) (past later : List Entry)
    (future : ∀ e ∈ later, visible c e = false) :
    profile c (past ++ later) = profile c past := by
  have empty : later.filter (visible c) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e h
    obtain ⟨mem, ok⟩ := List.mem_filter.mp h
    simp [future e mem] at ok
  simp [profile,List.filter_append,empty]

end Hlm.Text
