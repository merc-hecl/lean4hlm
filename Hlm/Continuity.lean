import Hlm.Life

namespace Hlm.Text.Continuity

structure Record where
  fact : Fact
  line : Nat
  source : List Nat
  via : Option String
  deriving Repr, DecidableEq

structure Ledger where
  scene : Nat
  live : List Record
  past : List Record
  deriving Repr, DecidableEq

def empty : Ledger := ⟨0,[],[]⟩

def retained : Relation → Bool
  | .«病中» | .«病缓» | .«绝粒» | .«减食» | .«拒药» | .«危急» | .«吐血» | .«吐血再发»
  | .«饮食告急» | .«再获饮用» | .«求援» | .«重病照护» | .«曾获助饮» | .«述随侍»
  | .«食疗建议» | .«自陈改观» | .«自述依赖» | .«拟赠» | .«曾收燕窝» | .«提及燕窝»
  | .«转报受阻» | .«援助有阻» | .«接受食疗» | .«病后初缓» | .«述供给» | .«供给有报» | .«另寻供给» | .«拒预支» | .«述公费» | .«转交»
  | .«视为知己» | .«猜测婚配» | .«听闻» | .«禁传后获知» | .«婚讯冲突» | .«求证意向»
  | .«拒调» | .«辞访» | .«缓社» => true
  | r => persistent r

def heldOut : Relation → Bool
  | .«求援» | .«有求援经历» | .«助饮» | .«避嫌» | .«辞访» | .«听闻» | .«求证意向»
  | .«拒调» | .«拒离» | .«禁传» | .«拟赠» | .«转交» | .«讲诗» | .«评稿» | .«缓社»
  | .«危急» | .«收讫» | .«追问» => true
  | _ => false

def cancels (new old : Fact) : Bool :=
  match new.rel with
  | .«已故» => (old.a == new.a || old.b == new.a) && !persistent old.rel
  | .«病缓» =>
    (new.a == old.a && [.«病中»,.«绝粒»,.«减食»,.«拒药»,.«危急»,.«吐血»,.«吐血再发»,.«饮食告急»,.«再获饮用»].contains old.rel) ||
    (new.a == old.b && [.«求援»,.«重病照护»,.«转报受阻»,.«援助有阻»].contains old.rel)
  | .«病中» | .«吐血» | .«绝粒» => new.a == old.a && [.«病缓»,.«病后初缓»].contains old.rel
  | .«看护» => old.a == new.a && old.rel == .«嘱守»
  | .«转交» => old.a == new.a && old.b == new.b && [.«私助待交»,.«持款»].contains old.rel
  | .«助饮» => old.a == new.a && old.b == new.b && old.rel == .«饮品在手»
  | .«服药» => new.a == old.a && old.rel == .«拒药»
  | .«再获饮用» => new.a == old.a && old.rel == .«绝粒»
  | .«离府» => old.a == new.a && [.«重病照护»,.«看护»,.«述随侍»].contains old.rel
  | .«婚讯冲突» => new.a == old.a && old.rel == .«猜测婚配»
  | .«供给有报» => new.b == old.b && old.rel == .«另寻供给»
  | _ => false

def remember (w : Ledger) (r : Record) : Ledger :=
  let live := w.live.filter fun x => x.fact != r.fact && !cancels r.fact x.fact
  { w with live := r :: live, past := r :: w.past }

def enter (w : Ledger) (scene : Nat) : Ledger :=
  if scene == w.scene then w else
    { w with scene, live := w.live.filter fun x => retained x.fact.rel }

def atRel (w : Ledger) (r : Relation) : List Record :=
  w.live.filter fun x => x.fact.rel == r

def has (w : Ledger) (f : Fact) : Bool := w.live.any (·.fact == f)

structure Proposal where
  rule : String ⊕ Action
  needs : List Fact
  result : Fact

def existing (a : Action) : Proposal :=
  ⟨.inr a,a.trigger :: a.conditions,a.outcome⟩

def infer (w : Ledger) (line : Nat) (p : Proposal) : Ledger := Id.run do
  let f := p.result
  if has w f || has w ⟨.«已故»,f.a,f.a⟩ || has w ⟨.«已故»,f.b,f.b⟩ then return w
  if protectedFact f.rel || p.needs.isEmpty then return w
  let some refs := p.needs.mapM (fun need => w.live.find? (·.fact == need)) | return w
  unless refs.any (·.line == line) do return w
  let sources := (refs.flatMap Record.source).eraseDups.mergeSort (· ≤ ·)
  let via ← match p.rule with
    | .inl title => pure title
    | .inr action =>
      unless enabled (w.live.map Record.fact) action do return w
      pure ((reprStr action.law).splitOn "." |>.getLastD "")
  return remember w ⟨f,line,sources,some via⟩

def proposals (w : Ledger) (f : Fact) : List Proposal :=
  let a := f.a
  let b := f.b
  match f.rel with
  | .«食疗建议» => (atRel w .«顾虑»).map fun c =>
    ⟨.inl "私下相助",[f,⟨.«自陈改观»,b,a⟩,⟨.«顾虑»,b,c.fact.b⟩,⟨.«自述依赖»,b,c.fact.b⟩],⟨.«拟赠»,a,b⟩⟩
  | .«燕窝送达» =>
    [⟨.inl "食疗赠物到达",[f,⟨.«赠物送达»,a,b⟩,⟨.«拟赠»,a,b⟩],⟨.«收讫»,b,a⟩⟩,
     ⟨.inl "一次收存",[f,⟨.«收讫»,b,a⟩],⟨.«曾收燕窝»,b,a⟩⟩]
  | .«顾虑中断» => (atRel w .«曾收燕窝»).map fun g =>
    ⟨.inl "供给中断顾虑",[f,⟨.«提及燕窝»,a,b⟩,⟨.«曾收燕窝»,b,g.fact.b⟩,⟨.«食疗建议»,g.fact.b,b⟩],⟨.«另寻供给»,a,b⟩⟩
  | .«述供给» => (atRel w .«闻供»).map fun h =>
    ⟨.inl "供给说法相合",[f,⟨.«闻供»,h.fact.a,b⟩],⟨.«供给有报»,a,b⟩⟩
  | .«食燕窝» => (atRel w .«供给有报»).map fun g =>
    ⟨.inl "供给报告后见食用",[f,⟨.«供给有报»,g.fact.a,a⟩],⟨.«接受食疗»,a,a⟩⟩
  | .«托付» => [⟨.inl "受托且持款",[f,⟨.«持款»,a,b⟩],⟨.«私助待交»,a,b⟩⟩,existing ⟨.remit,a,b⟩]
  | .«求教» => [existing ⟨.teach,b,a⟩]
  | .«呈稿» => [existing ⟨.review,b,a⟩]
  | .«忧妨课» => [existing ⟨.pauseClub,a,b⟩]
  | .«绝粒» => [⟨.inl "进食持续减少",[f,⟨.«减食»,a,a⟩,⟨.«有意减食»,a,a⟩],⟨.«饮食告急»,a,a⟩⟩]
  | .«饮食告急» => [⟨.inl "病中绝粒",[f,⟨.«病中»,a,a⟩],⟨.«危急»,a,a⟩⟩]
  | .«吐血再发» => [⟨.inl "服药期间再次吐血",[f,⟨.«病中»,a,a⟩,⟨.«服药»,a,a⟩],⟨.«危急»,a,a⟩⟩]
  | .«嘱守» => (atRel w .«看护»).map fun h =>
    let patient := h.fact.b
    ⟨.inl "交代代守后求援",[f,⟨.«看护»,a,patient⟩,⟨.«在旁»,a,patient⟩,⟨.«危急»,patient,patient⟩,⟨.«嘱守应允»,b,a⟩],⟨.«求援»,a,patient⟩⟩
  | .«看护» =>
    [⟨.inl "病危时在旁照护",[f,⟨.«在旁»,a,b⟩,⟨.«危急»,b,b⟩],⟨.«重病照护»,a,b⟩⟩,
     existing ⟨.summon,a,b⟩]
  | .«求援» => [⟨.inl "求援经历",[f],⟨.«有求援经历»,a,b⟩⟩]
  | .«转报受阻» => (atRel w .«求援»).map fun x =>
    ⟨.inl "求援后转报不畅",[f,⟨.«求援»,x.fact.a,b⟩],⟨.«援助有阻»,x.fact.a,b⟩⟩
  | .«乳母无策» => (atRel w .«援助有阻»).map fun x =>
    ⟨.inl "原有两处援助受限",[f,⟨.«求助»,b,a⟩,⟨.«援助有阻»,b,x.fact.b⟩],⟨.«另求援助»,b,x.fact.b⟩⟩
  | .«疑虑消解» =>
    [⟨.inl "疑团消解且已有饮水条件",[f,⟨.«饮食告急»,a,a⟩,⟨.«再获饮用»,a,a⟩],⟨.«病后初缓»,a,a⟩⟩]
  | .«饮品在手» => [existing ⟨.serve,a,b⟩,existing ⟨.assist,a,b⟩]
  | .«助饮» =>
    [⟨.inl "应允后助饮",[f,⟨.«愿饮»,b,a⟩,⟨.«绝粒»,b,b⟩],⟨.«再获饮用»,b,b⟩⟩,
     ⟨.inl "燕窝汤助饮",[f,⟨.«燕窝在手»,a,b⟩],⟨.«曾获助饮»,b,a⟩⟩]
  | .«调人» => (atRel w .«重病照护»).map fun h =>
    let patient := h.fact.b
    ⟨.inl "调人与照护冲突",[f,⟨.«重病照护»,b,patient⟩,⟨.«危急»,patient,patient⟩,⟨.«述随侍»,patient,b⟩],
      ⟨.«照护冲突»,b,patient⟩⟩
  | .«照护冲突» => [⟨.inl "继续照护",[f],⟨.«拒离»,a,b⟩⟩]
  | .«拒离» => (atRel w .«调人»).map fun h =>
    ⟨.inl "拒绝调遣",[f,⟨.«调人»,h.fact.a,a⟩],⟨.«拒调»,a,h.fact.a⟩⟩
  | .«请访» => (atRel w .«探访对象»).map fun q =>
    ⟨.inl "预期婚配而避嫌",[f,⟨.«探访对象»,a,q.fact.b⟩,⟨.«猜测婚配»,b,q.fact.b⟩],⟨.«避嫌»,b,a⟩⟩
  | .«避嫌» => [existing ⟨.decline,a,b⟩]
  | .«闻禁令» => [existing ⟨.restrict,a,b⟩]
  | .«泄露» => [existing ⟨.hear,b,a⟩]
  | .«听闻» =>
    let leaks := (atRel w .«禁传»).map fun ban =>
      Proposal.mk (.inl "禁传后仍知情") [f,⟨.«禁传»,ban.fact.a,a⟩] ⟨.«禁传后获知»,a,b⟩
    let conflicts := (atRel w .«传称婚配»).filterMap fun news =>
      let partner := news.fact.a
      if news.fact.b == a then none else
        some (Proposal.mk (.inl "婚讯与原有预期相冲突") [f,news.fact,⟨.«猜测婚配»,a,partner⟩] ⟨.«婚讯冲突»,a,partner⟩)
    existing ⟨.clarify,a,b⟩ :: (leaks ++ conflicts)
  | .«婚讯冲突» => (atRel w .«追问»).map fun question =>
    ⟨.inl "向知己求证",[f,⟨.«视为知己»,a,b⟩,⟨.«追问»,a,question.fact.b⟩],⟨.«求证意向»,a,b⟩⟩
  | _ => []

def order : List Relation :=
  [.«食疗建议»,.«燕窝送达»,.«顾虑中断»,.«述供给»,.«食燕窝»,.«托付»,.«求教»,.«呈稿»,.«忧妨课»,
   .«绝粒»,.«饮食告急»,.«吐血再发»,.«嘱守»,.«看护»,.«求援»,.«转报受阻»,.«乳母无策»,.«饮品在手»,.«助饮»,.«疑虑消解»,
   .«调人»,.«照护冲突»,.«拒离»,.«请访»,.«避嫌»,.«闻禁令»,.«泄露»,.«听闻»,.«婚讯冲突»]

structure Selection where
  excluded : List Nat
  decline : List (Nat × Fact)
  deriving Repr, DecidableEq

def full : Selection := ⟨[],[]⟩

def fire (cfg : Selection) (line : Nat) (w : Ledger) (p : Proposal) : Ledger :=
  if cfg.decline.contains (line,p.result) then w else infer w line p

def accept (w : Ledger) (e : Entry) (f : Fact) : Ledger := Id.run do
  if heldOut f.rel || !admissible e.voice f.rel then return w
  let mut next := w
  if f.rel == .«吐血» then
    if let some prev := w.live.find? (·.fact == f) then
      next := remember next ⟨⟨.«吐血再发»,f.a,f.b⟩,e.line,prev.source ++ [e.line],some "再次出现"⟩
  return remember next ⟨f,e.line,[e.line],none⟩

def signals (cfg : Selection) (w : Ledger) (e : Entry) : Ledger :=
  let base := enter w e.scene
  if cfg.excluded.contains e.line then base else
    e.facts.foldl (fun acc f => accept acc e f) base

def batch (w : Ledger) (line : Nat) (rel : Relation) : List Proposal :=
  (atRel w rel).flatMap fun row =>
    if rel == .«转报受阻» && row.line != line then [] else proposals w row.fact

def advanceAll (cfg : Selection) (line : Nat) (w : Ledger) (rel : Relation) : Ledger :=
  let options := batch w line rel
  options.foldl (fire cfg line) w

def ingest (cfg : Selection) (w : Ledger) (e : Entry) : Ledger :=
  let next := signals cfg w e
  if next.past.head?.any (·.line == e.line) then order.foldl (advanceAll cfg e.line) next
  else next

def replay (cfg : Selection) (w : Ledger) (es : List Entry) :=
  es.foldl (ingest cfg) w

def through (cfg : Selection) (c : Cut) (es : List Entry) :=
  replay cfg empty (es.filter (visible c))

def deductions (w : Ledger) : List Record :=
  w.past.reverse.filter (·.via.isSome)

def differs (baseline alternative : Ledger) : List Record :=
  let other := deductions alternative
  (deductions baseline).filter fun r => !other.any (fun a => a.line == r.line && a.fact == r.fact)

def choices : List Relation :=
  [.«拟赠»,.«收讫»,.«讲诗»,.«评稿»,.«缓社»,.«助饮»,.«求援»,.«转交»,.«禁传»,.«辞访»,.«追问»,.«拒离»]

structure Path where
  state : Ledger
  skipped : List (Nat × Fact)

def extend (vary : List Relation) (line : Nat) (path : Path) (rel : Relation) : List Path :=
  let options := batch path.state line rel
  options.foldl (fun ps p => ps.flatMap fun branch =>
    let w := infer branch.state line p
    let taken := { branch with state := w }
    if vary.contains p.result.rel && !has branch.state p.result && has w p.result then
      [taken,{ branch with skipped := (line,p.result) :: branch.skipped }]
    else [taken]) [path]

def branch (vary : List Relation) (path : Path) (e : Entry) : List Path :=
  let next := { path with state := signals full path.state e }
  if next.state.past.head?.any (·.line == e.line) then
    order.foldl (fun ps r => ps.flatMap (fun p => extend vary e.line p r)) [next]
  else [next]

def variants (vary : List Relation) (es : List Entry) : List Path :=
  es.foldl (fun ps e => ps.flatMap fun p => branch vary p e) [⟨empty,[]⟩]

def laterWitness (es : List Entry) (r : Record) : Option Nat :=
  let scene := (es.find? (·.line == r.line)).map Entry.scene
  (es.find? fun e =>
    some e.scene == scene && r.line < e.line && e.facts.contains r.fact).map Entry.line

theorem continuous (cfg : Selection) (w : Ledger) (xs ys : List Entry) :
    replay cfg w (xs ++ ys) = replay cfg (replay cfg w xs) ys := by
  simp [replay]

theorem independent_suffix (cfg : Selection) (c : Cut) (xs ys : List Entry)
    (h : ∀ e ∈ ys, visible c e = false) :
    through cfg c (xs ++ ys) = through cfg c xs := by
  have nil : ys.filter (visible c) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨hm,hv⟩ := List.mem_filter.mp he
    simp [h e hm] at hv
  simp [through,List.filter_append,nil]

theorem observation_blind (w : Ledger) (e : Entry) (f : Fact)
    (h : heldOut f.rel = true) : accept w e f = w := by
  simp [accept,h]

theorem no_invented_outcome (w : Ledger) (n : Nat) (p : Proposal)
    (h : protectedFact p.result.rel = true) : infer w n p = w := by
  simp [infer,h]
  <;> split <;> rfl

def mask (e : Entry) : Entry :=
  { e with facts := e.facts.filter (!heldOut ·.rel) }

theorem signals_masked (cfg : Selection) (w : Ledger) (e : Entry) :
    signals cfg w (mask e) = signals cfg w e := by
  have fold (fs : List Fact) (start : Ledger) :
      (fs.filter (!heldOut ·.rel)).foldl (fun acc f => accept acc e f) start =
      fs.foldl (fun acc f => accept acc e f) start := by
    induction fs generalizing start with
    | nil => rfl
    | cons f fs ih =>
      cases h : heldOut f.rel with
      | true => simp [h,observation_blind _ _ _ h,ih]
      | false => simp [h,ih]
  change (if cfg.excluded.contains e.line then enter w e.scene else
    (e.facts.filter (!heldOut ·.rel)).foldl (fun acc f => accept acc e f) (enter w e.scene)) = _
  rw [fold]
  rfl

theorem mask_invariant (cfg : Selection) (w : Ledger) (es : List Entry) :
    replay cfg w (es.map mask) = replay cfg w es := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    have eq : ingest cfg w (mask e) = ingest cfg w e := by
      simp only [ingest,signals_masked]
      rfl
    simp only [List.map_cons,replay,List.foldl_cons,eq]
    apply ih

end Hlm.Text.Continuity
