import Hlm.Corpus

namespace Hlm.Text

inductive Entity where
  | «黛玉» | «宝玉» | «香菱» | «宝钗» | «林如海» | «雨村» | «贾母» | «贾琏»
  | «紫鹃» | «雪雁» | «周瑞家的» | «凤姐» | «薛姨妈» | «湘云» | «李纨» | «探春»
  | «侍书» | «傻大姐» | «贾敏» | «贾府» | «邢夫人» | «王夫人» | «鹦哥» | «刘姥姥»
  | «秦可卿» | «昭儿» | «迎春» | «元春» | «潇湘馆» | «晴雯» | «袭人» | «妙玉»
  | «诗社» | «婆子» | «莺儿» | «尤二姐» | «王善保家的» | «王大夫» | «贾兰» | «贾政»
  | «王奶奶» | «贾蓉» | «林之孝家的» | «李嬷嬷» | «宝琴» | «琥珀» | «邢岫烟» | «藕官»
  | «老尼» | «柳湘莲» | «薛蟠» | «平儿» | «五儿» | «兴儿» | «赵堂官» | «贾芸» | «鸳鸯»
  deriving Repr, DecidableEq

inductive Topic where
  | «家庭» | «财产» | «诗文» | «病程» | «婚事» | «照料» | «居所» | «情感»
  | «神话» | «制度» | «环境»
  deriving Repr, DecidableEq

inductive Voice where
  | «叙述» | «言语» | «转述» | «心理» | «梦境» | «神话»
  deriving Repr, DecidableEq

inductive Relation where
  | «能诗» | «求教» | «应允» | «讲诗» | «呈稿» | «评稿» | «邀诗» | «联诗»
  | «接往» | «备行» | «有护送» | «启程» | «聘任» | «受薪» | «自有住所» | «取得遗产»
  | «病中» | «看护» | «在旁» | «助饮» | «饮品在手» | «愿饮» | «告急» | «守候»
  | «托付» | «持款» | «转交» | «预支获准» | «赠物送达» | «危急» | «求援» | «有求援经历»
  | «收讫» | «已故» | «婚礼» | «听闻» | «追问» | «父女» | «母女» | «师生»
  | «守丧» | «丧母» | «停课» | «病缓» | «外祖» | «谨慎» | «体弱» | «自述久病»
  | «陪往» | «告诫» | «让座» | «从俗» | «表亲» | «摔玉» | «相识» | «随侍»
  | «差遣» | «暂住内室» | «寄居» | «周济» | «传意» | «代接» | «询问» | «送物»
  | «辞行» | «探病» | «赴扬州» | «思念» | «报父丧» | «返府» | «携书» | «分赠»
  | «拒收» | «缺稿» | «允代笔» | «代拟» | «评优» | «玩笑» | «追逐» | «比拟»
  | «争执» | «入住» | «持书» | «求阅» | «许阅» | «交书» | «读毕» | «求见»
  | «拒门» | «落泪» | «葬花» | «吟咏» | «误解» | «求解» | «辩解» | «释疑»
  | «缓议» | «劝解» | «和解» | «维护» | «宽慰» | «受伤» | «托送» | «题帕»
  | «取号» | «入社» | «引曲» | «邀谈» | «请保密» | «劝读» | «出资» | «许资»
  | «食疗建议» | «自陈改观» | «自述依赖» | «拟赠» | «道谢» | «饮食» | «作诗» | «赏钱»
  | «会面» | «拜师» | «提供读本» | «求借» | «借得» | «离席» | «嘱改» | «再评»
  | «安慰» | «敬酒» | «理家» | «闻供» | «述供给» | «谈归» | «说明试探» | «倡议»
  | «催议» | «求物» | «给予» | «代办» | «自述好转» | «劝俭» | «自述作诗» | «题名»
  | «伤感» | «安置» | «聚诗» | «社停» | «倡社» | «主社» | «拟题» | «驳议»
  | «查房» | «搜检» | «分食» | «出句» | «留宿» | «失眠» | «改句» | «倾诉»
  | «咳嗽» | «见血» | «请医» | «诊视» | «取药» | «代请» | «拒预支» | «私助意向»
  | «解说» | «听琴» | «请安» | «旁听» | «减食» | «绝粒» | «嘱守» | «饮水»
  | «试问» | «劝歇» | «请访» | «辞访» | «议婚» | «谋瞒» | «拟试» | «求证意向»
  | «吐血» | «开方» | «交稿» | «索帕» | «交帕» | «撕帕未成» | «要火» | «生火»
  | «扶持» | «火盆在旁» | «焚帕» | «焚稿» | «抢救» | «求助» | «闻急» | «拒离»
  | «报丧» | «似欲饮» | «少量饮用» | «嘱归» | «同辰» | «追念» | «停灵» | «指定送灵»
  | «送灵» | «送葬» | «候诊» | «述随侍» | «气促» | «避嫌» | «认为未定» | «猜测婚配» | «视为知己» | «顾虑» | «评议» | «提议庆生»
  | «传话搬迁» | «增派人手» | «还书» | «自述读毕» | «问心得» | «举例» | «反对外传» | «述周转困难»
  | «述停琴» | «拒药» | «请扶» | «到访» | «交办» | «调人» | «拒调»
  | «整冠» | «剪香袋» | «召见» | «受赐» | «目睹发病» | «推辞» | «未辨来客» | «念及寄居»
  | «少食» | «敬重» | «奉茶» | «安抚» | «临时照料» | «辨认作者» | «忧妨课» | «缓社»
  | «来信» | «持帕» | «许诺守密» | «议事» | «婚配异议» | «属意» | «婚序» | «嘱瞒»
  | «闻禁令» | «禁传» | «见泣» | «泄露» | «服药» | «误信婚配» | «呼名» | «追述»
  | «不忿» | «拟名» | «戏谈» | «谈戏» | «迟眠» | «鞭打» | «排席» | «议园务»
  | «问案» | «述身世» | «猜婚» | «吞金» | «陪席» | «离府» | «借名» | «提及荐人»
  | «疑惑» | «离园» | «转报死讯» | «议查抄» | «追忆» | «被劫» | «叙旧» | «设想婚配»
  | «转述死因» | «闻走失» | «送达告知» | «来历存疑» | «说明旧物» | «允留»
  | «燕窝送达» | «提及燕窝» | «顾虑中断» | «述托长辈» | «食燕窝» | «燕窝在手» | «述公费» | «探访对象»
  | «吐血再发» | «疑虑消解» | «再获饮用» | «另寻供给» | «曾收燕窝» | «曾获助饮» | «饮食告急»
  | «重病照护» | «照护冲突» | «禁传后获知» | «供给有报» | «婚讯冲突»
  | «传称婚配» | «转报受阻» | «另求援助» | «乳母无策» | «嘱守应允» | «援助有阻»
  | «私助待交» | «接受食疗» | «病后初缓» | «有意减食»
  deriving Repr, DecidableEq

abbrev Person := Entity

def Entity.isPerson : Entity → Bool
  | .«贾府» | .«潇湘馆» | .«诗社» => false
  | _ => true

structure Fact where
  rel : Relation
  a : Person
  b : Person
  deriving Repr, DecidableEq

structure Entry where
  chapter : Nat
  line : Nat
  scene : Nat
  anchor : String
  topic : Topic
  voice : Voice
  finding : String
  facts : List Fact

structure Cut where
  chapter : Nat
  line : Option Nat
  deriving Repr, DecidableEq

def visible (c : Cut) (e : Entry) : Bool :=
  e.chapter < c.chapter || (e.chapter == c.chapter && c.line.all (e.line ≤ ·))

def persistent : Relation → Bool
  | .«父女» | .«母女» | .«外祖» | .«表亲» | .«丧母» | .«师生» | .«相识» | .«体弱»
  | .«禁传» | .«婚序» | .«主社» | .«讲诗» | .«报父丧» | .«婚礼» | .«同辰» | .«送葬» | .«能诗» | .«有求援经历» | .«已故» | .«受薪» | .«自有住所» | .«取得遗产» => true
  | _ => false

def admissible (v : Voice) (r : Relation) : Bool :=
  match v with
  | .«叙述» => true
  | .«言语» => match r with
    | .«传称婚配» | .«嘱守应允»
    | .«提及燕窝» | .«顾虑中断» | .«述托长辈»
    | .«自述久病» | .«告诫» | .«让座» | .«传意» | .«询问» | .«拒收» | .«拟名» | .«召见»
    | .«缺稿» | .«允代笔» | .«评优» | .«玩笑» | .«比拟» | .«争执» | .«试问» | .«求阅»
    | .«许阅» | .«推辞» | .«求见» | .«拒门» | .«吟咏» | .«求解» | .«追问» | .«辩解»
    | .«释疑» | .«缓议» | .«维护» | .«宽慰» | .«取号» | .«戏谈» | .«引曲» | .«邀谈»
    | .«请保密» | .«劝读» | .«谈戏» | .«许资» | .«食疗建议» | .«自陈改观» | .«顾虑» | .«自述依赖»
    | .«拟赠» | .«道谢» | .«求教» | .«应允» | .«拜师» | .«提供读本» | .«求借» | .«自述读毕»
    | .«问心得» | .«举例» | .«反对外传» | .«嘱改» | .«再评» | .«议园务» | .«闻供» | .«述供给»
    | .«谈归» | .«说明试探» | .«倡议» | .«催议» | .«自述好转» | .«劝俭» | .«自述作诗» | .«述身世»
    | .«猜婚» | .«倡社» | .«拟题» | .«驳议» | .«述周转困难» | .«分食» | .«邀诗» | .«出句»
    | .«改句» | .«倾诉» | .«请医» | .«代请» | .«拒预支» | .«私助意向» | .«托付» | .«评议»
    | .«提议庆生» | .«解说» | .«述停琴» | .«许诺守密» | .«嘱守» | .«婚配异议» | .«属意» | .«婚序»
    | .«嘱瞒» | .«闻禁令» | .«禁传» | .«提及荐人» | .«议婚» | .«谋瞒» | .«拟试» | .«泄露»
    | .«求证意向» | .«述随侍» | .«请扶» | .«索帕» | .«要火» | .«交办» | .«调人» | .«拒离»
    | .«拒调» | .«报丧» | .«嘱归» | .«呼名» | .«追念» | .«议查抄» | .«指定送灵» | .«叙旧»
    | .«愿饮» | .«听闻» | .«送达告知» | .«说明旧物» | .«允留» => true
    | _ => false
  | .«转述» => match r with
    | .«述公费» | .«报父丧» | .«传话搬迁» | .«转报死讯» | .«转述死因» | .«闻走失» => true
    | _ => false
  | .«心理» => match r with
    | .«不忿» | .«念及寄居» | .«视为知己» | .«认为未定» | .«猜测婚配» | .«避嫌» | .«误信婚配» | .«疑惑»
    | .«追忆» | .«设想婚配» => true
    | _ => false
  | .«梦境» | .«神话» => false

def currentScene (c : Cut) (seen : List Entry) : Nat :=
  match seen.getLast? with
  | some e => if e.chapter == c.chapter then e.scene else 0
  | none => 0

def known (c : Cut) (es : List Entry) : List Fact :=
  let seen := es.filter (visible c)
  let scene := currentScene c seen
  (seen.flatMap fun e =>
    e.facts.filter fun f => admissible e.voice f.rel && (e.scene == scene || persistent f.rel)).eraseDups

theorem future_irrelevant (c : Cut) (past later : List Entry)
    (future : ∀ e ∈ later, visible c e = false) :
    known c (past ++ later) = known c past := by
  have empty : later.filter (visible c) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e h
    obtain ⟨mem, ok⟩ := List.mem_filter.mp h
    simp [future e mem] at ok
  simp [known,List.filter_append,empty]

theorem origin (c : Cut) (es : List Entry) (f : Fact) (h : f ∈ known c es) :
    ∃ e ∈ es, visible c e = true ∧ f ∈ e.facts ∧ admissible e.voice f.rel = true ∧
      (e.scene = currentScene c (es.filter (visible c)) ∨ persistent f.rel = true) := by
  simp only [known,List.mem_eraseDups,List.mem_flatMap,List.mem_filter,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨e,⟨he,hv⟩,hf,ha,hp⟩ := h
  exact ⟨e,he,hv,hf,ha,hp⟩

inductive EvidenceLevel where
  | «直接叙述» | «言语行为» | «人物转述» | «内心活动» | «梦中所见» | «神话叙事»
  deriving Repr, DecidableEq

def evidenceLevel : Voice → EvidenceLevel
  | .«叙述» => .«直接叙述»
  | .«言语» => .«言语行为»
  | .«转述» => .«人物转述»
  | .«心理» => .«内心活动»
  | .«梦境» => .«梦中所见»
  | .«神话» => .«神话叙事»

inductive Grade where
  | «明载» | «转闻» | «意象»
  deriving Repr, DecidableEq

def grade : Voice → Grade
  | .«叙述» | .«言语» | .«心理» => .«明载»
  | .«转述» => .«转闻»
  | .«梦境» | .«神话» => .«意象»

def verify (chapters : Array Story.Corpus.Chapter) (es : List Entry) : Except String Unit := do
  let mut last := 0
  for e in es do
    unless e.chapter > 0 && e.line > last && e.scene > 0 && e.scene ≤ e.line && !e.anchor.isEmpty do throw s!"无效引文 {e.line}"
    let some ch := chapters[e.chapter-1]? | throw s!"无效回目 {e.chapter}"
    let some text := ch.lines[e.line-ch.first]? | throw s!"行号越界 {e.line}"
    unless e.line ≥ ch.first && text.contains e.anchor do throw s!"引文不符 {e.chapter} 回 {e.line} 行"
    unless e.facts.all (fun f => admissible e.voice f.rel) do throw s!"材料越过事实边界 {e.line}"
    last := e.line

end Hlm.Text
