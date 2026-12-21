import Hlm.Economy

namespace Hlm.Story

inductive Person where
  | daiyu
  | baoyu
  | baochai
  | grandmother
  | ladyWang
  | zheng
  | feng
  | auntXue
  | zijuan
  | xiangyun
  | ruhai
  | minJia
  | tanchun
  | yingchun
  | xichun
  | yuanchun
  | xiren
  | qingwen
  | ping
  | liwan
  | xiangling
  | yucun
  | shiyin
  | liu
  | lian
  | zhen
  | rui
  | qin
  | zhong
  | jinchuan
  | pan
  | yuanyang
  | miaoyu
  | jing
  | secondYou
  | thirdYou
  | liuLang
  | jingui
  | qiao
  | huan
  | zhao
  | lan
  | xueyan
  | shishu
  | maid
  | jiaYun
  | xiaohong
  | weng
  | xing
  | baoqin
  | ouguan
  | ying
  | wu
  | jiao
  | jiaShe
  | beijing
  | jiang
  | ling
  | yuchuan
  | zhenYu
  | zhenYing
  | banchun
  | baoChan
  deriving DecidableEq, Repr

def Person.name : Person → String
  | .daiyu => "林黛玉"
  | .baoyu => "贾宝玉"
  | .baochai => "薛宝钗"
  | .grandmother => "贾母"
  | .ladyWang => "王夫人"
  | .zheng => "贾政"
  | .feng => "王熙凤"
  | .auntXue => "薛姨妈"
  | .zijuan => "紫鹃"
  | .xiangyun => "史湘云"
  | .ruhai => "林如海"
  | .minJia => "贾敏"
  | .tanchun => "探春"
  | .yingchun => "迎春"
  | .xichun => "惜春"
  | .yuanchun => "元春"
  | .xiren => "袭人"
  | .qingwen => "晴雯"
  | .ping => "平儿"
  | .liwan => "李纨"
  | .xiangling => "香菱"
  | .yucun => "贾雨村"
  | .shiyin => "甄士隐"
  | .liu => "刘姥姥"
  | .lian => "贾琏"
  | .zhen => "贾珍"
  | .rui => "贾瑞"
  | .qin => "秦可卿"
  | .zhong => "秦钟"
  | .jinchuan => "金钏"
  | .pan => "薛蟠"
  | .yuanyang => "鸳鸯"
  | .miaoyu => "妙玉"
  | .jing => "贾敬"
  | .secondYou => "尤二姐"
  | .thirdYou => "尤三姐"
  | .liuLang => "柳湘莲"
  | .jingui => "夏金桂"
  | .qiao => "巧姐"
  | .huan => "贾环"
  | .zhao => "赵姨娘"
  | .lan => "贾兰"
  | .xueyan => "雪雁"
  | .shishu => "侍书"
  | .maid => "傻大姐"
  | .jiaYun => "贾芸"
  | .xiaohong => "小红"
  | .weng => "薛蝌"
  | .xing => "邢岫烟"
  | .baoqin => "薛宝琴"
  | .ouguan => "藕官"
  | .ying => "莺儿"
  | .wu => "五儿"
  | .jiao => "焦大"
  | .jiaShe => "贾赦"
  | .beijing => "北静王"
  | .jiang => "蒋玉菡"
  | .ling => "龄官"
  | .yuchuan => "玉钏"
  | .zhenYu => "甄宝玉"
  | .zhenYing => "甄应嘉"
  | .banchun => "板儿"
  | .baoChan => "宝蟾"

def cast : List Person := [
  .daiyu, .baoyu, .baochai, .grandmother, .ladyWang, .zheng, .feng,
  .auntXue, .zijuan, .xiangyun, .ruhai, .minJia, .tanchun, .yingchun,
  .xichun, .yuanchun, .xiren, .qingwen, .ping, .liwan, .xiangling,
  .yucun, .shiyin, .liu, .lian, .zhen, .rui, .qin,
  .zhong, .jinchuan, .pan, .yuanyang, .miaoyu, .jing, .secondYou,
  .thirdYou, .liuLang, .jingui, .qiao, .huan, .zhao, .lan,
  .xueyan, .shishu, .maid, .jiaYun, .xiaohong, .weng, .xing,
  .baoqin, .ouguan, .ying, .wu, .jiao, .jiaShe, .beijing,
  .jiang, .ling, .yuchuan, .zhenYu, .zhenYing, .banchun, .baoChan]

inductive Home where
  | family | mansion | garden | own | away | cloister
  deriving DecidableEq, Repr

inductive MatchPlan where
  | open | lin | xue | elsewhere
  deriving DecidableEq, Repr

structure Mind where
  belief : MatchPlan
  confirmed : Bool
  distress : Nat
  tears : Nat
  appetite : Bool
  deriving DecidableEq, Repr

structure Resident where
  home : Home
  account : Economy.Account
  vitality : Nat
  illness : Nat
  care : Nat
  skill : Nat
  working : Bool
  mind : Mind
  deriving DecidableEq, Repr

structure Household where
  cash : Nat
  debt : Nat
  inflow : Nat
  overhead : Nat
  supply : Bool
  seized : Bool
  deriving DecidableEq, Repr

structure Courtship where
  suggested : Bool
  proposed : Bool
  decision : MatchPlan
  married : Bool
  deriving DecidableEq, Repr

structure World where
  period : Nat
  person : Person → Resident
  trust : Person → Person → Nat
  family : Household
  matchPlan : Courtship
  estate : Nat
  released : Bool
  promise : Bool
  donated : Bool
  sourceKnown : Bool
  hasJade : Bool
  vow : Bool
  society : Bool
  manager : Person

structure Rules where
  vitalityCap : Nat
  basic : Nat
  rent : Nat
  treatment : Nat
  wage : Nat
  relief : Nat
  shock : Nat
  tearLimit : Option Nat
  deriving Repr, DecidableEq

structure Setting where
  rules : Rules
  household : Household
  pocket : Nat
  estate : Nat
  donorStock : Nat

def standard : Setting :=
  ⟨⟨8, 1, 1, 1, 3, 2, 4, none⟩, ⟨74, 0, 6, 4, false, false⟩, 6, 6, 1⟩

def initial (s : Setting) : World :=
  let person := fun p =>
    let gifts := if p == Person.baochai then s.donorStock else 0
    let home := if [Person.grandmother, .ladyWang, .zheng, .baoyu, .feng, .zijuan].contains p
      then Home.mansion else Home.family
    Resident.mk home ⟨s.pocket, gifts, 0⟩ s.rules.vitalityCap
      (if p == .daiyu then 1 else 0) 0 0 false ⟨.open, false, 0, 0, true⟩
  ⟨0, person, fun _ _ => 0, s.household, ⟨false, false, .open, false⟩,
    s.estate, false, false, false, false, true, false, false, .feng⟩

def World.put (w : World) (p : Person) (v : Resident) : World :=
  {w with person := fun q => if q = p then v else w.person q}

def World.alive (w : World) (p : Person) : Bool := (w.person p).vitality > 0

def Home.localResident (h : Home) : Bool := h == .mansion || h == .garden

def World.authority (w : World) : Person :=
  if w.alive .grandmother then .grandmother else .ladyWang

def Household.balance (h : Household) (income expense : Nat) : Household :=
  let funds := h.cash + income
  let owed := h.debt + expense
  {h with cash := funds - owed, debt := owed - funds}

def Rules.cost (r : Rules) (p : Resident) : Nat :=
  r.basic + (if p.home == .own then r.rent else 0) + (if p.illness > 0 then r.treatment else 0)

def Rules.income (r : Rules) (p : Resident) : Nat := if p.working then r.wage else 0

def independent (r : Rules) (w : World) (who : Person) : Bool :=
  let p := w.person who
  w.alive who && p.home == .own && p.working && p.mind.appetite &&
    r.income p ≥ r.basic + r.rent + r.treatment

def updateHealth (r : Rules) (p : Resident) (missed bound : Bool) : Resident :=
  if p.vitality = 0 then p else
  let hungry := missed || !p.mind.appetite
  let burden := p.illness + p.mind.distress / 2 + (if hungry then 2 else 0)
  let strength := min r.vitalityCap (p.vitality + r.relief + p.care - burden)
  let terminal := bound && r.tearLimit.any (fun n => p.mind.tears ≥ n)
  let illness := if hungry then min 4 (p.illness + 1) else p.illness - p.care
  {p with vitality := if terminal then 0 else strength, illness, care := 0
          mind := {p.mind with distress := p.mind.distress - 1}}

def allocate (r : Rules) (h : Household) (p : Resident) : Economy.Action :=
  if p.account.gifts > 0 then .gift
  else if h.supply && p.home.localResident && h.debt == 0 && h.cash ≥ r.cost p
    then .provision else .pay

def support (r : Rules) (w : World) (who : Person) : World :=
  let p := w.person who
  if !w.alive who || !(p.home.localResident || p.home == .own) then w else
  let action := allocate r w.family p
  let terms : Economy.Rules := ⟨r.income p, r.cost p, w.family.supply⟩
  let account := Economy.post terms p.account action
  let h := if action == .provision then {w.family with cash := w.family.cash - terms.cost} else w.family
  let result := updateHealth r {p with account} (account.gap > p.account.gap) (w.vow && who == .daiyu)
  {(w.put who result) with family := h}

def advance (r : Rules) (w : World) (priority : Bool) : World :=
  let h := w.family.balance w.family.inflow w.family.overhead
  let start := {w with period := w.period + 1, family := h}
  let order : List Person := if priority then [.daiyu, .baoyu, .baochai] else [.baoyu, .baochai, .daiyu]
  order.foldl (support r) start

end Hlm.Story
