import Hlm.Replay

namespace Hlm.Story

private def volume1 : Script := [
  scene 1 "甄士隐梦中闻还泪之约" [.pledge, .move .shiyin .cloister],
  scene 2 "贾敏去世，黛玉失母" [.depart .minJia, .mourn .daiyu .minJia, .learn .daiyu],
  scene 3 "黛玉入荣府，初识宝玉，紫鹃随侍" [.move .daiyu .mansion, .bond .grandmother .daiyu, .bond .zijuan .daiyu, .bond .baoyu .daiyu],
  scene 4 "薛家入京，香菱随行" [.move .baochai .mansion, .move .auntXue .mansion, .move .xiangling .mansion, .bond .baochai .auntXue],
  scene 5 "宝玉梦游太虚幻境" [.upset .baoyu 1],
  scene 6 "刘姥姥带板儿初进荣府，凤姐周济" [.bond .liu .banchun, .bond .feng .liu, .budget 0 2],
  scene 7 "秦钟与宝玉相识，焦大醉骂" [.bond .zhong .baoyu, .upset .jiao 2],
  scene 8 "宝钗染恙，宝玉探望" [.ill .baochai 1, .bond .baoyu .baochai, .care .baoyu .baochai],
  scene 9 "宝玉秦钟入学" [.learn .baoyu, .learn .zhong],
  scene 10 "秦可卿病势渐重" [.ill .qin 3],
  scene 11 "凤姐探病，宁府设宴" [.bond .feng .qin, .care .feng .qin, .budget 0 2],
  scene 12 "贾瑞病故，黛玉归省" [.depart .rui, .move .daiyu .family],
  scene 13 "秦可卿去世，凤姐协理宁府" [.depart .qin, .appoint .feng, .budget 0 5],
  scene 14 "林如海去世，黛玉失父" [.depart .ruhai, .mourn .daiyu .ruhai, .bond .baoyu .beijing],
  scene 15 "凤姐在铁槛寺干预婚事" [.upset .feng 1, .bond .baoyu .zhong],
  scene 16 "元春晋封，黛玉返京，秦钟去世" [.move .daiyu .mansion, .move .yuanchun .away, .depart .zhong, .mourn .baoyu .zhong],
  scene 17 "大观园题额试才" [.learn .baoyu, .budget 0 8],
  scene 18 "元春省亲，黛玉代拟诗" [.budget 0 8, .learn .daiyu, .bond .daiyu .baoyu],
  scene 19 "宝黛谈心" [.bond .daiyu .baoyu, .care .baoyu .daiyu],
  scene 20 "黛玉与湘云戏语" [.bond .xiangyun .daiyu]]

private def volume2 : Script := [
  scene 21 "袭人规劝宝玉" [.bond .xiren .baoyu, .care .xiren .baoyu],
  scene 22 "宝玉听曲参禅，贾政忧灯谜" [.learn .baoyu, .upset .zheng 1],
  scene 23 "众人入园，宝黛共读西厢" [.move .daiyu .garden, .move .baoyu .garden, .move .baochai .garden, .bond .baoyu .daiyu, .learn .daiyu],
  scene 24 "贾芸与小红因手帕生情" [.bond .jiaYun .xiaohong],
  scene 25 "凤姐与宝玉遭魇" [.ill .feng 2, .ill .baoyu 2],
  scene 26 "黛玉被拒门外" [.upset .daiyu 1],
  scene 27 "黛玉葬花垂泪" [.weep .daiyu],
  scene 28 "宝玉与蒋玉菡互赠信物" [.bond .baoyu .jiang],
  scene 29 "清虚观后宝黛争执" [.upset .baoyu 1, .upset .daiyu 1],
  scene 30 "宝黛和解，龄官画蔷" [.bond .baoyu .daiyu, .care .baoyu .daiyu, .upset .ling 1],
  scene 31 "晴雯撕扇" [.bond .qingwen .baoyu],
  scene 32 "宝玉诉肺腑，金钏身亡" [.bond .baoyu .daiyu, .depart .jinchuan, .mourn .baoyu .jinchuan],
  scene 33 "宝玉受笞" [.ill .baoyu 2],
  scene 34 "宝钗探伤，黛玉题帕" [.care .baochai .baoyu, .care .daiyu .baoyu, .weep .daiyu, .learn .daiyu],
  scene 35 "玉钏尝羹，莺儿结络" [.bond .yuchuan .baoyu, .bond .ying .baoyu],
  scene 36 "宝玉在梨香院体会各人情分" [.learn .baoyu],
  scene 37 "探春倡建海棠社" [.club true, .bond .tanchun .daiyu],
  scene 38 "黛玉菊花诗夺魁" [.learn .daiyu, .learn .baochai],
  scene 39 "刘姥姥再入荣府" [.bond .liu .grandmother],
  scene 40 "贾母宴游大观园" [.budget 0 2, .bond .grandmother .yuanyang]]

private def volume3 : Script := [
  scene 41 "妙玉奉茶" [.bond .miaoyu .baoyu, .bond .miaoyu .daiyu],
  scene 42 "宝钗私下规劝黛玉" [.bond .baochai .daiyu],
  scene 43 "众人凑资为凤姐庆寿，宝玉祭金钏" [.budget 1 1, .mourn .baoyu .jinchuan],
  scene 44 "凤姐与贾琏争执，平儿受屈" [.upset .feng 2, .upset .ping 2],
  scene 45 "宝钗与黛玉交心并许诺送燕窝" [.bond .baochai .daiyu, .care .baochai .daiyu, .promise],
  scene 45 "紫鹃收下燕窝" [.deliver],
  scene 45 "黛玉秋雨夜作词落泪" [.weep .daiyu, .learn .daiyu, .period false],
  scene 46 "鸳鸯拒绝贾赦纳妾" [.upset .yuanyang 3, .upset .jiaShe 1, .bond .grandmother .yuanyang],
  scene 47 "薛蟠挨打，柳湘莲远走" [.ill .pan 2, .move .liuLang .away],
  scene 48 "香菱向黛玉学诗" [.bond .xiangling .daiyu, .learn .xiangling, .learn .daiyu],
  scene 49 "黛玉因思及手足而哭，宝玉宽慰" [.weep .daiyu, .care .baoyu .daiyu],
  scene 50 "芦雪庵联诗" [.learn .xiangyun, .learn .daiyu, .learn .baoqin],
  scene 51 "晴雯染病" [.ill .qingwen 2],
  scene 52 "晴雯带病补裘" [.ill .qingwen 1, .bond .qingwen .baoyu],
  scene 53 "年庄送租，除夕祭祀" [.budget 5 6],
  scene 54 "元宵家宴，凤姐承欢" [.budget 0 3, .bond .grandmother .feng],
  scene 55 "凤姐病中，探春理家" [.ill .feng 1, .appoint .tanchun],
  scene 56 "探春兴利节用" [.reform, .bond .tanchun .baochai],
  scene 57 "贾母安排按日供给" [.supply true],
  scene 57 "宝玉向紫鹃说明供给来由" [.explain],
  scene 57 "紫鹃试言归苏，宝玉病倒" [.bond .zijuan .baoyu, .ill .baoyu 2, .care .zijuan .baoyu, .weep .daiyu],
  scene 57 "薛蝌岫烟议亲，薛姨妈提及宝黛婚事" [.bond .weng .xing, .suggest, .bond .auntXue .daiyu, .care .auntXue .daiyu, .period false],
  scene 58 "藕官祭奠旧友" [.upset .ouguan 2, .bond .baoyu .ouguan],
  scene 59 "莺儿折柳引起争执" [.upset .ying 1],
  scene 60 "五儿卷入玫瑰露风波" [.upset .wu 2]]

private def volume4 : Script := [
  scene 61 "平儿查明原委" [.bond .ping .wu],
  scene 62 "湘云醉卧，香菱换裙" [.bond .baoyu .xiangling, .bond .xiangyun .baoyu],
  scene 63 "怡红院夜宴，贾敬去世" [.budget 0 2, .depart .jing],
  scene 64 "黛玉题五美吟" [.learn .daiyu],
  scene 65 "贾琏私娶尤二姐" [.bond .lian .secondYou, .budget 0 3],
  scene 66 "尤三姐身亡，柳湘莲出家" [.depart .thirdYou, .move .liuLang .cloister],
  scene 67 "黛玉见土物思乡" [.weep .daiyu, .care .baoyu .daiyu],
  scene 68 "凤姐接尤二姐入府" [.move .secondYou .mansion, .upset .secondYou 2],
  scene 69 "尤二姐身亡" [.depart .secondYou, .mourn .lian .secondYou],
  scene 70 "黛玉重建桃花社" [.club true, .learn .daiyu, .learn .xiangyun],
  scene 71 "贾母寿庆，府内生隙" [.budget 0 4, .upset .feng 1],
  scene 72 "凤姐抱病周转，贾府用度吃紧" [.ill .feng 1, .budget 0 6],
  scene 73 "傻大姐拾得绣春囊，迎春失物" [.upset .yingchun 2],
  scene 74 "抄检大观园，惜春与宁府疏远" [.upset .qingwen 3, .upset .xichun 1, .club false],
  scene 75 "宝钗离园，中秋宴饮，贾政评诗" [.move .baochai .mansion, .budget 0 2, .learn .lan],
  scene 76 "黛玉对月垂泪" [.weep .daiyu],
  scene 76 "湘云邀黛玉联诗" [.care .xiangyun .daiyu, .learn .daiyu],
  scene 76 "中秋后休养" [.period false],
  scene 77 "晴雯离园病故" [.move .qingwen .away, .depart .qingwen, .mourn .baoyu .qingwen],
  scene 78 "宝玉作芙蓉诔" [.learn .baoyu],
  scene 79 "迎春出嫁，薛蟠迎娶金桂" [.move .yingchun .away, .bond .pan .jingui],
  scene 80 "迎春受苦，香菱病重" [.upset .yingchun 3, .ill .xiangling 3]]

private def volume5 : Script := [
  scene 81 "贾政命宝玉入塾" [.learn .baoyu],
  scene 82 "黛玉噩梦后病起" [.ifAlive .daiyu (.ill .daiyu 2), .ifAlive .daiyu (.upset .daiyu 2), .period false],
  scene 83 "元春病，宝钗受委屈" [.ill .yuanchun 2, .upset .baochai 2],
  scene 84 "贾政试文章，议及宝玉婚事" [.learn .baoyu, .upset .huan 1],
  scene 85 "贾政升任，薛蟠涉案" [.pension 7, .upset .pan 3],
  scene 86 "黛玉解琴书" [.ifAlive .daiyu (.learn .daiyu)],
  scene 87 "黛玉抚琴伤怀，妙玉失神" [.ifAlive .daiyu (.upset .daiyu 1), .ill .miaoyu 2],
  scene 88 "贾兰受赞，贾珍整饬家法" [.learn .lan, .bond .baoyu .lan],
  scene 89 "黛玉听到另聘之说" [.ifFree (.atHome (.report .xueyan .daiyu .elsewhere))],
  scene 89 "误信婚讯而绝粒" [.ifFree (.atHome .refuseFood)],
  scene 89 "传言后的饮食与病程" [.period false],
  scene 90 "侍书说未放定，黛玉恢复进食" [.ifFree (.atHome (.report .shishu .daiyu .open)), .atHome .eat, .atHome (.care .zijuan .daiyu), .period false],
  scene 91 "宝黛谈禅" [.atHome (.bond .baoyu .daiyu)],
  scene 92 "巧姐读女传" [.learn .qiao],
  scene 93 "甄家仆役投靠贾府" [.budget 0 2],
  scene 94 "失去通灵玉" [.jade false, .ill .baoyu 2],
  scene 95 "元春去世，宝玉失常" [.depart .yuanchun, .mourn .baoyu .yuanchun, .ill .baoyu 1, .care .xiren .baoyu, .period false],
  scene 96 "长辈定宝钗为婚配人选" [.ifFree (.decideBy .grandmother .xue)],
  scene 96 "向宝玉隐瞒，傻大姐泄露婚讯" [.ifXue (.report .feng .baoyu .lin), .ifXue (.atHome (.report .maid .daiyu .xue))],
  scene 96 "宝玉与黛玉相见后的病程" [.ifXue (.atHome (.ill .daiyu 1)), .period false],
  scene 97 "黛玉病中焚稿" [.ifXue (.atHome (.upset .daiyu 1))],
  scene 97 "病中无心饮食" [.ifXue (.atHome .refuseFood)],
  scene 97 "紫鹃守候" [.atHome (.care .zijuan .daiyu)],
  scene 97 "婚礼前的病程" [.period false],
  scene 97 "依婚约行礼" [.ifEngaged .wedding],
  scene 98 "婚礼时段，潇湘馆病程结算" [.period false],
  scene 98 "宝玉得知黛玉的境况" [.ifDead .daiyu (.mourn .baoyu .daiyu), .ifAlive .baoyu (.care .baochai .baoyu)],
  scene 99 "贾政外任受家仆牵累" [.upset .zheng 2, .budget 0 3],
  scene 100 "探春远嫁，宝玉伤别" [.move .tanchun .away, .appoint .feng, .upset .baoyu 1]]

private def volume6 : Script := [
  scene 101 "凤姐夜惊" [.upset .feng 2],
  scene 102 "宁府染病，园中设祭" [.ill .zhen 2, .budget 0 3],
  scene 103 "金桂身亡，雨村遇旧" [.depart .jingui, .upset .baoChan 1, .upset .yucun 1],
  scene 104 "宝玉触景怀旧" [.upset .baoyu 1],
  scene 105 "查抄宁府，供给中止" [.confiscate, .period false],
  scene 106 "凤姐忧惧，贾母祈祷" [.upset .feng 3, .upset .grandmother 2],
  scene 107 "贾母散余资，贾政复职" [.budget 8 4, .pension 4],
  scene 108 "宝钗生辰，宝玉重访潇湘馆" [.budget 0 1, .ifDead .daiyu (.mourn .baoyu .daiyu)],
  scene 109 "迎春去世" [.depart .yingchun],
  scene 110 "贾母去世，治丧" [.depart .grandmother, .budget 0 6, .period false],
  scene 111 "鸳鸯殉主，府中失窃" [.depart .yuanyang, .budget 0 3],
  scene 112 "妙玉被劫，赵姨娘身亡" [.move .miaoyu .away, .depart .zhao],
  scene 113 "凤姐托孤刘姥姥" [.bond .liu .qiao, .bond .feng .liu],
  scene 114 "凤姐病故，甄应嘉重受恩" [.depart .feng, .appoint .liwan, .move .zhenYing .away],
  scene 115 "惜春立志出家，二玉相见" [.upset .xichun 2, .bond .baoyu .zhenYu],
  scene 116 "通灵玉复得" [.jade true, .learn .baoyu],
  scene 117 "宝钗袭人护玉" [.bond .baochai .xiren, .care .xiren .baoyu],
  scene 118 "惜春获准修行，巧姐受逼，宝钗劝学" [.move .xichun .cloister, .upset .qiao 3, .care .baochai .baoyu],
  scene 119 "宝玉中举出走，贾家复蒙恩" [.learn .baoyu, .move .baoyu .cloister, .pension 6, .period false],
  scene 120 "士隐与雨村归结前事，香菱辞世" [.bond .shiyin .yucun, .depart .xiangling]]

def observations : Script := volume1 ++ volume2 ++ volume3 ++ volume4 ++ volume5 ++ volume6

def history (past last : Nat) : Script :=
  observations.filter fun s => past < s.chapter && s.chapter ≤ last

def snapshot (setting : Setting) (chapter : Nat) : Outcome := do
  requireThat (chapter ≤ 120) "回目应在 0 至 120 之间"
  original setting.rules (initial setting) (history 0 chapter)

end Hlm.Story
