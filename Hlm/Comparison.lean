import Hlm.Book

namespace Hlm.Story

private def contrast (s : Scene) : Scene :=
  match s.chapter, s.written.label with
  | 76, "湘云邀黛玉联诗" => {s with owner := some .xiangyun, alternatives := [⟨"湘云先行离席", []⟩]}
  | 89, "误信婚讯而绝粒" => {s with owner := some .daiyu, alternatives := [⟨"先向长辈核实", [.checkRumor, .confirm .grandmother .daiyu]⟩]}
  | 96, "长辈定宝钗为婚配人选" => {s with owner := some .grandmother, alternatives := [⟨"暂缓定亲", [.defer]⟩]}
  | 96, "向宝玉隐瞒，傻大姐泄露婚讯" => {s with owner := some .feng, alternatives := [⟨"事前告知并安排陪伴", [.checkXue, .confirm .ladyWang .baoyu, .atHome (.confirm .grandmother .daiyu), .atHome (.care .zijuan .daiyu)]⟩]}
  | 97, "病中无心饮食" => {s with owner := some .daiyu, alternatives := [⟨"维持进食", [.checkXue, .checkLocal, .eat]⟩]}
  | 97, "紫鹃守候" => {s with owner := some .zijuan, alternatives := [⟨"尽早请宝钗与紫鹃共同照料", [.checkLocal, .care .zijuan .daiyu, .care .baochai .daiyu]⟩]}
  | _, _ => s

def book : Script := observations.flatMap fun s =>
  contrast s :: match s.chapter, s.written.label with
  | 57, "薛蝌岫烟议亲，薛姨妈提及宝黛婚事" => [branch 57 .auntXue "谈笑后未正式提亲" [] [⟨"薛姨妈正式提亲", [.propose]⟩],
      branch 57 .grandmother "贾母未定婚约" [] [⟨"贾母准婚", [.decideBy .grandmother .lin]⟩],
      branch 57 .grandmother "维持财产代管" [] [⟨"移交林家财产并准予迁居", [.release .grandmother]⟩]]
  | 80, _ => [branch 80 .daiyu "黛玉留居园中" [] [⟨"迁出另居", [.leave]⟩],
      branch 80 .daiyu "未开馆授课" [] [⟨"以授诗为业", [.teach]⟩]]
  | _, _ => []

def between (past last : Nat) : Script :=
  book.filter fun s => past < s.chapter && s.chapter ≤ last

end Hlm.Story
