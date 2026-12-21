import Hlm.Passages
import Hlm.Inference

namespace Experienment

open Hlm.Text

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def atLine (n line : Nat) := known ⟨n,some line⟩ entries

theorem two_journeys :
    enabled (atLine 3 521) ⟨.travel,.«黛玉»,.«贾母»⟩ = true ∧
    enabled (atLine 12 2602) ⟨.travel,.«黛玉»,.«林如海»⟩ = true ∧
    enabled (atLine 57 14192) ⟨.travel,.«黛玉»,.«林如海»⟩ = false := by
  decide +kernel

theorem request_and_consent :
    enabled (atLine 48 12054) ⟨.teach,.«黛玉»,.«香菱»⟩ = false ∧
    enabled (atLine 48 12055) ⟨.teach,.«黛玉»,.«香菱»⟩ = true ∧
    enabled (atLine 48 12114) ⟨.review,.«黛玉»,.«香菱»⟩ = true := by
  decide +kernel

theorem no_wage_from_instruction {t : State} {as : List Action}
    (ok : run (atLine 48 12055) as = some t) :
    ⟨.«受薪»,.«黛玉»,.«香菱»⟩ ∉ t := by
  rw [evidence_preserved _ rfl ok]
  decide +kernel

theorem private_aid :
    enabled (atLine 83 20832) ⟨.remit,.«周瑞家的»,.«紫鹃»⟩ = false ∧
    enabled (atLine 83 20834) ⟨.remit,.«周瑞家的»,.«紫鹃»⟩ = true ∧
    Fact.mk .«转交» .«周瑞家的» .«紫鹃» ∉ atLine 83 20834 := by
  decide +kernel

theorem separate_accounts {t : State} {as : List Action}
    (ok : run (atLine 83 20834) as = some t) :
    ⟨.«预支获准»,.«紫鹃»,.«凤姐»⟩ ∉ t := by
  rw [evidence_preserved _ rfl ok]
  decide +kernel

theorem drink_preconditions :
    enabled (atLine 83 20737) ⟨.serve,.«紫鹃»,.«黛玉»⟩ = false ∧
    enabled (atLine 83 20738) ⟨.serve,.«紫鹃»,.«黛玉»⟩ = true ∧
    enabled (atLine 90 22232) ⟨.serve,.«紫鹃»,.«黛玉»⟩ = true := by
  decide +kernel

theorem response_to_crisis :
    enabled (atLine 97 23677) ⟨.nurse,.«紫鹃»,.«黛玉»⟩ = true ∧
    enabled (atLine 97 23677) ⟨.summon,.«紫鹃»,.«黛玉»⟩ = true ∧
    enabled (atLine 97 23677) ⟨.serve,.«紫鹃»,.«黛玉»⟩ = false := by
  decide +kernel

theorem disclosures :
    enabled (atLine 96 23516) ⟨.clarify,.«黛玉»,.«傻大姐»⟩ = true ∧
    Fact.mk .«婚礼» .«宝玉» .«宝钗» ∉ atLine 96 23516 ∧
    Fact.mk .«婚礼» .«宝玉» .«宝钗» ∈ atLine 97 23819 := by
  decide +kernel

theorem timing_of_evidence :
    Fact.mk .«已故» .«黛玉» .«黛玉» ∉ atLine 97 23819 ∧
    Fact.mk .«已故» .«黛玉» .«黛玉» ∈ atLine 98 23952 := by
  decide +kernel

theorem no_posthumous_move (s : State) (p : Person) (a : Action)
    (dead : Fact.mk .«已故» p p ∈ s) (person : a.actor = p ∨ a.other = p) :
    a ∉ available s := by
  rw [mem_available]
  rcases person with h|h <;> simp [enabled,h,dead]

end Experienment
