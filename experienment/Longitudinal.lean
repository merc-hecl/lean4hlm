import Hlm.Continuity

namespace Experienment.Longitudinal

open Hlm.Text Hlm.Text.Continuity

set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def rescue : Fact := ⟨.«求援»,.«紫鹃»,.«黛玉»⟩
def transfer : Fact := ⟨.«拒调»,.«紫鹃»,.«林之孝家的»⟩
def furtherHelp : Fact := ⟨.«另求援助»,.«紫鹃»,.«黛玉»⟩

def atTransfer (cfg : Selection) := through cfg ⟨97,some 23770⟩ entries

theorem with_experience :
    has (atTransfer full) rescue = true ∧
    has (atTransfer full) furtherHelp = true ∧
    has (atTransfer full) transfer = true := by decide +kernel

theorem without_first_rescue :
    let w := atTransfer ⟨[],[(22205,rescue)]⟩
    has w rescue = false ∧ has w furtherHelp = false ∧
    has w transfer = true ∧ has w ⟨.«危急»,.«黛玉»,.«黛玉»⟩ = true := by decide +kernel

theorem relief_clears_crisis (w : Ledger) (r : Record) (a : Person)
    (h : r.fact = ⟨.«病缓»,a,a⟩) :
    has (remember w r) ⟨.«危急»,a,a⟩ = false := by
  simp [has,remember,h,List.any_eq_false]
  intro row _ _ prev eq
  simp [cancels,eq] at prev

theorem relief_keeps_experience (w : Ledger) (r : Record) (a b : Person)
    (h : r.fact = ⟨.«病缓»,a,a⟩) :
    has (remember w r) ⟨.«有求援经历»,b,a⟩ = has w ⟨.«有求援经历»,b,a⟩ := by
  apply Bool.eq_iff_iff.mpr
  simp [has,remember,h,List.any_eq_true]
  constructor
  · rintro ⟨row,mem,_,eq⟩
    exact ⟨row,mem,eq⟩
  · rintro ⟨row,mem,eq⟩
    exact ⟨row,by simp [mem,eq,cancels]⟩

end Experienment.Longitudinal
