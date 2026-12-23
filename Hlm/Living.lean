namespace Hlm.Text.Causal

inductive Residence where
  | «未明» | «林家» | «贾府» | «在途» | «租住» | «自有住所»
  deriving Repr, DecidableEq

structure Living where
  residence : Residence
  travelPaid : Bool
  cash : Nat
  income : Nat
  deriving Repr, DecidableEq

def Living.cost (l : Living) : Nat :=
  match l.residence with
  | .«贾府» | .«林家» => 0
  | .«在途» => if l.travelPaid then 0 else 2
  | .«自有住所» => 1
  | .«租住» | .«未明» => 2

def Living.shortfall (l : Living) := l.cost - (l.cash + l.income)

def Living.pay (l : Living) : Living :=
  {l with cash := l.cash + l.income - l.cost, travelPaid := false}

def Living.independent (l : Living) : Bool :=
  (l.residence == .«自有住所» || l.residence == .«租住») && l.cost ≤ l.income

end Hlm.Text.Causal
