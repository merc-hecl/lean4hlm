import Hlm.Response

namespace Hlm.Text.Causal

def options (p : Laws) (s : Model) (d : Decision) : List Model :=
  (responses.map (responseStep p s d)).eraseDups

def viable (p : Laws) (s : Model) : Nat → Prop
  | 0 => s.body.reserve > 0
  | n+1 => ∃ d : Decision, ∀ r ∈ responses, viable p (responseStep p s d r) n

def stages (p : Laws) (xs : List Model) : Nat → List Model
  | 0 => xs.filter (·.body.reserve > 0)
  | n+1 =>
    let next := (xs.flatMap fun s => decisions.flatMap (options p s)).eraseDups
    let wins := stages p next n
    xs.filter fun s => decisions.any fun d => (options p s d).all wins.contains

def guaranteed (p : Laws) (s : Model) (n : Nat) : Bool :=
  !(stages p [s] n).isEmpty

def outcomes (p : Laws) (s : Model) : Nat → List Model
  | 0 => [s]
  | n+1 => ((outcomes p s n).flatMap fun t => decisions.flatMap (options p t)).eraseDups

def possible (p : Laws) (s : Model) (n : Nat) : Bool :=
  (outcomes p s n).any (·.body.reserve > 0)

end Hlm.Text.Causal
