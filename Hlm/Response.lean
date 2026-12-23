import Hlm.Causal

namespace Hlm.Text.Causal

structure Response where
  forwarded : Bool
  approved : Bool
  delivered : Bool
  deriving Repr, DecidableEq

def responseStep (p : Laws) (s : Model) (d : Decision) (r : Response) : Model :=
  if s.body.reserve == 0 then s else
  let h := s.house
  let relay := if r.forwarded then Relay.«偶达» else .«受阻»
  let quota := if r.approved && r.forwarded then p.authorizations else h.issued
  let medicine := h.medicine || (h.attending && need s.body && r.delivered)
  advance {p with relay,authorizations := quota} {s with house.medicine := medicine} d

def responses : List Response :=
  [false,true].flatMap fun dose =>
    [⟨false,false,dose⟩,⟨true,false,dose⟩,⟨true,true,dose⟩]

def responseFrontier (p : Laws) (s : Model) (d : Decision) : Nat → List Model
  | 0 => [s]
  | n+1 =>
    ((responseFrontier p s d n).flatMap fun t => responses.map (responseStep p t d)).eraseDups

end Hlm.Text.Causal
