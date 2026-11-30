import A24IntegerVisit
import A24Hints
import A24GuardCache

/-! Use certified successor factorizations when evaluating the common search. -/
namespace Erdos1052.Fifth73.Search

def fastSetExact (s : State) (p e after : ℕ) : State :=
  let y := p^e
  {s with fixed := (p,e)::s.fixed,
          supplied := ((Cert.certifiedFactors (y+1)).filter (· != 2)).foldl bump s.supplied,
          slots := s.slots-1, num := s.num*y, den := s.den*(y+1), after := after}

theorem fastSetExact_eq : fastSetExact=setExact := by
  funext s p e after
  simp only [fastSetExact,setExact,supplyFrom,Cert.certifiedFactors_eq]

def checkFast := visitInteger fastSetExact fastRejects uniformData 26 uniformStart primes101

theorem checkFast_eq : checkFast=checkUniform := by
  unfold checkFast checkUniform
  rw [visitInteger_eq fastSetExact_eq,fastRejects_eq]
end Erdos1052.Fifth73.Search
