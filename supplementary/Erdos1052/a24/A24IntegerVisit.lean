import A24Integer
import A24Guarded
import A24Sieve
import A24PowerFast

/-! Equivalent evaluation of the recursive search using integer product comparisons. -/
namespace Erdos1052.Fifth73.Search

def visitInteger (extend : State → ℕ → ℕ → ℕ → State) (stop : State → Bool) (d : Data) : ℕ → State → List ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, small =>
    if stop s then true else
    if s.fixed.any (fun (p,e) => get s.supplied p > e) then true else
    let must := owed d s
    if must.length > s.slots || must.any (fun p => p % 4 != 1) then true else
    let free := s.slots - must.length
    let large := largeLeft d s must
    if free < large then true else
    if s.num ≤ s.den || s.slots == 0 then s.num != s.den || s.slots != 0 else
    if rejectsProduct s must free large then true else
    match small with
    | p::ps =>
      let start := lowerExp s p
      smallBranches start (fun e => allowedMod s (p^e))
        (fun e => visitInteger extend stop d fuel (extend s p e s.after) ps)
        (visitInteger extend stop d fuel {s with minima := (p,max start 6)::s.minima} ps)
    | [] =>
      let diff := s.num-s.den
      let lo := max (s.after+1) ((s.den+diff-1)/diff)
      let hi := s.slots*s.num/diff-1
      if lo > hi then true else
      let onlyMust := free == 0 || (free == large && hi < 1000001^2)
      if !onlyMust && hi.sqrt > 30000 then false else
      let bases := if onlyMust then must else fastPrimesTo hi.sqrt
      baseBranches bases (get s.fixed) fun p =>
        powerFast p (lowerExp s p) lo hi (fun e => allowedMod s (p^e))
          (fun e => visitInteger extend stop d fuel (extend s p e (p^e)) [])

theorem visitInteger_eq {extend : State → ℕ → ℕ → ℕ → State} (same : extend=setExact)
    (stop : State → Bool) (d : Data) (fuel : ℕ) (s : State) (small : List ℕ) :
    visitInteger extend stop d fuel s small = visitGuarded stop d fuel s small := by
  subst extend
  induction fuel generalizing s small with
  | zero => rfl
  | succ k ih => cases small <;> simp only [visitInteger,visitGuarded,rejectsProduct_eq,decide_eq_true_eq,
      fastPrimesTo_eq,powerFast_eq,ih]

end Erdos1052.Fifth73.Search
