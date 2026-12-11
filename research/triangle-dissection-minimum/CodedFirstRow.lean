import Chunk14Fast
namespace TriLower

theorem codedRows_first (test : List (List ℕ) → Bool) (r : ℕ) (choices : List CodedInner)
    (rest : List (List CodedInner)) (budget : ℕ)
    (checked : ∀ c ∈ choices, c.count+2*rest.length≤budget →
      codedRows test r [c.dest] c.delta (budget-c.count) rest = true) :
    codedRows test r [] 0 budget (choices::rest) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  split
  · rename_i room
    simpa using checked c hc room
  · rfl
end TriLower
