import A24FastUniform

/-! Combining separately checked subtrees at a split on a small prime. -/
namespace Erdos1052.Fifth73.Search

abbrev runUniform := visitInteger fastSetExact fastRejects uniformData
def skipSmall (s : State) (p : ℕ) : State :=
  {s with minima := (p,max (lowerExp s p) 6)::s.minima}
def takeSmall (s : State) (p e : ℕ) := fastSetExact s p e s.after
def testSmall (s : State) (p e : ℕ) := decide (lowerExp s p ≤ e) && allowedMod s (p^e)

theorem combine_small (s : State) (k p : ℕ) (ps : List ℕ)
    (live : s.den < s.num ∧ s.slots ≠ 0)
    (two : testSmall s p 2=true → runUniform k (takeSmall s p 2) ps=true)
    (four : testSmall s p 4=true → runUniform k (takeSmall s p 4) ps=true)
    (other : runUniform k (skipSmall s p) ps=true) :
    runUniform (k+1) s (p::ps)=true := by
  have allCases : smallBranches (lowerExp s p) (fun e => allowedMod s (p^e))
      (fun e => runUniform k (takeSmall s p e) ps) (runUniform k (skipSmall s p) ps)=true := by
    simp only [smallBranches, List.all_cons,List.all_nil,Bool.and_true,other]
    change ((!testSmall s p 2 || _) && (!testSmall s p 4 || _))=true
    cases a : testSmall s p 2 <;> cases b : testSmall s p 4 <;> simp_all
  change visitInteger _ _ _ (k+1) s (p::ps)=true
  rw [visitInteger]
  dsimp only
  simp only [Nat.not_le_of_gt live.1,bne_iff_ne,beq_iff_eq,live.2,decide_false,
    Bool.false_or,Bool.false_eq_true,if_false]
  change _ at allCases
  unfold takeSmall skipSmall runUniform at allCases
  rw [allCases]
  simp
end Erdos1052.Fifth73.Search
