import OMAStatements.S_arxiv_1807_08610

open OMA.S_arxiv_1807_08610

namespace QuadrantWalks

private theorem reflectWalk (S : Steps) (n : ℕ) (x y : ℤ) :
    walks S n x y = walks S n y x := by
  induction n generalizing x y with
  | zero => simp [walks,and_comm]
  | succ n ih =>
    rw [walks,walks]
    simp only [and_comm, ih, add_comm, add_left_comm, add_assoc]

private theorem forbidden (S : Steps) (n : ℕ) (x y : ℤ) (hx : x<0) (hy : y<0) :
    walks S n x y = 0 := by
  cases n <;> simp [walks,hx,hy,show x ≠ 0 by omega]

private theorem axisRegions (x : ℤ) : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ 1 ≤ x := by omega

private theorem diagonalRegions (x y : ℤ) :
    y ≤ x-2 ∨ y = x-1 ∨ y = x ∨ y = x+1 ∨ x+2 ≤ y := by omega

set_option maxHeartbeats 6000000 in
theorem result : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · unfold lower diag
    rw [walks]
    split_ifs <;> omega
  · intro n
    dsimp only
    unfold lower diag axis origin
    rw [walks]
    rcases diagonalRegions x y with h | h | h | h | h <;>
      rcases axisRegions x with hx | hx | hx | hx <;> try subst x <;> try subst y
    all_goals
      first
      | (omega)
      | (simp (disch := omega) only [if_pos, if_neg, forbidden] <;>
          simp (disch := omega) [reflectWalk S n] <;> ring_nf <;>
          split_ifs <;> first | omega | ring)

end QuadrantWalks

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := QuadrantWalks.result
