import OMAStatements.S_arxiv_1807_08610

open OMA.S_arxiv_1807_08610

namespace OMA.X_arxiv_1807_08610

private theorem symmetric (S : Steps) (n : ℕ) (x y : ℤ) :
    walks S n x y = walks S n y x := by
  induction n generalizing x y with
  | zero => simp [walks,and_comm]
  | succ n ih =>
    by_cases h : x < 0 ∧ y < 0
    · simp only [walks,if_pos h,if_pos (show y < 0 ∧ x < 0 from ⟨h.2,h.1⟩)]
    · have hh : ¬(y < 0 ∧ x < 0) := fun hh => h ⟨hh.2,hh.1⟩
      simp only [walks,if_neg h,if_neg hh]
      rw [ih (x-1) (y-1),ih (x+1) (y+1),ih (x-1) y,ih x (y-1),ih (x+1) y,ih x (y+1)]
      ring

private theorem forbidden (S : Steps) (n : ℕ) {x y : ℤ} (hx : x < 0) (hy : y < 0) :
    walks S n x y = 0 := by
  cases n with
  | zero => simp [walks,hx.ne]
  | succ n => simp [walks,hx,hy]

end OMA.X_arxiv_1807_08610

open OMA.X_arxiv_1807_08610

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · by_cases h : x=0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := h
      simp [lower,diag,walks]
    · simp [lower,diag,walks,h]
  · intro n
    dsimp only
    have hsplit : x < -1 ∨ x = -1 ∨ x = 0 ∨ 0 < x := by omega
    have hy : y < x-1 ∨ y = x-1 ∨ y = x ∨ y = x+1 ∨ x+1 < y := by omega
    rcases hsplit with hx | rfl | rfl | hx <;>
      rcases hy with hy | rfl | rfl | rfl | hy <;>
      simp (disch := omega) only [lower,diag,axis,origin,walks,if_pos,if_neg,
        forbidden S n,and_true,true_and,zero_add,add_zero,zero_mul,mul_zero,sub_zero] <;>
      try simp only [symmetric S n]
    all_goals ring
