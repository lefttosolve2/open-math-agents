import OMAStatements.S_arxiv_2306_07911

namespace OMA.X_arxiv_2306_07911

open Nat Finset OMA.S_arxiv_2306_07911

private theorem tree_count (s : ℕ) :
    (s + 1).factorial * catalan s = (2*s - 1)‼ * 2^s := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos s)
  calc
    ((s+1).factorial * catalan s) * s.factorial =
      (2*s).choose s * s.factorial * (2*s-s).factorial := by
        rw [show 2*s-s = s by omega, ← Nat.centralBinom, ← succ_mul_catalan_eq_centralBinom,
          Nat.factorial_succ]
        ring
    _ = (2*s).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    _ = ((2*s-1)‼ * 2^s) * s.factorial := by
      rcases s with _ | s
      · decide
      · have hs : 2*(s+1)-1+1 = 2*(s+1) := by omega
        have hf := Nat.factorial_eq_mul_doubleFactorial (2*(s+1)-1)
        rw [hs, Nat.doubleFactorial_two_mul] at hf
        rw [hf]
        ring

private theorem extend_count (k m : ℕ) (hk : 0 < k) :
    (∏ i ∈ range m, 2 * (4*k-1+2*i)) * ((4*k-3)‼ * 2^(2*k-1)) =
      (4*k+2*m-3)‼ * 2^(2*k+m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ : 4*k+2*(m+1)-3 = (4*k+2*m-3)+2 := by omega
    have h₂ : 2*k+(m+1)-1 = (2*k+m-1)+1 := by omega
    have h₃ : 4*k-1+2*m = (4*k+2*m-3)+2 := by omega
    rw [Finset.prod_range_succ, h₁, h₂, h₃, Nat.doubleFactorial_add_two, pow_succ]
    rw [show (∏ i ∈ range m, 2 * (4*k-1+2*i)) * (2*((4*k+2*m-3)+2)) *
        ((4*k-3)‼ * 2^(2*k-1)) =
          ((∏ i ∈ range m, 2 * (4*k-1+2*i)) * ((4*k-3)‼ * 2^(2*k-1))) *
            (2*((4*k+2*m-3)+2)) by ring, ih]
    ring

theorem result : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m h
  by_cases hk : k = 0
  · subst k
    have hm : m-1+1 = m := by omega
    have ht := tree_count (m-1)
    rw [hm, show 2*(m-1)-1 = 2*m-3 by omega] at ht
    simpa [attachmentCount] using ht
  · have hp : 0 < k := by omega
    have h₂ : 2*k-1+1 = 2*k := by omega
    have ht := tree_count (2*k-1)
    rw [h₂, show 2*(2*k-1)-1 = 4*k-3 by omega] at ht
    have hd : 0 < (4*k-3)‼ * 2^(2*k-1) :=
      Nat.mul_pos (Nat.doubleFactorial_pos _) (by positivity)
    rw [attachmentCount, if_neg hk, ht, ← extend_count k m hp, Nat.mul_div_cancel _ hd]

end OMA.X_arxiv_2306_07911

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := OMA.X_arxiv_2306_07911.result
