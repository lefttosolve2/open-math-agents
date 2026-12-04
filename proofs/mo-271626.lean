import OMAStatements.S_mo_271626

namespace OMA.X_mo_271626

def bit : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => if n % 2 = 0 then bit (n/2) else bit (n/4)
termination_by n => n

lemma bit_le (n : ℕ) : bit n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [bit]
    | 1 => simp [bit]
    | n+2 =>
      rw [bit]
      split <;> apply ih <;> omega

def x (n : ℕ) : ℝ :=
  if (n-1)%2 = 0 then (bit ((n-1)/4) : ℝ) else 1 - (bit ((n-1)/4) : ℝ)

lemma oddVal (k : ℕ) : x (2*k+1) = bit (k/2) := by
  simp [x, show (2*k)/4 = k/2 by omega]

lemma evenVal (k : ℕ) : x (2*k+2) = 1-bit (k/2) := by
  simp [x, show 2*k+2-1 = 2*k+1 by omega, show (2*k+1)/4 = k/2 by omega]

lemma odd_shift (k : ℕ) : bit (2*k+2) = bit k := by
  rw [bit]
  simp

lemma odd_shift' (k : ℕ) : bit (2*k+3) = bit (k/2) := by
  change bit ((2*k+1)+2) = _
  rw [bit]
  simp [show (2*k+1)/4 = k/2 by omega]

end OMA.X_mo_271626

open OMA.X_mo_271626 OMA.S_mo_271626 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  intro H
  have f : Feasible x := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      unfold x
      split
      · positivity
      · have hb := bit_le ((n+1-1)/4)
        exact sub_nonneg.mpr (by exact_mod_cast hb)
    · intro k
      rw [oddVal, evenVal]
      ring
    · norm_num [x,bit]
    · norm_num [x,bit]
    · intro k
      have val (j : ℕ) : x (2*j+1) = bit (j/2) := oddVal j
      rw [show 4*k+3 = 2*(2*k+1)+1 by omega, show 4*k+5 = 2*(2*k+2)+1 by omega,
        show 4*k+7 = 2*(2*k+3)+1 by omega, show 8*k+11 = 2*(4*k+5)+1 by omega]
      simp only [val, show (2*k+1)/2 = k by omega, show (2*k+2)/2 = k+1 by omega,
        show (2*k+3)/2 = k+1 by omega, show (4*k+5)/2 = 2*k+2 by omega, odd_shift]
      ring
    · intro k
      rw [show 4*k+5 = 2*(2*k+2)+1 by omega, show 4*k+7 = 2*(2*k+3)+1 by omega,
        show 8*k+15 = 2*(4*k+7)+1 by omega]
      simp only [oddVal, show (2*k+2)/2 = k+1 by omega, show (2*k+3)/2 = k+1 by omega,
        show (4*k+7)/2 = 2*k+3 by omega, odd_shift']
      ring
  have := H x f
  norm_num [x,bit] at this
