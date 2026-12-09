import OMAReductions.R_oeis_a278937_R2

-- Expand a packed decimal block into its low digits, padding, and high digits.
private theorem block_mem {u v s d : ℕ} (hv : 0<v) (hu : u<10^s) (hd : d≠0) :
    d ∈ Nat.digits 10 (u+10^s*v) ↔ d ∈ Nat.digits 10 u ∨ d ∈ Nat.digits 10 v := by
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) u).2 hu
  have ee : (Nat.digits 10 u).length+(s-(Nat.digits 10 u).length)=s := by omega
  have split := Nat.digits_append_zeroes_append_digits (k:=s-(Nat.digits 10 u).length) (n:=u)
    (by decide : 1 < 10) hv
  rw [ee] at split
  rw [← split]
  simp [hd]

theorem OMA.solution : OMA.R_oeis_a278937_R2.H2 := by
  intro a b s ha hb h₀ h₁ h₂ d hd
  rw [show (b+10^s*a)^3 = b^3+10^s*(3*a*b^2+10^s*(3*a^2*b+10^s*a^3)) by ring]
  rw [block_mem (by positivity) h₀ hd, block_mem (by positivity) h₁ hd,
      block_mem (by positivity) h₂ hd]
