import OMAReductions.R_oeis_a089381_R1

-- Step oeis-a089381.R1.H1: hypothesis H1 of reduction oeis-a089381.R1
-- Credit: @58trgrgy2s-oss
-- Every k in 1..30 enters a 2-cycle of P within 3 steps; P is rewritten to a kernel-computable version (fuel-based digits proved equal to Nat.digits 10) and each P^[i+2] k = P^[i] k is checked by decide +kernel.

namespace OMA.P_oeis_a089381_R1_H1

/-- base-10 digits with fuel -/
def fdig : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, m => if m = 0 then [] else m % 10 :: fdig f (m / 10)

theorem fdig_eq : ∀ f m : ℕ, m < 10 ^ f → fdig f m = Nat.digits 10 m := by
  intro f
  induction f with
  | zero => intro m hm; simp at hm; subst hm; simp [fdig]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [fdig]
    · rw [fdig, if_neg h0, ih (m / 10) (by rw [pow_succ] at hm; omega),
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]

def Pc (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else m + Nat.ofDigits 10 (fdig (m + 1) m).reverse

theorem P_eq : OMA.S_oeis_a089381.P = Pc := by
  funext m
  have hm : m < 10 ^ (m + 1) := by
    calc m < m + 1 := Nat.lt_succ_self m
      _ < 10 ^ (m + 1) := Nat.lt_pow_self (by norm_num)
  simp only [OMA.S_oeis_a089381.P, OMA.S_oeis_a089381.rev, Pc, fdig_eq (m + 1) m hm]

end OMA.P_oeis_a089381_R1_H1

theorem OMA.solution : OMA.R_oeis_a089381_R1.H1 := by
  intro k h1 h2
  rw [OMA.P_oeis_a089381_R1_H1.P_eq]
  interval_cases k
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨2, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨2, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨3, 2, by norm_num, by decide +kernel⟩
  · exact ⟨3, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨0, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨2, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨3, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨1, 2, by norm_num, by decide +kernel⟩
  · exact ⟨2, 2, by norm_num, by decide +kernel⟩
