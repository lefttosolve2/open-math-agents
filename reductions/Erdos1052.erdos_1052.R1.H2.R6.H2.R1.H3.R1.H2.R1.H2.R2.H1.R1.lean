import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1_H2_R2

/-! Bound the successor using the two-adic and odd parts of its exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1

/-- Uniformly bound the two-adic valuation of the nonzero exponent. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ T : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    q ^ 2 ∣ n → padicValNat 2 n ≠ 0 →
    ∀ t : ℕ, 2 ^ t ∣ padicValNat 2 n → t ≤ T

/-- At each fixed two-adic valuation, bound the odd cofactor of the exponent. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ t : ℕ, ∃ M : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    q ^ 2 ∣ n → ∀ m : ℕ, Odd m → padicValNat 2 n = 2 ^ t * m → m ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1_H2_R2.H1 := by
  intro heights oddParts q hq hodd
  obtain ⟨T, hT⟩ := heights q hq hodd
  choose M hM using oddParts q hq hodd
  let U := (Finset.range (T + 1)).sup M
  refine ⟨2 ^ (2 ^ T * U) + 2, ?_⟩
  intro n hn hc hs p _ hp
  have leSucc := Nat.le_of_dvd (by positivity : 0 < 2 ^ padicValNat 2 n + 1) hp
  by_cases hz : padicValNat 2 n = 0
  · norm_num [hz] at leSucc
    exact leSucc.trans (Nat.le_add_left 2 _)
  obtain ⟨t, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hz
  have ht := hT n hn hc hs hz t ⟨m, he⟩
  have hu : M t ≤ U := Finset.le_sup (f := M) (Finset.mem_range.mpr (by omega))
  have ha : padicValNat 2 n ≤ 2 ^ T * U := by
    rw [he]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) ((hM t n hn hc hs m hm he).trans hu)
  have hb := Nat.pow_le_pow_right (n := 2) (by decide) ha
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
