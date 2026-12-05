import OMAStatements.S_mo_173520
import Mathlib

/-!
# Proof of MathOverflow 173520 (Frobenius coin problem for two coprime integers)

Proves `OMA.S_mo_173520.main`: for coprime `a, b > 1`, `a * b - a - b` is not a
nonnegative integer combination `i * a + j * b` (adding `a + b` forces `a ∣ j + 1`, hence
`(j + 1) * b ≥ a * b`), while every `k > a * b - a - b` can be written as `i * a + j * b`
by reducing Bézout's coefficient for `a` modulo `b`.
-/

namespace OMA.P_mo_173520

private lemma main_proof :
    ∀ a b : ℕ, Nat.Coprime a b → 1 < a → 1 < b →
      (¬ ∃ i j : ℕ, a * b - a - b = i * a + j * b) ∧
      (∀ k : ℕ, a * b - a - b < k → ∃ i j : ℕ, k = i * a + j * b) := by
  intro a b hcop ha hb
  have hab_le : a + b ≤ a * b := by
    have : 1 ≤ (a - 1) * (b - 1) :=
      Nat.mul_pos (Nat.sub_pos_of_lt ha) (Nat.sub_pos_of_lt hb)
    zify [ha.le, hb.le] at this ⊢
    nlinarith
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    have hadd : a * b - a - b + a + b = a * b := by omega
    have hsum : a * b = (i + 1) * a + (j + 1) * b := by
      calc
        a * b = a * b - a - b + a + b := hadd.symm
        _ = (i * a + j * b) + a + b := by rw [hij]
        _ = (i + 1) * a + (j + 1) * b := by ring
    have hib : i + 1 ≤ b := by
      by_contra hlt
      push Not at hlt
      have : a * b < (i + 1) * a := by nlinarith
      omega
    have hdvd_prod : a ∣ (j + 1) * b := by
      refine ⟨b - (i + 1), ?_⟩
      zify [hib]
      linarith
    have hdvd : a ∣ j + 1 := hcop.dvd_of_dvd_mul_right hdvd_prod
    have hle : a ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hdvd
    have hmul : a * b ≤ (j + 1) * b := Nat.mul_le_mul_right b hle
    have hpos : 0 < (i + 1) * a := Nat.mul_pos (Nat.succ_pos i) (by omega)
    omega
  · intro k hk
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      have h := Nat.gcd_eq_gcd_ab a b
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h
    let u : ℤ := (k : ℤ) * Nat.gcdA a b
    let iZ : ℤ := u % (b : ℤ)
    let q : ℤ := u / (b : ℤ)
    have hb_pos : (0 : ℤ) < (b : ℤ) := by positivity
    have hiZ_nonneg : 0 ≤ iZ := Int.emod_nonneg u hb_pos.ne'
    have hiZ_lt : iZ < (b : ℤ) := Int.emod_lt_of_pos u hb_pos
    have hu_split : u = iZ + q * (b : ℤ) := by
      dsimp [iZ, q]
      linarith [Int.mul_ediv_add_emod u (b : ℤ)]
    let jZ : ℤ := (k : ℤ) * Nat.gcdB a b + q * (a : ℤ)
    have hlin : (k : ℤ) = iZ * (a : ℤ) + jZ * (b : ℤ) := by
      have hmul := congrArg (fun x : ℤ => (k : ℤ) * x) hbez
      dsimp [jZ]
      calc
        (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
        _ = (k : ℤ) * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := hmul
        _ = (a : ℤ) * u + (k : ℤ) * Nat.gcdB a b * (b : ℤ) := by dsimp [u]; ring
        _ = (a : ℤ) * (iZ + q * (b : ℤ)) + (k : ℤ) * Nat.gcdB a b * (b : ℤ) := by rw [hu_split]
        _ = iZ * (a : ℤ) + ((k : ℤ) * Nat.gcdB a b + q * (a : ℤ)) * (b : ℤ) := by ring
    have hjZ_nonneg : 0 ≤ jZ := by
      have hk_int : (a : ℤ) * (b : ℤ) - (a : ℤ) - (b : ℤ) + 1 ≤ (k : ℤ) := by
        omega
      have hiZ_le : iZ ≤ (b : ℤ) - 1 := by omega
      have hia : iZ * (a : ℤ) ≤ ((b : ℤ) - 1) * (a : ℤ) := by
        nlinarith
      have hjb : -((b : ℤ) : ℤ) < jZ * (b : ℤ) := by
        nlinarith
      by_contra hneg
      push Not at hneg
      have hle1 : jZ ≤ -1 := by omega
      have hmul_neg : jZ * (b : ℤ) ≤ -(b : ℤ) := by nlinarith
      linarith
    refine ⟨iZ.toNat, jZ.toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hiZ_nonneg, Int.toNat_of_nonneg hjZ_nonneg]
    exact hlin

end OMA.P_mo_173520

/-- Affirmative proof of `OMA.S_mo_173520.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_173520.main := OMA.P_mo_173520.main_proof
