import OMAReductions.R_OeisA71524_conjecture2_R1
import Mathlib

-- Proof of OeisA71524.conjecture2.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `OeisA71524.conjecture2.R1.H1`

1. Proves that whenever `i.val % 2 = j.val % 2` and `(i.val ≠ 0 ∨ j.val ≠ 0)`,
   `(i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m)` is even and strictly greater than `2`, hence
   composite.
2. Maps the integer matrix `M` to `ℚ` (`Int.castRingHom ℚ`) and uses `Matrix.isUnit_iff_isUnit_det`
   together with `Matrix.mulVec_injective_iff_isUnit` to establish the exact equivalence between
   `generalDet m n ≠ 0` and triviality of the rational kernel.
-/

namespace OMA.P_OeisA71524_conjecture2_R1_H1

open Matrix OeisA71524

private lemma not_prime_same_parity {m n : ℕ} {i j : Fin n}
    (hpar : i.val % 2 = j.val % 2) (hne : i.val ≠ 0 ∨ j.val ≠ 0) :
    ¬ ((i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m)).Prime := by
  have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hpow_mod : ∀ x : ℕ, (x + 1) ^ (2 ^ m) % 2 = (x + 1) % 2 := by
    intro x
    rcases Nat.even_or_odd (x + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hdvd : 2 ∣ (x + 1) ^ (2 ^ m) :=
        dvd_trans ⟨q, by omega⟩ (dvd_pow_self _ (by omega))
      omega
    · have hodd : Odd ((x + 1) ^ (2 ^ m)) := Odd.pow ⟨q, hq⟩
      obtain ⟨r, hr⟩ := hodd
      omega
  have heven : 2 ∣ (i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m) := by
    have h1 := hpow_mod i.val
    have h2 := hpow_mod j.val
    omega
  have hgt2 : 2 < (i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m) := by
    have hi1 : 1 ≤ (i.val + 1) ^ (2 ^ m) := Nat.one_le_pow _ _ (by omega)
    have hj1 : 1 ≤ (j.val + 1) ^ (2 ^ m) := Nat.one_le_pow _ _ (by omega)
    rcases hne with hi | hj
    · have hi2 : 2 ≤ (i.val + 1) ^ (2 ^ m) :=
        calc 2 ≤ i.val + 1 := by omega
          _ = (i.val + 1) ^ 1 := (pow_one _).symm
          _ ≤ (i.val + 1) ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) hpow_pos
      omega
    · have hj2 : 2 ≤ (j.val + 1) ^ (2 ^ m) :=
        calc 2 ≤ j.val + 1 := by omega
          _ = (j.val + 1) ^ 1 := (pow_one _).symm
          _ ≤ (j.val + 1) ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) hpow_pos
      omega
  intro hp
  rcases (Nat.dvd_prime hp).mp heven with h1 | h2 <;> omega

theorem proof : OMA.R_OeisA71524_conjecture2_R1.H1 := by
  refine ⟨fun m n i j hpar hne => not_prime_same_parity hpar hne, fun m n => ?_⟩
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if ((i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m)).Prime then 1 else 0
  let MQ : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
  have hdet_eq : MQ.det = (generalDet m n : ℚ) := by
    unfold generalDet
    exact (RingHom.map_det (Int.castRingHom ℚ) M).symm
  have hiff1 : generalDet m n ≠ 0 ↔ IsUnit MQ.det := by
    rw [isUnit_iff_ne_zero, hdet_eq, Int.cast_ne_zero]
  have hiff2 : IsUnit MQ.det ↔ Function.Injective MQ.mulVec := by
    rw [← Matrix.isUnit_iff_isUnit_det, Matrix.mulVec_injective_iff_isUnit]
  have hMQ : ∀ i j : Fin n, MQ i j =
      if ((i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m)).Prime then (1 : ℚ) else 0 := by
    intro i j
    change (Int.castRingHom ℚ) (M i j) = _
    dsimp [M]
    split_ifs <;> simp
  rw [hiff1, hiff2]
  constructor
  · intro hinj v hv
    apply hinj
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hMQ, mul_zero, Finset.sum_const_zero]
    exact hv i
  · intro hker u v huv
    have hdiff : u - v = 0 := by
      apply hker
      intro i
      have hi := congrFun huv i
      have hsub : (MQ *ᵥ (u - v)) i = 0 := by
        rw [Matrix.mulVec_sub, Pi.sub_apply, hi, sub_self]
      simp only [Matrix.mulVec, dotProduct, hMQ] at hsub
      exact hsub
    exact sub_eq_zero.mp hdiff

end OMA.P_OeisA71524_conjecture2_R1_H1

theorem OMA.solution : OMA.R_OeisA71524_conjecture2_R1.H1 :=
  OMA.P_OeisA71524_conjecture2_R1_H1.proof
