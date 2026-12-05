import OMAStatements.S_mo_237817
import Mathlib

open OMA.S_mo_237817

theorem mo237817_shift_pow_apply (R : Type) [CommRing R] (n k : ℕ) (i j : Fin n) :
    (shift R n ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [shift, Matrix.of_apply]
    by_cases h : i.val + k < n
    · rw [Finset.sum_eq_single (⟨i.val + k, h⟩ : Fin n)]
      · simp only [if_true, one_mul]
        by_cases hj : j.val = i.val + k + 1
        · rw [if_pos hj, if_pos (by omega)]
        · rw [if_neg hj, if_neg (by omega)]
      · intro b _ hb
        have : b.val ≠ i.val + k := fun h' => hb (Fin.ext h')
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero, if_neg]
      · have := j.isLt
        omega
      · intro x _
        have : x.val ≠ i.val + k := by
          have := x.isLt
          omega
        simp [this]

theorem mo237817_shift_pow_eq_zero (R : Type) [CommRing R] (n k : ℕ) (h : n ≤ k) :
    shift R n ^ k = 0 := by
  ext i j
  rw [mo237817_shift_pow_apply, if_neg]
  · rfl
  · have := j.isLt
    omega

theorem mo237817_mulLeft_pow (R : Type) [CommRing R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R)
    (k : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    ((LinearMap.mulLeft R e) ^ k) X = e ^ k * X := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LinearMap.mulLeft_apply, pow_succ, mul_assoc]

theorem mo237817_neg_mulRight_pow (R : Type) [CommRing R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R)
    (k : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    ((-LinearMap.mulRight R e) ^ k) X = (-1 : R) ^ k • (X * e ^ k) := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    have h1 : X * e ^ (k + 1) = X * e * e ^ k := by rw [pow_succ', mul_assoc]
    have h2 : (-1 : R) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
    rw [pow_succ, Module.End.mul_apply, ih, h1, h2]
    simp

theorem mo237817_ad_iterate (R : Type) [CommRing R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R)
    (m : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    (ad e)^[m] X = ∑ k ∈ Finset.range (m + 1),
      (m.choose k) • ((-1 : R) ^ (m - k) • (e ^ k * X * e ^ (m - k))) := by
  have hfun : ad e = ⇑(LinearMap.mulLeft R e + -LinearMap.mulRight R e) := by
    funext X
    simp [ad, sub_eq_add_neg]
  have hc : Commute (LinearMap.mulLeft R e : Module.End R (Matrix (Fin n) (Fin n) R))
      (-LinearMap.mulRight R e) :=
    Commute.neg_right (LinearMap.commute_mulLeft_right (R := R) e e)
  rw [hfun, ← Module.End.pow_apply, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Module.End.mul_apply,
    mo237817_neg_mulRight_pow, map_smul, mo237817_mulLeft_pow, mul_assoc]

theorem mo237817_part_a (R : Type) [CommRing R] (n : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    (ad (shift R n))^[2 * n - 1] X = 0 := by
  rw [mo237817_ad_iterate]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases h : n ≤ k
  · rw [mo237817_shift_pow_eq_zero R n k h]
    simp
  · rw [mo237817_shift_pow_eq_zero R n (2 * n - 1 - k) (by omega)]
    simp

theorem mo237817_part_two (n p : ℕ) (hp : p.Prime) (hnp : n ≤ p)
    (X : Matrix (Fin n) (Fin n) (ZMod p)) :
    (ad (shift (ZMod p) n))^[p] X = 0 := by
  rw [mo237817_ad_iterate]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases h0 : k = 0
  · subst h0
    rw [Nat.sub_zero, mo237817_shift_pow_eq_zero _ n p hnp]
    simp
  by_cases hkp : k = p
  · subst hkp
    rw [mo237817_shift_pow_eq_zero _ n k hnp]
    simp
  have hdvd : p ∣ p.choose k := hp.dvd_choose_self h0 (by omega)
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_smul]

theorem mo237817_mul_single_mul (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R)
    (i j a b : Fin n) :
    (A * Matrix.single i j (1 : R) * B) a b = A a i * B j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro x _ hx
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]
  · simp

theorem mo237817_part_b (n : ℕ) (hn : 2 ≤ n) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 ∧ (ad (shift ℚ n))^[2 * n - 2] X ≠ 0 := by
  have h0 : 0 < n := by omega
  have h1 : n - 1 < n := by omega
  refine ⟨Matrix.single (⟨n - 1, h1⟩ : Fin n) (⟨0, h0⟩ : Fin n) (1 : ℚ), ?_, ?_⟩
  · apply Matrix.trace_single_eq_of_ne
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [mo237817_ad_iterate, Finset.sum_eq_single (n - 1)]
    · intro h
      have h2 := congrFun (congrFun h (⟨0, h0⟩ : Fin n)) (⟨n - 1, h1⟩ : Fin n)
      have e1 : 2 * n - 2 - (n - 1) = n - 1 := by omega
      rw [e1] at h2
      simp only [Matrix.smul_apply, Matrix.zero_apply, mo237817_mul_single_mul,
        mo237817_shift_pow_apply] at h2
      simp at h2
      have h3 : 0 < (2 * n - 2).choose (n - 1) := Nat.choose_pos (by omega)
      omega
    · intro k hk hkn
      rw [Finset.mem_range] at hk
      by_cases h : n ≤ k
      · rw [mo237817_shift_pow_eq_zero ℚ n k h]
        simp
      · rw [mo237817_shift_pow_eq_zero ℚ n (2 * n - 2 - k) (by omega)]
        simp
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  refine ⟨fun n hn => ⟨fun X _ => mo237817_part_a ℚ n X, mo237817_part_b n hn⟩, ?_⟩
  intro n p _ hp hnp X _
  exact mo237817_part_two n p hp hnp X
