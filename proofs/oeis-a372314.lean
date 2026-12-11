import OMAStatements.S_oeis_a372314
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

namespace OMA.P_oeis_a372314

open OMA.S_oeis_a372314

private lemma prove_a372314 (n : ℕ) (hn : 1 ≤ n) (hdet : (sunJacobiMatrix (2 * n)).det ≠ 0) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = 4 * n + 1 := by
  by_contra hnsq
  set m := 4 * n + 1
  have hnsq' : ¬ ∃ x y : ℕ, m = x ^ 2 + y ^ 2 := fun ⟨x, y, h⟩ => hnsq ⟨x, y, h.symm⟩
  rw [Nat.eq_sq_add_sq_iff] at hnsq'; push Not at hnsq'
  obtain ⟨p, hp_mem, hp4, hne⟩ := hnsq'
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k0, hk0⟩ : Odd (padicValNat p m) := Nat.not_even_iff_odd.mp hne
  set e := padicValNat p m
  obtain ⟨r, hr⟩ : p ^ e ∣ m := by
    rw [show e = m.factorization p from (Nat.factorization_def m hp).symm]; exact Nat.ordProj_dvd m p
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hnotp_r : ¬ p ∣ r := fun ⟨t, ht⟩ => by
    have := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp
      (⟨t, by rw [hr, ht, pow_succ]; ring⟩ : p ^ (e + 1) ∣ m)
    rw [Nat.factorization_def m hp] at this; omega
  have hr4 : r % 4 = 3 := by
    have hpe : p ^ e % 4 = 3 := by
      rw [hk0, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod,
        show p ^ 2 % 4 = 1 by rw [sq, Nat.mul_mod, hp4], one_pow, hp4]; decide
    have : m % 4 = 1 := by omega
    rw [hr, Nat.mul_mod, hpe] at this; omega
  have hpr : p * r ≤ m := by rw [hr]; exact Nat.mul_le_mul_right r (Nat.le_self_pow (by omega) p)
  let N := 2 * (2 * n) - 2
  let χ := quadraticChar (ZMod p)
  let v : Fin N → ℤ := fun j =>
    if r ∣ j.val + 2 ∧ (j.val + 2) / r < p then χ (((j.val + 2) / r : ℕ) : ZMod p) else 0
  have hmul : (sunJacobiMatrix (2 * n)).mulVec v = 0 := by
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hcub : ∑ t : ZMod p, χ ((1 + 3 * t + 2 * t ^ 2) * t) = 0 := by
      have h1 : ∑ t : ZMod p, χ ((1 + 3 * t + 2 * t ^ 2) * t) = ∑ u : ZMod p, χ (u ^ 3 + 3 * u ^ 2 + 2 * u) := by
        rw [← Fintype.sum_equiv (Equiv.inv (ZMod p)) (fun u => χ ((1 + 3 * u⁻¹ + 2 * (u⁻¹) ^ 2) * u⁻¹)) _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u = 0
        · subst hu; simp
        · rw [show (1 + 3 * u⁻¹ + 2 * (u⁻¹) ^ 2) * u⁻¹ = (u ^ 2)⁻¹ ^ 2 * (u ^ 3 + 3 * u ^ 2 + 2 * u) by field_simp [hu],
            map_mul, map_pow, quadraticChar_sq_one (inv_ne_zero (pow_ne_zero 2 hu)), one_mul]
      have h2 : ∑ u : ZMod p, χ (u ^ 3 + 3 * u ^ 2 + 2 * u) = ∑ w : ZMod p, χ (w ^ 3 - w) :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun u => by congr 1; change _ = (u + 1) ^ 3 - (u + 1); ring
      have hneg1 : χ (-1) = -1 := by
        rw [quadraticChar_neg_one hchar, ZMod.card p, show (p : ZMod 4) = 3 by rw [← ZMod.natCast_mod, hp4]; rfl]; decide
      have hodd : ∑ w : ZMod p, χ (w ^ 3 - w) = -∑ w : ZMod p, χ (w ^ 3 - w) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun w => ?_
        simp only [Equiv.neg_apply]
        rw [show (-w) ^ 3 - -w = (-1) * (w ^ 3 - w) by ring, map_mul χ (-1), hneg1]; ring
      rw [h1, h2]; linarith
    ext i
    simp only [Matrix.mulVec, dotProduct, sunJacobiMatrix, Matrix.of_apply, Pi.zero_apply, v]
    set I : ℕ := i.val + 2
    set a : ZMod p := (I : ZMod p); set b : ZMod p := (r : ZMod p)
    have hb : b ≠ 0 := fun h0 => hnotp_r ((ZMod.natCast_eq_zero_iff r p).mp h0)
    have hsum : ∑ j : Fin N, jacobiSym ((I : ℤ) ^ 2 + 3 * I * ((j.val + 2 : ℕ) : ℤ) + 2 * ((j.val + 2 : ℕ) : ℤ) ^ 2) (2 * (2 * n) + 1) *
        (if r ∣ j.val + 2 ∧ (j.val + 2) / r < p then χ (((j.val + 2) / r : ℕ) : ZMod p) else 0) =
        jacobiSym ((I : ℤ) ^ 2) r * ∑ y : ZMod p, χ (a ^ 2 + 3 * a * (b * y) + 2 * (b * y) ^ 2) * χ y := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        MulChar.map_zero, mul_zero, mul_zero, zero_add]
      rw [show (∑ j : Fin N, _) = ∑ j ∈ Finset.univ.filter (fun j : Fin N => r ∣ j.val + 2 ∧ (j.val + 2) / r < p),
          jacobiSym ((I : ℤ) ^ 2 + 3 * I * ((j.val + 2 : ℕ) : ℤ) + 2 * ((j.val + 2 : ℕ) : ℤ) ^ 2) m *
          χ (((j.val + 2) / r : ℕ) : ZMod p) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => by
          rw [show 2 * (2 * n) + 1 = m by omega]; split_ifs <;> simp]
      refine Finset.sum_nbij' (fun j => (((j.val + 2) / r : ℕ) : ZMod p))
        (fun y => ⟨y.val * r - 2, by
          have : 3 ≤ r := by omega
          have : y.val * r + r ≤ p * r := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right r (ZMod.val_lt y)
          omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨⟨k, hk⟩, hlt⟩ := (Finset.mem_filter.mp hj).2
        have hd : (j.val + 2) / r = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
        refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
        have hpk := (ZMod.natCast_eq_zero_iff _ p).mp h0
        have := Nat.le_of_dvd (by rcases k with _ | k; simp at hk; omega) hpk; omega
      · intro y hy
        have hy0 : 0 < y.val := Nat.pos_of_ne_zero fun h =>
          (Finset.mem_erase.mp hy).1 (by rw [← ZMod.natCast_zmod_val y, h]; simp)
        have hylt := ZMod.val_lt y
        have h2 : y.val * r - 2 + 2 = y.val * r := by
          have : 3 ≤ r := by omega
          have : 3 ≤ y.val * r := by nlinarith
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [h2]; exact ⟨dvd_mul_left r _, by rw [Nat.mul_div_cancel _ (by omega)]; exact hylt⟩⟩
      · intro j hj
        have ⟨hdvd, hlt⟩ := (Finset.mem_filter.mp hj).2
        ext; dsimp
        rw [ZMod.val_natCast_of_lt hlt, Nat.div_mul_cancel hdvd]; omega
      · intro y hy
        have hy0 : 0 < y.val := Nat.pos_of_ne_zero fun h =>
          (Finset.mem_erase.mp hy).1 (by rw [← ZMod.natCast_zmod_val y, h]; simp)
        dsimp
        rw [show y.val * r - 2 + 2 = y.val * r by
              have : 3 ≤ r := by omega
              have : 3 ≤ y.val * r := by nlinarith
              omega,
            Nat.mul_div_cancel _ (by omega), ZMod.natCast_zmod_val]
      · intro j hj
        set k := (j.val + 2) / r
        have hk : k * r = j.val + 2 := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2.1
        have hodd_leg : ∀ z : ℤ, legendreSym p z ^ e = χ z := fun z => by
          rw [hk0]; change χ z ^ (2 * k0 + 1) = χ z
          by_cases hz : (z : ZMod p) = 0
          · rw [hz, MulChar.map_zero, zero_pow (by omega)]
          · rw [pow_succ, pow_mul, quadraticChar_sq_one hz, one_pow, one_mul]
        rw [← hk, hr, jacobiSym.mul_right' _ (pow_ne_zero e hp.ne_zero) hr0, jacobiSym.pow_right,
          ← jacobiSym.legendreSym.to_jacobiSym, hodd_leg,
          jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨-(3 * (I : ℤ) * k + 2 * (k : ℤ) ^ 2 * r), by push_cast; ring⟩ :
            ((I : ℤ) ^ 2 + 3 * I * ((k * r : ℕ) : ℤ) + 2 * ((k * r : ℕ) : ℤ) ^ 2) ≡ (I : ℤ) ^ 2 [ZMOD (r : ℤ)])]
        have hcast : (((I : ℤ) ^ 2 + 3 * I * ((k * r : ℕ) : ℤ) + 2 * ((k * r : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) =
            a ^ 2 + 3 * a * (b * (k : ZMod p)) + 2 * (b * (k : ZMod p)) ^ 2 := by push_cast; ring
        rw [hcast]; ring
    rw [hsum]
    by_cases ha : a = 0
    · rw [ha, show ∑ y : ZMod p, χ (0 ^ 2 + 3 * 0 * (b * y) + 2 * (b * y) ^ 2) * χ y = χ 2 * ∑ y : ZMod p, χ y by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y = 0
        · subst hy; simp [χ]
        · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add]
          rw [map_mul, map_pow, quadraticChar_sq_one (mul_ne_zero hb hy), mul_one],
        quadraticChar_sum_zero hchar, mul_zero, mul_zero]
    · set c : ZMod p := a * b⁻¹
      have hc : c ≠ 0 := mul_ne_zero ha (inv_ne_zero hb)
      rw [← Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun _ => rfl),
        show ∑ t : ZMod p, χ (a ^ 2 + 3 * a * (b * (Equiv.mulLeft₀ c hc) t) + 2 * (b * (Equiv.mulLeft₀ c hc) t) ^ 2) *
            χ ((Equiv.mulLeft₀ c hc) t) = χ c * ∑ t : ZMod p, χ ((1 + 3 * t + 2 * t ^ 2) * t) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          simp only [Equiv.mulLeft₀_apply]
          rw [show b * (c * t) = a * t by dsimp [c]; field_simp [hb],
            show a ^ 2 + 3 * a * (a * t) + 2 * (a * t) ^ 2 = a ^ 2 * (1 + 3 * t + 2 * t ^ 2) by ring,
            map_mul χ (a ^ 2), map_pow, quadraticChar_sq_one ha, one_mul,
            map_mul χ c, map_mul χ (1 + 3 * t + 2 * t ^ 2)]; ring,
        hcub, mul_zero, mul_zero]
  have hv0 : (sunJacobiMatrix (2 * n)).det • v = 0 := by
    simpa [Matrix.adjugate_mul, Matrix.mulVec_mulVec] using
      congrArg (sunJacobiMatrix (2 * n)).adjugate.mulVec hmul
  have h0 := congrFun hv0 ⟨r - 2, by have : 3 * r ≤ p * r := Nat.mul_le_mul_right r (by omega); omega⟩
  simp only [v, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, show r - 2 + 2 = r by omega,
    Nat.div_self (by omega : 0 < r), if_pos (⟨dvd_refl r, by omega⟩ : r ∣ r ∧ 1 < p),
    Nat.cast_one, map_one, mul_one] at h0
  exact hdet h0

end OMA.P_oeis_a372314

theorem OMA.solution : type_of% @OMA.S_oeis_a372314.main := OMA.P_oeis_a372314.prove_a372314
