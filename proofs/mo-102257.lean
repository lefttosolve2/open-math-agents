import OMAStatements.S_mo_102257
import Mathlib

namespace OMA.P_mo_102257
open Polynomial

theorem per (f : ℚ[X]) (Y : ℤ → ℤ) (hY : ∀ x : ℤ, f.eval (x:ℚ) = Y x) (q : ℕ) (hq : q.Prime) :
    ∃ N : ℕ, ∀ x : ℤ, (q:ℤ) ∣ Y (x + (q:ℤ)^N) - Y x := by
  obtain ⟨b, hbm, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  set g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbm
  have hev : ∀ z : ℤ, g.eval z = b * Y z := by
    intro z
    have := congrArg (fun p => p.eval (z:ℚ)) hb
    simp only [eval_intCast_map, hY, algebraMap_int_eq, eq_intCast, zsmul_eq_mul, eval_mul,
      eval_intCast] at this
    simp only [Int.cast_id] at this
    exact_mod_cast this
  refine ⟨b.natAbs, fun x => ?_⟩
  have h1 := sub_dvd_eval_sub (x + (q:ℤ)^b.natAbs) x g
  rw [hev, hev, add_sub_cancel_left, ← mul_sub] at h1
  by_contra hnd
  have hpq : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  have hc : IsCoprime ((q:ℤ)^b.natAbs) (Y (x + (q:ℤ)^b.natAbs) - Y x) :=
    ((Prime.coprime_iff_not_dvd hpq).mpr hnd).pow_left
  have h2 := hc.dvd_of_dvd_mul_right h1
  have h3 : q ^ b.natAbs ∣ b.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h2
    simpa [Int.natAbs_pow] using this
  have h4 := Nat.le_of_dvd (Int.natAbs_pos.mpr hb0) h3
  have h5 := Nat.lt_pow_self (n := b.natAbs) hq.one_lt
  omega

theorem iter {α : Type*} (P : ℤ → α) (h : ℤ) (hP : ∀ x, P (x + h) = P x) :
    ∀ j x, P (x + h * j) = P x := by
  intro j
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih => intro x; rw [mul_add, mul_one, ← add_assoc, hP, ih]
  | pred j ih =>
    intro x
    have := hP (x + h * (-(j:ℤ) - 1))
    rw [← this, add_assoc, ← mul_add_one, sub_add_cancel, ih]

theorem key (n m : ℕ) (hn : 1 < n)
    (h : ∀ a : ℕ → ℤ, ∃ f : Polynomial ℚ, ∀ x : ℤ, ∃ y : ℤ,
      f.eval (x : ℚ) = (y : ℚ) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ n → x ≡ (i : ℤ) [ZMOD (n : ℤ)] → y ≡ a i [ZMOD (m : ℤ)])
    (q : ℕ) (hq : q.Prime) (hqm : q ∣ m) : ∃ k, n = q ^ k := by
  by_contra hne
  obtain ⟨f, hf⟩ := h (fun i => if i = 1 then 0 else 1)
  choose Y hY1 hY2 using hf
  obtain ⟨N, hN⟩ := per f Y hY1 q hq
  have := Fact.mk hq
  let P : ℤ → ZMod q := fun x => ((Y x : ℤ) : ZMod q)
  have hqm' : (q:ℤ) ∣ (m:ℤ) := Int.natCast_dvd_natCast.mpr hqm
  have hPq : ∀ x, P (x + (q:ℤ)^N) = P x := by
    intro x
    simp only [P]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := hN x
    rw [← dvd_neg, neg_sub] at this
    exact this
  -- residue representative
  have hrep : ∀ x : ℤ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x ≡ (i:ℤ) [ZMOD (n:ℤ)] := by
    intro x
    have hn0 : (0:ℤ) < n := by exact_mod_cast (by omega : 0 < n)
    have h0 := Int.emod_nonneg (x - 1) hn0.ne'
    have h1 := Int.emod_lt_of_pos (x - 1) hn0
    refine ⟨((x-1) % n).toNat + 1, by omega, by omega, ?_⟩
    have h2 : (((((x-1) % n).toNat + 1 : ℕ)) : ℤ) = (x - 1) % n + 1 := by
      push_cast; rw [Int.toNat_of_nonneg h0]
    rw [h2]
    have h3 := (Int.mod_modEq (x - 1) n).symm
    have h4 := Int.ModEq.add_right 1 h3
    simpa using h4
  have hPn : ∀ x, P (x + n) = P x := by
    intro x
    obtain ⟨i, hi1, hi2, hi3⟩ := hrep x
    have e1 := hY2 x i hi1 hi2 hi3
    have e2 := hY2 (x + n) i hi1 hi2 (by
      have : x + n ≡ x [ZMOD (n:ℤ)] := by simp [Int.ModEq]
      exact this.trans hi3)
    have e3 : Y (x + n) ≡ Y x [ZMOD (q:ℤ)] := (e2.trans e1.symm).of_dvd hqm'
    simp only [P]
    exact (ZMod.intCast_eq_intCast_iff' _ _ _).mpr e3
  set g := Nat.gcd n (q ^ N) with hg
  have hgz : (g:ℤ) = n * Int.gcdA n ((q:ℤ)^N) + (q:ℤ)^N * Int.gcdB n ((q:ℤ)^N) := by
    rw [← Int.gcd_eq_gcd_ab]
    rw [hg, ← Nat.cast_pow, Int.gcd_natCast_natCast]
  have hPg : ∀ x, P (x + g) = P x := by
    intro x
    rw [hgz, ← add_assoc, iter P _ hPq, iter P _ hPn]
  obtain ⟨k, hk, hgk⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right n (q ^ N))
  have hgn : g ∣ n := Nat.gcd_dvd_left n _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgle := Nat.le_of_dvd (by omega) hgn
  have hgne : g ≠ n := fun e => hne ⟨k, e ▸ hgk⟩
  have hA : P 1 = 0 := by
    have := hY2 1 1 le_rfl (by omega) (by simp)
    simp only [P]
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (this.of_dvd hqm')
    simpa using this
  have hB : P (1 + g) = 1 := by
    have := hY2 (1 + g) (1 + g) (by omega) (by omega) (by push_cast; rfl)
    simp only [P]
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (this.of_dvd hqm')
    simpa [show g ≠ 0 by omega] using this
  rw [hPg, hA] at hB
  exact zero_ne_one hB

end OMA.P_mo_102257

open OMA.P_mo_102257 in
theorem OMA.solution : type_of% @OMA.S_mo_102257.main := by
  intro n m hn hm h
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨k, hk⟩ := key n m hn h q hq hqm
  refine ⟨q, k, m.primeFactorsList.length, hq, hk, ?_⟩
  apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
  intro d hd hdm
  obtain ⟨k', hk'⟩ := key n m hn h d hd hdm
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have : q ∣ d ^ k' := by rw [← hk', hk]; exact dvd_pow_self q hk0
  exact ((Nat.prime_dvd_prime_iff_eq hq hd).mp (hq.dvd_of_dvd_pow this)).symm
