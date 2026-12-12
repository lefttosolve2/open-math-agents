import OMAStatements.S_mo_510652

/-!
The composite factorial argument follows the proof in PR 176127. A primitive
root of unity converts the factorial residue into a prime indicator.
-/

open Complex Finset

namespace OMA.Laurent

private theorem pair_dvd (x y m : ℕ) (hx : 0 < x) (hxy : x < y) (hy : y ≤ m) :
    x * y ∣ m.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial hy)
  rw [← Nat.mul_factorial_pred (by omega : y ≠ 0), mul_comm x y]
  exact Nat.mul_dvd_mul_left y (Nat.dvd_factorial hx (by omega))

private theorem composite_dvd (k : ℕ) (hk : 5 ≤ k) (hp : ¬ k.Prime) :
    k ∣ (k - 1).factorial := by
  obtain ⟨a, ⟨b, rfl⟩, ha, hab⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  have hb : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  rcases lt_trichotomy a b with h | rfl | h
  · have hmul := Nat.mul_le_mul_right b ha
    exact pair_dvd a b _ (by omega) h (by omega)
  · have ha3 : 3 ≤ a := by nlinarith
    have hmul := Nat.mul_le_mul_right a ha3
    exact (Nat.mul_dvd_mul_left a (dvd_mul_left a 2)).trans
      (pair_dvd a (2 * a) _ (by omega) (by omega) (by omega))
  · have hmul := Nat.mul_le_mul_left a hb
    simpa [mul_comm b a] using pair_dvd b a (a * b - 1) (by omega) h (by omega)

private noncomputable def term (k : ℕ) : ℂ :=
  (exp (2 * Real.pi * I * ((k - 1).factorial : ℂ) / k) - 1) /
    (exp (-2 * Real.pi * I / k) - 1)

private theorem term_eq (k : ℕ) (hk : 5 ≤ k) :
    term k = if k.Prime then 1 else 0 := by
  let θ : ℂ := 2 * Real.pi * I / k
  have root : IsPrimitiveRoot (exp θ) k := isPrimitiveRoot_exp _ (by omega)
  have harg : 2 * (Real.pi : ℂ) * I * ((k - 1).factorial : ℂ) / k =
      ((k - 1).factorial : ℂ) * θ := by
    dsimp [θ]
    ring
  have hneg : -(2 : ℂ) * Real.pi * I / k = -θ := by simp [θ, neg_div]
  rw [term, harg, exp_nat_mul, hneg, exp_neg]
  by_cases hp : k.Prime
  · have hd : k ∣ (k - 1).factorial + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, Nat.cast_one, (Nat.prime_iff_fac_equiv_neg_one (by omega)).mp hp,
        neg_add_cancel]
    have hpow := (root.pow_eq_one_iff_dvd _).mpr hd
    rw [pow_succ, mul_eq_one_iff_eq_inv₀ (exp_ne_zero θ)] at hpow
    rw [if_pos hp, hpow, div_self]
    simpa [sub_eq_zero] using root.ne_one (by omega)
  · rw [if_neg hp, (root.pow_eq_one_iff_dvd _).mpr (composite_dvd k hk hp), sub_self, zero_div]

end OMA.Laurent

open OMA.Laurent in
theorem OMA.solution : type_of% @OMA.S_mo_510652.main := by
  intro n hn
  change (Nat.primeCounting n : ℂ) = 2 + ∑ k ∈ Icc 5 n, term k
  have hsum : (∑ k ∈ Icc 5 n, term k) = ∑ k ∈ Icc 5 n, if k.Prime then 1 else 0 :=
    sum_congr rfl fun k hk => term_eq k (mem_Icc.mp hk).1
  have hset : n.primesLE = {2, 3} ∪ ((Icc 5 n).filter Nat.Prime) := by
    ext k
    simp only [Nat.mem_primesLE, mem_union, mem_insert, mem_singleton, mem_filter, mem_Icc]
    rcases lt_or_ge k 5 with hk | hk
    · interval_cases k <;> norm_num <;> omega
    · have h2 : k ≠ 2 := by omega
      have h3 : k ≠ 3 := by omega
      simp [h2, h3, hk]
  have hdis : Disjoint ({2, 3} : Finset ℕ) ((Icc 5 n).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro k h₁ h₂
    have hk := (mem_Icc.mp (mem_filter.mp h₂).1).1
    simp at h₁
    omega
  rw [hsum, sum_boole, ← Nat.primesLE_card_eq_primeCounting, hset, card_union_of_disjoint hdis,
    Nat.cast_add]
  norm_num
