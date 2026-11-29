import OMAStatements.S_mo_92710

namespace OMA.X_mo_92710

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

theorem sum_le (s : Finset ℕ) (f : ℕ → ℚ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Padic.nonarchimedean _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih ?_))
    intro i hi
    exact h i (Finset.mem_insert_of_mem hi)

theorem nat_le_one (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (n : ℤ)

theorem nat_eq_one (n : ℕ) (h0 : 0 < n) (hn : n < p) : ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact Nat.coprime_of_lt_prime h0.ne' hn hp.out

theorem bern_int : ∀ k : ℕ, k + 1 < p → ‖((bernoulli k : ℚ) : ℚ_[p])‖ ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h1 := sum_bernoulli (k + 1)
    rw [Finset.sum_range_succ] at h1
    have h2 : ((k + 1 : ℕ) : ℚ) * bernoulli k = (if k + 1 = 1 then (1 : ℚ) else 0) +
        -∑ i ∈ range k, ((k + 1).choose i : ℚ) * bernoulli i := by
      have hc : ((k + 1).choose k : ℚ) = ((k + 1 : ℕ) : ℚ) := by
        rw [Nat.choose_succ_self_right]
      rw [← hc]
      linarith
    have h3 : ((k + 1 : ℕ) : ℚ_[p]) * ((bernoulli k : ℚ) : ℚ_[p]) =
        (((if k + 1 = 1 then (1 : ℚ) else 0) : ℚ) : ℚ_[p]) +
        -∑ i ∈ range k, ((k + 1).choose i : ℚ_[p]) * ((bernoulli i : ℚ) : ℚ_[p]) := by
      have := congrArg (fun x : ℚ => (x : ℚ_[p])) h2
      rw [Rat.cast_mul, Rat.cast_add, Rat.cast_neg, Rat.cast_sum] at this
      simpa using this
    have hn : ‖((k + 1 : ℕ) : ℚ_[p])‖ = 1 := nat_eq_one (k + 1) (by omega) (by omega)
    have h4 : ‖((bernoulli k : ℚ) : ℚ_[p])‖ = ‖((k + 1 : ℕ) : ℚ_[p]) * ((bernoulli k : ℚ) : ℚ_[p])‖ := by
      rw [norm_mul, hn, one_mul]
    rw [h4, h3]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · rw [norm_neg]
      apply sum_le _ _ _ zero_le_one
      intro i hi
      rw [norm_mul]
      have hi' : i < k := Finset.mem_range.mp hi
      have := ih i hi' (by omega)
      have h5 := nat_le_one (p := p) ((k + 1).choose i)
      calc ‖(((k + 1).choose i : ℕ) : ℚ_[p])‖ * ‖((bernoulli i : ℚ) : ℚ_[p])‖ ≤ 1 * 1 :=
            mul_le_mul h5 this (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem pinv_pow_le (m : ℕ) (hm : 2 ≤ m) : ((p : ℝ)⁻¹) ^ m ≤ ((p : ℝ)⁻¹) ^ 2 := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have h2 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  exact pow_le_pow_of_le_one h0 h2 hm

theorem sum_split (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 p, j ^ n) = ∑ j ∈ range p, j ^ n + p ^ n := by
  rw [← Finset.sum_range_succ, Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  have h0 : (0 : ℕ) ^ n = 0 := zero_pow (by omega)
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]

theorem key (n : ℕ) (hn2 : 2 ≤ n) (hn : n + 1 < p) :
    ‖((∑ j ∈ Finset.Icc 1 p, j ^ n : ℕ) : ℚ_[p]) - (p : ℚ_[p]) * ((bernoulli n : ℚ) : ℚ_[p])‖
      ≤ ((p : ℝ)⁻¹) ^ 2 := by
  have hF := sum_range_pow p n
  rw [Finset.sum_range_succ] at hF
  have hc : ((n + 1).choose n : ℚ) = (n : ℚ) + 1 := by
    rw [Nat.choose_succ_self_right]; push_cast; ring
  have hlast : bernoulli n * ((n + 1).choose n : ℚ) * (p : ℚ) ^ (n + 1 - n) / ((n : ℚ) + 1)
      = (p : ℚ) * bernoulli n := by
    have h1 : n + 1 - n = 1 := by omega
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [hc, h1]
    field_simp
  rw [hlast] at hF
  have hQ : ((∑ j ∈ Finset.Icc 1 p, j ^ n : ℕ) : ℚ) - (p : ℚ) * bernoulli n =
      ∑ i ∈ range n, bernoulli i * ((n + 1).choose i : ℚ) * (p : ℚ) ^ (n + 1 - i) / ((n : ℚ) + 1)
        + (p : ℚ) ^ n := by
    rw [sum_split n (by omega)]
    push_cast
    rw [hF]
    ring
  have hP : ((∑ j ∈ Finset.Icc 1 p, j ^ n : ℕ) : ℚ_[p]) - (p : ℚ_[p]) * ((bernoulli n : ℚ) : ℚ_[p]) =
      ∑ i ∈ range n, ((bernoulli i : ℚ) : ℚ_[p]) * ((n + 1).choose i : ℚ_[p]) *
        (p : ℚ_[p]) ^ (n + 1 - i) / (((n + 1 : ℕ) : ℚ_[p])) + (p : ℚ_[p]) ^ n := by
    have := congrArg (fun x : ℚ => (x : ℚ_[p])) hQ
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_one] at this
    rw [this]
    push_cast
    rfl
  rw [hP]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · apply sum_le _ _ _ (by positivity)
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    rw [norm_div, norm_mul, norm_mul, norm_pow, Padic.norm_p,
      nat_eq_one (p := p) (n + 1) (by omega) hn, div_one]
    have hb := bern_int (p := p) i (by omega)
    have hch := nat_le_one (p := p) ((n + 1).choose i)
    have hpw := pinv_pow_le (p := p) (n + 1 - i) (by omega)
    have h0 : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ (n + 1 - i) := by positivity
    calc ‖((bernoulli i : ℚ) : ℚ_[p])‖ * ‖(((n + 1).choose i : ℕ) : ℚ_[p])‖ * ((p : ℝ)⁻¹) ^ (n + 1 - i)
        ≤ 1 * 1 * ((p : ℝ)⁻¹) ^ (n + 1 - i) := by
          apply mul_le_mul_of_nonneg_right _ h0
          exact mul_le_mul hb hch (norm_nonneg _) zero_le_one
      _ ≤ ((p : ℝ)⁻¹) ^ 2 := by rw [one_mul, one_mul]; exact hpw
  · rw [norm_pow, Padic.norm_p]
    exact pinv_pow_le n hn2

theorem cast_mul_den (q : ℚ) :
    (q : ℚ_[p]) * ((q.den : ℕ) : ℚ_[p]) = ((q.num : ℤ) : ℚ_[p]) := by
  have hden : ((q.den : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  rw [Rat.cast_def, div_mul_cancel₀ _ hden]

theorem den_not_dvd (q : ℚ) (hq : ‖(q : ℚ_[p])‖ ≤ 1) : ¬ p ∣ q.den := by
  intro hd
  have h1 : ‖((q.den : ℕ) : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr hd
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hn
    have h2 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hn
    have h3 := Nat.dvd_gcd h2 hd
    rw [q.reduced.gcd_eq_one] at h3
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp h3)
  have h4 : ‖((q.num : ℤ) : ℚ_[p])‖ = 1 := by
    rcases lt_or_eq_of_le (Padic.norm_int_le_one (p := p) q.num) with h | h
    · exact absurd (Padic.norm_intCast_lt_one_iff.mp h) hnum
    · exact h
  have h5 : (q : ℚ_[p]) * ((q.den : ℕ) : ℚ_[p]) = ((q.num : ℤ) : ℚ_[p]) := by
    exact cast_mul_den q
  have h6 : ‖(q : ℚ_[p])‖ * ‖((q.den : ℕ) : ℚ_[p])‖ = 1 := by
    rw [← norm_mul, h5, h4]
  have h7 : ‖(q : ℚ_[p])‖ * ‖((q.den : ℕ) : ℚ_[p])‖ ≤ 1 * ‖((q.den : ℕ) : ℚ_[p])‖ :=
    mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  linarith

theorem core (n : ℕ) (hn2 : 2 ≤ n) (hn : n + 1 < p) :
    ((p : ℤ) ∣ (bernoulli n).num ↔ p ^ 2 ∣ ∑ j ∈ Finset.Icc 1 p, j ^ n) := by
  set S : ℕ := ∑ j ∈ Finset.Icc 1 p, j ^ n with hS
  have hB := bern_int (p := p) n hn
  have hd := den_not_dvd (bernoulli n) hB
  have hk := key (p := p) n hn2 hn
  rw [← hS] at hk
  have h5 : ((bernoulli n : ℚ) : ℚ_[p]) * (((bernoulli n).den : ℕ) : ℚ_[p]) =
      (((bernoulli n).num : ℤ) : ℚ_[p]) := by
    exact cast_mul_den (bernoulli n)
  have h6 : ((((bernoulli n).den : ℤ) * (S : ℤ) - (p : ℤ) * (bernoulli n).num : ℤ) : ℚ_[p]) =
      (((bernoulli n).den : ℕ) : ℚ_[p]) * ((S : ℚ_[p]) - (p : ℚ_[p]) * ((bernoulli n : ℚ) : ℚ_[p])) := by
    push_cast
    rw [← h5]
    ring
  have h7 : ‖((((bernoulli n).den : ℤ) * (S : ℤ) - (p : ℤ) * (bernoulli n).num : ℤ) : ℚ_[p])‖
      ≤ (p : ℝ) ^ (-(2 : ℕ) : ℤ) := by
    rw [h6, norm_mul]
    have h8 := nat_le_one (p := p) (bernoulli n).den
    have h9 : (p : ℝ) ^ (-(2 : ℕ) : ℤ) = ((p : ℝ)⁻¹) ^ 2 := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [h9]
    calc _ ≤ 1 * ((p : ℝ)⁻¹) ^ 2 := mul_le_mul h8 hk (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h10 : ((p : ℤ) ^ 2) ∣ ((bernoulli n).den : ℤ) * (S : ℤ) - (p : ℤ) * (bernoulli n).num :=
    (Padic.norm_int_le_pow_iff_dvd _ 2).mp h7
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hcop : IsCoprime ((p : ℤ) ^ 2) ((bernoulli n).den : ℤ) := by
    have h11 : Nat.Coprime (p ^ 2) (bernoulli n).den :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hd)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr h11
  constructor
  · rintro ⟨c, hc⟩
    have h12 : ((p : ℤ) ^ 2) ∣ ((bernoulli n).den : ℤ) * (S : ℤ) := by
      have h13 : ((bernoulli n).den : ℤ) * (S : ℤ) =
          (((bernoulli n).den : ℤ) * (S : ℤ) - (p : ℤ) * (bernoulli n).num) + (p : ℤ) ^ 2 * c := by
        rw [hc]; ring
      rw [h13]
      exact dvd_add h10 (dvd_mul_right _ _)
    have h14 : ((p : ℤ) ^ 2) ∣ (S : ℤ) := hcop.dvd_of_dvd_mul_left h12
    exact_mod_cast h14
  · intro hS2
    have h14 : ((p : ℤ) ^ 2) ∣ (S : ℤ) := by exact_mod_cast hS2
    have h15 : ((p : ℤ) ^ 2) ∣ (p : ℤ) * (bernoulli n).num := by
      have h13 : (p : ℤ) * (bernoulli n).num =
          ((bernoulli n).den : ℤ) * (S : ℤ) -
            (((bernoulli n).den : ℤ) * (S : ℤ) - (p : ℤ) * (bernoulli n).num) := by ring
      rw [h13]
      exact dvd_sub (dvd_mul_of_dvd_right h14 _) h10
    rw [pow_two] at h15
    exact Int.dvd_of_mul_dvd_mul_left hp0 h15

end OMA.X_mo_92710

theorem OMA.solution : type_of% @OMA.S_mo_92710.main := by
  intro p hp h3
  have : Fact p.Prime := ⟨hp⟩
  unfold OMA.S_mo_92710.Irregular
  constructor
  · rintro ⟨k, hk1, hk2, hk3, hk4⟩
    exact ⟨k, hk1, hk2, hk3, (OMA.X_mo_92710.core k hk2 (by omega)).mp hk4⟩
  · rintro ⟨k, hk1, hk2, hk3, hk4⟩
    exact ⟨k, hk1, hk2, hk3, (OMA.X_mo_92710.core k hk2 (by omega)).mpr hk4⟩
