import OMAStatements.S_oeis_a384267
import Mathlib

/-!
# Proof of OEIS A384267: Hanna's parity conjecture (C.1)

We prove:
1. Existence of `A : PowerSeries ℤ` satisfying `IsGF A`, constructed recursively together with
   `Q = invOfUnit (A ^ 2) 1`.
2. For any `A` satisfying `IsGF A` and any `n ≥ 1`,
   `coeff n A % 2 = ((Nat.choose (3 * n - 1) n / (3 * n - 1) : ℕ) : ℤ) % 2`,
   via formal Lagrange inversion in `LaurentSeries ℚ` on `Z = X * (1 + Z) ^ 3`, yielding
   `C ^ 3 = C ^ 2 - X` for `C = (1 + Z)⁻¹`, and uniqueness of the solution to `P ^ 3 = P ^ 2 + X`
   with constant term `1` in `PowerSeries (ZMod 2)`.
-/

namespace OMA.A384267Proof

open OMA.S_oeis_a384267 PowerSeries

section Existence

private def aqPair : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 =>
    let aNext : ℤ := |(aqPair n).2|
    let aVal (i : ℕ) : ℤ := if _h : i < n + 1 then (aqPair i).1 else aNext
    let qNext : ℤ :=
      - ∑ k ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (k + 2), aVal i * aVal (k + 1 - i)) * (aqPair (n - k)).2
    (aNext, qNext)

private noncomputable def aSeries : PowerSeries ℤ :=
  mk (fun n => (aqPair n).1)

private noncomputable def qSeries : PowerSeries ℤ :=
  mk (fun n => (aqPair n).2)

private lemma coeff_aSeries_sq (m : ℕ) :
    coeff m (aSeries ^ 2) =
      ∑ i ∈ Finset.range (m + 1), (aqPair i).1 * (aqPair (m - i)).1 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [aSeries]

private lemma aSeries_sq_mul_qSeries : aSeries ^ 2 * qSeries = 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, map_one]
    simp [aSeries, qSeries, aqPair]
  | succ n =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    have h0 : coeff 0 (aSeries ^ 2) = 1 := by
      simp [coeff_aSeries_sq, aqPair]
    rw [h0, one_mul, Nat.sub_zero, coeff_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hq : coeff (n + 1) qSeries = (aqPair (n + 1)).2 := by simp [qSeries]
    rw [hq]
    have hsum :
        ∑ k ∈ Finset.range (n + 1), coeff (k + 1) (aSeries ^ 2) * coeff (n + 1 - (k + 1)) qSeries =
        ∑ k ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (k + 2),
            (if _h : i < n + 1 then (aqPair i).1 else |(aqPair n).2|) *
            (if _h : k + 1 - i < n + 1 then (aqPair (k + 1 - i)).1 else |(aqPair n).2|)) *
          (aqPair (n - k)).2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [coeff_aSeries_sq, Nat.add_sub_add_right]
      have hq' : coeff (n - k) qSeries = (aqPair (n - k)).2 := by simp [qSeries]
      rw [hq']
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hval : ∀ j ≤ n + 1,
          (aqPair j).1 = (if _h : j < n + 1 then (aqPair j).1 else |(aqPair n).2|) := by
        intro j hj
        by_cases hlt : j < n + 1
        · simp [hlt]
        · have heq : j = n + 1 := by omega
          subst heq
          simp [aqPair]
      exact congrArg₂ (· * ·) (hval i (by omega)) (hval (k + 1 - i) (by omega))
    rw [hsum]
    have hdef : (aqPair (n + 1)).2 =
        - ∑ k ∈ Finset.range (n + 1),
            (∑ i ∈ Finset.range (k + 2),
              (if _h : i < n + 1 then (aqPair i).1 else |(aqPair n).2|) *
              (if _h : k + 1 - i < n + 1 then (aqPair (k + 1 - i)).1 else |(aqPair n).2|)) *
            (aqPair (n - k)).2 := by
      simp [aqPair]
    rw [hdef, add_neg_cancel]

private lemma qSeries_eq_invOfUnit : qSeries = invOfUnit (aSeries ^ 2) 1 := by
  have h1 : aSeries ^ 2 * invOfUnit (aSeries ^ 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit (aSeries ^ 2) 1 (by simp [aSeries, aqPair])
  calc
    qSeries = qSeries * 1 := (mul_one _).symm
    _ = qSeries * (aSeries ^ 2 * invOfUnit (aSeries ^ 2) 1) := by rw [h1]
    _ = (aSeries ^ 2 * qSeries) * invOfUnit (aSeries ^ 2) 1 := by ring
    _ = invOfUnit (aSeries ^ 2) 1 := by rw [aSeries_sq_mul_qSeries, one_mul]

lemma exists_isGF : ∃ A : PowerSeries ℤ, IsGF A := by
  refine ⟨aSeries, ?_, ?_⟩
  · simp [aSeries, aqPair]
  · rw [← qSeries_eq_invOfUnit]
    ext n
    cases n with
    | zero =>
      simp [aSeries, absSeries, aqPair]
    | succ n =>
      simp [aSeries, absSeries, qSeries, aqPair, coeff_succ_X_mul]

end Existence

section Parity

private def bSeq (n : ℕ) : ℕ :=
  Nat.choose (3 * n - 1) n / (3 * n - 1)

private lemma mul_bSeq_eq_choose {n : ℕ} (hn : 1 ≤ n) :
    n * bSeq n = Nat.choose (3 * n - 2) (n - 1) := by
  have h1 : (3 * n - 1) * Nat.choose (3 * n - 2) (n - 1) = n * Nat.choose (3 * n - 1) n := by
    have h := Nat.add_one_mul_choose_eq (3 * n - 2) (n - 1)
    have h3 : 3 * n - 2 + 1 = 3 * n - 1 := by omega
    have h4 : n - 1 + 1 = n := by omega
    rw [h3, h4] at h
    linarith
  have hcop : Nat.Coprime (3 * n - 1) n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (3 * n - 1) n ∣ 3 * n - 1 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (3 * n - 1) n ∣ 3 * n := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3
    have hd3 : Nat.gcd (3 * n - 1) n ∣ 3 * n - (3 * n - 1) := Nat.dvd_sub hd2 hd1
    have hsub : 3 * n - (3 * n - 1) = 1 := by omega
    rw [hsub] at hd3
    exact Nat.dvd_one.mp hd3
  have hdvd : (3 * n - 1) ∣ Nat.choose (3 * n - 1) n := by
    refine hcop.dvd_of_dvd_mul_left ?_
    exact ⟨Nat.choose (3 * n - 2) (n - 1), by linarith⟩
  have hpos : 0 < 3 * n - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (3 * n - 1) * (n * bSeq n) = n * ((3 * n - 1) * bSeq n) := by ring
    _ = n * Nat.choose (3 * n - 1) n := by rw [bSeq, Nat.mul_div_cancel' hdvd]
    _ = (3 * n - 1) * Nat.choose (3 * n - 2) (n - 1) := h1.symm

private def zSeq : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    ∑ i : Fin (n + 1),
      ∑ j : Fin (n + 1 - i.1),
        ((if i.1 = 0 then (1 : ℚ) else 0) + zSeq i.1) *
        ((if j.1 = 0 then (1 : ℚ) else 0) + zSeq j.1) *
        ((if n - i.1 - j.1 = 0 then (1 : ℚ) else 0) + zSeq (n - i.1 - j.1))

private noncomputable def ZSeries : PowerSeries ℚ := mk zSeq
private noncomputable def WSeries : PowerSeries ℚ := 1 + ZSeries
private noncomputable def CSeries : PowerSeries ℚ := invOfUnit WSeries 1
private noncomputable def VSeries : PowerSeries ℚ := 1 - CSeries

private lemma coeff_WSeries (k : ℕ) :
    coeff k WSeries = (if k = 0 then (1 : ℚ) else 0) + zSeq k := by
  simp [WSeries, ZSeries, coeff_one]

private lemma ZSeries_eq : ZSeries = X * WSeries ^ 3 := by
  ext n
  cases n with
  | zero =>
    simp [ZSeries, zSeq]
  | succ n =>
    rw [coeff_succ_X_mul]
    have hZ : coeff (n + 1) ZSeries = zSeq (n + 1) := by simp [ZSeries]
    rw [hZ, zSeq]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      ∑ j : Fin (n + 1 - i),
        ((if i = 0 then (1 : ℚ) else 0) + zSeq i) *
        ((if j.1 = 0 then (1 : ℚ) else 0) + zSeq j.1) *
        ((if n - i - j.1 = 0 then (1 : ℚ) else 0) + zSeq (n - i - j.1)))]
    have hpow : WSeries ^ 3 = WSeries * (WSeries * WSeries) := by ring
    rw [hpow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Fin.sum_univ_eq_sum_range (fun j =>
        ((if i = 0 then (1 : ℚ) else 0) + zSeq i) *
        ((if j = 0 then (1 : ℚ) else 0) + zSeq j) *
        ((if n - i - j = 0 then (1 : ℚ) else 0) + zSeq (n - i - j))),
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    simp only [Nat.succ_eq_add_one]
    have hrange : n - i + 1 = n + 1 - i := by omega
    rw [hrange]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff_WSeries, coeff_WSeries, coeff_WSeries]
    ring

private lemma WSeries_mul_CSeries : WSeries * CSeries = 1 :=
  PowerSeries.mul_invOfUnit WSeries 1 (by simp [WSeries, ZSeries, zSeq])

private lemma CSeries_cube : CSeries ^ 3 = CSeries ^ 2 - X := by
  have hWC : WSeries * CSeries = 1 := WSeries_mul_CSeries
  have h1 : CSeries ^ 2 - CSeries ^ 3 = X := by
    calc
      CSeries ^ 2 - CSeries ^ 3 = CSeries ^ 2 * (1 - CSeries) := by ring
      _ = CSeries ^ 2 * (WSeries * CSeries - CSeries) := by rw [hWC]
      _ = CSeries ^ 3 * (WSeries - 1) := by ring
      _ = CSeries ^ 3 * ZSeries := by simp [WSeries]
      _ = CSeries ^ 3 * (X * WSeries ^ 3) := by rw [ZSeries_eq]
      _ = X * (WSeries * CSeries) ^ 3 := by ring
      _ = X := by rw [hWC]; ring
  linear_combination -h1

private noncomputable def derivL (F : LaurentSeries ℚ) : LaurentSeries ℚ where
  coeff k := (k + 1 : ℚ) * F.coeff (k + 1)
  isPWO_support' := by
    have hsub : Function.support (fun k : ℤ => (k + 1 : ℚ) * F.coeff (k + 1)) ⊆
        (fun k : ℤ => k - 1) '' F.support := by
      intro k hk
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hk
      exact ⟨k + 1, hk.2, by ring⟩
    exact (F.isPWO_support.image_of_monotone (fun a b hab => sub_le_sub_right hab 1)).mono hsub

private lemma derivL_coeff (F : LaurentSeries ℚ) (k : ℤ) :
    (derivL F).coeff k = (k + 1 : ℚ) * F.coeff (k + 1) := rfl

private lemma coeff_neg_one_derivL (F : LaurentSeries ℚ) :
    (derivL F).coeff (-1) = 0 := by
  rw [derivL_coeff]
  norm_num

private lemma derivL_add (F G : LaurentSeries ℚ) :
    derivL (F + G) = derivL F + derivL G := by
  ext k
  simp [derivL_coeff, mul_add]

private lemma derivL_sub (F G : LaurentSeries ℚ) :
    derivL (F - G) = derivL F - derivL G := by
  ext k
  simp [derivL_coeff, mul_sub]

private lemma derivL_one : derivL (1 : LaurentSeries ℚ) = 0 := by
  ext k
  rw [derivL_coeff, HahnSeries.coeff_one]
  by_cases h : k + 1 = 0
  · have hk : (k + 1 : ℚ) = 0 := by exact_mod_cast h
    simp [hk]
  · simp [h]

private lemma derivL_mul (F G : LaurentSeries ℚ) :
    derivL (F * G) = derivL F * G + F * derivL G := by
  ext k
  rw [derivL_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_add,
      HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  let S := Finset.antidiagonal F.isPWO_support G.isPWO_support (k + 1)
  let S1 := Finset.antidiagonal (derivL F).isPWO_support G.isPWO_support k
  let S2 := Finset.antidiagonal F.isPWO_support (derivL G).isPWO_support k
  have h1 :
      ∑ x ∈ S1, (derivL F).coeff x.1 * G.coeff x.2 =
      ∑ x ∈ S, (x.1 : ℚ) * F.coeff x.1 * G.coeff x.2 := by
    refine Finset.sum_bij_ne_zero (fun x _ _ => (x.1 + 1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx _
      rw [Finset.mem_antidiagonal] at hx ⊢
      obtain ⟨hx1, hx2, hx3⟩ := hx
      rw [HahnSeries.mem_support, derivL_coeff, ne_eq, mul_eq_zero, not_or] at hx1
      exact ⟨hx1.2, hx2, by omega⟩
    · intro x _ _ y _ _ hxy
      rcases x with ⟨x1, x2⟩
      rcases y with ⟨y1, y2⟩
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (by omega) hxy.2
    · intro y hy hy0
      rw [Finset.mem_antidiagonal] at hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have hy1_ne : (y.1 : ℚ) ≠ 0 := by
        intro h0
        apply hy0
        simp [h0]
      have hmem : (y.1 - 1, y.2) ∈ S1 := by
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, hy2, by omega⟩
        rw [HahnSeries.mem_support, derivL_coeff]
        have hsub : y.1 - 1 + 1 = y.1 := by omega
        rw [hsub]
        have hcast : ((y.1 - 1 : ℤ) : ℚ) + 1 = (y.1 : ℚ) := by push_cast; ring
        rw [hcast]
        exact mul_ne_zero hy1_ne hy1
      refine ⟨(y.1 - 1, y.2), hmem, ?_, ?_⟩
      · intro h0
        apply hy0
        have hsub : y.1 - 1 + 1 = y.1 := by omega
        have hcast : ((y.1 - 1 : ℤ) : ℚ) + 1 = (y.1 : ℚ) := by push_cast; ring
        simpa [derivL_coeff, hsub, hcast] using h0
      · exact Prod.ext (by omega) rfl
    · intro x _ _
      simp [derivL_coeff]
  have h2 :
      ∑ x ∈ S2, F.coeff x.1 * (derivL G).coeff x.2 =
      ∑ x ∈ S, F.coeff x.1 * ((x.2 : ℚ) * G.coeff x.2) := by
    refine Finset.sum_bij_ne_zero (fun x _ _ => (x.1, x.2 + 1)) ?_ ?_ ?_ ?_
    · intro x hx _
      rw [Finset.mem_antidiagonal] at hx ⊢
      obtain ⟨hx1, hx2, hx3⟩ := hx
      rw [HahnSeries.mem_support, derivL_coeff, ne_eq, mul_eq_zero, not_or] at hx2
      exact ⟨hx1, hx2.2, by omega⟩
    · intro x _ _ y _ _ hxy
      rcases x with ⟨x1, x2⟩
      rcases y with ⟨y1, y2⟩
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1 (by omega)
    · intro y hy hy0
      rw [Finset.mem_antidiagonal] at hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have hy2_ne : (y.2 : ℚ) ≠ 0 := by
        intro h0
        apply hy0
        simp [h0]
      have hmem : (y.1, y.2 - 1) ∈ S2 := by
        rw [Finset.mem_antidiagonal]
        refine ⟨hy1, ?_, by omega⟩
        rw [HahnSeries.mem_support, derivL_coeff]
        have hsub : y.2 - 1 + 1 = y.2 := by omega
        rw [hsub]
        have hcast : ((y.2 - 1 : ℤ) : ℚ) + 1 = (y.2 : ℚ) := by push_cast; ring
        rw [hcast]
        exact mul_ne_zero hy2_ne hy2
      refine ⟨(y.1, y.2 - 1), hmem, ?_, ?_⟩
      · intro h0
        apply hy0
        have hsub : y.2 - 1 + 1 = y.2 := by omega
        have hcast : ((y.2 - 1 : ℤ) : ℚ) + 1 = (y.2 : ℚ) := by push_cast; ring
        simpa [derivL_coeff, hsub, hcast] using h0
      · exact Prod.ext rfl (by omega)
    · intro x _ _
      simp [derivL_coeff]
  change (k + 1 : ℚ) * ∑ x ∈ S, F.coeff x.1 * G.coeff x.2 =
      (∑ x ∈ S1, (derivL F).coeff x.1 * G.coeff x.2) +
      (∑ x ∈ S2, F.coeff x.1 * (derivL G).coeff x.2)
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have hsum : (k + 1 : ℚ) = (x.1 : ℚ) + (x.2 : ℚ) := by
    exact_mod_cast hx.2.2.symm
  rw [hsum]
  ring

private lemma derivL_pow (F : LaurentSeries ℚ) (n : ℕ) :
    derivL (F ^ n) = (n : ℚ) • (F ^ (n - 1) * derivL F) := by
  induction n with
  | zero =>
    simp [derivL_one]
  | succ n ih =>
    rw [pow_succ, derivL_mul, ih]
    cases n with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have h1 : F ^ m * derivL F * F = F ^ (m + 1) * derivL F := by ring
      rw [smul_mul_assoc, h1]
      module

private lemma derivL_inv {F : LaurentSeries ℚ} (hF : F ≠ 0) :
    derivL F⁻¹ = -(F⁻¹ ^ 2 * derivL F) := by
  have h1 : derivL (F * F⁻¹) = 0 := by rw [mul_inv_cancel₀ hF, derivL_one]
  rw [derivL_mul] at h1
  have h2 : F * derivL F⁻¹ = -(derivL F * F⁻¹) := eq_neg_of_add_eq_zero_right h1
  calc
    derivL F⁻¹ = F⁻¹ * (F * derivL F⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hF, one_mul]
    _ = F⁻¹ * -(derivL F * F⁻¹) := by rw [h2]
    _ = -(F⁻¹ ^ 2 * derivL F) := by ring

private lemma derivL_zpow {F : LaurentSeries ℚ} (hF : F ≠ 0) (k : ℤ) :
    derivL (F ^ k) = (k : ℚ) • (F ^ (k - 1) * derivL F) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [derivL_one]
    | succ m =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
      rw [derivL_pow]
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsub, zpow_natCast]
      simp
  | negSucc m =>
    rw [zpow_negSucc, derivL_inv (pow_ne_zero _ hF), derivL_pow]
    have hcast : (Int.negSucc m : ℚ) = -((m + 1 : ℕ) : ℚ) := by
      simp [Int.negSucc_eq]
    rw [hcast, neg_smul, mul_smul_comm]
    congr 2
    have hexp : Int.negSucc m - 1 = -(m + 2 : ℤ) := by omega
    rw [hexp, zpow_neg, Nat.add_sub_cancel]
    have hpow : (F ^ (m + 1))⁻¹ ^ 2 * F ^ m = (F ^ (m + 2 : ℤ))⁻¹ := by
      norm_cast
      field_simp [hF]
      ring
    rw [← mul_assoc, hpow]

private lemma toLaurent_coeff_neg_one (F : PowerSeries ℚ) :
    ((F : LaurentSeries ℚ)).coeff (-1) = 0 := by
  simp [PowerSeries.coeff_coe]

private lemma derivL_toLaurent_eq (F : PowerSeries ℚ) :
    derivL (F : LaurentSeries ℚ) =
      ((PowerSeries.derivative ℚ F : PowerSeries ℚ) : LaurentSeries ℚ) := by
  ext k
  rw [derivL_coeff]
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast]
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    have hpos1 : ¬((m : ℤ) < 0) := by omega
    have hpos2 : ¬((m : ℤ) + 1 < 0) := by omega
    have hnat1 : ((m : ℤ)).natAbs = m := by omega
    have hnat2 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [if_neg hpos1, if_neg hpos2, hnat1, hnat2, PowerSeries.coeff_derivative]
    push_cast
    ring
  | negSucc m =>
    cases m with
    | zero =>
      simp [PowerSeries.coeff_coe]
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h1]
      simp [PowerSeries.coeff_coe]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℚ) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private lemma coeff_VSeries {n : ℕ} (hn : 1 ≤ n) :
    coeff n VSeries = (bSeq n : ℚ) := by
  let ZL : LaurentSeries ℚ := (ZSeries : LaurentSeries ℚ)
  let WL : LaurentSeries ℚ := (WSeries : LaurentSeries ℚ)
  let CL : LaurentSeries ℚ := (CSeries : LaurentSeries ℚ)
  let VL : LaurentSeries ℚ := (VSeries : LaurentSeries ℚ)
  let XL : LaurentSeries ℚ := ((X : PowerSeries ℚ) : LaurentSeries ℚ)
  have hXL_eq : XL = HahnSeries.single (1 : ℤ) (1 : ℚ) := by
    ext k
    cases k with
    | ofNat m =>
      simp only [XL, PowerSeries.coeff_coe, PowerSeries.coeff_X, HahnSeries.coeff_single]
      by_cases hm : m = 1
      · subst hm; simp
      · simp [hm]
    | negSucc m =>
      simp [XL]
  have hXL_ne : XL ≠ 0 := by
    intro h
    have := congrArg (fun f : LaurentSeries ℚ => f.coeff 1) h
    simp [hXL_eq] at this
  have hWL_eq : WL = 1 + ZL := by
    simp [WL, ZL, WSeries]
  have hWL_ne : WL ≠ 0 := by
    intro h
    have := congrArg (fun f : LaurentSeries ℚ => f.coeff 0) h
    simp [WL, PowerSeries.coeff_coe, coeff_WSeries, zSeq] at this
  have hZL_eq : ZL = XL * WL ^ 3 := by
    have h := congrArg (fun f : PowerSeries ℚ => (f : LaurentSeries ℚ)) ZSeries_eq
    simpa [ZL, XL, WL] using h
  have hZL_ne : ZL ≠ 0 := by
    rw [hZL_eq]
    exact mul_ne_zero hXL_ne (pow_ne_zero 3 hWL_ne)
  have hCL_eq : CL = WL⁻¹ := by
    have h := congrArg (fun f : PowerSeries ℚ => (f : LaurentSeries ℚ)) WSeries_mul_CSeries
    simp only [map_mul, map_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hVL_eq : VL = 1 - WL⁻¹ := by
    change (1 - CSeries : PowerSeries ℚ) = 1 - WL⁻¹
    rw [map_sub, map_one]
    exact congrArg (1 - ·) hCL_eq
  have hderiv_VL : derivL VL = WL ^ (-2 : ℤ) * derivL ZL := by
    have hderiv_WL : derivL WL = derivL ZL := by
      rw [hWL_eq, derivL_add, derivL_one, zero_add]
    have hpow : WL⁻¹ ^ 2 = WL ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
    rw [hVL_eq, derivL_sub, derivL_one, zero_sub, derivL_inv hWL_ne, neg_neg, hderiv_WL, hpow]
  have hres_zpow : ∀ k : ℤ,
      (ZL ^ k * derivL ZL).coeff (-1) = if k = -1 then 1 else 0 := by
    intro k
    by_cases hk : k = -1
    · subst hk
      simp only [↓reduceIte, zpow_neg_one]
      have hderiv_XL : derivL XL = 1 := by
        ext m
        rw [derivL_coeff, hXL_eq, HahnSeries.coeff_single, HahnSeries.coeff_one]
        by_cases hm : m = 0
        · subst hm; simp
        · simp [hm]
      have h1 : ZL⁻¹ * derivL ZL = XL⁻¹ + (WL ^ 3)⁻¹ * derivL (WL ^ 3) := by
        rw [hZL_eq, derivL_mul, hderiv_XL, one_mul, mul_inv]
        have hW3 : WL ^ 3 ≠ 0 := pow_ne_zero 3 hWL_ne
        field_simp [hXL_ne, hW3]
      rw [h1, HahnSeries.coeff_add]
      have hXinv : XL⁻¹.coeff (-1) = 1 := by
        have hinv : XL⁻¹ = HahnSeries.single (-1 : ℤ) (1 : ℚ) := by
          symm
          apply eq_inv_of_mul_eq_one_right
          rw [hXL_eq, HahnSeries.single_mul_single]
          simp
        rw [hinv, HahnSeries.coeff_single_same]
      have hWterm : ((WL ^ 3)⁻¹ * derivL (WL ^ 3)).coeff (-1) = 0 := by
        have hW3_eq : (WL ^ 3)⁻¹ * derivL (WL ^ 3) =
            ((CSeries ^ 3 * PowerSeries.derivative ℚ (WSeries ^ 3) : PowerSeries ℚ) : LaurentSeries ℚ) := by
          rw [map_mul, map_pow, ← derivL_toLaurent_eq, map_pow]
          have hCL3 : CL ^ 3 = (WL ^ 3)⁻¹ := by
            rw [hCL_eq, inv_pow]
          exact congrArg (· * derivL (WL ^ 3)) hCL3.symm
        rw [hW3_eq]
        exact toLaurent_coeff_neg_one _
      rw [hXinv, hWterm, add_zero]
    · simp only [hk, ↓reduceIte]
      have hk1 : (k + 1 : ℚ) ≠ 0 := by
        intro h0
        apply hk
        have : k + 1 = 0 := by exact_mod_cast h0
        omega
      have hrew : ZL ^ k * derivL ZL = (k + 1 : ℚ)⁻¹ • derivL (ZL ^ (k + 1)) := by
        rw [derivL_zpow hZL_ne (k + 1)]
        have hsub : k + 1 - 1 = k := by ring
        rw [hsub, smul_smul]
        push_cast
        rw [inv_mul_cancel₀ hk1, one_smul]
      rw [hrew, HahnSeries.coeff_smul, coeff_neg_one_derivL, smul_zero]
  have hLHS :
      (WL ^ (3 * n - 2) * ZL ^ (-(n : ℤ)) * derivL ZL).coeff (-1) =
        (Nat.choose (3 * n - 2) (n - 1) : ℚ) := by
    rw [hWL_eq, add_comm 1 ZL, add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_mul, Finset.sum_mul, coeff_finset_sum]
    have hterm :
        ∀ j ∈ Finset.range (3 * n - 2 + 1),
          (ZL ^ j * ((3 * n - 2).choose j : LaurentSeries ℚ) * ZL ^ (-(n : ℤ)) * derivL ZL).coeff (-1) =
          if j = n - 1 then ((3 * n - 2).choose (n - 1) : ℚ) else 0 := by
      intro j _
      have heq :
          ZL ^ j * ((3 * n - 2).choose j : LaurentSeries ℚ) * ZL ^ (-(n : ℤ)) * derivL ZL =
          ((3 * n - 2).choose j : ℚ) • (ZL ^ ((j : ℤ) - n) * derivL ZL) := by
        have hz : ZL ^ j * ZL ^ (-(n : ℤ)) = ZL ^ ((j : ℤ) - n) := by
          rw [← zpow_natCast, ← zpow_add₀ hZL_ne, sub_eq_add_neg]
        have hsmul : ((3 * n - 2).choose j : ℚ) • (ZL ^ ((j : ℤ) - n) * derivL ZL) =
            ((3 * n - 2).choose j : LaurentSeries ℚ) * (ZL ^ ((j : ℤ) - n) * derivL ZL) := by
          rw [← HahnSeries.C_mul_eq_smul]
          simp [HahnSeries.C]
        rw [hsmul, ← hz]
        ring
      rw [heq, HahnSeries.coeff_smul, hres_zpow]
      by_cases hj : j = n - 1
      · subst hj
        have hsub : ((n - 1 : ℕ) : ℤ) - (n : ℤ) = -1 := by omega
        simp [hsub]
      · have hsub : ((j : ℤ) - (n : ℤ)) ≠ -1 := by omega
        simp [hj, hsub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : n - 1 ∈ Finset.range (3 * n - 2 + 1) := by
      rw [Finset.mem_range]; omega
    simp [hmem]
  have hRHS :
      (WL ^ (3 * n - 2) * ZL ^ (-(n : ℤ)) * derivL ZL).coeff (-1) =
        (n : ℚ) * coeff n VSeries := by
    have hpow : WL ^ (3 * n - 2) * ZL ^ (-(n : ℤ)) * derivL ZL =
        XL ^ (-(n : ℤ)) * derivL VL := by
      have hZn : ZL ^ (-(n : ℤ)) = XL ^ (-(n : ℤ)) * WL ^ ((3 : ℤ) * -(n : ℤ)) := by
        rw [hZL_eq, mul_zpow, ← zpow_natCast WL 3, ← zpow_mul]
        norm_cast
      have hWexp :
          WL ^ ((3 * n - 2 : ℕ) : ℤ) * WL ^ ((3 : ℤ) * -(n : ℤ)) = WL ^ (-2 : ℤ) := by
        rw [← zpow_add₀ hWL_ne]
        congr 1
        omega
      calc
        WL ^ (3 * n - 2) * ZL ^ (-(n : ℤ)) * derivL ZL
            = WL ^ ((3 * n - 2 : ℕ) : ℤ) * (XL ^ (-(n : ℤ)) * WL ^ ((3 : ℤ) * -(n : ℤ))) * derivL ZL := by
                rw [zpow_natCast, hZn]
        _ = XL ^ (-(n : ℤ)) * ((WL ^ ((3 * n - 2 : ℕ) : ℤ) * WL ^ ((3 : ℤ) * -(n : ℤ))) * derivL ZL) := by ring
        _ = XL ^ (-(n : ℤ)) * (WL ^ (-2 : ℤ) * derivL ZL) := by rw [hWexp]
        _ = XL ^ (-(n : ℤ)) * derivL VL := by rw [hderiv_VL]
    rw [hpow]
    have hXneg : XL ^ (-(n : ℤ)) = HahnSeries.single (-(n : ℤ)) (1 : ℚ) := by
      rw [hXL_eq, zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow]
      symm
      apply eq_inv_of_mul_eq_one_right
      rw [HahnSeries.single_mul_single]
      simp
    rw [hXneg, HahnSeries.coeff_single_mul, derivL_coeff]
    have hidx : (-1 : ℤ) - -(n : ℤ) + 1 = (n : ℤ) := by ring
    rw [hidx, PowerSeries.coeff_coe]
    simp
  have heq : (n : ℚ) * coeff n VSeries = (Nat.choose (3 * n - 2) (n - 1) : ℚ) :=
    hRHS.symm.trans hLHS
  have hb : (n : ℚ) * (bSeq n : ℚ) = (Nat.choose (3 * n - 2) (n - 1) : ℚ) := by
    exact_mod_cast mul_bSeq_eq_choose hn
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact mul_left_cancel₀ hn0 (heq.trans hb.symm)

private noncomputable def cIntSeries : PowerSeries ℤ :=
  mk (fun n => if n = 0 then 1 else -(bSeq n : ℤ))

private lemma map_cIntSeries_eq_CSeries :
    PowerSeries.map (Int.castRingHom ℚ) cIntSeries = CSeries := by
  ext n
  rw [PowerSeries.coeff_map]
  cases n with
  | zero =>
    have h0 : coeff 0 CSeries = 1 := by
      have h := congrArg constantCoeff WSeries_mul_CSeries
      rw [map_mul, map_one] at h
      have hW0 : constantCoeff WSeries = 1 := by simp [WSeries, ZSeries, zSeq]
      rw [hW0, one_mul] at h
      simpa [coeff_zero_eq_constantCoeff] using h
    simp [cIntSeries, h0]
  | succ n =>
    have hV : coeff (n + 1) VSeries = (bSeq (n + 1) : ℚ) := coeff_VSeries (by omega)
    have hC : coeff (n + 1) CSeries = -(bSeq (n + 1) : ℚ) := by
      have h1 : coeff (n + 1) VSeries = -coeff (n + 1) CSeries := by
        simp [VSeries, coeff_one]
      linarith
    simp [cIntSeries, hC]

private lemma cIntSeries_cube : cIntSeries ^ 3 = cIntSeries ^ 2 - X := by
  apply PowerSeries.ext
  intro n
  have h := congrArg (coeff n) CSeries_cube
  rw [← map_cIntSeries_eq_CSeries] at h
  have hmap : ∀ F : PowerSeries ℤ, coeff n (PowerSeries.map (Int.castRingHom ℚ) F) =
      ((coeff n F : ℤ) : ℚ) := fun F => by simp [PowerSeries.coeff_map]
  have hL : coeff n ((PowerSeries.map (Int.castRingHom ℚ) cIntSeries) ^ 3) =
      ((coeff n (cIntSeries ^ 3) : ℤ) : ℚ) := by
    rw [← map_pow, hmap]
  have hR : coeff n ((PowerSeries.map (Int.castRingHom ℚ) cIntSeries) ^ 2 - X) =
      ((coeff n (cIntSeries ^ 2 - X) : ℤ) : ℚ) := by
    rw [← PowerSeries.map_X (Int.castRingHom ℚ), ← map_pow, ← map_sub, hmap]
  rw [hL, hR] at h
  exact_mod_cast h

private lemma unique_cubic_mod2 (P Q : PowerSeries (ZMod 2))
    (hP0 : constantCoeff P = 1) (hQ0 : constantCoeff Q = 1)
    (hP : P ^ 3 = P ^ 2 + X) (hQ : Q ^ 3 = Q ^ 2 + X) : P = Q := by
  let R : PowerSeries (ZMod 2) := P ^ 2 + P * Q + Q ^ 2 - P - Q
  have hR0 : constantCoeff R = 1 := by
    simp [R, hP0, hQ0]
  have hprod : (P - Q) * R = 0 := by
    have h1 : (P - Q) * R = (P ^ 3 - P ^ 2) - (Q ^ 3 - Q ^ 2) := by
      dsimp [R]; ring
    rw [h1, hP, hQ]
    ring
  have hinv : R * invOfUnit R 1 = 1 := PowerSeries.mul_invOfUnit R 1 hR0
  have hsub : P - Q = 0 := by
    calc
      P - Q = (P - Q) * 1 := (mul_one _).symm
      _ = (P - Q) * (R * invOfUnit R 1) := by rw [hinv]
      _ = ((P - Q) * R) * invOfUnit R 1 := by ring
      _ = 0 := by rw [hprod, zero_mul]
  exact sub_eq_zero.mp hsub

private lemma map_absSeries_mod2 (F : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (absSeries F) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) F := by
  ext n
  simp only [PowerSeries.coeff_map, absSeries, coeff_mk, eq_intCast]
  rcases abs_choice (coeff n F) with h | h
  · rw [h]
  · rw [h, Int.cast_neg]
    exact CharTwo.neg_eq _

private lemma neg_X_mod2 : (-X : PowerSeries (ZMod 2)) = X := by
  ext n
  rw [map_neg, coeff_X]
  split_ifs <;> decide

lemma parity_of_isGF (A : PowerSeries ℤ) (hA : IsGF A) (n : ℕ) (hn : 1 ≤ n) :
    coeff n A % 2 = ((Nat.choose (3 * n - 1) n / (3 * n - 1) : ℕ) : ℤ) % 2 := by
  let φ := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hA0 : constantCoeff (φ A) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff,
        hA.1, map_one]
  have hC0 : constantCoeff (φ cIntSeries) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]
    simp [cIntSeries]
  have hC_eq : (φ cIntSeries) ^ 3 = (φ cIntSeries) ^ 2 + X := by
    have h := congrArg φ cIntSeries_cube
    simp only [φ, map_pow, map_sub, PowerSeries.map_X] at h
    rw [h, sub_eq_add_neg, neg_X_mod2]
  have hA_eq : (φ A) ^ 3 = (φ A) ^ 2 + X := by
    have h1 := congrArg φ hA.2
    rw [map_absSeries_mod2] at h1
    simp only [φ, map_add, map_one, map_mul, PowerSeries.map_X] at h1
    have hinv : A ^ 2 * invOfUnit (A ^ 2) 1 = 1 :=
      PowerSeries.mul_invOfUnit (A ^ 2) 1 (by simp [hA.1])
    have hinv' := congrArg φ hinv
    simp only [φ, map_mul, map_pow, map_one] at hinv'
    calc
      (φ A) ^ 3 = (φ A) ^ 2 * φ A := by ring
      _ = (φ A) ^ 2 * (1 + X * φ (invOfUnit (A ^ 2) 1)) := by rw [h1]
      _ = (φ A) ^ 2 + X * ((φ A) ^ 2 * φ (invOfUnit (A ^ 2) 1)) := by ring
      _ = (φ A) ^ 2 + X := by rw [hinv', mul_one]
  have hEq : φ A = φ cIntSeries := unique_cubic_mod2 (φ A) (φ cIntSeries) hA0 hC0 hA_eq hC_eq
  have hcoeff := congrArg (coeff n) hEq
  simp only [φ, PowerSeries.coeff_map, eq_intCast] at hcoeff
  have hcn : coeff n cIntSeries = -(bSeq n : ℤ) := by
    have hn0 : n ≠ 0 := by omega
    simp [cIntSeries, hn0]
  rw [hcn, Int.cast_neg, CharTwo.neg_eq] at hcoeff
  have hmod : coeff n A ≡ (bSeq n : ℤ) [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff (coeff n A) (bSeq n : ℤ) 2).mp hcoeff
  simpa [Int.ModEq, bSeq] using hmod

end Parity

end OMA.A384267Proof

open OMA.A384267Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a384267.main :=
  ⟨exists_isGF, parity_of_isGF⟩
