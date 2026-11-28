import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Doubling the u-invariant via Laurent series

Proves `KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H1`: if a field `F` of
characteristic not `2` has `u`-invariant `m`, then the formal Laurent series field
`LaurentSeries F` also has characteristic not `2` and has `u`-invariant `2 * m` (Kaplansky 1953,
Theorem 3).

- Lower bound (`2 * m ∈ anisotropicDims (LaurentSeries F)`): given an anisotropic diagonal form
  `w` of dimension `m` over `F`, the form `w ⊕ X * w` of dimension `2 * m` over `LaurentSeries F`
  is anisotropic by inspecting the minimum order term of a purported nontrivial zero and splitting
  by parity.
- Upper bound (`n ≤ 2 * m` for any `n ∈ anisotropicDims (LaurentSeries F)`): diagonalizing an
  anisotropic form of dimension `n` over `LaurentSeries F` and extracting square roots of unit
  power series with constant term `1` (constructed recursively using `2 ≠ 0`) splits the weights
  into even-order and odd-order parts, each inducing an anisotropic form over `F` of dimension at
  most `m`.
-/

namespace OMA.KaplanskyR2H1

open Finset QuadraticMap QuadraticForm HahnSeries KaplanskyUInvariant

section Helpers

variable {F : Type*} [Field F]

/-- If two Laurent series vanish below `r`, the `2 * r`-th coefficient of their product is the
product of their `r`-th coefficients. -/
private lemma coeff_mul_add_self_of_vanish {x y : LaurentSeries F} {r : ℤ}
    (hx : ∀ k < r, x.coeff k = 0) (hy : ∀ k < r, y.coeff k = 0) :
    (x * y).coeff (r + r) = x.coeff r * y.coeff r := by
  rw [HahnSeries.coeff_mul]
  by_cases hmem : (r, r) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (r + r)
  · rw [Finset.sum_eq_single (r, r)]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have h1 : r ≤ p.1 := by
        by_contra hlt
        exact hp.1 (hx p.1 (not_le.mp hlt))
      have h2 : r ≤ p.2 := by
        by_contra hlt
        exact hp.2.1 (hy p.2 (not_le.mp hlt))
      have hp1 : p.1 = r := by omega
      have hp2 : p.2 = r := by omega
      exact (hne (Prod.ext hp1 hp2)).elim
    · intro hnot
      exact (hnot hmem).elim
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_antidiagonal] at hmem
      by_cases hxr : x.coeff r = 0
      · simp [hxr]
      · by_cases hyr : y.coeff r = 0
        · simp [hyr]
        · exact (hmem ⟨hxr, hyr, rfl⟩).elim
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have h1 : r ≤ p.1 := by
        by_contra hlt
        exact hp.1 (hx p.1 (not_le.mp hlt))
      have h2 : r ≤ p.2 := by
        by_contra hlt
        exact hp.2.1 (hy p.2 (not_le.mp hlt))
      have hp1 : p.1 = r := by omega
      have hp2 : p.2 = r := by omega
      have hrr : (r, r) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (r + r) :=
        Finset.mem_antidiagonal.mpr ⟨hp1 ▸ hp.1, hp2 ▸ hp.2.1, rfl⟩
      exact (hmem hrr).elim

/-- If `x` vanishes below `r`, then `(x * x).coeff m = 0` for all `m < 2 * r`. -/
private lemma coeff_sq_eq_zero_of_lt {x : LaurentSeries F} {r m : ℤ}
    (hx : ∀ k < r, x.coeff k = 0) (hm : m < r + r) :
    (x * x).coeff m = 0 := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  have h1 : r ≤ p.1 := by
    by_contra hlt
    exact hp.1 (hx p.1 (not_le.mp hlt))
  have h2 : r ≤ p.2 := by
    by_contra hlt
    exact hp.2.1 (hx p.2 (not_le.mp hlt))
  omega

/-- Strong recursion defining the coefficients of a square root of a power series with constant
term `1` in characteristic not `2`. -/
private noncomputable def sqrtCoeff [NeZero (2 : F)] (u : PowerSeries F) : ℕ → F
  | 0 => 1
  | n + 1 =>
    (2 : F)⁻¹ *
      (PowerSeries.coeff (n + 1) u -
        ∑ i : Fin n, sqrtCoeff u (i.val + 1) * sqrtCoeff u (n - i.val))
termination_by n => n
decreasing_by
  all_goals omega

private lemma sqrtCoeff_zero [NeZero (2 : F)] (u : PowerSeries F) :
    sqrtCoeff u 0 = 1 := by
  rw [sqrtCoeff]

private lemma sqrtCoeff_sq_sum [NeZero (2 : F)] (u : PowerSeries F)
    (hu : PowerSeries.constantCoeff u = 1) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, sqrtCoeff u p.1 * sqrtCoeff u p.2 =
      PowerSeries.coeff n u := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => sqrtCoeff u i * sqrtCoeff u j)]
  cases n with
  | zero =>
    simp [sqrtCoeff_zero, hu]
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hshift :
        ∑ i ∈ Finset.range k, sqrtCoeff u (i + 1) * sqrtCoeff u (k + 1 - (i + 1)) =
          ∑ i : Fin k, sqrtCoeff u (i.val + 1) * sqrtCoeff u (k - i.val) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hshift]
    simp only [Nat.sub_zero, Nat.sub_self, sqrtCoeff_zero, one_mul, mul_one]
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have hdef : sqrtCoeff u (k + 1) =
        (2 : F)⁻¹ *
          (PowerSeries.coeff (k + 1) u -
            ∑ i : Fin k, sqrtCoeff u (i.val + 1) * sqrtCoeff u (k - i.val)) := by
      rw [sqrtCoeff]
    rw [hdef]
    field_simp [h2]
    ring

/-- Every power series with constant term `1` over a field of characteristic not `2` is a square. -/
private lemma exists_sq_of_constantCoeff_eq_one [NeZero (2 : F)] (u : PowerSeries F)
    (hu : PowerSeries.constantCoeff u = 1) :
    ∃ s : PowerSeries F, s * s = u := by
  refine ⟨PowerSeries.mk (sqrtCoeff u), ?_⟩
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  exact sqrtCoeff_sq_sum u hu n

/-- Every nonzero Laurent series `w` decomposes as `X ^ (order w % 2) * C c * α ^ 2` with
`c ≠ 0` and `α ≠ 0`. -/
private lemma laurent_decomp_sq [NeZero (2 : F)] {w : LaurentSeries F} (hw : w ≠ 0) :
    ∃ (c : F) (α : LaurentSeries F), c ≠ 0 ∧ α ≠ 0 ∧
      w = HahnSeries.single (w.order % 2) 1 * HahnSeries.C c * (α * α) := by
  set c : F := w.leadingCoeff
  have hc : c ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hw
  let u0 : PowerSeries F := PowerSeries.C c⁻¹ * w.powerSeriesPart
  have hu0_const : PowerSeries.constantCoeff u0 = 1 := by
    simp only [u0, map_mul, PowerSeries.constantCoeff_C]
    have h0 : PowerSeries.constantCoeff w.powerSeriesPart = c := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      have h1 := w.ofPowerSeries_powerSeriesPart
      have h2 := congrArg (fun f : LaurentSeries F => f.coeff ((0 : ℕ) : ℤ)) h1
      rw [HahnSeries.ofPowerSeries_apply_coeff, Nat.cast_zero, HahnSeries.coeff_single_mul] at h2
      simp only [zero_sub, neg_neg, one_mul] at h2
      rw [h2, ← HahnSeries.leadingCoeff_eq]
    rw [h0, inv_mul_cancel₀ hc]
  obtain ⟨s, hs⟩ := exists_sq_of_constantCoeff_eq_one u0 hu0_const
  let q : ℤ := w.order / 2
  let r : ℤ := w.order % 2
  have hqr : r + (q + q) = w.order := by
    dsimp [q, r]
    omega
  let α : LaurentSeries F := HahnSeries.single q 1 * HahnSeries.ofPowerSeries ℤ F s
  have hα_sq : α * α = HahnSeries.single (q + q) 1 * HahnSeries.ofPowerSeries ℤ F u0 := by
    calc α * α
        = (HahnSeries.single q 1 * HahnSeries.single q 1) *
            (HahnSeries.ofPowerSeries ℤ F s * HahnSeries.ofPowerSeries ℤ F s) := by ring
      _ = HahnSeries.single (q + q) 1 * HahnSeries.ofPowerSeries ℤ F (s * s) := by
            rw [HahnSeries.single_mul_single, one_mul, map_mul]
      _ = HahnSeries.single (q + q) 1 * HahnSeries.ofPowerSeries ℤ F u0 := by rw [hs]
  have hu0_laurent : HahnSeries.ofPowerSeries ℤ F u0 =
      HahnSeries.C c⁻¹ * (HahnSeries.single (-w.order) 1 * w) := by
    dsimp [u0]
    rw [map_mul, HahnSeries.ofPowerSeries_C, w.ofPowerSeries_powerSeriesPart]
  have hsingle_prod :
      HahnSeries.single r 1 * HahnSeries.single (q + q) 1 * HahnSeries.single (-w.order) 1 =
        (1 : LaurentSeries F) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, hqr, add_neg_cancel,
      one_mul, one_mul, HahnSeries.single_zero_one]
  have hC_prod : HahnSeries.C c * HahnSeries.C c⁻¹ = (1 : LaurentSeries F) := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hmain : w = HahnSeries.single r 1 * HahnSeries.C c * (α * α) := by
    rw [hα_sq, hu0_laurent]
    calc w
        = (1 : LaurentSeries F) * (1 : LaurentSeries F) * w := by ring
      _ = (HahnSeries.single r 1 * HahnSeries.single (q + q) 1 * HahnSeries.single (-w.order) 1) *
            (HahnSeries.C c * HahnSeries.C c⁻¹) * w := by rw [hsingle_prod, hC_prod]
      _ = HahnSeries.single r 1 * HahnSeries.C c *
            (HahnSeries.single (q + q) 1 *
              (HahnSeries.C c⁻¹ * (HahnSeries.single (-w.order) 1 * w))) := by ring
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hmain
    exact hw hmain
  exact ⟨c, α, hc, hα_ne, hmain⟩

/-- Weights for the doubled quadratic form `w ⊕ X * w` over `LaurentSeries F`. -/
private noncomputable def doubleWeights {m : ℕ} (w : Fin m → F) :
    Fin (2 * m) → LaurentSeries F := fun j =>
  if hj : j.val < m then
    HahnSeries.C (w ⟨j.val, hj⟩)
  else
    HahnSeries.single 1 (w ⟨j.val - m, by omega⟩)

/-- Even minimum-order case in proving `doubleWeights w` is anisotropic. -/
private lemma double_anisotropic_even {m : ℕ} (w : Fin m → F)
    (hw : (weightedSumSquares F w).Anisotropic)
    (v : Fin (2 * m) → LaurentSeries F) (j₀ : Fin (2 * m)) (hj₀ne : v j₀ ≠ 0)
    (M : ℤ) (hM_def : M = 2 * (v j₀).order + (if j₀.val < m then 0 else 1))
    (hterm_order : ∀ j : Fin (2 * m), v j ≠ 0 →
      M ≤ 2 * (v j).order + (if j.val < m then 0 else 1))
    (hcoeff0 : ∑ j : Fin (2 * m), (doubleWeights w j * (v j * v j)).coeff M = 0)
    (heven : M % 2 = 0) : False := by
  classical
  set r : ℤ := M / 2
  have hMr : M = r + r := by dsimp [r]; omega
  let a : Fin m → F := fun i => (v ⟨i.val, by omega⟩).coeff r
  have hvan : ∀ i : Fin m, ∀ k < r, (v ⟨i.val, by omega⟩).coeff k = 0 := by
    intro i k hk
    by_cases hvi : v ⟨i.val, by omega⟩ = 0
    · simp [hvi]
    · have hle := hterm_order ⟨i.val, by omega⟩ hvi
      simp only [i.isLt, ↓reduceIte, add_zero] at hle
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hzero_hi : ∀ j : Fin (2 * m), ¬ (j.val < m) →
      (doubleWeights w j * (v j * v j)).coeff M = 0 := by
    intro j hj
    by_cases hvj : v j = 0
    · simp [hvj]
    · have hle := hterm_order j hvj
      simp only [hj, ↓reduceIte] at hle
      have hlt : M - 1 < (v j).order + (v j).order := by omega
      have hvanj : ∀ k < (v j).order, (v j).coeff k = 0 :=
        fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk
      simp only [doubleWeights, dif_neg hj, HahnSeries.coeff_single_mul]
      rw [coeff_sq_eq_zero_of_lt hvanj hlt, mul_zero]
  have hval_lo : ∀ i : Fin m,
      (doubleWeights w ⟨i.val, by omega⟩ *
        (v ⟨i.val, by omega⟩ * v ⟨i.val, by omega⟩)).coeff M =
        w i * (a i * a i) := by
    intro i
    simp only [doubleWeights, dif_pos i.isLt, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero]
    rw [hMr, coeff_mul_add_self_of_vanish (hvan i) (hvan i)]
  have hsum_eq : ∑ j : Fin (2 * m), (doubleWeights w j * (v j * v j)).coeff M =
      ∑ i : Fin m, w i * (a i * a i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * m) => j.val < m)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => ¬ j.val < m),
        (doubleWeights w j * (v j * v j)).coeff M = 0 :=
      Finset.sum_eq_zero fun j hj => hzero_hi j (Finset.mem_filter.mp hj).2
    rw [h2, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      have hv' : j₁.val = j₂.val := congrArg (Fin.val (n := m)) h
      exact Fin.ext hv'
    · intro i _
      exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    · intro j hj
      exact hval_lo ⟨j.val, (Finset.mem_filter.mp hj).2⟩
  have ha0 : a = 0 := hw a (by
    simpa [weightedSumSquares_apply, smul_eq_mul, hsum_eq] using hcoeff0)
  have hj₀lt : j₀.val < m := by
    by_contra hge
    simp only [hM_def, hge, ↓reduceIte] at heven
    omega
  have hj₀ord : (v j₀).order = r := by
    simp only [hM_def, hj₀lt, ↓reduceIte, add_zero] at hMr
    omega
  have hlead : (v j₀).coeff r ≠ 0 := by
    rw [← hj₀ord]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hj₀ne
  exact hlead (congrFun ha0 ⟨j₀.val, hj₀lt⟩)

/-- Odd minimum-order case in proving `doubleWeights w` is anisotropic. -/
private lemma double_anisotropic_odd {m : ℕ} (w : Fin m → F)
    (hw : (weightedSumSquares F w).Anisotropic)
    (v : Fin (2 * m) → LaurentSeries F) (j₀ : Fin (2 * m)) (hj₀ne : v j₀ ≠ 0)
    (M : ℤ) (hM_def : M = 2 * (v j₀).order + (if j₀.val < m then 0 else 1))
    (hterm_order : ∀ j : Fin (2 * m), v j ≠ 0 →
      M ≤ 2 * (v j).order + (if j.val < m then 0 else 1))
    (hcoeff0 : ∑ j : Fin (2 * m), (doubleWeights w j * (v j * v j)).coeff M = 0)
    (hodd : M % 2 ≠ 0) : False := by
  classical
  set r : ℤ := (M - 1) / 2
  have hMr : M - 1 = r + r := by dsimp [r]; omega
  let a : Fin m → F := fun i => (v ⟨i.val + m, by omega⟩).coeff r
  have hvan : ∀ i : Fin m, ∀ k < r, (v ⟨i.val + m, by omega⟩).coeff k = 0 := by
    intro i k hk
    by_cases hvi : v ⟨i.val + m, by omega⟩ = 0
    · simp [hvi]
    · have hle := hterm_order ⟨i.val + m, by omega⟩ hvi
      have hnot : ¬ (i.val + m < m) := by omega
      simp only [hnot, ↓reduceIte] at hle
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hzero_lo : ∀ j : Fin (2 * m), j.val < m →
      (doubleWeights w j * (v j * v j)).coeff M = 0 := by
    intro j hj
    by_cases hvj : v j = 0
    · simp [hvj]
    · have hle := hterm_order j hvj
      simp only [hj, ↓reduceIte, add_zero] at hle
      have hlt : M < (v j).order + (v j).order := by omega
      have hvanj : ∀ k < (v j).order, (v j).coeff k = 0 :=
        fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk
      simp only [doubleWeights, dif_pos hj, HahnSeries.C_apply,
        HahnSeries.coeff_single_mul, sub_zero]
      rw [coeff_sq_eq_zero_of_lt hvanj hlt, mul_zero]
  have hval_hi : ∀ i : Fin m,
      (doubleWeights w ⟨i.val + m, by omega⟩ *
        (v ⟨i.val + m, by omega⟩ * v ⟨i.val + m, by omega⟩)).coeff M =
        w i * (a i * a i) := by
    intro i
    have hnot : ¬ (i.val + m < m) := by omega
    simp only [doubleWeights, dif_neg hnot, HahnSeries.coeff_single_mul, Nat.add_sub_cancel]
    rw [hMr, coeff_mul_add_self_of_vanish (hvan i) (hvan i)]
  have hsum_eq : ∑ j : Fin (2 * m), (doubleWeights w j * (v j * v j)).coeff M =
      ∑ i : Fin m, w i * (a i * a i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * m) => j.val < m)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => j.val < m),
        (doubleWeights w j * (v j * v j)).coeff M = 0 :=
      Finset.sum_eq_zero fun j hj => hzero_lo j (Finset.mem_filter.mp hj).2
    rw [h1, zero_add]
    refine Finset.sum_bij (fun j hj => ⟨j.val - m, by
      have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      have h1' : ¬ j₁.val < m := (Finset.mem_filter.mp hj₁).2
      have h2' : ¬ j₂.val < m := (Finset.mem_filter.mp hj₂).2
      have hv' : j₁.val - m = j₂.val - m := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨i.val + m, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp)⟩
      show ¬ (i.val + m < m)
      omega
    · intro j hj
      have hge : ¬ j.val < m := (Finset.mem_filter.mp hj).2
      have hj_eq : j = ⟨j.val - m + m, by omega⟩ := by
        apply Fin.ext
        show j.val = j.val - m + m
        omega
      conv_lhs => rw [hj_eq]
      exact hval_hi ⟨j.val - m, by omega⟩
  have ha0 : a = 0 := hw a (by
    simpa [weightedSumSquares_apply, smul_eq_mul, hsum_eq] using hcoeff0)
  have hj₀ge : ¬ (j₀.val < m) := by
    intro hlt
    simp only [hM_def, hlt, ↓reduceIte, add_zero] at hodd
    omega
  have hj₀ord : (v j₀).order = r := by
    simp only [hM_def, hj₀ge, ↓reduceIte] at hMr
    omega
  have hlead : (v j₀).coeff r ≠ 0 := by
    rw [← hj₀ord]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hj₀ne
  have hzero : a ⟨j₀.val - m, by omega⟩ = 0 := congrFun ha0 ⟨j₀.val - m, by omega⟩
  have hj₀_eq : (⟨j₀.val - m + m, by omega⟩ : Fin (2 * m)) = j₀ := by
    apply Fin.ext
    show j₀.val - m + m = j₀.val
    omega
  dsimp [a] at hzero
  rw [hj₀_eq] at hzero
  exact hlead hzero

/-- Lower bound: doubling an anisotropic diagonal form over `F` gives an anisotropic diagonal
form of dimension `2 * m` over `LaurentSeries F`. -/
private lemma double_anisotropic {m : ℕ} (w : Fin m → F)
    (hw : (weightedSumSquares F w).Anisotropic) :
    (weightedSumSquares (LaurentSeries F) (doubleWeights w)).Anisotropic := by
  classical
  intro v hv
  by_contra hvne
  have hex : ∃ j : Fin (2 * m), v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hvne (funext h)
  let S : Finset (Fin (2 * m)) := Finset.univ.filter (fun j => v j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let ordTerm : Fin (2 * m) → ℤ := fun j =>
    2 * (v j).order + (if j.val < m then 0 else 1)
  obtain ⟨j₀, hj₀S, hj₀min⟩ := S.exists_min_image ordTerm hS
  set M : ℤ := ordTerm j₀ with hM_def
  have hterm_order : ∀ j : Fin (2 * m), v j ≠ 0 → M ≤ ordTerm j :=
    fun j hj => hj₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hcoeff0 : ∑ j : Fin (2 * m), (doubleWeights w j * (v j * v j)).coeff M = 0 := by
    rw [← HahnSeries.coeff_sum]
    have hsum : ∑ j : Fin (2 * m), doubleWeights w j * (v j * v j) = 0 := by
      simpa [weightedSumSquares_apply, smul_eq_mul] using hv
    rw [hsum, HahnSeries.coeff_zero]
  have hj₀ne : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  by_cases heven : M % 2 = 0
  · exact double_anisotropic_even w hw v j₀ hj₀ne M hM_def hterm_order hcoeff0 heven
  · exact double_anisotropic_odd w hw v j₀ hj₀ne M hM_def hterm_order hcoeff0 heven

/-- Upper bound helper: any subset of indices of an anisotropic diagonal form over
`LaurentSeries F` whose weights share the same order parity has cardinality at most `m`. -/
private lemma card_parity_le [NeZero (2 : F)] {m n : ℕ}
    (hm : ∀ k ∈ anisotropicDims F, k ≤ m)
    (W : Fin n → LaurentSeries F)
    (hW : (weightedSumSquares (LaurentSeries F) W).Anisotropic)
    (r : ℤ) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, (W j).order % 2 = r) :
    S.card ≤ m := by
  classical
  have hWne : ∀ j : Fin n, W j ≠ 0 := by
    intro j h0
    have hzero : weightedSumSquares (LaurentSeries F) W (Pi.single j 1) = 0 := by
      simp [weightedSumSquares_apply, Pi.single_apply, h0]
    have hs := hW (Pi.single j 1) hzero
    exact (one_ne_zero : (1 : LaurentSeries F) ≠ 0) (by simpa using congrFun hs j)
  have hdecomp : ∀ j : Fin n, ∃ (c : F) (α : LaurentSeries F),
      c ≠ 0 ∧ α ≠ 0 ∧
        W j = HahnSeries.single ((W j).order % 2) 1 * HahnSeries.C c * (α * α) :=
    fun j => laurent_decomp_sq (hWne j)
  choose c α hc hα hW_eq using hdecomp
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let wF : Fin S.card → F := fun i => c (e i).val
  have haniso : (weightedSumSquares F wF).Anisotropic := by
    intro a ha
    have hasum : ∑ i : Fin S.card, wF i * (a i * a i) = 0 := by
      simpa [weightedSumSquares_apply, smul_eq_mul] using ha
    let v : Fin n → LaurentSeries F := fun j =>
      if hj : j ∈ S then
        HahnSeries.C (a (e.symm ⟨j, hj⟩)) * (α j)⁻¹
      else 0
    have hv0 : weightedSumSquares (LaurentSeries F) W v = 0 := by
      simp only [weightedSumSquares_apply, smul_eq_mul]
      have hfilt : ∑ j : Fin n, W j * (v j * v j) =
          ∑ j ∈ S, W j * (v j * v j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro j _ hj
        simp [v, hj]
      rw [hfilt]
      have hterm : ∀ (j : Fin n) (hj : j ∈ S), W j * (v j * v j) =
          HahnSeries.single r 1 *
            HahnSeries.C (c j * (a (e.symm ⟨j, hj⟩) * a (e.symm ⟨j, hj⟩))) := by
        intro j hj
        simp only [v, dif_pos hj]
        rw [hW_eq j, hS j hj]
        have hαinv : α j * (α j)⁻¹ = 1 := mul_inv_cancel₀ (hα j)
        calc HahnSeries.single r 1 * HahnSeries.C (c j) * (α j * α j) *
              (HahnSeries.C (a (e.symm ⟨j, hj⟩)) * (α j)⁻¹ *
                (HahnSeries.C (a (e.symm ⟨j, hj⟩)) * (α j)⁻¹))
            = HahnSeries.single r 1 *
                (HahnSeries.C (c j) *
                  (HahnSeries.C (a (e.symm ⟨j, hj⟩)) * HahnSeries.C (a (e.symm ⟨j, hj⟩)))) *
                ((α j * (α j)⁻¹) * (α j * (α j)⁻¹)) := by ring
          _ = HahnSeries.single r 1 *
                HahnSeries.C (c j * (a (e.symm ⟨j, hj⟩) * a (e.symm ⟨j, hj⟩))) := by
                rw [hαinv, mul_one, mul_one, ← map_mul, ← map_mul]
      calc ∑ j ∈ S, W j * (v j * v j)
          = ∑ j : S, W j.val * (v j.val * v j.val) := (Finset.sum_coe_sort S _).symm
        _ = ∑ i : Fin S.card, W (e i).val * (v (e i).val * v (e i).val) :=
              (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        _ = ∑ i : Fin S.card, HahnSeries.single r 1 *
              HahnSeries.C (wF i * (a i * a i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hterm (e i).val (e i).property]
              have hsym : e.symm ⟨(e i).val, (e i).property⟩ = i := by
                rw [Subtype.eta, Equiv.symm_apply_apply]
              simp only [wF, hsym]
        _ = HahnSeries.single r 1 *
              HahnSeries.C (∑ i : Fin S.card, wF i * (a i * a i)) := by
              rw [← Finset.mul_sum, map_sum]
        _ = 0 := by rw [hasum, map_zero, mul_zero]
    have hvzero := hW v hv0
    funext i
    have hvi := congrFun hvzero (e i).val
    have hsym : e.symm ⟨(e i).val, (e i).property⟩ = i := by
      rw [Subtype.eta, Equiv.symm_apply_apply]
    simp only [v, dif_pos (e i).property, hsym, Pi.zero_apply] at hvi
    have hCi : (HahnSeries.C (a i) : LaurentSeries F) = 0 := by
      rcases mul_eq_zero.mp hvi with h1 | h2
      · exact h1
      · exact (inv_ne_zero (hα (e i).val) h2).elim
    have h0 := congrArg (fun f : LaurentSeries F => f.coeff 0) hCi
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0
    exact h0
  exact hm S.card (mem_anisotropicDims_iff.mpr ⟨weightedSumSquares F wF, haniso⟩)

/-- Diagonalize an anisotropic quadratic form on `Fin n → K` into an anisotropic
`weightedSumSquares K w` on `Fin n → K`. -/
private lemma exists_anisotropic_weights {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    (hn : n ∈ anisotropicDims K) :
    ∃ w : Fin n → K, (weightedSumSquares K w).Anisotropic := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hn
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hfin : Module.finrank K (Fin n → K) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨fun i => w (Fin.cast hfin.symm i), ?_⟩
  intro v hv
  let v0 : Fin (Module.finrank K (Fin n → K)) → K := fun i => v (Fin.cast hfin i)
  have hv0 : weightedSumSquares K w v0 = 0 := by
    simp only [weightedSumSquares_apply, smul_eq_mul] at hv ⊢
    rw [← hv]
    refine Fintype.sum_equiv (finCongr hfin) _ _ ?_
    intro i
    simp [v0]
  have he0 : e.symm v0 = 0 := hQ _ (by rw [e.symm.map_app, hv0])
  have hv0_eq : v0 = 0 := e.symm.toLinearEquiv.map_eq_zero_iff.mp he0
  funext i
  have := congrFun hv0_eq (Fin.cast hfin.symm i)
  simpa [v0] using this

end Helpers

end OMA.KaplanskyR2H1

open QuadraticForm KaplanskyUInvariant OMA.KaplanskyR2H1 in
theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2.H1 := by
  rintro m ⟨F, hF, h2F, hm_mem, hm_max⟩
  let K := LaurentSeries F
  have h2K : NeZero (2 : K) := ⟨by
    intro h
    have h0 := congrArg (fun f : K => f.coeff 0) h
    have hC : (2 : K) = HahnSeries.C (2 : F) := by simp [map_ofNat]
    rw [hC, HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0
    exact two_ne_zero h0⟩
  have : NeZero (2 : K) := h2K
  refine ⟨K, inferInstance, h2K, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_anisotropic_weights hm_mem
    exact mem_anisotropicDims_iff.mpr ⟨_, double_anisotropic w hw⟩
  · intro n hn
    obtain ⟨W, hW⟩ := exists_anisotropic_weights hn
    classical
    let E : Finset (Fin n) := Finset.univ.filter (fun j => (W j).order % 2 = 0)
    let O : Finset (Fin n) := Finset.univ.filter (fun j => (W j).order % 2 = 1)
    have hE : E.card ≤ m := card_parity_le hm_max W hW 0 E (fun j hj => (Finset.mem_filter.mp hj).2)
    have hO : O.card ≤ m := card_parity_le hm_max W hW 1 O (fun j hj => (Finset.mem_filter.mp hj).2)
    have hEO_disj : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro j hjE hjO
      have h1 := (Finset.mem_filter.mp hjE).2
      have h2 := (Finset.mem_filter.mp hjO).2
      omega
    have hEO_union : E ∪ O = Finset.univ := by
      ext j
      simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hcard : n = E.card + O.card := by
      rw [← Finset.card_union_of_disjoint hEO_disj, hEO_union, Finset.card_univ, Fintype.card_fin]
    omega
