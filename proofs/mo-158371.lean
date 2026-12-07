import OMAStatements.S_mo_158371
import Mathlib

/-!
# MathOverflow 158371: no finite SL(2,ℂ)-invariant measure on the Riemann sphere

Suppose `μ` is a finite measure on `OnePoint ℂ` that is invariant under all Möbius maps from
`SL(2,ℂ)`.

* The dilation `z ↦ 4z` (from `diag(2, 1/2)`) maps each annulus `4^k ≤ |z| < 4^(k+1)` onto the
  next one, so all annuli have the same measure. Infinitely many of them are disjoint and `μ` is
  finite, so each has measure 0. Hence `μ(ℂ \ {0}) = 0`.
* The translation `z ↦ z + 1` moves `0` to `1`, so `μ{0} = μ{1} = 0`.
* The inversion `z ↦ -1/z` moves `0` to `∞`, so `μ{∞} = μ{0} = 0`.

So `μ = 0`, which contradicts `0 < μ univ`.
-/
namespace OMA.M158371

open MeasureTheory Set OnePoint

noncomputable local instance instMS : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
local instance : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ

lemma smul_coe (g : SL2) (z : ℂ) :
    g.toGL • (z : OnePoint ℂ) =
      if (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 then ∞
      else (((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; rfl

lemma smul_inf (g : SL2) :
    g.toGL • (∞ : OnePoint ℂ) =
      if (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 then ∞
      else (((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 : ℂ) :
        OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]; rfl

noncomputable def Dm : SL2 := ⟨!![2, 0; 0, 1 / 2], by simp [Matrix.det_fin_two]⟩
def Tm : SL2 := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
def Wm : SL2 := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

lemma D_coe (z : ℂ) : Dm.toGL • (z : OnePoint ℂ) = ((4 * z : ℂ) : OnePoint ℂ) := by
  rw [smul_coe, if_neg (by simp [Dm])]
  congr 1
  simp [Dm] <;> ring

lemma D_inf : Dm.toGL • (∞ : OnePoint ℂ) = ∞ := by
  rw [smul_inf, if_pos (by simp [Dm])]

lemma T_coe (z : ℂ) : Tm.toGL • (z : OnePoint ℂ) = ((z + 1 : ℂ) : OnePoint ℂ) := by
  rw [smul_coe, if_neg (by simp [Tm])]
  congr 1
  simp [Tm]

lemma T_inf : Tm.toGL • (∞ : OnePoint ℂ) = ∞ := by
  rw [smul_inf, if_pos (by simp [Tm])]

lemma W_inf : Wm.toGL • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [smul_inf, if_neg (by simp [Wm])]
  congr 1
  simp [Wm]

lemma W_coe (z : ℂ) : Wm.toGL • (z : OnePoint ℂ) = ∞ ↔ z = 0 := by
  rw [smul_coe]
  by_cases hz : z = 0
  · subst hz; simp [Wm]
  · rw [if_neg (by simpa [Wm] using hz)]
    simp [hz]

/-! ## Annuli -/

def A (k : ℤ) : Set ℂ := {z | (4 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < (4 : ℝ) ^ (k + 1)}

def S (k : ℤ) : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' A k

lemma A_meas (k : ℤ) : MeasurableSet (A k) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

lemma S_meas (k : ℤ) : MeasurableSet (S k) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.2 (A_meas k)

lemma A_disj {i j : ℤ} (h : i < j) : Disjoint (A i) (A j) := by
  rw [Set.disjoint_left]
  rintro z ⟨-, h2⟩ ⟨h3, -⟩
  have : (4 : ℝ) ^ (i + 1) ≤ 4 ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

lemma S_disj {i j : ℤ} (h : i ≠ j) : Disjoint (S i) (S j) := by
  unfold S
  rw [Set.disjoint_image_iff OnePoint.coe_injective]
  rcases lt_or_gt_of_ne h with h | h
  · exact A_disj h
  · exact (A_disj h).symm

lemma pre_S (k : ℤ) : (fun x : OnePoint ℂ => Dm.toGL • x) ⁻¹' S (k + 1) = S k := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [S, D_inf]
  | coe z =>
    simp only [mem_preimage, D_coe, S, mem_image, OnePoint.coe_injective.eq_iff, exists_eq_right, A,
      mem_setOf_eq, norm_mul]
    rw [show ‖(4 : ℂ)‖ = 4 by simp]
    simp only [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0)]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith

lemma nonzero_sub {z : ℂ} (hz : z ≠ 0) : (z : OnePoint ℂ) ∈ ⋃ k, S k := by
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 hz) (by norm_num : (1 : ℝ) < 4)
  exact mem_iUnion.2 ⟨k, ⟨z, hk, rfl⟩⟩

theorem main_proof : type_of% @OMA.S_mo_158371.main := by
  rintro ⟨μ, hpos, hfin, hμ⟩
  -- every annulus has the same measure
  have hstep : ∀ k : ℤ, μ (S k) = μ (S (k + 1)) := fun k => by
    rw [← (hμ Dm).measure_preimage (S_meas (k + 1)).nullMeasurableSet, pre_S]
  have hall : ∀ k : ℤ, μ (S k) = μ (S 0) := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [← hstep, ih]
    | pred i ih => rw [hstep, sub_add_cancel, ih]
  have h0 : μ (S 0) = 0 := by
    by_contra hc
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc hfin.ne
    have hU : μ (⋃ i ∈ Finset.range N, S (i : ℤ)) = ∑ i ∈ Finset.range N, μ (S (i : ℤ)) :=
      measure_biUnion_finset (fun i _ j _ hij => S_disj (by exact_mod_cast hij))
        (fun i _ => S_meas _)
    simp only [hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hU
    have := measure_mono (μ := μ) (subset_univ (⋃ i ∈ Finset.range N, S (i : ℤ)))
    rw [hU] at this
    exact absurd hN (not_lt.2 this)
  have hS : μ (⋃ k, S k) = 0 := measure_iUnion_null fun k => by rw [hall, h0]
  have hpt : ∀ z : ℂ, z ≠ 0 → μ {(z : OnePoint ℂ)} = 0 := fun z hz =>
    measure_mono_null (singleton_subset_iff.2 (nonzero_sub hz)) hS
  -- the point 0
  have hT : (fun x : OnePoint ℂ => Tm.toGL • x) ⁻¹' {((1 : ℂ) : OnePoint ℂ)} =
      {((0 : ℂ) : OnePoint ℂ)} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [T_inf]
    | coe z => simp [T_coe]
  have hzero : μ {((0 : ℂ) : OnePoint ℂ)} = 0 := by
    rw [← hT, (hμ Tm).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact hpt 1 one_ne_zero
  -- the point at infinity
  have hW : (fun x : OnePoint ℂ => Wm.toGL • x) ⁻¹' {(∞ : OnePoint ℂ)} =
      {((0 : ℂ) : OnePoint ℂ)} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [W_inf]
    | coe z => simp [W_coe]
  have hinf : μ {(∞ : OnePoint ℂ)} = 0 := by
    rw [← (hμ Wm).measure_preimage (measurableSet_singleton _).nullMeasurableSet, hW]
    exact hzero
  -- everything is covered
  have hcov : (univ : Set (OnePoint ℂ)) ⊆
      {(∞ : OnePoint ℂ)} ∪ {((0 : ℂ) : OnePoint ℂ)} ∪ ⋃ k, S k := by
    intro x _
    induction x using OnePoint.rec with
    | infty => exact Or.inl (Or.inl rfl)
    | coe z =>
      by_cases hz : z = 0
      · exact Or.inl (Or.inr (by rw [hz]; rfl))
      · exact Or.inr (nonzero_sub hz)
  have : μ univ = 0 := measure_mono_null hcov
    (measure_union_null (measure_union_null hinf hzero) hS)
  rw [this] at hpos
  exact lt_irrefl _ hpos

end OMA.M158371

theorem OMA.solution : type_of% @OMA.S_mo_158371.main := OMA.M158371.main_proof
