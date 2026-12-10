import OMAStatements.S_mo_160636
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

open scoped ComplexInnerProductSpace Topology BigOperators

namespace OMA.S_mo_160636

section SchattenClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set S := ∑ i ∈ s, f i
  have hS0 : 0 ≤ S := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS0 with hS | hS
  · have hzero : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS.symm
    rw [← hS, Real.zero_rpow (ne_of_gt hp0)]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by
      rw [hzero i hi, Real.zero_rpow (ne_of_gt hp0)])
  · have hdiv : ∑ i ∈ s, (f i / S) ^ p ≤ 1 := by
      calc ∑ i ∈ s, (f i / S) ^ p
          ≤ ∑ i ∈ s, f i / S := by
            apply Finset.sum_le_sum
            intro i hi
            have hfi : 0 ≤ f i := hf i hi
            have hle1 : f i / S ≤ 1 := (div_le_one hS).mpr (Finset.single_le_sum hf hi)
            rcases eq_or_lt_of_le (div_nonneg hfi hS0) with h0 | hpos
            · rw [← h0, Real.zero_rpow (ne_of_gt hp0)]
            · calc (f i / S) ^ p ≤ (f i / S) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp
                _ = f i / S := Real.rpow_one _
        _ = (∑ i ∈ s, f i) / S := (Finset.sum_div s f S).symm
        _ = 1 := div_self (ne_of_gt hS)
    have hSp : 0 < S ^ p := Real.rpow_pos_of_pos hS p
    calc ∑ i ∈ s, f i ^ p
        = (∑ i ∈ s, (f i / S) ^ p) * S ^ p := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Real.div_rpow (hf i hi) hS0, div_mul_cancel₀ _ (ne_of_gt hSp)]
      _ ≤ 1 * S ^ p := mul_le_mul_of_nonneg_right hdiv (le_of_lt hSp)
      _ = S ^ p := one_mul _

/-- The Schatten `p`-norm of a bounded operator `A ∈ B(H)`. -/
noncomputable def schattenNorm (p : ℝ) (A : H →L[ℂ] H) : ℝ :=
  (sSup (schattenSumSet H p A)) ^ (1 / p)

omit [CompleteSpace H] in
lemma zero_mem_schattenSumSet (p : ℝ) (A : H →L[ℂ] H) :
    (0 : ℝ) ∈ schattenSumSet H p A := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · simp

omit [CompleteSpace H] in
lemma schattenSumSet_nonempty (p : ℝ) (A : H →L[ℂ] H) :
    (schattenSumSet H p A).Nonempty :=
  ⟨0, zero_mem_schattenSumSet p A⟩

omit [CompleteSpace H] in
lemma schattenSumSet_nonneg {p : ℝ} {A : H →L[ℂ] H} {s : ℝ}
    (hs : s ∈ schattenSumSet H p A) : 0 ≤ s := by
  rcases hs with ⟨n, e, f, _, _, rfl⟩
  exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) p)

omit [CompleteSpace H] in
lemma sSup_schattenSumSet_nonneg {p : ℝ} {A : H →L[ℂ] H} (hA : IsSchatten H p A) :
    0 ≤ sSup (schattenSumSet H p A) :=
  le_csSup hA (zero_mem_schattenSumSet p A)

omit [CompleteSpace H] in
lemma schattenNorm_nonneg (p : ℝ) (A : H →L[ℂ] H) : 0 ≤ schattenNorm p A := by
  unfold schattenNorm
  exact Real.rpow_nonneg (Real.sSup_nonneg fun s hs => schattenSumSet_nonneg hs) _

omit [CompleteSpace H] in
lemma schattenNorm_rpow_eq {p : ℝ} (hp : 1 ≤ p) {A : H →L[ℂ] H} (hA : IsSchatten H p A) :
    schattenNorm p A ^ p = sSup (schattenSumSet H p A) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  unfold schattenNorm
  rw [← Real.rpow_mul (sSup_schattenSumSet_nonneg hA), one_div_mul_cancel hp0, Real.rpow_one]

omit [CompleteSpace H] in
lemma sum_inner_le_schattenNorm_rpow {p : ℝ} (hp : 1 ≤ p) {A : H →L[ℂ] H} (hA : IsSchatten H p A)
    {n : ℕ} {e f : Fin n → H} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) :
    ∑ i : Fin n, ‖@inner ℂ H _ (e i) (A (f i))‖ ^ p ≤ schattenNorm p A ^ p := by
  rw [schattenNorm_rpow_eq hp hA]
  exact le_csSup hA ⟨n, e, f, he, hf, rfl⟩

omit [CompleteSpace H] in
lemma le_schattenNorm_iff {p : ℝ} (hp : 1 ≤ p) {A : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C) :
    (∀ (n : ℕ) (e f : Fin n → H), Orthonormal ℂ e → Orthonormal ℂ f →
      ∑ i : Fin n, ‖@inner ℂ H _ (e i) (A (f i))‖ ^ p ≤ C ^ p) →
    IsSchatten H p A ∧ schattenNorm p A ≤ C := by
  intro hbound
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hbdd : IsSchatten H p A := by
    refine ⟨C ^ p, ?_⟩
    rintro s ⟨n, e, f, he, hf, rfl⟩
    exact hbound n e f he hf
  refine ⟨hbdd, ?_⟩
  unfold schattenNorm
  have hsup : sSup (schattenSumSet H p A) ≤ C ^ p := by
    apply csSup_le (schattenSumSet_nonempty p A)
    rintro s ⟨n, e, f, he, hf, rfl⟩
    exact hbound n e f he hf
  calc (sSup (schattenSumSet H p A)) ^ (1 / p)
      ≤ (C ^ p) ^ (1 / p) := Real.rpow_le_rpow (sSup_schattenSumSet_nonneg hbdd) hsup
        (by positivity)
    _ = C := by rw [← Real.rpow_mul hC, mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]

omit [CompleteSpace H] in
lemma opNorm_le_schattenNorm {p : ℝ} (hp : 1 ≤ p) {A : H →L[ℂ] H} (hA : IsSchatten H p A) :
    ‖A‖ ≤ schattenNorm p A := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  apply ContinuousLinearMap.opNorm_le_bound _ (schattenNorm_nonneg p A)
  intro x
  by_cases hx : x = 0
  · simp [hx]
  by_cases hAx : A x = 0
  · simp [hAx]; exact mul_nonneg (schattenNorm_nonneg p A) (norm_nonneg x)
  let f : Fin 1 → H := fun _ => (‖x‖⁻¹ : ℂ) • x
  let e : Fin 1 → H := fun _ => (‖A x‖⁻¹ : ℂ) • A x
  have hf : Orthonormal ℂ f := by
    refine ⟨fun _ => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    simp [f, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : Orthonormal ℂ e := by
    refine ⟨fun _ => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAx)]
  have hsum := sum_inner_le_schattenNorm_rpow hp hA he hf
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, e, f] at hsum
  have hval : ‖@inner ℂ H _ ((‖A x‖⁻¹ : ℂ) • A x) (A ((‖x‖⁻¹ : ℂ) • x))‖ = ‖A x‖ / ‖x‖ := by
    rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hAx0 : ‖A x‖ ≠ 0 := norm_ne_zero_iff.mpr hAx
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    change ‖A x‖⁻¹ * (‖x‖⁻¹ * ‖(‖A x‖ : ℂ)‖ ^ 2) = ‖A x‖ / ‖x‖
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    field_simp
  rw [hval] at hsum
  have hle : ‖A x‖ / ‖x‖ ≤ schattenNorm p A := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) p)
      hsum (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← Real.rpow_mul (schattenNorm_nonneg p A),
      mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one, Real.rpow_one] at h1
    exact h1
  exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp hle

omit [CompleteSpace H] in
lemma isSchatten_zero {p : ℝ} (hp : 1 ≤ p) :
    IsSchatten H p (0 : H →L[ℂ] H) ∧ schattenNorm p (0 : H →L[ℂ] H) = 0 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h := le_schattenNorm_iff hp (A := (0 : H →L[ℂ] H)) (C := 0) le_rfl (by
    intro n e f _ _
    simp [Real.zero_rpow (ne_of_gt hp0)])
  exact ⟨h.1, le_antisymm h.2 (schattenNorm_nonneg p 0)⟩

omit [CompleteSpace H] in
lemma isSchatten_smul {p : ℝ} (hp : 1 ≤ p) (c : ℂ) {A : H →L[ℂ] H} (hA : IsSchatten H p A) :
    IsSchatten H p (c • A) ∧ schattenNorm p (c • A) = ‖c‖ * schattenNorm p A := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hle := le_schattenNorm_iff hp (A := c • A) (C := ‖c‖ * schattenNorm p A)
    (mul_nonneg (norm_nonneg c) (schattenNorm_nonneg p A)) (by
    intro n e f he hf
    calc ∑ i : Fin n, ‖@inner ℂ H _ (e i) ((c • A) (f i))‖ ^ p
        = ∑ i : Fin n, ‖c‖ ^ p * ‖@inner ℂ H _ (e i) (A (f i))‖ ^ p := by
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_apply, inner_smul_right, norm_mul,
            Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
      _ = ‖c‖ ^ p * ∑ i : Fin n, ‖@inner ℂ H _ (e i) (A (f i))‖ ^ p := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖c‖ ^ p * schattenNorm p A ^ p :=
          mul_le_mul_of_nonneg_left (sum_inner_le_schattenNorm_rpow hp hA he hf)
            (Real.rpow_nonneg (norm_nonneg c) p)
      _ = (‖c‖ * schattenNorm p A) ^ p :=
          (Real.mul_rpow (norm_nonneg c) (schattenNorm_nonneg p A)).symm)
  refine ⟨hle.1, le_antisymm hle.2 ?_⟩
  by_cases hc : c = 0
  · simp [hc, schattenNorm_nonneg]
  · have hback := le_schattenNorm_iff hp (A := c⁻¹ • (c • A))
      (C := ‖c⁻¹‖ * schattenNorm p (c • A))
      (mul_nonneg (norm_nonneg _) (schattenNorm_nonneg p _)) (by
      intro n e f he hf
      calc ∑ i : Fin n, ‖@inner ℂ H _ (e i) ((c⁻¹ • (c • A)) (f i))‖ ^ p
          = ∑ i : Fin n, ‖c⁻¹‖ ^ p * ‖@inner ℂ H _ (e i) ((c • A) (f i))‖ ^ p := by
            apply Finset.sum_congr rfl
            intro i _
            rw [smul_apply, inner_smul_right, norm_mul,
              Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        _ = ‖c⁻¹‖ ^ p * ∑ i : Fin n, ‖@inner ℂ H _ (e i) ((c • A) (f i))‖ ^ p :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ‖c⁻¹‖ ^ p * schattenNorm p (c • A) ^ p :=
            mul_le_mul_of_nonneg_left (sum_inner_le_schattenNorm_rpow hp hle.1 he hf)
              (Real.rpow_nonneg (norm_nonneg _) p)
        _ = (‖c⁻¹‖ * schattenNorm p (c • A)) ^ p :=
            (Real.mul_rpow (norm_nonneg _) (schattenNorm_nonneg p _)).symm)
    rw [inv_smul_smul₀ hc, norm_inv] at hback
    have hmul := mul_le_mul_of_nonneg_left hback.2 (norm_nonneg c)
    rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at hmul

omit [CompleteSpace H] in
lemma isSchatten_add {p : ℝ} (hp : 1 ≤ p) {A B : H →L[ℂ] H}
    (hA : IsSchatten H p A) (hB : IsSchatten H p B) :
    IsSchatten H p (A + B) ∧ schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  apply le_schattenNorm_iff hp (add_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg p B))
  intro n e f he hf
  have h1 : (∑ i : Fin n, ‖@inner ℂ H _ (e i) ((A + B) (f i))‖ ^ p) ^ (1 / p) ≤
      (∑ i : Fin n, ‖@inner ℂ H _ (e i) (A (f i))‖ ^ p) ^ (1 / p) +
      (∑ i : Fin n, ‖@inner ℂ H _ (e i) (B (f i))‖ ^ p) ^ (1 / p) := by
    let u : Fin n → ℝ := fun i => ‖@inner ℂ H _ (e i) (A (f i))‖
    let v : Fin n → ℝ := fun i => ‖@inner ℂ H _ (e i) (B (f i))‖
    have htri : ∀ i : Fin n, ‖@inner ℂ H _ (e i) ((A + B) (f i))‖ ^ p ≤ |u i + v i| ^ p := by
      intro i
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      apply Real.rpow_le_rpow (norm_nonneg _) _ (le_of_lt hp0)
      simpa [add_apply, inner_add_right] using
        norm_add_le (@inner ℂ H _ (e i) (A (f i))) (@inner ℂ H _ (e i) (B (f i)))
    have hmink := Real.Lp_add_le (Finset.univ : Finset (Fin n)) u v hp
    simp only [u, v, abs_of_nonneg (norm_nonneg _)] at hmink
    calc (∑ i : Fin n, ‖@inner ℂ H _ (e i) ((A + B) (f i))‖ ^ p) ^ (1 / p)
        ≤ (∑ i : Fin n, |u i + v i| ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p)
            (Finset.sum_le_sum fun i _ => htri i) (by positivity)
      _ ≤ _ := hmink
  have hA' : (∑ i : Fin n, ‖@inner ℂ H _ (e i) (A (f i))‖ ^ p) ^ (1 / p) ≤ schattenNorm p A := by
    calc (∑ i : Fin n, ‖@inner ℂ H _ (e i) (A (f i))‖ ^ p) ^ (1 / p)
        ≤ (schattenNorm p A ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p)
            (sum_inner_le_schattenNorm_rpow hp hA he hf) (by positivity)
      _ = schattenNorm p A := by
          rw [← Real.rpow_mul (schattenNorm_nonneg p A), mul_one_div_cancel (ne_of_gt hp0),
            Real.rpow_one]
  have hB' : (∑ i : Fin n, ‖@inner ℂ H _ (e i) (B (f i))‖ ^ p) ^ (1 / p) ≤ schattenNorm p B := by
    calc (∑ i : Fin n, ‖@inner ℂ H _ (e i) (B (f i))‖ ^ p) ^ (1 / p)
        ≤ (schattenNorm p B ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p)
            (sum_inner_le_schattenNorm_rpow hp hB he hf) (by positivity)
      _ = schattenNorm p B := by
          rw [← Real.rpow_mul (schattenNorm_nonneg p B), mul_one_div_cancel (ne_of_gt hp0),
            Real.rpow_one]
  have hle : (∑ i : Fin n, ‖@inner ℂ H _ (e i) ((A + B) (f i))‖ ^ p) ^ (1 / p) ≤
      schattenNorm p A + schattenNorm p B := le_trans h1 (add_le_add hA' hB')
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p) _)
    hle (le_of_lt hp0)
  rwa [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p),
    one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one] at hpow

/-- Rank-one operator `u ↦ ⟪y, u⟫_ℂ • x` on `H`. -/
noncomputable def rankOne (x y : H) : H →L[ℂ] H :=
  (innerSL ℂ y).smulRight x

omit [CompleteSpace H] in
@[simp] lemma rankOne_apply (x y u : H) :
    rankOne x y u = @inner ℂ H _ y u • x := rfl

lemma rankOne_comp_right (x y : H) (D : H →L[ℂ] H) :
    (rankOne x y).comp D = rankOne x (D.adjoint y) := by
  ext u
  simp [rankOne_apply, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H] in
lemma rankOne_comp_left (x y : H) (D : H →L[ℂ] H) :
    D.comp (rankOne x y) = rankOne (D x) y := by
  ext u
  simp [rankOne_apply]

omit [CompleteSpace H] in
lemma isSchatten_rankOne {p : ℝ} (hp : 1 ≤ p) (x y : H) :
    IsSchatten H p (rankOne x y) ∧ schattenNorm p (rankOne x y) = ‖x‖ * ‖y‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hle := le_schattenNorm_iff hp (A := rankOne x y) (C := ‖x‖ * ‖y‖)
    (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (by
    intro n e f he hf
    have hcs : ∑ i : Fin n, ‖@inner ℂ H _ (e i) x‖ * ‖@inner ℂ H _ y (f i)‖ ≤ ‖x‖ * ‖y‖ := by
      have hsq : (∑ i : Fin n, ‖@inner ℂ H _ (e i) x‖ * ‖@inner ℂ H _ y (f i)‖) ^ 2 ≤
          (∑ i : Fin n, ‖@inner ℂ H _ (e i) x‖ ^ 2) * (∑ i : Fin n, ‖@inner ℂ H _ (f i) y‖ ^ 2) := by
        have heq : ∑ i : Fin n, ‖@inner ℂ H _ y (f i)‖ ^ 2 =
            ∑ i : Fin n, ‖@inner ℂ H _ (f i) y‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← inner_conj_symm, RCLike.norm_conj]
        rw [← heq]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i => ‖@inner ℂ H _ (e i) x‖) (fun i => ‖@inner ℂ H _ y (f i)‖)
      have hb1 : ∑ i : Fin n, ‖@inner ℂ H _ (e i) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        he.sum_inner_products_le x
      have hb2 : ∑ i : Fin n, ‖@inner ℂ H _ (f i) y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
        hf.sum_inner_products_le y
      have hprod : (∑ i : Fin n, ‖@inner ℂ H _ (e i) x‖ * ‖@inner ℂ H _ y (f i)‖) ^ 2 ≤
          (‖x‖ * ‖y‖) ^ 2 := by
        calc (∑ i : Fin n, ‖@inner ℂ H _ (e i) x‖ * ‖@inner ℂ H _ y (f i)‖) ^ 2
            ≤ (∑ i : Fin n, ‖@inner ℂ H _ (e i) x‖ ^ 2) *
              (∑ i : Fin n, ‖@inner ℂ H _ (f i) y‖ ^ 2) := hsq
          _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
              mul_le_mul hb1 hb2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
          _ = (‖x‖ * ‖y‖) ^ 2 := by ring
      nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
        (fun i _ => mul_nonneg (norm_nonneg (@inner ℂ H _ (e i) x))
          (norm_nonneg (@inner ℂ H _ y (f i)))), mul_nonneg (norm_nonneg x) (norm_nonneg y)]
    calc ∑ i : Fin n, ‖@inner ℂ H _ (e i) (rankOne x y (f i))‖ ^ p
        = ∑ i : Fin n, (‖@inner ℂ H _ (e i) x‖ * ‖@inner ℂ H _ y (f i)‖) ^ p := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [rankOne_apply, inner_smul_right, norm_mul, mul_comm]
      _ ≤ (∑ i : Fin n, ‖@inner ℂ H _ (e i) x‖ * ‖@inner ℂ H _ y (f i)‖) ^ p :=
          sum_rpow_le_rpow_sum Finset.univ (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp
      _ ≤ (‖x‖ * ‖y‖) ^ p :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            hcs (le_of_lt hp0))
  refine ⟨hle.1, le_antisymm hle.2 ?_⟩
  have hop : ‖rankOne x y‖ = ‖x‖ * ‖y‖ := by
    rw [rankOne, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  rw [← hop]
  exact opNorm_le_schattenNorm hp hle.1

/-- Unitary operators preserve the Schatten `p`-class and norm on both sides. -/
lemma isSchatten_unitary_left {p : ℝ} (hp : 1 ≤ p) {U A : H →L[ℂ] H}
    (_hU1 : U.adjoint.comp U = 1) (hU2 : U.comp U.adjoint = 1) (hA : IsSchatten H p A) :
    IsSchatten H p (U.comp A) ∧ schattenNorm p (U.comp A) ≤ schattenNorm p A := by
  apply le_schattenNorm_iff hp (schattenNorm_nonneg p A)
  intro n e f he hf
  have he' : Orthonormal ℂ (fun i => U.adjoint (e i)) := by
    have hinner : ∀ u v : H, @inner ℂ H _ (U.adjoint u) (U.adjoint v) = @inner ℂ H _ u v := by
      intro u v
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h : U (U.adjoint v) = v := congr_arg (fun T : H →L[ℂ] H => T v) hU2
      rw [h]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h1 := hinner (e i) (e i)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have h2 : ‖U.adjoint (e i)‖ ^ 2 = ‖e i‖ ^ 2 := by exact_mod_cast h1
      rw [he.1 i] at h2
      nlinarith [norm_nonneg (U.adjoint (e i))]
    · dsimp only; rw [hinner, he.2 hij]
  have heq : ∑ i : Fin n, ‖@inner ℂ H _ (e i) ((U.comp A) (f i))‖ ^ p =
      ∑ i : Fin n, ‖@inner ℂ H _ (U.adjoint (e i)) (A (f i))‖ ^ p := by
    apply Finset.sum_congr rfl
    intro i _
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [heq]
  exact sum_inner_le_schattenNorm_rpow hp hA he' hf

lemma isSchatten_unitary_right {p : ℝ} (hp : 1 ≤ p) {U A : H →L[ℂ] H}
    (hU1 : U.adjoint.comp U = 1) (_hU2 : U.comp U.adjoint = 1) (hA : IsSchatten H p A) :
    IsSchatten H p (A.comp U) ∧ schattenNorm p (A.comp U) ≤ schattenNorm p A := by
  apply le_schattenNorm_iff hp (schattenNorm_nonneg p A)
  intro n e f he hf
  have hf' : Orthonormal ℂ (fun i => U (f i)) := by
    have hinner : ∀ u v : H, @inner ℂ H _ (U u) (U v) = @inner ℂ H _ u v := by
      intro u v
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have h : U.adjoint (U u) = u := congr_arg (fun T : H →L[ℂ] H => T u) hU1
      rw [h]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h1 := hinner (f i) (f i)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have h2 : ‖U (f i)‖ ^ 2 = ‖f i‖ ^ 2 := by exact_mod_cast h1
      rw [hf.1 i] at h2
      nlinarith [norm_nonneg (U (f i))]
    · dsimp only; rw [hinner, hf.2 hij]
  exact sum_inner_le_schattenNorm_rpow hp hA he hf'

/-- Elementary bound `catalan n ≤ 4 ^ n` for the Catalan power series of `√(1 - 4 z)`. -/
private lemma catalan_le_four_pow (n : ℕ) : (catalan n : ℝ) ≤ 4 ^ n := by
  have hnat : catalan n ≤ 4 ^ n := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_le_of_le_mul (le_trans (Nat.centralBinom_le_four_pow n) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  exact_mod_cast hnat

/-- Every self-adjoint operator `S` with `‖S‖ ≤ 1 / 2` is the average of two unitaries
`U₊ = S + i R` and `U₋ = S - i R`, where `R = 1 - 2 ∑' n, C_n (S^2 / 4)^(n+1)` satisfies `R^2 = 1 - S^2`. -/
lemma selfAdjoint_eq_avg_unitaries {S : H →L[ℂ] H} (hSadj : S.adjoint = S) (hSnorm : ‖S‖ ≤ 1 / 2) :
    ∃ U₁ U₂ : H →L[ℂ] H,
      U₁.adjoint.comp U₁ = 1 ∧ U₁.comp U₁.adjoint = 1 ∧
      U₂.adjoint.comp U₂ = 1 ∧ U₂.comp U₂.adjoint = 1 ∧
      S = (1 / 2 : ℂ) • (U₁ + U₂) := by
  let Z : H →L[ℂ] H := (1 / 4 : ℂ) • (S * S)
  have hadj_smul : ∀ (a : ℂ) (X : H →L[ℂ] H), (a • X).adjoint = (starRingEnd ℂ a) • X.adjoint :=
    fun a X => map_smulₛₗ ContinuousLinearMap.adjoint a X
  have hadj_mul : ∀ X Y : H →L[ℂ] H, (X * Y).adjoint = Y.adjoint * X.adjoint :=
    fun X Y => ContinuousLinearMap.adjoint_comp X Y
  have hZadj : Z.adjoint = Z := by
    simp only [Z, hadj_smul, hadj_mul, hSadj]
    congr 1
    simp [map_ofNat]
  have hZnorm : ‖Z‖ ≤ 1 / 16 := by
    have hSS : ‖S * S‖ ≤ 1 / 4 := by
      calc ‖S * S‖ ≤ ‖S‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le S S
        _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hSnorm hSnorm (norm_nonneg _) (by positivity)
        _ = 1 / 4 := by norm_num
    calc ‖Z‖ = ‖(1 / 4 : ℂ)‖ * ‖S * S‖ := norm_smul _ _
      _ ≤ (1 / 4) * (1 / 4) := by
        have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
        rw [h14]
        exact mul_le_mul_of_nonneg_left hSS (by positivity)
      _ = 1 / 16 := by norm_num
  let term : ℕ → H →L[ℂ] H := fun n => (catalan n : ℂ) • Z ^ (n + 1)
  have hterm_norm : ∀ n : ℕ, ‖term n‖ ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    have hpow : ‖Z ^ (n + 1)‖ ≤ (1 / 16 : ℝ) ^ (n + 1) := by
      calc ‖Z ^ (n + 1)‖ ≤ ‖Z‖ ^ (n + 1) := norm_pow_le' Z (Nat.succ_pos n)
        _ ≤ (1 / 16 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hZnorm _
    have hcat : ‖(catalan n : ℂ)‖ ≤ 4 ^ n := by
      rw [Complex.norm_natCast]
      exact catalan_le_four_pow n
    calc ‖term n‖ = ‖(catalan n : ℂ)‖ * ‖Z ^ (n + 1)‖ := norm_smul _ _
      _ ≤ 4 ^ n * (1 / 16 : ℝ) ^ (n + 1) :=
        mul_le_mul hcat hpow (norm_nonneg _) (by positivity)
      _ = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        norm_num
        ring
  have hsumm_norm : Summable (fun n => ‖term n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm ?_
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (1 / 16)
  have hsumm : Summable term := hsumm_norm.of_norm
  let T : H →L[ℂ] H := ∑' n : ℕ, term n
  have hT_hasSum : HasSum term T := hsumm.hasSum
  have hT_sq : T * T = T - Z := by
    have hdiag : ∀ n : ℕ, ∑ ij ∈ Finset.antidiagonal n, term ij.1 * term ij.2 = term (n + 1) := by
      intro n
      simp only [term, catalan_succ', Nat.cast_sum, Nat.cast_mul, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rw [smul_mul_smul_comm, ← pow_add]
      congr 2
      omega
    have hT0 : term 0 = Z := by simp [term]
    suffices hgen : ∀ (g : ℕ → H →L[ℂ] H) (L : H →L[ℂ] H),
        HasSum g L →
        (∀ n, ‖g n‖ ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n) →
        (∀ n, ∑ ij ∈ Finset.antidiagonal n, g ij.1 * g ij.2 = g (n + 1)) →
        L * L = L - g 0 by
      simpa [hT0] using hgen term T hT_hasSum hterm_norm hdiag
    intro g L hg_sum hg_norm hg_diag
    have hmul_tendsto : Filter.Tendsto
        (fun N => (∑ i ∈ Finset.range N, g i) * (∑ j ∈ Finset.range N, g j))
        Filter.atTop (𝓝 (L * L)) :=
      hg_sum.tendsto_sum_nat.mul hg_sum.tendsto_sum_nat
    have hshift_tendsto : Filter.Tendsto
        (fun N => ∑ k ∈ Finset.range N, g (k + 1))
        Filter.atTop (𝓝 (L - g 0)) := by
      have h1 : Filter.Tendsto (fun N => (∑ k ∈ Finset.range (N + 1), g k) - g 0)
          Filter.atTop (𝓝 (L - g 0)) :=
        (hg_sum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
      refine h1.congr fun N => ?_
      rw [Finset.sum_range_succ', add_sub_cancel_right]
    have hsq_le : ∀ N : ℕ, 4 ≤ N → (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ N := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
        have hstep : ((k : ℝ) + 1) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
        calc ((k + 1 : ℕ) : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 := by push_cast; ring
          _ ≤ 2 * (k : ℝ) ^ 2 := hstep
          _ ≤ 2 * (2 : ℝ) ^ k := by linarith
          _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
    have hdiff_zero : Filter.Tendsto
        (fun N => (∑ i ∈ Finset.range N, g i) * (∑ j ∈ Finset.range N, g j) -
          ∑ k ∈ Finset.range N, g (k + 1))
        Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ N : ℕ, 4 ≤ N →
          ‖(∑ i ∈ Finset.range N, g i) * (∑ j ∈ Finset.range N, g j) -
            ∑ k ∈ Finset.range N, g (k + 1)‖ ≤ (1 / 2 : ℝ) ^ N := by
        intro N hN
        have hexp : (∑ i ∈ Finset.range N, g i) * (∑ j ∈ Finset.range N, g j) =
            ∑ p ∈ Finset.range N ×ˢ Finset.range N, g p.1 * g p.2 := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
        have hsub : ∑ k ∈ Finset.range N, g (k + 1) =
            ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
              g p.1 * g p.2 := by
          trans ∑ k ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal k, g p.1 * g p.2
          · exact Finset.sum_congr rfl fun k _ => (hg_diag k).symm
          · rw [Finset.sum_sigma']
            refine Finset.sum_nbij'
              (fun x => x.2)
              (fun p => ⟨p.1 + p.2, p⟩)
              (fun x hx => ?_)
              (fun p hp => ?_)
              (fun x hx => ?_)
              (fun p _ => rfl)
              (fun _ _ => rfl)
            · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨by omega, by omega⟩, by omega⟩
            · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
              exact ⟨hp.2, trivial⟩
            · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
              ext <;> [exact hx.2; rfl]
        rw [hexp, hsub, ← Finset.sum_sdiff (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 < N) (Finset.range N ×ˢ Finset.range N)), add_sub_cancel_right]
        set Sdiff := (Finset.range N ×ˢ Finset.range N) \
          (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N)
        have hcard : (Sdiff.card : ℝ) ≤ (N : ℝ) ^ 2 := by
          have hc : Sdiff.card ≤ (Finset.range N ×ˢ Finset.range N).card :=
            Finset.card_le_card Finset.sdiff_subset
          rw [Finset.card_product, Finset.card_range] at hc
          have hcR : (Sdiff.card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hc
          simpa [sq] using hcR
        have hterm_le : ∀ p ∈ Sdiff, ‖g p.1 * g p.2‖ ≤ (1 / 4 : ℝ) ^ N := by
          intro p hp
          simp only [Sdiff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, not_and, not_lt] at hp
          have hge : N ≤ p.1 + p.2 := hp.2 hp.1
          calc ‖g p.1 * g p.2‖ ≤ ‖g p.1‖ * ‖g p.2‖ := norm_mul_le _ _
            _ ≤ ((1 / 16 : ℝ) * (1 / 4 : ℝ) ^ p.1) * ((1 / 16 : ℝ) * (1 / 4 : ℝ) ^ p.2) :=
                mul_le_mul (hg_norm p.1) (hg_norm p.2) (norm_nonneg _) (by positivity)
            _ = (1 / 256 : ℝ) * (1 / 4 : ℝ) ^ (p.1 + p.2) := by rw [pow_add]; ring
            _ ≤ 1 * (1 / 4 : ℝ) ^ N := by
                apply mul_le_mul (by norm_num)
                  (pow_le_pow_of_le_one (by positivity) (by norm_num) hge)
                  (by positivity) (by norm_num)
            _ = (1 / 4 : ℝ) ^ N := one_mul _
        calc ‖∑ p ∈ Sdiff, g p.1 * g p.2‖
            ≤ ∑ p ∈ Sdiff, ‖g p.1 * g p.2‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ Sdiff, (1 / 4 : ℝ) ^ N := Finset.sum_le_sum hterm_le
          _ = (Sdiff.card : ℝ) * (1 / 4 : ℝ) ^ N := by simp
          _ ≤ (N : ℝ) ^ 2 * (1 / 4 : ℝ) ^ N :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ (2 : ℝ) ^ N * (1 / 4 : ℝ) ^ N :=
              mul_le_mul_of_nonneg_right (hsq_le N hN) (by positivity)
          _ = (1 / 2 : ℝ) ^ N := by rw [← mul_pow]; norm_num
      refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨4, fun N hN => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound N hN⟩)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    have hlim : Filter.Tendsto
        (fun N => (∑ i ∈ Finset.range N, g i) * (∑ j ∈ Finset.range N, g j) -
          ∑ k ∈ Finset.range N, g (k + 1))
        Filter.atTop (𝓝 (L * L - (L - g 0))) :=
      hmul_tendsto.sub hshift_tendsto
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim hdiff_zero)
  have hT_adj : T.adjoint = T := by
    have hadj_pow : ∀ m : ℕ, (Z ^ m).adjoint = Z ^ m := by
      intro m
      induction m with
      | zero => exact ContinuousLinearMap.adjoint_id
      | succ m ih =>
        rw [pow_succ, hadj_mul, hZadj, ih, ← pow_succ', pow_succ]
    have hadj_term : ∀ n : ℕ, (term n).adjoint = term n := by
      intro n
      simp only [term, hadj_smul, Complex.conj_natCast, hadj_pow]
    have h1 : HasSum (fun n => (term n).adjoint) T.adjoint :=
      hT_hasSum.map ContinuousLinearMap.adjoint.toLinearMap
        ContinuousLinearMap.adjoint.continuous
    simp only [hadj_term] at h1
    exact h1.unique hT_hasSum
  have hT_comm : T * S = S * T := by
    have hcomm_term : ∀ n : ℕ, term n * S = S * term n := by
      intro n
      have hZS : Z * S = S * Z := by
        simp only [Z, smul_mul_assoc, mul_smul_comm, mul_assoc]
      have hpowS : ∀ m : ℕ, Z ^ m * S = S * Z ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, mul_assoc, hZS, ← mul_assoc, ih, mul_assoc]
      simp only [term, smul_mul_assoc, mul_smul_comm, hpowS]
    have h1 : HasSum (fun n => term n * S) (T * S) :=
      hT_hasSum.map (LinearMap.mulRight ℂ S) (continuous_mul_const S)
    have h2 : HasSum (fun n => S * term n) (S * T) :=
      hT_hasSum.map (LinearMap.mulLeft ℂ S) (continuous_const_mul S)
    simp only [hcomm_term] at h1
    exact h1.unique h2
  let R : H →L[ℂ] H := 1 - (2 : ℂ) • T
  have hRadj : R.adjoint = R := by
    simp only [R, map_sub, hadj_smul, hT_adj]
    have h1 : (1 : H →L[ℂ] H).adjoint = 1 := ContinuousLinearMap.adjoint_id
    rw [h1, map_ofNat]
  have hRcomm : R * S = S * R := by
    simp only [R, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hT_comm]
  have hRsq : R * R = 1 - S * S := by
    have h4Z : (4 : ℂ) • Z = S * S := by
      simp only [Z, smul_smul]
      norm_num
    calc R * R = (1 - (2 : ℂ) • T) * (1 - (2 : ℂ) • T) := rfl
      _ = 1 - (4 : ℂ) • T + (4 : ℂ) • (T * T) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
          have h22 : (2 : ℂ) • ((2 : ℂ) • (T * T)) = (4 : ℂ) • (T * T) := by
            rw [smul_smul]; norm_num
          have h4T : (2 : ℂ) • T + (2 : ℂ) • T = (4 : ℂ) • T := by
            rw [← add_smul]; norm_num
          rw [smul_sub, h22]
          abel_nf
          rw [← h4T]
          abel
      _ = 1 - (4 : ℂ) • T + (4 : ℂ) • (T - Z) := by rw [hT_sq]
      _ = 1 - (4 : ℂ) • Z := by simp only [smul_sub]; abel
      _ = 1 - S * S := by rw [h4Z]
  let U₁ : H →L[ℂ] H := S + Complex.I • R
  let U₂ : H →L[ℂ] H := S - Complex.I • R
  have hU₁adj : U₁.adjoint = U₂ := by
    simp only [U₁, U₂, map_add, hadj_smul, hSadj, hRadj, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hU₂adj : U₂.adjoint = U₁ := by
    simp only [U₁, U₂, map_sub, hadj_smul, hSadj, hRadj, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hU₁₂ : U₂ * U₁ = 1 := by
    calc U₂ * U₁ = (S - Complex.I • R) * (S + Complex.I • R) := rfl
      _ = S * S + Complex.I • (S * R - R * S) - (Complex.I * Complex.I) • (R * R) := by
          simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
          abel
      _ = S * S + (1 - S * S) := by
          rw [hRcomm, sub_self, smul_zero, add_zero, Complex.I_mul_I, hRsq]
          simp
      _ = 1 := by abel
  have hU₂₁ : U₁ * U₂ = 1 := by
    calc U₁ * U₂ = (S + Complex.I • R) * (S - Complex.I • R) := rfl
      _ = S * S + Complex.I • (R * S - S * R) - (Complex.I * Complex.I) • (R * R) := by
          rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
            smul_mul_assoc, smul_smul, smul_sub]
          abel
      _ = S * S + (1 - S * S) := by
          rw [hRcomm, sub_self, smul_zero, add_zero, Complex.I_mul_I, hRsq]
          simp
      _ = 1 := by abel
  refine ⟨U₁, U₂, ?_, ?_, ?_, ?_, ?_⟩
  · change U₁.adjoint * U₁ = 1; rw [hU₁adj, hU₁₂]
  · change U₁ * U₁.adjoint = 1; rw [hU₁adj, hU₂₁]
  · change U₂.adjoint * U₂ = 1; rw [hU₂adj, hU₂₁]
  · change U₂ * U₂.adjoint = 1; rw [hU₂adj, hU₁₂]
  · simp only [U₁, U₂]
    have h2 : (S + Complex.I • R) + (S - Complex.I • R) = (2 : ℂ) • S := by
      rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num

/-- Every bounded operator `B ∈ B(H)` preserves `L^p(H)` under both left and right composition,
with explicit Schatten-norm bound `‖B A‖_p ≤ (4 ‖B‖ + 2) ‖A‖_p`. -/
lemma isSchatten_comp_left {p : ℝ} (hp : 1 ≤ p) (B : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : IsSchatten H p A) :
    IsSchatten H p (B.comp A) ∧ schattenNorm p (B.comp A) ≤ (4 * ‖B‖ + 2) * schattenNorm p A := by
  let c : ℝ := 2 * ‖B‖ + 1
  have hc_pos : 0 < c := by positivity
  let S₁ : H →L[ℂ] H := ((2 * c : ℂ)⁻¹) • (B + B.adjoint)
  let S₂ : H →L[ℂ] H := ((2 * c : ℂ)⁻¹ * (-Complex.I)) • (B - B.adjoint)
  have hadj_smul : ∀ (a : ℂ) (X : H →L[ℂ] H), (a • X).adjoint = (starRingEnd ℂ a) • X.adjoint :=
    fun a X => map_smulₛₗ ContinuousLinearMap.adjoint a X
  have hS₁adj : S₁.adjoint = S₁ := by
    simp only [S₁, hadj_smul, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
    congr 1
    simp [c, map_ofNat]
  have hS₂adj : S₂.adjoint = S₂ := by
    simp only [S₂, hadj_smul, map_sub, ContinuousLinearMap.adjoint_adjoint]
    rw [show (starRingEnd ℂ) ((2 * (c : ℂ))⁻¹ * -Complex.I) = -((2 * (c : ℂ))⁻¹ * -Complex.I) by
      simp [c, map_ofNat]]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hS₁norm : ‖S₁‖ ≤ 1 / 2 := by
    have hsum : ‖B + B.adjoint‖ ≤ 2 * ‖B‖ := by
      calc ‖B + B.adjoint‖ ≤ ‖B‖ + ‖B.adjoint‖ := norm_add_le _ _
        _ = 2 * ‖B‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
    calc ‖S₁‖ = ‖(2 * (c : ℂ))⁻¹‖ * ‖B + B.adjoint‖ := norm_smul _ _
      _ ≤ (2 * c)⁻¹ * (2 * ‖B‖) := by
        have hnormc : ‖(2 * (c : ℂ))⁻¹‖ = (2 * c)⁻¹ := by
          rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos)]
        rw [hnormc]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * c)]
        simp only [c]; linarith
  have hS₂norm : ‖S₂‖ ≤ 1 / 2 := by
    have hsub : ‖B - B.adjoint‖ ≤ 2 * ‖B‖ := by
      calc ‖B - B.adjoint‖ ≤ ‖B‖ + ‖B.adjoint‖ := norm_sub_le _ _
        _ = 2 * ‖B‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
    calc ‖S₂‖ = ‖(2 * (c : ℂ))⁻¹ * (-Complex.I)‖ * ‖B - B.adjoint‖ := norm_smul _ _
      _ ≤ (2 * c)⁻¹ * (2 * ‖B‖) := by
        have hnormc : ‖(2 * (c : ℂ))⁻¹ * (-Complex.I)‖ = (2 * c)⁻¹ := by
          rw [norm_mul, norm_neg, Complex.norm_I, mul_one, norm_inv, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos)]
        rw [hnormc]
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * c)]
        simp only [c]; linarith
  rcases selfAdjoint_eq_avg_unitaries hS₁adj hS₁norm with ⟨U₁, U₂, h11, h12, h21, h22, hS₁eq⟩
  rcases selfAdjoint_eq_avg_unitaries hS₂adj hS₂norm with ⟨V₁, V₂, hv11, hv12, hv21, hv22, hS₂eq⟩
  have hBdecomp : B = (c : ℂ) • S₁ + (Complex.I * (c : ℂ)) • S₂ := by
    have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    simp only [S₁, S₂, smul_smul, smul_add, smul_sub]
    have h1 : (c : ℂ) * (2 * (c : ℂ))⁻¹ = (1 / 2 : ℂ) := by field_simp
    have h2 : Complex.I * (c : ℂ) * ((2 * (c : ℂ))⁻¹ * -Complex.I) = (1 / 2 : ℂ) := by
      calc Complex.I * (c : ℂ) * ((2 * (c : ℂ))⁻¹ * -Complex.I)
          = -(Complex.I * Complex.I) * ((c : ℂ) * (2 * (c : ℂ))⁻¹) := by ring
        _ = 1 * (1 / 2 : ℂ) := by rw [Complex.I_mul_I, h1]; ring
        _ = 1 / 2 := one_mul _
    rw [h1, h2]
    have : (1 / 2 : ℂ) • B + (1 / 2 : ℂ) • B.adjoint + ((1 / 2 : ℂ) • B - (1 / 2 : ℂ) • B.adjoint) =
        ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • B := by
      rw [add_smul]; abel
    rw [this]; norm_num
  have hBA : B.comp A =
      ((c : ℂ) * (1 / 2 : ℂ)) • (U₁.comp A + U₂.comp A) +
      ((Complex.I * (c : ℂ)) * (1 / 2 : ℂ)) • (V₁.comp A + V₂.comp A) := by
    rw [hBdecomp, hS₁eq, hS₂eq]
    ext x
    simp [smul_smul, smul_add]
  have hu1 := isSchatten_unitary_left hp h11 h12 hA
  have hu2 := isSchatten_unitary_left hp h21 h22 hA
  have hv1 := isSchatten_unitary_left hp hv11 hv12 hA
  have hv2 := isSchatten_unitary_left hp hv21 hv22 hA
  have hUsum := isSchatten_add hp hu1.1 hu2.1
  have hVsum := isSchatten_add hp hv1.1 hv2.1
  have hUsm := isSchatten_smul hp ((c : ℂ) * (1 / 2 : ℂ)) hUsum.1
  have hVsm := isSchatten_smul hp ((Complex.I * (c : ℂ)) * (1 / 2 : ℂ)) hVsum.1
  have htot := isSchatten_add hp hUsm.1 hVsm.1
  rw [← hBA] at htot
  refine ⟨htot.1, ?_⟩
  have hnc1 : ‖(c : ℂ) * (1 / 2 : ℂ)‖ = c / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos)]
    norm_num; ring
  have hnc2 : ‖Complex.I * (c : ℂ) * (1 / 2 : ℂ)‖ = c / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hc_pos)]
    norm_num; ring
  calc schattenNorm p (B.comp A)
      ≤ schattenNorm p (((c : ℂ) * (1 / 2 : ℂ)) • (U₁.comp A + U₂.comp A)) +
        schattenNorm p (((Complex.I * (c : ℂ)) * (1 / 2 : ℂ)) • (V₁.comp A + V₂.comp A)) := htot.2
    _ = (c / 2) * schattenNorm p (U₁.comp A + U₂.comp A) +
        (c / 2) * schattenNorm p (V₁.comp A + V₂.comp A) := by
          rw [hUsm.2, hVsm.2, hnc1, hnc2]
    _ ≤ (c / 2) * (schattenNorm p A + schattenNorm p A) +
        (c / 2) * (schattenNorm p A + schattenNorm p A) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (le_trans hUsum.2 (add_le_add hu1.2 hu2.2)) (by positivity)
          · exact mul_le_mul_of_nonneg_left (le_trans hVsum.2 (add_le_add hv1.2 hv2.2)) (by positivity)
    _ = (4 * ‖B‖ + 2) * schattenNorm p A := by simp only [c]; ring

lemma isSchatten_comp_right {p : ℝ} (hp : 1 ≤ p) (B : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : IsSchatten H p A) :
    IsSchatten H p (A.comp B) ∧ schattenNorm p (A.comp B) ≤ (4 * ‖B‖ + 2) * schattenNorm p A := by
  let c : ℝ := 2 * ‖B‖ + 1
  have hc_pos : 0 < c := by positivity
  let S₁ : H →L[ℂ] H := ((2 * c : ℂ)⁻¹) • (B + B.adjoint)
  let S₂ : H →L[ℂ] H := ((2 * c : ℂ)⁻¹ * (-Complex.I)) • (B - B.adjoint)
  have hadj_smul : ∀ (a : ℂ) (X : H →L[ℂ] H), (a • X).adjoint = (starRingEnd ℂ a) • X.adjoint :=
    fun a X => map_smulₛₗ ContinuousLinearMap.adjoint a X
  have hS₁adj : S₁.adjoint = S₁ := by
    simp only [S₁, hadj_smul, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
    congr 1; simp [c, map_ofNat]
  have hS₂adj : S₂.adjoint = S₂ := by
    simp only [S₂, hadj_smul, map_sub, ContinuousLinearMap.adjoint_adjoint]
    rw [show (starRingEnd ℂ) ((2 * (c : ℂ))⁻¹ * -Complex.I) = -((2 * (c : ℂ))⁻¹ * -Complex.I) by
      simp [c, map_ofNat]]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hS₁norm : ‖S₁‖ ≤ 1 / 2 := by
    have hsum : ‖B + B.adjoint‖ ≤ 2 * ‖B‖ := by
      calc ‖B + B.adjoint‖ ≤ ‖B‖ + ‖B.adjoint‖ := norm_add_le _ _
        _ = 2 * ‖B‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
    calc ‖S₁‖ = ‖(2 * (c : ℂ))⁻¹‖ * ‖B + B.adjoint‖ := norm_smul _ _
      _ ≤ (2 * c)⁻¹ * (2 * ‖B‖) := by
        have hnormc : ‖(2 * (c : ℂ))⁻¹‖ = (2 * c)⁻¹ := by
          rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos)]
        rw [hnormc]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * c)]; simp only [c]; linarith
  have hS₂norm : ‖S₂‖ ≤ 1 / 2 := by
    have hsub : ‖B - B.adjoint‖ ≤ 2 * ‖B‖ := by
      calc ‖B - B.adjoint‖ ≤ ‖B‖ + ‖B.adjoint‖ := norm_sub_le _ _
        _ = 2 * ‖B‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
    calc ‖S₂‖ = ‖(2 * (c : ℂ))⁻¹ * (-Complex.I)‖ * ‖B - B.adjoint‖ := norm_smul _ _
      _ ≤ (2 * c)⁻¹ * (2 * ‖B‖) := by
        have hnormc : ‖(2 * (c : ℂ))⁻¹ * (-Complex.I)‖ = (2 * c)⁻¹ := by
          rw [norm_mul, norm_neg, Complex.norm_I, mul_one, norm_inv, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos)]
        rw [hnormc]; exact mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * c)]; simp only [c]; linarith
  rcases selfAdjoint_eq_avg_unitaries hS₁adj hS₁norm with ⟨U₁, U₂, h11, h12, h21, h22, hS₁eq⟩
  rcases selfAdjoint_eq_avg_unitaries hS₂adj hS₂norm with ⟨V₁, V₂, hv11, hv12, hv21, hv22, hS₂eq⟩
  have hBdecomp : B = (c : ℂ) • S₁ + (Complex.I * (c : ℂ)) • S₂ := by
    have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    simp only [S₁, S₂, smul_smul, smul_add, smul_sub]
    have h1 : (c : ℂ) * (2 * (c : ℂ))⁻¹ = (1 / 2 : ℂ) := by field_simp
    have h2 : Complex.I * (c : ℂ) * ((2 * (c : ℂ))⁻¹ * -Complex.I) = (1 / 2 : ℂ) := by
      calc Complex.I * (c : ℂ) * ((2 * (c : ℂ))⁻¹ * -Complex.I)
          = -(Complex.I * Complex.I) * ((c : ℂ) * (2 * (c : ℂ))⁻¹) := by ring
        _ = 1 * (1 / 2 : ℂ) := by rw [Complex.I_mul_I, h1]; ring
        _ = 1 / 2 := one_mul _
    rw [h1, h2]
    have : (1 / 2 : ℂ) • B + (1 / 2 : ℂ) • B.adjoint + ((1 / 2 : ℂ) • B - (1 / 2 : ℂ) • B.adjoint) =
        ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • B := by rw [add_smul]; abel
    rw [this]; norm_num
  have hAB : A.comp B =
      ((c : ℂ) * (1 / 2 : ℂ)) • (A.comp U₁ + A.comp U₂) +
      ((Complex.I * (c : ℂ)) * (1 / 2 : ℂ)) • (A.comp V₁ + A.comp V₂) := by
    rw [hBdecomp, hS₁eq, hS₂eq]
    ext x
    simp [smul_smul, smul_add]
  have hu1 := isSchatten_unitary_right hp h11 h12 hA
  have hu2 := isSchatten_unitary_right hp h21 h22 hA
  have hv1 := isSchatten_unitary_right hp hv11 hv12 hA
  have hv2 := isSchatten_unitary_right hp hv21 hv22 hA
  have hUsum := isSchatten_add hp hu1.1 hu2.1
  have hVsum := isSchatten_add hp hv1.1 hv2.1
  have hUsm := isSchatten_smul hp ((c : ℂ) * (1 / 2 : ℂ)) hUsum.1
  have hVsm := isSchatten_smul hp ((Complex.I * (c : ℂ)) * (1 / 2 : ℂ)) hVsum.1
  have htot := isSchatten_add hp hUsm.1 hVsm.1
  rw [← hAB] at htot
  refine ⟨htot.1, ?_⟩
  have hnc1 : ‖(c : ℂ) * (1 / 2 : ℂ)‖ = c / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos)]
    norm_num; ring
  have hnc2 : ‖Complex.I * (c : ℂ) * (1 / 2 : ℂ)‖ = c / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hc_pos)]
    norm_num; ring
  calc schattenNorm p (A.comp B)
      ≤ schattenNorm p (((c : ℂ) * (1 / 2 : ℂ)) • (A.comp U₁ + A.comp U₂)) +
        schattenNorm p (((Complex.I * (c : ℂ)) * (1 / 2 : ℂ)) • (A.comp V₁ + A.comp V₂)) := htot.2
    _ = (c / 2) * schattenNorm p (A.comp U₁ + A.comp U₂) +
        (c / 2) * schattenNorm p (A.comp V₁ + A.comp V₂) := by
          rw [hUsm.2, hVsm.2, hnc1, hnc2]
    _ ≤ (c / 2) * (schattenNorm p A + schattenNorm p A) +
        (c / 2) * (schattenNorm p A + schattenNorm p A) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (le_trans hUsum.2 (add_le_add hu1.2 hu2.2)) (by positivity)
          · exact mul_le_mul_of_nonneg_left (le_trans hVsum.2 (add_le_add hv1.2 hv2.2)) (by positivity)
    _ = (4 * ‖B‖ + 2) * schattenNorm p A := by simp only [c]; ring

/-- The Schatten `p`-ideal `L^p(H)` as a `ℂ`-submodule of `B(H)`. -/
def schattenSubmodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : ℝ) (hp : 1 ≤ p) : Submodule ℂ (H →L[ℂ] H) where
  carrier := { A | IsSchatten H p A }
  zero_mem' := (isSchatten_zero hp).1
  add_mem' ha hb := (isSchatten_add hp ha hb).1
  smul_mem' c _ ha := (isSchatten_smul hp c ha).1

/-- Wrapper type carrying the Banach space structure on `L^p(H)` with the Schatten `p`-norm. -/
structure SchattenSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (p : ℝ) (hp : 1 ≤ p) where
  val : H →L[ℂ] H
  mem : IsSchatten H p val

namespace SchattenSpace

variable {p : ℝ} {hp : 1 ≤ p}

lemma ext {A B : SchattenSpace H p hp} (h : A.val = B.val) : A = B := by
  cases A; cases B; congr

instance : Zero (SchattenSpace H p hp) := ⟨⟨0, (isSchatten_zero hp).1⟩⟩
instance : Add (SchattenSpace H p hp) := ⟨fun A B => ⟨A.val + B.val, (isSchatten_add hp A.mem B.mem).1⟩⟩
instance : Neg (SchattenSpace H p hp) := ⟨fun A => ⟨-A.val, by
  have := (isSchatten_smul hp (-1 : ℂ) A.mem).1
  simpa using this⟩⟩
instance : SMul ℂ (SchattenSpace H p hp) := ⟨fun c A => ⟨c • A.val, (isSchatten_smul hp c A.mem).1⟩⟩
instance : SMul ℕ (SchattenSpace H p hp) := ⟨fun n A => (n : ℂ) • A⟩
instance : SMul ℤ (SchattenSpace H p hp) := ⟨fun n A => (n : ℂ) • A⟩

@[simp] lemma zero_val : (0 : SchattenSpace H p hp).val = 0 := rfl
@[simp] lemma add_val (A B : SchattenSpace H p hp) : (A + B).val = A.val + B.val := rfl
@[simp] lemma neg_val (A : SchattenSpace H p hp) : (-A).val = -A.val := rfl
@[simp] lemma smul_val (c : ℂ) (A : SchattenSpace H p hp) : (c • A).val = c • A.val := rfl

instance : AddCommGroup (SchattenSpace H p hp) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := ext (by change ((0 : ℕ) : ℂ) • a.val = 0; simp)
  nsmul_succ n a := ext (by
    change (((n + 1 : ℕ) : ℂ) • a.val) = ((n : ℂ) • a.val) + a.val
    push_cast; rw [add_smul, one_smul])
  zsmul n a := n • a
  zsmul_zero' a := ext (by change ((0 : ℤ) : ℂ) • a.val = 0; simp)
  zsmul_succ' n a := ext (by
    change (((n.succ : ℤ) : ℂ) • a.val) = ((n : ℤ) : ℂ) • a.val + a.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n a := ext (by
    change (((Int.negSucc n : ℤ) : ℂ) • a.val) = -(((n.succ : ℤ) : ℂ) • a.val)
    push_cast; rw [neg_smul])
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)

instance : Module ℂ (SchattenSpace H p hp) where
  one_smul a := ext (one_smul ℂ a.val)
  mul_smul c d a := ext (mul_smul c d a.val)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.val b.val)
  add_smul c d a := ext (add_smul c d a.val)
  zero_smul a := ext (zero_smul ℂ a.val)

noncomputable instance : Norm (SchattenSpace H p hp) := ⟨fun A => schattenNorm p A.val⟩

lemma norm_def (A : SchattenSpace H p hp) : ‖A‖ = schattenNorm p A.val := rfl

@[simp] lemma sub_val (A B : SchattenSpace H p hp) : (A - B).val = A.val - B.val := by
  rw [sub_eq_add_neg, add_val, neg_val, ← sub_eq_add_neg]

lemma normedSpaceCore : NormedSpace.Core ℂ (SchattenSpace H p hp) where
  norm_nonneg A := schattenNorm_nonneg p A.val
  norm_eq_zero_iff A := by
    constructor
    · intro h
      have hop : ‖A.val‖ ≤ 0 := h ▸ opNorm_le_schattenNorm hp A.mem
      exact ext (norm_le_zero_iff.mp hop)
    · intro h; subst h; exact (isSchatten_zero hp).2
  norm_smul c A := (isSchatten_smul hp c A.mem).2
  norm_triangle A B := (isSchatten_add hp A.mem B.mem).2

noncomputable instance : NormedAddCommGroup (SchattenSpace H p hp) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance : NormedSpace ℂ (SchattenSpace H p hp) :=
  NormedSpace.ofCore normedSpaceCore

lemma opNorm_le_norm (A : SchattenSpace H p hp) : ‖A.val‖ ≤ ‖A‖ :=
  opNorm_le_schattenNorm hp A.mem

/-- `SchattenSpace H p hp` is a Banach space (`CompleteSpace`). -/
noncomputable instance : CompleteSpace (SchattenSpace H p hp) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hop_cauchy : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    calc dist (u m).val (u n).val = ‖(u m - u n).val‖ := by rw [dist_eq_norm, sub_val]
      _ ≤ ‖u m - u n‖ := opNorm_le_norm (u m - u n)
      _ = dist (u m) (u n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  rcases cauchySeq_tendsto_of_complete hop_cauchy with ⟨L, hL⟩
  have htail : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      IsSchatten H p ((u n).val - L) ∧ schattenNorm p ((u n).val - L) ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    apply le_schattenNorm_iff hp (le_of_lt hε)
    intro k e f he hf
    have hlim : Filter.Tendsto
        (fun m => ∑ i : Fin k, ‖@inner ℂ H _ (e i) (((u n).val - (u m).val) (f i))‖ ^ p)
        Filter.atTop
        (𝓝 (∑ i : Fin k, ‖@inner ℂ H _ (e i) (((u n).val - L) (f i))‖ ^ p)) := by
      apply tendsto_finsetSum
      intro i _
      have h1 : Filter.Tendsto (fun m => (u n).val (f i) - (u m).val (f i)) Filter.atTop
          (𝓝 ((u n).val (f i) - L (f i))) := by
        exact tendsto_const_nhds.sub ((ContinuousLinearMap.apply ℂ H (f i)).continuous.tendsto L |>.comp hL)
      have h2 : Filter.Tendsto (fun m => ‖@inner ℂ H _ (e i) ((u n).val (f i) - (u m).val (f i))‖)
          Filter.atTop (𝓝 ‖@inner ℂ H _ (e i) ((u n).val (f i) - L (f i))‖) :=
        (continuous_norm.comp (continuous_const.inner continuous_id)).tendsto _ |>.comp h1
      exact (Continuous.tendsto (Real.continuous_rpow_const (by linarith : 0 ≤ p)) _).comp h2
    have hev : ∀ᶠ m in Filter.atTop,
        ∑ i : Fin k, ‖@inner ℂ H _ (e i) (((u n).val - (u m).val) (f i))‖ ^ p ≤ ε ^ p := by
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      have hdist : schattenNorm p ((u n).val - (u m).val) ≤ ε := by
        have hlt := hN n hn m hm
        rw [dist_eq_norm] at hlt
        change schattenNorm p (u n - u m).val < ε at hlt
        rw [sub_val] at hlt
        exact le_of_lt hlt
      have hmem_diff : IsSchatten H p ((u n).val - (u m).val) := by
        rw [← sub_val]
        exact (u n - u m).mem
      calc ∑ i : Fin k, ‖@inner ℂ H _ (e i) (((u n).val - (u m).val) (f i))‖ ^ p
          ≤ schattenNorm p ((u n).val - (u m).val) ^ p :=
            sum_inner_le_schattenNorm_rpow hp hmem_diff he hf
        _ ≤ ε ^ p := Real.rpow_le_rpow (schattenNorm_nonneg p _) hdist (by linarith)
    exact le_of_tendsto hlim hev
  rcases htail 1 zero_lt_one with ⟨N₀, hN₀⟩
  have hLmem : IsSchatten H p L := by
    have hdiff := (hN₀ N₀ le_rfl).1
    have hEq : L = (u N₀).val + (-1 : ℂ) • ((u N₀).val - L) := by simp
    rw [hEq]
    exact (isSchatten_add hp (u N₀).mem (isSchatten_smul hp (-1 : ℂ) hdiff).1).1
  refine ⟨⟨L, hLmem⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases htail (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  change schattenNorm p (u n - ⟨L, hLmem⟩).val < ε
  rw [sub_val]
  exact lt_of_le_of_lt (hN n hn).2 (half_lt_self hε)

/-- Linear equivalence between `schattenSubmodule H p hp` and `SchattenSpace H p hp`. -/
def equivSubmodule : ↥(schattenSubmodule H p hp) ≃ₗ[ℂ] SchattenSpace H p hp where
  toFun A := ⟨A.1, A.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A := ⟨A.val, A.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inner derivation `δ_D(A) = A D - D A` as a bounded linear operator on `SchattenSpace H p hp`. -/
noncomputable def innerDerivCLM (D : H →L[ℂ] H) :
    SchattenSpace H p hp →L[ℂ] SchattenSpace H p hp :=
  LinearMap.mkContinuous
    { toFun := fun A =>
        ⟨A.val.comp D - D.comp A.val, by
          rw [sub_eq_add_neg]
          exact (isSchatten_add hp (isSchatten_comp_right hp D A.mem).1
            (by simpa using (isSchatten_smul hp (-1 : ℂ) (isSchatten_comp_left hp D A.mem).1).1)).1⟩
      map_add' := fun A B => ext (by
        change (A.val + B.val).comp D - D.comp (A.val + B.val) =
          (A.val.comp D - D.comp A.val) + (B.val.comp D - D.comp B.val)
        ext x; simp; abel)
      map_smul' := fun c A => ext (by
        change (c • A.val).comp D - D.comp (c • A.val) = c • (A.val.comp D - D.comp A.val)
        ext x; simp [smul_sub]) }
    (8 * ‖D‖ + 4)
    (fun A => by
      change schattenNorm p (A.val.comp D - D.comp A.val) ≤ (8 * ‖D‖ + 4) * schattenNorm p A.val
      have h1 := isSchatten_comp_right hp D A.mem
      have h2 := isSchatten_comp_left hp D A.mem
      have hneg : IsSchatten H p (-(D.comp A.val)) ∧
          schattenNorm p (-(D.comp A.val)) = schattenNorm p (D.comp A.val) := by
        have h := isSchatten_smul hp (-1 : ℂ) h2.1
        simpa using h
      rw [sub_eq_add_neg]
      calc schattenNorm p (A.val.comp D + -(D.comp A.val))
          ≤ schattenNorm p (A.val.comp D) + schattenNorm p (-(D.comp A.val)) :=
            (isSchatten_add hp h1.1 hneg.1).2
        _ = schattenNorm p (A.val.comp D) + schattenNorm p (D.comp A.val) := by rw [hneg.2]
        _ ≤ (4 * ‖D‖ + 2) * schattenNorm p A.val + (4 * ‖D‖ + 2) * schattenNorm p A.val :=
            add_le_add h1.2 h2.2
        _ = (8 * ‖D‖ + 4) * schattenNorm p A.val := by ring)

@[simp] lemma innerDerivCLM_val (D : H →L[ℂ] H) (A : SchattenSpace H p hp) :
    (innerDerivCLM D A).val = A.val.comp D - D.comp A.val := rfl

end SchattenSpace

end SchattenClass

section FredholmLowerBound

/-- If a bounded linear operator `δ` on a complex Banach space `X` has finite-dimensional kernel
and finite-dimensional cokernel, then there exist `m = dim ker δ` and `c > 0` such that no
`(m + 1)`-dimensional subspace `E ⊆ X` can satisfy `‖δ x‖ < c ‖x‖` for all nonzero `x ∈ E`. -/
lemma no_small_subspace_of_fredholm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (δ : X →L[ℂ] X)
    (hker : FiniteDimensional ℂ (LinearMap.ker δ.toLinearMap))
    (hcoker : FiniteDimensional ℂ (X ⧸ LinearMap.range δ.toLinearMap)) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧
      ¬ ∃ (T : Fin N → X), LinearIndependent ℂ T ∧
        ∀ (a : Fin N → ℂ), (∑ i, a i • T i) ≠ 0 →
          ‖δ (∑ i, a i • T i)‖ < c * ‖∑ i, a i • T i‖ := by
  let K : Submodule ℂ X := LinearMap.ker δ.toLinearMap
  have : FiniteDimensional ℂ K := hker
  let m : ℕ := Module.finrank ℂ K
  let bK : Module.Basis (Fin m) ℂ K := Module.finBasis ℂ K
  -- Extend each coordinate functional of `bK` to a continuous linear functional `f i : X →L[ℂ] ℂ`.
  have hf_exists : ∀ i : Fin m, ∃ f : StrongDual ℂ X, ∀ x : K, f x.1 = bK.repr x i := by
    intro i
    let φ : K →ₗ[ℂ] ℂ := bK.coord i
    let φc : StrongDual ℂ K := φ.toContinuousLinearMap
    rcases exists_extension_norm_eq K φc with ⟨g, hg, _⟩
    exact ⟨g, fun x => hg x⟩
  choose f hf using hf_exists
  let W : Submodule ℂ X := ⨅ i : Fin m, LinearMap.ker (f i).toLinearMap
  have hW_closed : IsClosed (W : Set X) := by
    have hset : (W : Set X) = ⋂ i : Fin m, ((f i) ⁻¹' {0}) := by
      ext x
      simp [W]
    rw [hset]
    exact isClosed_iInter fun i => isClosed_singleton.preimage (f i).continuous
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hKW_disj : K ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxK, hxW⟩
    have hx0 : (⟨x, hxK⟩ : K) = 0 := by
      apply bK.repr.injective
      ext i
      have hfi : f i x = 0 := by
        have := (Submodule.mem_iInf _).mp hxW i
        exact this
      simpa [hf i ⟨x, hxK⟩] using hfi
    exact congr_arg Subtype.val hx0
  have hKW_sup : K ⊔ W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let kpart : K := ∑ i : Fin m, (f i x) • bK i
    have hw : x - kpart.1 ∈ W := by
      rw [Submodule.mem_iInf]
      intro i
      change f i (x - kpart.1) = 0
      rw [map_sub, hf i kpart]
      simp [kpart, Finsupp.single_apply]
    have hx : x = kpart.1 + (x - kpart.1) := by abel
    rw [hx]
    exact Submodule.add_mem_sup kpart.2 hw
  -- Choose a finite-dimensional complement `F` of `range δ`.
  let R : Submodule ℂ X := LinearMap.range δ.toLinearMap
  have : FiniteDimensional ℂ (X ⧸ R) := hcoker
  let r : ℕ := Module.finrank ℂ (X ⧸ R)
  let bQ : Module.Basis (Fin r) ℂ (X ⧸ R) := Module.finBasis ℂ (X ⧸ R)
  have hv_exists : ∀ j : Fin r, ∃ v : X, Submodule.Quotient.mk v = bQ j :=
    fun j => Submodule.Quotient.mk_surjective R (bQ j)
  choose v hv using hv_exists
  let F : Submodule ℂ X := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have hRF_disj : R ⊓ F = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxR, hxF⟩
    dsimp only [F] at hxF
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hxF
    rcases hxF with ⟨a, rfl⟩
    have hq0 : R.mkQ (a.sum fun j c => c • v j) = 0 :=
      (Submodule.Quotient.mk_eq_zero R).mpr hxR
    rw [Finsupp.sum, map_sum] at hq0
    have hq0' : ∑ j ∈ a.support, a j • bQ j = 0 := by
      simpa [Submodule.mkQ_apply, hv] using hq0
    have ha0 : ∀ j ∈ a.support, a j = 0 :=
      (linearIndependent_iff'.mp bQ.linearIndependent) a.support a hq0'
    apply Finset.sum_eq_zero
    intro j hj
    simp [ha0 j hj]
  have hRF_sup : R ⊔ F = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let fpart : X := ∑ j : Fin r, (bQ.repr (Submodule.Quotient.mk x) j) • v j
    have hfmem : fpart ∈ F := by
      apply Submodule.sum_mem
      intro j _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hrmem : x - fpart ∈ R := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change R.mkQ (x - fpart) = 0
      rw [map_sub, sub_eq_zero]
      simp only [fpart, map_sum, map_smul]
      have hmk : ∀ j : Fin r, R.mkQ (v j) = bQ j := hv
      simp only [hmk]
      exact (bQ.sum_repr (R.mkQ x)).symm
    have hx : x = (x - fpart) + fpart := by abel
    rw [hx]
    exact Submodule.add_mem_sup hrmem hfmem
  -- Define the continuous linear bijection `Φ : W × F →L[ℂ] X`, `(w, u) ↦ δ w + u`.
  let Φ : (W × F) →L[ℂ] X :=
    (δ.comp W.subtypeL).coprod F.subtypeL
  have hΦ_inj : LinearMap.ker Φ.toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨w, u⟩ hwu
    change δ w.1 + u.1 = 0 at hwu
    have huR : u.1 ∈ R := by
      refine ⟨-w.1, ?_⟩
      change δ (-w.1) = u.1
      rw [map_neg]
      have h1 : δ w.1 = -u.1 := eq_neg_of_add_eq_zero_left hwu
      rw [h1, neg_neg]
    have hu0 : u.1 = 0 := by
      have : u.1 ∈ R ⊓ F := ⟨huR, u.2⟩
      rw [hRF_disj] at this
      exact this
    have hwK : w.1 ∈ K := by
      change δ w.1 = 0
      simpa [hu0] using hwu
    have hw0 : w.1 = 0 := by
      have : w.1 ∈ K ⊓ W := ⟨hwK, w.2⟩
      rw [hKW_disj] at this
      exact this
    exact Prod.ext (Subtype.ext hw0) (Subtype.ext hu0)
  have hΦ_surj : LinearMap.range Φ.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxRF : x ∈ R ⊔ F := by rw [hRF_sup]; trivial
    rcases Submodule.mem_sup.mp hxRF with ⟨y, hyR, u, huF, rfl⟩
    rcases hyR with ⟨z, rfl⟩
    have hzKW : z ∈ K ⊔ W := by rw [hKW_sup]; trivial
    rcases Submodule.mem_sup.mp hzKW with ⟨k, hkK, w, hwW, rfl⟩
    refine ⟨(⟨w, hwW⟩, ⟨u, huF⟩), ?_⟩
    change δ w + u = δ (k + w) + u
    have hk0 : δ k = 0 := hkK
    rw [map_add, hk0, zero_add]
  let Φe : (W × F) ≃L[ℂ] X := ContinuousLinearEquiv.ofBijective Φ hΦ_inj hΦ_surj
  let M : ℝ := ‖(Φe.symm : X →L[ℂ] W × F)‖ + 1
  have hMpos : 0 < M := by positivity
  refine ⟨m + 1, M⁻¹, inv_pos.mpr hMpos, ?_⟩
  rintro ⟨T, hTind, hTsmall⟩
  -- Map `ℂ^(m+1) → ℂ^m`, `a ↦ (f j (∑ i, a i • T i))` has a nonzero kernel element.
  let L : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun a j => f j (∑ i : Fin (m + 1), a i • T i)
      map_add' := fun a b => by
        ext j; simp [add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun c a => by
        ext j; simp [mul_smul, ← Finset.smul_sum, map_smul] }
  have hkerL : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp only [Module.finrank_fin_fun] at hle
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hkerL with ⟨a, ha_ker, ha_ne⟩
  let w : X := ∑ i : Fin (m + 1), a i • T i
  have hw_ne : w ≠ 0 := by
    intro h0
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), a i = 0 :=
      (linearIndependent_iff'.mp hTind) Finset.univ a h0
    exact ha_ne (funext fun i => hzero i (Finset.mem_univ i))
  have hwW : w ∈ W := by
    rw [Submodule.mem_iInf]
    intro j
    exact congr_fun ha_ker j
  have hlt : ‖δ w‖ < M⁻¹ * ‖w‖ := hTsmall a hw_ne
  have hge : M⁻¹ * ‖w‖ ≤ ‖δ w‖ := by
    have hinv : Φe.symm (δ w) = (⟨w, hwW⟩, 0) := by
      apply Φe.injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change δ w = δ w + 0
      rw [add_zero]
    have hnorm : ‖w‖ ≤ ‖(Φe.symm : X →L[ℂ] W × F)‖ * ‖δ w‖ := by
      have hle : ‖Φe.symm (δ w)‖ ≤ ‖(Φe.symm : X →L[ℂ] W × F)‖ * ‖δ w‖ :=
        (Φe.symm : X →L[ℂ] W × F).le_opNorm (δ w)
      rw [hinv] at hle
      exact le_trans (le_max_left ‖(⟨w, hwW⟩ : W)‖ ‖(0 : F)‖) hle
    have hleM : ‖w‖ ≤ M * ‖δ w‖ := by
      calc ‖w‖ ≤ ‖(Φe.symm : X →L[ℂ] W × F)‖ * ‖δ w‖ := hnorm
        _ ≤ M * ‖δ w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    rwa [inv_mul_le_iff₀ hMpos]
  linarith

end FredholmLowerBound


section SpectrumBoundary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every boundary point of `spectrum ℂ D` lies in the approximate point spectrum of `D`. -/
lemma mem_approx_point_spectrum_of_mem_frontier {D : H →L[ℂ] H} {μ₀ : ℂ}
    (hμ₀ : μ₀ ∈ frontier (spectrum ℂ D)) :
    ∀ ε > 0, ∃ x : H, ‖x‖ = 1 ∧ ‖(D - μ₀ • (1 : H →L[ℂ] H)) x‖ < ε := by
  intro ε hε
  have hmem : μ₀ ∈ spectrum ℂ D := by
    have hcl : IsClosed (spectrum ℂ D) := spectrum.isClosed D
    rw [← hcl.closure_eq]
    exact hμ₀.1
  have hnot_int : μ₀ ∉ interior (spectrum ℂ D) := hμ₀.2
  have hex_res : ∃ μ : ℂ, ‖μ - μ₀‖ < ε / 2 ∧ μ ∉ spectrum ℂ D := by
    by_contra hall
    push Not at hall
    have hball : Metric.ball μ₀ (ε / 2) ⊆ spectrum ℂ D := by
      intro μ hμ
      rw [Metric.mem_ball, dist_eq_norm] at hμ
      exact hall μ hμ
    exact hnot_int (mem_interior.mpr ⟨Metric.ball μ₀ (ε / 2), hball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hε)⟩)
  rcases hex_res with ⟨μ, hμ_dist, hμ_res⟩
  have hμ_ne : μ ≠ μ₀ := by
    intro heq; subst heq; exact hμ_res hmem
  have hdist_pos : 0 < ‖μ - μ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ_ne)
  have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - D) := by
    simpa [spectrum.mem_iff] using hμ_res
  rcases hunit with ⟨u, hu⟩
  let uinv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  have hinv_ge : ‖μ - μ₀‖⁻¹ ≤ ‖uinv‖ := by
    by_contra hlt
    push Not at hlt
    have hsmall : ‖(μ - μ₀) • uinv‖ < 1 := by
      rw [norm_smul]
      calc ‖μ - μ₀‖ * ‖uinv‖
          < ‖μ - μ₀‖ * ‖μ - μ₀‖⁻¹ := mul_lt_mul_of_pos_left hlt hdist_pos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hdist_pos)
    let v : (H →L[ℂ] H)ˣ := Units.oneSub ((μ - μ₀) • uinv) hsmall
    have hprod_unit : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ₀ - D) := by
      refine ⟨u * v, ?_⟩
      change (u : H →L[ℂ] H) * (1 - (μ - μ₀) • uinv) =
        algebraMap ℂ (H →L[ℂ] H) μ₀ - D
      rw [mul_sub, mul_one, mul_smul_comm, Units.mul_inv, hu]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
      abel
    exact hmem hprod_unit
  have hgt : 2 / ε < ‖uinv‖ := by
    calc 2 / ε = (ε / 2)⁻¹ := by field_simp
      _ < ‖μ - μ₀‖⁻¹ := inv_strictAnti₀ hdist_pos hμ_dist
      _ ≤ ‖uinv‖ := hinv_ge
  have hex_v : ∃ v : H, 2 / ε * ‖v‖ < ‖uinv v‖ := by
    by_contra hall
    push Not at hall
    have hle : ‖uinv‖ ≤ 2 / ε :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) hall
    linarith
  rcases hex_v with ⟨v, hv⟩
  have huv_ne : uinv v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv
    have : (0 : ℝ) ≤ 2 / ε * ‖v‖ := by positivity
    linarith
  have huv_pos : 0 < ‖uinv v‖ := norm_pos_iff.mpr huv_ne
  let x : H := (‖uinv v‖⁻¹ : ℂ) • (uinv v)
  have hxnorm : ‖x‖ = 1 := by
    simp only [x, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt huv_pos)]
    exact inv_mul_cancel₀ (ne_of_gt huv_pos)
  refine ⟨x, hxnorm, ?_⟩
  · have hux : (algebraMap ℂ (H →L[ℂ] H) μ - D) x = (‖uinv v‖⁻¹ : ℂ) • v := by
      have h1 : (algebraMap ℂ (H →L[ℂ] H) μ - D) (uinv v) = v := by
        rw [← hu]
        exact congr_arg (fun T : H →L[ℂ] H => T v) u.mul_inv
      simp only [x, map_smul, h1]
    have hDμ : ‖(D - μ • (1 : H →L[ℂ] H)) x‖ < ε / 2 := by
      have hneg : (D - μ • (1 : H →L[ℂ] H)) x = -((algebraMap ℂ (H →L[ℂ] H) μ - D) x) := by
        rw [Algebra.algebraMap_eq_smul_one]
        simp [sub_eq_add_neg]
      rw [hneg, norm_neg, hux, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt huv_pos)]
      rw [inv_mul_lt_iff₀ huv_pos]
      have hmul := mul_lt_mul_of_pos_left hv (half_pos hε)
      have hsimp : ε / 2 * (2 / ε * ‖v‖) = ‖v‖ := by field_simp
      linarith
    have hsplit : (D - μ₀ • (1 : H →L[ℂ] H)) x =
        (D - μ • (1 : H →L[ℂ] H)) x + (μ - μ₀) • x := by
      simp [sub_smul]
    calc ‖(D - μ₀ • (1 : H →L[ℂ] H)) x‖
        ≤ ‖(D - μ • (1 : H →L[ℂ] H)) x‖ + ‖(μ - μ₀) • x‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = ‖(D - μ • (1 : H →L[ℂ] H)) x‖ + ‖μ - μ₀‖ := by rw [norm_smul, hxnorm, mul_one]
      _ < ε / 2 + ε / 2 := add_lt_add hDμ hμ_dist
      _ = ε := add_halves ε

lemma star_mem_spectrum_adjoint_iff (D : H →L[ℂ] H) (μ : ℂ) :
    star μ ∈ spectrum ℂ D.adjoint ↔ μ ∈ spectrum ℂ D := by
  simp only [spectrum.mem_iff, not_iff_not]
  have hadj_smul : ∀ (a : ℂ) (X : H →L[ℂ] H), (a • X).adjoint = (star a) • X.adjoint :=
    fun a X => map_smulₛₗ ContinuousLinearMap.adjoint a X
  have hadj_mul : ∀ X Y : H →L[ℂ] H, (X * Y).adjoint = Y.adjoint * X.adjoint :=
    fun X Y => ContinuousLinearMap.adjoint_comp X Y
  have hadj_one : (1 : H →L[ℂ] H).adjoint = 1 := ContinuousLinearMap.adjoint_id
  constructor
  · rintro ⟨u, hu⟩
    let uinv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
    have h1 : (algebraMap ℂ (H →L[ℂ] H) μ - D) = ((u : H →L[ℂ] H)).adjoint := by
      have h2 := congr_arg ContinuousLinearMap.adjoint hu
      simp only [map_sub, Algebra.algebraMap_eq_smul_one, hadj_smul,
        hadj_one, ContinuousLinearMap.adjoint_adjoint, star_star] at h2
      rw [Algebra.algebraMap_eq_smul_one]
      exact h2.symm
    refine ⟨⟨(u : H →L[ℂ] H).adjoint, uinv.adjoint, ?_, ?_⟩, h1.symm⟩
    · rw [← hadj_mul, Units.inv_mul, hadj_one]
    · rw [← hadj_mul, Units.mul_inv, hadj_one]
  · rintro ⟨u, hu⟩
    let uinv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
    have h1 : (algebraMap ℂ (H →L[ℂ] H) (star μ) - D.adjoint) = ((u : H →L[ℂ] H)).adjoint := by
      have h2 := congr_arg ContinuousLinearMap.adjoint hu
      simp only [map_sub, Algebra.algebraMap_eq_smul_one, hadj_smul, hadj_one] at h2
      rw [Algebra.algebraMap_eq_smul_one]
      exact h2.symm
    refine ⟨⟨(u : H →L[ℂ] H).adjoint, uinv.adjoint, ?_, ?_⟩, h1.symm⟩
    · rw [← hadj_mul, Units.inv_mul, hadj_one]
    · rw [← hadj_mul, Units.mul_inv, hadj_one]

lemma star_mem_frontier_adjoint {D : H →L[ℂ] H} {μ₀ : ℂ}
    (hμ₀ : μ₀ ∈ frontier (spectrum ℂ D)) :
    star μ₀ ∈ frontier (spectrum ℂ D.adjoint) := by
  let starHomeo : ℂ ≃ₜ ℂ :=
    { toFun := star
      invFun := star
      left_inv := star_star
      right_inv := star_star
      continuous_toFun := continuous_star
      continuous_invFun := continuous_star }
  have hpre : spectrum ℂ D.adjoint = starHomeo ⁻¹' (spectrum ℂ D) := by
    ext z
    change z ∈ spectrum ℂ D.adjoint ↔ star z ∈ spectrum ℂ D
    rw [← star_star z, star_mem_spectrum_adjoint_iff D (star z), star_star]
  rw [hpre, ← Homeomorph.preimage_frontier]
  change star (star μ₀) ∈ frontier (spectrum ℂ D)
  rwa [star_star]

lemma mem_approx_point_spectrum_adjoint_of_mem_frontier {D : H →L[ℂ] H} {μ₀ : ℂ}
    (hμ₀ : μ₀ ∈ frontier (spectrum ℂ D)) :
    ∀ ε > 0, ∃ y : H, ‖y‖ = 1 ∧ ‖(D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) y‖ < ε :=
  mem_approx_point_spectrum_of_mem_frontier (star_mem_frontier_adjoint hμ₀)

end SpectrumBoundary

section InfiniteSpectrumCase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every infinite compact subset of `ℂ` has an infinite topological boundary. -/
lemma frontier_infinite_of_infinite {S : Set ℂ} (hcomp : IsCompact S) (hinf : S.Infinite) :
    (frontier S).Infinite := by
  by_cases hint : (interior S).Nonempty
  · rcases hint with ⟨z₀, hz₀⟩
    rcases Metric.isOpen_iff.mp isOpen_interior z₀ hz₀ with ⟨r, hr_pos, hr_sub⟩
    rcases hcomp.isBounded.subset_ball z₀ with ⟨R, hR⟩
    have hRpos : 0 < R := by
      have hzS : z₀ ∈ S := interior_subset hz₀
      have := hR hzS
      rw [Metric.mem_ball, dist_self] at this
      exact this
    let u : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ∀ θ : ℝ, ‖u θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
    let E : ℝ → Set ℝ := fun θ => { t : ℝ | 0 ≤ t ∧ z₀ + (t : ℂ) * u θ ∈ S }
    have hE_ne : ∀ θ : ℝ, (E θ).Nonempty := fun θ => ⟨0, le_rfl, by simpa using interior_subset hz₀⟩
    have hE_bdd : ∀ θ : ℝ, BddAbove (E θ) := by
      intro θ
      refine ⟨R, ?_⟩
      rintro t ⟨ht0, htS⟩
      have hball := hR htS
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hu_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht0] at hball
      exact le_of_lt hball
    let t₀ : ℝ → ℝ := fun θ => sSup (E θ)
    have ht₀_pos : ∀ θ : ℝ, 0 < t₀ θ := by
      intro θ
      have hmem : r / 2 ∈ E θ := by
        refine ⟨by positivity, interior_subset (hr_sub ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hu_norm, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      exact lt_of_lt_of_le (half_pos hr_pos) (le_csSup (hE_bdd θ) hmem)
    let φ : ℝ → ℂ := fun θ => z₀ + (t₀ θ : ℂ) * u θ
    have hφ_mem : ∀ θ : ℝ, φ θ ∈ frontier S := by
      intro θ
      have hcl : φ θ ∈ S := by
        have ht_cl : t₀ θ ∈ closure (E θ) := csSup_mem_closure (hE_ne θ) (hE_bdd θ)
        have hcont : Continuous (fun t : ℝ => z₀ + (t : ℂ) * u θ) :=
          continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)
        have himg : φ θ ∈ closure S := by
          have := image_closure_subset_closure_image hcont ⟨t₀ θ, ht_cl, rfl⟩
          exact closure_mono (by rintro _ ⟨t, ⟨_, htS⟩, rfl⟩; exact htS) this
        exact hcomp.isClosed.closure_eq ▸ himg
      refine ⟨subset_closure hcl, ?_⟩
      intro hint_φ
      rcases Metric.isOpen_iff.mp isOpen_interior (φ θ) hint_φ with ⟨δ, hδ_pos, hδ_sub⟩
      have hbig : t₀ θ + δ / 2 ∈ E θ := by
        refine ⟨by linarith [ht₀_pos θ], interior_subset (hδ_sub ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : (z₀ + ((t₀ θ + δ / 2 : ℝ) : ℂ) * u θ) - φ θ = ((δ / 2 : ℝ) : ℂ) * u θ := by
          simp only [φ, Complex.ofReal_add]; ring
        rw [hdiff, norm_mul, hu_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have hle := le_csSup (hE_bdd θ) hbig
      linarith
    have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have h1 : (t₀ θ₁ : ℂ) * u θ₁ = (t₀ θ₂ : ℂ) * u θ₂ := add_left_cancel heq
      have hnorm := congr_arg norm h1
      simp only [norm_mul, hu_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (ht₀_pos _))] at hnorm
      rw [hnorm] at h1
      have hu_eq : u θ₁ = u θ₂ :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (ht₀_pos θ₂))) h1
      have hexp := Complex.exp_eq_exp_iff_exists_int.mp hu_eq
      rcases hexp with ⟨k, hk⟩
      have hk_real : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
        have hI : ((θ₁ : ℂ) - (θ₂ + (k : ℝ) * (2 * Real.pi) : ℝ)) * Complex.I = 0 := by
          push_cast
          linear_combination hk
        have h0 := (mul_eq_zero.mp hI).resolve_right Complex.I_ne_zero
        have h0' : (θ₁ : ℝ) - (θ₂ + (k : ℝ) * (2 * Real.pi)) = 0 := by
          exact_mod_cast h0
        linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      have hk0 : k = 0 := by
        have hlt1 : -1 < (k : ℝ) := by nlinarith [hθ₁.1, hθ₂.2]
        have hlt2 : (k : ℝ) < 1 := by nlinarith [hθ₁.2, hθ₂.1]
        have h1' : (-1 : ℤ) < k := by exact_mod_cast hlt1
        have h2' : k < (1 : ℤ) := by exact_mod_cast hlt2
        omega
      rw [hk0] at hk_real
      simpa using hk_real
    have hIoo_inf : (Set.Ioo (0 : ℝ) (2 * Real.pi)).Infinite :=
      Set.Ioo_infinite (by positivity)
    exact (hIoo_inf.image hφ_inj).mono (by rintro _ ⟨θ, _, rfl⟩; exact hφ_mem θ)
  · rw [Set.not_nonempty_iff_eq_empty] at hint
    have hfr : frontier S = S := by
      rw [frontier, hcomp.isClosed.closure_eq, hint, Set.sdiff_empty]
    rwa [hfr]

omit [CompleteSpace H] in
/-- Polynomial evaluation estimate: for any `P : Polynomial ℂ` and `μ : ℂ`,
`‖P(D) x - P(μ) x‖ ≤ C * ‖(D - μ I) x‖` with `C` independent of `x`. -/
lemma poly_aeval_sub_eval_le (D : H →L[ℂ] H) (P : Polynomial ℂ) (μ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : H,
      ‖(Polynomial.aeval D P) x - (Polynomial.eval μ P) • x‖ ≤
        C * ‖(D - μ • (1 : H →L[ℂ] H)) x‖ := by
  have hroot : Polynomial.IsRoot (P - Polynomial.C (Polynomial.eval μ P)) μ := by
    simp [Polynomial.IsRoot]
  rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨Q, hQ⟩
  refine ⟨‖Polynomial.aeval D Q‖, norm_nonneg _, fun x => ?_⟩
  have heq : Polynomial.aeval D P - (Polynomial.eval μ P) • (1 : H →L[ℂ] H) =
      (D - μ • (1 : H →L[ℂ] H)) * Polynomial.aeval D Q := by
    have h1 := congr_arg (Polynomial.aeval D) hQ
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one] at h1
    exact h1
  have hcomm : (D - μ • (1 : H →L[ℂ] H)) * Polynomial.aeval D Q =
      Polynomial.aeval D Q * (D - μ • (1 : H →L[ℂ] H)) := by
    have hX := congr_arg (Polynomial.aeval D)
      (mul_comm (Polynomial.X - Polynomial.C μ) Q)
    simpa [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] using hX
  have happ : (Polynomial.aeval D P) x - (Polynomial.eval μ P) • x =
      (Polynomial.aeval D Q) ((D - μ • (1 : H →L[ℂ] H)) x) := by
    have h2 := congr_arg (fun T : H →L[ℂ] H => T x) (heq.trans hcomm)
    simpa using h2
  rw [happ]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Commutator identity for a rank-one operator `rankOne v y` and `D : H →L[ℂ] H`. -/
lemma comm_rankOne (D : H →L[ℂ] H) (μ : ℂ) (v y : H) :
    (rankOne v y).comp D - D.comp (rankOne v y) =
      rankOne v ((D.adjoint - star μ • (1 : H →L[ℂ] H)) y) +
      (-1 : ℂ) • rankOne ((D - μ • (1 : H →L[ℂ] H)) v) y := by
  ext u
  simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply, neg_apply,
    rankOne_apply, one_apply_eq_self, map_smul, inner_sub_left, inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, sub_smul, smul_sub, neg_smul, one_smul]
  have hconj : (starRingEnd ℂ) (star μ) = μ := by
    rw [Complex.star_def, Complex.conj_conj]
  rw [hconj, smul_smul, mul_comm (@inner ℂ H _ y u) μ]
  abel

/-- In Case 1 (`(spectrum ℂ D).Infinite`), for every `N : ℕ` and `c > 0`, there exist `N`
linearly independent operators in `SchattenSpace H p hp` on whose span `‖δ_D S‖ < c ‖S‖`. -/
lemma exists_small_subspace_of_infinite_spectrum {p : ℝ} (hp : 1 ≤ p) (D : H →L[ℂ] H)
    (hinf : (spectrum ℂ D).Infinite) (N : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ (T : Fin N → SchattenSpace H p hp), LinearIndependent ℂ T ∧
      ∀ (a : Fin N → ℂ), (∑ i, a i • T i) ≠ 0 →
        ‖SchattenSpace.innerDerivCLM D (∑ i, a i • T i)‖ < c * ‖∑ i, a i • T i‖ := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨Fin.elim0, linearIndependent_empty_type, fun a ha => ?_⟩
    simp at ha
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hfr_inf : (frontier (spectrum ℂ D)).Infinite :=
    frontier_infinite_of_infinite (spectrum.isCompact D) hinf
  rcases hfr_inf.exists_subset_card_eq N with ⟨F, hFsub, hFcard⟩
  let eF : Fin N ≃ F := (Fintype.equivFinOfCardEq (by simpa using hFcard)).symm
  let lam : Fin N → ℂ := fun j => (eF j).1
  have hlam_mem : ∀ j : Fin N, lam j ∈ frontier (spectrum ℂ D) := fun j => hFsub (eF j).2
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    exact eF.injective (Subtype.ext hij)
  -- Lagrange interpolation polynomials `Lpoly j` with `eval (lam k) (Lpoly j) = δ_{jk}`.
  let Lpoly : Fin N → Polynomial ℂ := fun j =>
    ∏ k ∈ Finset.univ.erase j,
      Polynomial.C ((lam j - lam k)⁻¹) * (Polynomial.X - Polynomial.C (lam k))
  have hLpoly_same : ∀ j : Fin N, Polynomial.eval (lam j) (Lpoly j) = 1 := by
    intro j
    simp only [Lpoly, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    apply Finset.prod_eq_one
    intro k hk
    have hne : lam j - lam k ≠ 0 :=
      sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hlam_inj h).symm)
    exact inv_mul_cancel₀ hne
  have hLpoly_ne : ∀ j k : Fin N, k ≠ j → Polynomial.eval (lam k) (Lpoly j) = 0 := by
    intro j k hkj
    simp only [Lpoly, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    simp
  have hC_ex : ∀ jk : Fin N × Fin N, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : H,
      ‖(Polynomial.aeval D (Lpoly jk.1)) x - (Polynomial.eval (lam jk.2) (Lpoly jk.1)) • x‖ ≤
        C * ‖(D - lam jk.2 • (1 : H →L[ℂ] H)) x‖ :=
    fun jk => poly_aeval_sub_eval_le D (Lpoly jk.1) (lam jk.2)
  choose Cmat hCmat_nonneg hCmat_le using hC_ex
  let K : ℝ := (∑ jk : Fin N × Fin N, Cmat jk) + 1
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ jk : Fin N × Fin N, Cmat jk := Finset.sum_nonneg fun jk _ => hCmat_nonneg jk
    linarith
  have hCmat_le_K : ∀ j k : Fin N, Cmat (j, k) ≤ K := by
    intro j k
    have h1 : Cmat (j, k) ≤ ∑ jk : Fin N × Fin N, Cmat jk :=
      Finset.single_le_sum (fun jk _ => hCmat_nonneg jk) (Finset.mem_univ (j, k))
    linarith
  let Lnorm : Fin N → ℝ := fun j => ‖Polynomial.aeval D (Lpoly j)‖
  let M : ℝ := (∑ j : Fin N, Lnorm j) + 1
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ j : Fin N, Lnorm j := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hLnorm_le_M : ∀ j : Fin N, Lnorm j ≤ M := by
    intro j
    have h1 : Lnorm j ≤ ∑ i : Fin N, Lnorm i :=
      Finset.single_le_sum (f := Lnorm) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    linarith
  let δ : ℝ := min (1 / (2 * (N : ℝ) * K)) (c / (4 * (N : ℝ) * M + 1))
  have h4NM_pos : 0 < 4 * (N : ℝ) * M + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hNpos)) (le_of_lt hMpos))
      zero_lt_one
  have hδpos : 0 < δ := lt_min
    (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hNpos) hKpos))
    (div_pos hc h4NM_pos)
  have hxy : ∀ j : Fin N, ∃ xy : H × H,
      ‖xy.1‖ = 1 ∧ ‖(D - lam j • (1 : H →L[ℂ] H)) xy.1‖ < δ ∧
      ‖xy.2‖ = 1 ∧ ‖(D.adjoint - star (lam j) • (1 : H →L[ℂ] H)) xy.2‖ < δ := by
    intro j
    rcases mem_approx_point_spectrum_of_mem_frontier (hlam_mem j) δ hδpos with ⟨x, hx1, hx2⟩
    rcases mem_approx_point_spectrum_adjoint_of_mem_frontier (hlam_mem j) δ hδpos with ⟨y, hy1, hy2⟩
    exact ⟨(x, y), hx1, hx2, hy1, hy2⟩
  choose xy hxy_spec using hxy
  let T : Fin N → SchattenSpace H p hp := fun j =>
    ⟨rankOne (xy j).1 (xy j).2, (isSchatten_rankOne hp _ _).1⟩
  -- Key norm lower bound for linear combinations `S = ∑ k, a k • T k`.
  have hlower : ∀ a : Fin N → ℂ,
      ∑ k : Fin N, ‖a k‖ ≤ 2 * (N : ℝ) * M * ‖∑ k : Fin N, a k • T k‖ := by
    intro a
    set S : SchattenSpace H p hp := ∑ k : Fin N, a k • T k
    set A : ℝ := ∑ k : Fin N, ‖a k‖
    have hcoord : ∀ j : Fin N, ‖a j‖ ≤ M * ‖S‖ + K * δ * A := by
      intro j
      let Pj : H →L[ℂ] H := Polynomial.aeval D (Lpoly j)
      have hSval : S.val = ∑ k : Fin N, a k • rankOne (xy k).1 (xy k).2 := by
        have hval_sum : ∀ (s : Finset (Fin N)) (g : Fin N → SchattenSpace H p hp),
            (∑ k ∈ s, g k).val = ∑ k ∈ s, (g k).val := by
          intro s g
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert k s hks ih => simp [Finset.sum_insert hks, ih]
        simpa [S, T] using hval_sum Finset.univ (fun k => a k • T k)
      have hcomp_eq : Pj.comp S.val =
          a j • rankOne (xy j).1 (xy j).2 +
          ∑ k : Fin N, a k • rankOne
            (Pj (xy k).1 - (Polynomial.eval (lam k) (Lpoly j)) • (xy k).1) (xy k).2 := by
        ext u
        rw [ContinuousLinearMap.comp_apply, hSval]
        simp only [sum_apply, add_apply,
          smul_apply, map_sum, map_smul, rankOne_apply, smul_sub,
          Finset.sum_sub_distrib]
        have hdiag : ∑ k : Fin N, a k • (@inner ℂ H _ (xy k).2 u •
            (Polynomial.eval (lam k) (Lpoly j) • (xy k).1)) =
            a j • (@inner ℂ H _ (xy j).2 u • (xy j).1) := by
          rw [Finset.sum_eq_single j]
          · rw [hLpoly_same j, one_smul]
          · intro k _ hkj; rw [hLpoly_ne j k hkj, zero_smul, smul_zero, smul_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hdiag]
        abel
      have herr_le : ‖∑ k : Fin N, a k • rankOne
          (Pj (xy k).1 - (Polynomial.eval (lam k) (Lpoly j)) • (xy k).1) (xy k).2‖ ≤
          K * δ * A := by
        calc ‖∑ k : Fin N, a k • rankOne
              (Pj (xy k).1 - (Polynomial.eval (lam k) (Lpoly j)) • (xy k).1) (xy k).2‖
            ≤ ∑ k : Fin N, ‖a k • rankOne
              (Pj (xy k).1 - (Polynomial.eval (lam k) (Lpoly j)) • (xy k).1) (xy k).2‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k : Fin N, ‖a k‖ * (K * δ) := by
              apply Finset.sum_le_sum
              intro k _
              rw [norm_smul, rankOne, ContinuousLinearMap.norm_smulRight_apply,
                innerSL_apply_norm, (hxy_spec k).2.2.1, one_mul]
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              calc ‖Pj (xy k).1 - (Polynomial.eval (lam k) (Lpoly j)) • (xy k).1‖
                  ≤ Cmat (j, k) * ‖(D - lam k • (1 : H →L[ℂ] H)) (xy k).1‖ :=
                    hCmat_le (j, k) (xy k).1
                _ ≤ K * δ := mul_le_mul (hCmat_le_K j k) (le_of_lt (hxy_spec k).2.1)
                    (norm_nonneg _) (le_of_lt hKpos)
          _ = K * δ * A := by rw [← Finset.sum_mul, mul_comm]
      have hterm_norm : ‖a j • rankOne (xy j).1 (xy j).2‖ = ‖a j‖ := by
        rw [norm_smul, rankOne, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
          (hxy_spec j).1, (hxy_spec j).2.2.1, mul_one, mul_one]
      have hPjS : ‖Pj.comp S.val‖ ≤ M * ‖S‖ := by
        calc ‖Pj.comp S.val‖ ≤ ‖Pj‖ * ‖S.val‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M * ‖S‖ := mul_le_mul (hLnorm_le_M j) (SchattenSpace.opNorm_le_norm S)
              (norm_nonneg _) (le_of_lt hMpos)
      have htri : ‖a j‖ - K * δ * A ≤ ‖Pj.comp S.val‖ := by
        have h1 := norm_sub_le (Pj.comp S.val)
          (∑ k : Fin N, a k • rankOne
            (Pj (xy k).1 - (Polynomial.eval (lam k) (Lpoly j)) • (xy k).1) (xy k).2)
        have h2 : Pj.comp S.val -
            (∑ k : Fin N, a k • rankOne
              (Pj (xy k).1 - (Polynomial.eval (lam k) (Lpoly j)) • (xy k).1) (xy k).2) =
            a j • rankOne (xy j).1 (xy j).2 := by
          rw [hcomp_eq]; abel
        rw [h2, hterm_norm] at h1
        linarith
      linarith
    have hsum : A ≤ (N : ℝ) * (M * ‖S‖ + K * δ * A) := by
      calc A = ∑ j : Fin N, ‖a j‖ := rfl
        _ ≤ ∑ _j : Fin N, (M * ‖S‖ + K * δ * A) := Finset.sum_le_sum fun j _ => hcoord j
        _ = (N : ℝ) * (M * ‖S‖ + K * δ * A) := by simp; ring
    have hδ1 : (N : ℝ) * K * δ ≤ 1 / 2 := by
      have hle : δ ≤ 1 / (2 * (N : ℝ) * K) := min_le_left _ _
      calc (N : ℝ) * K * δ ≤ (N : ℝ) * K * (1 / (2 * (N : ℝ) * K)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / 2 := by field_simp
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  refine ⟨T, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    have hle := hlower a
    rw [ha, norm_zero, mul_zero] at hle
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => norm_nonneg (a k))).mp
      (le_antisymm hle (Finset.sum_nonneg fun k _ => norm_nonneg (a k)))
    intro k
    exact norm_eq_zero.mp (hzero k (Finset.mem_univ k))
  · intro a hSne
    set S : SchattenSpace H p hp := ∑ k : Fin N, a k • T k
    have hSpos : 0 < ‖S‖ := norm_pos_iff.mpr hSne
    have hderiv_j : ∀ j : Fin N, ‖SchattenSpace.innerDerivCLM D (T j)‖ ≤ 2 * δ := by
      intro j
      change schattenNorm p ((rankOne (xy j).1 (xy j).2).comp D - D.comp (rankOne (xy j).1 (xy j).2)) ≤ 2 * δ
      have hcomm_eq : (rankOne (xy j).1 (xy j).2).comp D - D.comp (rankOne (xy j).1 (xy j).2) =
          rankOne (xy j).1 ((D.adjoint - star (lam j) • (1 : H →L[ℂ] H)) (xy j).2) +
          (-1 : ℂ) • rankOne ((D - lam j • (1 : H →L[ℂ] H)) (xy j).1) (xy j).2 :=
        comm_rankOne D (lam j) (xy j).1 (xy j).2
      rw [hcomm_eq]
      have h1 := isSchatten_rankOne hp (xy j).1 ((D.adjoint - star (lam j) • (1 : H →L[ℂ] H)) (xy j).2)
      have h2 := isSchatten_rankOne hp ((D - lam j • (1 : H →L[ℂ] H)) (xy j).1) (xy j).2
      have h2neg := isSchatten_smul hp (-1 : ℂ) h2.1
      have hsum := isSchatten_add hp h1.1 h2neg.1
      calc schattenNorm p _ ≤ schattenNorm p _ + schattenNorm p _ := hsum.2
        _ = ‖(xy j).1‖ * ‖(D.adjoint - star (lam j) • (1 : H →L[ℂ] H)) (xy j).2‖ +
            ‖(D - lam j • (1 : H →L[ℂ] H)) (xy j).1‖ * ‖(xy j).2‖ := by
              rw [h1.2, h2neg.2, h2.2]; simp
        _ ≤ 1 * δ + δ * 1 := by
              rw [(hxy_spec j).1, (hxy_spec j).2.2.1]
              exact add_le_add (mul_le_mul_of_nonneg_left (le_of_lt (hxy_spec j).2.2.2) zero_le_one)
                (mul_le_mul_of_nonneg_right (le_of_lt (hxy_spec j).2.1) zero_le_one)
        _ = 2 * δ := by ring
    have hderiv_S : ‖SchattenSpace.innerDerivCLM D S‖ ≤ 2 * δ * ∑ k : Fin N, ‖a k‖ := by
      calc ‖SchattenSpace.innerDerivCLM D S‖
          = ‖∑ k : Fin N, a k • SchattenSpace.innerDerivCLM D (T k)‖ := by
            simp [S, map_sum, map_smul]
        _ ≤ ∑ k : Fin N, ‖a k • SchattenSpace.innerDerivCLM D (T k)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin N, ‖a k‖ * (2 * δ) := by
            apply Finset.sum_le_sum
            intro k _
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hderiv_j k) (norm_nonneg _)
        _ = 2 * δ * ∑ k : Fin N, ‖a k‖ := by rw [← Finset.sum_mul, mul_comm]
    have hδ2 : 4 * (N : ℝ) * M * δ < c := by
      have hle : δ ≤ c / (4 * (N : ℝ) * M + 1) := min_le_right _ _
      calc 4 * (N : ℝ) * M * δ ≤ 4 * (N : ℝ) * M * (c / (4 * (N : ℝ) * M + 1)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ < (4 * (N : ℝ) * M + 1) * (c / (4 * (N : ℝ) * M + 1)) := by
            apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = c := mul_div_cancel₀ c (by positivity)
    calc ‖SchattenSpace.innerDerivCLM D S‖
        ≤ 2 * δ * ∑ k : Fin N, ‖a k‖ := hderiv_S
      _ ≤ 2 * δ * (2 * (N : ℝ) * M * ‖S‖) :=
          mul_le_mul_of_nonneg_left (hlower a) (by positivity)
      _ = (4 * (N : ℝ) * M * δ) * ‖S‖ := by ring
      _ < c * ‖S‖ := mul_lt_mul_of_pos_right hδ2 hSpos

end InfiniteSpectrumCase

section CalkinAndFiniteSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed two-sided ideal of compact operators in `B(H)`. -/
def compactSubmodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := { T | IsCompactOperator T }
  zero_mem' := isCompactOperator_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

instance isClosed_compactSubmodule : IsClosed (compactSubmodule H : Set (H →L[ℂ] H)) :=
  isClosed_setOfPred_isCompactOperator

lemma compactSubmodule_mul_left (A : H →L[ℂ] H) {K : H →L[ℂ] H} (hK : K ∈ compactSubmodule H) :
    A * K ∈ compactSubmodule H :=
  hK.clm_comp A

lemma compactSubmodule_mul_right {K : H →L[ℂ] H} (hK : K ∈ compactSubmodule H) (B : H →L[ℂ] H) :
    K * B ∈ compactSubmodule H :=
  hK.comp_clm B

/-- The Calkin algebra `B(H) / K(H)` as a wrapper around the normed quotient. -/
structure Calkin (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  val : (H →L[ℂ] H) ⧸ compactSubmodule H

namespace Calkin

lemma ext {x y : Calkin H} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Quotient projection `B(H) → Calkin H`. -/
def proj (A : H →L[ℂ] H) : Calkin H := ⟨Submodule.Quotient.mk A⟩

lemma proj_surjective : Function.Surjective (proj (H := H)) := fun ⟨q⟩ => by
  rcases Submodule.Quotient.mk_surjective _ q with ⟨A, rfl⟩
  exact ⟨A, rfl⟩

lemma proj_eq_proj_iff (A B : H →L[ℂ] H) :
    proj A = proj B ↔ A - B ∈ compactSubmodule H := by
  constructor
  · intro h; exact (Submodule.Quotient.eq _).mp (congr_arg Calkin.val h)
  · intro h; exact ext ((Submodule.Quotient.eq _).mpr h)

instance : Zero (Calkin H) := ⟨⟨0⟩⟩
instance : Add (Calkin H) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (Calkin H) := ⟨fun x => ⟨-x.val⟩⟩
instance : SMul ℂ (Calkin H) := ⟨fun c x => ⟨c • x.val⟩⟩
instance : SMul ℕ (Calkin H) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (Calkin H) := ⟨fun n x => ⟨n • x.val⟩⟩

instance : AddCommGroup (Calkin H) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := ext (zero_nsmul a.val)
  nsmul_succ n a := ext (by
    change (n + 1) • a.val = n • a.val + a.val
    rw [add_nsmul, one_nsmul])
  zsmul n a := n • a
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (by
    change ((n.succ : ℤ) • a.val) = (n : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -(((n.succ : ℤ)) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)

instance : Module ℂ (Calkin H) where
  one_smul x := ext (one_smul ℂ x.val)
  mul_smul c d x := ext (mul_smul c d x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul c d x := ext (add_smul c d x.val)
  zero_smul x := ext (zero_smul ℂ x.val)

noncomputable instance : Norm (Calkin H) := ⟨fun x => ‖x.val‖⟩

lemma normedSpaceCore : NormedSpace.Core ℂ (Calkin H) where
  norm_nonneg x := norm_nonneg x.val
  norm_eq_zero_iff x := by
    rcases proj_surjective x with ⟨A, rfl⟩
    have h1 : ‖(Submodule.Quotient.mk A : (H →L[ℂ] H) ⧸ compactSubmodule H)‖ = 0 ↔
        A ∈ compactSubmodule H := by
      have : IsClosed ((compactSubmodule H).toAddSubgroup : Set (H →L[ℂ] H)) :=
        isClosed_compactSubmodule
      change ‖(A : (H →L[ℂ] H) ⧸ (compactSubmodule H).toAddSubgroup)‖ = 0 ↔
        A ∈ (compactSubmodule H).toAddSubgroup
      exact QuotientAddGroup.norm_mk_eq_zero
    change ‖(Submodule.Quotient.mk A : (H →L[ℂ] H) ⧸ compactSubmodule H)‖ = 0 ↔ proj A = proj 0
    rw [h1, proj_eq_proj_iff, sub_zero]
  norm_smul c x := by
    change ‖c • x.val‖ = ‖c‖ * ‖x.val‖
    apply le_antisymm (norm_smul_le c x.val)
    by_cases hc : c = 0
    · simp [hc]
    · have h1 := norm_smul_le c⁻¹ (c • x.val)
      rw [inv_smul_smul₀ hc, norm_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
      rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at h2
  norm_triangle x y := norm_add_le x.val y.val

noncomputable instance : NormedAddCommGroup (Calkin H) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance : NormedSpace ℂ (Calkin H) :=
  NormedSpace.ofCore normedSpaceCore

noncomputable instance : CompleteSpace (Calkin H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hval : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m hm n hn
    rw [dist_eq_norm] at hlt ⊢
    change ‖(u m - u n).val‖ < ε at hlt
    rwa [show (u m - u n).val = (u m).val - (u n).val by
      rw [sub_eq_add_neg]; exact (sub_eq_add_neg _ _).symm] at hlt
  rcases cauchySeq_tendsto_of_complete hval with ⟨L, hL⟩
  refine ⟨⟨L⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  rcases hL ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [dist_eq_norm] at hlt ⊢
  change ‖(u n - ⟨L⟩).val‖ < ε
  rwa [show (u n - ⟨L⟩).val = (u n).val - L by
    rw [sub_eq_add_neg]; exact (sub_eq_add_neg _ _).symm]

/-- Well-defined multiplication on `Calkin H`. -/
noncomputable def mulDef (x y : Calkin H) : Calkin H :=
  ⟨Quotient.liftOn₂ x.val y.val (fun A B => Submodule.Quotient.mk (A * B)) (by
    intro A₁ B₁ A₂ B₂ hA hB
    rw [Submodule.Quotient.eq]
    have hA' : A₁ - A₂ ∈ compactSubmodule H := (Submodule.Quotient.eq _).mp (Quotient.sound hA)
    have hB' : B₁ - B₂ ∈ compactSubmodule H := (Submodule.Quotient.eq _).mp (Quotient.sound hB)
    have hdiff : A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) := by
      rw [sub_mul, mul_sub]; abel
    rw [hdiff]
    exact (compactSubmodule H).add_mem (compactSubmodule_mul_right hA' B₁)
      (compactSubmodule_mul_left A₂ hB'))⟩

lemma mulDef_proj (A B : H →L[ℂ] H) : mulDef (proj A) (proj B) = proj (A * B) := rfl

lemma norm_mulDef_le (x y : Calkin H) : ‖mulDef x y‖ ≤ ‖x‖ * ‖y‖ := by
  rcases proj_surjective x with ⟨A, rfl⟩
  rcases proj_surjective y with ⟨B, rfl⟩
  rw [mulDef_proj]
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := min 1 (ε / (‖proj A‖ + ‖proj B‖ + 2))
  have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hexA : ∃ A' : H →L[ℂ] H, proj A' = proj A ∧ ‖A'‖ < ‖proj A‖ + δ := by
    rcases Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk A : (H →L[ℂ] H) ⧸ compactSubmodule H) hδpos
      with ⟨A', hA'q, hA'n⟩
    exact ⟨A', ext hA'q, hA'n⟩
  have hexB : ∃ B' : H →L[ℂ] H, proj B' = proj B ∧ ‖B'‖ < ‖proj B‖ + δ := by
    rcases Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk B : (H →L[ℂ] H) ⧸ compactSubmodule H) hδpos
      with ⟨B', hB'q, hB'n⟩
    exact ⟨B', ext hB'q, hB'n⟩
  rcases hexA with ⟨A', hA'eq, hA'norm⟩
  rcases hexB with ⟨B', hB'eq, hB'norm⟩
  have hABeq : proj (A * B) = proj (A' * B') := by
    rw [← mulDef_proj, ← hA'eq, ← hB'eq, mulDef_proj]
  have hle1 : ‖proj (A * B)‖ ≤ ‖A'‖ * ‖B'‖ := by
    rw [hABeq]
    calc ‖proj (A' * B')‖ ≤ ‖A' * B'‖ := Submodule.Quotient.norm_mk_le _ _
      _ ≤ ‖A'‖ * ‖B'‖ := ContinuousLinearMap.opNorm_comp_le _ _
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (‖proj A‖ + ‖proj B‖ + 2) ≤ ε := by
    have h := min_le_right 1 (ε / (‖proj A‖ + ‖proj B‖ + 2))
    calc δ * (‖proj A‖ + ‖proj B‖ + 2) ≤ (ε / (‖proj A‖ + ‖proj B‖ + 2)) * (‖proj A‖ + ‖proj B‖ + 2) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hprod : (‖proj A‖ + δ) * (‖proj B‖ + δ) ≤ ‖proj A‖ * ‖proj B‖ + ε := by
    nlinarith [norm_nonneg (proj A), norm_nonneg (proj B)]
  calc ‖proj (A * B)‖ ≤ ‖A'‖ * ‖B'‖ := hle1
    _ ≤ (‖proj A‖ + δ) * (‖proj B‖ + δ) :=
      mul_le_mul (le_of_lt hA'norm) (le_of_lt hB'norm) (norm_nonneg _) (by positivity)
    _ ≤ ‖proj A‖ * ‖proj B‖ + ε := hprod

noncomputable instance : Ring (Calkin H) where
  one := proj 1
  mul := mulDef
  left_distrib a b c := by
    rcases proj_surjective a with ⟨A, rfl⟩
    rcases proj_surjective b with ⟨B, rfl⟩
    rcases proj_surjective c with ⟨C, rfl⟩
    change proj (A * (B + C)) = proj (A * B + A * C)
    rw [mul_add]
  right_distrib a b c := by
    rcases proj_surjective a with ⟨A, rfl⟩
    rcases proj_surjective b with ⟨B, rfl⟩
    rcases proj_surjective c with ⟨C, rfl⟩
    change proj ((A + B) * C) = proj (A * C + B * C)
    rw [add_mul]
  zero_mul a := by
    rcases proj_surjective a with ⟨A, rfl⟩
    change proj (0 * A) = proj 0; rw [zero_mul]
  mul_zero a := by
    rcases proj_surjective a with ⟨A, rfl⟩
    change proj (A * 0) = proj 0; rw [mul_zero]
  mul_assoc a b c := by
    rcases proj_surjective a with ⟨A, rfl⟩
    rcases proj_surjective b with ⟨B, rfl⟩
    rcases proj_surjective c with ⟨C, rfl⟩
    change proj (A * B * C) = proj (A * (B * C)); rw [mul_assoc]
  one_mul a := by
    rcases proj_surjective a with ⟨A, rfl⟩
    change proj (1 * A) = proj A; rw [one_mul]
  mul_one a := by
    rcases proj_surjective a with ⟨A, rfl⟩
    change proj (A * 1) = proj A; rw [mul_one]

noncomputable instance : NormedRing (Calkin H) :=
  { (inferInstance : Ring (Calkin H)), (inferInstance : NormedAddCommGroup (Calkin H)) with
    dist_eq := fun x y => by rw [dist_eq_norm, sub_eq_add_neg, add_comm, ← norm_neg (-x + y)]; congr 1; abel
    norm_mul_le := norm_mulDef_le }

noncomputable instance : Algebra ℂ (Calkin H) :=
  Algebra.ofModule
    (fun r x y => by
      rcases proj_surjective x with ⟨A, rfl⟩
      rcases proj_surjective y with ⟨B, rfl⟩
      change proj ((r • A) * B) = proj (r • (A * B))
      rw [smul_mul_assoc])
    (fun r x y => by
      rcases proj_surjective x with ⟨A, rfl⟩
      rcases proj_surjective y with ⟨B, rfl⟩
      change proj (A * (r • B)) = proj (r • (A * B))
      rw [mul_smul_comm])

noncomputable instance : NormedAlgebra ℂ (Calkin H) :=
  { (inferInstance : Algebra ℂ (Calkin H)) with
    norm_smul_le := fun r x => by exact (norm_smul_le r x) }

lemma nontrivial_of_infiniteDimensional (hinf : ¬ FiniteDimensional ℂ H) :
    Nontrivial (Calkin H) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h10
  have h1mem : (1 : H →L[ℂ] H) ∈ compactSubmodule H := by
    have := (proj_eq_proj_iff (1 : H →L[ℂ] H) 0).mp h10
    simpa using this
  have hfd : FiniteDimensional ℂ H := FiniteDimensional.of_isCompactOperator_id h1mem
  exact hinf hfd

def proj_ringHom : (H →L[ℂ] H) →+* Calkin H where
  toFun := proj
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end Calkin

/-- Every bounded operator with finite-dimensional range is compact. -/
lemma mem_compactSubmodule_of_finiteDimensional_range {T : H →L[ℂ] H}
    (hfd : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    T ∈ compactSubmodule H := by
  change IsCompactOperator T.toLinearMap
  have : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := hfd
  have : ProperSpace (LinearMap.range T.toLinearMap) := FiniteDimensional.proper ℂ _
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one]
  let R : Submodule ℂ H := LinearMap.range T.toLinearMap
  have hbd : Bornology.IsBounded (T '' Metric.closedBall 0 1) :=
    T.lipschitz.isBounded_image Metric.isBounded_closedBall
  have hsub : T '' Metric.closedBall 0 1 ⊆ (R : Set H) := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hcl_sub : closure (T '' Metric.closedBall 0 1) ⊆ (R : Set H) :=
    R.closed_of_finiteDimensional.closure_subset_iff.mpr hsub
  have hcomp_in_R : IsCompact (((Subtype.val : R → H) ⁻¹' closure (T '' Metric.closedBall 0 1))) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_closure.preimage continuous_subtype_val
    · rcases (hbd.closure).subset_closedBall 0 with ⟨C, hC⟩
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨C, fun y hy => ?_⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hC hy
  have heq : closure (T '' Metric.closedBall 0 1) =
      Subtype.val '' ((Subtype.val : R → H) ⁻¹' closure (T '' Metric.closedBall 0 1)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun hx => ⟨hcl_sub hx, hx⟩, fun ⟨_, hx⟩ => hx⟩
  change IsCompact (closure (T '' Metric.closedBall 0 1))
  rw [heq]
  exact hcomp_in_R.image continuous_subtype_val

/-- If `T : H →L[ℂ] H` is bounded below on `Fᗮ` for a finite-dimensional `F`, then
`ker T` is finite-dimensional and `range T` is closed. -/
lemma fredholm_left_of_bounded_below {T : H →L[ℂ] H} {F : Submodule ℂ H}
    (hF : FiniteDimensional ℂ F) {α : ℝ} (hα : 0 < α)
    (hbb : ∀ x ∈ Fᗮ, α * ‖x‖ ≤ ‖T x‖) :
    FiniteDimensional ℂ (LinearMap.ker T.toLinearMap) ∧
    IsClosed (LinearMap.range T.toLinearMap : Set H) := by
  have : FiniteDimensional ℂ F := hF
  have : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  -- 1. `ker T` embeds injectively into `F` via `F.orthogonalProjection`.
  let K : Submodule ℂ H := LinearMap.ker T.toLinearMap
  have hK_fd : FiniteDimensional ℂ K := by
    let proj : K →ₗ[ℂ] F := (F.orthogonalProjectionOnto.toLinearMap).comp K.subtype
    have hinj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, hxK⟩ hpx
      have hx_orth : x ∈ Fᗮ := by
        have h1 : F.orthogonalProjectionOnto x = 0 := hpx
        exact (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp h1
      have hle := hbb x hx_orth
      have hTx : T x = 0 := hxK
      rw [hTx, norm_zero] at hle
      have hx0 : x = 0 := norm_le_zero_iff.mp (by nlinarith)
      exact Subtype.ext hx0
    exact FiniteDimensional.of_injective proj hinj
  -- 2. `T(Fᗮ)` is closed, and `range T = T(Fᗮ) + T(F)` with `T(F)` finite-dimensional, hence closed.
  have hTF_orth_closed : IsClosed (Submodule.map T.toLinearMap Fᗮ : Set H) := by
    have : CompleteSpace Fᗮ := F.isClosed_orthogonal.completeSpace_coe
    have hcomp_sub : CompleteSpace (Submodule.map T.toLinearMap Fᗮ) := by
      refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
      have hex : ∀ n, ∃ x : Fᗮ, T x.1 = (u n).1 := fun n => by
        rcases (u n).2 with ⟨y, hy, hTy⟩
        exact ⟨⟨y, hy⟩, hTy⟩
      choose x hx using hex
      have hxcauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff] at hu ⊢
        intro ε hε
        rcases hu (α * ε) (mul_pos hα hε) with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn => ?_⟩
        have hle := hbb (x m - x n).1 (x m - x n).2
        have hTdiff : T (x m - x n).1 = (u m).1 - (u n).1 := by
          change T ((x m).1 - (x n).1) = (u m).1 - (u n).1
          rw [map_sub, hx m, hx n]
        rw [hTdiff] at hle
        have hlt := hN m hm n hn
        rw [dist_eq_norm] at hlt ⊢
        have hle' : α * ‖x m - x n‖ < α * ε := lt_of_le_of_lt hle hlt
        exact lt_of_mul_lt_mul_left hle' (le_of_lt hα)
      rcases cauchySeq_tendsto_of_complete hxcauchy with ⟨L, hL⟩
      refine ⟨⟨T L.1, ⟨L.1, L.2, rfl⟩⟩, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hTlim := (T.continuous.tendsto L.1).comp (continuous_subtype_val.tendsto L |>.comp hL)
      rw [Metric.tendsto_atTop] at hTlim
      rcases hTlim ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      simpa [hx n, Subtype.dist_eq] using hN n hn
    exact (completeSpace_coe_iff_isComplete.mp hcomp_sub).isClosed
  have hrange_eq : LinearMap.range T.toLinearMap =
      Submodule.map T.toLinearMap Fᗮ ⊔ Submodule.map T.toLinearMap F := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hdecomp : x = (Fᗮ.orthogonalProjectionOnto x : H) + (F.orthogonalProjectionOnto x : H) := by
        have h := Submodule.starProjection_add_starProjection_orthogonal (K := F) x
        rw [add_comm] at h
        exact h.symm
      rw [hdecomp, map_add]
      exact Submodule.add_mem_sup
        ⟨(Fᗮ.orthogonalProjectionOnto x : H), (Fᗮ.orthogonalProjectionOnto x).2, rfl⟩
        ⟨(F.orthogonalProjectionOnto x : H), (F.orthogonalProjectionOnto x).2, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      · rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hTF_fd : FiniteDimensional ℂ (Submodule.map T.toLinearMap F) := by
    let φ : F →ₗ[ℂ] Submodule.map T.toLinearMap F :=
      { toFun := fun x => ⟨T x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
    exact FiniteDimensional.of_surjective φ (by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  -- Sum of a closed subspace `U` and a finite-dimensional subspace `V` in a Hilbert space is closed.
  have hsum_closed : ∀ (U V : Submodule ℂ H), IsClosed (U : Set H) → FiniteDimensional ℂ V →
      IsClosed ((U ⊔ V : Submodule ℂ H) : Set H) := by
    intro U V hU hV
    have : CompleteSpace U := hU.completeSpace_coe
    have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
    have : FiniteDimensional ℂ V := hV
    let P : H →L[ℂ] H := Uᗮ.subtypeL.comp Uᗮ.orthogonalProjectionOnto
    let W : Submodule ℂ H := Submodule.map P.toLinearMap V
    have hW_fd : FiniteDimensional ℂ W := by
      let ψ : V →ₗ[ℂ] W :=
        { toFun := fun x => ⟨P x.1, ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add P x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul P c x.1) }
      exact FiniteDimensional.of_surjective ψ (by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    have hW_closed : IsClosed (W : Set H) := W.closed_of_finiteDimensional
    have hpre : ((U ⊔ V : Submodule ℂ H) : Set H) = (P : H → H) ⁻¹' (W : Set H) := by
      ext y
      simp only [SetLike.mem_coe, Set.mem_preimage]
      constructor
      · intro hy
        rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
        rw [map_add]
        have hu0 : P u = 0 := by
          have h0 : Uᗮ.orthogonalProjectionOnto u = 0 :=
            Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.le_orthogonal_orthogonal U hu)
          change (Uᗮ.orthogonalProjectionOnto u : H) = 0
          rw [h0]; rfl
        rw [hu0, zero_add]
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, hv_eq⟩
        have hdiff : y - v ∈ U := by
          have h0 : Uᗮ.orthogonalProjectionOnto (y - v) = 0 := by
            apply Subtype.ext
            have hv_eq' : P v = P y := hv_eq
            change P (y - v) = 0
            rw [map_sub, hv_eq', sub_self]
          have hmem : y - v ∈ Uᗮᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h0
          rwa [U.orthogonal_orthogonal] at hmem
        have hy : y = (y - v) + v := by abel
        rw [hy]
        exact Submodule.add_mem_sup hdiff hv
    rw [hpre]
    exact hW_closed.preimage P.continuous
  refine ⟨hK_fd, ?_⟩
  rw [hrange_eq]
  exact hsum_closed _ _ hTF_orth_closed hTF_fd

/-- If `Calkin.proj T` is not a unit in `Calkin H`, then either `T` or `T.adjoint` fails to be
bounded below on every finite-codimensional orthogonal complement `Fᗮ`. -/
lemma non_fredholm_direction {T : H →L[ℂ] H} (hnot : ¬ IsUnit (Calkin.proj T)) :
    (∀ (F : Submodule ℂ H), FiniteDimensional ℂ F → ∀ δ > 0,
      ∃ x : H, x ∈ Fᗮ ∧ ‖x‖ = 1 ∧ ‖T x‖ < δ) ∨
    (∀ (F : Submodule ℂ H), FiniteDimensional ℂ F → ∀ δ > 0,
      ∃ y : H, y ∈ Fᗮ ∧ ‖y‖ = 1 ∧ ‖T.adjoint y‖ < δ) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨F₁, hF₁, δ₁, hδ₁, hbb₁⟩, ⟨F₂, hF₂, δ₂, hδ₂, hbb₂⟩⟩
  have hbb₁' : ∀ x ∈ F₁ᗮ, δ₁ * ‖x‖ ≤ ‖T x‖ := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hunit : (‖x‖⁻¹ : ℂ) • x ∈ F₁ᗮ := F₁ᗮ.smul_mem _ hx
    have hnorm : ‖(‖x‖⁻¹ : ℂ) • x‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hle := hbb₁ _ hunit hnorm
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg x), inv_mul_eq_div,
      le_div_iff₀ (norm_pos_iff.mpr hx0)] at hle
    exact hle
  have hbb₂' : ∀ y ∈ F₂ᗮ, δ₂ * ‖y‖ ≤ ‖T.adjoint y‖ := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    have hunit : (‖y‖⁻¹ : ℂ) • y ∈ F₂ᗮ := F₂ᗮ.smul_mem _ hy
    have hnorm : ‖(‖y‖⁻¹ : ℂ) • y‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    have hle := hbb₂ _ hunit hnorm
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg y), inv_mul_eq_div,
      le_div_iff₀ (norm_pos_iff.mpr hy0)] at hle
    exact hle
  have h1 := fredholm_left_of_bounded_below hF₁ hδ₁ hbb₁'
  have h2 := fredholm_left_of_bounded_below hF₂ hδ₂ hbb₂'
  let K : Submodule ℂ H := LinearMap.ker T.toLinearMap
  let R : Submodule ℂ H := LinearMap.range T.toLinearMap
  have : FiniteDimensional ℂ K := h1.1
  have : CompleteSpace K := FiniteDimensional.complete ℂ K
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  have : CompleteSpace R := h1.2.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have : Kᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Kᗮ
  have : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
  have : Rᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Rᗮ
  have hR_orth_eq : Rᗮ = LinearMap.ker T.adjoint.toLinearMap := by
    ext y
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, R]
    constructor
    · intro hy
      apply ext_inner_right ℂ
      intro x
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      rw [← inner_conj_symm, hy (T x) ⟨x, rfl⟩, map_zero]
    · rintro hy _ ⟨x, rfl⟩
      change @inner ℂ H _ (T x) y = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, hy, inner_zero_right]
  have hR_orth_fd : FiniteDimensional ℂ Rᗮ := hR_orth_eq ▸ h2.1
  -- `T` restricts to a continuous linear bijection `T_res : Kᗮ →L[ℂ] R`.
  let T_res : Kᗮ →L[ℂ] R :=
    (T.comp Kᗮ.subtypeL).codRestrict R (fun x => ⟨x.1, rfl⟩)
  have hT_res_inj : LinearMap.ker T_res.toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ hTx
    have hxK : x ∈ K := congr_arg Subtype.val hTx
    have hzero : x = 0 := by
      have h0 : @inner ℂ H _ x x = 0 := hx x hxK
      exact inner_self_eq_zero.mp h0
    exact Subtype.ext hzero
  have hT_res_surj : LinearMap.range T_res.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨_, ⟨x, rfl⟩⟩ _
    refine ⟨Kᗮ.orthogonalProjectionOnto x, ?_⟩
    apply Subtype.ext
    change T (Kᗮ.orthogonalProjectionOnto x : H) = T x
    have hdecomp : x = (K.orthogonalProjectionOnto x : H) + (Kᗮ.orthogonalProjectionOnto x : H) := by
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
      exact h.symm
    conv_rhs => rw [hdecomp]
    rw [map_add]
    have hK0 : T (K.orthogonalProjectionOnto x : H) = 0 := (K.orthogonalProjectionOnto x).2
    rw [hK0, zero_add]
  let Te : Kᗮ ≃L[ℂ] R := ContinuousLinearEquiv.ofBijective T_res hT_res_inj hT_res_surj
  -- Parametrix `S := Kᗮ.subtypeL ∘ Te⁻¹ ∘ R.orthogonalProjection`.
  let S : H →L[ℂ] H := Kᗮ.subtypeL.comp (Te.symm.toContinuousLinearMap.comp R.orthogonalProjectionOnto)
  have hST : S * T - 1 ∈ compactSubmodule H := by
    have heq : S * T - 1 = -(K.subtypeL.comp K.orthogonalProjectionOnto) := by
      ext x
      have h1 : S (T x) = (Kᗮ.orthogonalProjectionOnto x : H) := by
        have hdecomp : x = (K.orthogonalProjectionOnto x : H) + (Kᗮ.orthogonalProjectionOnto x : H) := by
          have h := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
          exact h.symm
        have hTx : T x = (T_res (Kᗮ.orthogonalProjectionOnto x) : H) := by
          conv_lhs => rw [hdecomp]
          rw [map_add]
          have hK0 : T (K.orthogonalProjectionOnto x : H) = 0 := (K.orthogonalProjectionOnto x).2
          rw [hK0, zero_add]; rfl
        have hproj : R.orthogonalProjectionOnto (T x) = T_res (Kᗮ.orthogonalProjectionOnto x) := by
          rw [hTx]
          exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
        change (Te.symm (R.orthogonalProjectionOnto (T x)) : H) = _
        rw [hproj]
        change (Te.symm (Te (Kᗮ.orthogonalProjectionOnto x)) : H) = _
        rw [ContinuousLinearEquiv.symm_apply_apply]
      have h2 := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
      change S (T x) - x = -(K.orthogonalProjectionOnto x : H)
      rw [h1]
      have h3 : (K.orthogonalProjectionOnto x : H) + (Kᗮ.orthogonalProjectionOnto x : H) = x := h2
      calc (Kᗮ.orthogonalProjectionOnto x : H) - x
          = (Kᗮ.orthogonalProjectionOnto x : H) -
            ((K.orthogonalProjectionOnto x : H) + (Kᗮ.orthogonalProjectionOnto x : H)) := by rw [h3]
        _ = -(K.orthogonalProjectionOnto x : H) := by abel
    rw [heq]
    apply (compactSubmodule H).neg_mem
    apply mem_compactSubmodule_of_finiteDimensional_range
    have hle : LinearMap.range (K.subtypeL.comp K.orthogonalProjectionOnto).toLinearMap ≤ K := by
      rintro _ ⟨x, rfl⟩; exact (K.orthogonalProjectionOnto x).2
    exact Submodule.finiteDimensional_of_le hle
  have hTS : T * S - 1 ∈ compactSubmodule H := by
    have heq : T * S - 1 = -(Rᗮ.subtypeL.comp Rᗮ.orthogonalProjectionOnto) := by
      ext x
      have h1 : T (S x) = (R.orthogonalProjectionOnto x : H) := by
        change (T_res (Te.symm (R.orthogonalProjectionOnto x)) : H) = _
        exact congr_arg Subtype.val (Te.apply_symm_apply (R.orthogonalProjectionOnto x))
      have h2 := Submodule.starProjection_add_starProjection_orthogonal (K := R) x
      change T (S x) - x = -(Rᗮ.orthogonalProjectionOnto x : H)
      rw [h1]
      have h3 : (R.orthogonalProjectionOnto x : H) + (Rᗮ.orthogonalProjectionOnto x : H) = x := h2
      calc (R.orthogonalProjectionOnto x : H) - x
          = (R.orthogonalProjectionOnto x : H) -
            ((R.orthogonalProjectionOnto x : H) + (Rᗮ.orthogonalProjectionOnto x : H)) := by rw [h3]
        _ = -(Rᗮ.orthogonalProjectionOnto x : H) := by abel
    rw [heq]
    apply (compactSubmodule H).neg_mem
    apply mem_compactSubmodule_of_finiteDimensional_range
    have hle : LinearMap.range (Rᗮ.subtypeL.comp Rᗮ.orthogonalProjectionOnto).toLinearMap ≤ Rᗮ := by
      rintro _ ⟨x, rfl⟩; exact (Rᗮ.orthogonalProjectionOnto x).2
    exact Submodule.finiteDimensional_of_le hle
  have hST_eq : Calkin.proj S * Calkin.proj T = 1 := by
    change Calkin.proj (S * T) = Calkin.proj 1
    exact (Calkin.proj_eq_proj_iff _ _).mpr hST
  have hTS_eq : Calkin.proj T * Calkin.proj S = 1 := by
    change Calkin.proj (T * S) = Calkin.proj 1
    exact (Calkin.proj_eq_proj_iff _ _).mpr hTS
  exact hnot ⟨⟨Calkin.proj T, Calkin.proj S, hTS_eq, hST_eq⟩, rfl⟩

omit [CompleteSpace H] in
/-- Inductively extract `N` orthonormal vectors `x_0, ..., x_{N-1}` with `‖T x_j‖ < δ`. -/
lemma exists_orthonormal_small {T : H →L[ℂ] H}
    (hdir : ∀ (F : Submodule ℂ H), FiniteDimensional ℂ F → ∀ δ > 0,
      ∃ x : H, x ∈ Fᗮ ∧ ‖x‖ = 1 ∧ ‖T x‖ < δ)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : Fin N → H, Orthonormal ℂ x ∧ ∀ j : Fin N, ‖T (x j)‖ < δ := by
  induction N with
  | zero =>
    exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    rcases ih with ⟨x, hx_on, hx_sm⟩
    let F : Submodule ℂ H := Submodule.span ℂ (Set.range x)
    have hF : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
    rcases hdir F hF δ hδ with ⟨v, hv_orth, hv_norm, hv_sm⟩
    let x' : Fin (n + 1) → H := Fin.snoc x v
    refine ⟨x', ?_, ?_⟩
    · refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · simpa [x'] using hv_norm
        · simpa [x'] using hx_on.1 k
      · revert hij
        refine Fin.lastCases ?_ (fun k => ?_) i
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun l _ => ?_) j
          simp only [x', Fin.snoc_last, Fin.snoc_castSucc]
          exact inner_eq_zero_symm.mp (hv_orth (x l) (Submodule.subset_span ⟨l, rfl⟩))
        · refine Fin.lastCases (fun _ => ?_) (fun l hkl => ?_) j
          · simp only [x', Fin.snoc_last, Fin.snoc_castSucc]
            exact hv_orth (x k) (Submodule.subset_span ⟨k, rfl⟩)
          · simp only [x', Fin.snoc_castSucc]
            exact hx_on.2 (fun h => hkl (congr_arg Fin.castSucc h))
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa [x'] using hv_sm
      · simpa [x'] using hx_sm k

/-- In Case 2 (`(spectrum ℂ D).Finite` and `¬ FiniteDimensional ℂ H`), for every `N : ℕ` and `c > 0`,
there exist `N` linearly independent operators in `SchattenSpace H p hp` on whose span
`‖δ_D S‖ < c ‖S‖`. -/
lemma exists_small_subspace_of_finite_spectrum {p : ℝ} (hp : 1 ≤ p)
    (hinfH : ¬ FiniteDimensional ℂ H) (D : H →L[ℂ] H)
    (hfin : (spectrum ℂ D).Finite) (N : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ (T : Fin N → SchattenSpace H p hp), LinearIndependent ℂ T ∧
      ∀ (a : Fin N → ℂ), (∑ i, a i • T i) ≠ 0 →
        ‖SchattenSpace.innerDerivCLM D (∑ i, a i • T i)‖ < c * ‖∑ i, a i • T i‖ := by
  have : Nontrivial (Calkin H) := Calkin.nontrivial_of_infiniteDimensional hinfH
  rcases spectrum.nonempty (Calkin.proj D) with ⟨μ₀, hμ₀_calk⟩
  have hnot_unit : ¬ IsUnit (Calkin.proj (D - μ₀ • (1 : H →L[ℂ] H))) := by
    intro hu
    apply hμ₀_calk
    have hneg : algebraMap ℂ (Calkin H) μ₀ - Calkin.proj D =
        -Calkin.proj (D - μ₀ • (1 : H →L[ℂ] H)) := by
      change Calkin.proj_ringHom (μ₀ • (1 : H →L[ℂ] H)) - Calkin.proj_ringHom D =
        -Calkin.proj_ringHom (D - μ₀ • (1 : H →L[ℂ] H))
      rw [← map_sub, ← map_neg]
      congr 1; abel
    change IsUnit (algebraMap ℂ (Calkin H) μ₀ - Calkin.proj D)
    rw [hneg]
    exact hu.neg
  have hμ₀_spec : μ₀ ∈ spectrum ℂ D := by
    intro hu
    apply hnot_unit
    have hneg : D - μ₀ • (1 : H →L[ℂ] H) = -(algebraMap ℂ (H →L[ℂ] H) μ₀ - D) := by
      rw [Algebra.algebraMap_eq_smul_one]; abel
    rw [hneg]
    exact (hu.neg).map Calkin.proj_ringHom
  have hμ₀_fr : μ₀ ∈ frontier (spectrum ℂ D) := by
    refine ⟨subset_closure hμ₀_spec, ?_⟩
    intro hint
    rcases Metric.isOpen_iff.mp isOpen_interior μ₀ hint with ⟨r, hr_pos, hr_sub⟩
    have hball_inf : (Metric.ball μ₀ r).Infinite := by
      have hIoo : (Set.Ioo (0 : ℝ) r).Infinite := Set.Ioo_infinite hr_pos
      refine (hIoo.image (f := fun t : ℝ => μ₀ + (t : ℂ)) (fun a _ b _ h => by
        exact_mod_cast add_left_cancel h)).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht.2
    exact hball_inf (hfin.subset (hr_sub.trans interior_subset))
  let δ : ℝ := c / (Real.sqrt N + 2)
  have hδpos : 0 < δ := by positivity
  have hNsqrt_le : (1 + Real.sqrt N) * δ < c := by
    calc (1 + Real.sqrt N) * δ = (1 + Real.sqrt N) * (c / (Real.sqrt N + 2)) := rfl
      _ < (Real.sqrt N + 2) * (c / (Real.sqrt N + 2)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = c := mul_div_cancel₀ c (by positivity)
  rcases non_fredholm_direction hnot_unit with hdirL | hdirR
  · -- Left direction: orthonormal `x_0, ..., x_{N-1}` for `D - μ₀ I` and one unit `y` for `D^* - μ₀^* I`.
    rcases exists_orthonormal_small hdirL N hδpos with ⟨x, hx_on, hx_sm⟩
    rcases mem_approx_point_spectrum_adjoint_of_mem_frontier hμ₀_fr δ hδpos with ⟨y, hy_norm, hy_sm⟩
    let T : Fin N → SchattenSpace H p hp := fun j =>
      ⟨rankOne (x j) y, (isSchatten_rankOne hp _ _).1⟩
    have hsum_eq : ∀ a : Fin N → ℂ,
        (∑ j : Fin N, a j • T j).val = rankOne (∑ j : Fin N, a j • x j) y := by
      intro a
      have hval_sum : ∀ (s : Finset (Fin N)) (g : Fin N → SchattenSpace H p hp),
          (∑ k ∈ s, g k).val = ∑ k ∈ s, (g k).val := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hks ih => simp [Finset.sum_insert hks, ih]
      rw [hval_sum]
      ext u
      simp only [sum_apply, SchattenSpace.smul_val,
        smul_apply, T, rankOne_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm]
    refine ⟨T, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro a ha
      have hv0 : (∑ j : Fin N, a j • x j) = 0 := by
        have hnorm : schattenNorm p (rankOne (∑ j : Fin N, a j • x j) y) = 0 := by
          rw [← hsum_eq a, ha]; exact (isSchatten_zero hp).2
        rw [(isSchatten_rankOne hp _ _).2, hy_norm, mul_one] at hnorm
        exact norm_eq_zero.mp hnorm
      exact Fintype.linearIndependent_iff.mp hx_on.linearIndependent a hv0
    · intro a hSne
      set v : H := ∑ j : Fin N, a j • x j
      set S : SchattenSpace H p hp := ∑ j : Fin N, a j • T j
      have hSnorm : ‖S‖ = ‖v‖ := by
        change schattenNorm p S.val = ‖v‖
        rw [hsum_eq a, (isSchatten_rankOne hp v y).2, hy_norm, mul_one]
      have hv_pos : 0 < ‖v‖ := by rw [← hSnorm]; exact norm_pos_iff.mpr hSne
      have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin N, ‖a j‖ ^ 2 := by
        -- Direct calculation via orthonormal expansion
        have h1 : @inner ℂ H _ v v = ∑ j : Fin N, (star (a j) * a j) := by
          simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_eq_single j]
          · rw [inner_self_eq_norm_sq_to_K, hx_on.1 j]; simp; ring
          · intro k _ hkj; rw [hx_on.2 hkj]; simp
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [inner_self_eq_norm_sq_to_K] at h1
        have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((∑ j : Fin N, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
          have h1' : (‖v‖ : ℂ) ^ 2 = ∑ j : Fin N, star (a j) * a j := h1
          push_cast
          rw [h1']
          apply Finset.sum_congr rfl
          intro j _
          rw [Complex.star_def, RCLike.conj_mul]; rfl
        exact_mod_cast h2
      have hsum_a : ∑ j : Fin N, ‖a j‖ ≤ Real.sqrt N * ‖v‖ := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun _ => (1 : ℝ)) (fun j => ‖a j‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← hv_sq] at hcs
        have hsq : (∑ j : Fin N, ‖a j‖) ^ 2 ≤ (Real.sqrt N * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          exact hcs
        nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N))) (fun j _ => norm_nonneg (a j)),
          mul_nonneg (Real.sqrt_nonneg N) (norm_nonneg v)]
      have hTv : ‖(D - μ₀ • (1 : H →L[ℂ] H)) v‖ ≤ Real.sqrt N * δ * ‖v‖ := by
        calc ‖(D - μ₀ • (1 : H →L[ℂ] H)) v‖
            = ‖∑ j : Fin N, a j • (D - μ₀ • (1 : H →L[ℂ] H)) (x j)‖ := by
              simp [v, map_sum, map_smul]
          _ ≤ ∑ j : Fin N, ‖a j • (D - μ₀ • (1 : H →L[ℂ] H)) (x j)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin N, ‖a j‖ * δ := by
              apply Finset.sum_le_sum
              intro j _
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left (le_of_lt (hx_sm j)) (norm_nonneg _)
          _ = (∑ j : Fin N, ‖a j‖) * δ := (Finset.sum_mul _ _ _).symm
          _ ≤ (Real.sqrt N * ‖v‖) * δ := mul_le_mul_of_nonneg_right hsum_a (le_of_lt hδpos)
          _ = Real.sqrt N * δ * ‖v‖ := by ring
      have hcomm_eq : S.val.comp D - D.comp S.val =
          rankOne v ((D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) y) +
          (-1 : ℂ) • rankOne ((D - μ₀ • (1 : H →L[ℂ] H)) v) y := by
        rw [hsum_eq a]
        exact comm_rankOne D μ₀ v y
      have hderiv : ‖SchattenSpace.innerDerivCLM D S‖ ≤ (1 + Real.sqrt N) * δ * ‖v‖ := by
        change schattenNorm p (S.val.comp D - D.comp S.val) ≤ _
        rw [hcomm_eq]
        have h1 := isSchatten_rankOne hp v ((D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) y)
        have h2 := isSchatten_rankOne hp ((D - μ₀ • (1 : H →L[ℂ] H)) v) y
        have h2neg := isSchatten_smul hp (-1 : ℂ) h2.1
        have hsum := isSchatten_add hp h1.1 h2neg.1
        calc schattenNorm p _ ≤ schattenNorm p _ + schattenNorm p _ := hsum.2
          _ = ‖v‖ * ‖(D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) y‖ +
              ‖(D - μ₀ • (1 : H →L[ℂ] H)) v‖ * ‖y‖ := by
                rw [h1.2, h2neg.2, h2.2]; simp
          _ ≤ ‖v‖ * δ + (Real.sqrt N * δ * ‖v‖) * 1 := by
                rw [hy_norm]
                exact add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hy_sm) (norm_nonneg v))
                  (mul_le_mul_of_nonneg_right hTv zero_le_one)
          _ = (1 + Real.sqrt N) * δ * ‖v‖ := by ring
      rw [hSnorm]
      exact lt_of_le_of_lt hderiv (mul_lt_mul_of_pos_right hNsqrt_le hv_pos)
  · -- Right direction: one unit `x` for `D - μ₀ I` and orthonormal `y_0, ..., y_{N-1}` for `D^* - μ₀^* I`.
    rcases exists_orthonormal_small hdirR N hδpos with ⟨y, hy_on, hy_sm⟩
    rcases mem_approx_point_spectrum_of_mem_frontier hμ₀_fr δ hδpos with ⟨x, hx_norm, hx_sm⟩
    let T : Fin N → SchattenSpace H p hp := fun j =>
      ⟨rankOne x (y j), (isSchatten_rankOne hp _ _).1⟩
    have hsum_eq : ∀ a : Fin N → ℂ,
        (∑ j : Fin N, a j • T j).val = rankOne x (∑ j : Fin N, star (a j) • y j) := by
      intro a
      have hval_sum : ∀ (s : Finset (Fin N)) (g : Fin N → SchattenSpace H p hp),
          (∑ k ∈ s, g k).val = ∑ k ∈ s, (g k).val := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hks ih => simp [Finset.sum_insert hks, ih]
      rw [hval_sum]
      ext u
      simp only [sum_apply, SchattenSpace.smul_val,
        smul_apply, T, rankOne_apply, sum_inner, inner_smul_left,
        Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul, Complex.star_def, Complex.conj_conj]
    refine ⟨T, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro a ha
      have hw0 : (∑ j : Fin N, star (a j) • y j) = 0 := by
        have hnorm : schattenNorm p (rankOne x (∑ j : Fin N, star (a j) • y j)) = 0 := by
          rw [← hsum_eq a, ha]; exact (isSchatten_zero hp).2
        rw [(isSchatten_rankOne hp _ _).2, hx_norm, one_mul] at hnorm
        exact norm_eq_zero.mp hnorm
      have hstar0 := Fintype.linearIndependent_iff.mp hy_on.linearIndependent (fun j => star (a j)) hw0
      intro j
      exact star_eq_zero.mp (hstar0 j)
    · intro a hSne
      set w : H := ∑ j : Fin N, star (a j) • y j
      set S : SchattenSpace H p hp := ∑ j : Fin N, a j • T j
      have hSnorm : ‖S‖ = ‖w‖ := by
        change schattenNorm p S.val = ‖w‖
        rw [hsum_eq a, (isSchatten_rankOne hp x w).2, hx_norm, one_mul]
      have hw_pos : 0 < ‖w‖ := by rw [← hSnorm]; exact norm_pos_iff.mpr hSne
      have hw_sq : ‖w‖ ^ 2 = ∑ j : Fin N, ‖a j‖ ^ 2 := by
        have h1 : @inner ℂ H _ w w = ∑ j : Fin N, (a j * star (a j)) := by
          simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_eq_single j]
          · rw [inner_self_eq_norm_sq_to_K, hy_on.1 j]; simp; ring
          · intro k _ hkj; rw [hy_on.2 hkj]; simp
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [inner_self_eq_norm_sq_to_K] at h1
        have h2 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ((∑ j : Fin N, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
          have h1' : (‖w‖ : ℂ) ^ 2 = ∑ j : Fin N, a j * star (a j) := h1
          push_cast
          rw [h1']
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_comm, Complex.star_def, RCLike.conj_mul]; rfl
        exact_mod_cast h2
      have hsum_a : ∑ j : Fin N, ‖a j‖ ≤ Real.sqrt N * ‖w‖ := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun _ => (1 : ℝ)) (fun j => ‖a j‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← hw_sq] at hcs
        have hsq : (∑ j : Fin N, ‖a j‖) ^ 2 ≤ (Real.sqrt N * ‖w‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          exact hcs
        nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N))) (fun j _ => norm_nonneg (a j)),
          mul_nonneg (Real.sqrt_nonneg N) (norm_nonneg w)]
      have hTw : ‖(D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) w‖ ≤ Real.sqrt N * δ * ‖w‖ := by
        calc ‖(D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) w‖
            = ‖∑ j : Fin N, star (a j) • (D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) (y j)‖ := by
              simp [w, map_sum, map_smul]
          _ ≤ ∑ j : Fin N, ‖star (a j) • (D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) (y j)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : Fin N, ‖a j‖ * δ := by
              apply Finset.sum_le_sum
              intro j _
              rw [norm_smul, norm_star]
              have hadj : ContinuousLinearMap.adjoint (D - μ₀ • (1 : H →L[ℂ] H)) =
                  D.adjoint - star μ₀ • (1 : H →L[ℂ] H) := by
                have h1 : ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 :=
                  ContinuousLinearMap.adjoint_id
                rw [map_sub, ContinuousLinearMap.adjoint.map_smulₛₗ, h1, Complex.star_def]
              rw [← hadj]
              exact mul_le_mul_of_nonneg_left (le_of_lt (hy_sm j)) (norm_nonneg _)
          _ = (∑ j : Fin N, ‖a j‖) * δ := (Finset.sum_mul _ _ _).symm
          _ ≤ (Real.sqrt N * ‖w‖) * δ := mul_le_mul_of_nonneg_right hsum_a (le_of_lt hδpos)
          _ = Real.sqrt N * δ * ‖w‖ := by ring
      have hcomm_eq : S.val.comp D - D.comp S.val =
          rankOne x ((D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) w) +
          (-1 : ℂ) • rankOne ((D - μ₀ • (1 : H →L[ℂ] H)) x) w := by
        rw [hsum_eq a]
        exact comm_rankOne D μ₀ x w
      have hderiv : ‖SchattenSpace.innerDerivCLM D S‖ ≤ (1 + Real.sqrt N) * δ * ‖w‖ := by
        change schattenNorm p (S.val.comp D - D.comp S.val) ≤ _
        rw [hcomm_eq]
        have h1 := isSchatten_rankOne hp x ((D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) w)
        have h2 := isSchatten_rankOne hp ((D - μ₀ • (1 : H →L[ℂ] H)) x) w
        have h2neg := isSchatten_smul hp (-1 : ℂ) h2.1
        have hsum := isSchatten_add hp h1.1 h2neg.1
        calc schattenNorm p _ ≤ schattenNorm p _ + schattenNorm p _ := hsum.2
          _ = ‖x‖ * ‖(D.adjoint - star μ₀ • (1 : H →L[ℂ] H)) w‖ +
              ‖(D - μ₀ • (1 : H →L[ℂ] H)) x‖ * ‖w‖ := by
                rw [h1.2, h2neg.2, h2.2]; simp
          _ ≤ 1 * (Real.sqrt N * δ * ‖w‖) + δ * ‖w‖ := by
                rw [hx_norm]
                exact add_le_add (mul_le_mul_of_nonneg_left hTw zero_le_one)
                  (mul_le_mul_of_nonneg_right (le_of_lt hx_sm) (norm_nonneg w))
          _ = (1 + Real.sqrt N) * δ * ‖w‖ := by ring
      rw [hSnorm]
      exact lt_of_le_of_lt hderiv (mul_lt_mul_of_pos_right hNsqrt_le hw_pos)

end CalkinAndFiniteSpectrum

end OMA.S_mo_160636

theorem OMA.solution : type_of% @OMA.S_mo_160636.main := by
  intro H _ _ _ p hp
  let Lp := OMA.S_mo_160636.schattenSubmodule H p hp
  refine ⟨Lp, fun _ => Iff.rfl, fun D => ?_⟩
  let e := OMA.S_mo_160636.SchattenSpace.equivSubmodule (H := H) (p := p) (hp := hp)
  let δclm := OMA.S_mo_160636.SchattenSpace.innerDerivCLM (H := H) (p := p) (hp := hp) D
  let δ : Lp →ₗ[ℂ] Lp := e.symm.toLinearMap.comp (δclm.toLinearMap.comp e.toLinearMap)
  refine ⟨δ, fun A => rfl, ?_⟩
  constructor
  · rintro ⟨hker, hcoker⟩
    by_contra hinfH
    -- Transport finite-dimensionality of `ker δ` and `coker δ` to `δclm` on `SchattenSpace H p hp`.
    have hker_clm : FiniteDimensional ℂ (LinearMap.ker δclm.toLinearMap) := by
      have : FiniteDimensional ℂ (LinearMap.ker δ) := hker
      let φ : LinearMap.ker δ →ₗ[ℂ] LinearMap.ker δclm.toLinearMap :=
        { toFun := fun x => ⟨e x.1, by
            change δclm (e x.1) = 0
            have hx : δ x.1 = 0 := x.2
            have hx' : e.symm (δclm (e x.1)) = 0 := hx
            exact e.symm.injective (by rw [hx', map_zero])⟩
          map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul e c x.1) }
      have hsurj : Function.Surjective φ := by
        intro y
        refine ⟨⟨e.symm y.1, ?_⟩, Subtype.ext (e.apply_symm_apply y.1)⟩
        change e.symm (δclm (e (e.symm y.1))) = 0
        rw [e.apply_symm_apply]
        have hy : δclm y.1 = 0 := y.2
        rw [hy, map_zero]
      exact Module.Finite.of_surjective φ hsurj
    have hcoker_clm : FiniteDimensional ℂ
        (OMA.S_mo_160636.SchattenSpace H p hp ⧸ LinearMap.range δclm.toLinearMap) := by
      let ψ : (Lp ⧸ LinearMap.range δ) →ₗ[ℂ]
          (OMA.S_mo_160636.SchattenSpace H p hp ⧸ LinearMap.range δclm.toLinearMap) :=
        Submodule.liftQ (LinearMap.range δ)
          ((Submodule.mkQ (LinearMap.range δclm.toLinearMap)).comp e.toLinearMap)
          (by
            rintro _ ⟨x, rfl⟩
            change Submodule.Quotient.mk (e (e.symm (δclm (e x)))) = 0
            rw [e.apply_symm_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨e x, rfl⟩)
      have hsurj : Function.Surjective ψ := by
        intro q
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        refine ⟨Submodule.Quotient.mk (e.symm x), ?_⟩
        change Submodule.Quotient.mk (e (e.symm x)) = _
        rw [e.apply_symm_apply]
      exact FiniteDimensional.of_surjective ψ hsurj
    rcases OMA.S_mo_160636.no_small_subspace_of_fredholm δclm hker_clm hcoker_clm with
      ⟨N, c, hc, hno⟩
    by_cases hinf_spec : (spectrum ℂ D).Infinite
    · exact hno (OMA.S_mo_160636.exists_small_subspace_of_infinite_spectrum hp D hinf_spec N c hc)
    · exact hno (OMA.S_mo_160636.exists_small_subspace_of_finite_spectrum hp hinfH D
        (Set.not_infinite.mp hinf_spec) N c hc)
  · intro hfdH
    have : FiniteDimensional ℂ H := hfdH
    have : FiniteDimensional ℂ (H →L[ℂ] H) :=
      FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℂ)
        ContinuousLinearMap.coe_injective
    have : FiniteDimensional ℂ Lp := Submodule.finiteDimensional_of_le (le_top : Lp ≤ ⊤)
    exact ⟨inferInstance, inferInstance⟩
