import OMAStatements.S_mo_356283
import Mathlib

/-!
A deterministic counterexample in `H = L²(ℕ, counting measure) ≅ ℓ²`.  Let `e_n` be the
indicator of `{n}`, an orthonormal sequence, and put `W_{n,j} = e_n / n` for every `j`.  The
array is trivially stationary, `∑_j W_{n,j} = e_n`, so `E‖∑_j W_{n,j}‖² = 1` converges, but the
laws `δ_{e_n}` are not tight: a compact set cannot contain all `e_n`, which are pairwise at
distance `√2`.
-/

namespace OMA.S_mo_356283.Proof

open MeasureTheory Filter Topology

noncomputable abbrev H := Lp ℝ 2 (Measure.count : Measure ℕ)

theorem count_ne (n : ℕ) : (Measure.count : Measure ℕ) {n} ≠ ⊤ := by
  rw [Measure.count_singleton]; exact ENNReal.one_ne_top

noncomputable def e (n : ℕ) : H :=
  indicatorConstLp 2 (measurableSet_singleton n) (count_ne n) (1 : ℝ)

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  unfold e
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Measure.real, Measure.count_singleton]

theorem inner_e {m n : ℕ} (h : m ≠ n) : (inner ℝ (e m) (e n) : ℝ) = 0 := by
  unfold e
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ]
  have hae := @indicatorConstLp_coeFn _ _ _ 2 (Measure.count : Measure ℕ) _ {n}
    (measurableSet_singleton n) (count_ne n) (1 : ℝ)
  have hae' := ae_restrict_of_ae (s := ({m} : Set ℕ)) hae
  rw [integral_congr_ae (hae'.mono fun x hx => by rw [hx])]
  rw [integral_singleton]
  simp [Set.indicator_of_notMem (show m ∉ ({n} : Set ℕ) from h)]

theorem dist_e {m n : ℕ} (h : m ≠ n) : 1 < dist (e m) (e n) := by
  rw [dist_eq_norm]
  have h2 : ‖e m - e n‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, norm_e, norm_e, inner_e h]
    norm_num
  nlinarith [norm_nonneg (e m - e n)]

end OMA.S_mo_356283.Proof

open MeasureTheory Filter Topology OMA.S_mo_356283.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_356283.main := by
  intro h
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  let W : (n : ℕ) → Fin n → Unit → H := fun n _ _ => ((n : ℝ)⁻¹) • e n
  have hsum : ∀ n : ℕ, 1 ≤ n → ∀ ω, ∑ j : Fin n, W n j ω = e n := by
    intro n hn ω
    simp only [W, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hK := h H Unit (Measure.dirac ()) W (fun n j => measurable_const)
    (fun n j => integrable_const (‖((n : ℝ)⁻¹) • e n‖ ^ 2))
    (fun n k d t u _ => rfl)
    ⟨1, by
      apply tendsto_const_nhds.congr'
      rw [EventuallyEq, eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      simp [hsum n hn, norm_e]⟩
    (1 / 2) (by norm_num)
  obtain ⟨K, hKc, hKn⟩ := hK
  have hmem : ∀ n : ℕ, 1 ≤ n → e n ∈ K := by
    intro n hn
    by_contra hnot
    have hset : {ω : Unit | (∑ j : Fin n, W n j ω) ∉ K} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, hsum n hn ω]
      exact hnot
    have := hKn n
    rw [hset, measure_univ] at this
    norm_num at this
  obtain ⟨a, _, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := fun k => e (k + 1))
    (fun k => hmem (k + 1) (by omega))
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (by omega)
  have hne : φ N + 1 ≠ φ (N + 1) + 1 := by
    have := hφ (show N < N + 1 by omega)
    omega
  have hd := dist_e hne
  have htri := dist_triangle_right (e (φ N + 1)) (e (φ (N + 1) + 1)) a
  simp only [Function.comp_apply] at h1 h2
  linarith
