import OMAStatements.S_mo_436091
import Mathlib

namespace MO436091P

open Polynomial

lemma iteratedDeriv_eval (P : ℝ[X]) (m : ℕ) :
    iteratedDeriv m (fun t => P.eval t) = fun t => (derivative^[m] P).eval t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Polynomial.deriv, Function.iterate_succ_apply']

lemma iteratedFDeriv_eval_zero (P : ℝ[X]) (m : ℕ) (hm : P.natDegree < m) (t : ℝ) :
    iteratedFDeriv ℝ m (fun t => P.eval t) t = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eval,
    Polynomial.iterate_derivative_eq_zero hm]
  simp

lemma polySmooth (P : ℝ[X]) (m : WithTop ℕ∞) : ContDiff ℝ m (fun t : ℝ => P.eval t) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) P m
  have e : (fun x : ℝ => Polynomial.aeval x P) = fun t => P.eval t := by
    funext t
    simp [Polynomial.coe_aeval_eq_eval]
  rw [e] at h
  exact h

lemma comp_zero {n : ℕ} (P : ℝ[X]) (m : ℕ) (hm : P.natDegree < m)
    (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ m ((fun t => P.eval t) ∘ ℓ) z = 0 := by
  rw [ℓ.iteratedFDeriv_comp_right (polySmooth P ⊤) z le_top,
    iteratedFDeriv_eval_zero P m hm]
  ext v
  simp

lemma exists_orth {n : ℕ} (hn : 2 ≤ n) (d : EuclideanSpace ℝ (Fin n)) :
    ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ inner ℝ v d = 0 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ d)
  have h2 : Module.finrank ℝ (ℝ ∙ d) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({d} : Set (EuclideanSpace ℝ (Fin n)))
    simpa using this
  rw [finrank_euclideanSpace_fin] at h1
  have hne : (ℝ ∙ d)ᗮ ≠ ⊥ := by
    intro h
    have : Module.finrank ℝ ((ℝ ∙ d)ᗮ) = 0 := by rw [h]; simp
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hv0, ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
  rw [real_inner_comm]
  exact hv

end MO436091P

open MO436091P Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by
  rintro n k hn hk x K _hK _hKb hint hx ⟨C0, hC⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨v, hv0, hvd⟩ := exists_orth hn (x i1 - x i0)
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ v
  have hℓ : ∀ z, ℓ z = inner ℝ v z := fun z => rfl
  have hℓ10 : ℓ (x i1) = ℓ (x i0) := by
    rw [hℓ, hℓ]
    rw [inner_sub_right] at hvd
    linarith
  let P : ℝ[X] := ∏ i ∈ Finset.univ.erase i1, (X - Polynomial.C (ℓ (x i)))
  let f : EuclideanSpace ℝ (Fin n) → ℝ := (fun t => P.eval t) ∘ ℓ
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := (polySmooth P _).comp ℓ.contDiff
  have hdeg : P.natDegree < k := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase i1)
      (fun i => (X - Polynomial.C (ℓ (x i))))
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin] at h1
    have : P.natDegree ≤ k - 1 := h1
    omega
  have heval : ∀ t, P.eval t = ∏ i ∈ Finset.univ.erase i1, (t - ℓ (x i)) := by
    intro t
    simp [P, eval_prod]
  have hzero : ∀ i, f (x i) = 0 := by
    intro i
    show P.eval (ℓ (x i)) = 0
    rw [heval]
    by_cases hi : i = i1
    · rw [hi, hℓ10]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ _⟩) (sub_self _)
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) (sub_self _)
  have hder : ∀ z ∈ K, ‖iteratedFDeriv ℝ k f z‖ ≤ 0 := by
    intro z _
    rw [comp_zero P k hdeg ℓ z]
    simp
  have hfK : ∀ y ∈ K, f y = 0 := by
    intro y hy
    have := hC f hsmooth hzero 0 hder y hy
    rw [mul_zero] at this
    exact abs_nonpos_iff.mp this
  obtain ⟨y0, hy0⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y0 hy0
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set c : ℝ := ‖v‖ ^ 2 with hc
  have hcpos : 0 < c := by positivity
  let B : Finset ℝ := (Finset.univ.erase i1).image (fun i => (ℓ (x i) - ℓ y0) / c)
  have hε : 0 < r / (‖v‖ + 1) := by positivity
  obtain ⟨s, hs, hsB⟩ := (Set.Ioo_infinite hε).exists_notMem_finset B
  have hyK : y0 + s • v ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs.1]
    have h1 : s * (‖v‖ + 1) < r := by
      have := hs.2
      rw [lt_div_iff₀ (by positivity)] at this
      exact this
    nlinarith
  have hfy := hfK _ hyK
  have hly : ℓ (y0 + s • v) = ℓ y0 + s * c := by
    rw [hℓ, hℓ, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have : f (y0 + s • v) ≠ 0 := by
    show P.eval (ℓ (y0 + s • v)) ≠ 0
    rw [heval, hly]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi h
    apply hsB
    apply Finset.mem_image.mpr
    refine ⟨i, hi, ?_⟩
    field_simp
    linarith
  exact this hfy
