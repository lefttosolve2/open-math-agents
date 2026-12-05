import OMAStatements.S_mo_436091
import Mathlib

open Polynomial

theorem OMA.iterDeriv_poly (P : ℝ[X]) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => P.eval t) = fun t => (derivative^[j] P).eval t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Polynomial.deriv, Function.iterate_succ_apply']

theorem OMA.exL (n : ℕ) (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, L w = 0 ∧ ∃ v, L v = 1 := by
  by_cases h : w ⟨0, by omega⟩ = 0
  · exact ⟨EuclideanSpace.proj ⟨0, by omega⟩, h, EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  · refine ⟨w ⟨1, by omega⟩ • EuclideanSpace.proj ⟨0, by omega⟩ -
        w ⟨0, by omega⟩ • EuclideanSpace.proj ⟨1, by omega⟩, ?_,
      EuclideanSpace.single ⟨1, by omega⟩ (-(w ⟨0, by omega⟩)⁻¹), ?_⟩
    · simp; ring
    · simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by
  intro n k hn hk x K _ _ hKi hx
  rintro ⟨C0, hC⟩
  obtain ⟨L, hLw, v, hLv⟩ := OMA.exL n hn (x ⟨0, by omega⟩ - x ⟨1, by omega⟩)
  have hL01 : L (x ⟨0, by omega⟩) = L (x ⟨1, by omega⟩) := by
    rw [map_sub] at hLw; linarith
  set P : ℝ[X] := ∏ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin k)), (X - C (L (x i))) with hP
  have hdeg : P.natDegree < k := by
    rw [hP, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hP0 : P ≠ 0 := by
    rw [hP]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
  have hroot : ∀ i, P.eval (L (x i)) = 0 := by
    intro i
    rw [hP, eval_prod]
    by_cases hi : i = ⟨0, by omega⟩
    · apply Finset.prod_eq_zero (i := (⟨1, by omega⟩ : Fin k))
        (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
      simp [hi, hL01]
    · apply Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
      simp
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => P.eval t) := by
    simpa using P.contDiff_aeval (𝕜 := ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
  have hD : ∀ z, iteratedFDeriv ℝ k ((fun t : ℝ => P.eval t) ∘ L) z = 0 := by
    intro z
    rw [L.iteratedFDeriv_comp_right hsm z (i := k) (by exact_mod_cast le_top)]
    have h0 : iteratedFDeriv ℝ k (fun t : ℝ => P.eval t) (L z) = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, OMA.iterDeriv_poly,
        iterate_derivative_eq_zero hdeg]
      simp
    rw [h0]
    ext m
    simp
  obtain ⟨y0, hy0⟩ := hKi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y0 hy0
  have hv : v ≠ 0 := by rintro rfl; simp at hLv
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨a, ha, har⟩ := (Set.Ioo_infinite (a := L y0) (b := L y0 + ε / ‖v‖)
    (by have : 0 < ε / ‖v‖ := by positivity
        linarith)).exists_notMem_finite (P.roots.toFinset.finite_toSet)
  have hy : y0 + (a - L y0) • v ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [ha.1])]
    have h1 : a - L y0 < ε / ‖v‖ := by linarith [ha.2]
    exact (lt_div_iff₀ hvn).mp h1))
  have hfin := hC ((fun t : ℝ => P.eval t) ∘ L) (hsm.comp L.contDiff) (fun i => hroot i) 0
    (fun z _ => by rw [hD z]; simp) _ hy
  have hLy : L (y0 + (a - L y0) • v) = a := by simp [hLv]
  simp only [Function.comp_apply, hLy, mul_zero, abs_nonpos_iff] at hfin
  exact har (by simpa [mem_roots hP0] using hfin)
