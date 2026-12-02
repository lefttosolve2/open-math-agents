import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2

namespace OMA.Erdos101ChartAux

open Polynomial

/-- The functional `v ↦ v 0 + t v 1 + t² v 2`. -/
noncomputable def phi (t : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj 0 + t • LinearMap.proj 1 + (t ^ 2) • LinearMap.proj 2

theorem phi_apply (t : ℝ) (v : Fin 3 → ℝ) : phi t v = v 0 + t * v 1 + t ^ 2 * v 2 := by
  simp [phi]

/-- The quadratic attached to a vector. -/
noncomputable def P (w : Fin 3 → ℝ) : ℝ[X] := C (w 0) + C (w 1) * X + C (w 2) * X ^ 2

theorem P_eval (w : Fin 3 → ℝ) (t : ℝ) : (P w).eval t = w 0 + t * w 1 + t ^ 2 * w 2 := by
  simp [P]; ring

theorem P_ne_zero (w : Fin 3 → ℝ) (hw : w ≠ 0) : P w ≠ 0 := by
  intro h
  apply hw
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  simp [P, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1 h2
  funext i
  fin_cases i <;> simp [h0, h1, h2]

theorem exists_avoid (W : Finset (Fin 3 → ℝ)) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ t : ℝ, ∀ w ∈ W, phi t w ≠ 0 := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (W.biUnion fun w => (P w).roots.toFinset)
  refine ⟨t, fun w hw h => ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨w, hw, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (P_ne_zero w (hW w hw)), Polynomial.IsRoot,
    P_eval, ← phi_apply]
  exact h

end OMA.Erdos101ChartAux

open OMA.Erdos101ChartAux in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H1 := by
  classical
  intro V hV hp
  obtain ⟨s, hs⟩ := exists_avoid V hV
  set g := phi s with hg
  let W : Finset (Fin 3 → ℝ) :=
    ((V ×ˢ V).filter (fun q => q.1 ≠ q.2)).image (fun q => g q.2 • q.1 - g q.1 • q.2)
  have hW : ∀ w ∈ W, w ≠ 0 := by
    intro w hw h0
    simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hw
    obtain ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, rfl⟩ := hw
    apply hp u hu v hv huv (g u / g v)
    have hgv : g v ≠ 0 := hs v hv
    have h1 : g v • u = g u • v := sub_eq_zero.mp h0
    calc u = (g v)⁻¹ • (g v • u) := by rw [smul_smul, inv_mul_cancel₀ hgv, one_smul]
      _ = (g v)⁻¹ • (g u • v) := by rw [h1]
      _ = (g u / g v) • v := by rw [smul_smul, div_eq_inv_mul]
  obtain ⟨t, ht⟩ := exists_avoid W hW
  refine ⟨phi t, g, hs, ?_⟩
  intro u hu v hv huv
  by_contra hne
  have hgu : g u ≠ 0 := hs u hu
  have hgv : g v ≠ 0 := hs v hv
  have hmem : g v • u - g u • v ∈ W := by
    simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨(u, v), ⟨⟨hu, hv⟩, hne⟩, rfl⟩
  apply ht _ hmem
  simp only [map_sub, map_smul, smul_eq_mul]
  have := huv
  simp only at this
  rw [div_eq_div_iff hgu hgv] at this
  linarith
