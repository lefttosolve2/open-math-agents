import OMAStatements.S_mo_436091

open Finset Polynomial

namespace OMA.X_mo_436091

private theorem iteratedDeriv_eval (k : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv k p.eval = (Polynomial.derivative^[k] p).eval := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext (fun t => Polynomial.deriv (x := t) _)

private theorem contDiff_eval (p : Polynomial ℝ) : ContDiff ℝ ⊤ p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    have ha : ContDiff ℝ ⊤ (fun _ : ℝ => a) := contDiff_const
    have hn : ContDiff ℝ ⊤ (fun x : ℝ => x ^ n) := contDiff_id.pow n
    simpa only [Polynomial.eval_monomial] using ha.mul hn

end OMA.X_mo_436091

open OMA.X_mo_436091

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by
  classical
  intro n k hn hk x K _ _ hK _
  rintro ⟨bound, hC⟩
  let E := EuclideanSpace ℝ (Fin n)
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, hk⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    change (0 : ℕ) = 1 at this
    omega
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    change (0 : ℕ) = 1 at this
    omega
  let L₀ : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let L₁ : E →L[ℝ] ℝ := EuclideanSpace.proj j
  let d := x a - x b
  obtain ⟨L, e, hLd, hLe⟩ : ∃ (L : E →L[ℝ] ℝ) (e : E), L d = 0 ∧ L e ≠ 0 := by
    by_cases hz : L₁ d = 0
    · refine ⟨L₁, PiLp.single 2 j 1, hz, ?_⟩
      change (PiLp.single 2 j (1 : ℝ) : E) j ≠ 0
      simp
    · refine ⟨(L₁ d) • L₀ - (L₀ d) • L₁, PiLp.single 2 i 1, ?_, ?_⟩
      · change L₁ d * L₀ d - L₀ d * L₁ d = 0
        ring
      · change L₁ d * (PiLp.single 2 i (1 : ℝ) : E) i -
          L₀ d * (PiLp.single 2 i (1 : ℝ) : E) j ≠ 0
        simpa [hij.symm] using hz
  have hLab : L (x a) = L (x b) := by
    simpa only [d, map_sub, sub_eq_zero] using hLd
  let s := (univ.erase b).image (fun i => L (x i))
  have hroot (u : Fin k) : L (x u) ∈ s := by
    by_cases hu : u = b
    · rw [hu, ← hLab]
      exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, mem_univ _⟩, rfl⟩
    · exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hu, mem_univ _⟩, rfl⟩
  let p : Polynomial ℝ := ∏ r ∈ s, (X - Polynomial.C r)
  have hpdeg : p.natDegree < k := by
    have hdeg : p.natDegree ≤ s.card := by
      simpa [p, natDegree_X_sub_C] using
        (Polynomial.natDegree_prod_le s (fun r => X - Polynomial.C r))
    have hcard : s.card ≤ k - 1 := by
      have h := card_image_le (s := (univ : Finset (Fin k)).erase b) (f := fun i => L (x i))
      simpa [s, card_erase_of_mem (mem_univ b)] using h
    omega
  let g : E → ℝ := p.eval ∘ L
  have hp : ContDiff ℝ ⊤ p.eval := contDiff_eval p
  have hg : ContDiff ℝ ⊤ g := hp.comp_continuousLinearMap
  have hgval (v : E) : g v = ∏ r ∈ s, (L v - r) := by
    simp [g, p, Polynomial.eval_prod]
  have hgv (u : Fin k) : g (x u) = 0 := by
    rw [hgval]
    exact prod_eq_zero (hroot u) (sub_self _)
  have hgzero (v : E) : iteratedFDeriv ℝ k g v = 0 := by
    change iteratedFDeriv ℝ k (p.eval ∘ L) v = 0
    rw [L.iteratedFDeriv_comp_right hp v (by simp)]
    have hz : iteratedFDeriv ℝ k p.eval (L v) = 0 := by
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eval,
        Polynomial.iterate_derivative_eq_zero hpdeg]
      simp
    rw [hz]
    ext w
    rfl
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let δ := ε / (‖e‖ + 1)
  have hden : 0 < ‖e‖ + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  let forbidden := s.image (fun r => (r - L x₀) / L e)
  obtain ⟨t, ht, ht'⟩ := (Set.Ioo_infinite (neg_lt_self hδ)).exists_notMem_finset forbidden
  let y := x₀ + t • e
  have hy : y ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x₀ + t • e - x₀‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖e‖ ≤ |t| * (‖e‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < δ * (‖e‖ + 1) := mul_lt_mul_of_pos_right (abs_lt.mpr ht) hden
      _ = ε := div_mul_cancel₀ _ hden.ne'))
  have hyr : L y ∉ s := by
    intro hr
    apply ht'
    refine mem_image.mpr ⟨L y, hr, ?_⟩
    change (L (x₀ + t • e) - L x₀) / L e = t
    rw [map_add, map_smul, add_sub_cancel_left, smul_eq_mul, mul_div_cancel_right₀ _ hLe]
  have hgy : g y ≠ 0 := by
    rw [hgval]
    exact prod_ne_zero_iff.mpr (fun r hr => sub_ne_zero.mpr (fun h => hyr (h.symm ▸ hr)))
  have h := hC g (hg.of_le le_top) hgv 0 (fun z _ => by rw [hgzero, norm_zero]) y hy
  have h' : |g y| ≤ 0 := by simpa only [mul_zero] using h
  exact hgy (abs_eq_zero.mp (le_antisymm h' (abs_nonneg _)))
