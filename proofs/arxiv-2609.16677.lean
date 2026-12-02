import OMAStatements.S_arxiv_2609_16677
import Mathlib

namespace OMA.W290B

theorem rpow_rw {y m : ℝ} (hy : 0 < y) : y ^ (1 - m - 1) = (y ^ m)⁻¹ := by
  rw [show 1 - m - 1 = -m by ring, Real.rpow_neg hy.le]

theorem div_formula (m : ℝ) (Φ : ℝ → ℝ → ℝ) (x y : ℝ) (hy : 0 < y) :
    OMA.S_arxiv_2609_16677.weightedDivergence m Φ x y
      = (deriv (fun u => Φ u y) x - (1 - m) * x) / y ^ m := by
  unfold OMA.S_arxiv_2609_16677.weightedDivergence
  rw [deriv_div_const]
  have hpos : 0 < y ^ m := Real.rpow_pos_of_pos hy m
  have hd : HasDerivAt (fun v : ℝ => -x * v ^ (1 - m)) (-x * ((1 - m) * y ^ (1 - m - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (-x)
  have heq : (fun v : ℝ => -x * v / v ^ m) =ᶠ[nhds y] (fun v : ℝ => -x * v ^ (1 - m)) := by
    filter_upwards [Ioi_mem_nhds hy] with v hv
    have hv' : (0 : ℝ) < v := hv
    rw [Real.rpow_sub hv', Real.rpow_one]
    ring
  rw [heq.deriv_eq, hd.deriv, rpow_rw hy]
  field_simp
  ring

end OMA.W290B

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_16677.main := by
  intro m Φ hdiff
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    refine ⟨fun y => Φ 0 y, ?_⟩
    intro x y hy
    have hd : ∀ u, deriv (fun u => Φ u y) u = (1 - m) * u := by
      intro u
      have := h u y hy
      rw [OMA.W290B.div_formula m Φ u y hy] at this
      have hpos : 0 < y ^ m := Real.rpow_pos_of_pos hy m
      rw [div_eq_zero_iff] at this
      rcases this with h1 | h1
      · linarith
      · linarith
    have hg : Differentiable ℝ (fun u => Φ u y - (1 - m) / 2 * u ^ 2) :=
      (hdiff y hy).sub (by fun_prop)
    have hg' : ∀ u, deriv (fun u => Φ u y - (1 - m) / 2 * u ^ 2) u = 0 := by
      intro u
      have h2 : HasDerivAt (fun u : ℝ => (1 - m) / 2 * u ^ 2) ((1 - m) / 2 * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul ((1 - m) / 2)
      have h3 := ((hdiff y hy) u).hasDerivAt.sub h2
      rw [show (fun u => Φ u y - (1 - m) / 2 * u ^ 2) =
        (fun x => Φ x y) - (fun u => (1 - m) / 2 * u ^ 2) from rfl, h3.deriv, hd u]; ring
    have := is_const_of_deriv_eq_zero hg hg' x 0
    simp at this
    linarith
  · rintro ⟨ψ, hψ⟩ x y hy
    rw [OMA.W290B.div_formula m Φ x y hy]
    have hfun : (fun u => Φ u y) = fun u => (1 - m) / 2 * u ^ 2 + ψ y := by
      funext u; exact hψ u y hy
    rw [hfun]
    have h2 : HasDerivAt (fun u : ℝ => (1 - m) / 2 * u ^ 2 + ψ y) ((1 - m) / 2 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul ((1 - m) / 2)).add_const (ψ y)
    rw [h2.deriv]; ring
  · intro ψ hψ x y hy
    dsimp only
    have hpos : 0 < y ^ m := Real.rpow_pos_of_pos hy m
    constructor
    · have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2 * y ^ (1 - m)) ((2 * x) / 2 * y ^ (1 - m)) x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).mul_const (y ^ (1 - m))
      have h3 := h2.add_const (∫ s in (1 : ℝ)..y, ψ s * s ^ (-m))
      refine h3.congr_deriv ?_
      rw [Real.rpow_sub hy, Real.rpow_one]
      ring
    · have hc : ContinuousOn (fun s : ℝ => ψ s * s ^ (-m)) (Set.Ioi 0) := by
        refine hψ.mul ?_
        intro s hs
        exact (Real.continuousAt_rpow_const s (-m) (Or.inl (ne_of_gt hs))).continuousWithinAt
      have hsub : Set.uIcc (1 : ℝ) y ⊆ Set.Ioi 0 := by
        intro s hs
        rcases Set.mem_uIcc.mp hs with h | h
        · exact lt_of_lt_of_le one_pos h.1
        · exact lt_of_lt_of_le hy h.1
      have hint : IntervalIntegrable (fun s : ℝ => ψ s * s ^ (-m)) MeasureTheory.volume 1 y :=
        (hc.mono hsub).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => ψ s * s ^ (-m)) (nhds y) :=
        hc.stronglyMeasurableAtFilter isOpen_Ioi y hy
      have hca : ContinuousAt (fun s : ℝ => ψ s * s ^ (-m)) y :=
        hc.continuousAt (Ioi_mem_nhds hy)
      have hF := intervalIntegral.integral_hasDerivAt_right hint hmeas hca
      have h2 : HasDerivAt (fun v : ℝ => x ^ 2 / 2 * v ^ (1 - m))
          (x ^ 2 / 2 * ((1 - m) * y ^ (1 - m - 1))) y :=
        (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (x ^ 2 / 2)
      have h3 := h2.add hF
      refine h3.congr_deriv ?_
      rw [OMA.W290B.rpow_rw hy, Real.rpow_neg hy.le]
      field_simp
