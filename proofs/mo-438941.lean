import OMAStatements.S_mo_438941

open Metric Set Module
open scoped Manifold ContDiff RealInnerProductSpace EuclideanSpace

namespace SphereAux

open OMA.S_mo_438941 EuclideanGeometry

noncomputable def counter (x : S2) : ℝ :=
  ∑ i : Fin 3, ((x : Ambient) i + (i.val : ℝ) * ((x : Ambient) i) ^ 2)

lemma counter_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ counter := by
  let f (v : Ambient) := ∑ i : Fin 3, (v i + (i.val : ℝ) * (v i) ^ 2)
  have hf : ContDiff ℝ ∞ f := by
    apply ContDiff.sum
    intro i _
    have hp : ContDiff ℝ ∞ (fun v : Ambient => v i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact hp.add (contDiff_const.mul (hp.pow 2))
  exact hf.contMDiff.comp contMDiff_coe_sphere

noncomputable def diagonal (n : Ambient) : Ambient :=
  WithLp.toLp 2 (fun i : Fin 3 => (i.val : ℝ) * n i)

lemma derivative_counter (x n : S2) (h : ⟪(n : Ambient), (x : Ambient)⟫ = 0) :
    normalDerivative counter x n h =
      (∑ i : Fin 3, (n : Ambient) i) + 2 * ⟪diagonal n, (x : Ambient)⟫ := by
  let f (i : Fin 3) (t : ℝ) := (normalCurve x n h t : Ambient) i
  have hf (i : Fin 3) : HasDerivAt (f i) ((n : Ambient) i) 0 := by
    change HasDerivAt (fun t => Real.cos t * (x : Ambient) i + Real.sin t * (n : Ambient) i) _ _
    simpa using ((Real.hasDerivAt_cos 0).mul_const ((x : Ambient) i)).fun_add
      ((Real.hasDerivAt_sin 0).mul_const ((n : Ambient) i))
  have hval (i : Fin 3) : f i 0 = (x : Ambient) i := by
    change Real.cos 0 * (x : Ambient) i + Real.sin 0 * (n : Ambient) i = _
    simp
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ =>
    (hf i).fun_add (((hf i).fun_pow 2).const_mul (i.val : ℝ))
  have hder := hd.deriv
  simp only [hval] at hder
  unfold normalDerivative counter
  change deriv (fun t => ∑ i : Fin 3, (f i t + (i.val : ℝ) * (f i t) ^ 2)) 0 = _
  rw [hder, Finset.sum_add_distrib, PiLp.inner_apply, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (i.val : ℝ) * (2 * ((x : Ambient) i) ^ 1 * (n : Ambient) i) =
    2 * ((x : Ambient) i * ((i.val : ℝ) * (n : Ambient) i))
  ring

lemma normal_independent (n x : S2) (hx : ⟪(n : Ambient), (x : Ambient)⟫ = 0)
    (hzero : normalDerivative counter x n hx = 0) :
    LinearIndependent ℝ ![(n : Ambient), diagonal n] := by
  have hnorm : ‖(n : Ambient)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using n.property
  have hn : (n : Ambient) ≠ 0 := by
    intro h
    simp [h] at hnorm
  apply (LinearIndependent.pair_iff' hn).mpr
  intro c hc
  have hcoef (i : Fin 3) (hi : (n : Ambient) i ≠ 0) : c = (i.val : ℝ) := by
    apply mul_right_cancel₀ hi
    exact congrArg (fun v : Ambient => v i) hc
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (n : Ambient) i ≠ 0 := by
    by_contra! hall
    apply hn
    ext j
    exact hall j
  have hother (j : Fin 3) (hj : j ≠ i) : (n : Ambient) j = 0 := by
    by_contra hjn
    apply hj
    apply Fin.ext
    exact_mod_cast (hcoef j hjn).symm.trans (hcoef i hi)
  have hsum : (∑ j : Fin 3, (n : Ambient) j) = (n : Ambient) i :=
    Finset.sum_eq_single i (fun j _ hj => hother j hj) (by simp)
  apply hi
  rw [derivative_counter, ← hc, real_inner_smul_left, hx, hsum] at hzero
  simpa using hzero

lemma at_most_two (n x₁ x₂ x₃ : S2) (hne : x₁ ≠ x₂)
    (h₁ : ⟪(n : Ambient), (x₁ : Ambient)⟫ = 0)
    (h₂ : ⟪(n : Ambient), (x₂ : Ambient)⟫ = 0)
    (h₃ : ⟪(n : Ambient), (x₃ : Ambient)⟫ = 0)
    (hz₁ : normalDerivative counter x₁ n h₁ = 0)
    (hz₂ : normalDerivative counter x₂ n h₂ = 0)
    (hz₃ : normalDerivative counter x₃ n h₃ = 0) :
    x₃ = x₁ ∨ x₃ = x₂ := by
  let w := diagonal n
  let K := Submodule.span ℝ ({(n : Ambient), w} : Set Ambient)
  have hK : finrank ℝ K = 2 := by
    rw [show K = Submodule.span ℝ (Set.range ![(n : Ambient), w]) by
      rw [Matrix.range_cons_cons_empty], finrank_span_eq_card (normal_independent n x₁ h₁ hz₁)]
    decide
  have hdim := K.finrank_add_finrank_orthogonal
  rw [hK, finrank_euclideanSpace_fin] at hdim
  have hdim' : finrank ℝ Kᗮ = 1 := by omega
  have hmem (x : S2) (hx : ⟪(n : Ambient), (x : Ambient)⟫ = 0)
      (hz : normalDerivative counter x n hx = 0) : (x : Ambient) - (x₁ : Ambient) ∈ Kᗮ := by
    have hn : ⟪(n : Ambient), (x : Ambient) - (x₁ : Ambient)⟫ = 0 := by
      rw [inner_sub_right, hx, h₁, sub_zero]
    have hw : ⟪w, (x : Ambient) - (x₁ : Ambient)⟫ = 0 := by
      rw [derivative_counter] at hz hz₁
      rw [inner_sub_right]
      dsimp [w]
      linarith
    rw [show K = (ℝ ∙ (n : Ambient)) ⊔ (ℝ ∙ w) by rw [← Submodule.span_union, singleton_union]]
    rw [← Submodule.inf_orthogonal, Submodule.mem_inf,
      Submodule.mem_orthogonal_singleton_iff_inner_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ⟨hn, hw⟩
  let v : Kᗮ := ⟨(x₂ : Ambient) - (x₁ : Ambient), hmem x₂ h₂ hz₂⟩
  have hv : v ≠ 0 := by
    intro he
    apply hne
    apply Subtype.ext
    exact (sub_eq_zero.mp (congrArg Subtype.val he)).symm
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim'
    ⟨(x₃ : Ambient) - (x₁ : Ambient), hmem x₃ h₃ hz₃⟩
  let s : EuclideanGeometry.Sphere Ambient := ⟨0, 1⟩
  have hs (p : S2) : (p : Ambient) ∈ s := p.property
  have hl : (x₃ : Ambient) ∈ AffineSubspace.mk' (x₁ : Ambient) (ℝ ∙ (v : Ambient)) := by
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    exact ⟨c, congrArg Subtype.val hc⟩
  have hl₂ : (x₂ : Ambient) ∈ AffineSubspace.mk' (x₁ : Ambient) (ℝ ∙ (v : Ambient)) := by
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    exact ⟨1, one_smul _ _⟩
  have htwo := (s.eq_or_eq_secondInter_of_mem_mk'_span_singleton_iff_mem (hs x₁) hl₂).mpr (hs x₂)
  have hsec : (x₂ : Ambient) = s.secondInter (x₁ : Ambient) (v : Ambient) :=
    htwo.resolve_left fun he => hne (Subtype.ext he.symm)
  rcases (s.eq_or_eq_secondInter_of_mem_mk'_span_singleton_iff_mem (hs x₁) hl).mpr (hs x₃) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (h.trans hsec.symm))

end SphereAux

open OMA.S_mo_438941 SphereAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438941.main) := by
  intro h
  obtain ⟨n, x₁, x₂, x₃, hne₁₂, hne₁₃, hne₂₃, h₁, h₂, h₃, hz₁, hz₂, hz₃⟩ :=
    h counter counter_smooth
  rcases at_most_two n x₁ x₂ x₃ hne₁₂ h₁ h₂ h₃ hz₁ hz₂ hz₃ with he | he
  · exact hne₁₃ he.symm
  · exact hne₂₃ he.symm
