import OMAStatements.S_mo_222571
import Mathlib

namespace OMA.S_mo_222571.Proof

open Matrix UpperHalfPlane ModularGroup
open scoped unitInterval Topology Pointwise

private abbrev SL2Z := SpecialLinearGroup (Fin 2) ℤ
private abbrev H2Quot := MulAction.orbitRel.Quotient SL2Z ℍ

private instance instContinuousConstSMulSL2Z : ContinuousConstSMul SL2Z ℍ where
  continuous_const_smul g :=
    continuous_const_smul (SpecialLinearGroup.mapGL ℝ g)

/-! ### Part 1: Equivariant homeomorphism `H3 ≃ₜ ℍ × ℝ` and quotient homeomorphism -/

private noncomputable def h3ToH2ProdR (p : H3) : ℍ × ℝ :=
  (UpperHalfPlane.mk ⟨p.1.1.re, Real.sqrt (p.1.1.im ^ 2 + p.1.2 ^ 2)⟩
    (Real.sqrt_pos.mpr (by positivity [p.2])),
   p.1.1.im / p.1.2)

private noncomputable def h2ProdRToH3 (q : ℍ × ℝ) : H3 :=
  let r : ℝ := q.1.im
  let u : ℝ := q.2
  let s : ℝ := Real.sqrt (1 + u ^ 2)
  ⟨(⟨q.1.re, r * u / s⟩, r / s),
    div_pos q.1.im_pos (Real.sqrt_pos.mpr (by positivity))⟩

private noncomputable def h3Homeo : H3 ≃ₜ ℍ × ℝ where
  toFun := h3ToH2ProdR
  invFun := h2ProdRToH3
  left_inv p := by
    apply Subtype.ext
    have ht : 0 < p.1.2 := p.2
    have hsq : Real.sqrt (1 + (p.1.1.im / p.1.2) ^ 2) =
        Real.sqrt (p.1.1.im ^ 2 + p.1.2 ^ 2) / p.1.2 := by
      have h1 : 1 + (p.1.1.im / p.1.2) ^ 2 = (p.1.1.im ^ 2 + p.1.2 ^ 2) / p.1.2 ^ 2 := by
        field_simp [ht.ne']
        ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
    have hr : 0 < Real.sqrt (p.1.1.im ^ 2 + p.1.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    apply Prod.ext
    · apply Complex.ext
      · rfl
      · change Real.sqrt (p.1.1.im ^ 2 + p.1.2 ^ 2) * (p.1.1.im / p.1.2) /
            Real.sqrt (1 + (p.1.1.im / p.1.2) ^ 2) = p.1.1.im
        rw [hsq]
        field_simp [ht.ne', hr.ne']
    · change Real.sqrt (p.1.1.im ^ 2 + p.1.2 ^ 2) /
          Real.sqrt (1 + (p.1.1.im / p.1.2) ^ 2) = p.1.2
      rw [hsq]
      field_simp [ht.ne', hr.ne']
  right_inv q := by
    have hs : 0 < Real.sqrt (1 + q.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (1 + q.2 ^ 2) ^ 2 = 1 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
    apply Prod.ext
    · apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      · change Real.sqrt ((q.1.im * q.2 / Real.sqrt (1 + q.2 ^ 2)) ^ 2 +
            (q.1.im / Real.sqrt (1 + q.2 ^ 2)) ^ 2) = q.1.im
        have h1 : (q.1.im * q.2 / Real.sqrt (1 + q.2 ^ 2)) ^ 2 +
            (q.1.im / Real.sqrt (1 + q.2 ^ 2)) ^ 2 = q.1.im ^ 2 := by
          have hs2 : 1 + q.2 ^ 2 ≠ 0 := by positivity
          rw [div_pow, div_pow, hsq]
          field_simp [hs2]
          ring
        rw [h1, Real.sqrt_sq q.1.im_pos.le]
    · change (q.1.im * q.2 / Real.sqrt (1 + q.2 ^ 2)) /
          (q.1.im / Real.sqrt (1 + q.2 ^ 2)) = q.2
      field_simp [q.1.im_pos.ne', hs.ne']
  continuous_toFun := by
    apply Continuous.prodMk
    · apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      have hre : Continuous fun p : H3 => p.1.1.re :=
        Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
      have him : Continuous fun p : H3 => Real.sqrt (p.1.1.im ^ 2 + p.1.2 ^ 2) := by
        have h1 : Continuous fun p : H3 => p.1.1.im :=
          Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
        have h2 : Continuous fun p : H3 => p.1.2 := continuous_snd.comp continuous_subtype_val
        exact Real.continuous_sqrt.comp ((h1.pow 2).add (h2.pow 2))
      exact ((Complex.continuous_ofReal.comp hre).add
        ((Complex.continuous_ofReal.comp him).mul
          (continuous_const : Continuous fun _ : H3 => Complex.I))).congr (fun p => by
          apply Complex.ext <;> simp)
    · have h1 : Continuous fun p : H3 => p.1.1.im :=
        Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
      have h2 : Continuous fun p : H3 => p.1.2 := continuous_snd.comp continuous_subtype_val
      exact h1.div h2 (fun p => p.2.ne')
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hre : Continuous fun q : ℍ × ℝ => q.1.re :=
      UpperHalfPlane.continuous_re.comp continuous_fst
    have him : Continuous fun q : ℍ × ℝ => q.1.im :=
      UpperHalfPlane.continuous_im.comp continuous_fst
    have hs : Continuous fun q : ℍ × ℝ => Real.sqrt (1 + q.2 ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.pow 2))
    have hsne : ∀ q : ℍ × ℝ, Real.sqrt (1 + q.2 ^ 2) ≠ 0 :=
      fun q => (Real.sqrt_pos.mpr (by positivity)).ne'
    apply Continuous.prodMk
    · exact ((Complex.continuous_ofReal.comp hre).add
        ((Complex.continuous_ofReal.comp ((him.mul continuous_snd).div hs hsne)).mul
          (continuous_const : Continuous fun _ : ℍ × ℝ => Complex.I))).congr (fun q => by
          apply Complex.ext <;> simp)
    · exact him.div hs hsne

private lemma sl2z_denom_eq (g : SL2Z) (w : ℍ) :
    UpperHalfPlane.denom g w =
      (((g.1 1 0 : ℤ) : ℝ) : ℂ) * (w : ℂ) + (((g.1 1 1 : ℤ) : ℝ) : ℂ) := by
  simp [UpperHalfPlane.denom, SpecialLinearGroup.toGL]

private lemma h3Homeo_smul (g : SL2Z) (p : H3) :
    h3Homeo ((QuotientGroup.mk g : PSL2Z) • p) = (g • (h3Homeo p).1, (h3Homeo p).2) := by
  set a : ℝ := ((g.1 0 0 : ℤ) : ℝ)
  set b : ℝ := ((g.1 0 1 : ℤ) : ℝ)
  set c : ℝ := ((g.1 1 0 : ℤ) : ℝ)
  set d : ℝ := ((g.1 1 1 : ℤ) : ℝ)
  have hdet : a * d - b * c = 1 := by
    have h1 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have := g.2
      rw [Matrix.det_fin_two] at this
      exact this
    simpa [a, b, c, d] using congrArg (Int.cast (R := ℝ)) h1
  set x : ℝ := p.1.1.re
  set y : ℝ := p.1.1.im
  set t : ℝ := p.1.2
  set r : ℝ := Real.sqrt (y ^ 2 + t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity [p.2])
  have hr_sq : r ^ 2 = y ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  set D : ℝ := (c * x + d) ^ 2 + c ^ 2 * r ^ 2
  have hD_eq : Complex.normSq ((c : ℂ) * p.1.1 + (d : ℂ)) +
      Complex.normSq (c : ℂ) * t ^ 2 = D := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, D, hr_sq, x, y, t]
    ring
  have hD_pos : 0 < D := by
    rw [← hD_eq]
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by
        intro hd0; rw [hc, hd0] at hdet; norm_num at hdet
      have : 0 < Complex.normSq (d : ℂ) := Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr hd)
      have h2 : 0 ≤ Complex.normSq (c : ℂ) * t ^ 2 :=
        mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
      simpa [hc] using add_pos_of_pos_of_nonneg this h2
    · have h1 : 0 ≤ Complex.normSq ((c : ℂ) * p.1.1 + (d : ℂ)) := Complex.normSq_nonneg _
      have h2 : 0 < Complex.normSq (c : ℂ) * t ^ 2 :=
        mul_pos (Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr hc)) (sq_pos_of_pos p.2)
      linarith
  have hmap : ∀ i j, (SpecialLinearGroup.map (Int.castRingHom ℂ) g).1 i j =
      (((g.1 i j : ℤ) : ℝ) : ℂ) := fun i j => by
    change ((g.1 i j : ℤ) : ℂ) = (((g.1 i j : ℤ) : ℝ) : ℂ)
    simp
  have hact_re : ((QuotientGroup.mk g : PSL2Z) • p).1.1.re =
      ((a * x + b) * (c * x + d) + a * c * r ^ 2) / D := by
    change (sl2CAct (SpecialLinearGroup.map (Int.castRingHom ℂ) g) p).1.1.re = _
    dsimp only [sl2CAct]
    rw [hmap 0 0, hmap 0 1, hmap 1 0, hmap 1 1]
    change ((((a : ℂ) * p.1.1 + (b : ℂ)) * starRingEnd ℂ ((c : ℂ) * p.1.1 + (d : ℂ)) +
      (a : ℂ) * starRingEnd ℂ (c : ℂ) * (t ^ 2 : ℝ)) /
      ((Complex.normSq ((c : ℂ) * p.1.1 + (d : ℂ)) + Complex.normSq (c : ℂ) * t ^ 2 : ℝ) : ℂ)).re = _
    rw [hD_eq]
    simp only [Complex.div_ofReal_re, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    rw [hr_sq]
    dsimp only [x, y, t]
    ring
  have hact_im : ((QuotientGroup.mk g : PSL2Z) • p).1.1.im = y / D := by
    change (sl2CAct (SpecialLinearGroup.map (Int.castRingHom ℂ) g) p).1.1.im = _
    dsimp only [sl2CAct]
    rw [hmap 0 0, hmap 0 1, hmap 1 0, hmap 1 1]
    change ((((a : ℂ) * p.1.1 + (b : ℂ)) * starRingEnd ℂ ((c : ℂ) * p.1.1 + (d : ℂ)) +
      (a : ℂ) * starRingEnd ℂ (c : ℂ) * (t ^ 2 : ℝ)) /
      ((Complex.normSq ((c : ℂ) * p.1.1 + (d : ℂ)) + Complex.normSq (c : ℂ) * t ^ 2 : ℝ) : ℂ)).im = _
    rw [hD_eq]
    simp only [Complex.div_ofReal_im, Complex.add_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re]
    congr 1
    dsimp only [x, y, t]
    linear_combination p.1.1.im * hdet
  have hact_t : ((QuotientGroup.mk g : PSL2Z) • p).1.2 = t / D := by
    change (sl2CAct (SpecialLinearGroup.map (Int.castRingHom ℂ) g) p).1.2 = _
    dsimp only [sl2CAct]
    rw [hmap 1 0, hmap 1 1]
    change t / (Complex.normSq ((c : ℂ) * p.1.1 + (d : ℂ)) + Complex.normSq (c : ℂ) * t ^ 2) = t / D
    rw [hD_eq]
  have hw_re : ((h3Homeo p).1 : ℂ).re = x := rfl
  have hw_im : ((h3Homeo p).1 : ℂ).im = r := rfl
  have hw_denom : Complex.normSq ((c : ℂ) * ((h3Homeo p).1 : ℂ) + (d : ℂ)) = D := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hw_re, hw_im, D]
    ring
  have halg : ∀ n : ℤ, ((algebraMap ℤ ℝ n : ℝ) : ℂ) = ((n : ℝ) : ℂ) := fun n => by simp
  apply Prod.ext
  · apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [halg]
    apply Complex.ext
    · change ((QuotientGroup.mk g : PSL2Z) • p).1.1.re =
        (((a : ℂ) * ((h3Homeo p).1 : ℂ) + (b : ℂ)) / ((c : ℂ) * ((h3Homeo p).1 : ℂ) + (d : ℂ))).re
      rw [hact_re, Complex.div_re, hw_denom]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, hw_re, hw_im]
      field_simp [hD_pos.ne']
      ring
    · change Real.sqrt (((QuotientGroup.mk g : PSL2Z) • p).1.1.im ^ 2 +
          ((QuotientGroup.mk g : PSL2Z) • p).1.2 ^ 2) =
        (((a : ℂ) * ((h3Homeo p).1 : ℂ) + (b : ℂ)) / ((c : ℂ) * ((h3Homeo p).1 : ℂ) + (d : ℂ))).im
      rw [hact_im, hact_t, Complex.div_im, hw_denom]
      have hsq : (y / D) ^ 2 + (t / D) ^ 2 = (r / D) ^ 2 := by
        rw [div_pow, div_pow, div_pow, hr_sq]
        ring
      rw [hsq, Real.sqrt_sq (div_nonneg hr_pos.le hD_pos.le)]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, hw_re, hw_im]
      field_simp [hD_pos.ne']
      linear_combination -r * hdet
  · change ((QuotientGroup.mk g : PSL2Z) • p).1.1.im /
        ((QuotientGroup.mk g : PSL2Z) • p).1.2 = y / t
    rw [hact_im, hact_t]
    field_simp [hD_pos.ne', p.2.ne']

private lemma isOpenMap_orbitQuotient {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsOpenMap (Quotient.mk (MulAction.orbitRel G X)) := by
  let _ : Setoid X := MulAction.orbitRel G X
  intro U hU
  rw [isOpen_coinduced]
  have hpre : (Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
      (Quotient.mk (MulAction.orbitRel G X) '' U) =
      ⋃ g : G, (g • ·) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨g, hg⟩ := Quotient.exact hxy
      change g • x = y at hg
      exact ⟨g, by rwa [hg]⟩
    · rintro ⟨g, hg⟩
      exact ⟨g • x, hg, Quotient.sound (⟨g, rfl⟩ : MulAction.orbitRel G X (g • x) x)⟩
  change IsOpen ((Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
      (Quotient.mk (MulAction.orbitRel G X) '' U))
  rw [hpre]
  exact isOpen_iUnion fun g => hU.preimage (continuous_const_smul g)

private noncomputable def h3QuotHomeo : H3Quotient ≃ₜ H2Quot × ℝ := by
  let f : H3 → H2Quot × ℝ := fun p => (Quotient.mk _ (h3Homeo p).1, (h3Homeo p).2)
  have hf_cont : Continuous f :=
    (continuous_quotient_mk'.comp (continuous_fst.comp h3Homeo.continuous)).prodMk
      (continuous_snd.comp h3Homeo.continuous)
  have hf_open : IsOpenMap f := by
    have hprod : IsOpenMap (Prod.map (Quotient.mk (MulAction.orbitRel SL2Z ℍ)) (id : ℝ → ℝ)) :=
      isOpenMap_orbitQuotient.prodMap IsOpenMap.id
    exact hprod.comp h3Homeo.isOpenMap
  have hf_resp : ∀ p₁ p₂ : H3, MulAction.orbitRel PSL2Z H3 p₁ p₂ → f p₁ = f p₂ := by
    intro p₁ p₂ hrel
    rcases hrel with ⟨q, rfl⟩
    refine Quotient.inductionOn' q (fun g => ?_)
    have hsm := h3Homeo_smul g p₂
    simp only [f, hsm]
    exact Prod.ext (Quotient.sound ⟨g, rfl⟩) rfl
  let F : H3Quotient → H2Quot × ℝ := Quotient.lift f hf_resp
  have hF_cont : Continuous F := hf_cont.quotient_lift hf_resp
  have hF_bij : Function.Bijective F := by
    constructor
    · intro x₁ x₂
      refine Quotient.inductionOn₂' x₁ x₂ (fun p₁ p₂ h => ?_)
      change (Quotient.mk (MulAction.orbitRel SL2Z ℍ) (h3Homeo p₁).1, (h3Homeo p₁).2) =
        (Quotient.mk (MulAction.orbitRel SL2Z ℍ) (h3Homeo p₂).1, (h3Homeo p₂).2) at h
      have h1 := congrArg (Prod.fst : H2Quot × ℝ → H2Quot) h
      have h2 : (h3Homeo p₁).2 = (h3Homeo p₂).2 := congrArg (Prod.snd : H2Quot × ℝ → ℝ) h
      obtain ⟨g, hg⟩ := Quotient.exact h1
      change g • (h3Homeo p₂).1 = (h3Homeo p₁).1 at hg
      apply Quotient.sound
      refine ⟨QuotientGroup.mk g, ?_⟩
      change (QuotientGroup.mk g : PSL2Z) • p₂ = p₁
      apply h3Homeo.injective
      rw [h3Homeo_smul]
      exact Prod.ext hg h2.symm
    · rintro ⟨q, u⟩
      refine Quotient.inductionOn' q (fun w => ?_)
      refine ⟨Quotient.mk _ (h3Homeo.symm (w, u)), ?_⟩
      simp [F, f]
  have hF_open : IsOpenMap F := by
    intro U hU
    have h1 : F '' U = f '' (Quotient.mk (MulAction.orbitRel PSL2Z H3) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine Quotient.inductionOn' x (fun p hp => ⟨p, hp, rfl⟩) hx
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Quotient.mk _ p, hp, rfl⟩
    rw [h1]
    exact hf_open _ (hU.preimage continuous_quotient_mk')
  let e : H3Quotient ≃ H2Quot × ℝ := Equiv.ofBijective F hF_bij
  refine { toEquiv := e, continuous_toFun := hF_cont, continuous_invFun := ?_ }
  rw [continuous_def]
  intro U hU
  have heq : e.invFun ⁻¹' U = F '' U := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ U
      rwa [e.symm_apply_apply]
  rw [heq]
  exact hF_open U hU

/-! ### Part 2: `fd → ℍ / SL(2, ℤ)` is a quotient map -/

private lemma finite_smul_fd_inter_compact {K : Set ℍ} (hK : IsCompact K) :
    Set.Finite { g : SL2Z | (g • ModularGroup.fd ∩ K).Nonempty } := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  obtain ⟨z₀, _, hδ⟩ := hK.exists_isMinOn hKne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨z₁, _, hM⟩ := hK.exists_isMaxOn hKne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨z₂, _, hR⟩ := hK.exists_isMaxOn hKne
    (continuous_abs.comp UpperHalfPlane.continuous_re).continuousOn
  set δ : ℝ := z₀.im
  set M : ℝ := z₁.im
  set R : ℝ := |z₂.re|
  have hδ_pos : 0 < δ := z₀.im_pos
  have hM_pos : 0 < M := z₁.im_pos
  have hR_nn : 0 ≤ R := abs_nonneg _
  set Bw : ℝ := max M (M / δ ^ 2)
  have hBw_nn : 0 ≤ Bw := le_trans hM_pos.le (le_max_left _ _)
  set Cbound : ℝ := Real.sqrt (2 * M) / δ
  set Dbound : ℝ := Cbound * R + Real.sqrt (2 * M)
  set Abound : ℝ := (Bw + 1 / 2) * Real.sqrt (2 * M) / δ
  set Bbound : ℝ := Abound * R + (Bw + 1 / 2) * Real.sqrt (2 * M)
  set N : ℤ := ⌈max (max Cbound Dbound) (max Abound Bbound)⌉ + 1
  have hbox : Set.Finite { h : SL2Z | ∀ i j : Fin 2, h.1 i j ∈ Set.Icc (-N) N } := by
    have hmat : Set.Finite { m : Matrix (Fin 2) (Fin 2) ℤ | ∀ i j, m i j ∈ Set.Icc (-N) N } := by
      have hfin : (Set.pi (Set.univ : Set (Fin 2)) (fun _ =>
          Set.pi (Set.univ : Set (Fin 2)) (fun _ => Set.Icc (-N) N))).Finite :=
        Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc (-N) N
      refine hfin.subset fun m hm => ?_
      intro i _ j _
      exact hm i j
    exact hmat.preimage (Subtype.val_injective.injOn)
  have hinv : Set.Finite { g : SL2Z | ∀ i j : Fin 2, (g⁻¹).1 i j ∈ Set.Icc (-N) N } :=
    hbox.preimage (inv_injective.injOn)
  refine hinv.subset fun g hg => ?_
  rcases hg with ⟨z, ⟨w, hw_fd, rfl⟩, hzK⟩
  set h : SL2Z := g⁻¹
  have hw_eq : h • (g • w) = w := by simp [h]
  set z' : ℍ := g • w
  have hz'_im_lo : δ ≤ z'.im := hδ hzK
  have hz'_im_hi : z'.im ≤ M := hM hzK
  have hz'_re : |z'.re| ≤ R := hR hzK
  have hw_im_lo : (1 : ℝ) / 2 < w.im := by
    have h3 : 3 ≤ 4 * w.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hw_fd
    nlinarith [w.im_pos]
  set a : ℝ := ((h.1 0 0 : ℤ) : ℝ)
  set b : ℝ := ((h.1 0 1 : ℤ) : ℝ)
  set c : ℝ := ((h.1 1 0 : ℤ) : ℝ)
  set d : ℝ := ((h.1 1 1 : ℤ) : ℝ)
  have hdenom_eq : Complex.normSq (UpperHalfPlane.denom h z') =
      (c * z'.re + d) ^ 2 + (c * z'.im) ^ 2 := by
    rw [sl2z_denom_eq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, c, d]
    ring
  have him_eq : w.im = z'.im / ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) := by
    have := ModularGroup.im_smul_eq_div_normSq h z'
    rw [hw_eq, hdenom_eq] at this
    exact this
  have hden_pos : 0 < (c * z'.re + d) ^ 2 + (c * z'.im) ^ 2 := by
    rw [← hdenom_eq]
    exact UpperHalfPlane.normSq_denom_pos _ z'.im_ne_zero
  have hden_le : (c * z'.re + d) ^ 2 + (c * z'.im) ^ 2 ≤ 2 * M := by
    have h1 : w.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) = z'.im := by
      rw [him_eq, div_mul_cancel₀ _ hden_pos.ne']
    nlinarith
  have hden_ge : min 1 (δ ^ 2) ≤ (c * z'.re + d) ^ 2 + (c * z'.im) ^ 2 := by
    by_cases hc0 : h.1 1 0 = 0
    · have hcR : c = 0 := by simp [c, hc0]
      have hd1 : h.1 1 1 = 1 ∨ h.1 1 1 = -1 := by
        have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
          have := h.2; rw [Matrix.det_fin_two] at this; exact this
        rw [hc0, mul_zero, sub_zero] at hdet
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have hd_sq : d ^ 2 = 1 := by
        rcases hd1 with h1 | h1 <;> simp [d, h1]
      rw [hcR]; simp [hd_sq]
    · have hc1 : (1 : ℝ) ≤ |c| := by
        have h1 : (1 : ℤ) ≤ |h.1 1 0| := Int.one_le_abs hc0
        have h2 : ((1 : ℤ) : ℝ) ≤ ((|h.1 1 0| : ℤ) : ℝ) := Int.cast_le.mpr h1
        simpa [c, Int.cast_abs] using h2
      have hc_sq : 1 ≤ c ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
      have h1 : δ ^ 2 ≤ (c * z'.im) ^ 2 := by
        rw [mul_pow]
        nlinarith [sq_nonneg c, sq_nonneg δ]
      exact le_trans (min_le_right _ _) (by linarith [sq_nonneg (c * z'.re + d)])
  have hw_im_hi : w.im ≤ Bw := by
    rw [him_eq]
    by_cases h1 : (1 : ℝ) ≤ (c * z'.re + d) ^ 2 + (c * z'.im) ^ 2
    · exact le_trans (div_le_self z'.im_pos.le h1) (le_trans hz'_im_hi (le_max_left _ _))
    · have hδ2 : δ ^ 2 ≤ (c * z'.re + d) ^ 2 + (c * z'.im) ^ 2 := by
        rcases min_cases (1 : ℝ) (δ ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
      have hdiv : z'.im / ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) ≤ M / δ ^ 2 :=
        div_le_div₀ hM_pos.le hz'_im_hi (sq_pos_of_pos hδ_pos) hδ2
      exact le_trans hdiv (le_max_right _ _)
  have hcz_abs : |c * z'.im| ≤ Real.sqrt (2 * M) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (c * z'.re + d)])
  have hczd_abs : |c * z'.re + d| ≤ Real.sqrt (2 * M) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (c * z'.im)])
  have hc_abs : |c| ≤ Cbound := by
    rw [le_div_iff₀ hδ_pos]
    calc |c| * δ ≤ |c| * z'.im := by gcongr
      _ = |c * z'.im| := by rw [abs_mul, abs_of_pos z'.im_pos]
      _ ≤ Real.sqrt (2 * M) := hcz_abs
  have hd_abs : |d| ≤ Dbound := by
    have h1 : |d| ≤ |c * z'.re + d| + |c * z'.re| := by
      calc |d| = |(c * z'.re + d) - c * z'.re| := by ring_nf
        _ ≤ |c * z'.re + d| + |c * z'.re| := abs_sub _ _
    have h2 : |c * z'.re| ≤ Cbound * R := by
      rw [abs_mul]
      exact mul_le_mul hc_abs hz'_re (abs_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hδ_pos.le)
    linarith
  have hmul_c : (a : ℂ) * (z' : ℂ) + (b : ℂ) = (w : ℂ) * ((c : ℂ) * (z' : ℂ) + (d : ℂ)) := by
    have hcoe : (w : ℂ) = ((a : ℂ) * (z' : ℂ) + (b : ℂ)) / ((c : ℂ) * (z' : ℂ) + (d : ℂ)) := by
      rw [← hw_eq, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [a, b, c, d]
    have hne : (c : ℂ) * (z' : ℂ) + (d : ℂ) ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero h z'
      rwa [sl2z_denom_eq] at this
    rw [hcoe, div_mul_cancel₀ _ hne]
  have ha_eq : a * z'.im = w.re * (c * z'.im) + w.im * (c * z'.re + d) := by
    have := congrArg Complex.im hmul_c
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this
    linarith
  have hb_eq : a * z'.re + b = w.re * (c * z'.re + d) - w.im * (c * z'.im) := by
    have := congrArg Complex.re hmul_c
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this
    linarith
  have ha_abs : |a| ≤ Abound := by
    dsimp only [Abound]
    rw [le_div_iff₀ hδ_pos]
    have h1 : |a| * δ ≤ |a * z'.im| := by
      rw [abs_mul, abs_of_pos z'.im_pos]
      exact mul_le_mul_of_nonneg_left hz'_im_lo (abs_nonneg _)
    have h2 : |w.re * (c * z'.im) + w.im * (c * z'.re + d)| ≤
        (1 / 2) * Real.sqrt (2 * M) + Bw * Real.sqrt (2 * M) := by
      calc |w.re * (c * z'.im) + w.im * (c * z'.re + d)|
          ≤ |w.re * (c * z'.im)| + |w.im * (c * z'.re + d)| := abs_add_le _ _
        _ = |w.re| * |c * z'.im| + |w.im| * |c * z'.re + d| := by rw [abs_mul w.re, abs_mul w.im]
        _ ≤ (1 / 2) * Real.sqrt (2 * M) + Bw * Real.sqrt (2 * M) := by
            gcongr
            · exact hw_fd.2
            · rw [abs_of_pos w.im_pos]; exact hw_im_hi
    rw [ha_eq] at h1
    linarith
  have hb_abs : |b| ≤ Bbound := by
    dsimp only [Bbound]
    have h1 : |b| ≤ |a * z'.re + b| + |a * z'.re| := by
      calc |b| = |(a * z'.re + b) - a * z'.re| := by ring_nf
        _ ≤ |a * z'.re + b| + |a * z'.re| := abs_sub _ _
    have h2 : |w.re * (c * z'.re + d) - w.im * (c * z'.im)| ≤
        (1 / 2) * Real.sqrt (2 * M) + Bw * Real.sqrt (2 * M) := by
      calc |w.re * (c * z'.re + d) - w.im * (c * z'.im)|
          ≤ |w.re * (c * z'.re + d)| + |w.im * (c * z'.im)| := abs_sub _ _
        _ = |w.re| * |c * z'.re + d| + |w.im| * |c * z'.im| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / 2) * Real.sqrt (2 * M) + Bw * Real.sqrt (2 * M) := by
            gcongr
            · exact hw_fd.2
            · rw [abs_of_pos w.im_pos]; exact hw_im_hi
    have h3 : |a * z'.re| ≤ Abound * R := by
      rw [abs_mul]
      exact mul_le_mul ha_abs hz'_re (abs_nonneg _) (by positivity)
    rw [hb_eq] at h1
    linarith
  have hleN : ∀ x : ℤ, |(x : ℝ)| ≤ max (max Cbound Dbound) (max Abound Bbound) →
      x ∈ Set.Icc (-N) N := by
    intro x hx
    have hceil : max (max Cbound Dbound) (max Abound Bbound) ≤ (N : ℝ) := by
      have := Int.le_ceil (max (max Cbound Dbound) (max Abound Bbound))
      push_cast [N]
      linarith
    have hx' : |(x : ℝ)| ≤ (N : ℝ) := le_trans hx hceil
    rw [abs_le] at hx'
    exact ⟨by exact_mod_cast hx'.1, by exact_mod_cast hx'.2⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact hleN (h.1 0 0) (le_trans ha_abs (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact hleN (h.1 0 1) (le_trans hb_abs (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact hleN (h.1 1 0) (le_trans hc_abs (le_trans (le_max_left _ _) (le_max_left _ _)))
  · exact hleN (h.1 1 1) (le_trans hd_abs (le_trans (le_max_right _ _) (le_max_left _ _)))

private lemma isClosed_fd : IsClosed ModularGroup.fd := by
  have h1 : IsClosed { z : ℍ | (1 : ℝ) ≤ Complex.normSq (z : ℂ) } :=
    isClosed_Ici.preimage (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
  have h2 : IsClosed { z : ℍ | |z.re| ≤ (1 : ℝ) / 2 } :=
    isClosed_Iic.preimage (continuous_abs.comp UpperHalfPlane.continuous_re)
  exact h1.inter h2

private noncomputable def fdToQuot (z : ModularGroup.fd) : H2Quot :=
  Quotient.mk (MulAction.orbitRel SL2Z ℍ) z.1

private lemma isQuotientMap_fdToQuot : Topology.IsQuotientMap fdToQuot := by
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨?_, ?_⟩
  · intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
    exact ⟨⟨g • z, hg⟩, Quotient.sound ⟨g, rfl⟩⟩
  · intro U
    constructor
    · intro hU
      exact hU.preimage (continuous_quotient_mk'.comp continuous_subtype_val)
    · intro hU
      rw [isClosed_coinduced]
      set S : Set ℍ := Quotient.mk (MulAction.orbitRel SL2Z ℍ) ⁻¹' U
      have hS_inv : ∀ (g : SL2Z) (z : ℍ), g • z ∈ S ↔ z ∈ S := by
        intro g z
        change Quotient.mk (MulAction.orbitRel SL2Z ℍ) (g • z) ∈ U ↔
          Quotient.mk (MulAction.orbitRel SL2Z ℍ) z ∈ U
        rw [Quotient.sound (⟨g, rfl⟩ : MulAction.orbitRel SL2Z ℍ (g • z) z)]
      have hS_fd : IsClosed (S ∩ ModularGroup.fd) := by
        have h1 : IsClosed ((Subtype.val : ModularGroup.fd → ℍ) '' (fdToQuot ⁻¹' U)) :=
          isClosed_fd.isClosedEmbedding_subtypeVal.isClosedMap _ hU
        have h2 : (Subtype.val : ModularGroup.fd → ℍ) '' (fdToQuot ⁻¹' U) = S ∩ ModularGroup.fd := by
          ext z
          simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
          constructor
          · rintro ⟨w, hw, hU', rfl⟩; exact ⟨hU', hw⟩
          · rintro ⟨hzS, hzfd⟩; exact ⟨z, hzfd, hzS, rfl⟩
        rwa [← h2]
      rw [← closure_subset_iff_isClosed]
      intro z hz
      obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds z
      set F : Set SL2Z := { g : SL2Z | (g • ModularGroup.fd ∩ K).Nonempty }
      have hF_fin : F.Finite := finite_smul_fd_inter_compact hK_comp
      have hcov : S ∩ K ⊆ ⋃ g ∈ F, ((g⁻¹ • ·) ⁻¹' (S ∩ ModularGroup.fd)) := by
        intro w ⟨hwS, hwK⟩
        obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd w
        refine Set.mem_iUnion₂.mpr ⟨g⁻¹, ?_, ?_⟩
        · exact ⟨w, ⟨g • w, hg, by simp⟩, hwK⟩
        · simp only [Set.mem_preimage, inv_inv, Set.mem_inter_iff]
          exact ⟨(hS_inv g w).mpr hwS, hg⟩
      have hsub : (⋃ g ∈ F, ((g⁻¹ • ·) ⁻¹' (S ∩ ModularGroup.fd))) ⊆ S := by
        intro w hw
        rcases Set.mem_iUnion₂.mp hw with ⟨g, _, hgw⟩
        exact (hS_inv g⁻¹ w).mp hgw.1
      have hcl_union : IsClosed (⋃ g ∈ F, ((g⁻¹ • ·) ⁻¹' (S ∩ ModularGroup.fd))) :=
        hF_fin.isClosed_biUnion fun g _ => hS_fd.preimage (continuous_const_smul g⁻¹)
      have hz_cl : z ∈ closure (S ∩ K) := by
        rw [mem_closure_iff_nhds] at hz ⊢
        intro V hV
        obtain ⟨w, hwV, hwS⟩ := hz (V ∩ K) (Filter.inter_mem hV hK_nhds)
        exact ⟨w, hwV.1, hwS, hwV.2⟩
      have hz_in : z ∈ ⋃ g ∈ F, ((g⁻¹ • ·) ⁻¹' (S ∩ ModularGroup.fd)) :=
        hcl_union.closure_subset_iff.mpr hcov hz_cl
      exact hsub hz_in

/-! ### Part 3: Contractibility of `ℍ / SL(2, ℤ)` and `H3 / PSL(2, ℤ)` -/

private lemma S_smul_ρ : ModularGroup.S • UpperHalfPlane.ρ = (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd]
  have hsq3 : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  apply Complex.ext
  · simp only [UpperHalfPlane.coe_mk, Complex.inv_re, Complex.neg_re, Complex.add_re,
      Complex.ofReal_re, UpperHalfPlane.ρ, Complex.normSq_apply]
    simp only [Complex.neg_im, neg_mul, mul_neg, neg_neg, hsq3]
    norm_num
  · simp only [UpperHalfPlane.coe_mk, Complex.inv_im, Complex.neg_im, Complex.add_im,
      Complex.ofReal_im, UpperHalfPlane.ρ, Complex.normSq_apply]
    simp only [Complex.neg_re, neg_mul, mul_neg, neg_neg, hsq3]
    norm_num

private lemma S_smul_one_vadd_ρ :
    ModularGroup.S • ((1 : ℝ) +ᵥ UpperHalfPlane.ρ) = UpperHalfPlane.ρ := by
  rw [← S_smul_ρ, ← mul_smul]
  have hS2 : ModularGroup.S * ModularGroup.S = -1 := by decide
  rw [hS2, ModularGroup.SL_neg_smul, one_smul]

private noncomputable def arcPt (x : ℝ) (hx : |x| ≤ (1 : ℝ) / 2) : ModularGroup.fd :=
  ⟨UpperHalfPlane.mk ⟨x, Real.sqrt (1 - x ^ 2)⟩
    (Real.sqrt_pos.mpr (by nlinarith [sq_abs x, abs_nonneg x])), by
    refine ⟨?_, hx⟩
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    simp only [Complex.normSq_apply]
    change 1 ≤ x * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)
    nlinarith [Real.sq_sqrt h1]⟩

private lemma arcPt_neg_rel (x : ℝ) (hx : |x| ≤ (1 : ℝ) / 2) :
    fdToQuot (arcPt (-x) (by simpa using hx)) = fdToQuot (arcPt x hx) := by
  apply Quotient.sound
  refine ⟨ModularGroup.S, ?_⟩
  change ModularGroup.S • (arcPt x hx).1 = (arcPt (-x) _).1
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hnormSq : Complex.normSq ({ re := x, im := Real.sqrt (1 - x ^ 2) } : ℂ) = 1 := by
    simp only [Complex.normSq_apply]
    nlinarith [Real.sq_sqrt h1]
  apply Complex.ext
  · simp only [arcPt, UpperHalfPlane.coe_mk, Complex.inv_re, Complex.neg_re,
      Complex.normSq_neg, hnormSq, div_one]
  · simp only [arcPt, UpperHalfPlane.coe_mk, Complex.inv_im, Complex.neg_im,
      Complex.normSq_neg, hnormSq, div_one, neg_neg, neg_sq]

private lemma fd_re_im_of_smul {z : ℍ} {g : SL2Z} (hz : z ∈ ModularGroup.fd)
    (hg : g • z ∈ ModularGroup.fd) :
    |(g • z).re| = |z.re| ∧ (g • z).im = z.im := by
  have hρre : UpperHalfPlane.ρ.re = -1 / 2 := by simp [UpperHalfPlane.ρ]
  have hρ1re : ((1 : ℝ) +ᵥ UpperHalfPlane.ρ).re = 1 / 2 := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd]
    simp [UpperHalfPlane.ρ]; norm_num
  have hρ1im : ((1 : ℝ) +ᵥ UpperHalfPlane.ρ).im = UpperHalfPlane.ρ.im := by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_vadd]
    simp [UpperHalfPlane.coe_im]
  have hTρ : ModularGroup.T • UpperHalfPlane.ρ = (1 : ℝ) +ᵥ UpperHalfPlane.ρ :=
    UpperHalfPlane.modular_T_smul UpperHalfPlane.ρ
  have hTinvρ1 : ModularGroup.T⁻¹ • ((1 : ℝ) +ᵥ UpperHalfPlane.ρ) = UpperHalfPlane.ρ := by
    rw [← hTρ, inv_smul_smul]
  rcases ModularGroup.cases_of_mem_fd_smul_mem_fd hz hg with
    (rfl | rfl) | ⟨(rfl | rfl), hre⟩ | ⟨(rfl | rfl), hre⟩ | ⟨(rfl | rfl), hnm⟩ |
    ⟨(rfl | rfl), rfl⟩ | ⟨(rfl | rfl), rfl⟩ | ⟨(rfl | rfl), rfl⟩ |
    ⟨(rfl | rfl), rfl⟩ | ⟨(rfl | rfl), rfl⟩ | ⟨(rfl | rfl), rfl⟩
  · simp
  · rw [ModularGroup.SL_neg_smul, one_smul]; exact ⟨rfl, rfl⟩
  · exact ⟨by rw [ModularGroup.re_T_smul, hre]; norm_num, ModularGroup.im_T_smul z⟩
  · exact ⟨by rw [ModularGroup.SL_neg_smul, ModularGroup.re_T_smul, hre]; norm_num,
      by rw [ModularGroup.SL_neg_smul, ModularGroup.im_T_smul]⟩
  · exact ⟨by rw [ModularGroup.re_T_inv_smul, hre]; norm_num, ModularGroup.im_T_inv_smul z⟩
  · exact ⟨by rw [ModularGroup.SL_neg_smul, ModularGroup.re_T_inv_smul, hre]; norm_num,
      by rw [ModularGroup.SL_neg_smul, ModularGroup.im_T_inv_smul]⟩
  · have hSre : (ModularGroup.S • z).re = -z.re := by
      rw [UpperHalfPlane.modular_S_smul]
      simp [Complex.inv_re, Complex.normSq_eq_norm_sq, hnm]
    have hSim : (ModularGroup.S • z).im = z.im := by
      rw [UpperHalfPlane.modular_S_smul]
      simp [Complex.inv_im, Complex.normSq_eq_norm_sq, hnm]
    exact ⟨by rw [hSre, abs_neg], hSim⟩
  · have hSre : ((-ModularGroup.S) • z).re = -z.re := by
      rw [ModularGroup.SL_neg_smul, UpperHalfPlane.modular_S_smul]
      simp [Complex.inv_re, Complex.normSq_eq_norm_sq, hnm]
    have hSim : ((-ModularGroup.S) • z).im = z.im := by
      rw [ModularGroup.SL_neg_smul, UpperHalfPlane.modular_S_smul]
      simp [Complex.inv_im, Complex.normSq_eq_norm_sq, hnm]
    exact ⟨by rw [hSre, abs_neg], hSim⟩
  · rw [mul_smul, S_smul_one_vadd_ρ, hTρ]; exact ⟨rfl, rfl⟩
  · rw [ModularGroup.SL_neg_smul, mul_smul, S_smul_one_vadd_ρ, hTρ]; exact ⟨rfl, rfl⟩
  · rw [mul_assoc, mul_smul, mul_smul, hTinvρ1, S_smul_ρ, hTinvρ1]
    exact ⟨by rw [hρre, hρ1re]; norm_num, hρ1im.symm⟩
  · rw [ModularGroup.SL_neg_smul, mul_assoc, mul_smul, mul_smul, hTinvρ1, S_smul_ρ, hTinvρ1]
    exact ⟨by rw [hρre, hρ1re]; norm_num, hρ1im.symm⟩
  · rw [mul_smul, hTinvρ1, S_smul_ρ]; exact ⟨rfl, rfl⟩
  · rw [ModularGroup.SL_neg_smul, mul_smul, hTinvρ1, S_smul_ρ]; exact ⟨rfl, rfl⟩
  · rw [mul_smul, hTρ, S_smul_one_vadd_ρ]; exact ⟨rfl, rfl⟩
  · rw [ModularGroup.SL_neg_smul, mul_smul, hTρ, S_smul_one_vadd_ρ]; exact ⟨rfl, rfl⟩
  · rw [mul_assoc, mul_smul, mul_smul, hTρ, S_smul_one_vadd_ρ, hTρ]
    exact ⟨by rw [hρre, hρ1re]; norm_num, hρ1im⟩
  · rw [ModularGroup.SL_neg_smul, mul_assoc, mul_smul, mul_smul, hTρ, S_smul_one_vadd_ρ, hTρ]
    exact ⟨by rw [hρre, hρ1re]; norm_num, hρ1im⟩
  · rw [mul_smul, S_smul_ρ, hTinvρ1]; exact ⟨rfl, rfl⟩
  · rw [ModularGroup.SL_neg_smul, mul_smul, S_smul_ρ, hTinvρ1]; exact ⟨rfl, rfl⟩

private noncomputable def h1Fd (p : I × ModularGroup.fd) : ModularGroup.fd :=
  let s : ℝ := p.1
  let z : ℍ := p.2.1
  let y₀ : ℝ := Real.sqrt (1 - z.re ^ 2)
  have h1 : 0 ≤ 1 - z.re ^ 2 := by nlinarith [sq_abs z.re, abs_nonneg z.re, p.2.2.2]
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by nlinarith [sq_abs z.re, abs_nonneg z.re, p.2.2.2])
  have hy₀_le : y₀ ≤ z.im := by
    have : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using p.2.2.1
    exact Real.sqrt_le_iff.mpr ⟨z.im_pos.le, by linarith⟩
  have him_ge : y₀ ≤ (1 - s) * z.im + s * y₀ := by
    nlinarith [p.1.2.1, p.1.2.2]
  ⟨UpperHalfPlane.mk ⟨z.re, (1 - s) * z.im + s * y₀⟩ (lt_of_lt_of_le hy₀_pos him_ge), by
    refine ⟨?_, p.2.2.2⟩
    simp only [Complex.normSq_apply]
    nlinarith [Real.sq_sqrt h1, hy₀_pos]⟩

private lemma h1Fd_resp (s : I) {z₁ z₂ : ModularGroup.fd} (h : fdToQuot z₁ = fdToQuot z₂) :
    fdToQuot (h1Fd (s, z₁)) = fdToQuot (h1Fd (s, z₂)) := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  change g • z₂.1 = z₁.1 at hg
  obtain ⟨hre_abs, him_eq⟩ : |z₁.1.re| = |z₂.1.re| ∧ z₁.1.im = z₂.1.im := by
    rw [← hg]
    exact fd_re_im_of_smul z₂.2 (by rw [hg]; exact z₁.2)
  have hsq_eq : z₁.1.re ^ 2 = z₂.1.re ^ 2 := by
    rw [← sq_abs z₁.1.re, ← sq_abs z₂.1.re, hre_abs]
  have hy_eq : (h1Fd (s, z₁)).1.im = (h1Fd (s, z₂)).1.im := by
    change (1 - (s : ℝ)) * z₁.1.im + (s : ℝ) * Real.sqrt (1 - z₁.1.re ^ 2) =
      (1 - (s : ℝ)) * z₂.1.im + (s : ℝ) * Real.sqrt (1 - z₂.1.re ^ 2)
    rw [him_eq, hsq_eq]
  rcases abs_eq_abs.mp hre_abs with hre_pos | hre_neg
  · have hEq : h1Fd (s, z₁) = h1Fd (s, z₂) := by
      apply Subtype.ext
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact hre_pos
      · exact hy_eq
    rw [hEq]
  · by_cases hhalf : |z₂.1.re| = 1 / 2
    · rcases eq_or_eq_neg_of_abs_eq hhalf with h2 | h2
      · apply Quotient.sound
        refine ⟨ModularGroup.T⁻¹, ?_⟩
        change ModularGroup.T⁻¹ • (h1Fd (s, z₂)).1 = (h1Fd (s, z₁)).1
        apply UpperHalfPlane.ext
        rw [show ModularGroup.T⁻¹ = ModularGroup.T ^ (-1 : ℤ) by simp,
          UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
        apply Complex.ext
        · change ((-1 : ℤ) : ℝ) + (h1Fd (s, z₂)).1.re = (h1Fd (s, z₁)).1.re
          simp only [h1Fd, UpperHalfPlane.re, UpperHalfPlane.coe_mk, Int.cast_neg, Int.cast_one]
          simp only [UpperHalfPlane.coe_re] at hre_neg h2 ⊢
          linarith
        · change (0 : ℝ) + (h1Fd (s, z₂)).1.im = (h1Fd (s, z₁)).1.im
          linarith
      · apply Quotient.sound
        refine ⟨ModularGroup.T, ?_⟩
        change ModularGroup.T • (h1Fd (s, z₂)).1 = (h1Fd (s, z₁)).1
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
        apply Complex.ext
        · change (1 : ℝ) + (h1Fd (s, z₂)).1.re = (h1Fd (s, z₁)).1.re
          simp only [h1Fd, UpperHalfPlane.re, UpperHalfPlane.coe_mk]
          simp only [UpperHalfPlane.coe_re] at hre_neg h2 ⊢
          linarith
        · change (0 : ℝ) + (h1Fd (s, z₂)).1.im = (h1Fd (s, z₁)).1.im
          linarith
    · by_cases hz0 : z₂.1.re = 0
      · have hEq : h1Fd (s, z₁) = h1Fd (s, z₂) := by
          apply Subtype.ext
          apply UpperHalfPlane.ext
          apply Complex.ext
          · change z₁.1.re = z₂.1.re; linarith
          · exact hy_eq
        rw [hEq]
      · have hρ1re : ((1 : ℝ) +ᵥ UpperHalfPlane.ρ).re = 1 / 2 := by
          rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd]
          simp [UpperHalfPlane.ρ]; norm_num
        have hnm2 : Complex.normSq (z₂.1 : ℂ) = 1 := by
          rcases ModularGroup.cases_of_mem_fd_smul_mem_fd z₂.2 (by rw [hg]; exact z₁.2) with
            (rfl | rfl) | ⟨_, hre⟩ | ⟨_, hre⟩ | ⟨_, hnm⟩ |
            ⟨_, hz2⟩ | ⟨_, hz2⟩ | ⟨_, hz2⟩ | ⟨_, hz2⟩ | ⟨_, hz2⟩ | ⟨_, hz2⟩
          · rw [one_smul] at hg; exfalso; apply hz0; have := congrArg UpperHalfPlane.re hg; linarith
          · rw [ModularGroup.SL_neg_smul, one_smul] at hg
            exfalso; apply hz0; have := congrArg UpperHalfPlane.re hg; linarith
          · exfalso; apply hhalf; rw [hre]; norm_num
          · exfalso; apply hhalf; rw [hre]; norm_num
          · rw [Complex.normSq_eq_norm_sq, hnm, one_pow]
          · exfalso; apply hhalf; rw [hz2, hρ1re]; norm_num
          · exfalso; apply hhalf; rw [hz2, hρ1re]; norm_num
          · exfalso; apply hhalf; rw [hz2, hρ1re]; norm_num
          · exfalso; apply hhalf; rw [hz2]; simp [UpperHalfPlane.ρ]; norm_num
          · exfalso; apply hhalf; rw [hz2]; simp [UpperHalfPlane.ρ]; norm_num
          · exfalso; apply hhalf; rw [hz2]; simp [UpperHalfPlane.ρ]; norm_num
        have hy2 : z₂.1.im = Real.sqrt (1 - z₂.1.re ^ 2) := by
          have : z₂.1.re ^ 2 + z₂.1.im ^ 2 = 1 := by
            simpa [Complex.normSq_apply, sq] using hnm2
          rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by nlinarith [z₂.1.im_pos]) z₂.1.im_pos.le]
          linarith
        have hEq2 : h1Fd (s, z₂) = z₂ := by
          apply Subtype.ext; apply UpperHalfPlane.ext; apply Complex.ext
          · rfl
          · change (1 - (s : ℝ)) * z₂.1.im + (s : ℝ) * Real.sqrt (1 - z₂.1.re ^ 2) = z₂.1.im
            rw [← hy2]; ring
        have hEq1 : h1Fd (s, z₁) = z₁ := by
          apply Subtype.ext; apply UpperHalfPlane.ext; apply Complex.ext
          · rfl
          · change (1 - (s : ℝ)) * z₁.1.im + (s : ℝ) * Real.sqrt (1 - z₁.1.re ^ 2) = z₁.1.im
            rw [him_eq, hsq_eq, ← hy2]; ring
        rw [hEq1, hEq2, h]

private noncomputable def h2Fd (p : I × ModularGroup.fd) : ModularGroup.fd :=
  arcPt ((1 - (p.1 : ℝ)) * p.2.1.re) (by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
    calc (1 - (p.1 : ℝ)) * |p.2.1.re| ≤ 1 * (1 / 2) :=
          mul_le_mul (by linarith [p.1.2.1]) p.2.2.2 (abs_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _)

private lemma h2Fd_resp (s : I) {z₁ z₂ : ModularGroup.fd} (h : fdToQuot z₁ = fdToQuot z₂) :
    fdToQuot (h2Fd (s, z₁)) = fdToQuot (h2Fd (s, z₂)) := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  change g • z₂.1 = z₁.1 at hg
  have hre_abs : |z₁.1.re| = |z₂.1.re| := by
    rw [← hg]
    exact (fd_re_im_of_smul z₂.2 (by rw [hg]; exact z₁.2)).1
  rcases abs_eq_abs.mp hre_abs with hre_pos | hre_neg
  · have hEq : h2Fd (s, z₁) = h2Fd (s, z₂) := by
      apply Subtype.ext; apply UpperHalfPlane.ext; apply Complex.ext
      · change (1 - (s : ℝ)) * z₁.1.re = (1 - (s : ℝ)) * z₂.1.re; rw [hre_pos]
      · change Real.sqrt (1 - ((1 - (s : ℝ)) * z₁.1.re) ^ 2) =
            Real.sqrt (1 - ((1 - (s : ℝ)) * z₂.1.re) ^ 2)
        rw [hre_pos]
    rw [hEq]
  · have hneg : (1 - (s : ℝ)) * z₁.1.re = -((1 - (s : ℝ)) * z₂.1.re) := by rw [hre_neg]; ring
    have hEq : h2Fd (s, z₁) = arcPt (-((1 - (s : ℝ)) * z₂.1.re)) (by
        rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
        calc (1 - (s : ℝ)) * |z₂.1.re| ≤ 1 * (1 / 2) :=
              mul_le_mul (by linarith [s.2.1]) z₂.2.2 (abs_nonneg _) zero_le_one
          _ = 1 / 2 := one_mul _) := by
      apply Subtype.ext; apply UpperHalfPlane.ext; apply Complex.ext
      · exact hneg
      · change Real.sqrt (1 - ((1 - (s : ℝ)) * z₁.1.re) ^ 2) =
            Real.sqrt (1 - (-((1 - (s : ℝ)) * z₂.1.re)) ^ 2)
        rw [hneg]
    rw [hEq]
    exact arcPt_neg_rel _ _

private lemma continuous_h1Fd : Continuous h1Fd := by
  apply Continuous.subtype_mk
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hs : Continuous fun p : I × ModularGroup.fd => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hre : Continuous fun p : I × ModularGroup.fd => p.2.1.re :=
    UpperHalfPlane.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have him : Continuous fun p : I × ModularGroup.fd => p.2.1.im :=
    UpperHalfPlane.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  have hy0 : Continuous fun p : I × ModularGroup.fd => Real.sqrt (1 - p.2.1.re ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
  have hnewim : Continuous fun p : I × ModularGroup.fd =>
      (1 - (p.1 : ℝ)) * p.2.1.im + (p.1 : ℝ) * Real.sqrt (1 - p.2.1.re ^ 2) :=
    ((continuous_const.sub hs).mul him).add (hs.mul hy0)
  exact ((Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp hnewim).mul
      (continuous_const : Continuous fun _ : I × ModularGroup.fd => Complex.I))).congr (fun p => by
      apply Complex.ext <;> simp)

private lemma continuous_h2Fd : Continuous h2Fd := by
  apply Continuous.subtype_mk
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hs : Continuous fun p : I × ModularGroup.fd => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hre : Continuous fun p : I × ModularGroup.fd => p.2.1.re :=
    UpperHalfPlane.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have hx : Continuous fun p : I × ModularGroup.fd => (1 - (p.1 : ℝ)) * p.2.1.re :=
    (continuous_const.sub hs).mul hre
  have hy : Continuous fun p : I × ModularGroup.fd =>
      Real.sqrt (1 - ((1 - (p.1 : ℝ)) * p.2.1.re) ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hx.pow 2))
  exact ((Complex.continuous_ofReal.comp hx).add
    ((Complex.continuous_ofReal.comp hy).mul
      (continuous_const : Continuous fun _ : I × ModularGroup.fd => Complex.I))).congr (fun p => by
      apply Complex.ext <;> simp)

private lemma contractibleSpace_H2Quot : ContractibleSpace H2Quot := by
  rw [contractible_iff_id_nullhomotopic]
  let base : H2Quot := fdToQuot ⟨UpperHalfPlane.I, ModularGroup.I_mem_fd⟩
  let q1Fun : I × H2Quot → H2Quot := fun p =>
    fdToQuot (h1Fd (p.1, (isQuotientMap_fdToQuot.surjective p.2).choose))
  have hq1_eq : ∀ (s : I) (z : ModularGroup.fd), q1Fun (s, fdToQuot z) = fdToQuot (h1Fd (s, z)) := by
    intro s z
    exact h1Fd_resp s (isQuotientMap_fdToQuot.surjective (fdToQuot z)).choose_spec
  have hq1_cont : Continuous q1Fun := by
    apply isQuotientMap_fdToQuot.continuous_lift_prod_right
    have : (fun p : I × ModularGroup.fd => q1Fun (p.1, fdToQuot p.2)) =
        fun p => fdToQuot (h1Fd p) := funext fun p => hq1_eq p.1 p.2
    rw [this]
    exact isQuotientMap_fdToQuot.continuous.comp continuous_h1Fd
  let q2Fun : I × H2Quot → H2Quot := fun p =>
    fdToQuot (h2Fd (p.1, (isQuotientMap_fdToQuot.surjective p.2).choose))
  have hq2_eq : ∀ (s : I) (z : ModularGroup.fd), q2Fun (s, fdToQuot z) = fdToQuot (h2Fd (s, z)) := by
    intro s z
    exact h2Fd_resp s (isQuotientMap_fdToQuot.surjective (fdToQuot z)).choose_spec
  have hq2_cont : Continuous q2Fun := by
    apply isQuotientMap_fdToQuot.continuous_lift_prod_right
    have : (fun p : I × ModularGroup.fd => q2Fun (p.1, fdToQuot p.2)) =
        fun p => fdToQuot (h2Fd p) := funext fun p => hq2_eq p.1 p.2
    rw [this]
    exact isQuotientMap_fdToQuot.continuous.comp continuous_h2Fd
  let mid : C(H2Quot, H2Quot) :=
    ⟨fun x => q1Fun (1, x), hq1_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hH1 : (ContinuousMap.id H2Quot).Homotopic mid := by
    refine ⟨⟨⟨q1Fun, hq1_cont⟩, ?_, fun _ => rfl⟩⟩
    intro x
    obtain ⟨z, rfl⟩ := isQuotientMap_fdToQuot.surjective x
    change q1Fun (0, fdToQuot z) = fdToQuot z
    rw [hq1_eq]
    congr 1
    apply Subtype.ext; apply UpperHalfPlane.ext; apply Complex.ext
    · rfl
    · change (1 - (0 : ℝ)) * z.1.im + (0 : ℝ) * Real.sqrt (1 - z.1.re ^ 2) = z.1.im
      ring
  have hH2 : mid.Homotopic (ContinuousMap.const H2Quot base) := by
    refine ⟨⟨⟨q2Fun, hq2_cont⟩, ?_, ?_⟩⟩
    · intro x
      obtain ⟨z, rfl⟩ := isQuotientMap_fdToQuot.surjective x
      change q2Fun (0, fdToQuot z) = q1Fun (1, fdToQuot z)
      rw [hq2_eq, hq1_eq]
      congr 1
      apply Subtype.ext; apply UpperHalfPlane.ext; apply Complex.ext
      · change (1 - (0 : ℝ)) * z.1.re = z.1.re; ring
      · change Real.sqrt (1 - ((1 - (0 : ℝ)) * z.1.re) ^ 2) =
            (1 - (1 : ℝ)) * z.1.im + (1 : ℝ) * Real.sqrt (1 - z.1.re ^ 2)
        ring_nf
    · intro x
      obtain ⟨z, rfl⟩ := isQuotientMap_fdToQuot.surjective x
      change q2Fun (1, fdToQuot z) = base
      rw [hq2_eq]
      congr 1
      apply Subtype.ext; apply UpperHalfPlane.ext; apply Complex.ext
      · change (1 - (1 : ℝ)) * z.1.re = UpperHalfPlane.I.re; simp
      · change Real.sqrt (1 - ((1 - (1 : ℝ)) * z.1.re) ^ 2) = UpperHalfPlane.I.im; simp
  exact ⟨base, hH1.trans hH2⟩

private lemma contractibleSpace_H3Quotient : ContractibleSpace H3Quotient := by
  have : ContractibleSpace H2Quot := contractibleSpace_H2Quot
  have : ContractibleSpace ℝ := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨0, ⟨⟨⟨fun p : I × ℝ => (1 - (p.1 : ℝ)) * p.2, by
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd⟩,
      fun x => by simp, fun x => by simp⟩⟩⟩
  exact h3QuotHomeo.contractibleSpace

/-! ### Part 4: Every homotopy group of a contractible space is trivial -/

private lemma continuous_sup' {α β : Type*} [TopologicalSpace α] [DecidableEq β]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun u => s.sup' hs (fun i => f i u)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a s)
      have h2 : Continuous (fun u => s.sup' hne (fun i => f i u)) :=
        ih hne (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      have heq : (fun u => (Finset.cons a s ha).sup' hs (fun i => f i u)) =
          fun u => max (f a u) (s.sup' hne (fun i => f i u)) := by
        ext u
        exact Finset.sup'_cons hne (f := fun i => f i u)
      rw [heq]
      exact h1.max h2

private lemma subsingleton_homotopyGroup_of_contractible {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (x : X) :
    Subsingleton (HomotopyGroup.Pi n X x) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZerothHomotopy X) := by
      refine ⟨fun a b => ?_⟩
      refine Quotient.inductionOn₂' a b (fun x₁ x₂ => ?_)
      exact Quotient.sound (PathConnectedSpace.joined x₁ x₂)
    exact (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).subsingleton
  | succ k =>
    obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
    let m : (Fin (k + 1) → I) → ℝ := fun u =>
      Finset.univ.sup' Finset.univ_nonempty (fun i => |2 * (u i : ℝ) - 1|)
    have hm_cont : Continuous m := by
      apply continuous_sup' Finset.univ Finset.univ_nonempty
      intro i _
      exact continuous_abs.comp
        ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
          continuous_const)
    have hm_le_one : ∀ u, m u ≤ 1 := by
      intro u
      rw [Finset.sup'_le_iff]
      intro i _
      rw [abs_le]
      constructor <;> linarith [(u i).2.1, (u i).2.2]
    have hm_eq_one_iff : ∀ u, m u = 1 ↔ u ∈ Cube.boundary (Fin (k + 1)) := by
      intro u
      constructor
      · intro hm1
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i => |2 * (u i : ℝ) - 1|)
        have hi' : |2 * (u i : ℝ) - 1| = 1 := by
          have : m u = |2 * (u i : ℝ) - 1| := hi
          linarith
        refine ⟨i, ?_⟩
        rcases eq_or_eq_neg_of_abs_eq hi' with h1 | h1
        · right; apply Subtype.ext; change (u i : ℝ) = 1; linarith
        · left; apply Subtype.ext; change (u i : ℝ) = 0; linarith
      · rintro ⟨i, hi | hi⟩
        · apply le_antisymm (hm_le_one u)
          have h1 : |2 * (u i : ℝ) - 1| = 1 := by rw [hi]; norm_num
          rw [← h1]
          exact Finset.le_sup' (fun j => |2 * (u j : ℝ) - 1|) (Finset.mem_univ i)
        · apply le_antisymm (hm_le_one u)
          have h1 : |2 * (u i : ℝ) - 1| = 1 := by rw [hi]; norm_num
          rw [← h1]
          exact Finset.le_sup' (fun j => |2 * (u j : ℝ) - 1|) (Finset.mem_univ i)
    let clampI : ℝ → I := Set.projIcc 0 1 zero_le_one
    have hclamp_cont : Continuous clampI := continuous_projIcc
    let q₀ : GenLoop (Fin (k + 1)) X x :=
      ⟨⟨fun u => H (clampI (2 * (1 - m u)), x),
        H.continuous.comp ((hclamp_cont.comp (continuous_const.mul (continuous_const.sub hm_cont))).prodMk
          continuous_const)⟩,
        fun u hu => by
          have hm1 : m u = 1 := (hm_eq_one_iff u).mpr hu
          have h0 : clampI (2 * (1 - m u)) = 0 := by
            apply Subtype.ext
            simp [clampI, hm1]
          change H (clampI (2 * (1 - m u)), x) = x
          rw [h0, H.apply_zero]
          rfl⟩
    have hhom_q₀ : ∀ p : GenLoop (Fin (k + 1)) X x, GenLoop.Homotopic p q₀ := by
      intro p
      let rescale : I × (Fin (k + 1) → I) → (Fin (k + 1) → I) := fun ⟨s, u⟩ i =>
        clampI (1 / 2 + ((u i : ℝ) - 1 / 2) / (1 - (s : ℝ) / 2))
      have hden_pos : ∀ s : I, 0 < 1 - (s : ℝ) / 2 := fun s => by linarith [s.2.2]
      have hrescale_cont : Continuous rescale := by
        apply continuous_pi
        intro i
        apply hclamp_cont.comp
        have hs : Continuous fun w : I × (Fin (k + 1) → I) => (w.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have hui : Continuous fun w : I × (Fin (k + 1) → I) => (w.2 i : ℝ) :=
          continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
        exact continuous_const.add
          ((hui.sub continuous_const).div (continuous_const.sub (hs.div_const 2))
            (fun w => (hden_pos w.1).ne'))
      have hrescale_val : ∀ (s : I) (u : Fin (k + 1) → I), m u ≤ 1 - (s : ℝ) / 2 →
          ∀ i, (rescale (s, u) i : ℝ) = 1 / 2 + ((u i : ℝ) - 1 / 2) / (1 - (s : ℝ) / 2) := by
        intro s u hle i
        have hi : |2 * (u i : ℝ) - 1| ≤ 1 - (s : ℝ) / 2 :=
          le_trans (Finset.le_sup' (fun j => |2 * (u j : ℝ) - 1|) (Finset.mem_univ i)) hle
        rw [abs_le] at hi
        have hd : 0 < 1 - (s : ℝ) / 2 := hden_pos s
        have hlo : 0 ≤ 1 / 2 + ((u i : ℝ) - 1 / 2) / (1 - (s : ℝ) / 2) := by
          have : -(1 / 2 : ℝ) ≤ ((u i : ℝ) - 1 / 2) / (1 - (s : ℝ) / 2) := by
            rw [le_div_iff₀ hd]; linarith
          linarith
        have hhi : 1 / 2 + ((u i : ℝ) - 1 / 2) / (1 - (s : ℝ) / 2) ≤ 1 := by
          have : ((u i : ℝ) - 1 / 2) / (1 - (s : ℝ) / 2) ≤ 1 / 2 := by
            rw [div_le_iff₀ hd]; linarith
          linarith
        exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hlo, hhi⟩)
      let f₁ : I × (Fin (k + 1) → I) → X := fun w => H (w.1, p (rescale w))
      let f₂ : I × (Fin (k + 1) → I) → X := fun w => H (clampI (2 * (1 - m w.2)), x)
      have hf₁_cont : Continuous f₁ :=
        H.continuous.comp (continuous_fst.prodMk (p.1.continuous.comp hrescale_cont))
      have hf₂_cont : Continuous f₂ :=
        H.continuous.comp ((hclamp_cont.comp
          (continuous_const.mul (continuous_const.sub (hm_cont.comp continuous_snd)))).prodMk
          continuous_const)
      let A : Set (I × (Fin (k + 1) → I)) := { w | m w.2 ≤ 1 - (w.1 : ℝ) / 2 }
      let B : Set (I × (Fin (k + 1) → I)) := { w | 1 - (w.1 : ℝ) / 2 ≤ m w.2 }
      have hA_closed : IsClosed A :=
        isClosed_le (hm_cont.comp continuous_snd)
          (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))
      have hB_closed : IsClosed B :=
        isClosed_le
          (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))
          (hm_cont.comp continuous_snd)
      have h_agree : ∀ w, w ∈ A ∩ B → f₁ w = f₂ w := by
        rintro ⟨s, u⟩ ⟨hA, hB⟩
        have heq : m u = 1 - (s : ℝ) / 2 := le_antisymm hA hB
        have hbd : rescale (s, u) ∈ Cube.boundary (Fin (k + 1)) := by
          rw [← hm_eq_one_iff]
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j => |2 * (u j : ℝ) - 1|)
          have hi' : |2 * (u i : ℝ) - 1| = 1 - (s : ℝ) / 2 := by
            have : m u = |2 * (u i : ℝ) - 1| := hi
            linarith
          apply le_antisymm (hm_le_one _)
          have hval : (rescale (s, u) i : ℝ) = 1 / 2 + ((u i : ℝ) - 1 / 2) / (1 - (s : ℝ) / 2) :=
            hrescale_val s u hA i
          have h1 : |2 * (rescale (s, u) i : ℝ) - 1| = 1 := by
            rw [hval]
            have h2 : 2 * (1 / 2 + ((u i : ℝ) - 1 / 2) / (1 - (s : ℝ) / 2)) - 1 =
                (2 * (u i : ℝ) - 1) / (1 - (s : ℝ) / 2) := by
              field_simp [(hden_pos s).ne']; ring
            rw [h2, abs_div, abs_of_pos (hden_pos s), hi', div_self (hden_pos s).ne']
          rw [← h1]
          exact Finset.le_sup' (fun j => |2 * (rescale (s, u) j : ℝ) - 1|) (Finset.mem_univ i)
        have hp_bd : p (rescale (s, u)) = x := p.2 _ hbd
        have hcl : clampI (2 * (1 - m u)) = s := by
          apply Subtype.ext
          have h2 : 2 * (1 - m u) = (s : ℝ) := by linarith
          rw [h2]
          exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one s.2)
        simp only [f₁, f₂, hp_bd, hcl]
      let Φ : I × (Fin (k + 1) → I) → X := fun w => if m w.2 ≤ 1 - (w.1 : ℝ) / 2 then f₁ w else f₂ w
      have hΦ_cont : Continuous Φ := by
        have hcov : A ∪ B = Set.univ := by
          ext w
          simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_ofPred_eq]
          exact le_total _ _
        rw [← continuousOn_univ, ← hcov]
        apply ContinuousOn.union_of_isClosed _ _ hA_closed hB_closed
        · exact hf₁_cont.continuousOn.congr (fun w hw => by simp [Φ, show m w.2 ≤ 1 - (w.1 : ℝ) / 2 from hw])
        · exact hf₂_cont.continuousOn.congr (fun w hw => by
            by_cases hle : m w.2 ≤ 1 - (w.1 : ℝ) / 2
            · simp only [Φ, hle, ↓reduceIte]; exact h_agree w ⟨hle, hw⟩
            · simp only [Φ, hle, ↓reduceIte])
      refine ⟨⟨⟨⟨Φ, hΦ_cont⟩, ?_, ?_⟩, ?_⟩⟩
      · intro u
        have hle : m u ≤ 1 - ((0 : I) : ℝ) / 2 := by simpa using hm_le_one u
        change Φ (0, u) = p u
        simp only [Φ, hle, ↓reduceIte, f₁]
        have hres : rescale (0, u) = u := by
          ext i
          rw [hrescale_val 0 u hle i]
          simp
        rw [hres, H.apply_zero]
        rfl
      · intro u
        change Φ (1, u) = H (clampI (2 * (1 - m u)), x)
        by_cases hle : m u ≤ 1 - ((1 : I) : ℝ) / 2
        · simp only [Φ, hle, ↓reduceIte, f₁]
          have hle' : m u ≤ 1 / 2 := by
            have h1 : ((1 : I) : ℝ) = 1 := rfl
            rw [h1] at hle; linarith
          have hcl1 : clampI (2 * (1 - m u)) = 1 := by
            apply Subtype.ext
            exact congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one (by linarith))
          rw [hcl1, H.apply_one, H.apply_one]
          rfl
        · simp only [Φ, hle, ↓reduceIte, f₂]
      · intro s u hu
        have hm1 : m u = 1 := (hm_eq_one_iff u).mpr hu
        have hcl0 : clampI (2 * (1 - m u)) = 0 := by
          apply Subtype.ext; simp [clampI, hm1]
        change Φ (s, u) = p u
        by_cases hle : m u ≤ 1 - (s : ℝ) / 2
        · have hs0 : s = 0 := by
            apply Subtype.ext
            have h0 : ((0 : I) : ℝ) = 0 := rfl
            rw [h0]
            linarith [s.2.1]
          rw [hs0]
          have hle0 : m u ≤ 1 - ((0 : I) : ℝ) / 2 := by simpa using hm_le_one u
          simp only [Φ, hle0, ↓reduceIte, f₁]
          have hres : rescale (0, u) = u := by
            ext i; rw [hrescale_val 0 u hle0 i]; simp
          rw [hres, H.apply_zero]
          rfl
        · simp only [Φ, hle, ↓reduceIte, f₂, hcl0, H.apply_zero]
          exact (p.2 u hu).symm
    refine ⟨fun a b => ?_⟩
    refine Quotient.inductionOn₂' a b (fun p₁ p₂ => ?_)
    exact Quotient.sound ((hhom_q₀ p₁).trans (hhom_q₀ p₂).symm)

end OMA.S_mo_222571.Proof

theorem OMA.solution : type_of% @OMA.S_mo_222571.main := by
  have : ContractibleSpace OMA.S_mo_222571.H3Quotient :=
    OMA.S_mo_222571.Proof.contractibleSpace_H3Quotient
  exact ⟨this, fun n x =>
    OMA.S_mo_222571.Proof.subsingleton_homotopyGroup_of_contractible n x⟩
