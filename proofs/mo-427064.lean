import OMAStatements.S_mo_427064
import Mathlib

-- Credit: @treybeathard-jpg

namespace OMA.S_mo_427064

open Set Module
open scoped ContDiff

section Homogeneity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem linear_of_pos_homogeneous (P : E → E) (hP : DifferentiableAt ℝ P 0)
    (hhom : ∀ a : ℝ, 0 < a → ∀ v : E, P (a • v) = a • P v) :
    ∀ v, P v = fderiv ℝ P 0 v := by
  have hzero : P 0 = 0 := by
    have h := hhom 2 (by norm_num) 0
    simp only [smul_zero, two_smul] at h
    exact add_left_cancel (show P 0 + P 0 = P 0 + 0 by simpa only [add_zero] using h.symm)
  intro v
  have hray : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hline : HasDerivAt (fun t : ℝ => P (t • v)) (fderiv ℝ P 0 v) 0 :=
    hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp)
  have hlin : HasDerivAt (fun t : ℝ => t • P v) (P v) 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (P v)
  have heq : EqOn (fun t : ℝ => t • P v) (fun t : ℝ => P (t • v)) (Ici 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with h | h
    · simp [← h, hzero]
    · exact (hhom t h v).symm
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
    (hlin.hasDerivWithinAt.congr heq.symm (heq self_mem_Ici).symm)
    hline.hasDerivWithinAt

private theorem odd_quadratic_zero (Q : E → E) (hQ : ContDiff ℝ 2 Q)
    (hhom : ∀ a : ℝ, 0 < a → ∀ v : E, Q (a • v) = a ^ 2 • Q v)
    (hodd : ∀ v : E, Q (-v) = -Q v) : ∀ v, Q v = 0 := by
  have hzero : Q 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    have hz : (2 : ℝ) • Q 0 = 0 := by
      rw [two_smul]
      simpa only [neg_add_cancel] using congrArg (· + Q 0) h
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  intro v
  let g (t : ℝ) := Q (t • v)
  let p (t : ℝ) := t ^ 2 • Q v
  let q (t : ℝ) := t ^ 2 • (-Q v)
  have hg : ContDiff ℝ 2 g := hQ.comp (contDiff_id.smul contDiff_const)
  have hp' : ContDiff ℝ 2 (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
  have hp : ContDiff ℝ 2 p := hp'.smul contDiff_const
  have hq : ContDiff ℝ 2 q := hp'.smul contDiff_const
  have hpos : EqOn g p (Ici 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with h | h
    · simp [g, p, ← h, hzero]
    · exact hhom t h v
  have hneg : EqOn g q (Iic 0) := by
    intro t ht
    rcases (mem_Iic.mp ht).eq_or_lt with h | h
    · simp [g, q, h, hzero]
    · change Q (t • v) = t ^ 2 • (-Q v)
      have h' := hhom (-t) (neg_pos.mpr h) (-v)
      simpa only [neg_smul, smul_neg, neg_neg, neg_sq, hodd] using h'
  have heq₁ := iteratedDerivWithin_congr (n := 2) hpos self_mem_Ici
  have heq₂ := iteratedDerivWithin_congr (n := 2) hneg self_mem_Iic
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hg.contDiffAt self_mem_Ici,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hp.contDiffAt self_mem_Ici] at heq₁
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hg.contDiffAt self_mem_Iic,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hq.contDiffAt self_mem_Iic] at heq₂
  have h := heq₁.symm.trans heq₂
  change iteratedDeriv 2 (fun t : ℝ => t ^ 2 • Q v) 0 =
    iteratedDeriv 2 (fun t : ℝ => t ^ 2 • (-Q v)) 0 at h
  rw [iteratedDeriv_smul_const hp'.contDiffAt, iteratedDeriv_smul_const hp'.contDiffAt] at h
  norm_num [iteratedDeriv_fun_pow_zero, smul_neg] at h
  have hz : (2 : ℝ) • ((2 : ℝ) • Q v) = 0 := by
    rw [two_smul]
    simpa only [neg_add_cancel] using congrArg (· + (2 : ℝ) • Q v) h
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left
    (by norm_num)

end Homogeneity

section Reflections

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem eigen_on_nonisotropic (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (T : E →ₗ[ℝ] E) (hT : ∀ L : E ≃ₗ[ℝ] E, (∀ v w, B (L v) (L w) = B v w) →
      ∀ v, T (L v) = L (T v)) (x : E) (hx : B x x ≠ 0) :
    ∃ c : ℝ, T x = c • x := by
  let f : Module.Dual ℝ E := (2 / B x x) • B x
  have hf : f x = 2 := by simp [f, div_mul_cancel₀ _ hx]
  let L := Module.reflection hf
  have hL (v w : E) : B (L v) (L w) = B v w := by
    simp only [L, Module.reflection_apply, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, f]
    rw [hB.eq v x]
    field_simp
    ring
  have he := hT L hL x
  rw [show L x = -x from Module.reflection_apply_self hf, map_neg,
    show L (T x) = T x - f (T x) • x from Module.reflection_apply (T x) hf] at he
  refine ⟨f (T x) / 2, ?_⟩
  have htwo : (2 : ℝ) • T x = f (T x) • x := by
    rw [two_smul]
    have hh : -T x + f (T x) • x = T x := eq_sub_iff_add_eq.mp he
    calc
      T x + T x = T x + (-T x + f (T x) • x) := by rw [hh]
      _ = f (T x) • x := by abel
  calc
    T x = (2 : ℝ)⁻¹ • ((2 : ℝ) • T x) := by simp [smul_smul]
    _ = (f (T x) / 2) • x := by rw [htwo, smul_smul, div_eq_mul_inv, mul_comm]

variable [FiniteDimensional ℝ E]

private theorem centralizer_scalar (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (hB' : B.Nondegenerate) (T : E →ₗ[ℝ] E)
    (hT : ∀ L : E ≃ₗ[ℝ] E, (∀ v w, B (L v) (L w) = B v w) → ∀ v, T (L v) = L (T v)) :
    ∃ c : ℝ, ∀ v, T v = c • v := by
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) (LinearMap.BilinForm.isSymm_iff.mp hB)
  have hnon (i : Fin (finrank ℝ E)) : B (b i) (b i) ≠ 0 :=
    LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hb hB' i
  choose c hc using fun i => eigen_on_nonisotropic B hB T hT (b i) (hnon i)
  have hall (i j : Fin (finrank ℝ E)) : c i = c j := by
    by_cases hij : i = j
    · simp [hij]
    have hform (t : ℝ) : B (b i + t • b j) (b i + t • b j) =
        B (b i) (b i) + t ^ 2 * B (b j) (b j) := by
      simp [map_add, map_smul, hb hij, hb (Ne.symm hij), pow_two, mul_assoc]
    obtain ⟨t, ht, hx⟩ : ∃ t : ℝ, t ≠ 0 ∧ B (b i + t • b j) (b i + t • b j) ≠ 0 := by
      by_cases h : B (b i) (b i) + B (b j) (b j) = 0
      · refine ⟨2, by norm_num, ?_⟩
        rw [hform]
        intro h'
        apply hnon j
        linarith
      · refine ⟨1, by norm_num, ?_⟩
        simpa only [hform, one_pow, one_mul] using h
    obtain ⟨d, hd⟩ := eigen_on_nonisotropic B hB T hT _ hx
    rw [map_add, map_smul, hc, hc] at hd
    have hi := congrArg (fun w => b.repr w i) hd
    have hj := congrArg (fun w => b.repr w j) hd
    simp [map_add, map_smul, hij, Ne.symm hij] at hi hj
    exact hi.trans ((mul_left_cancel₀ ht (hj.trans (mul_comm d t))).symm)
  rcases isEmpty_or_nonempty (Fin (finrank ℝ E)) with hempty | ⟨⟨i⟩⟩
  · use 0
    have he : T = 0 := b.ext fun j => isEmptyElim j
    simp [he]
  · use c i
    have he : T = c i • LinearMap.id := b.ext fun j => by simp [hc j, hall j i]
    rw [he]
    simp

end Reflections


section Classification

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def flatJet (J : MetricJet E) : MetricJet E :=
  { J with
    christoffel := 0
    christoffel_symmetric := by simp }

private theorem flatten_change (J : MetricJet E) :
    JetChange J (flatJet J) (LinearEquiv.refl ℝ E) J.christoffel := by
  refine ⟨J.christoffel_symmetric, fun _ _ => rfl, ?_⟩
  intro v w
  simp [flatJet]

private theorem flat_change (J K : MetricJet E) (L : E ≃ₗ[ℝ] E)
    (hL : MetricCongruence J K L) :
    JetChange (flatJet J) (flatJet K) L 0 := by
  exact ⟨by simp, hL, by simp [flatJet]⟩

private theorem neg_congr (J : MetricJet E) : MetricCongruence J J (LinearEquiv.neg ℝ) := by
  intro v w
  simp [LinearEquiv.neg_apply]

private theorem fixed_neg_zero {x : E} (h : x = -x) : x = 0 := by
  have hzero : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    simpa only [neg_add_cancel] using congrArg (· + x) h
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

private theorem bare_zero (f : MetricJet E → E × E × E) (hf : BareNatural f) :
    ∀ J, f J = (0, 0, 0) := by
  intro J
  set K := flatJet J
  have h := hf K K (LinearEquiv.neg ℝ) 0 (flat_change J J _ (neg_congr J))
  have hv : (f K).1 = 0 := fixed_neg_zero (by simpa using congrArg Prod.fst h)
  have hp : (f K).2.1 = 0 := fixed_neg_zero (by simpa using congrArg (Prod.fst ∘ Prod.snd) h)
  have hz : (f K).2.2 = 0 := fixed_neg_zero (by simpa using congrArg (Prod.snd ∘ Prod.snd) h)
  have hK := hf J K (LinearEquiv.refl ℝ E) J.christoffel (flatten_change J)
  have hjv : (f J).1 = 0 := (by simpa using congrArg Prod.fst hK.symm : (f J).1 = (f K).1).trans hv
  have hjp : (f J).2.1 = 0 :=
    (by simpa using congrArg (Prod.fst ∘ Prod.snd) hK.symm : (f J).2.1 = (f K).2.1).trans hp
  have hjz : (f J).2.2 = 0 := by
    have h' := congrArg (fun z => z.2.2) hK
    simpa [hjv, hz] using h'.symm
  exact Prod.ext hjv (Prod.ext hjp hjz)

end Classification

section SmoothClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem flat_scalar (f : MetricJet E → E → E × E) (hf : SprayNatural f)
    (hh : SprayHomogeneous f) (hs : ∀ J, ContDiff ℝ 2 (f J)) (J : MetricJet E) :
    ∃ c : ℝ, ∀ v, f (flatJet J) v = (c • v, 0) := by
  let K := flatJet J
  let P (v : E) := (f K v).1
  let Q (v : E) := (f K v).2
  have hPc : ContDiff ℝ 2 P := (hs K).fst
  have hQc : ContDiff ℝ 2 Q := (hs K).snd
  have hQodd (v : E) : Q (-v) = -Q v := by
    have h := hf K K (LinearEquiv.neg ℝ) 0 (flat_change J J _ (neg_congr J)) v
    simpa only [Q, LinearEquiv.neg_apply, LinearMap.zero_apply, add_zero] using congrArg Prod.snd h
  have hP (v : E) : P v = fderiv ℝ P 0 v :=
    linear_of_pos_homogeneous P (hPc.contDiffAt.differentiableAt (by norm_num))
      (fun a ha v => congrArg Prod.fst (hh K v a ha)) v
  have hQ (v : E) : Q v = 0 :=
    odd_quadratic_zero Q hQc (fun a ha v => congrArg Prod.snd (hh K v a ha)) hQodd v
  let T := (fderiv ℝ P 0).toLinearMap
  have hT (L : E ≃ₗ[ℝ] E) (hL : MetricCongruence J J L) (v : E) :
      T (L v) = L (T v) := by
    change fderiv ℝ P 0 (L v) = L (fderiv ℝ P 0 v)
    rw [← hP, ← hP]
    exact congrArg Prod.fst (hf K K L 0 (flat_change J J L hL) v)
  obtain ⟨c, hc⟩ := centralizer_scalar J.metric J.symmetric J.nondegenerate T hT
  exact ⟨c, fun v => Prod.ext ((hP v).trans (hc v)) (hQ v)⟩

private theorem classify (f : MetricJet E → E → E × E) :
    (SprayNatural f ∧ SprayHomogeneous f ∧ ∀ J, ContDiff ℝ 2 (f J)) ↔
      ∃ c : MetricJet E → ℝ, MetricInvariant c ∧
        ∀ J v, f J v = (c J • v, -(c J • J.christoffel v v)) := by
  constructor
  · rintro ⟨hf, hh, hs⟩
    by_cases hE : ∃ v : E, v ≠ 0
    · obtain ⟨z, hz⟩ := hE
      choose c hc using flat_scalar f hf hh hs
      refine ⟨c, ?_, ?_⟩
      · intro J K L hL
        have h := hf (flatJet J) (flatJet K) L 0 (flat_change J K L hL) z
        rw [hc, hc] at h
        have hs : c K • L z = c J • L z := by simpa using congrArg Prod.fst h
        rw [← sub_eq_zero]
        exact (smul_eq_zero.mp (show (c J - c K) • L z = 0 by rw [sub_smul, hs, sub_self])).resolve_right
          (fun hzero => hz (L.injective (hzero.trans (L.map_zero.symm))))
      · intro J v
        have h := hf J (flatJet J) (LinearEquiv.refl ℝ E) J.christoffel (flatten_change J) v
        simp only [LinearEquiv.refl_apply, hc, Prod.mk.injEq] at h
        refine Prod.ext h.1.symm ?_
        have hz := h.2.symm
        rw [← h.1, map_smul] at hz
        exact eq_neg_of_add_eq_zero_left hz
    · push Not at hE
      exact ⟨fun _ => 0, fun _ _ _ _ => rfl, fun J v => Prod.ext (by simp [hE]) (by simp [hE])⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨?_, ?_, ?_⟩
    · intro J K L H hJK v
      rw [h, h, ← hc J K L hJK.2.1, hJK.2.2, smul_sub]
      simp only [map_smul, map_neg, Prod.mk.injEq, true_and, neg_sub]
      abel
    · intro J v a _
      rw [h, h]
      simp only [Prod.mk.injEq, smul_neg, map_smul, LinearMap.smul_apply, smul_smul]
      constructor <;> module
    · intro J
      have hΓ : ContDiff ℝ 2 (fun v => J.christoffel v v) :=
        J.christoffel.toContinuousBilinearMap.contDiff.clm_apply contDiff_id
      have he : f J = fun v => (c J • v, -(c J • J.christoffel v v)) := funext (h J)
      rw [he]
      exact (contDiff_id.const_smul (c J)).prodMk (hΓ.const_smul (c J)).neg

end SmoothClassification


section MetricDerivatives

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem metric_jet_representation (B : LinearMap.BilinForm ℝ E)
    (hB' : B.Nondegenerate)
    (D : E →ₗ[ℝ] LinearMap.BilinForm ℝ E) (hD : ∀ u, (D u).IsSymm) :
    ∃! G : ConnectionCoefficients E,
      (∀ v w, G v w = G w v) ∧ ∀ u v w, D u v w = B (G u v) w + B (G u w) v := by
  let F (u v : E) : Module.Dual ℝ E := (2 : ℝ)⁻¹ • (D u v + D v u - (D.flip u).flip v)
  let G : ConnectionCoefficients E :=
    LinearMap.mk₂' ℝ ℝ (fun u v => (B.toDual hB').symm (F u v))
      (by intros; rw [← map_add]; congr 1; ext w; simp [F, LinearMap.flip_apply]; ring)
      (by intros; rw [← map_smul]; congr 1; ext w; simp [F, LinearMap.flip_apply]; ring)
      (by intros; rw [← map_add]; congr 1; ext w; simp [F, LinearMap.flip_apply]; ring)
      (by intros; rw [← map_smul]; congr 1; ext w; simp [F, LinearMap.flip_apply]; ring)
  have hg (u v w : E) :
      B (G u v) w = (D u v w + D v u w - D w u v) / 2 := by
    simp only [G, LinearMap.mk₂'_apply, LinearMap.BilinForm.apply_toDual_symm_apply,
      F, LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      smul_eq_mul]
    ring
  have hsymm (u v : E) : G u v = G v u := by
    apply (B.toDual hB').injective
    ext w
    simp only [LinearMap.BilinForm.toDual_def, hg, (hD w).eq u v]
    ring
  refine ⟨G, ⟨hsymm, ?_⟩, ?_⟩
  · intro u v w
    rw [hg, hg, (hD u).eq w v]
    ring
  · rintro A ⟨ha, hD'⟩
    apply LinearMap.ext₂
    intro u v
    apply (B.toDual hB').injective
    ext w
    simp only [LinearMap.BilinForm.toDual_def, hg]
    have h₁ := hD' u v w
    have h₂ := hD' v u w
    have h₃ := hD' w u v
    rw [ha v u] at h₂
    rw [ha w u, ha w v] at h₃
    linarith

end MetricDerivatives

section Degenerate

open Filter Topology

private theorem degeneracy :
    ¬ ∃ f : ℝ × ℝ → ℝ, ContinuousAt f (0, 1) ∧
      ∀ g : ℝ, 0 < g → f (g, 1) = -(2 * g)⁻¹ := by
  rintro ⟨f, hf, he⟩
  have hpair : Continuous (fun t : ℝ => (t, (1 : ℝ))) := continuous_id.prodMk continuous_const
  have h : Tendsto (fun t : ℝ => f (t, 1)) (𝓝[>] (0 : ℝ)) (𝓝 (f (0, 1))) :=
    ((hf.comp_of_eq (hpair.continuousAt (x := (0 : ℝ))) rfl)).mono_left nhdsWithin_le_nhds
  have hfin : Tendsto (fun t : ℝ => -(f (t, 1)) * 2) (𝓝[>] (0 : ℝ)) (𝓝 (-(f (0, 1)) * 2)) :=
    h.neg.mul_const 2
  have hinf : Tendsto (fun t : ℝ => -(f (t, 1)) * 2) (𝓝[>] (0 : ℝ)) atTop := by
    apply tendsto_inv_nhdsGT_zero.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [he t ht, neg_neg, mul_inv]
    ring
  exact not_tendsto_nhds_of_tendsto_atTop hinf _ hfin

end Degenerate


section RawChange

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]


private theorem raw_change_iff (J K : MetricJet E) (L : E ≃ₗ[ℝ] E)
    (H : ConnectionCoefficients E) (hH : ∀ u v, H u v = H v u)
    (hL : MetricCongruence J K L) :
    (∀ u v w,
      metricDerivative K (L u) (L v) (L w) =
        metricDerivative J u v w - K.metric (H u v) (L w) - K.metric (H u w) (L v)) ↔
      JetChange J K L H := by
  constructor
  · intro h
    refine ⟨hH, hL, fun u v => (K.metric.toDual K.nondegenerate).injective ?_⟩
    ext w
    obtain ⟨z, rfl⟩ := L.surjective w
    simp only [LinearMap.BilinForm.toDual_def, map_sub, LinearMap.sub_apply]
    rw [hL (J.christoffel u v) z]
    have hu := h u v z
    have hv := h v u z
    have hz := h z u v
    unfold metricDerivative at hu hv hz
    rw [K.christoffel_symmetric (L v) (L u), J.christoffel_symmetric v u, hH v u] at hv
    rw [K.christoffel_symmetric (L z) (L u), K.christoffel_symmetric (L z) (L v),
      J.christoffel_symmetric z u, J.christoffel_symmetric z v, hH z u, hH z v] at hz
    linarith
  · intro h u v w
    unfold metricDerivative
    rw [h.2.2 u v, h.2.2 u w]
    simp only [map_sub, LinearMap.sub_apply]
    rw [hL (J.christoffel u v) w, hL (J.christoffel u w) v]
    ring

end RawChange

section Normalized

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem normalized (f : MetricJet E → E → E × E) :
    (SprayNatural f ∧ SprayHomogeneous f ∧ (∀ J, ContDiff ℝ 2 (f J)) ∧
      ∀ J v, (f J v).1 = v) ↔ ∀ J v, f J v = (v, -J.christoffel v v) := by
  constructor
  · rintro ⟨hn, hh, hs, hv⟩
    obtain ⟨c, _, he⟩ := (classify f).1 ⟨hn, hh, hs⟩
    intro J v
    have hscalar : c J • v = v := (congrArg Prod.fst (he J v)).symm.trans (hv J v)
    rw [he, hscalar, ← map_smul, hscalar]
  · intro he
    obtain ⟨hn, hh, hs⟩ := (classify f).2
      ⟨fun _ => 1, fun _ _ _ _ => rfl, fun J v => by simpa only [one_smul] using he J v⟩
    exact ⟨hn, hh, hs, fun J v => congrArg Prod.fst (he J v)⟩

end Normalized


section Realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem realize_coordinate_jet (L : E ≃ₗ[ℝ] E) (H : ConnectionCoefficients E)
    (hsym : ∀ x y, H x y = H y x) :
    ∃ e : OpenPartialHomeomorph E E,
      (0 : E) ∈ e.source ∧ e 0 = 0 ∧ ContDiff ℝ 2 e ∧ ContDiffAt ℝ 2 e.symm 0 ∧
        ∀ x y, fderiv ℝ e x y = L y + H x y := by
  let A := L.toContinuousLinearEquiv
  let B := H.toContinuousBilinearMap
  let f (x : E) := A x + (2 : ℝ)⁻¹ • B x x
  have h0 : f 0 = 0 := by simp [f]
  have hf : ContDiff ℝ 2 f :=
    A.contDiff.add ((B.contDiff.clm_apply contDiff_id).const_smul (2 : ℝ)⁻¹)
  have hd (x : E) : HasFDerivAt f ((A : E →L[ℝ] E) + B x) x := by
    have h := A.hasFDerivAt.add ((B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_smul (2 : ℝ)⁻¹)
    convert h using 1
    · rfl
    · ext y
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, id_eq,
        ContinuousLinearEquiv.coe_coe]
      have hb : B y x = B x y := hsym y x
      rw [hb]
      module
  have hf0 : HasFDerivAt f (A : E →L[ℝ] E) 0 := by simpa using hd (0 : E)
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hf0 hn
  have he : (e : E → E) = f :=
    hf.contDiffAt.toOpenPartialHomeomorph_coe hf0 hn
  have hsource : (0 : E) ∈ e.source :=
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hf0 hn
  refine ⟨e, hsource, ?_, he.symm ▸ hf, ?_, ?_⟩
  · simpa only [he] using h0
  · have hs := hf.contDiffAt.to_localInverse hf0 hn
    change ContDiffAt ℝ 2 e.symm (f 0) at hs
    simpa only [h0] using hs
  · intro x y
    rw [he, (hd x).fderiv]
    rfl

end Realization

end OMA.S_mo_427064

open OMA.S_mo_427064

theorem OMA.solution : type_of% @OMA.S_mo_427064.main := by
  intro E _ _ _
  exact ⟨metric_jet_representation, raw_change_iff, realize_coordinate_jet, bare_zero, classify,
    normalized, degeneracy⟩
