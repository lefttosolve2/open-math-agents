import OMAStatements.S_mo_107468
import Mathlib

-- Problem: mo-107468
-- Upstream: https://mathoverflow.net/questions/107468
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_107468
open OMA.S_mo_107468
variable {n : ℕ}

noncomputable def liftV : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm

lemma met (v w : Fin n → ℂ) :
    stdMetric v w = (inner ℂ (liftV v) (liftV w)).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  change _ = (w i * (starRingEnd ℂ) (v i)).re
  simp
  ring

lemma ns (v : Fin n → ℂ) : stdNormSq v = ‖liftV v‖ ^ 2 := by
  rw [stdNormSq, met, inner_self_eq_norm_sq_to_K]
  simp [sq]

lemma cs (v w : Fin n → ℂ) :
    stdMetric v w ^ 2 + stdSymp v w ^ 2 ≤ stdNormSq v * stdNormSq w := by
  have hs : stdSymp v w = (inner ℂ (liftV v) (liftV w)).im := by
    rw [PiLp.inner_apply, Complex.im_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply]
    change _ = (w i * (starRingEnd ℂ) (v i)).im
    simp
    ring
  rw [met, hs, ns, ns, ← mul_pow, sq, sq, ← Complex.normSq_apply,
    Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2

lemma bounds (v w : Fin n → ℂ) :
    stdSymp v w ≤ areaDensity v w ∧ areaDensity v w ≤ energyDensity v w := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith [cs v w])
  · apply Real.sqrt_le_iff.mpr
    unfold energyDensity
    constructor
    · rw [ns, ns]
      positivity
    · nlinarith [sq_nonneg (stdNormSq v - stdNormSq w), sq_nonneg (stdMetric v w)]

lemma energy (v w : Fin n → ℂ) :
    energyDensity v w = stdSymp v w + stdNormSq (v + stdJ w) / 2 := by
  unfold energyDensity stdNormSq stdMetric stdSymp
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [stdJ]
  ring

lemma eqcase (v w : Fin n → ℂ) :
    (stdSymp v w = areaDensity v w ∧ areaDensity v w = energyDensity v w) ↔
      v + stdJ w = 0 := by
  have he := energy v w
  rw [ns] at he
  constructor
  · intro h
    have hz : ‖liftV (v + stdJ w)‖ ^ 2 = 0 := by linarith [h.1, h.2]
    simpa only [sq_eq_zero_iff, norm_eq_zero, EmbeddingLike.map_eq_zero_iff] using hz
  · intro h
    rw [h, map_zero, norm_zero] at he
    obtain ⟨a,b⟩ := bounds v w
    constructor <;> linarith

lemma conf (v w : Fin n → ℂ) (h : v + stdJ w = 0) :
    stdNormSq v = stdNormSq w ∧ stdMetric v w = 0 ∧ areaDensity v w = stdNormSq v := by
  have he := ((eqcase v w).mpr h).2
  have hv : v = -stdJ w := eq_neg_of_add_eq_zero_left h
  have hn : stdNormSq v = stdNormSq w := by
    unfold stdNormSq stdMetric
    rw [hv]
    apply Finset.sum_congr rfl
    intro i _
    simp [stdJ]
    ring
  refine ⟨hn, ?_, ?_⟩
  · rw [hv]
    apply Finset.sum_eq_zero
    intro i _
    simp [stdJ]
    ring
  · rw [he, energyDensity, hn]
    ring

lemma rot (v w : Fin n → ℂ) (h : v + stdJ w = 0) : w = Complex.I • v := by
  rw [eq_neg_of_add_eq_zero_left h]
  funext i
  simp [stdJ, ← mul_assoc]

variable {u : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ} {Ω : Set (ℝ × ℝ)}

lemma regular (h : partialS u p + stdJ (partialT u p) = 0)
    (hne : fderiv ℝ u p ≠ 0) :
    Function.Injective (fderiv ℝ u p) ∧ 0 < stdNormSq (partialS u p) := by
  have hd (a : ℝ × ℝ) :
      fderiv ℝ u p a = Complex.equivRealProdCLM.symm a • partialS u p := by
    calc
      _ = fderiv ℝ u p (a.1 • ((1,0) : ℝ × ℝ) + a.2 • ((0,1) : ℝ × ℝ)) := by simp
      _ = a.1 • partialS u p + a.2 • partialT u p := by rw [map_add, map_smul, map_smul]; rfl
      _ = _ := by
        rw [rot _ _ h, Complex.equivRealProdCLM_symm_apply, add_smul, mul_smul]
        funext i
        simp [Complex.real_smul]
  have hv : partialS u p ≠ 0 := by
    intro hz
    apply hne
    apply ContinuousLinearMap.ext
    intro a
    rw [hd, hz, smul_zero]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    rw [hd, smul_eq_zero] at ha
    exact Complex.equivRealProdCLM.symm.injective ((ha.resolve_right hv).trans (map_zero _).symm)
  · rw [ns]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun e => hv (liftV.injective
      (e.trans (map_zero _).symm))))

lemma d2 (hu : ContDiffAt ℝ 2 u p) :
    DifferentiableAt ℝ (partialS u) p ∧ DifferentiableAt ℝ (partialT u) p ∧
    partialT (partialS u) p = partialS (partialT u) p := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have H (a : ℝ × ℝ) := hd.hasFDerivAt.clm_apply (hasFDerivAt_const a p (𝕜 := ℝ))
  refine ⟨(H (1,0)).differentiableAt, (H (0,1)).differentiableAt, ?_⟩
  unfold partialT partialS
  rw [(H (1,0)).fderiv, (H (0,1)).fderiv]
  simpa using hu.isSymmSndFDerivAt (by simp) (0,1) (1,0)

lemma harmonic (ho : IsOpen Ω) (hu : ContDiffAt ℝ 2 u p)
    (hj : IsJHolomorphic u Ω) (hp : p ∈ Ω) : laplacian u p = 0 := by
  obtain ⟨hs, _, hm⟩ := d2 hu
  have he : partialT u =ᶠ[nhds p] Complex.I • partialS u :=
    Filter.eventually_of_mem (ho.mem_nhds hp) fun q hq => rot _ _ (hj q hq)
  have hd : fderiv ℝ (partialT u) p = Complex.I • fderiv ℝ (partialS u) p :=
    he.fderiv_eq.trans (hs.hasFDerivAt.const_smul Complex.I).fderiv
  have ht : partialT (partialT u) p = Complex.I • partialT (partialS u) p := by
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (Fin n → ℂ) => L (0,1)) hd
  rw [laplacian, ht, hm]
  change partialS (partialS u) p + Complex.I • (fderiv ℝ (partialT u) p (1,0)) = 0
  rw [hd, smul_apply, smul_smul, Complex.I_mul_I]
  simp [partialS]

lemma dmet {v : ℝ × ℝ → Fin n → ℂ} (hv : DifferentiableAt ℝ v p)
    (hu : DifferentiableAt ℝ u p) :
    DifferentiableAt ℝ (fun q => stdMetric (v q) (u q)) p ∧
    ∀ a, fderiv ℝ (fun q => stdMetric (v q) (u q)) p a =
      stdMetric (v p) (fderiv ℝ u p a) + stdMetric (fderiv ℝ v p a) (u p) := by
  have H := Complex.reCLM.hasFDerivAt.comp p
    (HasFDerivAt.inner ℂ (liftV.toContinuousLinearMap.hasFDerivAt.comp p hv.hasFDerivAt)
      (liftV.toContinuousLinearMap.hasFDerivAt.comp p hu.hasFDerivAt))
  simp only [met]
  refine ⟨H.differentiableAt, fun a => ?_⟩
  have E := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L a) H.fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, Complex.reCLM_apply, Complex.add_re] at E
  exact E

lemma radial {χ : ℝ → ℝ} (hc : ContDiff ℝ 1 χ)
    (hu : DifferentiableAt ℝ u p) (a : ℝ × ℝ)
    {v : ℝ × ℝ → Fin n → ℂ} (hv : DifferentiableAt ℝ v p) (he : fderiv ℝ u p a = v p) :
    fderiv ℝ (fun q => χ (stdNormSq (u q)) * stdMetric (v q) (u q)) p a =
      χ (stdNormSq (u p)) * (stdNormSq (v p) + stdMetric (fderiv ℝ v p a) (u p)) +
      2 * deriv χ (stdNormSq (u p)) * stdMetric (v p) (u p) ^ 2 := by
  have hn : DifferentiableAt ℝ (fun q => stdNormSq (u q)) p := (dmet hu hu).1
  have H := ((hc.differentiable (by simp) (stdNormSq (u p))).hasDerivAt.comp_hasFDerivAt
    p hn.hasFDerivAt)
  have hc' : fderiv ℝ (fun q => χ (stdNormSq (u q))) p =
      deriv χ (stdNormSq (u p)) • fderiv ℝ (fun q => stdNormSq (u q)) p := H.fderiv
  have hdiff : DifferentiableAt ℝ (fun q => χ (stdNormSq (u q))) p := H.differentiableAt
  have hsym : stdMetric (u p) (v p) = stdMetric (v p) (u p) := by
    simp [stdMetric, mul_comm]
  rw [fderiv_fun_mul hdiff (dmet hv hu).1, hc']
  simp only [smul_apply, add_apply, smul_eq_mul, stdNormSq,
    (dmet hv hu).2, (dmet hu hu).2, he, hsym]
  ring

lemma proj (v w z : Fin n → ℂ) (h : v + stdJ w = 0) :
    stdMetric v z ^ 2 + stdMetric w z ^ 2 ≤ stdNormSq z * areaDensity v w := by
  have hw : stdMetric w z = stdSymp v z := by
    rw [rot _ _ h]
    unfold stdMetric stdSymp
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  rw [hw, (conf _ _ h).2.2, mul_comm]
  exact cs v z

lemma cancel (v w z : Fin n → ℂ) (h : v + w = 0) :
    stdMetric v z + stdMetric w z = 0 := by
  rw [eq_neg_of_add_eq_zero_left h]
  simp [stdMetric, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  ring

noncomputable def Z := Complex.equivRealProdCLM.symm

lemma cuspD (x a : ℝ × ℝ) (i : Fin 2) :
    fderiv ℝ cuspCurve x a i =
      (if i = 0 then 2 * Z x else 3 * Z x ^ 2) * Z a := by
  let L := Z.toContinuousLinearMap
  have H : HasFDerivAt cuspCurve (ContinuousLinearMap.pi (fun j : Fin 2 =>
      if j = 0 then (2 * Z x) • L else (3 * Z x ^ 2) • L)) x := by
    apply hasFDerivAt_pi.mpr
    intro j
    by_cases hj : j = 0
    · simp only [cuspCurve, hj, ↓reduceIte]
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using!
        (L.hasFDerivAt (x := x)).pow 2
    · simp only [cuspCurve, hj, ↓reduceIte]
      simpa only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat] using!
        (L.hasFDerivAt (x := x)).pow 3
  rw [H.fderiv]
  by_cases hi : i = 0 <;> simp [hi, L]

lemma cuspH : IsJHolomorphic cuspCurve Set.univ := by
  intro x _
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, partialS, partialT, stdJ, cuspD]
  have h1 : Z (1,0) = 1 := by rfl
  have h2 : Z (0,1) = Complex.I := by rfl
  rw [h1, h2, mul_one, mul_left_comm, Complex.I_mul_I]
  simp

lemma cuspN (x : ℝ × ℝ) :
    areaDensity (partialS cuspCurve x) (partialT cuspCurve x) =
      4 * (x.1 ^ 2 + x.2 ^ 2) + 9 * (x.1 ^ 2 + x.2 ^ 2) ^ 2 ∧
    stdNormSq (cuspCurve x) = (x.1 ^ 2 + x.2 ^ 2) ^ 2 + (x.1 ^ 2 + x.2 ^ 2) ^ 3 := by
  rw [(conf _ _ (cuspH x trivial)).2.2]
  have hn (v : Fin 2 → ℂ) : stdNormSq v = Complex.normSq (v 0) + Complex.normSq (v 1) := by
    simp [stdNormSq, stdMetric, Fin.sum_univ_two, Complex.normSq_apply]
  have hz : Complex.normSq (Z x) = x.1 ^ 2 + x.2 ^ 2 := by
    simp [Complex.normSq_apply, Z, sq]
  rw [hn, hn]
  constructor
  · have h1 : Z (1,0) = 1 := by rfl
    norm_num [partialS, cuspD, h1, map_mul, map_pow, hz]
  · change Complex.normSq (Z x ^ 2) + Complex.normSq (Z x ^ 3) = _
    rw [map_pow, map_pow, hz]

lemma cuspC : ContDiff ℝ 2 cuspCurve := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i = 0
  · simp only [cuspCurve, h, ↓reduceIte]
    exact Z.contDiff.pow 2
  · simp only [cuspCurve, h, ↓reduceIte]
    exact Z.contDiff.pow 3

end OMA.Aux_mo_107468

open OMA.S_mo_107468 OMA.Aux_mo_107468

theorem OMA.solution : type_of% @OMA.S_mo_107468.main := by
  refine ⟨?_, ?_, ?_, ?_, cuspC, cuspH, ?_, ?_, cuspN, ?_⟩
  · intro n v w
    refine ⟨?_, ?_, energy v w, (bounds v w).1, (bounds v w).2, eqcase v w⟩
    · simp [stdMetric, stdSymp, stdJ]
    · funext i
      simp [stdJ, ← mul_assoc]
  · intro n ι s w pts u v h hw he
    have H : (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i))) =
        ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [((eqcase _ _).mpr (h (pts i) trivial)).1]
    refine ⟨H, ?_⟩
    rw [H, he]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bounds _ _).1 (hw i hi)
  · intro n Ω u ho hu hj p hp
    have h := hj p hp
    have hc := conf _ _ h
    exact ⟨harmonic ho (hu.contDiffAt (ho.mem_nhds hp)) hj hp, hc.1, hc.2.1, regular h⟩
  · intro n Ω u χ ho hu hj hc hd Fs Ft p hp
    have h := hj p hp
    have h2 := hu.contDiffAt (ho.mem_nhds hp)
    have h1 := h2.differentiableAt (by norm_num)
    obtain ⟨hs, ht, _⟩ := d2 h2
    have Hs := radial hc h1 (1,0) hs rfl
    have Ht := radial hc h1 (0,1) ht rfl
    have hm := cancel _ _ (u p) (harmonic ho h2 hj hp)
    have he := conf _ _ h
    have H : scalarPartialS Fs p + scalarPartialT Ft p =
        2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
        2 * deriv χ (stdNormSq (u p)) *
          (stdMetric (partialS u p) (u p) ^ 2 + stdMetric (partialT u p) (u p) ^ 2) := by
      unfold scalarPartialS scalarPartialT Fs Ft
      rw [Hs, Ht, he.2.2, he.1]
      change stdMetric (fderiv ℝ (partialS u) p (1,0)) (u p) +
        stdMetric (fderiv ℝ (partialT u) p (0,1)) (u p) = 0 at hm
      rw [eq_neg_of_add_eq_zero_left hm]
      ring
    refine ⟨H, ?_⟩
    rw [H]
    linarith only [mul_le_mul_of_nonpos_left (proj _ _ (u p) h) (hd (stdNormSq (u p)))]
  · funext i
    change (if i = 0 then (0 : ℂ) ^ 2 else 0 ^ 3) = 0
    simp
  · apply ContinuousLinearMap.ext
    intro a
    funext i
    rw [cuspD]
    have hz : Z (0,0) = 0 := rfl
    simp [hz]
  · refine ⟨fun r => 2 * r ^ 4 + 3 * r ^ 6, by norm_num, ?_, ?_⟩
    · intro r
      rw [show 2 * r * (4 * r ^ 2 + 9 * r ^ 4) =
          2 * ((4 : ℕ) * r ^ (4 - 1 : ℕ) * 1) + 3 * ((6 : ℕ) * r ^ (6 - 1 : ℕ) * 1) by
            norm_num; ring]
      exact (((hasDerivAt_id' r).pow 4).const_mul 2).add
        (((hasDerivAt_id' r).pow 6).const_mul 3)
    · intro R hR
      exact ⟨rfl, by linarith [show 0 < R ^ 6 by positivity],
        by linarith [show 0 < R ^ 6 by positivity, show 0 < R ^ 4 by positivity]⟩
