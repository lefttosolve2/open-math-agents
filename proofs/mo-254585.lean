import OMAStatements.S_mo_254585
import Mathlib

open Set MeasureTheory
open scoped unitInterval

namespace OMA.W261

noncomputable def KK (l l' : ℝ) : ℝ := Real.sqrt (max (l' / l) (l / l'))

theorem KK_pos {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') : 0 < KK l l' :=
  Real.sqrt_pos.mpr (lt_max_of_lt_left (div_pos hl' hl))

theorem zeroData : ∃ v : OMA.S_mo_254585.H1Data, v.1 = 0 :=
  ⟨⟨0, fun φ _ _ _ => by simp⟩, rfl⟩

theorem res_nonneg (l : ℝ) (g : OMA.S_mo_254585.L2) (v : OMA.S_mo_254585.H1Data) :
    0 ≤ OMA.S_mo_254585.residual l g v := Real.sqrt_nonneg _

theorem res_le {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (g g' : OMA.S_mo_254585.L2)
    (v : OMA.S_mo_254585.H1Data) :
    OMA.S_mo_254585.residual l' g' v ≤
      KK l l' * (OMA.S_mo_254585.residual l g v + Real.sqrt l * ‖g - g'‖) := by
  unfold OMA.S_mo_254585.residual KK
  set A := ‖v.1.1 - g‖
  set A' := ‖v.1.1 - g'‖
  set B := ‖v.1.2‖
  set d := ‖g - g'‖
  have hA : 0 ≤ A := norm_nonneg _
  have hA' : 0 ≤ A' := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hAA : A' ≤ A + d := by
    have : v.1.1 - g' = (v.1.1 - g) + (g - g') := by abel
    rw [show A' = ‖v.1.1 - g'‖ from rfl, this]
    exact norm_add_le _ _
  set M := max (l' / l) (l / l')
  have hM1 : l' / l ≤ M := le_max_left _ _
  have hM2 : l / l' ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le (div_pos hl' hl) hM1
  have sl := Real.sq_sqrt hl.le
  have sl' := Real.sq_sqrt hl'.le
  have slp := Real.sqrt_pos.mpr hl
  have slp' := Real.sqrt_pos.mpr hl'
  set S := Real.sqrt ((Real.sqrt l * A) ^ 2 + ((Real.sqrt l)⁻¹ * B) ^ 2)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = (Real.sqrt l * A) ^ 2 + ((Real.sqrt l)⁻¹ * B) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hSA : Real.sqrt l * A ≤ S := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((Real.sqrt l)⁻¹ * B)])
  have key1 : (Real.sqrt l' * A') ^ 2 ≤ M * (Real.sqrt l * A') ^ 2 := by
    rw [mul_pow, mul_pow, sl, sl']
    have : l' ≤ M * l := by rwa [div_le_iff₀ hl] at hM1
    nlinarith [sq_nonneg A']
  have key2 : ((Real.sqrt l')⁻¹ * B) ^ 2 ≤ M * ((Real.sqrt l)⁻¹ * B) ^ 2 := by
    rw [mul_pow, mul_pow, inv_pow, inv_pow, sl, sl']
    have h1 : l ≤ M * l' := by rwa [div_le_iff₀ hl'] at hM2
    have h2 : l'⁻¹ ≤ M * l⁻¹ := by
      have e : l'⁻¹ = (l / l') * l⁻¹ := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right hM2 (inv_nonneg.mpr hl.le)
    nlinarith [sq_nonneg B]
  have key3 : (Real.sqrt l * A') ^ 2 + ((Real.sqrt l)⁻¹ * B) ^ 2 ≤
      (S + Real.sqrt l * d) ^ 2 := by
    have h1 : Real.sqrt l * A' ≤ Real.sqrt l * A + Real.sqrt l * d := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hAA slp.le
    have h2 : 0 ≤ Real.sqrt l * A' := by positivity
    have h3 : 0 ≤ Real.sqrt l * d := by positivity
    have h4 : 0 ≤ Real.sqrt l * A := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hSA h3]
  have hsum : (Real.sqrt l' * A') ^ 2 + ((Real.sqrt l')⁻¹ * B) ^ 2 ≤
      (Real.sqrt M * (S + Real.sqrt l * d)) ^ 2 := by
    rw [show (Real.sqrt M * (S + Real.sqrt l * d)) ^ 2 = M * (S + Real.sqrt l * d) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hMpos.le]]
    nlinarith [mul_le_mul_of_nonneg_left key3 hMpos.le]
  calc Real.sqrt ((Real.sqrt l' * A') ^ 2 + ((Real.sqrt l')⁻¹ * B) ^ 2)
      ≤ Real.sqrt ((Real.sqrt M * (S + Real.sqrt l * d)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt M * (S + Real.sqrt l * d) := Real.sqrt_sq (by positivity)

theorem side_nonneg (l : ℝ) (g : OMA.S_mo_254585.L2) : 0 ≤ OMA.S_mo_254585.side l g := by
  unfold OMA.S_mo_254585.side
  obtain ⟨v, -⟩ := zeroData
  exact le_csInf ⟨_, ⟨v, rfl⟩⟩ (by rintro _ ⟨w, rfl⟩; exact res_nonneg _ _ _)

theorem side_le_res (l : ℝ) (g : OMA.S_mo_254585.L2) (v : OMA.S_mo_254585.H1Data) :
    OMA.S_mo_254585.side l g ≤ OMA.S_mo_254585.residual l g v :=
  csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact res_nonneg _ _ _⟩ ⟨v, rfl⟩

theorem side_le {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (g g' : OMA.S_mo_254585.L2) :
    OMA.S_mo_254585.side l' g' ≤
      KK l l' * (OMA.S_mo_254585.side l g + Real.sqrt l * ‖g - g'‖) := by
  have hK := KK_pos hl hl'
  have : OMA.S_mo_254585.side l' g' / KK l l' - Real.sqrt l * ‖g - g'‖ ≤
      OMA.S_mo_254585.side l g := by
    unfold OMA.S_mo_254585.side
    obtain ⟨v0, -⟩ := zeroData
    refine le_csInf ⟨_, ⟨v0, rfl⟩⟩ ?_
    rintro _ ⟨v, rfl⟩
    have h1 := side_le_res l' g' v
    have h2 := res_le hl hl' g g' v
    unfold OMA.S_mo_254585.side at h1
    rw [sub_le_iff_le_add, div_le_iff₀ hK]
    linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hK] at this
  linarith

theorem KK_tendsto {X : Type*} [TopologicalSpace X] {ℓ : X → ℝ} (hc : Continuous ℓ)
    (hp : ∀ x, 0 < ℓ x) (x0 : X) :
    Filter.Tendsto (fun y => KK (ℓ y) (ℓ x0)) (nhds x0) (nhds 1) ∧
    Filter.Tendsto (fun y => KK (ℓ x0) (ℓ y)) (nhds x0) (nhds 1) := by
  have h0 := (hp x0).ne'
  constructor
  · have hc2 : Continuous (fun y => KK (ℓ y) (ℓ x0)) := by
      unfold KK
      exact Real.continuous_sqrt.comp (Continuous.max
        (continuous_const.div hc (fun y => (hp y).ne')) (hc.div_const _))
    have := hc2.tendsto x0
    simpa [KK, div_self h0] using this
  · have hc2 : Continuous (fun y => KK (ℓ x0) (ℓ y)) := by
      unfold KK
      exact Real.continuous_sqrt.comp (Continuous.max (hc.div_const _)
        (continuous_const.div hc (fun y => (hp y).ne')))
    have := hc2.tendsto x0
    simpa [KK, div_self h0] using this

theorem side_cont {X : Type*} [TopologicalSpace X] {ℓ : X → ℝ} (hc : Continuous ℓ)
    (hp : ∀ x, 0 < ℓ x) {g : X → OMA.S_mo_254585.L2} (hg : Continuous g) :
    Continuous (fun x => OMA.S_mo_254585.side (ℓ x) (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨hK1, hK2⟩ := KK_tendsto hc hp x0
  set s0 := OMA.S_mo_254585.side (ℓ x0) (g x0)
  have hgd : Filter.Tendsto (fun y => ‖g x0 - g y‖) (nhds x0) (nhds 0) := by
    have := (((continuous_const (y := g x0)).sub hg).norm).tendsto x0
    simpa using this
  have hgd' : Filter.Tendsto (fun y => ‖g y - g x0‖) (nhds x0) (nhds 0) := by
    have := ((hg.sub (continuous_const (y := g x0))).norm).tendsto x0
    simpa using this
  have hsl : Filter.Tendsto (fun y => Real.sqrt (ℓ y)) (nhds x0) (nhds (Real.sqrt (ℓ x0))) :=
    (Real.continuous_sqrt.comp hc).tendsto x0
  have up : Filter.Tendsto (fun y => KK (ℓ x0) (ℓ y) * (s0 + Real.sqrt (ℓ x0) * ‖g x0 - g y‖))
      (nhds x0) (nhds s0) := by
    have : Filter.Tendsto (fun y => KK (ℓ x0) (ℓ y) * (s0 + Real.sqrt (ℓ x0) * ‖g x0 - g y‖))
        (nhds x0) (nhds (1 * (s0 + Real.sqrt (ℓ x0) * 0))) :=
      hK2.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hgd))
    simpa using this
  have lo : Filter.Tendsto (fun y => s0 / KK (ℓ y) (ℓ x0) - Real.sqrt (ℓ y) * ‖g y - g x0‖)
      (nhds x0) (nhds s0) := by
    have : Filter.Tendsto (fun y => s0 / KK (ℓ y) (ℓ x0) - Real.sqrt (ℓ y) * ‖g y - g x0‖)
        (nhds x0) (nhds (s0 / 1 - Real.sqrt (ℓ x0) * 0)) :=
      (tendsto_const_nhds.div hK1 one_ne_zero).sub (hsl.mul hgd')
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun y => ?_) (fun y => ?_)
  · have h := side_le (hp y) (hp x0) (g y) (g x0)
    have hK := KK_pos (hp y) (hp x0)
    show s0 / KK (ℓ y) (ℓ x0) - Real.sqrt (ℓ y) * ‖g y - g x0‖ ≤ _
    rw [sub_le_iff_le_add, div_le_iff₀ hK]
    linarith
  · exact side_le (hp x0) (hp y) (g x0) (g y)

theorem unitPoint_cont : Continuous OMA.S_mo_254585.unitPoint :=
  Continuous.subtype_mk continuous_subtype_val _

theorem left_cont (f : C(I, ℝ)) : Continuous (OMA.S_mo_254585.leftDatum f) := by
  have hC : Continuous (fun x : OMA.S_mo_254585.Split =>
      (⟨Set.Icc.convexComb 0 (OMA.S_mo_254585.unitPoint x),
        Set.Icc.continuous_convexComb _ _⟩ : C(I, I))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Set.Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk ((unitPoint_cont.comp continuous_fst).prodMk continuous_snd))
  exact (ContinuousMap.toLp (E := ℝ) 2 volume ℝ).continuous.comp
    ((ContinuousMap.continuous_postcomp f).comp hC)

theorem right_cont (f : C(I, ℝ)) : Continuous (OMA.S_mo_254585.rightDatum f) := by
  have hC : Continuous (fun x : OMA.S_mo_254585.Split =>
      (⟨Set.Icc.convexComb (OMA.S_mo_254585.unitPoint x) 1,
        Set.Icc.continuous_convexComb _ _⟩ : C(I, I))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Set.Icc.continuous_convexComb_prod.comp
      ((unitPoint_cont.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  exact (ContinuousMap.toLp (E := ℝ) 2 volume ℝ).continuous.comp
    ((ContinuousMap.continuous_postcomp f).comp hC)

end OMA.W261

open Set MeasureTheory in
open scoped unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_254585.main := by
  intro f _
  unfold OMA.S_mo_254585.minimumEnergy
  have h1 := OMA.W261.side_cont (ℓ := fun x : OMA.S_mo_254585.Split => (x : ℝ))
    continuous_subtype_val (fun x => x.2.1) (OMA.W261.left_cont f)
  have h2 := OMA.W261.side_cont (ℓ := fun x : OMA.S_mo_254585.Split => 1 - (x : ℝ))
    (continuous_const.sub continuous_subtype_val) (fun x => by linarith [x.2.2])
    (OMA.W261.right_cont f)
  exact (h1.pow 2).add (h2.pow 2)
