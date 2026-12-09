import OMAStatements.S_mo_458050
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace OMA.S_mo_458050_Proof

open OMA.S_mo_458050 MeasureTheory

section EvenDualExtension

/-- One-step extension of a bounded linear map `Φ : E →L[ℂ] (V →L[ℂ] V)` to the strong
double dual `E''`, preserving the operator norm. -/
private lemma extend_to_bidual
    {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (Φ : E →L[ℂ] (V →L[ℂ] V)) :
    letI : SeminormedAddCommGroup (StrongDual ℂ (StrongDual ℂ E)) := inferInstance
    letI : NormedSpace ℂ (StrongDual ℂ (StrongDual ℂ E)) := inferInstance
    ∃ Φ2 : StrongDual ℂ (StrongDual ℂ E) →L[ℂ] (V →L[ℂ] V),
      (∀ x : E, Φ2 (NormedSpace.inclusionInDoubleDual ℂ E x) = Φ x) ∧
      ‖Φ2‖ ≤ ‖Φ‖ := by
  -- For u, v ∈ V, define G u v ∈ E' by f ↦ ⟪v, Φ f u⟫_ℂ
  let G : V → V → StrongDual ℂ E := fun u v =>
    LinearMap.mkContinuous
      { toFun := fun f => inner ℂ v (Φ f u)
        map_add' := fun f₁ f₂ => by simp [inner_add_right]
        map_smul' := fun c f => by simp [inner_smul_right] }
      (‖Φ‖ * ‖u‖ * ‖v‖)
      (fun f => by
        calc ‖inner ℂ v (Φ f u)‖ ≤ ‖v‖ * ‖Φ f u‖ := norm_inner_le_norm v (Φ f u)
          _ ≤ ‖v‖ * (‖Φ f‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((Φ f).le_opNorm u) (norm_nonneg v)
          _ ≤ ‖v‖ * ((‖Φ‖ * ‖f‖) * ‖u‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Φ.le_opNorm f) (norm_nonneg u)) (norm_nonneg v)
          _ = ‖Φ‖ * ‖u‖ * ‖v‖ * ‖f‖ := by ring)
  have hG_norm : ∀ u v : V, ‖G u v‖ ≤ ‖Φ‖ * ‖u‖ * ‖v‖ := fun u v =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hG_add_v : ∀ u v₁ v₂ : V, G u (v₁ + v₂) = G u v₁ + G u v₂ := fun u v₁ v₂ => by
    ext f; simp [G, inner_add_left]
  have hG_smul_v : ∀ (u : V) (c : ℂ) (v : V), G u (c • v) = (starRingEnd ℂ c) • G u v := fun u c v => by
    ext f; simp [G, inner_smul_left]
  have hG_add_u : ∀ u₁ u₂ v : V, G (u₁ + u₂) v = G u₁ v + G u₂ v := fun u₁ u₂ v => by
    ext f; simp [G, inner_add_right]
  have hG_smul_u : ∀ (c : ℂ) (u v : V), G (c • u) v = c • G u v := fun c u v => by
    ext f; simp [G, inner_smul_right]
  -- For ξ ∈ E'' and u ∈ V, define ψ ξ u ∈ V' by v ↦ conj (ξ (G u v))
  let ψ : StrongDual ℂ (StrongDual ℂ E) → V → StrongDual ℂ V := fun ξ u =>
    LinearMap.mkContinuous
      { toFun := fun v => starRingEnd ℂ (ξ (G u v))
        map_add' := fun v₁ v₂ => by rw [hG_add_v, map_add, map_add]
        map_smul' := fun c v => by
          rw [hG_smul_v, map_smul, smul_eq_mul, map_mul, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
          simp [smul_eq_mul] }
      (‖ξ‖ * ‖Φ‖ * ‖u‖)
      (fun v => by
        calc ‖starRingEnd ℂ (ξ (G u v))‖ = ‖ξ (G u v)‖ := RCLike.norm_conj _
          _ ≤ ‖ξ‖ * ‖G u v‖ := ξ.le_opNorm (G u v)
          _ ≤ ‖ξ‖ * (‖Φ‖ * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hG_norm u v) (norm_nonneg ξ)
          _ = ‖ξ‖ * ‖Φ‖ * ‖u‖ * ‖v‖ := by ring)
  have hψ_norm : ∀ ξ u, ‖ψ ξ u‖ ≤ ‖ξ‖ * ‖Φ‖ * ‖u‖ := fun ξ u =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  -- Apply Fréchet-Riesz representation to define Φ2 ξ u = (toDual ℂ V).symm (ψ ξ u)
  let rawOp : StrongDual ℂ (StrongDual ℂ E) → V → V := fun ξ u =>
    (InnerProductSpace.toDual ℂ V).symm (ψ ξ u)
  have hraw_inner : ∀ ξ u v, inner ℂ v (rawOp ξ u) = ξ (G u v) := fun ξ u v => by
    have h1 : inner ℂ (rawOp ξ u) v = ψ ξ u v := by
      change (InnerProductSpace.toDual ℂ V (rawOp ξ u)) v = ψ ξ u v
      simp [rawOp]
    have h2 : inner ℂ v (rawOp ξ u) = starRingEnd ℂ (inner ℂ (rawOp ξ u) v) :=
      (inner_conj_symm (𝕜 := ℂ) v (rawOp ξ u)).symm
    rw [h2, h1]
    simp [ψ]
  let op : StrongDual ℂ (StrongDual ℂ E) → (V →L[ℂ] V) := fun ξ =>
    LinearMap.mkContinuous
      { toFun := rawOp ξ
        map_add' := fun u₁ u₂ => by
          apply ext_inner_left ℂ; intro v
          rw [inner_add_right, hraw_inner, hraw_inner, hraw_inner, hG_add_u, map_add]
        map_smul' := fun c u => by
          apply ext_inner_left ℂ; intro v
          rw [RingHom.id_apply, inner_smul_right, hraw_inner, hraw_inner, hG_smul_u, map_smul,
            smul_eq_mul] }
      (‖ξ‖ * ‖Φ‖)
      (fun u => by
        have hnorm : ‖rawOp ξ u‖ = ‖ψ ξ u‖ := (InnerProductSpace.toDual ℂ V).symm.norm_map (ψ ξ u)
        change ‖rawOp ξ u‖ ≤ _
        rw [hnorm]
        exact hψ_norm ξ u)
  have hop_norm : ∀ ξ, ‖op ξ‖ ≤ ‖ξ‖ * ‖Φ‖ := fun ξ =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  let Φ2 : StrongDual ℂ (StrongDual ℂ E) →L[ℂ] (V →L[ℂ] V) :=
    LinearMap.mkContinuous
      { toFun := op
        map_add' := fun ξ₁ ξ₂ => by
          ext u; apply ext_inner_left ℂ; intro v
          simp only [ContinuousLinearMap.add_apply, op, LinearMap.mkContinuous_apply,
            LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, hraw_inner]
        map_smul' := fun c ξ => by
          ext u; apply ext_inner_left ℂ; intro v
          simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, op,
            LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right,
            hraw_inner]
          rfl }
      ‖Φ‖
      (fun ξ => by rw [mul_comm]; exact hop_norm ξ)
  refine ⟨Φ2, ?_, LinearMap.mkContinuous_norm_le _ (norm_nonneg Φ) _⟩
  intro x
  ext u
  apply ext_inner_left ℂ
  intro v
  change inner ℂ v (rawOp (NormedSpace.inclusionInDoubleDual ℂ E x) u) = inner ℂ v (Φ x u)
  rw [hraw_inner, NormedSpace.dual_def]
  rfl

private lemma evenDualInclusion_norm_le (E : ComplexSeminormedSpace) :
    ∀ (k : ℕ) (x : E.carrier),
      letI := E.instGroup
      letI := (iterDoubleDual E k).instGroup
      ‖evenDualInclusion E k x‖ ≤ ‖x‖ := by
  intro k
  induction k with
  | zero =>
    intro x; letI := E.instGroup; change ‖x‖ ≤ ‖x‖; exact le_rfl
  | succ k ih =>
    intro x
    let prev := iterDoubleDual E k
    letI := E.instGroup
    letI := E.instSpace
    letI := prev.instGroup
    letI := prev.instSpace
    change ‖NormedSpace.inclusionInDoubleDual ℂ prev.carrier (evenDualInclusion E k x)‖ ≤ ‖x‖
    exact le_trans (NormedSpace.double_dual_bound ℂ prev.carrier _) (ih x)

private theorem part1_cfc_extension
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    (A : V →L[ℂ] V) (hA : IsStarNormal A) (k : ℕ) :
    let E : ComplexSeminormedSpace := ⟨C(spectrum ℂ A, ℂ), inferInstance, inferInstance⟩
    letI := (iterDoubleDual E k).instGroup
    letI := (iterDoubleDual E k).instSpace
    ∃ Φ : (iterDoubleDual E k).carrier →L[ℂ] (V →L[ℂ] V),
      (∀ f : C(spectrum ℂ A, ℂ), Φ (evenDualInclusion E k f) = cfcHom (R := ℂ) hA f) ∧
      ‖Φ‖ = 1 := by
  let E : ComplexSeminormedSpace := ⟨C(spectrum ℂ A, ℂ), inferInstance, inferInstance⟩
  let Φ0 : E.carrier →L[ℂ] (V →L[ℂ] V) :=
    LinearMap.mkContinuous
      (cfcHom (R := ℂ) hA).toLinearMap
      1
      (fun f => by
        change ‖cfcHom (R := ℂ) hA f‖ ≤ 1 * ‖f‖
        rw [one_mul, norm_cfcHom (𝕜 := ℂ) A f hA])
  have hΦ0_norm : ‖Φ0‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hstep : ∀ n : ℕ,
      letI := (iterDoubleDual E n).instGroup
      letI := (iterDoubleDual E n).instSpace
      ∃ Φ : (iterDoubleDual E n).carrier →L[ℂ] (V →L[ℂ] V),
        (∀ f : C(spectrum ℂ A, ℂ), Φ (evenDualInclusion E n f) = cfcHom (R := ℂ) hA f) ∧
        ‖Φ‖ ≤ 1 := by
    intro n
    induction n with
    | zero =>
      exact ⟨Φ0, fun f => rfl, hΦ0_norm⟩
    | succ n ih =>
      let prev := iterDoubleDual E n
      letI := prev.instGroup
      letI := prev.instSpace
      obtain ⟨Φn, hΦn_ext, hΦn_norm⟩ := ih
      obtain ⟨Φnext, hΦnext_ext, hΦnext_norm⟩ := extend_to_bidual Φn
      refine ⟨Φnext, fun f => ?_, le_trans hΦnext_norm hΦn_norm⟩
      change Φnext (NormedSpace.inclusionInDoubleDual ℂ prev.carrier (evenDualInclusion E n f)) = _
      rw [hΦnext_ext, hΦn_ext]
  letI := (iterDoubleDual E k).instGroup
  letI := (iterDoubleDual E k).instSpace
  obtain ⟨Φ, hΦ_ext, hΦ_le⟩ := hstep k
  refine ⟨Φ, hΦ_ext, le_antisymm hΦ_le ?_⟩
  have h1_norm : ‖(1 : C(spectrum ℂ A, ℂ))‖ = 1 := by
    have hcfc1 : ‖cfcHom (R := ℂ) hA 1‖ = ‖(1 : C(spectrum ℂ A, ℂ))‖ :=
      norm_cfcHom (𝕜 := ℂ) A 1 hA
    rw [map_one] at hcfc1
    have hnorm_one : ‖(1 : V →L[ℂ] V)‖ = 1 := ContinuousLinearMap.norm_id
    linarith
  have hge : (1 : ℝ) ≤ ‖Φ‖ * 1 := by
    calc (1 : ℝ) = ‖(1 : V →L[ℂ] V)‖ := ContinuousLinearMap.norm_id.symm
      _ = ‖cfcHom (R := ℂ) hA 1‖ := by rw [map_one]
      _ = ‖Φ (evenDualInclusion E k 1)‖ := by rw [hΦ_ext 1]
      _ ≤ ‖Φ‖ * ‖evenDualInclusion E k 1‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * ‖(1 : C(spectrum ℂ A, ℂ))‖ :=
        mul_le_mul_of_nonneg_left (evenDualInclusion_norm_le E k 1) (norm_nonneg Φ)
      _ = ‖Φ‖ * 1 := by rw [h1_norm]
  linarith

end EvenDualExtension

section NonBorelFunctional


/-- Vitali construction: there exists a non-Borel subset of `[0, 1]`. -/
private lemma exists_not_measurable_unitInterval :
    ∃ S : Set (Set.Icc (0 : ℝ) 1), ¬ MeasurableSet S := by
  classical
  let rel : Setoid ℝ :=
    { r := fun x y => ∃ q : ℚ, x - y = (q : ℝ)
      iseqv :=
        { refl := fun x => ⟨0, by simp⟩
          symm := fun ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩
          trans := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ => ⟨q₁ + q₂, by push_cast; linarith⟩ } }
  have hex_rep : ∀ c : Quotient rel, ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Quotient.mk rel y = c := by
    intro c
    refine Quotient.inductionOn' c fun x => ?_
    let q : ℚ := (Int.floor (2 * x) : ℚ) / 2
    let y : ℝ := x - (q : ℝ)
    have hfl1 : (Int.floor (2 * x) : ℝ) ≤ 2 * x := Int.floor_le (2 * x)
    have hfl2 : 2 * x < (Int.floor (2 * x) : ℝ) + 1 := Int.lt_floor_add_one (2 * x)
    have hq_val : (q : ℝ) = (Int.floor (2 * x) : ℝ) / 2 := by dsimp [q]; push_cast; rfl
    refine ⟨y, ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩, Quotient.sound ?_⟩
    exact ⟨-q, by dsimp [y]; push_cast; ring⟩
  let rep : Quotient rel → ℝ := fun c => Classical.choose (hex_rep c)
  have hrep_spec : ∀ c : Quotient rel, rep c ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Quotient.mk rel (rep c) = c :=
    fun c => Classical.choose_spec (hex_rep c)
  let V : Set ℝ := Set.range rep
  have hV_sub : V ⊆ Set.Icc (0 : ℝ) (1 / 2) := by
    rintro _ ⟨c, rfl⟩; exact (hrep_spec c).1
  let S : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' V
  refine ⟨S, fun hS => ?_⟩
  have hV_meas : MeasurableSet V := by
    have himg : Subtype.val '' S = V := by
      ext x; constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · intro hx
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(hV_sub hx).1, by linarith [(hV_sub hx).2]⟩
        exact ⟨⟨x, hx01⟩, hx, rfl⟩
    rw [← himg]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hS
  let Qrat : Set ℚ := { q : ℚ | (-1 / 2 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 / 2 }
  let tr : Qrat → Set ℝ := fun q => (fun x : ℝ => x + (q.1 : ℝ)) '' V
  have htr_meas : ∀ q : Qrat, MeasurableSet (tr q) := fun q => by
    have : tr q = (fun x : ℝ => x + (-(q.1 : ℝ))) ⁻¹' V := by
      ext x; simp only [tr, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨x + -(q.1 : ℝ), hx, by ring⟩
    rw [this]; exact hV_meas.preimage (measurable_id.add measurable_const)
  have htr_disj : Pairwise (Function.onFun Disjoint tr) := by
    intro q₁ q₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro _ ⟨v₁, ⟨c₁, rfl⟩, rfl⟩ ⟨v₂, ⟨c₂, rfl⟩, heq⟩
    have hrel : rel.r (rep c₁) (rep c₂) := ⟨q₂.1 - q₁.1, by push_cast; linarith⟩
    have hc_eq : c₁ = c₂ := by
      rw [← (hrep_spec c₁).2, ← (hrep_spec c₂).2]
      exact Quotient.sound hrel
    subst hc_eq
    have hq_eq : (q₁.1 : ℝ) = (q₂.1 : ℝ) := by linarith
    exact hne (Subtype.ext (by exact_mod_cast hq_eq))
  have htr_vol : ∀ q : Qrat, volume (tr q) = volume V := fun q => by
    dsimp only [tr]; rw [Set.image_add_right, measure_preimage_add_right]
  have hU_sub : (⋃ q : Qrat, tr q) ⊆ Set.Icc (-1 / 2 : ℝ) 1 := by
    rintro _ ⟨_, ⟨q, rfl⟩, v, hv, rfl⟩
    have hv' := hV_sub hv
    exact ⟨by dsimp only; linarith [hv'.1, q.2.1], by dsimp only; linarith [hv'.2, q.2.2]⟩
  have hI_sub : Set.Icc (0 : ℝ) (1 / 2) ⊆ ⋃ q : Qrat, tr q := by
    intro x hx
    let c := Quotient.mk rel x
    have hrel : rel.r x (rep c) := Quotient.exact (hrep_spec c).2.symm
    obtain ⟨q, hq⟩ := hrel
    have hv := (hrep_spec c).1
    have hq_mem : q ∈ Qrat := ⟨by linarith [hx.1, hv.2], by linarith [hx.2, hv.1]⟩
    exact Set.mem_iUnion.mpr ⟨⟨q, hq_mem⟩, rep c, ⟨c, rfl⟩, by linarith⟩
  have hvol_U : volume (⋃ q : Qrat, tr q) = ∑' _ : Qrat, volume V := by
    rw [measure_iUnion htr_disj htr_meas]
    exact tsum_congr htr_vol
  by_cases hV0 : volume V = 0
  · rw [hV0, tsum_zero] at hvol_U
    have hle : volume (Set.Icc (0 : ℝ) (1 / 2)) ≤ 0 := hvol_U ▸ measure_mono hI_sub
    rw [Real.volume_Icc] at hle
    have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / 2 - 0) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact not_lt_of_ge hle hpos
  · have hQ_inf : Infinite Qrat := by
      refine Infinite.of_injective (fun n : ℕ =>
        ⟨(1 : ℚ) / (n + 2 : ℚ), ⟨by
          push_cast
          have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
          linarith, by
          push_cast
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          rw [div_le_div_iff₀ hpos (by norm_num)]
          linarith⟩⟩) ?_
      intro n₁ n₂ hEq
      have h1 : ((1 : ℚ) / (n₁ + 2 : ℚ)) = (1 : ℚ) / (n₂ + 2 : ℚ) := congrArg Subtype.val hEq
      have h2 : (n₁ : ℚ) + 2 = (n₂ : ℚ) + 2 := by
        have hpos1 : (n₁ : ℚ) + 2 ≠ 0 := by positivity
        have hpos2 : (n₂ : ℚ) + 2 ≠ 0 := by positivity
        field_simp [hpos1, hpos2] at h1; linarith
      exact_mod_cast (by linarith : (n₁ : ℚ) = (n₂ : ℚ))
    have htop : (∑' _ : Qrat, volume V) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hV0
    rw [htop] at hvol_U
    have hlt : volume (Set.Icc (-1 / 2 : ℝ) 1) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hle : (⊤ : ENNReal) ≤ volume (Set.Icc (-1 / 2 : ℝ) 1) := hvol_U ▸ measure_mono hU_sub
    exact not_lt_of_ge hle hlt

/-- Exact `ℓ¹` lower bound for finite linear combinations of point evaluations on `C(Q, ℂ)`. -/
private lemma sum_norm_le_norm_sum_pointEval (F : Finset (Set.Icc (0 : ℝ) 1)) (c : (Set.Icc (0 : ℝ) 1) → ℂ) :
    ∑ x ∈ F, ‖c x‖ ≤ ‖∑ x ∈ F, c x • pointEval x‖ := by
  classical
  by_cases hF : F = ∅
  · subst hF; simp [ContinuousLinearMap.opNorm_zero]
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
  -- Positive separation radius δ among distinct points of F
  let δ : ℝ :=
    if h : F.offDiag.Nonempty then
      (F.offDiag.image (fun p => dist p.1 p.2)).min' (h.image _)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · have hmem := Finset.min'_mem (F.offDiag.image (fun p => dist p.1 p.2)) (h.image _)
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
      rw [← hp_eq]
      exact dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
    · norm_num
  have hδ_le : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ dist x y := by
    intro x hx y hy hne
    have hmem : (x, y) ∈ F.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩
    have hne_off : F.offDiag.Nonempty := ⟨(x, y), hmem⟩
    dsimp only [δ]
    rw [dif_pos hne_off]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩)
  let bump : (Set.Icc (0 : ℝ) 1) → (Set.Icc (0 : ℝ) 1) → ℝ := fun x y => max 0 (1 - dist y x / (δ / 2))
  let sgn : ℂ → ℂ := fun z => if z = 0 then 0 else starRingEnd ℂ z / (‖z‖ : ℂ)
  have hsgn_norm : ∀ z : ℂ, ‖sgn z‖ ≤ 1 := fun z => by
    dsimp only [sgn]; split_ifs with hz
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hsgn_mul : ∀ z : ℂ, z * sgn z = (‖z‖ : ℂ) := fun z => by
    dsimp only [sgn]; split_ifs with hz
    · subst hz; simp
    · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [mul_div_assoc', Complex.mul_conj', sq]
      exact mul_div_cancel_right₀ _ hnorm_ne
  let f : C((Set.Icc (0 : ℝ) 1), ℂ) :=
    ⟨fun y => ∑ x ∈ F, sgn (c x) * (bump x y : ℂ), by
      refine continuous_finset_sum F fun x _ => continuous_const.mul ?_
      exact Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const _)))⟩
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro y
    change ‖∑ x ∈ F, sgn (c x) * (bump x y : ℂ)‖ ≤ 1
    by_cases hex : ∃ x ∈ F, bump x y ≠ 0
    · obtain ⟨x₀, hx₀, hne₀⟩ := hex
      have hsingle : (∑ x ∈ F, sgn (c x) * (bump x y : ℂ)) = sgn (c x₀) * (bump x₀ y : ℂ) := by
        refine Finset.sum_eq_single x₀ (fun x hx hxx₀ => ?_) (fun h => absurd hx₀ h)
        have hzero : bump x y = 0 := by
          dsimp only [bump]
          apply max_eq_left
          have hlt₀ : dist y x₀ < δ / 2 := by
            by_contra hge; push_neg at hge
            have h1 : 1 - dist y x₀ / (δ / 2) ≤ 0 := by
              rw [sub_nonpos, one_le_div (by linarith)]; exact hge
            exact hne₀ (max_eq_left h1)
          have htri : δ ≤ dist x x₀ := hδ_le x hx x₀ hx₀ hxx₀
          have hge : δ / 2 ≤ dist y x := by
            have := dist_triangle x y x₀; rw [dist_comm x y] at this; linarith
          rw [sub_nonpos, one_le_div (by linarith)]; exact hge
        simp [hzero]
      rw [hsingle, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left 0 _)]
      have hbump_le : bump x₀ y ≤ 1 :=
        max_le (by norm_num) (by have : 0 ≤ dist y x₀ / (δ / 2) := div_nonneg dist_nonneg (by linarith); linarith)
      calc ‖sgn (c x₀)‖ * bump x₀ y ≤ 1 * 1 := mul_le_mul (hsgn_norm _) hbump_le (le_max_left 0 _) (by norm_num)
        _ = 1 := one_mul 1
    · push_neg at hex
      have h0 : (∑ x ∈ F, sgn (c x) * (bump x y : ℂ)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [hex x hx]
      rw [h0, norm_zero]; norm_num
  have hfx : ∀ x ∈ F, f x = sgn (c x) := by
    intro x hx
    change (∑ z ∈ F, sgn (c z) * (bump z x : ℂ)) = sgn (c x)
    rw [Finset.sum_eq_single x]
    · have hb : bump x x = 1 := by simp [bump]
      simp [hb]
    · intro z hz hzx
      have hb : bump z x = 0 := by
        dsimp only [bump]; apply max_eq_left
        rw [sub_nonpos, one_le_div (by linarith)]
        linarith [hδ_le x hx z hz (Ne.symm hzx)]
      simp [hb]
    · intro h; exact absurd hx h
  have heval : (∑ x ∈ F, c x • pointEval x) f = ((∑ x ∈ F, ‖c x‖ : ℝ) : ℂ) := by
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, pointEval, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hfx x hx, hsgn_mul]
  have hbound := (∑ x ∈ F, c x • pointEval x).le_opNorm f
  rw [heval, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hbound
  calc ∑ x ∈ F, ‖c x‖ ≤ ‖∑ x ∈ F, c x • pointEval x‖ * ‖f‖ := hbound
    _ ≤ ‖∑ x ∈ F, c x • pointEval x‖ * 1 :=
        mul_le_mul_of_nonneg_left hf_norm (ContinuousLinearMap.opNorm_nonneg _)
    _ = ‖∑ x ∈ F, c x • pointEval x‖ := mul_one _

/-- Abstract Hahn-Banach construction of a bidual functional taking non-measurable values on
an `ℓ¹`-separated family `eval : Q → StrongDual ℂ E`. Abstracting `E` ensures Lean synthesizes
`SeminormedAddCommGroup (StrongDual ℂ E)` and `Submodule.seminormedAddCommGroup` cleanly. -/
private lemma exists_non_borel_on_bidual
    {Q : Type} [MeasurableSpace Q]
    {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (eval : Q → StrongDual ℂ E)
    (h_l1 : ∀ (F : Finset Q) (c : Q → ℂ), ∑ x ∈ F, ‖c x‖ ≤ ‖∑ x ∈ F, c x • eval x‖)
    (S : Set Q) (hS_not_meas : ¬ MeasurableSet S) :
    ∃ Λ : StrongDual ℂ (StrongDual ℂ E),
      ¬ ∃ g : Q → ℂ, Measurable g ∧ ∀ x : Q, Λ (eval x) = g x := by
  classical
  let h : Q → ℂ := fun x => if x ∈ S then 1 else 0
  have hh_norm : ∀ x : Q, ‖h x‖ ≤ 1 := fun x => by
    dsimp only [h]; split_ifs <;> simp
  have hli : LinearIndependent ℂ eval := by
    rw [linearIndependent_iff']
    intro F c hc x hx
    have hle := h_l1 F c
    rw [hc, norm_zero] at hle
    have hx_le : ‖c x‖ ≤ 0 :=
      le_trans (Finset.single_le_sum (fun y _ => norm_nonneg (c y)) hx) hle
    exact norm_eq_zero.mp (le_antisymm hx_le (norm_nonneg _))
  letI : SeminormedAddCommGroup (StrongDual ℂ E) := inferInstance
  letI : NormedSpace ℂ (StrongDual ℂ E) := inferInstance
  let W : Subspace ℂ (StrongDual ℂ E) := Submodule.span ℂ (Set.range eval)
  let b := Module.Basis.span hli
  let L0 : W →ₗ[ℂ] ℂ := b.constr ℂ h
  have hL0_pt : ∀ x : Q, L0 ⟨eval x, Submodule.subset_span ⟨x, rfl⟩⟩ = h x := by
    intro x
    have hbx : b x = ⟨eval x, Submodule.subset_span ⟨x, rfl⟩⟩ :=
      Module.Basis.span_apply hli x
    rw [← hbx]
    exact b.constr_basis ℂ h x
  have hL0_bound : ∀ w : W, ‖L0 w‖ ≤ 1 * ‖w‖ := by
    intro w
    rw [one_mul]
    have hw_mem : w.1 ∈ Submodule.span ℂ (Set.range eval) := w.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem
    have hw_eq : w = ∑ x ∈ c.support, c x • ⟨eval x, Submodule.subset_span ⟨x, rfl⟩⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      rw [← hc, Finsupp.sum]
    conv_lhs => rw [hw_eq, map_sum]
    simp_rw [map_smul, hL0_pt, smul_eq_mul]
    calc ‖∑ x ∈ c.support, c x * h x‖
        ≤ ∑ x ∈ c.support, ‖c x * h x‖ := norm_sum_le _ _
      _ = ∑ x ∈ c.support, ‖c x‖ * ‖h x‖ := by simp_rw [norm_mul]
      _ ≤ ∑ x ∈ c.support, ‖c x‖ * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh_norm x) (norm_nonneg _)
      _ = ∑ x ∈ c.support, ‖c x‖ := by simp
      _ ≤ ‖∑ x ∈ c.support, c x • eval x‖ := h_l1 c.support c
      _ = ‖w‖ := by
          change ‖∑ x ∈ c.support, c x • eval x‖ = ‖w.1‖
          rw [← hc, Finsupp.sum]
  let Λ0 := LinearMap.mkContinuous L0 1 hL0_bound
  obtain ⟨Λ, hΛ_ext, _⟩ := exists_extension_norm_eq W Λ0
  refine ⟨Λ, ?_⟩
  rintro ⟨g, hg_meas, hg_eq⟩
  have hS_eq : S = g ⁻¹' ({1} : Set ℂ) := by
    ext x
    have hgx : g x = h x := by
      rw [← hg_eq x, hΛ_ext ⟨eval x, Submodule.subset_span ⟨x, rfl⟩⟩]
      exact hL0_pt x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hgx, h]
    split_ifs with hx <;> simp [hx]
  rw [hS_eq] at hS_not_meas
  exact hS_not_meas (hg_meas (measurableSet_singleton (1 : ℂ)))

private theorem part2_lax_counterexample :
    ∃ Λ : StrongDual ℂ (StrongDual ℂ C((Set.Icc (0 : ℝ) 1), ℂ)),
      ¬ ∃ g : (Set.Icc (0 : ℝ) 1) → ℂ, Measurable g ∧ ∀ x : (Set.Icc (0 : ℝ) 1), Λ (pointEval x) = g x := by
  obtain ⟨S, hS_not_meas⟩ := exists_not_measurable_unitInterval
  exact exists_non_borel_on_bidual
    (E := C(Set.Icc (0 : ℝ) 1, ℂ))
    (pointEval (Q := Set.Icc (0 : ℝ) 1))
    sum_norm_le_norm_sum_pointEval
    S hS_not_meas

end NonBorelFunctional

end OMA.S_mo_458050_Proof

theorem OMA.solution : type_of% @OMA.S_mo_458050.main :=
  ⟨OMA.S_mo_458050_Proof.part1_cfc_extension, OMA.S_mo_458050_Proof.part2_lax_counterexample⟩
