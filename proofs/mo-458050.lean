import OMAStatements.S_mo_458050
import Mathlib

namespace OMA.P458050

open Cardinal OMA.S_mo_458050

lemma borel_card (Q : Type) [TopologicalSpace Q] [SecondCountableTopology Q] :
    #{t : Set Q | @MeasurableSet Q (borel Q) t} ≤ 𝔠 := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis Q
  rw [borel_eq_generateFrom_of_subbasis hb.eq_generateFrom]
  apply MeasurableSpace.cardinal_measurableSet_le_continuum
  have : Countable b := hbc.to_subtype
  exact (Cardinal.mk_le_aleph0_iff.2 this).trans Cardinal.aleph0_le_continuum

lemma bb_card (Q : Type) [TopologicalSpace Q] [SecondCountableTopology Q] :
    #(BoundedBorel Q) ≤ 𝔠 := by
  let F : BoundedBorel Q → (ℚ → {t : Set Q | @MeasurableSet Q (borel Q) t}) := fun f q =>
    ⟨(f : {f : Q → ℝ // @Measurable Q ℝ (borel Q) _ f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C}).1 ⁻¹'
      Set.Iio (q : ℝ),
      (f : {f : Q → ℝ // @Measurable Q ℝ (borel Q) _ f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C}).2.1
        measurableSet_Iio⟩
  have hF : Function.Injective F := by
    intro f g hfg
    apply Subtype.ext
    funext x
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      have := congrArg Subtype.val (congrFun hfg q)
      have hx : x ∈ (f : {f : Q → ℝ // @Measurable Q ℝ (borel Q) _ f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C}).1 ⁻¹'
          Set.Iio (q : ℝ) := hq1
      simp only [F] at this
      rw [this] at hx
      exact absurd hx (not_lt.2 hq2.le)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      have := congrArg Subtype.val (congrFun hfg q)
      have hx : x ∈ (g : {f : Q → ℝ // @Measurable Q ℝ (borel Q) _ f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C}).1 ⁻¹'
          Set.Iio (q : ℝ) := hq1
      simp only [F] at this
      rw [← this] at hx
      exact absurd hx (not_lt.2 hq2.le)
  refine (Cardinal.mk_le_of_injective hF).trans ?_
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_eq_aleph0 ℚ]
  calc #{t : Set Q | @MeasurableSet Q (borel Q) t} ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ :=
        Cardinal.power_le_power_right (borel_card Q)
    _ = 𝔠 := Cardinal.continuum_power_aleph0

variable {Q : Type} [MetricSpace Q] [CompactSpace Q]

open Classical in
lemma ury (s : Finset Q) (A : Set Q) :
    ∃ g : C(Q, ℝ), ‖g‖ ≤ 1 ∧ ∀ x ∈ s, g x = if x ∈ A then 1 else 0 := by
  classical
  obtain ⟨g, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed
    (s := ((s.filter fun x => x ∉ A : Finset Q) : Set Q))
    (t := ((s.filter fun x => x ∈ A : Finset Q) : Set Q))
    (Finset.isClosed _) (Finset.isClosed _)
    (by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_filter] at hx hx'
      exact hx.2 hx'.2)
  refine ⟨g, ?_, ?_⟩
  · rw [ContinuousMap.norm_le g zero_le_one]
    intro x
    have := h01 x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2]
  · intro x hx
    split_ifs with hA
    · exact h1 (by simp [hx, hA])
    · exact h0 (by simp [hx, hA])

noncomputable def dl (x : Q) : StrongDual ℝ C(Q, ℝ) := ContinuousMap.evalCLM ℝ x

lemma dl_apply (x : Q) (g : C(Q, ℝ)) : dl x g = g x := rfl

lemma li : LinearIndependent ℝ (dl (Q := Q)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs y hy
  obtain ⟨g, -, hg⟩ := ury s {y}
  have := congrArg (fun L : StrongDual ℝ C(Q, ℝ) => L g) hs
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, dl_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul] at this
  rw [Finset.sum_eq_single y] at this
  · rw [hg y hy] at this; simpa using this
  · intro x hx hxy
    rw [hg x hx, if_neg (by simpa using hxy), mul_zero]
  · intro h; exact absurd hy h

open Classical in
lemma ext_exists (A : Set Q) :
    ∃ Φ : StrongDual ℝ (StrongDual ℝ C(Q, ℝ)), ∀ x, Φ (dl x) = if x ∈ A then 1 else 0 := by
  classical
  let W := Submodule.span ℝ (Set.range (dl (Q := Q)))
  let bW : Module.Basis Q ℝ W := Module.Basis.span li
  let ℓ : W →ₗ[ℝ] ℝ := bW.constr ℝ (fun x => if x ∈ A then (1 : ℝ) else 0)
  have hw : ∀ w : W, (w : StrongDual ℝ C(Q, ℝ)) =
      ∑ x ∈ (bW.repr w).support, (bW.repr w x) • dl x := by
    intro w
    have := congrArg Subtype.val (bW.linearCombination_repr w)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    rw [← this, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Submodule.coe_smul]
    congr 1
    exact congrArg Subtype.val (Module.Basis.span_apply li x)
  have hl : ∀ w : W, ℓ w = ∑ x ∈ (bW.repr w).support, (bW.repr w x) * (if x ∈ A then 1 else 0) := by
    intro w
    simp only [ℓ, Module.Basis.constr_apply, Finsupp.sum, smul_eq_mul]
  have hb : ∀ w : W, ‖ℓ w‖ ≤ 1 * ‖w‖ := by
    intro w
    obtain ⟨g, hg1, hg⟩ := ury (bW.repr w).support A
    have e : ℓ w = (w : StrongDual ℝ C(Q, ℝ)) g := by
      rw [hl, hw]
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, dl_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun x hx => by rw [hg x hx]
    rw [e, one_mul]
    calc ‖(w : StrongDual ℝ C(Q, ℝ)) g‖ ≤ ‖(w : StrongDual ℝ C(Q, ℝ))‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(w : StrongDual ℝ C(Q, ℝ))‖ * 1 :=
          mul_le_mul_of_nonneg_left hg1 (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖w‖ := by rw [mul_one]; rfl
  have key := exists_extension_norm_eq (𝕜 := ℝ) (E := StrongDual ℝ C(Q, ℝ)) W
  obtain ⟨Φ, hΦ, -⟩ := key (ℓ.mkContinuous 1 hb)
  refine ⟨Φ, fun x => ?_⟩
  have := hΦ (bW x)
  have h2 : Φ ((bW x : W) : StrongDual ℝ C(Q, ℝ)) = ℓ (bW x) := this
  have h3 : ((bW x : W) : StrongDual ℝ C(Q, ℝ)) = dl x :=
    congrArg Subtype.val (Module.Basis.span_apply li x)
  rw [h3] at h2
  rw [h2]
  simp only [ℓ, Module.Basis.constr_basis]

open Classical in
lemma big : 2 ^ #Q ≤ #(StrongDual ℝ (StrongDual ℝ C(Q, ℝ))) := by
  classical
  choose Φ hΦ using ext_exists (Q := Q)
  have hinj : Function.Injective Φ := by
    intro A B hAB
    ext x
    have h1 := hΦ A x
    have h2 := hΦ B x
    rw [hAB] at h1
    rw [h1] at h2
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp_all
  rw [← Cardinal.mk_set]
  exact Cardinal.mk_le_of_injective hinj

end OMA.P458050

open OMA.P458050 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_458050.main := by
  intro H
  obtain ⟨e⟩ := H unitInterval
  have h1 := (Cardinal.mk_congr e).le.trans (bb_card unitInterval)
  have h2 := big (Q := unitInterval)
  have hc : #unitInterval = 𝔠 := Cardinal.mk_Icc_real zero_lt_one
  rw [hc] at h2
  exact absurd (h2.trans h1) (not_le.2 (Cardinal.cantor 𝔠))
