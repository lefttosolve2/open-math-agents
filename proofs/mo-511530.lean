import OMAStatements.S_mo_511530
import Mathlib

open MeasureTheory Topology

namespace OMA.X_mo_511530

structure Aff where
  b : ℝ
  s : ℝ

theorem aff_ext {x y : Aff} (h1 : x.b = y.b) (h2 : x.s = y.s) : x = y := by
  cases x; cases y; simp_all

noncomputable instance : Mul Aff := ⟨fun x y => ⟨x.b + Real.exp x.s * y.b, x.s + y.s⟩⟩
instance : One Aff := ⟨⟨0, 0⟩⟩
noncomputable instance : Inv Aff := ⟨fun x => ⟨-(Real.exp (-x.s) * x.b), -x.s⟩⟩

theorem mul_b (x y : Aff) : (x * y).b = x.b + Real.exp x.s * y.b := rfl
theorem mul_s (x y : Aff) : (x * y).s = x.s + y.s := rfl
theorem one_b : (1 : Aff).b = 0 := rfl
theorem one_s : (1 : Aff).s = 0 := rfl
theorem inv_b (x : Aff) : x⁻¹.b = -(Real.exp (-x.s) * x.b) := rfl
theorem inv_s (x : Aff) : x⁻¹.s = -x.s := rfl

noncomputable instance : Group Aff where
  mul_assoc x y z := by
    apply aff_ext <;> simp only [mul_b, mul_s, Real.exp_add] <;> ring
  one_mul x := by apply aff_ext <;> simp [mul_b, mul_s, one_b, one_s]
  mul_one x := by apply aff_ext <;> simp [mul_b, mul_s, one_b, one_s]
  inv_mul_cancel x := by
    apply aff_ext
    · simp only [mul_b, inv_b, inv_s, one_b]; ring
    · simp [mul_s, inv_s, one_s]

instance : TopologicalSpace Aff := TopologicalSpace.induced (fun x => (x.b, x.s)) inferInstance

def E : Aff ≃ ℝ × ℝ where
  toFun x := (x.b, x.s)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem E_ind : IsInducing E := ⟨rfl⟩

noncomputable def H : Aff ≃ₜ ℝ × ℝ := E.toHomeomorphOfIsInducing E_ind

theorem cont_b : Continuous Aff.b :=
  continuous_fst.comp (continuous_induced_dom (f := fun x : Aff => (x.b, x.s)))
theorem cont_s : Continuous Aff.s :=
  continuous_snd.comp (continuous_induced_dom (f := fun x : Aff => (x.b, x.s)))

theorem cont_into {X : Type*} [TopologicalSpace X] {f : X → Aff}
    (h1 : Continuous fun z => (f z).b) (h2 : Continuous fun z => (f z).s) : Continuous f :=
  continuous_induced_rng.2 (h1.prodMk h2)

instance : T2Space Aff := H.isEmbedding.t2Space
instance : LocallyCompactSpace Aff := H.isClosedEmbedding.locallyCompactSpace

instance : IsTopologicalGroup Aff where
  continuous_mul := by
    apply cont_into
    · exact (cont_b.comp continuous_fst).add
        ((Real.continuous_exp.comp (cont_s.comp continuous_fst)).mul (cont_b.comp continuous_snd))
    · exact (cont_s.comp continuous_fst).add (cont_s.comp continuous_snd)
  continuous_inv := by
    apply cont_into
    · exact ((Real.continuous_exp.comp cont_s.neg).mul cont_b).neg
    · exact cont_s.neg

def Bsub : Subgroup Aff where
  carrier := {x | x.b = 0}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *; rw [mul_b, hx, hy]; ring
  one_mem' := rfl
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at *; rw [inv_b, hx]; ring

theorem Bsub_closed : IsClosed (Bsub : Set Aff) := isClosed_eq cont_b continuous_const


theorem rel_b {x y : Aff} (h : QuotientGroup.leftRel Bsub x y) : x.b = y.b := by
  rw [QuotientGroup.leftRel_apply] at h
  change (x⁻¹ * y).b = 0 at h
  rw [mul_b, inv_b, inv_s] at h
  have he : Real.exp (-x.s) * (y.b - x.b) = 0 := by linarith
  rcases mul_eq_zero.mp he with h1 | h1
  · exact absurd h1 (Real.exp_pos _).ne'
  · linarith

noncomputable def ψ : Aff ⧸ Bsub → ℝ := fun q => Quotient.liftOn' q (fun x => x.b) (fun _ _ h => rel_b h)

theorem ψ_mk (x : Aff) : ψ (x : Aff ⧸ Bsub) = x.b := rfl

theorem ψ_cont : Continuous ψ := cont_b.quotient_liftOn' _

theorem ψ_smul (g : Aff) (q : Aff ⧸ Bsub) : ψ (g • q) = g.b + Real.exp g.s * ψ q := by
  induction q using QuotientGroup.induction_on with
  | H x => rfl

theorem pre_trans (t : ℝ) (lo hi : ℝ) :
    (fun q => (⟨t, 0⟩ : Aff) • q) ⁻¹' (ψ ⁻¹' Set.Ico (lo + t) (hi + t)) = ψ ⁻¹' Set.Ico lo hi := by
  ext q
  simp only [Set.mem_preimage, Set.mem_Ico, ψ_smul, Real.exp_zero, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem pre_dil :
    (fun q => (⟨0, Real.log 2⟩ : Aff) • q) ⁻¹' (ψ ⁻¹' Set.Ico 0 2) = ψ ⁻¹' Set.Ico 0 1 := by
  ext q
  simp only [Set.mem_preimage, Set.mem_Ico, ψ_smul, Real.exp_log (by norm_num : (0:ℝ) < 2), zero_add]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem vanish : letI : MeasurableSpace (Aff ⧸ Bsub) := borel _
    ∀ (μ : Measure (Aff ⧸ Bsub)), IsFiniteMeasureOnCompacts μ →
    (∀ a : Aff, ∀ s : Set (Aff ⧸ Bsub), MeasurableSet s →
      μ ((fun x => a • x) ⁻¹' s) = μ s) → μ = 0 := by
  letI : MeasurableSpace (Aff ⧸ Bsub) := borel _
  intro μ _ hμ
  haveI : BorelSpace (Aff ⧸ Bsub) := ⟨rfl⟩
  have hm : Measurable ψ := ψ_cont.measurable
  have mI : ∀ lo hi : ℝ, MeasurableSet (ψ ⁻¹' Set.Ico lo hi) := fun lo hi => hm measurableSet_Ico
  -- finiteness
  have hK : IsCompact ((fun t : ℝ => ((⟨t, 0⟩ : Aff) : Aff ⧸ Bsub)) '' Set.Icc 0 1) :=
    isCompact_Icc.image (continuous_quotient_mk'.comp (cont_into continuous_id continuous_const))
  have hsub : ψ ⁻¹' Set.Ico 0 1 ⊆ (fun t : ℝ => ((⟨t, 0⟩ : Aff) : Aff ⧸ Bsub)) '' Set.Icc 0 1 := by
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H x =>
      refine ⟨x.b, Set.Ico_subset_Icc_self hq, ?_⟩
      apply QuotientGroup.eq.mpr
      change ((⟨x.b, 0⟩ : Aff)⁻¹ * x).b = 0
      rw [mul_b, inv_b, inv_s]; simp
  have hfin : μ (ψ ⁻¹' Set.Ico 0 1) ≠ ⊤ := ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
  -- translation
  have htr : ∀ t : ℝ, μ (ψ ⁻¹' Set.Ico (0 + t) (1 + t)) = μ (ψ ⁻¹' Set.Ico 0 1) := by
    intro t
    rw [← hμ ⟨t, 0⟩ _ (mI _ _), pre_trans]
  have h12 : μ (ψ ⁻¹' Set.Ico 1 2) = μ (ψ ⁻¹' Set.Ico 0 1) := by
    have := htr 1; norm_num at this; exact this
  have h02 : μ (ψ ⁻¹' Set.Ico 0 2) = μ (ψ ⁻¹' Set.Ico 0 1) := by
    rw [← hμ ⟨0, Real.log 2⟩ _ (mI _ _), pre_dil]
  have hsplit : μ (ψ ⁻¹' Set.Ico 0 2) = μ (ψ ⁻¹' Set.Ico 0 1) + μ (ψ ⁻¹' Set.Ico 1 2) := by
    rw [← measure_union _ (mI 1 2)]
    · congr 1
      rw [← Set.preimage_union, Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
    · exact (Set.disjoint_left.mpr fun q h1 h2 => by
        simp only [Set.mem_preimage, Set.mem_Ico] at h1 h2; linarith)
  have h0 : μ (ψ ⁻¹' Set.Ico 0 1) = 0 := by
    rw [h02, h12] at hsplit
    have := hsplit
    set c := μ (ψ ⁻¹' Set.Ico 0 1)
    have h2 : c + c = c + 0 := by rw [add_zero]; exact this.symm
    exact (ENNReal.add_right_inj hfin).mp h2
  have hall : ∀ n : ℤ, μ (ψ ⁻¹' Set.Ico (n : ℝ) (n + 1)) = 0 := by
    intro n
    have := htr n
    rw [zero_add, add_comm 1] at this
    rw [this, h0]
  have hU : (Set.univ : Set (Aff ⧸ Bsub)) = ⋃ n : ℤ, ψ ⁻¹' Set.Ico (n : ℝ) (n + 1) := by
    ext q
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ico, true_iff]
    exact ⟨⌊ψ q⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have : μ Set.univ = 0 := by rw [hU]; exact measure_iUnion_null hall
  exact Measure.measure_univ_eq_zero.mp this


theorem sub_open {X : Type*} [TopologicalSpace X] [Subsingleton X] (s : Set X) : IsOpen s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isOpen_empty
  · have hs : s = Set.univ := Set.eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx)
    rw [hs]; exact isOpen_univ

theorem sub_regular {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [Subsingleton X]
    (μ : Measure X) [IsFiniteMeasure μ] : μ.Regular ∧ μ.InnerRegular := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro U _ r hr
    exact ⟨U, subset_rfl, (Set.subsingleton_of_subsingleton).isCompact, hr⟩
  · intro U _ r hr
    exact ⟨U, subset_rfl, (Set.subsingleton_of_subsingleton).isCompact, hr⟩

theorem sub_outer {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [Subsingleton X]
    (μ : Measure X) : μ.OuterRegular :=
  ⟨fun A _ r hr => ⟨A, subset_rfl, sub_open A, hr⟩⟩


end OMA.X_mo_511530

open OMA.X_mo_511530 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro h
  obtain ⟨e⟩ := h Aff ⊤ Bsub (by rw [Subgroup.coe_top]; exact isClosed_univ) Bsub_closed
  letI : MeasurableSpace (Aff ⧸ Bsub) := borel _
  letI : MeasurableSpace (Aff ⧸ (⊤ : Subgroup Aff)) := borel _
  have hsub : Subsingleton (OMA.S_mo_511530.InvariantRadon Aff ⊤ Bsub) := by
    constructor
    rintro ⟨μ, hr, _, hμ⟩ ⟨ν, hr', _, hν⟩
    have h1 : μ = 0 := vanish μ inferInstance (fun a s hs => hμ a (Subgroup.mem_top a) s hs)
    have h2 : ν = 0 := vanish ν inferInstance (fun a s hs => hν a (Subgroup.mem_top a) s hs)
    apply Subtype.ext
    exact h1.trans h2.symm
  haveI hss : Subsingleton (Aff ⧸ (⊤ : Subgroup Aff)) := ⟨fun x y => by
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b => exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  have pt : Aff ⧸ (⊤ : Subgroup Aff) := ((1 : Aff) : Aff ⧸ (⊤ : Subgroup Aff))
  have inv : ∀ (μ : Measure (Aff ⧸ (⊤ : Subgroup Aff))), ∀ a ∈ Bsub, ∀ s : Set (Aff ⧸ (⊤ : Subgroup Aff)),
      MeasurableSet s → μ ((fun x => a • x) ⁻¹' s) = μ s := by
    intro μ a _ s _
    congr 1
    ext x
    simp only [Set.mem_preimage]
    rw [Subsingleton.elim (a • x) x]
  let x0 : OMA.S_mo_511530.InvariantRadon Aff Bsub ⊤ :=
    ⟨0, (sub_regular 0).1, (sub_regular 0).2, inv 0⟩
  let x1 : OMA.S_mo_511530.InvariantRadon Aff Bsub ⊤ :=
    ⟨Measure.dirac pt, (sub_regular _).1, (sub_regular _).2, inv _⟩
  have hne : x0 ≠ x1 := by
    intro hx
    have := congrArg (fun z : OMA.S_mo_511530.InvariantRadon Aff Bsub ⊤ => z.1 Set.univ) hx
    simp [x0, x1] at this
  exact hne (e.symm.injective (Subsingleton.elim _ _))
