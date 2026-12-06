import OMAStatements.S_mo_511530
import Mathlib

/-! Disproof: take `G` the affine group of the line (`(s, b)` acts as `x ↦ e^s x + b`), `A = G` and
`B` the dilation subgroup. A `G`-invariant measure on `G ⧸ B ≅ ℝ` is invariant under translations
and dilations, and being finite on compact sets it is zero. But `G ⧸ G` is a point, carrying the
`B`-invariant Dirac measure as well as the zero measure. A bijection would send them both to zero. -/

open MeasureTheory

namespace OMA.D511530

structure Aff where
  s : ℝ
  b : ℝ

theorem Aff.ext' {g h : Aff} (h1 : g.s = h.s) (h2 : g.b = h.b) : g = h := by
  cases g; cases h; simp_all

noncomputable instance : Group Aff where
  mul g h := ⟨g.s + h.s, g.b + Real.exp g.s * h.b⟩
  one := ⟨0, 0⟩
  inv g := ⟨-g.s, -(Real.exp (-g.s) * g.b)⟩
  mul_assoc a b c := by
    refine Aff.ext' ?_ ?_
    · show a.s + b.s + c.s = a.s + (b.s + c.s)
      ring
    · show a.b + Real.exp a.s * b.b + Real.exp (a.s + b.s) * c.b
        = a.b + Real.exp a.s * (b.b + Real.exp b.s * c.b)
      rw [Real.exp_add]; ring
  one_mul a := by
    refine Aff.ext' ?_ ?_
    · show 0 + a.s = a.s
      ring
    · show 0 + Real.exp 0 * a.b = a.b
      simp
  mul_one a := by
    refine Aff.ext' ?_ ?_
    · show a.s + 0 = a.s
      ring
    · show a.b + Real.exp a.s * 0 = a.b
      simp
  inv_mul_cancel a := by
    refine Aff.ext' ?_ ?_
    · show -a.s + a.s = 0
      ring
    · show -(Real.exp (-a.s) * a.b) + Real.exp (-a.s) * a.b = 0
      ring

@[simp] theorem mul_s (g h : Aff) : (g * h).s = g.s + h.s := rfl
@[simp] theorem mul_b (g h : Aff) : (g * h).b = g.b + Real.exp g.s * h.b := rfl
@[simp] theorem inv_s (g : Aff) : (g⁻¹).s = -g.s := rfl
@[simp] theorem inv_b (g : Aff) : (g⁻¹).b = -(Real.exp (-g.s) * g.b) := rfl

def toP (g : Aff) : ℝ × ℝ := (g.s, g.b)

instance : TopologicalSpace Aff := TopologicalSpace.induced toP inferInstance

theorem toP_injective : Function.Injective toP := by
  intro g h hgh
  simp only [toP, Prod.mk.injEq] at hgh
  exact Aff.ext' hgh.1 hgh.2

theorem continuous_toP : Continuous toP := continuous_induced_dom

theorem continuous_s : Continuous Aff.s := continuous_fst.comp continuous_toP
theorem continuous_b : Continuous Aff.b := continuous_snd.comp continuous_toP

theorem continuous_to {X : Type*} [TopologicalSpace X] {f : X → Aff}
    (h1 : Continuous fun x => (f x).s) (h2 : Continuous fun x => (f x).b) : Continuous f :=
  continuous_induced_rng.2 (h1.prodMk h2)

instance : IsTopologicalGroup Aff where
  continuous_mul := by
    refine continuous_to ?_ ?_
    · exact (continuous_s.comp continuous_fst).add (continuous_s.comp continuous_snd)
    · exact (continuous_b.comp continuous_fst).add
        ((Real.continuous_exp.comp (continuous_s.comp continuous_fst)).mul
          (continuous_b.comp continuous_snd))
  continuous_inv := by
    refine continuous_to ?_ ?_
    · exact continuous_s.neg
    · exact ((Real.continuous_exp.comp continuous_s.neg).mul continuous_b).neg

def eqv : Aff ≃ ℝ × ℝ where
  toFun := toP
  invFun p := ⟨p.1, p.2⟩
  left_inv g := rfl
  right_inv p := rfl

noncomputable def hom : Aff ≃ₜ ℝ × ℝ := eqv.toHomeomorphOfIsInducing ⟨rfl⟩

instance : T2Space Aff := hom.isEmbedding.t2Space

instance : LocallyCompactSpace Aff := hom.isClosedEmbedding.locallyCompactSpace

/-- The dilation subgroup. -/
def D : Subgroup Aff where
  carrier := {g | g.b = 0}
  one_mem' := rfl
  mul_mem' := by
    intro a c ha hc
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hc]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    simp [ha]

theorem D_closed : IsClosed (D : Set Aff) := isClosed_eq continuous_b continuous_const

theorem rel_iff (g h : Aff) : (QuotientGroup.mk g : Aff ⧸ D) = QuotientGroup.mk h ↔ g.b = h.b := by
  rw [QuotientGroup.eq]
  change (g⁻¹ * h).b = 0 ↔ _
  simp only [mul_b, inv_b, inv_s]
  constructor
  · intro h0
    have hpos : 0 < Real.exp (-g.s) := Real.exp_pos _
    have : Real.exp (-g.s) * (h.b - g.b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · intro h0; rw [h0]; ring

noncomputable def phi : Aff ⧸ D → ℝ :=
  Quotient.lift (fun g : Aff => g.b) (fun g h hgh => (rel_iff g h).1 (Quotient.sound hgh))

@[simp] theorem phi_mk (g : Aff) : phi (QuotientGroup.mk g) = g.b := rfl

theorem continuous_phi : Continuous phi := continuous_b.quotient_lift _

theorem phi_smul (a : Aff) (x : Aff ⧸ D) : phi (a • x) = a.b + Real.exp a.s * phi x := by
  induction x using QuotientGroup.induction_on with
  | H g => rfl

theorem lhs_zero (μ : OMA.S_mo_511530.InvariantRadon Aff ⊤ D) : μ.1 = 0 := by
  letI : MeasurableSpace (Aff ⧸ D) := borel (Aff ⧸ D)
  haveI : BorelSpace (Aff ⧸ D) := ⟨rfl⟩
  obtain ⟨μ, hreg, _, hinv⟩ := μ
  show μ = 0
  have hm : Measurable phi := continuous_phi.measurable
  have inv' : ∀ (a : Aff) (S : Set ℝ), MeasurableSet S →
      μ (phi ⁻¹' {t | a.b + Real.exp a.s * t ∈ S}) = μ (phi ⁻¹' S) := by
    intro a S hS
    have := hinv a (Subgroup.mem_top a) (phi ⁻¹' S) (hm hS)
    rw [← this]
    congr 1
    ext x
    simp [phi_smul]
  -- the compact set
  set K : Set (Aff ⧸ D) :=
    (fun c : ℝ => (QuotientGroup.mk (⟨0, c⟩ : Aff) : Aff ⧸ D)) '' Set.Icc 0 1 with hK
  have hKc : IsCompact K := by
    refine isCompact_Icc.image ?_
    exact QuotientGroup.continuous_mk.comp (continuous_to continuous_const continuous_id)
  have hIK : phi ⁻¹' Set.Ico 0 1 ⊆ K := by
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      simp only [Set.mem_preimage, phi_mk, Set.mem_Ico] at hx
      refine ⟨g.b, ⟨hx.1, hx.2.le⟩, ?_⟩
      exact (rel_iff _ _).2 rfl
  have hfin : μ (phi ⁻¹' Set.Ico 0 1) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hIK) (hKc.measure_lt_top)).ne
  have h1 : μ (phi ⁻¹' Set.Ico 0 (1 / 2)) = μ (phi ⁻¹' Set.Ico 0 1) := by
    rw [← inv' ⟨Real.log 2, 0⟩ (Set.Ico 0 1) measurableSet_Ico]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_setOf_eq,
      Real.exp_log (by norm_num : (0:ℝ) < 2), zero_add]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have h2 : μ (phi ⁻¹' Set.Ico (1 / 2) 1) = μ (phi ⁻¹' Set.Ico 0 (1 / 2)) := by
    rw [← inv' ⟨0, -(1 / 2)⟩ (Set.Ico 0 (1 / 2)) measurableSet_Ico]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_setOf_eq, Real.exp_zero, one_mul]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hsplit : μ (phi ⁻¹' Set.Ico 0 1)
      = μ (phi ⁻¹' Set.Ico 0 (1 / 2)) + μ (phi ⁻¹' Set.Ico (1 / 2) 1) := by
    rw [← measure_union _ (hm measurableSet_Ico)]
    · congr 1
      rw [← Set.preimage_union, Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
    · refine Disjoint.preimage _ ?_
      exact Set.Ico_disjoint_Ico_same
  have hI0 : μ (phi ⁻¹' Set.Ico 0 1) = 0 := by
    rw [h2, h1] at hsplit
    set m := μ (phi ⁻¹' Set.Ico 0 1)
    have : m + m = m + 0 := by rw [add_zero]; exact hsplit.symm
    exact (ENNReal.add_right_inj hfin).1 this
  have hn : ∀ n : ℤ, μ (phi ⁻¹' Set.Ico (n : ℝ) (n + 1)) = 0 := by
    intro n
    rw [← hI0, ← inv' ⟨0, -(n : ℝ)⟩ (Set.Ico 0 1) measurableSet_Ico]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_setOf_eq, Real.exp_zero, one_mul]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have huniv : (Set.univ : Set (Aff ⧸ D)) = ⋃ n : ℤ, phi ⁻¹' Set.Ico (n : ℝ) (n + 1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ico, true_iff]
    exact ⟨⌊phi x⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  apply Measure.measure_univ_eq_zero.1
  rw [huniv]
  exact measure_iUnion_null hn

theorem reg_point {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [Subsingleton X]
    (μ : Measure X) [IsFiniteMeasure μ] : μ.Regular ∧ μ.InnerRegular := by
  have hopen : ∀ s : Set X, IsOpen s := by
    intro s
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; exact isOpen_empty
    · have : s = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      rw [this]; exact isOpen_univ
  have hcpt : ∀ s : Set X, IsCompact s := fun s => s.toFinite.isCompact
  refine ⟨{ lt_top_of_isCompact := fun _ _ => measure_lt_top μ _
            outerRegular := fun A _ r hr => ⟨A, subset_rfl, hopen A, hr⟩
            innerRegular := fun U _ r hr => ⟨U, subset_rfl, hcpt U, hr⟩ }, ?_⟩
  exact ⟨fun U _ r hr => ⟨U, subset_rfl, hcpt U, hr⟩⟩

end OMA.D511530

open OMA.D511530 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro h
  obtain ⟨e⟩ := h Aff ⊤ D isClosed_univ D_closed
  letI : MeasurableSpace (Aff ⧸ (⊤ : Subgroup Aff)) := borel _
  haveI : Subsingleton (Aff ⧸ (⊤ : Subgroup Aff)) := QuotientGroup.subsingleton_quotient_top
  have hinv : ∀ (ν : Measure (Aff ⧸ (⊤ : Subgroup Aff))), ∀ a ∈ D,
      ∀ s : Set (Aff ⧸ (⊤ : Subgroup Aff)), MeasurableSet s →
        ν ((fun x : Aff ⧸ (⊤ : Subgroup Aff) => a • x) ⁻¹' s) = ν s := by
    intro ν a _ s _
    congr 1
    ext x
    simp only [Set.mem_preimage]
    rw [Subsingleton.elim (a • x) x]
  let x0 : Aff ⧸ (⊤ : Subgroup Aff) := QuotientGroup.mk 1
  let u : OMA.S_mo_511530.InvariantRadon Aff D ⊤ :=
    ⟨0, (reg_point 0).1, (reg_point 0).2, hinv 0⟩
  let v : OMA.S_mo_511530.InvariantRadon Aff D ⊤ :=
    ⟨Measure.dirac x0, (reg_point _).1, (reg_point _).2, hinv _⟩
  have huv : u = v := by
    apply e.symm.injective
    apply Subtype.ext
    rw [lhs_zero, lhs_zero]
  have := congrArg (fun w : OMA.S_mo_511530.InvariantRadon Aff D ⊤ => w.1 Set.univ) huv
  simp [u, v] at this
