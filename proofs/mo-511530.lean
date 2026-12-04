import OMAStatements.S_mo_511530
import Mathlib.GroupTheory.SemidirectProduct

open MeasureTheory Set Topology

namespace OMA.M511530

universe u

noncomputable def scale (n : Multiplicative ℤ) : ℝ := (2 : ℝ) ^ n.toAdd

lemma scale_mul (n m : Multiplicative ℤ) : scale (n * m) = scale n * scale m := by
  exact zpow_add₀ (by norm_num) _ _

lemma scale_one : scale 1 = 1 := by
  exact zpow_zero _

lemma scale_inv_mul (n : Multiplicative ℤ) : scale n⁻¹ * scale n = 1 := by
  rw [← scale_mul, inv_mul_cancel, scale_one]

noncomputable def phi : Multiplicative ℤ →* MulAut (Multiplicative ℝ) where
  toFun n :=
    { toFun := fun x => Multiplicative.ofAdd (scale n * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (scale n⁻¹ * x.toAdd)
      left_inv := fun x => by
        change scale n⁻¹ * (scale n * x.toAdd) = x.toAdd
        rw [← mul_assoc, scale_inv_mul, one_mul]
      right_inv := fun x => by
        change scale n * (scale n⁻¹ * x.toAdd) = x.toAdd
        rw [← mul_assoc, mul_comm (scale n), scale_inv_mul, one_mul]
      map_mul' := fun x y => by
        change scale n * (x.toAdd + y.toAdd) = scale n * x.toAdd + scale n * y.toAdd
        ring }
  map_one' := by
    ext x
    change scale 1 * x.toAdd = x.toAdd
    rw [scale_one, one_mul]
  map_mul' n m := by
    ext x
    change scale (n * m) * x.toAdd = scale n * (scale m * x.toAdd)
    rw [scale_mul, mul_assoc]

abbrev G := ULift.{u} (SemidirectProduct (Multiplicative ℝ) (Multiplicative ℤ) phi)

def pair : G.{u} ≃ ℝ × ℤ where
  toFun g := (g.down.left.toAdd, g.down.right.toAdd)
  invFun p := ⟨⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩⟩
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by rintro ⟨a,b⟩; rfl

instance : TopologicalSpace G.{u} := TopologicalSpace.induced pair inferInstance

def ge : G.{u} ≃ₜ ℝ × ℤ where
  toEquiv := pair
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    change Continuous (pair.{u} ∘ pair.{u}.symm)
    rw [pair.self_comp_symm]
    exact continuous_id)

instance : T2Space G.{u} := ge.isEmbedding.t2Space
instance : LocallyCompactSpace G.{u} := ge.isOpenEmbedding.locallyCompactSpace

lemma fst_mul (g h : G.{u}) : (pair (g * h)).1 = (pair g).1 + scale g.down.right * (pair h).1 := rfl

lemma cont_fst : Continuous fun g : G.{u} => (pair g).1 := continuous_fst.comp ge.continuous
lemma cont_snd : Continuous fun g : G.{u} => (pair g).2 := continuous_snd.comp ge.continuous
lemma cont_scale : Continuous fun g : G.{u} => scale g.down.right :=
  (continuous_of_discreteTopology : Continuous fun n : ℤ => scale (Multiplicative.ofAdd n)).comp cont_snd

instance : IsTopologicalGroup G.{u} where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · exact (cont_fst.comp continuous_fst).add ((cont_scale.comp continuous_fst).mul (cont_fst.comp continuous_snd))
    · exact (cont_snd.comp continuous_fst).add (cont_snd.comp continuous_snd)
  continuous_inv := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · change Continuous fun g : G.{u} => scale g.down.right⁻¹ * (-(pair g).1)
      exact ((continuous_of_discreteTopology : Continuous fun n : ℤ => scale (Multiplicative.ofAdd (-n))).comp cont_snd).mul cont_fst.neg
    · exact cont_snd.neg

def B : Subgroup G.{u} where
  carrier := {g | (pair g).1 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change (pair g).1 = 0 at hg
    change (pair h).1 = 0 at hh
    change (pair (g * h)).1 = 0
    simp [fst_mul, hg, hh]
  inv_mem' := by
    intro g hg
    change (pair g).1 = 0 at hg
    change scale g.down.right⁻¹ * (-(pair g).1) = 0
    simp [hg]

lemma closed_B : IsClosed (B : Set G.{u}) := isClosed_eq cont_fst continuous_const

noncomputable def coord : G.{u} ⧸ B → ℝ :=
  Quotient.lift (fun g => (pair g).1) (by
    intro g h e
    have he : (pair (g⁻¹ * h)).1 = 0 := QuotientGroup.leftRel_apply.mp e
    have he' := fst_mul g (g⁻¹ * h)
    rw [mul_inv_cancel_left, he, mul_zero, add_zero] at he'
    exact he'.symm)

lemma coord_mk (g : G.{u}) : coord (QuotientGroup.mk g : G ⧸ B) = (pair g).1 := rfl

lemma coord_smul (g : (⊤ : Subgroup G.{u})) (q : G.{u} ⧸ B) :
    coord (g • q) = (pair g.val).1 + scale g.val.down.right * coord q := by
  induction q using QuotientGroup.induction_on with
  | H h => exact fst_mul g.val h

lemma coord_inj : Function.Injective (coord : G.{u} ⧸ B → ℝ) := by
  intro q r eq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective r
  rw [coord_mk, coord_mk] at eq
  apply QuotientGroup.eq.mpr
  change (pair (g⁻¹ * h)).1 = 0
  have hh := fst_mul g (g⁻¹ * h)
  rw [mul_inv_cancel_left, eq] at hh
  have hp : scale g.down.right * (pair (g⁻¹ * h)).1 = 0 := by linarith
  exact (mul_eq_zero.mp hp).resolve_left (zpow_ne_zero _ (by norm_num))

noncomputable def qe : G.{u} ⧸ B ≃ₜ ℝ where
  toFun := coord
  invFun := fun x => QuotientGroup.mk (pair.symm (x, 0))
  left_inv q := by apply coord_inj; rfl
  right_inv _ := rfl
  continuous_toFun := (QuotientGroup.isQuotientMap_mk B).continuous_iff.mpr cont_fst
  continuous_invFun := QuotientGroup.continuous_mk.comp (ge.symm.continuous.comp (continuous_id.prodMk continuous_const))

abbrev X := G.{u} ⧸ B

def aff (a : ℝ) (n : ℤ) : (⊤ : Subgroup G.{u}) := ⟨pair.symm (a, n), Subgroup.mem_top _⟩

lemma coord_aff (a : ℝ) (n : ℤ) (q : X.{u}) :
    coord (aff a n • q) = a + ((2 : ℝ) ^ n) * coord q := coord_smul _ _

lemma zero_of_inv (p : S_mo_511530.invariantRadonMeasures (⊤ : Subgroup G.{u}) B) :
    letI : MeasurableSpace X.{u} := borel X.{u}
    (show Measure X.{u} from p.1) = 0 := by
  let ms : MeasurableSpace X.{u} := borel X.{u}
  let bs : BorelSpace X.{u} := ⟨rfl⟩
  let μ : Measure X.{u} := p.1
  have hr : μ.Regular := p.2.1
  have hi : SMulInvariantMeasure (⊤ : Subgroup G.{u}) X.{u} μ := p.2.2
  let S (a b : ℝ) : Set X.{u} := coord ⁻¹' Ico a b
  have hS (a b : ℝ) : MeasurableSet (S a b) :=
    measurableSet_Ico.preimage qe.continuous.measurable
  have htrans (a : ℝ) : μ (S a (a + 1)) = μ (S 0 1) := by
    have hp : (fun q : X.{u} => aff (-a) 0 • q) ⁻¹' S 0 1 = S a (a + 1) := by
      ext q
      change (0 ≤ coord (aff (-a) 0 • q) ∧ coord (aff (-a) 0 • q) < 1) ↔
        (a ≤ coord q ∧ coord q < a + 1)
      rw [coord_aff, zpow_zero, one_mul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simpa only [hp] using hi.measure_preimage_smul (aff (-a) 0) (hS 0 1)
  have hdil : μ (S 0 1) = μ (S 0 2) := by
    have hp : (fun q : X.{u} => aff 0 1 • q) ⁻¹' S 0 2 = S 0 1 := by
      ext q
      change (0 ≤ coord (aff 0 1 • q) ∧ coord (aff 0 1 • q) < 2) ↔
        (0 ≤ coord q ∧ coord q < 1)
      rw [coord_aff, zpow_one, zero_add]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simpa only [hp] using hi.measure_preimage_smul (aff 0 1) (hS 0 2)
  have hsplit : S 0 1 ∪ S 1 2 = S 0 2 := by
    ext q
    change ((0 ≤ coord q ∧ coord q < 1) ∨ (1 ≤ coord q ∧ coord q < 2)) ↔
      (0 ≤ coord q ∧ coord q < 2)
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      rcases lt_or_ge (coord q) 1 with h | h
      · exact Or.inl ⟨h₁, h⟩
      · exact Or.inr ⟨h, h₂⟩
  have hdisj : Disjoint (S 0 1) (S 1 2) := by
    refine Set.disjoint_left.mpr (fun {q} hx hy => ?_)
    exact not_lt_of_ge (show 1 ≤ coord q from hy.1) (show coord q < 1 from hx.2)
  have htr : μ (S 1 2) = μ (S 0 1) := by convert htrans 1 using 1 <;> norm_num
  have hadd : μ (S 0 1) = μ (S 0 1) + μ (S 0 1) := calc
    μ (S 0 1) = μ (S 0 2) := hdil
    _ = μ (S 0 1) + μ (S 1 2) := by rw [← hsplit, measure_union hdisj (hS 1 2)]
    _ = _ := congrArg (μ (S 0 1) + ·) htr
  have hc : IsCompact (coord ⁻¹' Icc (0 : ℝ) 1 : Set X.{u}) :=
    qe.isCompact_preimage.mpr isCompact_Icc
  have hf : μ (S 0 1) ≠ ⊤ := (lt_of_le_of_lt (measure_mono (preimage_mono Ico_subset_Icc_self)) hc.measure_lt_top).ne
  have hz : μ (S 0 1) = 0 := by
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hf hf] at hreal
    have he : (μ (S 0 1)).toReal = 0 := by linarith
    simpa [he] using (ENNReal.ofReal_toReal hf).symm
  have hcover : (⋃ n : ℤ, S (n : ℝ) ((n : ℝ) + 1)) = univ := by
    apply eq_univ_of_forall
    intro q
    exact mem_iUnion.mpr ⟨⌊coord q⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have hnull : μ univ = 0 := by
    rw [← hcover]
    exact measure_iUnion_null fun n => (htrans n).trans hz
  change μ = 0
  apply Measure.ext
  intro s hs
  simpa using (measure_mono_null (μ := μ) (subset_univ s) hnull)

lemma left_small : Subsingleton (S_mo_511530.invariantRadonMeasures (⊤ : Subgroup G.{u}) B) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  exact (zero_of_inv a).trans (zero_of_inv b).symm

lemma regular_subsingle {Y : Type*} [TopologicalSpace Y] [Subsingleton Y]
    [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] : μ.Regular := by
  have hd (s : Set Y) : s = ∅ ∨ s = univ := by
    rcases s.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · exact Or.inl h
    · exact Or.inr (eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy)
  have ho (s : Set Y) : IsOpen s := by
    rcases hd s with h | h
    · rw [h]; exact isOpen_empty
    · rw [h]; exact isOpen_univ
  have hc (s : Set Y) : IsCompact s := by
    rcases hd s with h | h
    · rw [h]; exact isCompact_empty
    · rw [h]; exact isCompact_univ
  have hoμ : μ.OuterRegular := ⟨fun {s} _ _ hr => ⟨s, Subset.rfl, ho s, hr⟩⟩
  exact ⟨fun {s} _ _ hr => ⟨s, Subset.rfl, hc s, hr⟩⟩

lemma right_large : ¬ Subsingleton (S_mo_511530.invariantRadonMeasures B.op (⊤ : Subgroup G.{u}).op) := by
  let Y := G.{u}ᵐᵒᵖ ⧸ (⊤ : Subgroup G.{u}).op
  let ms : MeasurableSpace Y := borel Y
  have htop : (⊤ : Subgroup G.{u}).op = ⊤ :=
    le_antisymm le_top (fun x _ => Subgroup.mem_top x.unop)
  have hY : Subsingleton Y := QuotientGroup.subsingleton_iff.mpr htop
  let y : Y := QuotientGroup.mk 1
  let μ : Measure Y := Measure.dirac y
  have hm : SMulInvariantMeasure B.op Y μ := by
    constructor
    intro c s hs
    have he : (fun x : Y => c • x) = id := funext (fun x => Subsingleton.elim _ _)
    simp [he]
  let a : S_mo_511530.invariantRadonMeasures B.op (⊤ : Subgroup G.{u}).op := ⟨μ, regular_subsingle μ, hm⟩
  let b : S_mo_511530.invariantRadonMeasures B.op (⊤ : Subgroup G.{u}).op := ⟨0, inferInstance, inferInstance⟩
  intro h
  have he : μ = 0 := congrArg Subtype.val (h.elim a b)
  exact (show μ ≠ 0 from Measure.dirac_ne_zero) he

end OMA.M511530

open OMA.M511530

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro h
  obtain ⟨e⟩ := h G ⊤ B isClosed_univ closed_B
  exact right_large ⟨fun a b => e.symm.injective (left_small.elim _ _)⟩
