import OMAStatements.S_mo_511530

namespace OMA.S_mo_511530_Disproof

open MeasureTheory
open OMA.S_mo_511530

def Aff : Type := ℤ × ℝ

def mkAff (n : ℤ) (x : ℝ) : Aff := (n, x)

instance : TopologicalSpace Aff := inferInstanceAs (TopologicalSpace (ℤ × ℝ))
instance : T2Space Aff := inferInstanceAs (T2Space (ℤ × ℝ))
instance : LocallyCompactSpace Aff := inferInstanceAs (LocallyCompactSpace (ℤ × ℝ))

noncomputable instance : Group Aff where
  one := ((0 : ℤ), (0 : ℝ))
  mul a b := (a.1 + b.1, a.2 + (2 : ℝ) ^ a.1 * b.2)
  inv a := (-a.1, -(2 : ℝ) ^ (-a.1) * a.2)
  mul_assoc a b c := by
    apply Prod.ext
    · exact add_assoc a.1 b.1 c.1
    · change a.2 + (2 : ℝ) ^ a.1 * b.2 + (2 : ℝ) ^ (a.1 + b.1) * c.2 =
        a.2 + (2 : ℝ) ^ a.1 * (b.2 + (2 : ℝ) ^ b.1 * c.2)
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
  one_mul a := by
    apply Prod.ext
    · exact zero_add a.1
    · change (0 : ℝ) + (2 : ℝ) ^ (0 : ℤ) * a.2 = a.2
      simp
  mul_one a := by
    apply Prod.ext
    · exact add_zero a.1
    · change a.2 + (2 : ℝ) ^ a.1 * (0 : ℝ) = a.2
      simp
  inv_mul_cancel a := by
    apply Prod.ext
    · exact neg_add_cancel a.1
    · change -(2 : ℝ) ^ (-a.1) * a.2 + (2 : ℝ) ^ (-a.1) * a.2 = 0
      ring

instance : IsTopologicalGroup Aff where
  continuous_mul := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)
    · have hpow : Continuous (fun p : Aff × Aff => (2 : ℝ) ^ p.1.1) :=
        (continuous_of_discreteTopology : Continuous (fun n : ℤ => (2 : ℝ) ^ n)).comp
          (continuous_fst.comp continuous_fst)
      exact (continuous_snd.comp continuous_fst).add (hpow.mul (continuous_snd.comp continuous_snd))
  continuous_inv := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_fst.neg
    · have hpow : Continuous (fun a : Aff => -(2 : ℝ) ^ (-a.1)) :=
        (continuous_of_discreteTopology : Continuous (fun n : ℤ => -(2 : ℝ) ^ (-n))).comp
          continuous_fst
      exact hpow.mul continuous_snd

def B : Subgroup Aff where
  carrier := { p : Aff | p.2 = 0 }
  mul_mem' {a b} ha hb := by
    change a.2 + (2 : ℝ) ^ a.1 * b.2 = 0
    rw [ha, hb]
    ring
  one_mem' := rfl
  inv_mem' {a} ha := by
    change -(2 : ℝ) ^ (-a.1) * a.2 = 0
    rw [ha]
    ring

lemma B_closed : IsClosed (B : Set Aff) := by
  change IsClosed { p : ℤ × ℝ | p.2 = 0 }
  exact isClosed_singleton.preimage continuous_snd

lemma q_well_defined (a b : Aff) (h : a⁻¹ * b ∈ B) : a.2 = b.2 := by
  change -(2 : ℝ) ^ (-a.1) * a.2 + (2 : ℝ) ^ (-a.1) * b.2 = 0 at h
  have h2 : (2 : ℝ) ^ (-a.1) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h3 : (2 : ℝ) ^ (-a.1) * (b.2 - a.2) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with hz | hba
  · exact absurd hz h2
  · linarith

noncomputable def q (z : Aff ⧸ B) : ℝ :=
  Quotient.lift (fun p : Aff => p.2)
    (fun a b hab => by
      have h : a⁻¹ * b ∈ B := QuotientGroup.leftRel_apply.mp hab
      exact q_well_defined a b h) z

lemma q_mk (p : Aff) : q (QuotientGroup.mk p) = p.2 := rfl

lemma continuous_q : Continuous q :=
  Continuous.quotient_lift continuous_snd _

noncomputable def r (x : ℝ) : Aff ⧸ B :=
  QuotientGroup.mk ((0 : ℤ), x)

lemma continuous_r : Continuous r :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

lemma r_q (z : Aff ⧸ B) : r (q z) = z := by
  induction z using QuotientGroup.induction_on with
  | H p =>
    rw [q_mk]
    apply QuotientGroup.eq.mpr
    change (-(0 : ℤ) + p.1, -(2 : ℝ) ^ (-(0 : ℤ)) * p.2 + (2 : ℝ) ^ (-(0 : ℤ)) * p.2).2 = 0
    ring

lemma q_smul (g : Aff) (z : Aff ⧸ B) : q (g • z) = g.2 + (2 : ℝ) ^ g.1 * q z := by
  induction z using QuotientGroup.induction_on with
  | H p =>
    change q (QuotientGroup.mk (g * p)) = g.2 + (2 : ℝ) ^ g.1 * p.2
    rw [q_mk]
    rfl

lemma invariant_top_B_eq_zero (μ : InvariantRadon Aff ⊤ B) : μ.1 = 0 := by
  let : MeasurableSpace (Aff ⧸ B) := borel (Aff ⧸ B)
  have : BorelSpace (Aff ⧸ B) := ⟨rfl⟩
  rcases μ with ⟨m, hreg, _, hinv⟩
  have hq_meas : Measurable q := continuous_q.measurable
  let K : Set (Aff ⧸ B) := r '' Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.image continuous_r
  have hK_lt : m K < ⊤ := hK_comp.measure_lt_top
  let S0 : Set (Aff ⧸ B) := q ⁻¹' Set.Ico (0 : ℝ) 1
  let S1 : Set (Aff ⧸ B) := q ⁻¹' Set.Ico (1 : ℝ) 2
  let S2 : Set (Aff ⧸ B) := q ⁻¹' Set.Ico (0 : ℝ) 2
  have hS0_meas : MeasurableSet S0 := measurableSet_Ico.preimage hq_meas
  have hS1_meas : MeasurableSet S1 := measurableSet_Ico.preimage hq_meas
  have hS2_meas : MeasurableSet S2 := measurableSet_Ico.preimage hq_meas
  have hS0_sub_K : S0 ⊆ K := by
    intro z hz
    refine ⟨q z, ⟨hz.1, le_of_lt hz.2⟩, r_q z⟩
  have hS0_lt : m S0 < ⊤ := lt_of_le_of_lt (measure_mono hS0_sub_K) hK_lt
  have h_dil : m S2 = m S0 := by
    have hpre : (fun z : Aff ⧸ B => (mkAff 1 0) • z) ⁻¹' S2 = S0 := by
      ext z
      simp only [Set.mem_preimage, S2, S0, Set.mem_Ico]
      rw [q_smul]
      change 0 ≤ (0 : ℝ) + (2 : ℝ) ^ (1 : ℤ) * q z ∧ (0 : ℝ) + (2 : ℝ) ^ (1 : ℤ) * q z < 2 ↔
        0 ≤ q z ∧ q z < 1
      norm_num
    rw [← hpre]
    exact (hinv (mkAff 1 0) trivial S2 hS2_meas).symm
  have h_shift : m S1 = m S0 := by
    have hpre : (fun z : Aff ⧸ B => (mkAff 0 1) • z) ⁻¹' S1 = S0 := by
      ext z
      simp only [Set.mem_preimage, S1, S0, Set.mem_Ico]
      rw [q_smul]
      change 1 ≤ (1 : ℝ) + (2 : ℝ) ^ (0 : ℤ) * q z ∧ (1 : ℝ) + (2 : ℝ) ^ (0 : ℤ) * q z < 2 ↔
        0 ≤ q z ∧ q z < 1
      norm_num
      intro _
      constructor <;> intro h <;> linarith
    rw [← hpre]
    exact (hinv (mkAff 0 1) trivial S1 hS1_meas).symm
  have h_union : S2 = S0 ∪ S1 := by
    ext z
    simp only [S2, S0, S1, Set.mem_union, Set.mem_preimage, Set.mem_Ico]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hlt : q z < 1
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨not_lt.mp hlt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
  have h_disj : Disjoint S0 S1 := by
    rw [Set.disjoint_left]
    intro z hz0 hz1
    simp only [S0, S1, Set.mem_preimage, Set.mem_Ico] at hz0 hz1
    linarith
  have hS0_add : m S0 = m S0 + m S0 := by
    calc
      m S0 = m S2 := h_dil.symm
      _ = m (S0 ∪ S1) := by rw [h_union]
      _ = m S0 + m S1 := measure_union h_disj hS1_meas
      _ = m S0 + m S0 := by rw [h_shift]
  have hS0_zero : m S0 = 0 := by
    have htr := congrArg ENNReal.toReal hS0_add
    rw [ENNReal.toReal_add hS0_lt.ne hS0_lt.ne] at htr
    have htr0 : (m S0).toReal = 0 := by linarith
    rcases (ENNReal.toReal_eq_zero_iff (m S0)).mp htr0 with h0 | htop
    · exact h0
    · exact absurd htop hS0_lt.ne
  have hSk_zero : ∀ k : ℤ, m (q ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1)) = 0 := by
    intro k
    have hpre : (fun z : Aff ⧸ B => (mkAff 0 (k : ℝ)) • z) ⁻¹'
        (q ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1)) = S0 := by
      ext z
      simp only [Set.mem_preimage, S0, Set.mem_Ico]
      rw [q_smul]
      change (k : ℝ) ≤ (k : ℝ) + (2 : ℝ) ^ (0 : ℤ) * q z ∧
          (k : ℝ) + (2 : ℝ) ^ (0 : ℤ) * q z < (k : ℝ) + 1 ↔
        0 ≤ q z ∧ q z < 1
      norm_num
    have hmk := hinv (mkAff 0 (k : ℝ)) trivial (q ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1))
      (measurableSet_Ico.preimage hq_meas)
    rw [hpre, hS0_zero] at hmk
    exact hmk.symm
  have huniv : (Set.univ : Set (Aff ⧸ B)) = ⋃ k : ℤ, q ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext z
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ico, true_iff]
    exact ⟨⌊q z⌋, Int.floor_le (q z), Int.lt_floor_add_one (q z)⟩
  have h_univ_zero : m Set.univ = 0 := by
    rw [huniv]
    exact measure_iUnion_null hSk_zero
  exact Measure.measure_univ_eq_zero.mp h_univ_zero

instance : Subsingleton (InvariantRadon Aff ⊤ B) where
  allEq a b := by
    apply Subtype.ext
    rw [invariant_top_B_eq_zero a, invariant_top_B_eq_zero b]

lemma two_elements_B_top : ∃ a b : InvariantRadon Aff B ⊤, a ≠ b := by
  let : MeasurableSpace (Aff ⧸ (⊤ : Subgroup Aff)) := borel (Aff ⧸ (⊤ : Subgroup Aff))
  have : Subsingleton (Aff ⧸ (⊤ : Subgroup Aff)) := by
    refine ⟨fun x y => by
      induction x using QuotientGroup.induction_on with
      | H a =>
        induction y using QuotientGroup.induction_on with
        | H b => exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  have : T2Space (Aff ⧸ (⊤ : Subgroup Aff)) := ⟨fun x y h => absurd (Subsingleton.elim x y) h⟩
  have : CompactSpace (Aff ⧸ (⊤ : Subgroup Aff)) := Finite.compactSpace
  have : BorelSpace (Aff ⧸ (⊤ : Subgroup Aff)) := ⟨rfl⟩
  let mk_reg (μ : Measure (Aff ⧸ (⊤ : Subgroup Aff))) [IsFiniteMeasure μ] : μ.Regular :=
    { outerRegular := fun A _ r hr => ⟨A, Set.Subset.rfl, by
        rcases Set.eq_empty_or_nonempty A with rfl | hne
        · exact isOpen_empty
        · have hA : A = Set.univ := Set.eq_univ_iff_forall.mpr fun x =>
            let ⟨y, hy⟩ := hne
            Subsingleton.elim x y ▸ hy
          rw [hA]
          exact isOpen_univ, hr⟩
      innerRegular := fun U _ r hr => ⟨U, Set.Subset.rfl, (Set.toFinite U).isCompact, hr⟩
      lt_top_of_isCompact := fun K _ => measure_lt_top μ K }
  let mk_inner (μ : Measure (Aff ⧸ (⊤ : Subgroup Aff))) : μ.InnerRegular :=
    ⟨fun s _ r hr => ⟨s, Set.Subset.rfl, (Set.toFinite s).isCompact, hr⟩⟩
  let z0 : InvariantRadon Aff B ⊤ :=
    ⟨0, mk_reg 0, mk_inner 0, fun _ _ _ _ => rfl⟩
  let pt : Aff ⧸ (⊤ : Subgroup Aff) := QuotientGroup.mk (1 : Aff)
  let z1 : InvariantRadon Aff B ⊤ :=
    ⟨Measure.dirac pt, mk_reg (Measure.dirac pt), mk_inner (Measure.dirac pt), by
      intro b _ s _
      have h_id : (fun x : Aff ⧸ (⊤ : Subgroup Aff) => b • x) = id := by
        ext x
        exact Subsingleton.elim _ _
      rw [h_id, Set.preimage_id]⟩
  refine ⟨z0, z1, ?_⟩
  intro h
  have hval : (0 : Measure (Aff ⧸ (⊤ : Subgroup Aff))) = Measure.dirac pt := congrArg Subtype.val h
  have h1 : (0 : Measure (Aff ⧸ (⊤ : Subgroup Aff))) Set.univ = (Measure.dirac pt) Set.univ :=
    congrArg (fun μ => μ Set.univ) hval
  simp at h1

end OMA.S_mo_511530_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro hmain
  obtain ⟨e⟩ := hmain OMA.S_mo_511530_Disproof.Aff ⊤ OMA.S_mo_511530_Disproof.B
    isClosed_univ OMA.S_mo_511530_Disproof.B_closed
  obtain ⟨a, b, hab⟩ := OMA.S_mo_511530_Disproof.two_elements_B_top
  exact hab (e.symm.injective (Subsingleton.elim (e.symm a) (e.symm b)))
