import OMAStatements.S_mo_313080
namespace OMAProof_mo_313080
open MeasureTheory ProbabilityTheory Set OMA.S_mo_313080
open scoped ENNReal
variable {X : Type} [MeasurableSpace X] {K : Kernel X X} [IsMarkovKernel K]
  {P Q G : Measure X}

omit [IsMarkovKernel K] in
lemma domination (h : K ∘ₘ P = P) (hne : P ≠ 0) (hK : ∀ x, G ≪ K x) : G ≪ P := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hP
  letI : (ae P).NeBot := ae_neBot.mpr hne
  rw [← h, Measure.bind_apply hs K.aemeasurable] at hP
  obtain ⟨x,hx⟩ := ((lintegral_eq_zero_iff (K.measurable_coe hs)).mp hP).exists
  exact hK x hx

omit [IsMarkovKernel K] in
lemma monotoneK (K : Kernel X X) (h : P ≤ Q) : K ∘ₘ P ≤ K ∘ₘ Q := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.bind_apply hs K.aemeasurable,Measure.bind_apply hs K.aemeasurable]
  exact lintegral_mono' h le_rfl

omit [IsMarkovKernel K] in
lemma remainder [IsFiniteMeasure Q] (h : K ∘ₘ P = P) (hq : K ∘ₘ Q = Q) (hl : Q ≤ P) :
    K ∘ₘ (P - Q) = P - Q := by
  apply (Measure.add_right_inj Q _ _).mp
  calc
    Q + (K ∘ₘ (P - Q)) = (K ∘ₘ Q) + (K ∘ₘ (P - Q)) := by rw [hq]
    _ = K ∘ₘ (P - Q + Q) := by rw [Measure.comp_add,add_comm]
    _ = Q + (P - Q) := by rw [Measure.sub_add_cancel_of_le hl,h,add_comm,Measure.sub_add_cancel_of_le hl]

lemma compare [IsFiniteMeasure P] (h : K ∘ₘ P = P) (hq : K ∘ₘ Q = Q)
    (hK : ∀ x, G ≪ K x) {A : Set X} (hs : MeasurableSet A)
    (ha : G A ≠ 0) (he : P A = Q A) : P = Q := by
  let R := P ⊓ Q
  have hp : R ≤ P := inf_le_left
  have hq' : R ≤ Q := inf_le_right
  letI : IsFiniteMeasure R := isFiniteMeasure_of_le P hp
  have hl : K ∘ₘ R ≤ R := le_inf ((monotoneK K hp).trans_eq h) ((monotoneK K hq').trans_eq hq)
  have hr : K ∘ₘ R = R :=
    Measure.eq_of_le_of_measure_univ_eq hl Measure.comp_apply_univ
  have hd : Disjoint (P - R) (Q - R) := by
    intro S hS hT
    have hsR : S + R ≤ R := le_inf
      ((add_le_add_left hS R).trans_eq (Measure.sub_add_cancel_of_le hp))
      ((add_le_add_left hT R).trans_eq (Measure.sub_add_cancel_of_le hq'))
    have heq : S + R = R := le_antisymm hsR (fun s => by rw [Measure.add_apply]; exact le_add_self)
    have hh := congrArg (fun μ : Measure X => μ - R) heq
    have zero : S = 0 := by simpa [Measure.add_sub_cancel] using hh
    exact zero.le
  have same : (P - R) A = (Q - R) A := by
    rw [Measure.sub_apply hs hp, Measure.sub_apply hs hq', he]
  have zeroA : (P - R) A = 0 := by
    by_contra hn
    have hn' : P - R ≠ 0 := fun hh => hn (by rw [hh]; rfl)
    have hn'' : Q - R ≠ 0 := fun hh => hn (by rw [same,hh]; rfl)
    have hsing := (Measure.mutuallySingular_iff_disjoint.mpr hd).mono_ac
      (domination (remainder h hr hp) hn' hK) (domination (remainder hq hr hq') hn'' hK)
    have hz : G = 0 := disjoint_self.mp (Measure.mutuallySingular_iff_disjoint.mp hsing)
    exact ha (by rw [hz]; rfl)
  have p0 : P - R = 0 := by
    by_contra hne
    exact ha (domination (remainder h hr hp) hne hK zeroA)
  have q0 : Q - R = 0 := by
    by_contra hne
    exact ha (domination (remainder hq hr hq') hne hK (same.symm.trans zeroA))
  have ep := Measure.sub_add_cancel_of_le hp
  have eq := Measure.sub_add_cancel_of_le hq'
  rw [p0,zero_add] at ep
  rw [q0,zero_add] at eq
  exact ep.symm.trans eq

lemma classify [IsProbabilityMeasure P] (h : K ∘ₘ P = P) (hg : K ∘ₘ G = G)
    (hK : ∀ x, G ≪ K x) {A : Set X} (hs : MeasurableSet A) (ha : G A ≠ 0) (hf : G A ≠ ∞) :
    G univ ≠ ∞ ∧ P = (G univ)⁻¹ • G := by
  let c := P A / G A
  have hcg : K ∘ₘ (c • G) = c • G := by rw [Measure.comp_smul,hg]
  have he : P A = (c • G) A := by
    rw [Measure.smul_apply,smul_eq_mul]
    exact (ENNReal.div_mul_cancel ha hf).symm
  have hp := compare h hcg hK hs ha he
  have hon : c * G univ = 1 := by
    have hv := congrArg (fun μ : Measure X => μ univ) hp
    simpa [Measure.smul_apply,smul_eq_mul] using hv.symm
  have hn : G univ ≠ 0 := fun hz => ha (measure_mono_null (subset_univ _) hz)
  have hc : c ≠ 0 := by intro hh; simp [hh] at hon
  have ht : G univ ≠ ∞ := by intro hh; simp [hh,hc] at hon
  have e : c = (G univ)⁻¹ := by
    calc
      c = c * (G univ * (G univ)⁻¹) := by rw [ENNReal.mul_inv_cancel hn ht,mul_one]
      _ = _ := by rw [← mul_assoc, hon, one_mul]
  exact ⟨ht, e ▸ hp⟩
end OMAProof_mo_313080

open MeasureTheory ProbabilityTheory Set OMA.S_mo_313080 OMAProof_mo_313080
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_313080.main := by
  intro X m dx U β K _ G hg hk A hs ha hf
  have h (π : Measure X) [IsProbabilityMeasure π] (hp : Invariant K π) :=
    classify (hp 1 zero_lt_one) (hg 1 zero_lt_one) hk hs ha hf
  refine ⟨⟨?_, ?_⟩, fun π hπ hp => (h π hp).2⟩
  · rintro ⟨π,hπ,hp⟩
    exact (h π hp).1
  · intro ht
    have hn : G univ ≠ 0 := fun hz => ha (measure_mono_null (subset_univ _) hz)
    refine ⟨(G univ)⁻¹ • G, ⟨?_⟩, ?_⟩
    · rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hn ht]
    · intro t hpos
      rw [Measure.comp_smul,hg t hpos]
