import OMAStatements.S_mo_228203

open Set MeasureTheory ProbabilityTheory Function
open scoped ProbabilityTheory
open OMA.S_mo_228203

namespace OMA.X_mo_228203

abbrev Ω := Draw 0 → Bool
abbrev m0 : MeasurableSpace Ω := inferInstance
noncomputable abbrev fair : Measure Bool := uniformOn univ
noncomputable abbrev μ : Measure Ω := Measure.infinitePi fun _ => fair

def bit (b : Bool) : Value :=
  ⟨if b then 1 else 0, by cases b <;> norm_num, by cases b <;> norm_num⟩

lemma bit_inj : Injective bit := by
  intro a b h
  have := congrArg Subtype.val h
  cases a <;> cases b <;> simp_all [bit]

def dA : Draw 0 := .inl 0
def dB (t : Trial 0) : Draw 0 := .inr ⟨t, none⟩
def t0 : Trial 0 := (0, 0)

def X (j : Draw 0) (ω : Ω) : Value := bit (ω j)
def b (ω : Ω) : Value := bit (xor (ω dA) (ω (dB t0)))
def f (x : Position 0 → Value) : Value := x (.inr ())

abbrev Y (ω : Ω) (t : Trial 0) : Value := f (sampleInput X t ω)
abbrev Z : Ω → Value := f ∘ originalInput X b
abbrev A (ω : Ω) (j : Fin 1) : Value := X (.inl j) ω

noncomputable abbrev mY : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
noncomputable abbrev mA : MeasurableSpace Ω := MeasurableSpace.comap (fun ω : Ω => ω dA) inferInstance
noncomputable abbrev mCoord (j : Draw 0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω : Ω => ω j) inferInstance

def loc (t : Trial 0) : Position 0 → Draw 0
  | .inl _ => dA
  | .inr _ => dB t

lemma loc_inj (t : Trial 0) : Injective (loc t) := by
  rintro (i | ⟨⟩) (j | ⟨⟩) h
  · fin_cases i; fin_cases j; rfl
  · cases h
  · cases h
  · rfl

lemma fair_singleton (x : Bool) : fair {x} = 1 / 2 := by
  rw [fair, uniformOn, cond_apply MeasurableSet.univ, univ_inter,
    Measure.count_singleton, Measure.count_univ]
  norm_num

lemma pi_singleton (x : Position 0 → Bool) :
    Measure.infinitePi (fun _ : Position 0 => fair) {x} = 1 / 4 := by
  have h1 : ({x} : Set (Position 0 → Bool)) =
      ((Finset.univ : Finset (Position 0)) : Set (Position 0)).pi (fun p => {x p}) := by
    ext y; simp [funext_iff]
  rw [h1, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  simp only [fair_singleton, one_div, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit, ← ENNReal.inv_pow]
  norm_num

def twist (x : Position 0 → Bool) : Position 0 → Bool
  | .inl i => x (.inl i)
  | .inr _ => xor (x (.inl 0)) (x (.inr ()))

lemma twist_invol (x : Position 0 → Bool) : twist (twist x) = x := by
  funext p
  rcases p with i | ⟨⟩
  · rfl
  · simp [twist]

lemma twist_preserves :
    (Measure.infinitePi fun _ : Position 0 => fair).map twist =
      Measure.infinitePi fun _ : Position 0 => fair := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
  have hpre : twist ⁻¹' {x} = {twist x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h; rw [← h, twist_invol]
    · intro h; rw [h, twist_invol]
  rw [hpre, pi_singleton, pi_singleton]

end OMA.X_mo_228203

open Set MeasureTheory ProbabilityTheory Function OMA.S_mo_228203 OMA.X_mo_228203 in
open scoped ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228203.main) := by
  intro hmain
  have : IsProbabilityMeasure fair := instIsProbabilityMeasure_uniformOn_univ
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hraw : iIndepFun (fun j (ω : Ω) => ω j) μ := iIndepFun_infinitePi fun _ => measurable_id
  have hX : ∀ j, Measurable (X j) := fun j => Measurable.of_discrete.comp (measurable_pi_apply j)
  have hb : Measurable b :=
    show Measurable ((fun p : Bool × Bool => bit (xor p.1 p.2)) ∘ fun ω : Ω => (ω dA, ω (dB t0))) from
      Measurable.of_discrete.comp ((measurable_pi_apply dA).prodMk (measurable_pi_apply (dB t0)))
  have hXind : iIndepFun X μ := iIndepFun_infinitePi fun _ => Measurable.of_discrete
  have hXlaw : ∀ j j', μ.map (X j) = μ.map (X j') := by
    intro j j'
    have hj (k : Draw 0) : μ.map (X k) = fair.map bit := by
      change μ.map (bit ∘ fun ω : Ω => ω k) = _
      rw [← Measure.map_map (Measurable.of_discrete (f := bit)) (measurable_pi_apply k),
        Measure.infinitePi_map_eval]
    rw [hj j, hj j']
  have hjoint : ∀ t, μ.map (originalInput X b) = μ.map (sampleInput X t) := by
    intro t
    let g : (Position 0 → Bool) → Position 0 → Value := fun x p => bit (x p)
    have hg : Measurable g := measurable_pi_lambda _ fun p =>
      (Measurable.of_discrete (f := bit)).comp (measurable_pi_apply p)
    have hsel (u : Trial 0) : Measurable (fun (ω : Ω) p => ω (loc u p)) :=
      measurable_pi_lambda _ fun p => measurable_pi_apply (loc u p)
    have hs : sampleInput X t = g ∘ fun ω p => ω (loc t p) := by
      rcases t with ⟨j, n⟩
      fin_cases j
      funext ω p
      rcases p with i | ⟨⟩
      · fin_cases i; rfl
      · rfl
    have ho : originalInput X b = (g ∘ twist) ∘ fun ω p => ω (loc t0 p) := by
      funext ω p
      rcases p with i | ⟨⟩
      · fin_cases i; rfl
      · rfl
    rw [ho, hs, ← Measure.map_map (hg.comp Measurable.of_discrete) (hsel t0),
      ← Measure.map_map hg (hsel t),
      Measure.map_infinitePi_infinitePi_of_inj (loc_inj t0),
      Measure.map_infinitePi_infinitePi_of_inj (loc_inj t),
      ← Measure.map_map hg Measurable.of_discrete, twist_preserves]
  have hci : conditionallyIndependent μ mY Z A :=
    (hmain 0 Ω μ f X b (measurable_pi_apply _) hX hb hXind hXlaw hjoint).1
  have hmY : mY ≤ m0 :=
    (measurable_pi_lambda _ fun t => hX (dB t)).comap_le
  have hmA : mA ≤ m0 := (measurable_pi_apply dA).comap_le
  let s : Set Value := {bit true}
  let tset : Set (Fin 1 → Value) := (fun v : Fin 1 → Value => v 0) ⁻¹' {bit true}
  have hs : MeasurableSet s := measurableSet_singleton _
  have ht : MeasurableSet tset := (measurable_pi_apply 0) (measurableSet_singleton _)
  have hae := hci s tset hs ht
  let U : Set Ω := Y ⁻¹' ((fun y : Trial 0 → Value => y t0) ⁻¹' {bit true})
  have hUmY : MeasurableSet[mY] U :=
    ⟨_, (measurable_pi_apply t0) (measurableSet_singleton _), rfl⟩
  have hU : MeasurableSet U := hmY U hUmY
  have hUeq : U = {ω | ω (dB t0) = true} := by
    ext ω; simp [U, Y, f, sampleInput, sampleLabel, X, dB, bit_inj.eq_iff]
  have hAeq : A ⁻¹' tset = {ω | ω dA = true} := by
    ext ω; simp [A, tset, X, dA, bit_inj.eq_iff]
  have hZeq : Z ⁻¹' s = {ω | xor (ω dA) (ω (dB t0)) = true} := by
    ext ω; simp [Z, s, f, originalInput, b, bit_inj.eq_iff]
  have hAmA : MeasurableSet[mA] (A ⁻¹' tset) := by
    rw [hAeq]; exact ⟨{true}, measurableSet_singleton true, rfl⟩
  have hind : Indep mA mY μ := by
    have hm (j : Draw 0) : mCoord j ≤ m0 := (measurable_pi_apply j).comap_le
    have hfam : iIndep mCoord μ := (iIndepFun_iff_iIndep _ _ _).mp hraw
    have hdisj : Disjoint ({dA} : Set (Draw 0)) (range dB) := by
      refine disjoint_left.mpr ?_
      rintro j rfl ⟨u, hu⟩; cases hu
    have hYle : mY ≤ ⨆ t, mCoord (dB t) := by
      rw [show mY = ⨆ t, MeasurableSpace.comap (fun ω : Ω => bit (ω (dB t))) inferInstance from
        MeasurableSpace.comap_process_pi (fun t (ω : Ω) => bit (ω (dB t)))]
      refine iSup_le fun t => le_iSup_of_le t ?_
      change MeasurableSpace.comap (bit ∘ fun ω : Ω => ω (dB t)) inferInstance ≤ mCoord (dB t)
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
    refine indep_of_indep_of_le (indep_iSup_of_disjoint hm hfam hdisj) ?_ ?_
    · exact le_iSup_of_le dA (le_iSup_of_le (mem_singleton dA) le_rfl)
    · exact hYle.trans (iSup_le fun t => le_iSup_of_le (dB t) (le_iSup_of_le (mem_range_self t) le_rfl))
  have hAprob : μ.real (A ⁻¹' tset) = 1 / 2 := by
    rw [hAeq, Measure.real, show {ω : Ω | ω dA = true} = (fun ω : Ω => ω dA) ⁻¹' {true} from rfl,
      ← Measure.map_apply (measurable_pi_apply dA) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, fair_singleton]
    norm_num
  have hcondA : (μ⟦A ⁻¹' tset | mY⟧) =ᵐ[μ] fun _ => (1 / 2 : ℝ) := by
    refine (condExp_indep_eq hmA hmY (stronglyMeasurable_const.indicator hAmA) hind).trans ?_
    filter_upwards with ω
    simp [integral_indicator (hmA _ hAmA), hAprob]
  have hZmeas : MeasurableSet (Z ⁻¹' s) := hb hs
  have hmeas : MeasurableSet (Z ⁻¹' s ∩ A ⁻¹' tset) := hZmeas.inter (hmA _ hAmA)
  have hLHS : ∫ ω in U, (μ⟦Z ⁻¹' s ∩ A ⁻¹' tset | mY⟧) ω ∂μ = 0 := by
    rw [setIntegral_condExp hmY ((integrable_const (1 : ℝ)).indicator hmeas) hUmY,
      setIntegral_indicator hmeas]
    have hempty : U ∩ (Z ⁻¹' s ∩ A ⁻¹' tset) = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, hUeq, hZeq, hAeq, mem_ofPred_eq]
      rintro ⟨h1, h2, h3⟩
      simp [h1, h3] at h2
    rw [hempty, setIntegral_empty]
  have hRHS : ∫ ω in U, (μ⟦Z ⁻¹' s | mY⟧) ω * (μ⟦A ⁻¹' tset | mY⟧) ω ∂μ =
      (1 / 2 : ℝ) * μ.real (U ∩ Z ⁻¹' s) := by
    have hcongr : ∫ ω in U, (μ⟦Z ⁻¹' s | mY⟧) ω * (μ⟦A ⁻¹' tset | mY⟧) ω ∂μ =
        ∫ ω in U, (μ⟦Z ⁻¹' s | mY⟧) ω * (1 / 2 : ℝ) ∂μ := by
      refine setIntegral_congr_ae hU ?_
      filter_upwards [hcondA] with ω hω _
      rw [hω]
    rw [hcongr, integral_mul_const, mul_comm,
      setIntegral_condExp hmY ((integrable_const (1 : ℝ)).indicator hZmeas) hUmY,
      setIntegral_indicator hZmeas, setIntegral_const, smul_eq_mul, mul_one]
  have hUZ : μ.real (U ∩ Z ⁻¹' s) = 1 / 4 := by
    have heq : U ∩ Z ⁻¹' s = (fun ω : Ω => ω (dB t0)) ⁻¹' {true} ∩ (fun ω : Ω => ω dA) ⁻¹' {false} := by
      ext ω
      simp only [mem_inter_iff, hUeq, hZeq, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      cases ω (dB t0) <;> cases ω dA <;> simp
    rw [heq, Measure.real,
      (hraw.indepFun (show dB t0 ≠ dA by intro h; cases h)).measure_inter_preimage_eq_mul
        _ _ (measurableSet_singleton true) (measurableSet_singleton false),
      ← Measure.map_apply (measurable_pi_apply (dB t0)) (measurableSet_singleton true),
      ← Measure.map_apply (measurable_pi_apply dA) (measurableSet_singleton false),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval,
      fair_singleton, fair_singleton]
    norm_num
  have heq_int : ∫ ω in U, (μ⟦Z ⁻¹' s ∩ A ⁻¹' tset | mY⟧) ω ∂μ =
      ∫ ω in U, (μ⟦Z ⁻¹' s | mY⟧) ω * (μ⟦A ⁻¹' tset | mY⟧) ω ∂μ :=
    setIntegral_congr_ae hU (hae.mono fun ω hω _ => hω)
  rw [hLHS, hRHS, hUZ] at heq_int
  norm_num at heq_int
