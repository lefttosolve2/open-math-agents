import OMAStatements.S_mo_119472

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace OMA.S_mo_119472

theorem measurable_assemble : Measurable assemble := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  cases i <;> simp only [assemble] <;> fun_prop

theorem measurable_split : Measurable split := by
  unfold split
  fun_prop

theorem measurable_parity : Measurable parity := by
  exact measurable_fst.comp measurable_split

theorem measurable_shift : Measurable shift := by
  unfold shift
  fun_prop

theorem split_assemble (yz : Bits ℕ × Bits ℕ) : split (assemble yz) = yz := by
  apply Prod.ext
  · funext k
    change xor (yz.2 k) (xor (yz.2 k) (yz.1 k)) = yz.1 k
    cases yz.1 k <;> cases yz.2 k <;> rfl
  · rfl

theorem assemble_split (x : Bits ℤ) : assemble (split x) = x := by
  funext i
  cases i with
  | ofNat k => rfl
  | negSucc k =>
    change xor (x (.ofNat k)) (xor (x (.ofNat k)) (x (.negSucc k))) = x (.negSucc k)
    cases x (.ofNat k) <;> cases x (.negSucc k) <;> rfl

private def index : ℕ × Bool ≃ ℤ where
  toFun p := if p.2 then .ofNat p.1 else .negSucc p.1
  invFun
    | .ofNat k => (k, true)
    | .negSucc k => (k, false)
  left_inv p := by cases p with | mk n b => cases b <;> rfl
  right_inv i := by cases i <;> rfl

private def twist (p : Bool → Bool) : Bool → Bool
  | true => p true
  | false => xor (p true) (p false)

private theorem twist_involution : Function.Involutive twist := by
  intro p
  funext b
  cases b
  · change xor (p true) (xor (p true) (p false)) = p false
    cases p true <;> cases p false <;> rfl
  · rfl

private theorem fair_singleton (b : Bool) : fair {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fair, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

private theorem twist_map : (coins Bool).map twist = coins Bool := by
  have ht : Measurable twist := Measurable.of_discrete
  apply Measure.ext_of_singleton
  intro p
  have hpre : twist ⁻¹' {p} = {twist p} := by
    ext v
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, twist_involution], fun h ↦ by rw [h, twist_involution]⟩
  rw [Measure.map_apply ht (measurableSet_singleton _), hpre]
  simp only [coins, Measure.infinitePi_singleton_of_fintype, fair_singleton]

private def relabel := MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) index

private def blockTwist (b : Bits (ℕ × Bool)) : Bits (ℕ × Bool) :=
  (MeasurableEquiv.curry ℕ Bool Bool).symm (fun k ↦ twist ((MeasurableEquiv.curry ℕ Bool Bool) b k))

private theorem measurable_blockTwist : Measurable blockTwist := by
  unfold blockTwist
  exact (MeasurableEquiv.curry ℕ Bool Bool).symm.measurable.comp
    (measurable_pi_iff.mpr fun k ↦ (Measurable.of_discrete : Measurable twist).comp
      ((measurable_pi_apply k).comp (MeasurableEquiv.curry ℕ Bool Bool).measurable))

private theorem blockTwist_map : (coins (ℕ × Bool)).map blockTwist = coins (ℕ × Bool) := by
  let curry := MeasurableEquiv.curry ℕ Bool Bool
  let twistAll : (ℕ → Bits Bool) → ℕ → Bits Bool := fun a k ↦ twist (a k)
  have ht : Measurable twistAll :=
    measurable_pi_iff.mpr fun k ↦ (Measurable.of_discrete : Measurable twist).comp
      (measurable_pi_apply k)
  change (coins (ℕ × Bool)).map (curry.symm ∘ twistAll ∘ curry) = _
  rw [← Measure.map_map curry.symm.measurable (ht.comp curry.measurable),
    ← Measure.map_map ht curry.measurable]
  have hc : (coins (ℕ × Bool)).map curry =
      Measure.infinitePi (fun _ : ℕ ↦ coins Bool) :=
    Measure.infinitePi_map_curry (fun _ _ ↦ fair)
  have ha : (Measure.infinitePi (fun _ : ℕ ↦ coins Bool)).map twistAll =
      Measure.infinitePi (fun _ : ℕ ↦ (coins Bool).map twist) :=
    Measure.infinitePi_map_pi _ (fun _ ↦ Measurable.of_discrete)
  rw [hc, ha]
  simp only [twist_map]
  exact Measure.infinitePi_map_curry_symm (fun _ _ ↦ fair)

theorem split_map : (coins ℤ).map split = (coins ℕ).prod (coins ℕ) := by
  let curry := MeasurableEquiv.curry Bool ℕ Bool
  let swap := MeasurableEquiv.piCongrLeft (fun _ : Bool × ℕ ↦ Bool)
    (Equiv.prodComm Bool ℕ).symm
  let eval : (Bool → Bits ℕ) → Bits ℕ × Bits ℕ := fun f ↦ (f false, f true)
  have hRelabel : (coins ℤ).map relabel.symm = coins (ℕ × Bool) := by
    symm
    apply (relabel.map_apply_eq_iff_map_symm_apply_eq).mp
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦ fair) index
  have hSwap : (coins (ℕ × Bool)).map swap = coins (Bool × ℕ) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : Bool × ℕ ↦ fair)
      (Equiv.prodComm Bool ℕ).symm
  have hCurry : (coins (Bool × ℕ)).map curry =
      Measure.infinitePi (fun _ : Bool ↦ coins ℕ) :=
    Measure.infinitePi_map_curry (fun _ _ ↦ fair)
  have hEval :
      (Measure.infinitePi (fun _ : Bool ↦ coins ℕ)).map eval =
        (coins ℕ).prod (coins ℕ) :=
    Measure.infinitePi_map_eval_prod (show false ≠ true from Bool.false_ne_true)
  have hSplit : split = eval ∘ curry ∘ swap ∘ blockTwist ∘ relabel.symm := by
    funext x
    apply Prod.ext
    · funext k
      change xor (x (.ofNat k)) (x (.negSucc k)) = _
      rfl
    · rfl
  rw [hSplit]
  rw [← Measure.map_map (by dsimp [eval]; fun_prop)
      (curry.measurable.comp (swap.measurable.comp
        (measurable_blockTwist.comp relabel.symm.measurable))),
    ← Measure.map_map curry.measurable
      (swap.measurable.comp (measurable_blockTwist.comp relabel.symm.measurable)),
    ← Measure.map_map swap.measurable (measurable_blockTwist.comp relabel.symm.measurable),
    ← Measure.map_map measurable_blockTwist relabel.symm.measurable,
    hRelabel, blockTwist_map, hSwap, hCurry, hEval]

theorem assemble_map : ((coins ℕ).prod (coins ℕ)).map assemble = coins ℤ := by
  rw [← split_map, Measure.map_map measurable_assemble measurable_split]
  have h : assemble ∘ split = id := funext assemble_split
  rw [h, Measure.map_id]

theorem parity_map : (coins ℤ).map parity = coins ℕ := by
  change (coins ℤ).map (Prod.fst ∘ split) = coins ℕ
  rw [← Measure.map_map measurable_fst measurable_split, split_map, Measure.map_fst_prod,
    measure_univ, one_smul]

theorem measurable_section (y : Bits ℕ) : Measurable (fun z ↦ assemble (y, z)) :=
  measurable_assemble.comp (measurable_const.prodMk measurable_id)

private theorem cond_apply (y : Bits ℕ) {A : Set (Bits ℤ)} (hA : MeasurableSet A) :
    cond y A = coins ℕ ((fun z ↦ assemble (y, z)) ⁻¹' A) :=
  Measure.map_apply (measurable_section y) hA

instance (y : Bits ℕ) : IsProbabilityMeasure (cond y) :=
  Measure.isProbabilityMeasure_map (measurable_section y).aemeasurable

theorem fibre_measurable (y : Bits ℕ) : MeasurableSet (fibre y) :=
  measurable_parity (measurableSet_singleton _)

private theorem parity_assemble (y z : Bits ℕ) : parity (assemble (y, z)) = y :=
  congrArg Prod.fst (split_assemble (y, z))

theorem fibre_full (y : Bits ℕ) : cond y (fibre y) = 1 := by
  rw [cond_apply _ (fibre_measurable _)]
  have h : (fun z ↦ assemble (y, z)) ⁻¹' fibre y = univ := by
    ext z
    simp [fibre, parity_assemble]
  rw [h, measure_univ]

private theorem coins_nat_singleton (y : Bits ℕ) : coins ℕ {y} = 0 := by
  have h n : coins ℕ {y} ≤ ((2 : ℝ≥0∞)⁻¹) ^ (n : ℕ) := by
    let D := (↑(Finset.range n) : Set ℕ).pi (fun k ↦ ({y k} : Set Bool))
    have hsub : ({y} : Set (Bits ℕ)) ⊆ D := by
      intro z hz
      simpa [D, Set.mem_pi, Set.mem_singleton_iff] using
        fun k (_ : k ∈ Finset.range n) ↦ congrFun (Set.mem_singleton_iff.mp hz) k
    calc
      coins ℕ {y} ≤ coins ℕ D := measure_mono hsub
      _ = _ := by
        unfold D coins
        rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
        simp [fair_singleton]
  exact le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)) (Eventually.of_forall h)) bot_le

theorem fibre_null (y : Bits ℕ) : coins ℤ (fibre y) = 0 := by
  rw [fibre, ← Measure.map_apply measurable_parity (measurableSet_singleton y), parity_map,
    coins_nat_singleton]

theorem cond_singleton (y : Bits ℕ) (x : Bits ℤ) : cond y {x} = 0 := by
  rw [cond_apply _ (measurableSet_singleton _)]
  have hsub : (fun z ↦ assemble (y, z)) ⁻¹' ({x} : Set (Bits ℤ)) ⊆
      {(split x).2} := by
    intro z hz
    have h := congrArg (fun v ↦ (split v).2) (Set.mem_singleton_iff.mp hz)
    simpa only [split_assemble, Set.mem_singleton_iff] using h
  exact le_antisymm ((measure_mono hsub).trans_eq (coins_nat_singleton _)) bot_le

theorem cond_measurable {A : Set (Bits ℤ)} (hA : MeasurableSet A) :
    Measurable (fun y ↦ cond y A) := by
  simp_rw [cond_apply _ hA]
  exact measurable_measure_prodMk_left (measurable_assemble hA)

theorem cond_integral {A : Set (Bits ℤ)} {C : Set (Bits ℕ)}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    coins ℤ (A ∩ parity ⁻¹' C) = ∫⁻ y in C, cond y A ∂(coins ℕ) := by
  rw [← assemble_map, Measure.map_apply measurable_assemble (hA.inter (measurable_parity hC)),
    Measure.prod_apply (measurable_assemble (hA.inter (measurable_parity hC))),
    ← lintegral_indicator hC]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ C
  · have h : Prod.mk y ⁻¹' (assemble ⁻¹' (A ∩ parity ⁻¹' C)) =
        (fun z ↦ assemble (y, z)) ⁻¹' A := by ext z; simp [parity_assemble, hy]
    rw [h, Set.indicator_of_mem hy, cond_apply _ hA]
  · have h : Prod.mk y ⁻¹' (assemble ⁻¹' (A ∩ parity ⁻¹' C)) = ∅ := by
      ext z
      simp [parity_assemble, hy]
    rw [h, measure_empty, Set.indicator_of_notMem hy]

theorem shift_preserving : MeasurePreserving shift (coins ℤ) (coins ℤ) := by
  refine ⟨measurable_shift, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : ℤ ↦ i + 1)
    (fun _ _ h ↦ add_right_cancel h)

private theorem iterate_shift (n : ℕ) (x : Bits ℤ) (i : ℤ) :
    (shift^[n] x) i = x (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift, ih]
    congr 1
    push_cast
    omega

private theorem independ_cylinder_tuple {ι J : Type} [Fintype J]
    (I : Finset ι) (D : Set (Bits I)) (g : J → ι) (C : Set (Bits J))
    (hD : MeasurableSet D) (hC : MeasurableSet C) (hdis : ∀ j, g j ∉ I) :
    coins ι (cylinder I D ∩ (fun z j ↦ z (g j)) ⁻¹' C) =
      coins ι (cylinder I D) * coins ι ((fun z j ↦ z (g j)) ⁻¹' C) := by
  classical
  let J' : Finset ι := Finset.univ.image g
  have hdis' : Disjoint I J' := by
    refine Finset.disjoint_left.mpr fun i hi hj ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
    exact hdis j hi
  have hcoord : iIndepFun (fun (i : ι) (z : Bits ι) ↦ z i) (coins ι) :=
    iIndepFun_infinitePi (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)
  have hind := hcoord.indepFun_finset I J' hdis' (fun i ↦ measurable_pi_apply i)
  let g' (j : J) : J' := ⟨g j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  have hcomp : Measurable (fun (w : Bits J') (j : J) ↦ w (g' j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (g' j)
  exact (hind.comp measurable_id hcomp).measure_inter_preimage_eq_mul D C hD hC

private theorem tuple_prob {ι J : Type} (g : J → ι) (hg : Function.Injective g)
    {C : Set (Bits J)} (hC : MeasurableSet C) :
    coins ι ((fun z j ↦ z (g j)) ⁻¹' C) = coins J C := by
  rw [← Measure.map_apply (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (g j)) hC]
  exact congrArg (fun μ : Measure (Bits J) ↦ μ C) (Measure.map_infinitePi_infinitePi_of_inj hg)

open scoped symmDiff in
private theorem close_cylinder {ι : Type} {A : Set (Bits ι)} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ∈ measurableCylinders (fun _ : ι ↦ Bool), (coins ι).real (C ∆ A) < ε := by
  let Cly := measurableCylinders (fun _ : ι ↦ Bool)
  have hcover : ∃ E : Set (Set (Bits ι)), E.Countable ∧ E ⊆ Cly ∧
      coins ι (⋃₀ E)ᶜ = 0 := by
    refine ⟨{univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨C, hC, hclose⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := coins ι) isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm
    hA (ENNReal.ofReal_pos.mpr hε)
  have hc : (coins ι).real (C ∆ A) < ε := by
    simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top |>.mpr hclose
  exact ⟨C, hC, hc⟩

open scoped symmDiff in
private theorem extend_from_cylinders {ι : Type} {A : Set (Bits ι)}
    (hA : MeasurableSet A) (D : ℕ → Set (Bits ι)) (hD : ∀ n, MeasurableSet (D n))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ∀ C ∈ measurableCylinders (fun _ : ι ↦ Bool), ∀ᶠ n in atTop,
      (coins ι).real (C ∩ D n) = (coins ι).real C * p) :
    Tendsto (fun n ↦ (coins ι).real (A ∩ D n)) atTop (𝓝 ((coins ι).real A * p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC, hc⟩ := close_cylinder hA (show 0 < ε / 2 by positivity)
  have hCm := MeasurableSet.of_mem_measurableCylinders hC
  filter_upwards [h C hC] with n hn
  have h1 : |(coins ι).real (A ∩ D n) - (coins ι).real (C ∩ D n)| ≤
      (coins ι).real (C ∆ A) := by
    calc
      _ ≤ (coins ι).real ((A ∩ D n) ∆ (C ∩ D n)) :=
        abs_measureReal_sub_le_measureReal_symmDiff (hA.inter (hD n)).nullMeasurableSet
          (hCm.inter (hD n)).nullMeasurableSet
      _ ≤ _ := by rw [← Set.inter_symmDiff_distrib_right, symmDiff_comm A C]
                  exact measureReal_mono inter_subset_left
  have h2 : |(coins ι).real C * p - (coins ι).real A * p| ≤ (coins ι).real (C ∆ A) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hp0]
    calc
      _ ≤ |(coins ι).real C - (coins ι).real A| :=
        mul_le_of_le_one_right (abs_nonneg _) hp1
      _ ≤ _ := abs_measureReal_sub_le_measureReal_symmDiff hCm.nullMeasurableSet
        hA.nullMeasurableSet
  rw [Real.dist_eq]
  calc
    _ ≤ |(coins ι).real (A ∩ D n) - (coins ι).real (C ∩ D n)| +
       |(coins ι).real (C ∩ D n) - (coins ι).real A * p| := abs_sub_le _ _ _
    _ < ε := by rw [hn] at h1 ⊢; linarith

private theorem eventually_fibre_cylinder (y : Bits ℕ) (S : Finset ℤ) (C : Set (Bits S))
    (hC : MeasurableSet C) {A : Set (Bits ℕ)}
    (hA : A ∈ measurableCylinders (fun _ : ℕ ↦ Bool)) :
    ∀ᶠ n : ℕ in atTop,
      coins ℕ (A ∩ (fun z ↦ shift^[n] (assemble (y, z))) ⁻¹' cylinder S C) =
        coins ℕ A * coins ℤ (cylinder S C) := by
  obtain ⟨I, D, hD, rfl⟩ := (mem_measurableCylinders A).mp hA
  classical
  refine eventually_atTop.mpr ⟨I.sup id + S.sup Int.natAbs + 1, fun n hn ↦ ?_⟩
  let g : S → ℕ := fun i ↦ (i.1 + (n : ℤ)).toNat
  have hlarge (i : S) : (↑(I.sup id) : ℤ) < i.1 + n := by
    have hb : i.1.natAbs ≤ S.sup Int.natAbs := Finset.le_sup i.2
    omega
  have hnonneg (i : S) : 0 ≤ i.1 + n := by
    have hi := hlarge i
    omega
  have hg_val (i : S) : (g i : ℤ) = i.1 + n := Int.toNat_of_nonneg (hnonneg i)
  have hg : Function.Injective g := by
    intro i j hij
    apply Subtype.ext
    have hi := hg_val i
    have hj := hg_val j
    omega
  have hdis (i : S) : g i ∉ I := by
    intro hi
    have hl := hlarge i
    have hb : g i ≤ I.sup id := Finset.le_sup (f := id) hi
    have he := hg_val i
    omega
  have hset : (fun z ↦ shift^[n] (assemble (y, z))) ⁻¹' cylinder S C =
      (fun z j ↦ z (g j)) ⁻¹' C := by
    ext z
    have hf : S.restrict (shift^[n] (assemble (y, z))) = fun j ↦ z (g j) := by
      funext i
      change (shift^[n] (assemble (y, z))) i.1 = z (g i)
      rw [iterate_shift, ← hg_val i]
      rfl
    simp only [mem_preimage, mem_cylinder, hf]
  rw [hset, independ_cylinder_tuple I D g C hD hC hdis, tuple_prob g hg hC,
    ← tuple_prob (fun i : S ↦ i.1) Subtype.val_injective hC]
  rfl

theorem fibre_mix (y : Bits ℕ) {A B : Set (Bits ℤ)} (hA : MeasurableSet A)
    (hB : B ∈ measurableCylinders (fun _ : ℤ ↦ Bool)) :
    Tendsto (fun n : ℕ ↦ (cond y).real (A ∩ (shift^[n]) ⁻¹' B)) atTop
      (𝓝 ((cond y).real A * (coins ℤ).real B)) := by
  obtain ⟨S, C, hC, rfl⟩ := (mem_measurableCylinders B).mp hB
  have hBm : MeasurableSet (cylinder S C) := MeasurableSet.cylinder (α := fun _ : ℤ ↦ Bool) S hC
  simp_rw [cond, map_measureReal_apply (measurable_section y)
    (hA.inter ((measurable_shift.iterate _ ) hBm)), preimage_inter,
    map_measureReal_apply (measurable_section y) hA]
  apply extend_from_cylinders (measurable_section y hA)
    (fun n ↦ (fun z ↦ shift^[n] (assemble (y, z))) ⁻¹' cylinder S C)
    (fun n ↦ ((measurable_shift.iterate n).comp (measurable_section y)) hBm)
    measureReal_nonneg measureReal_le_one
  intro D hD
  filter_upwards [eventually_fibre_cylinder y S C hC hD] with n hn
  simp [Measure.real, hn, ENNReal.toReal_mul]

theorem fibre_mix_complete (y : Bits ℕ) {A B : Set (Bits ℤ)}
    (hA : NullMeasurableSet A (cond y)) (hB : B ∈ measurableCylinders (fun _ : ℤ ↦ Bool)) :
    Tendsto (fun n : ℕ ↦ (cond y).real (A ∩ (shift^[n]) ⁻¹' B)) atTop
      (𝓝 ((cond y).real A * (coins ℤ).real B)) := by
  obtain ⟨A', hA', hAA'⟩ := hA
  have heq (n : ℕ) : (cond y).real (A ∩ (shift^[n]) ⁻¹' B) =
      (cond y).real (A' ∩ (shift^[n]) ⁻¹' B) :=
    measureReal_congr (hAA'.inter (EventuallyEq.rfl))
  simp_rw [heq, measureReal_congr hAA']
  exact fibre_mix y hA' hB

theorem shift_bijective : Function.Bijective shift := by
  let inv : Bits ℤ → Bits ℤ := fun x i ↦ x (i - 1)
  have hl : Function.LeftInverse inv shift := by
    intro x
    funext i
    change x ((i - 1) + 1) = x i
    congr 1
    omega
  have hr : Function.RightInverse inv shift := by
    intro x
    funext i
    change x ((i + 1) - 1) = x i
    congr 1
    omega
  exact ⟨hl.injective, hr.surjective⟩

private theorem ambient_mix_cylinder {A B : Set (Bits ℤ)} (hA : MeasurableSet A)
    (hB : B ∈ measurableCylinders (fun _ : ℤ ↦ Bool)) :
    Tendsto (fun n : ℕ ↦ (coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B)) atTop
      (𝓝 ((coins ℤ).real A * (coins ℤ).real B)) := by
  obtain ⟨S, C, hC, rfl⟩ := (mem_measurableCylinders B).mp hB
  have hBm := MeasurableSet.cylinder (α := fun _ : ℤ ↦ Bool) S hC
  apply extend_from_cylinders hA (fun n ↦ (shift^[n]) ⁻¹' cylinder S C)
    (fun n ↦ measurable_shift.iterate n hBm) measureReal_nonneg measureReal_le_one
  intro D hD
  obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders D).mp hD
  refine eventually_atTop.mpr ⟨I.sup Int.natAbs + S.sup Int.natAbs + 1, fun n hn ↦ ?_⟩
  let g : S → ℤ := fun i ↦ i.1 + n
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (add_right_cancel h)
  have hdis (i : S) : g i ∉ I := by
    intro hi
    have h1 : (g i).natAbs ≤ I.sup Int.natAbs := Finset.le_sup hi
    have h2 : i.1.natAbs ≤ S.sup Int.natAbs := Finset.le_sup i.2
    dsimp [g] at h1
    omega
  have hset : (shift^[n]) ⁻¹' cylinder S C = (fun x i ↦ x (g i)) ⁻¹' C := by
    ext x
    have hf : S.restrict (shift^[n] x) = fun i ↦ x (g i) :=
      funext fun i ↦ iterate_shift n x i.1
    simp only [mem_preimage, mem_cylinder, hf]
  have hval := tuple_prob g hg hC
  have hBval : coins ℤ (cylinder S C) = coins S C :=
    tuple_prob (fun i : S ↦ i.1) Subtype.val_injective hC
  rw [hset, Measure.real, independ_cylinder_tuple I E g C hE hC hdis, hval, ← hBval,
    ENNReal.toReal_mul]
  rfl

open scoped symmDiff in
theorem ambient_mix {A B : Set (Bits ℤ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ (coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B)) atTop
      (𝓝 ((coins ℤ).real A * (coins ℤ).real B)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC, hc⟩ := close_cylinder hB (show 0 < ε / 3 by positivity)
  have hCm := MeasurableSet.of_mem_measurableCylinders hC
  have hmid := Metric.tendsto_nhds.mp (ambient_mix_cylinder hA hC) (ε / 3) (by positivity)
  filter_upwards [hmid] with n hn
  let T := shift^[n]
  have hT : Measurable T := measurable_shift.iterate n
  have hdiff : (coins ℤ).real (T ⁻¹' (C ∆ B)) = (coins ℤ).real (C ∆ B) := by
    unfold Measure.real
    rw [(shift_preserving.iterate n).measure_preimage (hCm.symmDiff hB).nullMeasurableSet]
  have h1 : |(coins ℤ).real (A ∩ T ⁻¹' B) - (coins ℤ).real (A ∩ T ⁻¹' C)| ≤
      (coins ℤ).real (C ∆ B) := by
    calc
      _ ≤ (coins ℤ).real ((A ∩ T ⁻¹' B) ∆ (A ∩ T ⁻¹' C)) :=
        abs_measureReal_sub_le_measureReal_symmDiff (hA.inter (hT hB)).nullMeasurableSet
          (hA.inter (hT hCm)).nullMeasurableSet
      _ ≤ (coins ℤ).real (T ⁻¹' (C ∆ B)) := by
        rw [symmDiff_comm, ← Set.inter_symmDiff_distrib_left, ← Set.preimage_symmDiff]
        exact measureReal_mono inter_subset_right
      _ = _ := hdiff
  have h2 : |(coins ℤ).real A * (coins ℤ).real C - (coins ℤ).real A * (coins ℤ).real B| ≤
      (coins ℤ).real (C ∆ B) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
    calc
      _ ≤ |(coins ℤ).real C - (coins ℤ).real B| :=
        mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one
      _ ≤ _ := abs_measureReal_sub_le_measureReal_symmDiff hCm.nullMeasurableSet
        hB.nullMeasurableSet
  rw [Real.dist_eq] at hn ⊢
  change |(coins ℤ).real (A ∩ T ⁻¹' C) - (coins ℤ).real A * (coins ℤ).real C| < ε / 3 at hn
  change |(coins ℤ).real (A ∩ T ⁻¹' B) - (coins ℤ).real A * (coins ℤ).real B| < ε
  calc
    _ ≤ |(coins ℤ).real (A ∩ T ⁻¹' B) - (coins ℤ).real (A ∩ T ⁻¹' C)| +
        |(coins ℤ).real (A ∩ T ⁻¹' C) - (coins ℤ).real A * (coins ℤ).real B| :=
      abs_sub_le _ _ _
    _ ≤ |(coins ℤ).real (A ∩ T ⁻¹' B) - (coins ℤ).real (A ∩ T ⁻¹' C)| +
        (|(coins ℤ).real (A ∩ T ⁻¹' C) - (coins ℤ).real A * (coins ℤ).real C| +
          |(coins ℤ).real A * (coins ℤ).real C - (coins ℤ).real A * (coins ℤ).real B|) := by
      gcongr
      exact abs_sub_le _ _ _
    _ < ε := by linarith

end OMA.S_mo_119472

open OMA.S_mo_119472 in
theorem OMA.solution : type_of% @OMA.S_mo_119472.main := by
  exact ⟨measurable_assemble, measurable_split, split_assemble, assemble_split,
    assemble_map, measurable_parity, parity_map, shift_bijective, shift_preserving,
    (@ambient_mix), (fun y ↦ ⟨inferInstance, fibre_measurable y, fibre_null y, fibre_full y,
      cond_singleton y⟩), (@cond_measurable), (@cond_integral), (@fibre_mix_complete)⟩
