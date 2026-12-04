import OMAStatements.S_mo_272639

namespace OMA.X_mo_272639

open Set MeasureTheory
open scoped Topology Pointwise

abbrev J := Icc (0 : ℝ) 1
abbrev Square := J × J
abbrev Colour := Finset (ℚ × ℚ)
abbrev BIndex := Module.Basis.ofVectorSpaceIndex ℚ ℝ

noncomputable def coordinates := (Module.Basis.ofVectorSpace ℚ ℝ).repr

noncomputable def colour (x y : ℝ) : Colour := by
  classical
  exact insert (0, 0) (((coordinates x).support ∪ (coordinates y).support).image
    (fun i => (coordinates x i, coordinates y i)))

lemma coefficient_in_colour (x y : ℝ) (i : BIndex) :
    (coordinates x i, coordinates y i) ∈ colour x y := by
  classical
  unfold colour
  by_cases hx : coordinates x i = 0
  · by_cases hy : coordinates y i = 0
    · simp [hx, hy]
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i, Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hy), rfl⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hx), rfl⟩)

def projection (n : ℕ) (p : ℚ × ℚ) := p.1 + (n : ℚ) * p.2

lemma direction_exists (s : Colour) :
    ∃ n : ℕ, InjOn (projection n) (s : Set (ℚ × ℚ)) := by
  classical
  let forbidden := (s ×ˢ s).image (fun ab => (ab.2.1 - ab.1.1) / (ab.1.2 - ab.2.2))
  have hi : Function.Injective (fun n : ℕ => (n : ℚ)) := fun a b hab => by
    change (a : ℚ) = (b : ℚ) at hab
    exact_mod_cast hab
  obtain ⟨q, ⟨n, rfl⟩, hn⟩ := (infinite_range_of_injective hi).exists_notMem_finset forbidden
  refine ⟨n, ?_⟩
  intro a ha b hb he
  unfold projection at he
  by_cases h : a.2 = b.2
  · exact Prod.ext (by rw [h] at he; exact add_right_cancel he) h
  · exfalso
    apply hn
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith

noncomputable def direction (s : Colour) : ℕ := (direction_exists s).choose

lemma direction_good (s : Colour) :
    InjOn (projection (direction s)) (s : Set (ℚ × ℚ)) :=
  (direction_exists s).choose_spec

lemma same_colour_projection {x y x' y' : ℝ} {s : Colour}
    (h : colour x y = s) (h' : colour x' y' = s)
    (hp : x + (direction s : ℝ) * y = x' + (direction s : ℝ) * y') :
    (x, y) = (x', y') := by
  have he : x + (direction s : ℚ) • y = x' + (direction s : ℚ) • y' := by
    simpa [Rat.smul_def] using hp
  have hc (i : BIndex) : (coordinates x i, coordinates y i) = (coordinates x' i, coordinates y' i) := by
    apply direction_good s
    · exact h ▸ coefficient_in_colour x y i
    · exact h' ▸ coefficient_in_colour x' y' i
    · simpa [projection, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using
        congrArg (fun z => coordinates z i) he
  apply Prod.ext <;> apply coordinates.injective <;> ext i
  · exact congrArg Prod.fst (hc i)
  · exact congrArg Prod.snd (hc i)

noncomputable def colours : ℕ → Colour := (exists_surjective_nat Colour).choose

lemma colours_surj : Function.Surjective colours := (exists_surjective_nat Colour).choose_spec

noncomputable def center : ℂ := ⟨1 / 2, 1 / 2⟩

noncomputable def D : Set ℂ := Metric.ball center (1 / 4)

def Q : Set ℂ := {z | z.re ∈ J ∧ z.im ∈ J}

lemma D_meas : MeasurableSet D := Metric.isOpen_ball.measurableSet

lemma Q_meas : MeasurableSet Q :=
  (Complex.continuous_re.measurable measurableSet_Icc).inter
    (Complex.continuous_im.measurable measurableSet_Icc)

lemma D_sub_Q : D ⊆ Q := by
  intro z hz
  have hd : ‖z - center‖ < 1 / 4 := by simpa [D, Complex.dist_eq] using hz
  have hr := (Complex.abs_re_le_norm (z - center)).trans_lt hd
  have hi := (Complex.abs_im_le_norm (z - center)).trans_lt hd
  simp only [Complex.sub_re, Complex.sub_im, center, abs_lt] at hr hi
  exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩

noncomputable def rotorVector (n : ℕ) : ℂ := ⟨1, -(n : ℝ)⟩

lemma rotor_ne (n : ℕ) : rotorVector n ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [rotorVector] at hr

noncomputable def unitRotor (n : ℕ) : ℂ :=
  rotorVector n / (‖rotorVector n‖ : ℂ)

lemma unit_norm (n : ℕ) : ‖unitRotor n‖ = 1 := by
  have hp := norm_pos_iff.mpr (rotor_ne n)
  simp [unitRotor, Complex.norm_real, hp.ne']

noncomputable def spin (n : ℕ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ (unitRotor n)
    (by intro h; simpa [h] using unit_norm n)).restrictScalars ℝ
  norm_map' z := by
    change ‖unitRotor n * z‖ = ‖z‖
    rw [norm_mul, unit_norm, one_mul]

noncomputable def turn (e : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) : ℂ :=
  center + e (z - center)

lemma turn_symm (e : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) : turn e.symm (turn e z) = z := by
  simp [turn]

lemma turn_pres (e : ℂ ≃ₗᵢ[ℝ] ℂ) : MeasurePreserving (turn e) := by
  let g₁ := measurePreserving_add_left (volume : Measure ℂ) (-center)
  let g₂ := measurePreserving_add_left (volume : Measure ℂ) center
  have he : (fun z => center + e (-center + z)) = turn e := by
    funext z
    rw [turn, sub_eq_neg_add]
  exact he ▸ (g₂.comp (e.measurePreserving.comp g₁))

lemma turn_preimage (e : ℂ ≃ₗᵢ[ℝ] ℂ) : turn e ⁻¹' D = D := by
  ext z
  simp only [mem_preimage, D, Metric.mem_ball, Complex.dist_eq, turn,
    add_sub_cancel_left, e.norm_map]

lemma turn_re (n : ℕ) (z : ℂ) :
    (turn (spin n) z).re =
      1 / 2 + ((z.re - 1 / 2) + (n : ℝ) * (z.im - 1 / 2)) / ‖rotorVector n‖ := by
  change (center + (rotorVector n / (‖rotorVector n‖ : ℂ)) * (z - center)).re = _
  rw [div_mul_eq_mul_div, Complex.add_re, Complex.div_ofReal_re, Complex.mul_re]
  simp [center, rotorVector, Complex.sub_re, Complex.sub_im]

noncomputable def localTurn (e : ℂ ≃ₗᵢ[ℝ] ℂ) : ℂ → ℂ := by
  classical
  exact D.piecewise (turn e) id

lemma local_turn_in (e : ℂ ≃ₗᵢ[ℝ] ℂ) {z : ℂ} (hz : z ∈ D) :
    localTurn e z = turn e z := by simp [localTurn, hz]

lemma local_turn_symm (e : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) : localTurn e.symm (localTurn e z) = z := by
  by_cases hz : z ∈ D
  · have hturn : turn e z ∈ D := by
      change z ∈ turn e ⁻¹' D
      rwa [turn_preimage]
    simp [localTurn, hz, hturn, turn_symm]
  · simp [localTurn, hz]

lemma local_preimage_Q (e : ℂ ≃ₗᵢ[ℝ] ℂ) : localTurn e ⁻¹' Q = Q := by
  ext z
  by_cases hz : z ∈ D
  · have hturn : turn e z ∈ D := by
      change z ∈ turn e ⁻¹' D
      rwa [turn_preimage]
    simp [localTurn, hz, D_sub_Q hz, D_sub_Q hturn]
  · simp [localTurn, hz]

lemma local_pres (e : ℂ ≃ₗᵢ[ℝ] ℂ) : MeasurePreserving (localTurn e) := by
  have hm : Measurable (localTurn e) :=
    Measurable.piecewise D_meas (turn_pres e).measurable measurable_id
  refine ⟨hm, ?_⟩
  let μ : Measure ℂ := volume
  have h₁ : localTurn e =ᵐ[μ.restrict D] turn e :=
    (ae_restrict_mem D_meas).mono (fun z hz => by simp [localTurn, hz])
  have h₂ : localTurn e =ᵐ[μ.restrict Dᶜ] id :=
    (ae_restrict_mem D_meas.compl).mono (fun z hz => by have hn : z ∉ D := hz; simp [localTurn, hn])
  have hd := (turn_pres e).restrict_preimage D_meas
  rw [turn_preimage] at hd
  calc
    Measure.map (localTurn e) μ = Measure.map (localTurn e) (μ.restrict D + μ.restrict Dᶜ) :=
      congrArg _ (Measure.restrict_add_restrict_compl D_meas).symm
    _ = μ.restrict D + μ.restrict Dᶜ := by
      rw [Measure.map_add _ _ hm, Measure.map_congr h₁, Measure.map_congr h₂, hd.map_eq, Measure.map_id]
    _ = μ := Measure.restrict_add_restrict_compl D_meas

noncomputable def m : Measure J := (volume : Measure ℝ).comap Subtype.val
noncomputable def μ : Measure Square := m.prod m

def join (p : Square) : ℂ := ⟨p.1, p.2⟩

lemma join_emb : MeasurableEmbedding join := by
  have h := MeasurableEmbedding.subtype_coe (s := J) measurableSet_Icc
  exact Complex.measurableEquivRealProd.symm.measurableEmbedding.comp (h.prodMap h)

lemma join_Q (p : Square) : join p ∈ Q := ⟨p.1.property, p.2.property⟩

lemma join_pres : MeasurePreserving join μ ((volume : Measure ℂ).restrict Q) := by
  have h₀ : MeasurePreserving (Subtype.val : J → ℝ) m ((volume : Measure ℝ).restrict J) :=
    measurePreserving_subtype_coe measurableSet_Icc
  let _ : IsFiniteMeasure m := ⟨by
    have hm : m univ = ((volume : Measure ℝ).restrict J) univ := by
      simpa only [preimage_univ] using h₀.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
    rw [hm, Measure.restrict_apply_univ]
    simp [J, Real.volume_Icc]⟩
  have h₁ : MeasurePreserving (Prod.map (Subtype.val : J → ℝ) (Subtype.val : J → ℝ)) μ
      ((volume : Measure (ℝ × ℝ)).restrict (J ×ˢ J)) := by
    have h := h₀.prod h₀
    rwa [Measure.prod_restrict] at h
  have h₂ := (Complex.volume_preserving_equiv_real_prod.symm _).restrict_preimage Q_meas
  have hpre : ⇑Complex.measurableEquivRealProd.symm ⁻¹' Q = J ×ˢ J := rfl
  rw [hpre] at h₂
  exact h₂.comp h₁

noncomputable def squareTurn (e : ℂ ≃ₗᵢ[ℝ] ℂ) (p : Square) : Square :=
  let z := localTurn e (join p)
  have hz : z ∈ Q := by
    change join p ∈ localTurn e ⁻¹' Q
    rw [local_preimage_Q]
    exact join_Q p
  (⟨z.re, hz.1⟩, ⟨z.im, hz.2⟩)

lemma join_squareTurn (e : ℂ ≃ₗᵢ[ℝ] ℂ) (p : Square) :
    join (squareTurn e p) = localTurn e (join p) := Complex.eta _

lemma square_turn_symm (e : ℂ ≃ₗᵢ[ℝ] ℂ) (p : Square) :
    squareTurn e.symm (squareTurn e p) = p := by
  apply join_emb.injective
  rw [join_squareTurn, join_squareTurn, local_turn_symm]

lemma square_turn_bij (e : ℂ ≃ₗᵢ[ℝ] ℂ) : Function.Bijective (squareTurn e) := by
  refine ⟨Function.LeftInverse.injective (square_turn_symm e), ?_⟩
  intro p
  exact ⟨squareTurn e.symm p, by simpa using square_turn_symm e.symm p⟩

lemma square_turn_pres (e : ℂ ≃ₗᵢ[ℝ] ℂ) : MeasurePreserving (squareTurn e) μ μ := by
  have h := (local_pres e).restrict_preimage Q_meas
  rw [local_preimage_Q] at h
  have hm : MeasurePreserving (join ∘ squareTurn e) μ ((volume : Measure ℂ).restrict Q) := by
    rw [show join ∘ squareTurn e = localTurn e ∘ join from funext (join_squareTurn e)]
    exact h.comp join_pres
  have hmeas := join_emb.measurable_comp_iff.mp hm.measurable
  refine ⟨hmeas, join_emb.map_injective ?_⟩
  rw [Measure.map_map join_emb.measurable hmeas, hm.map_eq, join_pres.map_eq]

def S : Set Square := join ⁻¹' D

lemma S_meas : MeasurableSet S := join_emb.measurable D_meas

lemma S_pos : 0 < μ S := by
  rw [S, join_pres.measure_preimage D_meas.nullMeasurableSet, Measure.restrict_apply D_meas,
    inter_eq_left.mpr D_sub_Q, D, Complex.volume_ball]
  exact ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) _, by exact_mod_cast NNReal.pi_pos⟩

noncomputable def squareColour (p : Square) : Colour := colour p.1 p.2

lemma slice_inj (s : Colour) :
    InjOn (fun p => (squareTurn (spin (direction s)) p).1)
      {p | p ∈ S ∧ squareColour p = s} := by
  classical
  intro p hp q hq he
  have hpD : join p ∈ D := hp.1
  have hqD : join q ∈ D := hq.1
  have hr := congrArg (fun x : J => (x : ℝ)) he
  change (localTurn (spin (direction s)) (join p)).re =
    (localTurn (spin (direction s)) (join q)).re at hr
  rw [local_turn_in _ hpD, local_turn_in _ hqD, turn_re, turn_re] at hr
  have hcancel := (div_left_inj' (norm_pos_iff.mpr (rotor_ne (direction s))).ne').mp
    (add_left_cancel hr)
  change ((p.1 : ℝ) - 1 / 2) + (direction s : ℝ) * ((p.2 : ℝ) - 1 / 2) =
    ((q.1 : ℝ) - 1 / 2) + (direction s : ℝ) * ((q.2 : ℝ) - 1 / 2) at hcancel
  have hpp : ((p.1 : ℝ), (p.2 : ℝ)) = ((q.1 : ℝ), (q.2 : ℝ)) :=
    same_colour_projection hp.2 hq.2 (by linarith)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpp)) (Subtype.ext (congrArg Prod.snd hpp))

noncomputable def K (n : ℕ) (x : J) : J := by
  classical
  let e := spin (direction (colours n))
  exact if h : ∃ p : Square, p ∈ S ∧ squareColour p = colours n ∧ (squareTurn e p).1 = x
    then (squareTurn e h.choose).2 else ⟨0, by norm_num⟩

lemma K_value (n : ℕ) (p : Square) (hp : p ∈ S) (hpc : squareColour p = colours n) :
    let e := spin (direction (colours n))
    K n (squareTurn e p).1 = (squareTurn e p).2 := by
  dsimp only
  let e := spin (direction (colours n))
  have he : ∃ q : Square, q ∈ S ∧ squareColour q = colours n ∧
      (squareTurn e q).1 = (squareTurn e p).1 := ⟨p, hp, hpc, rfl⟩
  unfold K
  rw [dif_pos he]
  have hh : he.choose = p :=
    slice_inj (colours n) ⟨he.choose_spec.1, he.choose_spec.2.1⟩ ⟨hp, hpc⟩ he.choose_spec.2.2
  rw [hh]

end OMA.X_mo_272639

open OMA.X_mo_272639 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_272639.main := by
  change ¬ (∀ (g : ℕ → J → J) (f : ℕ → Square → Square),
    (∀ n, Function.Bijective (f n) ∧ MeasurePreserving (f n) μ μ) →
    ∀ S' : Set Square, NullMeasurableSet S' μ →
      S' ⊆ ⋃ n : ℕ, f n '' (range (fun x : J => (x, g n x))) →
      μ S' = 0)
  intro h
  let f (n : ℕ) : Square → Square := squareTurn (spin (direction (colours n))).symm
  have hf (n : ℕ) : Function.Bijective (f n) ∧ MeasurePreserving (f n) μ μ :=
    ⟨square_turn_bij _, square_turn_pres _⟩
  have hs : S ⊆ ⋃ n : ℕ, f n '' range (fun x : J => (x, K n x)) := by
    intro p hp
    obtain ⟨n, hn⟩ := colours_surj (squareColour p)
    apply mem_iUnion.mpr
    refine ⟨n, squareTurn (spin (direction (colours n))) p, ?_, square_turn_symm _ _⟩
    refine ⟨(squareTurn (spin (direction (colours n))) p).1, ?_⟩
    exact Prod.ext rfl (K_value n p hp hn.symm)
  exact S_pos.ne' (h K f hf S S_meas.nullMeasurableSet hs)
