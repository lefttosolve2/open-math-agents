import OMAStatements.S_mo_261580

-- Problem: Difference of hypoexponential distributions
-- Upstream: formal-conjectures statements/mo-261580.lean:0 (declaration OMA.S_mo_261580.main)
-- Credit: @kub-inst (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory

namespace OMA.Disproof_mo_261580

noncomputable def Q (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then -Real.log u else 1

lemma measurable_Q : Measurable Q := by
  unfold Q
  refine Measurable.ite ?_ Real.measurable_log.neg measurable_const
  exact (measurableSet_Ioi.inter measurableSet_Iio)

lemma Q_pos (u : ℝ) : 0 < Q u := by
  unfold Q
  split_ifs with h
  · exact neg_pos.mpr (Real.log_neg h.1 h.2)
  · norm_num

noncomputable def ν : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure ν := by
  constructor
  simp [ν, Real.volume_Ioo]

lemma map_Q_ν : ν.map Q = expMeasure 1 := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  refine Measure.ext_of_Iic (ν.map Q) (expMeasure 1) (fun x => ?_)
  rw [Measure.map_apply measurable_Q measurableSet_Iic]
  have hexp : (expMeasure 1) (Set.Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(1 * x)) else 0) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Set.Iic x))]
    change ENNReal.ofReal ((expMeasure 1).real (Set.Iic x)) = _
    rw [← ProbabilityTheory.cdf_eq_real, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1) x]
  rw [hexp]
  by_cases hx : x ≤ 0
  · have hpre : Q ⁻¹' Set.Iic x = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt hx (Q_pos u)
    rw [hpre, measure_empty]
    split_ifs with h0
    · have hxeq : x = 0 := le_antisymm hx h0
      simp [hxeq]
    · simp
  · push_neg at hx
    have h0 : 0 ≤ x := le_of_lt hx
    simp only [h0, ↓reduceIte]
    have hset : Q ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ico (Real.exp (-x)) 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ico]
      constructor
      · rintro ⟨hQx, hu0, hu1⟩
        refine ⟨?_, hu1⟩
        simp only [Q, hu0, hu1, and_self, ↓reduceIte] at hQx
        have hlog : -x ≤ Real.log u := by linarith
        simpa [Real.exp_log hu0] using Real.exp_le_exp.mpr hlog
      · rintro ⟨hexp', hu1⟩
        have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos (-x)) hexp'
        refine ⟨?_, hu0, hu1⟩
        simp only [Q, hu0, hu1, and_self, ↓reduceIte]
        have hlog : -x ≤ Real.log u := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (-x)) hexp'
        linarith
    rw [ν, Measure.restrict_apply (measurableSet_Iic.preimage measurable_Q)]
    rw [hset, Real.volume_Ico]
    simp

noncomputable def μ : Measure (ℝ × ℝ) := ν.prod ν

instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

noncomputable def X (p : ℝ × ℝ) : ℝ := Q p.1 + Q p.2
noncomputable def Y (p : ℝ × ℝ) : ℝ := Q p.1

lemma measurable_X : Measurable X :=
  (measurable_Q.comp measurable_fst).add (measurable_Q.comp measurable_snd)

lemma measurable_Y : Measurable Y :=
  measurable_Q.comp measurable_fst

lemma map_Y_μ : μ.map Y = OMA.S_mo_261580.hypoexp [1] := by
  have h1 : μ.map Y = (μ.map Prod.fst).map Q := by
    rw [Measure.map_map measurable_Q measurable_fst]
    rfl
  rw [h1, μ, Measure.map_fst_prod, measure_univ, one_smul, map_Q_ν]
  rfl

lemma map_X_μ : μ.map X = OMA.S_mo_261580.hypoexp [1, 1] := by
  have h1 : μ.map X = (μ.map (Prod.map Q Q)).map (fun z : ℝ × ℝ => z.1 + z.2) := by
    rw [Measure.map_map (f := Prod.map Q Q) (g := fun z : ℝ × ℝ => z.1 + z.2)
        (measurable_fst.add measurable_snd) (measurable_Q.prodMap measurable_Q)]
    rfl
  rw [h1, μ, ← Measure.map_prod_map ν ν measurable_Q measurable_Q, map_Q_ν]
  rfl

def S1 : Set (ℝ × ℝ) := Set.Ioo (1 / 2 : ℝ) (5 / 8) ×ˢ Set.Ioo (1 / 10 : ℝ) (1 / 8)
def S2 : Set (ℝ × ℝ) := Set.Ioo (1 / 4 : ℝ) (3 / 8) ×ˢ Set.Ioo (1 / 2 : ℝ) (21 / 40)
def U0 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

lemma measurableSet_S1 : MeasurableSet S1 :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma measurableSet_S2 : MeasurableSet S2 :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma S1_sub_U0 : S1 ⊆ U0 := by
  rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma S2_sub_U0 : S2 ⊆ U0 := by
  rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma disjoint_S1_S2 : Disjoint S1 S2 := by
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨⟨h1, _⟩, _⟩ ⟨⟨_, h2⟩, _⟩
  linarith

open Classical in
noncomputable def T (p : ℝ × ℝ) : ℝ × ℝ :=
  if p ∈ S1 then (p.1 - 1 / 4, p.2 + 2 / 5)
  else if p ∈ S2 then (p.1 + 1 / 4, p.2 - 2 / 5)
  else p

lemma measurable_T : Measurable T := by
  classical
  unfold T
  refine Measurable.ite measurableSet_S1 ?_ (Measurable.ite measurableSet_S2 ?_ measurable_id)
  · exact (measurable_fst.sub measurable_const).prodMk (measurable_snd.add measurable_const)
  · exact (measurable_fst.add measurable_const).prodMk (measurable_snd.sub measurable_const)

lemma measurableSet_U0 : MeasurableSet U0 :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma T_mem_S2_of_mem_S1 {p : ℝ × ℝ} (hp : p ∈ S1) : T p ∈ S2 := by
  rcases p with ⟨u, v⟩
  simp only [T, hp, ↓reduceIte]
  simp only [S1, S2, Set.mem_prod, Set.mem_Ioo] at hp ⊢
  rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma T_mem_S1_of_mem_S2 {p : ℝ × ℝ} (hp : p ∈ S2) : T p ∈ S1 := by
  have h1 : p ∉ S1 := Set.disjoint_right.mp disjoint_S1_S2 hp
  rcases p with ⟨u, v⟩
  simp only [T, h1, hp, ↓reduceIte]
  simp only [S1, S2, Set.mem_prod, Set.mem_Ioo] at hp ⊢
  rcases hp with ⟨⟨h2, h3⟩, ⟨h4, h5⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma μ_eq_restrict : μ = (volume.prod volume).restrict U0 := by
  rw [μ, ν, U0, Measure.prod_restrict]

lemma measure_T_preimage_S1 (E : Set (ℝ × ℝ)) :
    μ (T ⁻¹' (E ∩ S1)) = μ (E ∩ S1) := by
  have hpre : T ⁻¹' (E ∩ S1) = (fun p : ℝ × ℝ => p + (1 / 4, -2 / 5)) ⁻¹' (E ∩ S1) := by
    ext ⟨u, v⟩
    constructor
    · intro h
      have hT : T (u, v) ∈ S1 := h.2
      have h2 : (u, v) ∈ S2 := by
        by_cases hs1 : (u, v) ∈ S1
        · exact False.elim (Set.disjoint_left.mp disjoint_S1_S2 hT (T_mem_S2_of_mem_S1 hs1))
        · by_cases hs2 : (u, v) ∈ S2
          · exact hs2
          · exfalso
            rw [T, if_neg hs1, if_neg hs2] at hT
            exact hs1 hT
      have hs1 : (u, v) ∉ S1 := Set.disjoint_right.mp disjoint_S1_S2 h2
      rw [Set.mem_preimage, T, if_neg hs1, if_pos h2] at h
      simpa [Prod.mk_add_mk, sub_eq_add_neg, neg_div] using h
    · intro h
      have h2 : (u, v) ∈ S2 := by
        have hS := h.2
        simp only [S1, S2, Set.mem_prod, Set.mem_Ioo, Prod.fst_add, Prod.snd_add] at hS ⊢
        rcases hS with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hs1 : (u, v) ∉ S1 := Set.disjoint_right.mp disjoint_S1_S2 h2
      rw [Set.mem_preimage, T, if_neg hs1, if_pos h2]
      simpa [Prod.mk_add_mk, sub_eq_add_neg, neg_div] using h
  have hsub1 : (fun p : ℝ × ℝ => p + (1 / 4, -2 / 5)) ⁻¹' (E ∩ S1) ⊆ U0 := by
    intro p hp
    have h2 : p ∈ S2 := by
      have hS := hp.2
      simp only [S1, S2, Set.mem_prod, Set.mem_Ioo, Prod.fst_add, Prod.snd_add] at hS ⊢
      rcases hS with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact S2_sub_U0 h2
  have hsub2 : E ∩ S1 ⊆ U0 := Set.inter_subset_right.trans S1_sub_U0
  rw [hpre, μ_eq_restrict, Measure.restrict_apply' measurableSet_U0,
      Measure.restrict_apply' measurableSet_U0,
      Set.inter_eq_left.mpr hsub1, Set.inter_eq_left.mpr hsub2]
  exact measure_preimage_add_right (volume.prod volume) (1 / 4, -2 / 5) (E ∩ S1)

lemma measure_T_preimage_S2 (E : Set (ℝ × ℝ)) :
    μ (T ⁻¹' (E ∩ S2)) = μ (E ∩ S2) := by
  have hpre : T ⁻¹' (E ∩ S2) = (fun p : ℝ × ℝ => p + (-1 / 4, 2 / 5)) ⁻¹' (E ∩ S2) := by
    ext ⟨u, v⟩
    constructor
    · intro h
      have hT : T (u, v) ∈ S2 := h.2
      have h1 : (u, v) ∈ S1 := by
        by_cases hs1 : (u, v) ∈ S1
        · exact hs1
        · by_cases hs2 : (u, v) ∈ S2
          · exact False.elim (Set.disjoint_left.mp disjoint_S1_S2 (T_mem_S1_of_mem_S2 hs2) hT)
          · exfalso
            rw [T, if_neg hs1, if_neg hs2] at hT
            exact hs2 hT
      rw [Set.mem_preimage, T, if_pos h1] at h
      simpa [Prod.mk_add_mk, sub_eq_add_neg, neg_div] using h
    · intro h
      have h1 : (u, v) ∈ S1 := by
        have hS := h.2
        simp only [S1, S2, Set.mem_prod, Set.mem_Ioo, Prod.fst_add, Prod.snd_add] at hS ⊢
        rcases hS with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [Set.mem_preimage, T, if_pos h1]
      simpa [Prod.mk_add_mk, sub_eq_add_neg, neg_div] using h
  have hsub1 : (fun p : ℝ × ℝ => p + (-1 / 4, 2 / 5)) ⁻¹' (E ∩ S2) ⊆ U0 := by
    intro p hp
    have h1 : p ∈ S1 := by
      have hS := hp.2
      simp only [S1, S2, Set.mem_prod, Set.mem_Ioo, Prod.fst_add, Prod.snd_add] at hS ⊢
      rcases hS with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact S1_sub_U0 h1
  have hsub2 : E ∩ S2 ⊆ U0 := Set.inter_subset_right.trans S2_sub_U0
  rw [hpre, μ_eq_restrict, Measure.restrict_apply' measurableSet_U0,
      Measure.restrict_apply' measurableSet_U0,
      Set.inter_eq_left.mpr hsub1, Set.inter_eq_left.mpr hsub2]
  exact measure_preimage_add_right (volume.prod volume) (-1 / 4, 2 / 5) (E ∩ S2)

lemma measurePreserving_T : MeasurePreserving T μ μ := by
  refine ⟨measurable_T, ?_⟩
  ext E hE
  rw [Measure.map_apply measurable_T hE]
  have hsplit : E = (E ∩ S1) ∪ (E ∩ S2) ∪ (E \ (S1 ∪ S2)) := by
    ext p
    by_cases h1 : p ∈ S1 <;> by_cases h2 : p ∈ S2 <;> simp [h1, h2]
  have hpre_rest : T ⁻¹' (E \ (S1 ∪ S2)) = E \ (S1 ∪ S2) := by
    ext p
    constructor
    · intro hp
      have hnot : p ∉ S1 ∧ p ∉ S2 := by
        refine ⟨fun h1 => hp.2 (Or.inr (T_mem_S2_of_mem_S1 h1)),
                fun h2 => hp.2 (Or.inl (T_mem_S1_of_mem_S2 h2))⟩
      simpa [T, hnot.1, hnot.2] using hp
    · intro hp
      have h1 : p ∉ S1 := fun h => hp.2 (Or.inl h)
      have h2 : p ∉ S2 := fun h => hp.2 (Or.inr h)
      simpa [Set.mem_preimage, T, h1, h2] using hp
  have hd12 : Disjoint (E ∩ S1) (E ∩ S2) :=
    disjoint_S1_S2.mono Set.inter_subset_right Set.inter_subset_right
  have hd12r : Disjoint ((E ∩ S1) ∪ (E ∩ S2)) (E \ (S1 ∪ S2)) := by
    rw [Set.disjoint_left]
    rintro p (⟨_, h1⟩ | ⟨_, h2⟩) ⟨_, hnot⟩
    · exact hnot (Or.inl h1)
    · exact hnot (Or.inr h2)
  have hm1 : MeasurableSet (E ∩ S1) := hE.inter measurableSet_S1
  have hm2 : MeasurableSet (E ∩ S2) := hE.inter measurableSet_S2
  have hmr : MeasurableSet (E \ (S1 ∪ S2)) := hE.diff (measurableSet_S1.union measurableSet_S2)
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  rw [Set.preimage_union,
      measure_union (hd12r.preimage T) (hmr.preimage measurable_T),
      Set.preimage_union,
      measure_union (hd12.preimage T) (hm2.preimage measurable_T),
      measure_union hd12r hmr, measure_union hd12 hm2,
      measure_T_preimage_S1, measure_T_preimage_S2, hpre_rest]

noncomputable def X' (p : ℝ × ℝ) : ℝ := X (T p)
noncomputable def Y' (p : ℝ × ℝ) : ℝ := Y p

lemma measurable_X' : Measurable X' := measurable_X.comp measurable_T
lemma measurable_Y' : Measurable Y' := measurable_Y

lemma map_X'_μ : μ.map X' = OMA.S_mo_261580.hypoexp [1, 1] := by
  have h1 : μ.map X' = (μ.map T).map X := by
    rw [Measure.map_map measurable_X measurable_T]
    rfl
  rw [h1, measurePreserving_T.map_eq, map_X_μ]

lemma Y'_lt_X' (p : ℝ × ℝ) : Y' p < X' p := by
  by_cases h1 : p ∈ S1
  · have h2 : T p ∈ S2 := T_mem_S2_of_mem_S1 h1
    rcases h1 with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    rcases h2 with ⟨⟨hu'1, hu'2⟩, ⟨hv'1, hv'2⟩⟩
    have hY : Y' p = -Real.log p.1 := by
      simp [Y', Y, Q, show 0 < p.1 by linarith, show p.1 < 1 by linarith]
    have hX : X' p = -Real.log (T p).1 + -Real.log (T p).2 := by
      simp [X', X, Q, show 0 < (T p).1 by linarith, show (T p).1 < 1 by linarith,
            show 0 < (T p).2 by linarith, show (T p).2 < 1 by linarith]
    rw [hY, hX]
    have hlog1 : Real.log (1 / 2 : ℝ) < Real.log p.1 := Real.log_lt_log (by norm_num) hu1
    have hlog2 : Real.log (T p).1 < Real.log (3 / 8 : ℝ) := Real.log_lt_log (by linarith) hu'2
    have hlog3 : Real.log (T p).2 < Real.log (21 / 40 : ℝ) := Real.log_lt_log (by linarith) hv'2
    have hlog4 : Real.log (3 / 8 : ℝ) + Real.log (21 / 40 : ℝ) < Real.log (1 / 2 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · by_cases h2 : p ∈ S2
    · have h3 : T p ∈ S1 := T_mem_S1_of_mem_S2 h2
      rcases h2 with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      rcases h3 with ⟨⟨hu'1, hu'2⟩, ⟨hv'1, hv'2⟩⟩
      have hY : Y' p = -Real.log p.1 := by
        simp [Y', Y, Q, show 0 < p.1 by linarith, show p.1 < 1 by linarith]
      have hX : X' p = -Real.log (T p).1 + -Real.log (T p).2 := by
        simp [X', X, Q, show 0 < (T p).1 by linarith, show (T p).1 < 1 by linarith,
              show 0 < (T p).2 by linarith, show (T p).2 < 1 by linarith]
      rw [hY, hX]
      have hlog1 : Real.log (1 / 4 : ℝ) < Real.log p.1 := Real.log_lt_log (by norm_num) hu1
      have hlog2 : Real.log (T p).1 < Real.log (5 / 8 : ℝ) := Real.log_lt_log (by linarith) hu'2
      have hlog3 : Real.log (T p).2 < Real.log (1 / 8 : ℝ) := Real.log_lt_log (by linarith) hv'2
      have hlog4 : Real.log (5 / 8 : ℝ) + Real.log (1 / 8 : ℝ) < Real.log (1 / 4 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    · simp only [X', Y', T, h1, h2, ↓reduceIte, X, Y]
      linarith [Q_pos p.2]

end OMA.Disproof_mo_261580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro hmain
  open OMA.Disproof_mo_261580 in
  have heq := hmain [1, 1] [1] (by simp) (by simp) (by simp) (by simp)
    (ℝ × ℝ) μ X Y X' Y'
    measurable_X measurable_Y measurable_X' measurable_Y'
    map_X_μ map_Y_μ map_X'_μ map_Y_μ
    (fun p => by simp only [X, Y]; linarith [Q_pos p.2])
    Y'_lt_X'
  open OMA.Disproof_mo_261580 in
  have hmeas := congrArg (fun m => m (Set.Ioi (Real.log 8))) heq
  rw [Measure.map_apply (f := fun ω => X ω - Y ω) (measurable_X.sub measurable_Y) measurableSet_Ioi,
      Measure.map_apply (f := fun ω => X' ω - Y' ω) (measurable_X'.sub measurable_Y') measurableSet_Ioi] at hmeas
  set A : Set (ℝ × ℝ) := (fun p => X p - Y p) ⁻¹' Set.Ioi (Real.log 8)
  set B : Set (ℝ × ℝ) := (fun p => X' p - Y' p) ⁻¹' Set.Ioi (Real.log 8)
  have hS1A : S1 ⊆ A := by
    rintro p ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    change Real.log 8 < Q p.1 + Q p.2 - Q p.1
    have hQp2 : Q p.2 = -Real.log p.2 := by
      simp [Q, show 0 < p.2 by linarith, show p.2 < 1 by linarith]
    rw [add_sub_cancel_left, hQp2]
    have h1 : Real.log p.2 < Real.log (1 / 8 : ℝ) := Real.log_lt_log (by linarith) hv2
    have h2 : Real.log (1 / 8 : ℝ) = -Real.log 8 := by
      rw [one_div, Real.log_inv]
    linarith
  have hS1B : Disjoint S1 B := by
    rw [Set.disjoint_left]
    intro p hp hB
    have h2 : T p ∈ S2 := T_mem_S2_of_mem_S1 hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    rcases h2 with ⟨⟨hu'1, hu'2⟩, ⟨hv'1, hv'2⟩⟩
    change Real.log 8 < X (T p) - Y p at hB
    have hX : X (T p) = -Real.log (T p).1 + -Real.log (T p).2 := by
      simp [X, Q, show 0 < (T p).1 by linarith, show (T p).1 < 1 by linarith,
            show 0 < (T p).2 by linarith, show (T p).2 < 1 by linarith]
    have hYpos : 0 < Y p := Q_pos p.1
    have hlog1 : Real.log (1 / 4 : ℝ) < Real.log (T p).1 := Real.log_lt_log (by norm_num) hu'1
    have hlog2 : Real.log (1 / 2 : ℝ) < Real.log (T p).2 := Real.log_lt_log (by norm_num) hv'1
    have hlog3 : Real.log (1 / 4 : ℝ) + Real.log (1 / 2 : ℝ) = -Real.log 8 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
      rw [one_div, Real.log_inv]
    linarith
  have hBA : B ⊆ A := by
    intro p hB
    by_cases h1 : p ∈ S1
    · exact False.elim (Set.disjoint_left.mp hS1B h1 hB)
    · by_cases h2 : p ∈ S2
      · have h3 : T p ∈ S1 := T_mem_S1_of_mem_S2 h2
        rcases h2 with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
        rcases h3 with ⟨⟨hu'1, hu'2⟩, ⟨hv'1, hv'2⟩⟩
        change Real.log 8 < X (T p) - Y p at hB
        have hX : X (T p) = -Real.log (T p).1 + -Real.log (T p).2 := by
          simp [X, Q, show 0 < (T p).1 by linarith, show (T p).1 < 1 by linarith,
                show 0 < (T p).2 by linarith, show (T p).2 < 1 by linarith]
        have hY : Y p = -Real.log p.1 := by
          simp [Y, Q, show 0 < p.1 by linarith, show p.1 < 1 by linarith]
        have hlog1 : Real.log (1 / 2 : ℝ) < Real.log (T p).1 := Real.log_lt_log (by norm_num) hu'1
        have hlog2 : Real.log (1 / 10 : ℝ) < Real.log (T p).2 := Real.log_lt_log (by norm_num) hv'1
        have hlog3 : Real.log p.1 < Real.log (3 / 8 : ℝ) := Real.log_lt_log (by linarith) hu2
        have hlog4 : Real.log (3 / 8 : ℝ) < Real.log (1 / 2 : ℝ) + Real.log (1 / 10 : ℝ) + Real.log 8 := by
          rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
          exact Real.log_lt_log (by norm_num) (by norm_num)
        linarith
      · change Real.log 8 < X (T p) - Y p at hB
        simp only [T, h1, h2, ↓reduceIte] at hB
        exact hB
  have hle : μ (B ∪ S1) ≤ μ A := measure_mono (Set.union_subset hBA hS1A)
  rw [measure_union hS1B.symm measurableSet_S1, hmeas] at hle
  have hS1_pos : 0 < μ S1 := by
    rw [μ_eq_restrict, Measure.restrict_apply measurableSet_S1,
        Set.inter_eq_left.mpr S1_sub_U0, S1, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  have hB_ne_top : μ B ≠ ⊤ := measure_ne_top μ B
  have hlt : μ B < μ B + μ S1 := ENNReal.lt_add_right hB_ne_top (ne_of_gt hS1_pos)
  exact not_lt_of_ge hle hlt
