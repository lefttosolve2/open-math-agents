import OMAStatements.S_mo_311374

-- Problem: MathOverflow 311374 — Singular invariant measures on the cylinder of oriented lines
-- Upstream: statements/mo-311374.lean (declaration OMA.S_mo_311374.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

open Set MeasureTheory

namespace MO311374Proof

open OMA.S_mo_311374

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def theta0 : Direction := ((Real.arctan (Real.sqrt 2) : ℝ) : Real.Angle)

lemma cos_theta0 : Real.Angle.cos theta0 = 1 / Real.sqrt 3 := by
  dsimp only [theta0]
  rw [Real.Angle.cos_coe, Real.cos_arctan]
  have h1 : 1 + (Real.sqrt 2) ^ 2 = 3 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [h1]

lemma sin_theta0 : Real.Angle.sin theta0 = Real.sqrt 2 / Real.sqrt 3 := by
  dsimp only [theta0]
  rw [Real.Angle.sin_coe, Real.sin_arctan]
  have h1 : 1 + (Real.sqrt 2) ^ 2 = 3 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [h1]

lemma theta0_not_rational (m n : ℤ) (θ : Direction)
    (hmn : m ≠ 0 ∨ n ≠ 0)
    (hcos : Real.Angle.cos θ = (m : ℝ) / vectorLength m n)
    (hsin : Real.Angle.sin θ = (n : ℝ) / vectorLength m n) :
    θ ≠ theta0 := by
  intro heq
  subst heq
  rw [cos_theta0] at hcos
  rw [sin_theta0] at hsin
  have hLpos : 0 < vectorLength m n := by
    unfold vectorLength
    apply Real.sqrt_pos.mpr
    rcases hmn with hm | hn
    · have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      nlinarith [sq_pos_of_ne_zero this, sq_nonneg (n : ℝ)]
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      nlinarith [sq_pos_of_ne_zero this, sq_nonneg (m : ℝ)]
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hcos
    exact (div_pos one_pos h3pos).ne' hcos
  have hrat : Real.sqrt 2 = ((n : ℚ) / (m : ℚ) : ℚ) := by
    have h1 : (m : ℝ) * Real.sqrt 3 = vectorLength m n := by
      have := hcos
      field_simp [h3pos.ne', hLpos.ne'] at this
      linarith
    have h2 : (n : ℝ) * Real.sqrt 3 = Real.sqrt 2 * vectorLength m n := by
      have := hsin
      field_simp [h3pos.ne', hLpos.ne'] at this
      linarith
    have h3 : (n : ℝ) = Real.sqrt 2 * (m : ℝ) := by
      have : (n : ℝ) * Real.sqrt 3 = Real.sqrt 2 * (m : ℝ) * Real.sqrt 3 := by
        rw [h2, ← h1]; ring
      exact mul_right_cancel₀ h3pos.ne' this
    push_cast
    field_simp [hm0]
    linarith
  exact irrational_sqrt_two ⟨(n : ℚ) / (m : ℚ), hrat.symm⟩

lemma measurable_embedOffset (θ : Direction) : Measurable (embedOffset θ) :=
  measurable_const.prodMk measurable_id

lemma measurable_translate (m n : ℤ) : Measurable (OMA.S_mo_311374.translate m n) := by
  unfold OMA.S_mo_311374.translate
  have hc : Continuous (fun q : Cylinder =>
      (q.1, q.2 + (m : ℝ) * Real.Angle.cos q.1 + (n : ℝ) * Real.Angle.sin q.1)) :=
    continuous_fst.prodMk
      ((continuous_snd.add (continuous_const.mul (Real.Angle.continuous_cos.comp continuous_fst))).add
        (continuous_const.mul (Real.Angle.continuous_sin.comp continuous_fst)))
  exact hc.measurable

lemma volume_singleton_addCircle (θ : Direction) :
    (volume : Measure Direction) {θ} = 0 := by
  by_contra hne
  let a : ℕ → Direction := fun k => ((k : ℝ) : Direction) + θ
  have hinj : Function.Injective a := by
    intro k m hkm
    have hdiff : ((k : ℝ) : Direction) = ((m : ℝ) : Direction) := add_right_cancel hkm
    rw [QuotientAddGroup.eq] at hdiff
    obtain ⟨z, hz⟩ := hdiff
    simp only [zsmul_eq_mul] at hz
    by_contra hne_km
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero, zero_mul] at hz
      have : (k : ℝ) = (m : ℝ) := by linarith
      exact hne_km (by exact_mod_cast this)
    have hpi : Real.pi = (((m : ℤ) - (k : ℤ) : ℚ) / (2 * (z : ℚ) : ℚ) : ℚ) := by
      have hzR : (z : ℝ) ≠ 0 := by exact_mod_cast hz_ne
      push_cast
      field_simp [hzR]
      linarith
    exact irrational_pi ⟨((m : ℤ) - (k : ℤ) : ℚ) / (2 * (z : ℚ) : ℚ), hpi.symm⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => ({a k} : Set Direction)) :=
    fun i j hij => Set.disjoint_singleton.mpr (fun h => hij (hinj h))
  have hmeas_eq : ∀ k : ℕ, (volume : Measure Direction) {a k} = (volume : Measure Direction) {θ} := by
    intro k
    have hpre : ((fun x : Direction => ((k : ℝ) : Direction) + x) ⁻¹' {a k}) = {θ} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, a]
      exact ⟨add_left_cancel, fun hx => hx ▸ rfl⟩
    rw [← hpre]
    exact (measure_preimage_add (volume : Measure Direction) ((k : ℝ) : Direction) {a k}).symm
  have hsum : ∑' k : ℕ, (volume : Measure Direction) {a k} =
      (volume : Measure Direction) (⋃ k : ℕ, {a k}) :=
    (measure_iUnion hdisj (fun k => MeasurableSet.singleton _)).symm
  have htop : ∑' _k : ℕ, (volume : Measure Direction) {θ} = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero hne
  have hle : (⊤ : ENNReal) ≤ (volume : Measure Direction) Set.univ := by
    rw [← htop, ← tsum_congr hmeas_eq, hsum]
    exact measure_mono (Set.subset_univ _)
  exact not_lt_of_ge hle (measure_lt_top (volume : Measure Direction) Set.univ)

end MO311374Proof

theorem OMA.solution : type_of% @OMA.S_mo_311374.main := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let μ : Measure OMA.S_mo_311374.Cylinder :=
    (volume : Measure ℝ).map (OMA.S_mo_311374.embedOffset MO311374Proof.theta0)
  have hmeas_emb : Measurable (OMA.S_mo_311374.embedOffset MO311374Proof.theta0) :=
    MO311374Proof.measurable_embedOffset _
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. MutuallySingular with volume
    let S : Set OMA.S_mo_311374.Cylinder := {MO311374Proof.theta0} ×ˢ Set.univ
    have hSmeas : MeasurableSet S := (MeasurableSet.singleton _).prod MeasurableSet.univ
    refine ⟨Sᶜ, hSmeas.compl, ?_, ?_⟩
    · rw [Measure.map_apply hmeas_emb hSmeas.compl]
      have hemp : OMA.S_mo_311374.embedOffset MO311374Proof.theta0 ⁻¹' Sᶜ = ∅ := by
        ext t
        simp [S, OMA.S_mo_311374.embedOffset]
      rw [hemp, measure_empty]
    · rw [compl_compl]
      change (volume : Measure OMA.S_mo_311374.Direction).prod (volume : Measure ℝ) S = 0
      rw [Measure.prod_prod, MO311374Proof.volume_singleton_addCircle, zero_mul]
  · -- 2. Vanishes on every pencil
    intro x y
    have hp_meas : MeasurableSet (OMA.S_mo_311374.pencil x y) := by
      have hcl : IsClosed (OMA.S_mo_311374.pencil x y) :=
        isClosed_eq continuous_snd
          ((continuous_const.mul (Real.Angle.continuous_cos.comp continuous_fst)).add
            (continuous_const.mul (Real.Angle.continuous_sin.comp continuous_fst)))
      exact hcl.measurableSet
    rw [Measure.map_apply hmeas_emb hp_meas]
    have hpre : OMA.S_mo_311374.embedOffset MO311374Proof.theta0 ⁻¹' OMA.S_mo_311374.pencil x y =
        {x * Real.Angle.cos MO311374Proof.theta0 + y * Real.Angle.sin MO311374Proof.theta0} := by
      ext t
      simp [OMA.S_mo_311374.embedOffset, OMA.S_mo_311374.pencil]
    rw [hpre, measure_singleton]
  · -- 3. Finite on compact sets
    intro K hK
    have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hsub : OMA.S_mo_311374.embedOffset MO311374Proof.theta0 ⁻¹' K ⊆ Prod.snd '' K := by
      intro t ht
      exact ⟨(MO311374Proof.theta0, t), ht, rfl⟩
    have hle : μ K ≤ volume (Prod.snd '' K) := by
      calc μ K ≤ μ (Set.univ ×ˢ (Prod.snd '' K)) :=
            measure_mono (fun q hq => ⟨trivial, ⟨q, hq, rfl⟩⟩)
        _ = volume (OMA.S_mo_311374.embedOffset MO311374Proof.theta0 ⁻¹' (Set.univ ×ˢ (Prod.snd '' K))) :=
            Measure.map_apply hmeas_emb (MeasurableSet.univ.prod hK2.isClosed.measurableSet)
        _ = volume (Prod.snd '' K) := by
            congr 1; ext t; simp [OMA.S_mo_311374.embedOffset]
    exact lt_of_le_of_lt hle hK2.measure_lt_top
  · -- 4. Invariant under integer translations
    intro m n
    dsimp only [μ]
    rw [Measure.map_map (MO311374Proof.measurable_translate m n) hmeas_emb]
    let c : ℝ := (m : ℝ) * Real.Angle.cos MO311374Proof.theta0 +
      (n : ℝ) * Real.Angle.sin MO311374Proof.theta0
    have hcomp : OMA.S_mo_311374.translate m n ∘ OMA.S_mo_311374.embedOffset MO311374Proof.theta0 =
        OMA.S_mo_311374.embedOffset MO311374Proof.theta0 ∘ (fun t : ℝ => t + c) := by
      funext t
      simp only [Function.comp_apply, OMA.S_mo_311374.translate, OMA.S_mo_311374.embedOffset, c]
      congr 1; ring
    rw [hcomp, ← Measure.map_map hmeas_emb (measurable_add_const c),
      map_add_right_eq_self]
  · -- 5. Not a listed sum
    rintro ⟨m, n, θ, f, hprop, hEq⟩
    let A : Set OMA.S_mo_311374.Cylinder := {MO311374Proof.theta0} ×ˢ Set.Icc (0 : ℝ) 1
    have hAmeas : MeasurableSet A := (MeasurableSet.singleton _).prod measurableSet_Icc
    have hLHS : μ A = 1 := by
      rw [Measure.map_apply hmeas_emb hAmeas]
      have hpre : OMA.S_mo_311374.embedOffset MO311374Proof.theta0 ⁻¹' A = Set.Icc (0 : ℝ) 1 := by
        ext t; simp [A, OMA.S_mo_311374.embedOffset]
      rw [hpre, Real.volume_Icc]
      norm_num
    have hRHS : Measure.sum (fun i =>
        ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (f i t))).map
          (OMA.S_mo_311374.embedOffset (θ i))) A = 0 := by
      rw [Measure.sum_apply _ hAmeas]
      have hterm : ∀ i : ℕ,
          ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (f i t))).map
            (OMA.S_mo_311374.embedOffset (θ i)) A = 0 := by
        intro i
        rw [Measure.map_apply (MO311374Proof.measurable_embedOffset (θ i)) hAmeas]
        have hne : θ i ≠ MO311374Proof.theta0 :=
          MO311374Proof.theta0_not_rational (m i) (n i) (θ i) (hprop i).1 (hprop i).2.1 (hprop i).2.2.1
        have hemp : OMA.S_mo_311374.embedOffset (θ i) ⁻¹' A = ∅ := by
          ext t
          simp [A, OMA.S_mo_311374.embedOffset, hne]
        rw [hemp, measure_empty]
      simp [hterm]
    rw [hEq, hRHS] at hLHS
    exact zero_ne_one hLHS
