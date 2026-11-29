-- mo-401749 (question 4 of the post): proof. For the discrete risk process R_n = u + c n - (V_1 + ... + V_n)
-- with i.i.d. claims that are v_D with probability 1 - q and Pareto(v_P, 1/2) (infinite mean) with
-- probability q, ruin (R_n < 0 for some n >= 1) has probability 1 for every u >= 0 and every c > 0.
-- Idea: the events {V_j > u + c j} are independent and their probabilities are at least a constant times
-- 1/j, so their sum diverges; by the second Borel-Cantelli lemma infinitely many of them occur almost
-- surely, and since claims are nonnegative, any one of them already forces R_j < 0.
-- Scope: this answers ONE numbered question of the post ("Is it actually true that the infinite-time ruin
-- probability is 1?"). The post's main conjecture about the running average before ruin is not addressed.
-- Prior work: the fact is known. Denisov, Foss, Korshunov, "Tail asymptotics for the supremum of a random
-- walk when the mean is not finite", Queueing Systems 46 (2004) 15-33, arXiv:1303.4715, write for a random
-- walk with steps xi and supremum M: "In the present paper, we consider mainly the case where the xi's have
-- infinite mean. In this case, we should assume E xi^- = infinity, otherwise M = infinity." Here the step
-- is V - c, with positive part of infinite mean and negative part bounded by c, so M = infinity almost
-- surely, which is certain ruin for every u. Kortschak, Loisel and Ribereau, Stoch. Models 31 (2015)
-- 119-152 (HAL hal-00735843), introduction, state it for Poisson arrivals: "When alpha < 1, the ruin
-- probability is always 1 if one uses a constant premium income rate." What is new here is only the
-- machine-checked proof. Expected review verdict: known.
-- Not opened: the four Google Books previews linked in the post.
import OMAStatements.S_mo_401749
open MeasureTheory ProbabilityTheory Set Filter

namespace Mo401749

/-- lower bound for the Pareto(vP, 1/2) tail: for `x ≥ max vP 1`, mass of `(x, 2x]` is at least
`(1/2) √vP (2x)^(-2) x`. -/
lemma pareto_tail {vP x : ℝ} (hvP : 0 < vP) (hx1 : 1 ≤ x) (hxv : vP ≤ x) :
    ENNReal.ofReal ((1 / 2) * vP ^ (1 / 2 : ℝ) * (2 * x) ^ (-2 : ℝ) * x)
      ≤ paretoMeasure vP (1 / 2) (Ioi x) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set m : ℝ := (1 / 2) * vP ^ (1 / 2 : ℝ) * (2 * x) ^ (-2 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hsub : Ioc x (2 * x) ⊆ Ioi x := fun y hy => hy.1
  have h1 : paretoMeasure vP (1 / 2) (Ioc x (2 * x)) ≤ paretoMeasure vP (1 / 2) (Ioi x) :=
    measure_mono hsub
  refine le_trans ?_ h1
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioc]
  have h2 : ∫⁻ y in Ioc x (2 * x), ENNReal.ofReal m ≤ ∫⁻ y in Ioc x (2 * x), paretoPDF vP (1 / 2) y := by
    refine setLIntegral_mono' measurableSet_Ioc ?_
    intro y hy
    have hy0 : 0 < y := lt_trans hx0 hy.1
    have hy1 : 1 ≤ y := le_trans hx1 hy.1.le
    rw [paretoPDF_eq, if_pos (le_trans hxv hy.1.le)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : (2 * x) ^ (-2 : ℝ) ≤ y ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hy0 hy.2 (by norm_num)
    have e2 : y ^ (-2 : ℝ) ≤ y ^ (-(1 / 2 + 1) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    have hc : 0 ≤ (1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) := by positivity
    calc m = (1 / 2) * vP ^ (1 / 2 : ℝ) * (2 * x) ^ (-2 : ℝ) := rfl
      _ ≤ (1 / 2) * vP ^ (1 / 2 : ℝ) * y ^ (-(1 / 2 + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans e1 e2) hc
  refine le_trans ?_ h2
  rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hm0]
  apply ENNReal.ofReal_le_ofReal
  have : 2 * x - x = x := by ring
  rw [this]


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma ruin (V : ℕ → Ω → ℝ) (q vD vP u c : ℝ)
    (hq : 0 < q) (hvD : 0 < vD) (hvP : 0 < vP) (hu : 0 ≤ u) (hc : 0 < c)
    (hV : ∀ j, Measurable (V j)) (hind : iIndepFun V P)
    (hlaw : ∀ j, P.map (V j) = ENNReal.ofReal (1 - q) • Measure.dirac vD
        + ENNReal.ofReal q • paretoMeasure vP (1 / 2)) :
    P {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0} = 1 := by
  -- claims are a.s. nonnegative
  have hnn : ∀ j, ∀ᵐ ω ∂P, 0 ≤ V j ω := by
    intro j
    have h0 : P (V j ⁻¹' Iio 0) = 0 := by
      rw [← Measure.map_apply (hV j) measurableSet_Iio, hlaw j]
      have hd : (Measure.dirac vD) (Iio (0 : ℝ)) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Iio]
        simp [not_lt.2 hvD.le]
      have hp : paretoMeasure vP (1 / 2) (Iio 0) = 0 := by
        rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
        exact lintegral_paretoPDF_of_le hvP.le
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hd, hp, mul_zero, add_zero]
    rw [ae_iff]
    have : {a | ¬ 0 ≤ V j a} = V j ⁻¹' Iio 0 := by ext a; simp
    rw [this]; exact h0
  have hnn' : ∀ᵐ ω ∂P, ∀ j, 0 ≤ V j ω := ae_all_iff.2 hnn
  -- index shift so that the level is at least max vP 1
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, max vP 1 ≤ c * j0 := by
    obtain ⟨k, hk⟩ := exists_nat_ge (max vP 1 / c)
    exact ⟨k, by rw [div_le_iff₀ hc] at hk; linarith⟩
  have hj0pos : 1 ≤ j0 := by
    by_contra h
    have : j0 = 0 := by omega
    subst this
    have : (1 : ℝ) ≤ max vP 1 := le_max_right _ _
    simp at hj0; linarith
  set x : ℕ → ℝ := fun n => u + c * ((n + j0 : ℕ) : ℝ) with hx
  have hxge : ∀ n, max vP 1 ≤ x n := by
    intro n
    have : c * (j0 : ℝ) ≤ c * ((n + j0 : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact_mod_cast Nat.le_add_left j0 n
    simp only [hx]; linarith
  set s : ℕ → Set Ω := fun n => V (n + j0) ⁻¹' Ioi (x n) with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n => hV _ measurableSet_Ioi
  have hsind : iIndepSet s P := by
    rw [iIndepSet_iff_iIndep]
    have hW : iIndepFun (fun n => V (n + j0)) P :=
      hind.precomp (g := fun n => n + j0) (fun a b h => by simpa using h)
    refine iIndep_of_iIndep_of_le hW.iIndep ?_
    intro n
    apply MeasurableSpace.generateFrom_le
    intro t ht
    rw [mem_singleton_iff.1 ht]
    exact ⟨Ioi (x n), measurableSet_Ioi, rfl⟩
  set g : ℕ → ℝ := fun n => q * ((1 / 2) * vP ^ (1 / 2 : ℝ) * (2 * x n) ^ (-2 : ℝ) * x n) with hg
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n
    have : 0 < x n := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right vP 1)) (hxge n)
    simp only [hg]; positivity
  have hlow : ∀ n, ENNReal.ofReal (g n) ≤ P (s n) := by
    intro n
    have hx1 : 1 ≤ x n := le_trans (le_max_right _ _) (hxge n)
    have hxv : vP ≤ x n := le_trans (le_max_left _ _) (hxge n)
    have ht := pareto_tail hvP hx1 hxv
    simp only [hs]
    rw [← Measure.map_apply (hV _) measurableSet_Ioi, hlaw]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    refine le_trans ?_ le_add_self
    simp only [hg]
    rw [ENNReal.ofReal_mul hq.le]
    exact mul_le_mul' le_rfl ht
  have hsum : ∑' n, P (s n) = ⊤ := by
    by_contra hne
    have h1 : ∑' n, ENNReal.ofReal (g n) ≠ ⊤ :=
      ne_top_of_le_ne_top hne (ENNReal.tsum_le_tsum hlow)
    have h2 : Summable g := by
      have := ENNReal.summable_toReal h1
      simpa [ENNReal.toReal_ofReal (hg0 _)] using this
    -- g n ≥ K / (n + j0)
    have hK : ∀ n, (q * vP ^ (1 / 2 : ℝ) / (8 * (u + c))) * ((n + j0 : ℕ) : ℝ)⁻¹ ≤ g n := by
      intro n
      have hxpos : 0 < x n := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right vP 1)) (hxge n)
      have hn1 : (1 : ℝ) ≤ ((n + j0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_trans hj0pos (Nat.le_add_left j0 n)
      have hxle : x n ≤ (u + c) * ((n + j0 : ℕ) : ℝ) := by
        simp only [hx]; nlinarith
      have hpow : (2 * x n) ^ (-2 : ℝ) = ((2 * x n) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]; norm_num
      have hval : g n = q * vP ^ (1 / 2 : ℝ) / (8 * x n) := by
        simp only [hg]; rw [hpow]; field_simp; ring
      rw [hval]
      have hsq : 0 ≤ q * vP ^ (1 / 2 : ℝ) := by positivity
      have hnpos : (0 : ℝ) < ((n + j0 : ℕ) : ℝ) := lt_of_lt_of_le one_pos hn1
      have huc : 0 < u + c := by linarith
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
      apply div_le_div_of_nonneg_left hsq (by positivity)
      nlinarith
    have hKpos : 0 < q * vP ^ (1 / 2 : ℝ) / (8 * (u + c)) := by
      have : 0 < u + c := by linarith
      positivity
    have h3 : Summable (fun n : ℕ => ((n + j0 : ℕ) : ℝ)⁻¹) := by
      have h4 : Summable (fun n : ℕ => (q * vP ^ (1 / 2 : ℝ) / (8 * (u + c))) * ((n + j0 : ℕ) : ℝ)⁻¹) :=
        Summable.of_nonneg_of_le (fun n => by positivity) hK h2
      exact (summable_mul_left_iff hKpos.ne').1 h4
    have h5 : Summable (fun n : ℕ => (n : ℝ)⁻¹) := (summable_nat_add_iff j0).1 h3
    exact Real.not_summable_natCast_inv h5
  have hBC : P (limsup s atTop) = 1 := measure_limsup_eq_one hsm hsind hsum
  have hmeas : MeasurableSet (limsup s atTop) := MeasurableSet.measurableSet_limsup hsm
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    rw [ae_iff]
    have : {a | a ∉ limsup s atTop} = (limsup s atTop)ᶜ := rfl
    rw [this, prob_compl_eq_zero_iff hmeas]; exact hBC
  have htarget : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0} := by
    filter_upwards [hae, hnn'] with ω hω hpos
    rw [mem_limsup_iff_frequently_mem] at hω
    obtain ⟨n, hn⟩ := hω.exists
    refine ⟨n + j0, Nat.le_trans hj0pos (Nat.le_add_left j0 n), ?_⟩
    have hmem : n + j0 ∈ Finset.Icc 1 (n + j0) :=
      Finset.mem_Icc.2 ⟨Nat.le_trans hj0pos (Nat.le_add_left j0 n), le_rfl⟩
    have hle : V (n + j0) ω ≤ ∑ j ∈ Finset.Icc 1 (n + j0), V j ω :=
      Finset.single_le_sum (fun j _ => hpos j) hmem
    have hgt : x n < V (n + j0) ω := hn
    simp only [hx] at hgt
    linarith
  have hle1 : P {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0} ≤ 1 := prob_le_one
  refine le_antisymm hle1 ?_
  have hnull : P {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0}ᶜ = 0 := by
    rw [← mem_ae_iff]; exact htarget
  calc (1 : ENNReal) = P univ := measure_univ.symm
    _ ≤ P ({ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0}
          ∪ {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0}ᶜ) := by
        rw [union_compl_self]
    _ ≤ P {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0}
          + P {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0}ᶜ := measure_union_le _ _
    _ = P {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0} := by rw [hnull, add_zero]

end Mo401749

theorem OMA.solution : type_of% @OMA.S_mo_401749.main := by
  intro Ω mΩ P hP V q vD vP u c hq hq1 hvD hvP hu hc hV hind hlaw
  exact Mo401749.ruin V q vD vP u c hq hvD hvP hu hc hV hind hlaw

