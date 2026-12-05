import OMAStatements.S_mo_427873
import Mathlib

/-!
Take the fan F of lines through the origin of the plane: the vertical axis and the lines
x * (n + 1) = y. It is star-convex about 0, hence contractible, hence homotopy equivalent to a
point. The points (1 / (n + 1), 1) tend to (0, 1), but no path inside {y > 1/2} joins them to
(0, 1): the slope x / y along such a path would take every value in [0, 1 / (n + 1)], while on F
it only takes the values 0 and 1 / (m + 1).
-/

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_427873.main := by
  intro P hP1 hPt
  obtain ⟨F, hF⟩ : ∃ F : Set (ℝ × ℝ),
      ∀ p, p ∈ F ↔ (p.1 = 0 ∨ ∃ n : ℕ, p.1 * ((n : ℝ) + 1) = p.2) :=
    ⟨{p | p.1 = 0 ∨ ∃ n : ℕ, p.1 * ((n : ℝ) + 1) = p.2}, fun _ => Iff.rfl⟩
  have hstar : StarConvex ℝ (0 : ℝ × ℝ) F := by
    rw [starConvex_zero_iff]
    intro p hp a _ _
    rw [hF] at hp ⊢
    rcases hp with h | ⟨n, hn⟩
    · left
      simp only [Prod.smul_fst, smul_eq_mul, h, mul_zero]
    · right
      refine ⟨n, ?_⟩
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← hn]
      ring
  have h0 : (0 : ℝ × ℝ) ∈ F := (hF _).2 (Or.inl rfl)
  have hC : ContractibleSpace ↥F := hstar.contractibleSpace ⟨_, h0⟩
  have hx : ((0 : ℝ), (1 : ℝ)) ∈ F := (hF _).2 (Or.inl rfl)
  have hy : ∀ n : ℕ, ((1 / ((n : ℝ) + 1)), (1 : ℝ)) ∈ F := by
    intro n
    rw [hF]
    right
    refine ⟨n, ?_⟩
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    exact one_div_mul_cancel this
  refine ⟨TopCat.of ↥F, show T2Space ↥F from inferInstance,
    show ParacompactSpace ↥F from inferInstance, hC, ?_, ?_⟩
  · obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ↥F
    exact hPt (TopCat.of Unit) (TopCat.of ↥F) e.symm hP1
  refine ⟨(⟨(0, 1), hx⟩ : ↥F), {p : ↥F | (1 / 2 : ℝ) < p.val.2}, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  · show (1 / 2 : ℝ) < 1
    norm_num
  intro V hV
  have ht : Filter.Tendsto (fun n : ℕ => (⟨(1 / ((n : ℝ) + 1), 1), hy n⟩ : ↥F)) Filter.atTop
      (𝓝 ⟨(0, 1), hx⟩) := by
    rw [tendsto_subtype_rng]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
  obtain ⟨n, hn⟩ := (ht.eventually_mem hV).exists
  refine ⟨_, hn, ?_⟩
  rintro ⟨γ, hγ⟩
  have hpos : ∀ t, (1 / 2 : ℝ) < (γ t).val.2 := hγ
  have hne : ∀ t, (γ t).val.2 ≠ 0 := fun t => (lt_trans (by norm_num) (hpos t)).ne'
  let r : unitInterval → ℝ := fun t => (γ t).val.1 / (γ t).val.2
  have hr : Continuous r := by
    apply Continuous.div
    · exact continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
    · exact continuous_snd.comp (continuous_subtype_val.comp γ.continuous)
    · exact hne
  have hr0 : r 0 = 0 := by
    have e0 : γ 0 = ⟨(0, 1), hx⟩ := γ.source
    show (γ 0).val.1 / (γ 0).val.2 = 0
    rw [e0]
    exact zero_div _
  have hr1 : r 1 = 1 / ((n : ℝ) + 1) := by
    have e1 : γ 1 = ⟨(1 / ((n : ℝ) + 1), 1), hy n⟩ := γ.target
    show (γ 1).val.1 / (γ 1).val.2 = 1 / ((n : ℝ) + 1)
    rw [e1]
    exact div_one _
  have hd : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  obtain ⟨t, htc⟩ := intermediate_value_univ (0 : unitInterval) 1 hr
    (show 1 / ((n : ℝ) + 3 / 2) ∈ Set.Icc (r 0) (r 1) from
      ⟨by rw [hr0]; positivity,
       by rw [hr1]; exact one_div_le_one_div_of_le (by positivity) (by linarith)⟩)
  have htc' : (γ t).val.1 / (γ t).val.2 = 1 / ((n : ℝ) + 3 / 2) := htc
  rcases (hF _).1 (γ t).property with h | ⟨m, hm⟩
  · rw [h, zero_div] at htc'
    have : (0 : ℝ) < 1 / ((n : ℝ) + 3 / 2) := by positivity
    linarith
  · rw [div_eq_div_iff (hne t) hd] at htc'
    have h1 : (γ t).val.1 * ((n : ℝ) + 3 / 2) = (γ t).val.2 := by linarith
    have ha : (γ t).val.1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hne t hm.symm
    have h2 : (m : ℝ) + 1 = n + 3 / 2 := mul_left_cancel₀ ha (by rw [hm, h1])
    have h3 : (2 * m + 2 : ℝ) = 2 * n + 3 := by linarith
    have h4 : 2 * m + 2 = 2 * n + 3 := by exact_mod_cast h3
    omega
