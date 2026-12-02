import OMAStatements.S_mo_436650
import Mathlib

namespace P436650
open OMA.S_mo_436650 Filter OnePoint
open scoped Topology

noncomputable def g (x : ℝ) : ℝ := if 0 ≤ x then x else 1 / x

lemma tendsto_line_infty_iff (w : ℕ → ℝ) :
    Tendsto (fun n => (w n : Line)) atTop (𝓝 ∞) ↔ Tendsto w atTop (atBot ⊔ atTop) := by
  rw [← cocompact_eq_atBot_atTop, ← Filter.coclosedCompact_eq_cocompact,
    ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
  rfl

lemma tendsto_line_coe_iff (w : ℕ → ℝ) (r : ℝ) :
    Tendsto (fun n => (w n : Line)) atTop (𝓝 (r : Line)) ↔ Tendsto w atTop (𝓝 r) :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).symm

end P436650

open OMA.S_mo_436650 P436650 Filter OnePoint in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_436650.main := by
  intro hS
  let f : ℝ → ℝ → ℝ := fun x _ => g x
  have onto : ∀ t, ∃ x y, f x y = t := by
    intro t
    by_cases ht : 0 ≤ t
    · exact ⟨t, 0, by simp [f, g, ht]⟩
    · have : ¬ 0 ≤ 1 / t := by
        push Not at ht ⊢; exact one_div_neg.2 ht
      exact ⟨1 / t, 0, by simp only [f, g, if_neg this]; field_simp⟩
  have hN : Number (extend f {∞} {((0 : ℝ) : Line)}) :=
    Number.apply f onto (Number.point _) (Number.point _)
  have hv : Tendsto (fun _ : ℕ => ((0 : ℝ) : Line)) atTop (𝓝 ((0 : ℝ) : Line)) := tendsto_const_nhds
  have hnat : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have mem0 : ((0 : ℝ) : Line) ∈ extend f {∞} {((0 : ℝ) : Line)} := by
    refine ⟨∞, rfl, _, rfl, fun n => -((n : ℝ) + 1), fun _ => 0, ?_, hv, ?_⟩
    · rw [tendsto_line_infty_iff]
      exact (tendsto_neg_atTop_atBot.comp hnat).mono_right le_sup_left
    · rw [tendsto_line_coe_iff]
      have e : ∀ n : ℕ, f (-((n : ℝ) + 1)) 0 = -(1 / ((n : ℝ) + 1)) := by
        intro n
        have : ¬ (0 : ℝ) ≤ -((n : ℝ) + 1) := by push Not; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
        simp only [f, g, if_neg this]
        rw [div_neg]
      simp only [e]
      have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        refine this.congr (fun n => ?_)
        simp
      simpa using h2.neg
  have memInf : (∞ : Line) ∈ extend f {∞} {((0 : ℝ) : Line)} := by
    refine ⟨∞, rfl, _, rfl, fun n => ((n : ℝ) + 1), fun _ => 0, ?_, hv, ?_⟩
    · rw [tendsto_line_infty_iff]
      exact hnat.mono_right le_sup_right
    · rw [tendsto_line_infty_iff]
      have e : ∀ n : ℕ, f ((n : ℝ) + 1) 0 = (n : ℝ) + 1 := by
        intro n
        have : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        simp only [f, g, if_pos this]
      simp only [e]
      exact hnat.mono_right le_sup_right
  have not1 : ((1 : ℝ) : Line) ∉ extend f {∞} {((0 : ℝ) : Line)} := by
    rintro ⟨a, ha, b, hb, u, v, hu, -, hz⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    rw [tendsto_line_infty_iff] at hu
    rw [tendsto_line_coe_iff] at hz
    have habs : Tendsto (fun n => |u n|) atTop atTop :=
      (tendsto_sup.2 ⟨tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop⟩).comp hu
    have e1 := habs.eventually_gt_atTop 2
    have e2 := (Metric.tendsto_nhds.1 hz) (1/2) (by norm_num)
    obtain ⟨n, h1, h2⟩ := (e1.and e2).exists
    rw [Real.dist_eq] at h2
    simp only [f, g] at h2
    split_ifs at h2 with hu0
    · rw [abs_of_nonneg hu0] at h1
      rw [abs_lt] at h2
      linarith
    · push Not at hu0
      rw [abs_of_neg hu0] at h1
      have : -(1 / 2 : ℝ) < 1 / u n := by
        rw [lt_div_iff_of_neg hu0]; linarith
      have : 1 / u n < 0 := one_div_neg.2 hu0
      rw [abs_lt] at h2
      linarith
  have hmem : extend f {∞} {((0 : ℝ) : Line)} ∈
      {X : Set Line | Number X ∧ ¬ ∃ a : Line, X = {a}} := by
    refine ⟨hN, ?_⟩
    rintro ⟨a, ha⟩
    rw [ha, Set.mem_singleton_iff] at mem0 memInf
    exact OnePoint.coe_ne_infty _ (mem0.trans memInf.symm)
  rw [hS, Set.mem_singleton_iff] at hmem
  apply not1
  rw [hmem]
  exact Set.mem_univ _
