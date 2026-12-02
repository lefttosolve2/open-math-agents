import OMAStatements.S_mo_436650
import Mathlib

/-!
Disproof of the "only extra Number is the whole line" alternative for mo-436650.
Take the surjection f(x, y) = y for |x| ≥ 1, and for |x| < 1 the step f(x, y) = 1 if x > 0, 0 if
x ≤ 0. Then extend f {0} {0} is a Number containing 0 and 1 (from u_n = ∓1/(2(n+1)), v_n = 0) and
contained in {0, 1} (near 0 the values of f lie in {0, 1}, a closed set). So it is neither a
singleton nor the whole compactified line.
-/

open OMA.S_mo_436650 Filter
open scoped Topology

namespace OMA.P436650

/-- The surjection. -/
noncomputable def f (x y : ℝ) : ℝ := if 1 ≤ |x| then y else if 0 < x then 1 else 0

theorem f_onto : ∀ t, ∃ x y, f x y = t := fun t => ⟨1, t, by simp [f]⟩

theorem coe_tendsto {u : ℕ → ℝ} {a : ℝ} :
    Tendsto (fun n => (u n : Line)) atTop (𝓝 (a : Line)) ↔ Tendsto u atTop (𝓝 a) :=
  (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).symm

theorem subset01 : extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} ⊆
    {((0 : ℝ) : Line), ((1 : ℝ) : Line)} := by
  rintro z ⟨a, ha, b, hb, u, v, hu, hv, hz⟩
  rw [Set.mem_singleton_iff] at ha
  subst ha
  have hu' : Tendsto u atTop (𝓝 0) := coe_tendsto.1 hu
  have hev : ∀ᶠ n in atTop, ((f (u n) (v n) : ℝ) : Line) ∈
      ({((0 : ℝ) : Line), ((1 : ℝ) : Line)} : Set Line) := by
    filter_upwards [Metric.tendsto_nhds.1 hu' 1 one_pos] with n hn
    rw [Real.dist_0_eq_abs] at hn
    have h1 : ¬ 1 ≤ |u n| := not_le.2 hn
    simp only [f, h1, if_false]
    split_ifs <;> simp
  have hcl : IsClosed ({((0 : ℝ) : Line), ((1 : ℝ) : Line)} : Set Line) :=
    (Set.toFinite _).isClosed
  exact hcl.mem_of_tendsto hz hev

theorem bounds (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := by
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  exact ⟨by positivity, (div_le_one (by linarith)).2 h⟩

theorem mem_seq (s c : ℝ) (hc : ∀ n : ℕ, f (1 / ((n : ℝ) + 1) * s) 0 = c) :
    ((c : ℝ) : Line) ∈ extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} := by
  refine ⟨_, rfl, _, rfl, fun n => 1 / ((n : ℝ) + 1) * s, fun _ => 0, ?_, ?_, ?_⟩
  · rw [coe_tendsto]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).mul_const s
    simpa using this
  · exact tendsto_const_nhds
  · simp only [hc]
    exact tendsto_const_nhds

theorem mem1 : ((1 : ℝ) : Line) ∈ extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} := by
  refine mem_seq (1 / 2) 1 fun n => ?_
  obtain ⟨h0, h1⟩ := bounds n
  have hp : 0 < 1 / ((n : ℝ) + 1) * (1 / 2) := by positivity
  have ha : ¬ 1 ≤ |1 / ((n : ℝ) + 1) * (1 / 2)| := by
    rw [abs_of_pos hp]; linarith
  simp only [f, ha, hp, if_false, if_true]

theorem mem0 : ((0 : ℝ) : Line) ∈ extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} := by
  refine mem_seq (-(1 / 2)) 0 fun n => ?_
  obtain ⟨h0, h1⟩ := bounds n
  have hn : ¬ 0 < 1 / ((n : ℝ) + 1) * (-(1 / 2)) := by nlinarith
  have ha : ¬ 1 ≤ |1 / ((n : ℝ) + 1) * (-(1 / 2))| := by
    rw [abs_of_neg (by nlinarith)]; linarith
  simp only [f, ha, hn, if_false]

end OMA.P436650

open OMA.P436650 in
theorem OMA.solution : type_of% @OMA.S_mo_436650.main := by
  intro h
  have hN : Number (extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)}) :=
    Number.apply f f_onto (Number.point _) (Number.point _)
  have hns : ¬ ∃ a : Line, extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} = {a} := by
    rintro ⟨a, ha⟩
    have e0 := mem0; have e1 := mem1
    rw [ha, Set.mem_singleton_iff] at e0 e1
    have : ((0 : ℝ) : Line) = ((1 : ℝ) : Line) := e0.trans e1.symm
    exact zero_ne_one (OnePoint.coe_injective this)
  have hmem : extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} ∈
      {X : Set Line | Number X ∧ ¬ ∃ a : Line, X = {a}} := ⟨hN, hns⟩
  rw [h, Set.mem_singleton_iff] at hmem
  have hinf : (OnePoint.infty : Line) ∈ extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} := by
    rw [hmem]; trivial
  have := subset01 hinf
  simp at this
