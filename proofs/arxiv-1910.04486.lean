import OMAStatements.S_arxiv_1910_04486
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_arxiv_1910_04486

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04486.main := by
  intro c θ a hc hθ ha had
  let b := (θ - 1) / (c * θ)
  let d := delta0 c θ
  let t := θ * d - a
  let p := θ / (θ - 1)
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 0 < θ - 1 := by linarith
  have hb : 0 < b := div_pos hθ1 (mul_pos hc hθ0)
  have hp : 1 < p := by
    dsimp [p]
    apply (lt_div_iff₀ hθ1).2
    linarith
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  have hd : 0 < d := by
    change 0 < 1 / (c * θ) * b ^ (θ - 1)
    exact mul_pos (div_pos one_pos (mul_pos hc hθ0)) (Real.rpow_pos_of_pos hb _)
  have ht : 0 < t := by
    change a ≤ d at had
    dsimp [t]
    nlinarith [mul_pos hθ1 hd]
  have hbase : c * t + c * a = b ^ (θ - 1) := by
    dsimp [t, d, delta0, b]
    field_simp
    <;> ring
  have hbprod : b * b ^ (θ - 1) = (θ - 1) * d := by
    dsimp [b, d, delta0]
    ring
  have hexp : (θ - 1) * p = θ := by
    dsimp [p]
    field_simp
  have hexp' : (θ - 1) * (p - 1) = 1 := by
    linarith [hexp]
  have hc_pb : c * p * b = 1 := by
    dsimp [p, b]
    field_simp
  have hzero : 0 < g c θ a 0 := by
    simp only [g, mul_zero, zero_add, sub_zero]
    exact Real.rpow_pos_of_pos (mul_pos hc ha) _
  have hend : g c θ a t = a - d := by
    change (c * t + c * a) ^ p - t = a - d
    rw [hbase, ← Real.rpow_mul hb.le, hexp]
    have hsum : θ = 1 + (θ - 1) := by ring
    rw [hsum, Real.rpow_add hb, Real.rpow_one]
    rw [hbprod]
    dsimp [t]
    ring
  have hder (x : ℝ) : HasDerivAt (g c θ a)
      (c * p * (c * x + c * a) ^ (p - 1) - 1) x := by
    have hlin : HasDerivAt (fun z : ℝ => c * z + c * a) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).add_const (c * a)
    exact (hlin.rpow_const (p := p) (Or.inr hp.le)).sub (hasDerivAt_id x)
  have hcont : Continuous (g c θ a) :=
    continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hanti : StrictAntiOn (g c θ a) (Set.Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hder x).deriv]
    have hpos : 0 ≤ c * x + c * a := by
      exact add_nonneg (mul_nonneg hc.le hx.1.le) (mul_nonneg hc.le ha.le)
    have hlt : c * x + c * a < b ^ (θ - 1) := by
      rw [← hbase]
      linarith [mul_lt_mul_of_pos_left hx.2 hc]
    have hpow := Real.rpow_lt_rpow hpos hlt hpm
    rw [← Real.rpow_mul hb.le, hexp', Real.rpow_one] at hpow
    have hmul := mul_lt_mul_of_pos_left hpow (mul_pos hc hp0)
    linarith
  refine ⟨hzero, ht, hend, hanti, ?_⟩
  have hmem : (0 : ℝ) ∈ Set.Icc (g c θ a t) (g c θ a 0) := by
    rw [hend]
    exact ⟨sub_nonpos.mpr had, hzero.le⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' ht.le hcont.continuousOn hmem
  have hypos : 0 < y := by
    refine lt_of_le_of_ne hy.1 ?_
    intro he
    rw [← he] at hy0
    linarith
  refine ⟨y, ⟨⟨hypos, hy.2⟩, hy0⟩, ?_⟩
  intro z hz
  exact hanti.injOn ⟨hz.1.1.le, hz.1.2⟩ hy (hz.2.trans hy0.symm)
