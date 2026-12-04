import OMAStatements.S_mo_95156
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.UniformApproximation

open Filter Function
open scoped NNReal Topology

private theorem coupled_pair_iff (F G : ℂ → ℂ) {k : ℝ≥0}
    (h : ContractingWith k (F ∘ G)) (v : ℂ × ℂ) :
    (v.1 = F v.2 ∧ v.2 = G v.1) ↔
      v = (ContractingWith.fixedPoint (F ∘ G) h,
        G (ContractingWith.fixedPoint (F ∘ G) h)) := by
  constructor
  · rintro ⟨hv₁, hv₂⟩
    have hv : IsFixedPt (F ∘ G) v.1 := by
      change F (G v.1) = v.1
      rw [← hv₂, ← hv₁]
    have hx := h.fixedPoint_unique hv
    exact Prod.ext hx (hv₂.trans (congrArg G hx))
  · rintro rfl
    exact ⟨h.fixedPoint_isFixedPt.eq.symm, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG hfu hgu hP hQ
  have hlimit : ContractingWith (a * b) (F ∘ G) := ⟨hab, hF.comp hG⟩
  have hseq (n : ℕ) : ContractingWith (a * b) (f n ∘ g n) :=
    ⟨hab, (hf n).comp (hg n)⟩
  let x := ContractingWith.fixedPoint (F ∘ G) hlimit
  let xn (n : ℕ) := ContractingWith.fixedPoint (f n ∘ g n) (hseq n)
  refine ⟨(x, G x), fun n => (xn n, g n (xn n)), ?_, ?_, ?_⟩
  · exact coupled_pair_iff F G hlimit
  · intro n v
    rw [hP, hQ]
    exact coupled_pair_iff (f n) (g n) (hseq n) v
  · have hx : F (G x) = x := hlimit.fixedPoint_isFixedPt.eq
    have hres : Tendsto (fun n => f n (g n x)) atTop (𝓝 x) := by
      simpa only [hx] using
        (hfu.tendsto_comp hF.continuous.continuousAt (hgu.tendsto_at x))
    have hgap := hlimit.one_sub_K_pos
    have hxn : Tendsto xn atTop (𝓝 x) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hres _ (mul_pos hε hgap)] with n hn
      have hbound : dist x (xn n) ≤ dist x (f n (g n x)) / (1 - (↑(a * b) : ℝ)) :=
        (hseq n).dist_fixedPoint_le x
      rw [dist_comm]
      apply hbound.trans_lt ((div_lt_iff₀ hgap).mpr _)
      rwa [dist_comm]
    exact hxn.prodMk_nhds (hgu.tendsto_comp hG.continuous.continuousAt hxn)
