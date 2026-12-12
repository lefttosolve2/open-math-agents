import OMAStatements.S_mo_218508

/- A finite family of congruent, closed, axis-parallel squares with rational
centres and radius suffices for the original measurable-set problem. The
product metric on ℝ × ℝ is the maximum metric. Compact inner regularity
preserves strict area excess. Compactness of the triple product preserves
avoidance of area one under sufficiently small perturbations. -/

namespace OMA.R_mo_218508_R1

open Set MeasureTheory Metric
open OMA.S_mo_218508

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (F : Finset (ℚ × ℚ)) (e : ℚ), 0 < e →
    let U := ⋃ a ∈ F, closedBall ((a.1 : ℝ), (a.2 : ℝ)) (e : ℝ)
    ENNReal.ofReal c < volume U →
    ∃ p ∈ U, ∃ q ∈ U, ∃ r ∈ U, |cross p q r| / 2 = 1

def H2 : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K →
    (∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, |cross p q r| / 2 ≠ 1) →
    ∃ (F : Finset (ℚ × ℚ)) (e : ℚ), 0 < e ∧
      let U := ⋃ a ∈ F, closedBall ((a.1 : ℝ), (a.2 : ℝ)) (e : ℝ)
      K ⊆ U ∧ ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, |cross p q r| / 2 ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_218508.main := by
  rintro ⟨c,hc,finite⟩ approxK
  refine ⟨c,hc,?_⟩
  intro A hA hv
  by_contra! free
  obtain ⟨K,hKA,hK,hvK⟩ := hA.exists_lt_isCompact hv
  obtain ⟨F,e,he,sub,avoid⟩ := approxK K hK
    (fun p hp q hq r hr => free p (hKA hp) q (hKA hq) r (hKA hr))
  obtain ⟨p,hp,q,hq,r,hr,one⟩ := finite F e he (hvK.trans_le (measure_mono sub))
  exact avoid p hp q hq r hr one

end OMA.R_mo_218508_R1
