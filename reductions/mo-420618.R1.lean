import OMAStatements.S_mo_420618

-- Reduction mo-420618.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_420618_R1

open OMA.S_mo_420618

def H1 : Prop := (gauge 0=0 ∧ (∀ x y : E, gauge (x+y) ≤ gauge x+gauge y) ∧
      (∀ (r : ℝ) (x : E), gauge (r • x)=ENNReal.ofReal |r| * gauge x))

def H2 : Prop := LowerSemicontinuous gauge

def H3 : Prop := Dense {x : E | gauge x < ⊤}

def H4 : Prop := IsCompact unitBall ∧ Convex ℝ unitBall ∧ Balanced ℝ unitBall ∧ (∀ n, IsClosed (line n : Set E) ∧
      (Submodule.span ℝ ((line n : Set E) ∩ unitBall)).topologicalClosure=line n) ∧ IsCompact limitSet ∧ limitSet ⊆ unitBall ∧ Tendsto (fun n => hausdorffDist ((line n : Set E) ∩ unitBall) limitSet) atTop (𝓝 0) ∧ axis 0 ∈ unitBall ∩ ((Submodule.span ℝ limitSet).topologicalClosure : Set E) ∧ axis 0 ∉ limitSet

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_420618.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_420618_R1
