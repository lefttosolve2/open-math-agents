import OMAReductions.R_Erdos86_erdos_86_R2_H1_R1

-- Reduction Erdos86.erdos_86.R2.H1.R1.H1.R1 of step Erdos86.erdos_86.R2.H1.R1.H1
-- Credit: @para1lel

open Filter SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1

/-- A dense, nearly regular counterexample has a high-scoring square-free face in every dimension. -/
def H1 : Prop := ∀ (k n : ℕ) (ε : ℝ), 2 ≤ k → k ≤ n →
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n → ¬cycleGraph 4 ⊑ H →
    (1/2 + ε) * n * (2:ℝ)^(n-1) ≤ H.edgeSet.ncard →
    (∑ v : Fin n → Bool, ((H.degree v:ℝ)-2*H.edgeSet.ncard/(2:ℝ)^n)^2) <
      (ε/2)*n^2*(2:ℝ)^n →
    ∃ G : SimpleGraph (Fin k → Bool), G ≤ hypercube k ∧ ¬cycleGraph 4 ⊑ G ∧
      let r (v : Fin k → Bool) := (G.degree v:ℝ)/k
      let p := (∑ v, r v)/(2:ℝ)^k
      1/2+ε/2 < (∑ v, (r v-(r v-p)^2+r v*(1-r v)/(k-1)))/(2:ℝ)^k

/-- For each margin, certify the corrected score on one finite cube. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 13/100 → ∃ k : ℕ, 2 ≤ k ∧
    ∀ G : SimpleGraph (Fin k → Bool), G ≤ hypercube k → ¬cycleGraph 4 ⊑ G →
      let r (v : Fin k → Bool) := (G.degree v:ℝ)/k
      let p := (∑ v, r v)/(2:ℝ)^k
      (∑ v, (r v-(r v-p)^2+r v*(1-r v)/(k-1)))/(2:ℝ)^k ≤ 1/2+ε/2

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R2_H1_R1.H1 := by
  intro transfer certificate ε hε hε'
  obtain ⟨k,hk,bound⟩ := certificate ε hε hε'
  filter_upwards [eventually_ge_atTop k] with n hn
  intro H hH _ _ hd _ hV
  by_contra hfree
  obtain ⟨G,hG,hfreeG,hscore⟩ := transfer k n ε hk hn H hH hfree hd hV
  exact (not_lt_of_ge (bound G hG hfreeG)) hscore

end OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1
