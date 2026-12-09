import OMAStatements.S_arxiv_2402_00158
import Mathlib

open MvPolynomial OMA.S_arxiv_2402_00158

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  have h : (C (1/2:ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Ieven, Ideal.span, Submodule.mem_span_triple, smul_eq_mul, φ₁, φ₂, φ₃]
    exact ⟨⟨2*x^m*y^(m+2) - x^(2*m+2), y^2, 0, by ring⟩, C (1/2) * 2 * x^(m+1) * y^(m+1), C (1/2) * (x*y), -C (1/2), by
      linear_combination (x * y ^ (2 * (m+2) + 1)) * h⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Iodd, Ideal.span, Submodule.mem_span_triple, smul_eq_mul, φ₁, φ₂, φ₃]
    exact ⟨⟨x^(2*m), -y^2, 0, by ring⟩, C (1/2) * 2 * x^m * y^m, -(C (1/2) * (x*y)), C (1/2), by
      linear_combination (x * y ^ (2 * (m+1) + 1)) * h⟩
  · rw [show standardMonomials n = ↑(Finset.range 1 ×ˢ Finset.range (2*n+2) ∪ Finset.Ico 1 2 ×ˢ Finset.range (2*n+1) ∪
        Finset.Ico 2 (2*n) ×ˢ Finset.range 2) by ext ⟨a, b⟩; simp [standardMonomials]; omega,
      Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint] <;>
    simp [Finset.disjoint_left] <;> omega
