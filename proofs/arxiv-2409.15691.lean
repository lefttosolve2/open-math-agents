import OMAStatements.S_arxiv_2409_15691
import Mathlib

-- Counterexample: n = 2, μ = (1), α = (1, 2). Then m_{μ(0)} = α₁ + α₂ = 3, m_{μ(1)} = α₁α₂ = 2,
-- m_{μ(2)} = α₁²α₂ + α₁α₂² = 6, a₂ = 2, a₁ = 3, and the sum is 2·3 - 3·2 + 6 = 6 ≠ 0.
-- (The paper's proof drops the multiplicity of the part k in μ(k).)

namespace OMA.Proof_arxiv_2409_15691

open OMA.S_arxiv_2409_15691

theorem img0 : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))).image
    (fun σ : Equiv.Perm (Fin (1 + 1)) => (Fin.cons 0 ![1] : Fin (1 + 1) → ℕ) ∘ ⇑σ) = {![0, 1], ![1, 0]} := by
  decide

theorem img1 : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))).image
    (fun σ : Equiv.Perm (Fin (1 + 1)) => (Fin.cons 1 ![1] : Fin (1 + 1) → ℕ) ∘ ⇑σ) = {![1, 1]} := by decide

theorem img2 : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))).image
    (fun σ : Equiv.Perm (Fin (1 + 1)) => (Fin.cons (1 + 1) ![1] : Fin (1 + 1) → ℕ) ∘ ⇑σ) = {![2, 1], ![1, 2]} := by decide

end OMA.Proof_arxiv_2409_15691

open OMA.Proof_arxiv_2409_15691 OMA.S_arxiv_2409_15691 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro h
  have := h 1 ![1] (fun a b _ => by fin_cases a; fin_cases b; exact le_rfl) ![1, 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m, img0, img1, img2] at this
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_singleton] at this
  simp [MvPolynomial.esymm, Finset.powersetCard_one, Fin.prod_univ_two, Fin.sum_univ_two,
    Finset.sum_map] at this
  have hp : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  simp [hp, Fin.prod_univ_two] at this
  norm_num at this
