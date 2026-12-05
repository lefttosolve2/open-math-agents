import OMAStatements.S_mo_173520
open OMA.S_mo_173520
namespace OMAAux_S_mo_173520

theorem main_aux : ∀ a b : ℕ, Nat.Coprime a b → 1 < a → 1 < b →
    (¬ ∃ i j : ℕ, a * b - a - b = i * a + j * b) ∧
    (∀ k : ℕ, a * b - a - b < k → ∃ i j : ℕ, k = i * a + j * b)  := by
  intro a b h ha hb
  have H := frobeniusNumber_pair h ha hb
  have key : ∀ k : ℕ, k ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔ ∃ i j : ℕ, k = i * a + j * b := by
    intro k
    rw [AddSubmonoid.mem_closure_pair]
    simp only [smul_eq_mul, eq_comm]
  constructor
  · rw [← key]; exact H.1
  · intro k hk
    rw [← key]
    by_contra hc
    have := H.2 hc
    omega
end OMAAux_S_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by exact @OMAAux_S_mo_173520.main_aux
