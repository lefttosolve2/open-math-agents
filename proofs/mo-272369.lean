import OMAStatements.S_mo_272369
import Mathlib

namespace OMA.P272369

/-- Permutations of N points with -b <= pi(j) - j <= a. -/
def C (N a b : ℕ) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun π =>
    ∀ j : Fin N, -(b : ℤ) ≤ ((π j : ℕ) : ℤ) - ((j : ℕ) : ℤ) ∧
      ((π j : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≤ (a : ℤ)

theorem mem_inv (N a b : ℕ) (π : Equiv.Perm (Fin N)) (h : π ∈ C N a b) : π⁻¹ ∈ C N b a := by
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  intro j
  have h1 := h (π⁻¹ j)
  have h2 : π (π⁻¹ j) = j := by simp
  rw [h2] at h1
  omega

theorem card_swap (N a b : ℕ) : (C N a b).card = (C N b a).card := by
  exact Finset.card_bij' (fun π _ => π⁻¹) (fun π _ => π⁻¹)
    (fun π hπ => mem_inv N a b π hπ) (fun π hπ => mem_inv N b a π hπ)
    (fun π _ => inv_inv π) (fun π _ => inv_inv π)

theorem card_cast (N M a b : ℕ) (h : N = M) : (C N a b).card = (C M a b).card := by
  subst h
  rfl

end OMA.P272369

theorem OMA.solution : type_of% @OMA.S_mo_272369.main := by
  intro n k
  have e1 : (OMA.S_mo_272369.B n k).card = (OMA.P272369.C (n + k) n k).card := rfl
  have e2 : (OMA.S_mo_272369.B k n).card = (OMA.P272369.C (k + n) k n).card := rfl
  rw [e1, e2, OMA.P272369.card_swap, OMA.P272369.card_cast (n + k) (k + n) k n (Nat.add_comm n k)]
