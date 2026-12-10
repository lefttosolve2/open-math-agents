import OMAStatements.S_mo_192276
import Mathlib

/-!
Since ρ is faithful, ρ g moves some point a to b ≠ a. By 2-transitivity, for each n pick h_n with
h_n a = 0 and h_n b = n + 1. The conjugates h_n g h_n⁻¹ send 0 to n + 1, so they are pairwise
distinct, and the conjugacy class of g is infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_192276.main := by
  intro G _ ρ hinj htrans g hg
  have hρg : ρ g ≠ 1 := by
    intro h
    apply hg
    apply hinj
    rw [h, map_one]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, ρ g a ≠ a := by
    by_contra hc
    apply hρg
    ext x
    by_contra hx
    exact hc ⟨x, hx⟩
  have hex : ∀ n : ℕ, ∃ h : G, ρ h a = 0 ∧ ρ h (ρ g a) = (n : ℤ) + 1 := by
    intro n
    exact htrans a (ρ g a) 0 ((n : ℤ) + 1) (Ne.symm ha) (by omega)
  choose hfun h0 h1 using hex
  have key : ∀ n : ℕ, ρ (hfun n * g * (hfun n)⁻¹) 0 = (n : ℤ) + 1 := by
    intro n
    have hinv : (ρ (hfun n))⁻¹ 0 = a := by
      rw [Equiv.Perm.inv_eq_iff_eq, h0 n]
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, h1 n]
  have hi : Function.Injective (fun n : ℕ => hfun n * g * (hfun n)⁻¹) := by
    intro n m hnm
    have hk := key n
    rw [show hfun n * g * (hfun n)⁻¹ = hfun m * g * (hfun m)⁻¹ from hnm, key m] at hk
    omega
  exact Set.infinite_of_injective_forall_mem hi (fun n => ⟨hfun n, rfl⟩)
