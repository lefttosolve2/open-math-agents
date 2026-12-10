import OMAStatements.S_mo_192276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_192276.main := by
  intro G _ ρ hinj htr g hg
  have hρg : ρ g ≠ 1 := fun h => hg (hinj (by rw [h, map_one]))
  obtain ⟨a, ha⟩ : ∃ a, ρ g a ≠ a := by
    by_contra hc
    push Not at hc
    exact hρg (Equiv.ext hc)
  have hc : ∀ n : ℕ, ∃ h : G, ρ h a = 0 ∧ ρ h (ρ g a) = (n:ℤ) + 1 := fun n =>
    htr a (ρ g a) 0 ((n:ℤ)+1) ha.symm (by omega)
  choose h hh using hc
  let f : ℕ → G := fun n => h n * g * (h n)⁻¹
  have hf0 : ∀ n, ρ (f n) 0 = (n:ℤ) + 1 := by
    intro n
    have e1 : (ρ (h n))⁻¹ 0 = a := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hh n).1.symm
    simp only [f, map_mul, map_inv, Equiv.Perm.mul_apply, e1, (hh n).2]
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ (fun n => ⟨h n, rfl⟩)
  intro m n hmn
  have := hf0 m
  rw [hmn, hf0 n] at this
  omega
