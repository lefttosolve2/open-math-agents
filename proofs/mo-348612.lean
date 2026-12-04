import OMAStatements.S_mo_348612
import Mathlib.Tactic

namespace OMA.X_mo_348612

open OMA.S_mo_348612

abbrev P := Equiv.Perm (Fin 3)

theorem ne_1_s : (1 : P) ≠ (σ : P) := by decide
theorem ne_1_ss : (1 : P) ≠ (σ * σ : P) := by decide
theorem ne_1_a : (1 : P) ≠ (Equiv.swap (0 : Fin 3) 1 : P) := by decide
theorem ne_1_b : (1 : P) ≠ (Equiv.swap (1 : Fin 3) 2 : P) := by decide
theorem ne_1_c : (1 : P) ≠ (Equiv.swap (2 : Fin 3) 0 : P) := by decide
theorem ne_s_1 : (σ : P) ≠ (1 : P) := by decide
theorem ne_s_ss : (σ : P) ≠ (σ * σ : P) := by decide
theorem ne_s_a : (σ : P) ≠ (Equiv.swap (0 : Fin 3) 1 : P) := by decide
theorem ne_s_b : (σ : P) ≠ (Equiv.swap (1 : Fin 3) 2 : P) := by decide
theorem ne_s_c : (σ : P) ≠ (Equiv.swap (2 : Fin 3) 0 : P) := by decide
theorem ne_ss_1 : (σ * σ : P) ≠ (1 : P) := by decide
theorem ne_ss_s : (σ * σ : P) ≠ (σ : P) := by decide
theorem ne_ss_a : (σ * σ : P) ≠ (Equiv.swap (0 : Fin 3) 1 : P) := by decide
theorem ne_ss_b : (σ * σ : P) ≠ (Equiv.swap (1 : Fin 3) 2 : P) := by decide
theorem ne_ss_c : (σ * σ : P) ≠ (Equiv.swap (2 : Fin 3) 0 : P) := by decide
theorem ne_a_1 : (Equiv.swap (0 : Fin 3) 1 : P) ≠ (1 : P) := by decide
theorem ne_a_s : (Equiv.swap (0 : Fin 3) 1 : P) ≠ (σ : P) := by decide
theorem ne_a_ss : (Equiv.swap (0 : Fin 3) 1 : P) ≠ (σ * σ : P) := by decide
theorem ne_a_b : (Equiv.swap (0 : Fin 3) 1 : P) ≠ (Equiv.swap (1 : Fin 3) 2 : P) := by decide
theorem ne_a_c : (Equiv.swap (0 : Fin 3) 1 : P) ≠ (Equiv.swap (2 : Fin 3) 0 : P) := by decide
theorem ne_b_1 : (Equiv.swap (1 : Fin 3) 2 : P) ≠ (1 : P) := by decide
theorem ne_b_s : (Equiv.swap (1 : Fin 3) 2 : P) ≠ (σ : P) := by decide
theorem ne_b_ss : (Equiv.swap (1 : Fin 3) 2 : P) ≠ (σ * σ : P) := by decide
theorem ne_b_a : (Equiv.swap (1 : Fin 3) 2 : P) ≠ (Equiv.swap (0 : Fin 3) 1 : P) := by decide
theorem ne_b_c : (Equiv.swap (1 : Fin 3) 2 : P) ≠ (Equiv.swap (2 : Fin 3) 0 : P) := by decide
theorem ne_c_1 : (Equiv.swap (2 : Fin 3) 0 : P) ≠ (1 : P) := by decide
theorem ne_c_s : (Equiv.swap (2 : Fin 3) 0 : P) ≠ (σ : P) := by decide
theorem ne_c_ss : (Equiv.swap (2 : Fin 3) 0 : P) ≠ (σ * σ : P) := by decide
theorem ne_c_a : (Equiv.swap (2 : Fin 3) 0 : P) ≠ (Equiv.swap (0 : Fin 3) 1 : P) := by decide
theorem ne_c_b : (Equiv.swap (2 : Fin 3) 0 : P) ≠ (Equiv.swap (1 : Fin 3) 2 : P) := by decide

theorem hall (g : P) : g = 1 ∨ g = σ ∨ g = σ * σ ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨
    g = Equiv.swap 2 0 := by
  revert g; decide

theorem conj1 : σ * Equiv.swap (0 : Fin 3) 1 * σ⁻¹ = Equiv.swap 1 2 := by decide
theorem conj2 : σ * Equiv.swap (1 : Fin 3) 2 * σ⁻¹ = Equiv.swap 2 0 := by decide
theorem comm1 : σ * Equiv.swap (0 : Fin 3) 1 = Equiv.swap 1 2 * σ := by decide
theorem comm2 : σ * Equiv.swap (1 : Fin 3) 2 = Equiv.swap 2 0 * σ := by decide
theorem comm3 : σ * Equiv.swap (2 : Fin 3) 0 = Equiv.swap 0 1 * σ := by decide

/-- The commutant of e σ as a submodule. -/
noncomputable def Comm : Submodule ℂ (MonoidAlgebra ℂ P) where
  carrier := {f | e σ * f = f * e σ}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at *
    rw [mul_add, add_mul, hx, hy]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    rw [mul_smul_comm, smul_mul_assoc, hx]

theorem t_comm : e σ * t = t * e σ := by
  simp only [t, e, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one]
  rw [comm1, comm2, comm3]
  abel

end OMA.X_mo_348612

open OMA.S_mo_348612 OMA.X_mo_348612 in
theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  constructor
  · intro f
    constructor
    · intro hc
      have key : ∀ h : P, f.coeff (σ⁻¹ * h) = f.coeff (h * σ⁻¹) := by
        intro h
        have := congrArg (fun x => x.coeff h) hc
        simpa [e] using this
      have k1 : f.coeff (Equiv.swap 0 1) = f.coeff (Equiv.swap 1 2) := by
        have := key (σ * Equiv.swap 0 1)
        rwa [inv_mul_cancel_left, conj1] at this
      have k2 : f.coeff (Equiv.swap 1 2) = f.coeff (Equiv.swap 2 0) := by
        have := key (σ * Equiv.swap 1 2)
        rwa [inv_mul_cancel_left, conj2] at this
      have hf : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ) +
          f.coeff (Equiv.swap 0 1) • t := by
        ext g
        rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [t, e, Finsupp.single_apply, ne_1_s, ne_1_ss, ne_1_a, ne_1_b, ne_1_c, ne_s_1, ne_s_ss, ne_s_a, ne_s_b, ne_s_c, ne_ss_1, ne_ss_s, ne_ss_a, ne_ss_b, ne_ss_c, ne_a_1, ne_a_s, ne_a_ss, ne_a_b, ne_a_c, ne_b_1, ne_b_s, ne_b_ss, ne_b_a, ne_b_c, ne_c_1, ne_c_s, ne_c_ss, ne_c_a, ne_c_b] <;>
          simp only [k1, k2]
      rw [hf]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
    · intro hf
      have : Submodule.span ℂ {e 1, e σ, e (σ * σ), t} ≤ Comm := by
        rw [Submodule.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        show e σ * x = x * e σ
        rcases hx with rfl | rfl | rfl | rfl
        · simp [e, MonoidAlgebra.single_mul_single]
        · rfl
        · simp only [e, MonoidAlgebra.single_mul_single, mul_one, ← mul_assoc]
        · exact t_comm
      exact this hf
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := fun g : P => congrArg (fun x => x.coeff g) hc
    have h1 := h 1
    have h2 := h σ
    have h3 := h (σ * σ)
    have h4 := h (Equiv.swap 0 1)
    simp [Fin.sum_univ_four, t, e, Finsupp.single_apply, ne_1_s, ne_1_ss, ne_1_a, ne_1_b, ne_1_c, ne_s_1, ne_s_ss, ne_s_a, ne_s_b, ne_s_c, ne_ss_1, ne_ss_s, ne_ss_a, ne_ss_b, ne_ss_c, ne_a_1, ne_a_s, ne_a_ss, ne_a_b, ne_a_c, ne_b_1, ne_b_s, ne_b_ss, ne_b_a, ne_b_c, ne_c_1, ne_c_s, ne_c_ss, ne_c_a, ne_c_b] at h1 h2 h3 h4
    intro i
    fin_cases i <;> simp [h1, h2, h3, h4]
