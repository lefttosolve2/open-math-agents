import OMAStatements.S_mo_481398
import Mathlib
open OMA.S_mo_481398 PowerSeries
theorem OMA.solution : type_of% @OMA.S_mo_481398.main := by
  refine ⟨fun I hI => ?_, fun H => H.non_abelian ⟨fun x y => sub_eq_zero.2 (mul_comm x y)⟩⟩
  by_cases E : ∃ f ∈ I, coeff 1 f ≠ 0
  · obtain ⟨f, hf, h1⟩ := E
    obtain ⟨q, rfl⟩ := X_dvd_iff.2 (by simpa using hI.1 _ hf)
    have U : IsUnit q := by simpa [isUnit_iff_constantCoeff] using h1
    exact .inr (le_antisymm (fun r hr => Ideal.mem_span_singleton.2 (X_dvd_iff.2 (by simpa using hI.1 r hr))) ((Ideal.span_singleton_le_iff_mem I).2 (by simpa [mul_assoc, U.mul_val_inv] using I.mul_mem_right (↑U.unit⁻¹ : A) hf)))
  push Not at E
  have K (n) : ∀ f ∈ I, coeff n f = 0 := by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro f hf
    rcases n with _ | _ | n
    exacts [hI.1 f hf, E f hf, by
      obtain ⟨m, g, h, u, v, mem, eq⟩ := hI.2 f hf (n + 2)
      have Q := eq 1 (by omega) (n + 1) (by omega)
      rw [Finset.sum_eq_zero fun k _ => by rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero] <;> intro a ha <;> simp at ha <;> simp [ih a (by omega), mem k]] at Q
      simp [add_comm, add_left_comm] at Q; exact Q.resolve_left (by positivity)]
  exact .inl (eq_bot_iff.2 fun f hf => (Ideal.mem_bot).2 (ext fun n => by simp [K n f hf]))
