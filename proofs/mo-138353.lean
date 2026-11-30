import OMAStatements.S_mo_138353
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Algebra.Algebra.Bilinear

-- Problem: products of length at most D^2 span the generated matrix algebra (MathOverflow 138353)
-- Upstream: statements/mo-138353.lean (declaration OMA.S_mo_138353.main)
-- Once A_N = A_{N+1} the chain stays constant; dimensions bound the first such N by D^2.

namespace OMA.P138353

open OMA.S_mo_138353

variable {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ)

theorem mono {N N' : ℕ} (h : N ≤ N') : span_upto M N ≤ span_upto M N' := by
  apply Submodule.span_mono
  rintro _ ⟨l, h1, h2, rfl⟩
  exact ⟨l, h1, h2.trans h, rfl⟩

theorem word_mem (l : List (Fin n)) (h1 : 1 ≤ l.length) {N : ℕ} (h2 : l.length ≤ N) :
    (l.map M).prod ∈ span_upto M N :=
  Submodule.subset_span ⟨l, h1, h2, rfl⟩

theorem mul_mem (g : Fin n) (N : ℕ) :
    ∀ x ∈ span_upto M N, M g * x ∈ span_upto M (N + 1) := by
  have : span_upto M N ≤ (span_upto M (N + 1)).comap (LinearMap.mulLeft ℂ (M g)) := by
    rw [span_upto, Submodule.span_le]
    rintro _ ⟨l, h1, h2, rfl⟩
    show M g * (l.map M).prod ∈ span_upto M (N + 1)
    have := word_mem M (g :: l) (by simp) (N := N + 1) (by simp; omega)
    simpa using this
  intro x hx
  exact this hx

theorem stable (N : ℕ) (h : span_upto M (N + 1) ≤ span_upto M N) :
    ∀ m, span_upto M (N + 1 + m) ≤ span_upto M N := by
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [span_upto, Submodule.span_le]
    rintro _ ⟨l, h1, h2, rfl⟩
    by_cases hl : l.length ≤ N + 1 + m
    · exact ih (word_mem M l h1 hl)
    · cases l with
      | nil => simp at h1
      | cons g w =>
        simp only [List.length_cons] at hl h2
        have hw : (w.map M).prod ∈ span_upto M N :=
          ih (word_mem M w (by omega) (by omega))
        have := h (mul_mem M g N _ hw)
        simpa using this

theorem exists_stop (f : ℕ → Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) (hf : Monotone f) :
    ∃ k ≤ D ^ 2, f (k + 1) ≤ f k := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ k ≤ D ^ 2, f k < f (k + 1) := fun k hk =>
    lt_of_le_of_ne (hf (Nat.le_succ k)) (fun e => hcon k hk (le_of_eq e.symm))
  have key : ∀ k ≤ D ^ 2 + 1, k ≤ Module.finrank ℂ (f k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have := Submodule.finrank_lt_finrank_of_lt (hlt k (by omega))
      have := ih (by omega)
      omega
  have h1 := key (D ^ 2 + 1) le_rfl
  have h2 := Submodule.finrank_le (f (D ^ 2 + 1))
  rw [Module.finrank_matrix] at h2
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h2
  have e : D ^ 2 = D * D := sq D
  omega

end OMA.P138353

open OMA.P138353 OMA.S_mo_138353 in
theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  obtain ⟨k, hk, hstop⟩ := exists_stop (span_upto M) (fun a b h => mono M h)
  have hs := stable M k hstop l.length
  exact mono M hk (hs (word_mem M l hl (by omega)))
