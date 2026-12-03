import OMAStatements.S_mo_384758
import Mathlib

namespace MO384758

open OMA.S_mo_384758

theorem eval_aeval (v : Fin 2 → Polynomial ℂ) (y : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval y (MvPolynomial.aeval v f)
      = MvPolynomial.eval (fun i => Polynomial.eval y (v i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem origin_mem (c : ℂ) (S : Set (Fin 2 → ℂ)) (hS : ∀ y : ℂ, y ≠ 0 → ![c * y, y] ∈ S) :
    (0 : Fin 2 → ℂ) ∈ zcl S := by
  intro f hf
  have hroot : ∀ y : ℂ, y ≠ 0 → Polynomial.eval y
      (MvPolynomial.aeval (![Polynomial.C c * Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ) f)
      = 0 := by
    intro y hy
    rw [eval_aeval]
    have e : (fun i => Polynomial.eval y
        ((![Polynomial.C c * Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ) i)) = ![c * y, y] := by
      funext i
      fin_cases i <;> simp
    rw [e]
    exact hf _ (hS y hy)
  have hzero : MvPolynomial.aeval
      (![Polynomial.C c * Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ) f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro y hy
    exact hroot y hy
  have h0 := congrArg (Polynomial.eval 0) hzero
  rw [eval_aeval, Polynomial.eval_zero] at h0
  have e : (fun i => Polynomial.eval (0 : ℂ)
      ((![Polynomial.C c * Polynomial.X, Polynomial.X] : Fin 2 → Polynomial ℂ) i)) = 0 := by
    funext i
    fin_cases i <;> simp
  rw [e] at h0
  exact h0

end MO384758

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro heq
  have h0 : (0 : Fin 2 → ℂ) ∈ OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₁ \ OMA.S_mo_384758.Y)
      ∩ OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₂ \ OMA.S_mo_384758.Y) := by
    refine ⟨MO384758.origin_mem 0 _ ?_, MO384758.origin_mem 1 _ ?_⟩
    · intro y hy
      refine ⟨?_, ?_⟩
      · show (![0 * y, y] : Fin 2 → ℂ) 0 = 0
        simp
      · show ¬ ((![0 * y, y] : Fin 2 → ℂ) 1 = 0)
        simpa using hy
    · intro y hy
      refine ⟨?_, ?_⟩
      · show (![1 * y, y] : Fin 2 → ℂ) 0 = (![1 * y, y] : Fin 2 → ℂ) 1
        simp
      · show ¬ ((![1 * y, y] : Fin 2 → ℂ) 1 = 0)
        simpa using hy
  rw [heq] at h0
  have h1 := h0 1 (by
    rintro s ⟨⟨hs1, hs2⟩, hs3⟩
    exfalso
    apply hs3
    show s 1 = 0
    have e1 : s 0 = 0 := hs1
    have e2 : s 0 = s 1 := hs2
    rw [← e2, e1])
  simp at h1
