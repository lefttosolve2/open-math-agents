import OMAStatements.S_mo_420637
import Mathlib

/-!
# Proof of mo-420637

Proves that `0` and the family `v t = !![1, t; 0, 0]` lie in the Zariski closure
of `orbit 1 = GL₂(ℂ)` by restricting any vanishing polynomial to `1/k`-lines in
`GL₂(ℂ)` (infinite root set forces the univariate polynomial to vanish at `0`),
and extracts `s = t` from the `(0, 0)` and `(0, 1)` entries of `(g : Mat) * v s = v t`.
-/

open OMA.S_mo_420637

private lemma eval_line_eq (M₀ M₁ : Mat) (f : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    let p : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C (fun ij : Fin 2 × Fin 2 => Polynomial.C (M₀ ij.1 ij.2) +
        Polynomial.X * Polynomial.C (M₁ ij.1 ij.2)) f
    ∀ r : ℂ, p.eval r =
      MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => M₀ ij.1 ij.2 + r * M₁ ij.1 ij.2) f := by
  intro p r
  dsimp [p]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval_add, Polynomial.eval_add, hp, hq]
  | mul_X p ij hp =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_mul,
        MvPolynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, hp]

private lemma mem_closure_of_line (M₀ M₁ : Mat)
    (hGL : ∀ k : ℕ, 1 ≤ k → M₀ + ((1 / (k : ℂ)) • M₁) ∈ orbit 1) :
    M₀ ∈ zariskiClosure (orbit 1) := by
  intro f hf
  let p : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C (fun ij : Fin 2 × Fin 2 => Polynomial.C (M₀ ij.1 ij.2) +
      Polynomial.X * Polynomial.C (M₁ ij.1 ij.2)) f
  have hroots : Set.Infinite {r : ℂ | p.IsRoot r} := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) ?_ ?_
    · intro a b hab
      have h1 : ((a : ℂ) + 1) = ((b : ℂ) + 1) := by
        have ha : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
        have hb : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
        field_simp at hab
        exact hab.symm
      have h2 : ((a + 1 : ℕ) : ℂ) = ((b + 1 : ℕ) : ℂ) := by push_cast; exact h1
      have := Nat.cast_injective (R := ℂ) h2
      omega
    · intro k
      change p.IsRoot _
      rw [Polynomial.IsRoot.def, eval_line_eq]
      have hk := hGL (k + 1) (by omega)
      have hval := hf _ hk
      simpa [Nat.cast_add, Nat.cast_one] using hval
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hroots
  have h0 := congrArg (fun q : Polynomial ℂ => q.eval 0) hp0
  rw [eval_line_eq, Polynomial.eval_zero] at h0
  simpa using h0

theorem OMA.solution : type_of% @OMA.S_mo_420637.main := by
  constructor
  · refine mem_closure_of_line 0 1 fun k hk => ?_
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let g : GL (Fin 2) ℂ :=
      ⟨(1 / (k : ℂ)) • 1, (k : ℂ) • 1,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hk_ne],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hk_ne]⟩
    exact ⟨g, by simp [g]⟩
  · refine ⟨fun t => !![1, t; 0, 0], fun t => ?_, ?_⟩
    · refine mem_closure_of_line !![1, t; 0, 0] !![0, 0; 1, t + 1] fun k hk => ?_
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let M : Mat := !![1, t; 0, 0] + (1 / (k : ℂ)) • !![0, 0; 1, t + 1]
      let Minv : Mat := !![t + 1, -(k : ℂ) * t; -1, (k : ℂ)]
      have h1 : M * Minv = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
      have h2 : Minv * M = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
      exact ⟨⟨M, Minv, h1, h2⟩, by simp [M]⟩
    · rintro s t ⟨g, hg⟩
      dsimp only at hg
      have h00 := congrArg (fun M : Mat => M 0 0) hg
      have h01 := congrArg (fun M : Mat => M 0 1) hg
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
      rw [h00, one_mul] at h01
      exact h01
