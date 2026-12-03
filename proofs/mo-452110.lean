import OMAStatements.S_mo_452110
import Mathlib

/-!
Generic argument: every minor of the generic matrix (X (i, j)) is a non-zero polynomial
(it evaluates to det 1 = 1 at a suitable 0/1 point). The product of the finitely many minors
is non-zero, so over an infinite field it does not vanish at some point x; take A i j = x (i, j).
-/

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  intro K _ _ m n
  classical
  let P : (k : ℕ) → (Fin k ↪ Fin m) → (Fin k ↪ Fin n) → MvPolynomial (Fin m × Fin n) K :=
    fun k r c => (Matrix.of fun a b =>
      (MvPolynomial.X (r a, c b) : MvPolynomial (Fin m × Fin n) K)).det
  have hev : ∀ (x : Fin m × Fin n → K) (k : ℕ) (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n),
      MvPolynomial.eval x (P k r c) = ((Matrix.of fun i j => x (i, j)).submatrix r c).det := by
    intro x k r c
    simp only [P, RingHom.map_det]
    congr 1
    ext a b
    simp [RingHom.mapMatrix_apply]
  have hP : ∀ (k : ℕ) (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), P k r c ≠ 0 := by
    intro k r c h
    have h0 := congrArg (MvPolynomial.eval (fun p : Fin m × Fin n =>
      if ∃ a, p.1 = r a ∧ p.2 = c a then (1 : K) else 0)) h
    rw [hev, map_zero] at h0
    have h1 : ((Matrix.of fun i j => (fun p : Fin m × Fin n =>
        if ∃ a, p.1 = r a ∧ p.2 = c a then (1 : K) else 0) (i, j)).submatrix r c) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
        intro h2
        exact hab h2.symm
    rw [h1, Matrix.det_one] at h0
    exact one_ne_zero h0
  have hQ : (∏ k ∈ Finset.range (m + 1), ∏ r : Fin k ↪ Fin m, ∏ c : Fin k ↪ Fin n, P k r c) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Finset.prod_ne_zero_iff.mpr fun r _ =>
      Finset.prod_ne_zero_iff.mpr fun c _ => hP k r c
  obtain ⟨x, hx⟩ : ∃ x : Fin m × Fin n → K, MvPolynomial.eval x
      (∏ k ∈ Finset.range (m + 1), ∏ r : Fin k ↪ Fin m, ∏ c : Fin k ↪ Fin n, P k r c) ≠ 0 := by
    by_contra hcon
    apply hQ
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    by_contra h
    exact hcon ⟨x, h⟩
  refine ⟨Matrix.of fun i j => x (i, j), fun k r c => ?_⟩
  rw [← hev]
  have hk : k ∈ Finset.range (m + 1) := by
    have := Fintype.card_le_of_embedding r
    simp only [Fintype.card_fin] at this
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le this)
  rw [map_prod] at hx
  have h1 := Finset.prod_ne_zero_iff.mp hx k hk
  rw [map_prod] at h1
  have h2 := Finset.prod_ne_zero_iff.mp h1 r (Finset.mem_univ _)
  rw [map_prod] at h2
  exact Finset.prod_ne_zero_iff.mp h2 c (Finset.mem_univ _)
