import OMAStatements.S_mo_452110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  intro K _ _ m n
  classical
  -- generic matrix of variables
  let G : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K) :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  -- minor polynomials
  let P : (k : ℕ) → (Fin k ↪ Fin m) × (Fin k ↪ Fin n) → MvPolynomial (Fin m × Fin n) K :=
    fun k p => (G.submatrix p.1 p.2).det
  have heval : ∀ (x : Fin m × Fin n → K) (k : ℕ) (p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n)),
      MvPolynomial.eval x (P k p)
        = ((Matrix.of fun i j => x (i, j) : Matrix (Fin m) (Fin n) K).submatrix p.1 p.2).det := by
    intro x k p
    simp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [G]
  have hP : ∀ k p, P k p ≠ 0 := by
    intro k p h
    have h1 := heval (fun q => if ∃ t, p.1 t = q.1 ∧ p.2 t = q.2 then 1 else 0) k p
    rw [h, map_zero] at h1
    have h2 : ((Matrix.of fun i j => (if ∃ t, p.1 t = i ∧ p.2 t = j then (1 : K) else 0) :
        Matrix (Fin m) (Fin n) K).submatrix p.1 p.2) = 1 := by
      ext s t
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases hst : s = t
      · subst hst
        rw [if_pos rfl, if_pos]
        exact ⟨s, rfl, rfl⟩
      · rw [if_neg hst, if_neg]
        rintro ⟨u, hu1, hu2⟩
        exact hst ((p.1.injective hu1).symm.trans (p.2.injective hu2))
    rw [h2, Matrix.det_one] at h1
    exact zero_ne_one h1
  let Q : MvPolynomial (Fin m × Fin n) K :=
    ∏ k ∈ Finset.range (m + 1), ∏ p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n), P k p
  have hQ : Q ≠ 0 := by
    simp only [Q]
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [Finset.prod_ne_zero_iff]
    intro p _
    exact hP k p
  have hex : ∃ x, MvPolynomial.eval x Q ≠ 0 := by
    by_contra hne
    push_neg at hne
    apply hQ
    apply MvPolynomial.funext
    intro x
    rw [hne x, map_zero]
  obtain ⟨x, hx⟩ := hex
  refine ⟨Matrix.of fun i j => x (i, j), ?_⟩
  intro k rows cols
  have hk : k ≤ m := by simpa using Fintype.card_le_of_embedding rows
  simp only [Q, map_prod] at hx
  rw [Finset.prod_ne_zero_iff] at hx
  have h3 := hx k (Finset.mem_range.mpr (by omega))
  rw [Finset.prod_ne_zero_iff] at h3
  have h4 := h3 (rows, cols) (Finset.mem_univ _)
  rw [heval] at h4
  exact h4
