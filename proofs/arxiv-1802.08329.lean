import OMAStatements.S_arxiv_1802_08329

-- Proposition 4.6(1) of X. Zhang, "Selmer groups of symmetric powers of ordinary
-- modular Galois representations" (Amer. J. Math. 143 (2021)): the Fitting ideal of a
-- presentation matrix commutes with reduction modulo an ideal, since reduction is a ring
-- homomorphism and determinants are natural in the coefficient ring.

open OMA.S_arxiv_1802_08329

private lemma submatrix_map {R S : Type*} [CommRing R] [CommRing S] {m n k : ℕ}
    (f : R →+* S) (A : Matrix (Fin m) (Fin n) R)
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n) :
    (A.map ⇑f).submatrix rows cols = (A.submatrix rows cols).map ⇑f := by
  ext i j
  simp [Matrix.map_apply, Matrix.submatrix_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  unfold fitting
  by_cases h : m ≤ i ∨ n < m
  · rw [if_pos h, if_pos h, Ideal.map_top]
  · rw [if_neg h, if_neg h, Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rows, cols, hx⟩
      refine ⟨(A.submatrix rows cols).det, ⟨rows, cols, rfl⟩, ?_⟩
      rw [← hx, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map]
    · rintro ⟨y, ⟨rows, cols, rfl⟩, rfl⟩
      refine ⟨rows, cols, ?_⟩
      rw [RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map]
