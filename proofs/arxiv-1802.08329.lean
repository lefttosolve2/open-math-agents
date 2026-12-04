import OMAStatements.S_arxiv_1802_08329
import Mathlib

open OMA.S_arxiv_1802_08329


lemma minors_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) R) : minors k (A.map f) = f '' minors k A := by
  ext x
  constructor
  · rintro ⟨r, c, rfl⟩
    exact ⟨(A.submatrix r c).det, ⟨r, c, rfl⟩, by rw [RingHom.map_det]; rfl⟩
  · rintro ⟨y, ⟨r, c, rfl⟩, rfl⟩
    exact ⟨r, c, by rw [RingHom.map_det]; rfl⟩

theorem X_main : ∀ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (i : ℕ) (A : Matrix (Fin m) (Fin n) R),
    fitting i (A.map (Ideal.Quotient.mk I)) =
      (fitting i A).map (Ideal.Quotient.mk I) := by
  intro R _ I m n i A
  unfold fitting
  split_ifs with h
  · rw [Ideal.map_top]
  · rw [Ideal.map_span, minors_map]


theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := X_main
