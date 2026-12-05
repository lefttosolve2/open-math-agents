import OMAStatements.S_arxiv_1802_08329
import Mathlib

theorem OMA.minors_map_aux_1802_08329 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    OMA.S_arxiv_1802_08329.minors k (A.map f) = f '' OMA.S_arxiv_1802_08329.minors k A := by
  ext x
  constructor
  · rintro ⟨rows, cols, rfl⟩
    refine ⟨(A.submatrix rows cols).det, ⟨rows, cols, rfl⟩, ?_⟩
    rw [RingHom.map_det]
    rfl
  · rintro ⟨y, ⟨rows, cols, rfl⟩, rfl⟩
    refine ⟨rows, cols, ?_⟩
    rw [RingHom.map_det]
    rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  unfold OMA.S_arxiv_1802_08329.fitting
  split_ifs with h
  · exact (Ideal.map_top _).symm
  · rw [Ideal.map_span, OMA.minors_map_aux_1802_08329]
