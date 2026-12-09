import ProfileCertificate
open Set OMA.S_oeis_a290653
namespace TriLower.PartitionProfile

/-- There are only finitely many normalized signed width vectors for a fixed number of tiles. -/
theorem finite_width_vectors (n : ℕ) : (range (p (n:=n))).Finite := by
  classical
  let decode (tag : Fin 3 → Fin n → Option (Fin n)) : Fin n → ℝ :=
    if h : ∃ P : PartitionProfile n, P.tag=tag then h.choose.p else 0
  apply (finite_range decode).subset
  rintro _ ⟨P,rfl⟩
  refine ⟨P.tag,?_⟩
  have ex : ∃ Q : PartitionProfile n, Q.tag=P.tag := ⟨P,rfl⟩
  simpa only [decode,dif_pos ex] using widths_unique ex.choose P ex.choose_spec

end TriLower.PartitionProfile
