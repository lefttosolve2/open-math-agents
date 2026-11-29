import OMAStatements.S_mo_340012

namespace OMA.X_mo_340012

open OMA.S_mo_340012

theorem fwd {L : Type*} [Field L] (r a0 a1 b0 b1 u0 u1 v0 v1 : L)
    (h2 : (2 : L) ≠ 0) (hr0 : r ≠ 0)
    (h0 : Eset (aE a0 a1 r) (bE b0 b1 r) (u0 + r * u1) (v0 + r * v1))
    (h1 : Eset (aE1 a0 a1 r) (bE1 b0 b1 r) (u0 - r * u1) (v0 - r * v1)) :
    Wset (r ^ 2) a0 a1 b0 b1 u0 u1 v0 v1 := by
  unfold Eset aE bE aE1 bE1 at *
  unfold Wset
  have k1 : (2 : L) * (v0 ^ 2 + r ^ 2 * v1 ^ 2 -
      (u0 ^ 3 + 3 * r ^ 2 * u0 * u1 ^ 2 + a0 * u0 + a1 * r ^ 2 * u1 + b0)) = 0 := by
    linear_combination h0 + h1
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp k1 with h | h
    · exact absurd h h2
    · linear_combination h
  have key : (2 * r) * (2 * v0 * v1 - (r ^ 2 * u1 ^ 3 + 3 * u0 ^ 2 * u1 + a0 * u1 + a1 * u0 + b1)) = 0 := by
    linear_combination h0 - h1
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h (mul_ne_zero h2 hr0)
  · linear_combination h

theorem bwd {L : Type*} [Field L] (r a0 a1 b0 b1 u0 u1 v0 v1 : L)
    (h : Wset (r ^ 2) a0 a1 b0 b1 u0 u1 v0 v1) :
    Eset (aE a0 a1 r) (bE b0 b1 r) (u0 + r * u1) (v0 + r * v1) ∧
      Eset (aE1 a0 a1 r) (bE1 b0 b1 r) (u0 - r * u1) (v0 - r * v1) := by
  unfold Eset aE bE aE1 bE1
  unfold Wset at h
  exact ⟨by linear_combination h.1 + r * h.2, by linear_combination h.1 - r * h.2⟩

end OMA.X_mo_340012

open OMA.S_mo_340012 OMA.X_mo_340012 in
theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  intro L _ γ r a0 a1 b0 b1 h2 hr hr0
  subst hr
  have h2r : (2 : L) * r ≠ 0 := mul_ne_zero h2 hr0
  refine ⟨fun x0 y0 x1 y1 h0 h1 => ?_, fun u0 u1 v0 v1 hW => ?_⟩
  · have ex0 : (x0 + x1) / 2 + r * ((x0 - x1) / (2 * r)) = x0 := by field_simp; ring
    have ex1 : (x0 + x1) / 2 - r * ((x0 - x1) / (2 * r)) = x1 := by field_simp; ring
    have ey0 : (y0 + y1) / 2 + r * ((y0 - y1) / (2 * r)) = y0 := by field_simp; ring
    have ey1 : (y0 + y1) / 2 - r * ((y0 - y1) / (2 * r)) = y1 := by field_simp; ring
    refine ⟨fwd r a0 a1 b0 b1 _ _ _ _ h2 hr0 (by rw [ex0, ey0]; exact h0) (by rw [ex1, ey1]; exact h1),
      ex0, ex1, ey0, ey1⟩
  · obtain ⟨e0, e1⟩ := bwd r a0 a1 b0 b1 u0 u1 v0 v1 hW
    refine ⟨e0, e1, ?_, ?_, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
