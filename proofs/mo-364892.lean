import OMAStatements.S_mo_364892
import Mathlib
open OMA.S_mo_364892 in
/-- All parts are elementary arithmetic identities, checked by unfolding and ring/omega. -/
theorem OMA.solution : type_of% @OMA.S_mo_364892.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [twistP]; push_cast; ring
    · simp only [twistP]
      rw [Nat.gcd_comm, Nat.gcd_rec]
      have : (4 * n + 1) % 2 = 1 := by omega
      rw [this]; rfl
    · simp only [twistP]; omega
    · simp only [twistP]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [twistP]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro b1 b2 h1 h2; omega
  · intro w b hw hb; nlinarith
  · intro n t; simp only [twistAlex, alexPoly, det2]; ring
  · intro n; simp only [twistAlex, alexPoly, det2, twistP]; push_cast; constructor <;> ring
  · intro r s hr hs
    constructor
    · intro h
      rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | h3
      · omega
      · exfalso
        have : 2 * 2 ≤ (r - 1) * (s - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
    · rintro ⟨rfl, rfl⟩; rfl
  · intro t; simp only [trefoilAlex, alexPoly, det2]; ring
  · intro n hn; simp only [trefoilAlex, twistAlex, alexPoly, det2]; push_cast
    intro h; nlinarith
  · simp only [twistAlex, alexPoly, det2, twistP]; norm_num
