import OMAReductions.R_oeis_a235709_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Step oeis-a235709.R1.H2.R1.H1: q = 2 gives 2^2 - 1 = 3, and 3 is a square mod p when
-- p ≡ ±1 (mod 12), by quadratic reciprocity (p ≡ 1 mod 4: (3/p) = (p/3) = (1/3);
-- p ≡ 3 mod 4: (3/p) = -(p/3) = -(2/3) = 1).

namespace OMA.A235709a

lemma qr_of_isSquare {p a : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (h : IsSquare (a : ZMod p)) :
    OMA.S_oeis_a235709.IsQuadraticResidue a p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hpa, ?_⟩
  obtain ⟨y, hy⟩ := h
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]

lemma sq3 : ∃ y : ZMod 3, ((1 : ℕ) : ZMod 3) = y * y := ⟨1, by decide⟩

lemma nsq3 : ¬ ∃ y : ZMod 3, ((2 : ℕ) : ZMod 3) = y * y := by decide

end OMA.A235709a

theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a235709_R1_H2_R1.H1
  intro p hp700 hp hmod
  haveI := Fact.mk hp
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨2, Nat.prime_two, by omega, ?_⟩
  show OMA.S_oeis_a235709.IsQuadraticResidue 3 p
  apply OMA.A235709a.qr_of_isSquare hp
  · intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  rcases hmod with h | h
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by norm_num),
      ← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
    exact OMA.A235709a.sq3
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by norm_num) (by omega),
      ← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
    exact OMA.A235709a.nsq3
