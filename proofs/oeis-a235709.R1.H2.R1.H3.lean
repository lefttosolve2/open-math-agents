import OMAReductions.R_oeis_a235709_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Step oeis-a235709.R1.H2.R1.H3: q = 5 gives 2^5 - 1 = 31. By quadratic reciprocity (31 ≡ 3 mod 4),
-- (31/p) = (p/31) if p ≡ 1 (mod 4) and (31/p) = -(p/31) if p ≡ 3 (mod 4); the listed residues are
-- exactly the squares, resp. non-squares, mod 31.

namespace OMA.A235709c

lemma qr_of_isSquare {p a : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (h : IsSquare (a : ZMod p)) :
    OMA.S_oeis_a235709.IsQuadraticResidue a p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hpa, ?_⟩
  obtain ⟨y, hy⟩ := h
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]

lemma hsq : ∀ r ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ),
    ∃ y : ZMod 31, ((r : ℕ) : ZMod 31) = y * y := by
  decide

lemma hns : ∀ r ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ),
    ¬ ∃ y : ZMod 31, ((r : ℕ) : ZMod 31) = y * y := by
  decide

end OMA.A235709c

theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a235709_R1_H2_R1.H3
  intro p hp700 hp hmod
  haveI := Fact.mk hp
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  refine ⟨5, by norm_num, by omega, ?_⟩
  show OMA.S_oeis_a235709.IsQuadraticResidue 31 p
  apply OMA.A235709c.qr_of_isSquare hp
  · intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  rcases hmod with ⟨h4, h31⟩ | ⟨h4, h31⟩
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num), ← ZMod.natCast_mod p 31]
    exact OMA.A235709c.hsq _ h31
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num) (by omega),
      ← ZMod.natCast_mod p 31]
    exact OMA.A235709c.hns _ h31
