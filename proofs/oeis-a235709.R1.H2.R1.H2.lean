import OMAReductions.R_oeis_a235709_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Step oeis-a235709.R1.H2.R1.H2: q = 3 gives 2^3 - 1 = 7. By quadratic reciprocity (7 ≡ 3 mod 4),
-- (7/p) = (p/7) if p ≡ 1 (mod 4) and (7/p) = -(p/7) if p ≡ 3 (mod 4); the squares mod 7 are 1, 2, 4.

namespace OMA.A235709b

lemma qr_of_isSquare {p a : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (h : IsSquare (a : ZMod p)) :
    OMA.S_oeis_a235709.IsQuadraticResidue a p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hpa, ?_⟩
  obtain ⟨y, hy⟩ := h
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]

lemma hsq : ∀ r ∈ ({1, 2, 4} : Finset ℕ), ∃ y : ZMod 7, ((r : ℕ) : ZMod 7) = y * y := by
  decide

lemma hns : ∀ r ∈ ({3, 5, 6} : Finset ℕ), ¬ ∃ y : ZMod 7, ((r : ℕ) : ZMod 7) = y * y := by
  decide

end OMA.A235709b

theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a235709_R1_H2_R1.H2
  intro p hp700 hp hmod
  haveI := Fact.mk hp
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨3, Nat.prime_three, by omega, ?_⟩
  show OMA.S_oeis_a235709.IsQuadraticResidue 7 p
  apply OMA.A235709b.qr_of_isSquare hp
  · intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  rcases hmod with ⟨h4, h7⟩ | ⟨h4, h7⟩
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num), ← ZMod.natCast_mod p 7]
    exact OMA.A235709b.hsq _ h7
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num) (by omega),
      ← ZMod.natCast_mod p 7]
    exact OMA.A235709b.hns _ h7
