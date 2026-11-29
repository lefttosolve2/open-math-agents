import OMAReductions.R_oeis_a275675_R1
import Mathlib

-- Reduction of the step oeis-a275675.R1.H2 (the mixed representation
-- t = 2 + x^2 + y^2 + 5z(z+1) for family members t = 4^a(8b+3), t > 249999).
--
-- H2 is the remaining hard case; main proves, given the three-square theorem H1:
-- t = 2 mod 5 (5 | 4t-3), t = 3 mod 9 (9 | 4t-3) and t = 13 mod 49 (49 | 4t-3),
-- about 30% of the family.
--
-- H1 is Legendre's three-square theorem (cited; it is the text of the merged step
-- oeis-a275675.R1.H1, whose merged proof proofs/oeis-a275675.R1.H1.lean ports unchanged).
--
-- Method: with N = 4t-3 the step says 4x^2+4y^2+5w^2 represents N. For 5 | N use
-- the 5-identity on a three-square representation of N/5; for 9 | N or 49 | N take a
-- representation of N/9 or N/49 by x^2+y^2+5z^2 and multiply by an element of Z[sqrt(-5)] of norm 9 or 49.
--
-- Tested ranges: the step holds for every family member 249999 < t <= 4*10^10
-- (exhaustive C search; the only failures in the family overall are t = 35, 59).
-- H2 is a sub-case of the step, tested on the same range.
--
-- Source: Z.-W. Sun, OEIS A275675 / arXiv:1604.06723 Conj. 4.9(iii); Kane-Sun
-- (Trans. AMS 362, 2010) Cor. 1.11 gives finitely many exceptions ineffectively.

namespace OMA275675H2

theorem cancel_five_two_squares {n a b : ℕ} (h : 5*n = a^2+b^2) :
    ∃ x y : ℕ, n = x^2 + y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  have h5 := Nat.eq_sq_add_sq_iff.mp ⟨a,b,h⟩
  intro p hp hp4
  have pp := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨pp⟩
  have hn : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hprod : 5*n ≠ 0 := Nat.mul_ne_zero (by decide) hn
  have hmem : p ∈ (5*n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp,(Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left n 5),hprod⟩
  have hcop : ¬ p ∣ 5 := by
    intro hd
    have he := (Nat.dvd_prime (by decide : Nat.Prime 5)).1 hd
    rcases he with rfl | rfl <;> norm_num at hp4
  simpa only [padicValNat.mul (by decide : 5 ≠ 0) hn, padicValNat.eq_zero_of_not_dvd hcop,
    zero_add] using h5 p hmem hp4

theorem descend_five_squares {m u v w : ℕ} (h : 5*m=u^2+v^2+w^2) :
    ∃ x y z : ℕ, m=x^2+y^2+5*z^2 := by
  have hres : ∀ i j k : ZMod 5, i^2+j^2+k^2=0 → i=0 ∨ j=0 ∨ k=0 := by decide +kernel
  have hzero : (u:ZMod 5)^2 + (v:ZMod 5)^2 + (w:ZMod 5)^2 = 0 := by
    have hv := congrArg (fun n : ℕ => (n : ZMod 5)) h
    simpa [show (5 : ZMod 5) = 0 by decide] using hv.symm
  have hd := hres u v w hzero
  simp only [ZMod.natCast_eq_zero_iff] at hd
  have finish : ∀ a b c : ℕ, 5 ∣ c → 5*m = a^2+b^2+c^2 →
      ∃ x y z : ℕ, m=x^2+y^2+5*z^2 := by
    rintro a b c ⟨z,rfl⟩ heq
    have hz : (5*z)^2 = 5*(5*z^2) := by ring
    rw [hz] at heq
    have hle : 5*z^2 ≤ m := by omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    have hpair : 5*d = a^2+b^2 := by omega
    obtain ⟨x,y,hxy⟩ := cancel_five_two_squares hpair
    exact ⟨x,y,z,by omega⟩
  rcases hd with hu | hv | hw
  · exact finish v w u hu (by simpa only [add_assoc, add_comm, add_left_comm] using h)
  · exact finish u w v hv (by simpa only [add_assoc, add_comm, add_left_comm] using h)
  · exact finish u v w hw h

lemma mixed_core (s p q c : ℕ)
    (h : 4*s + 1 = (2*p)^2 + (2*q)^2 + (2*c+1)^2) :
    ∃ x y z : ℕ, 5*s + 2 = 2 + x^2 + y^2 + 5*z*(z+1) := by
  have h2 : 4*s + 1 = 4*(p^2 + q^2 + c*(c+1)) + 1 := by rw [h]; ring
  have hs : s = p^2 + q^2 + c*(c+1) := by omega
  refine ⟨Int.natAbs (2*(p:ℤ) - q), p + 2*q, c, ?_⟩
  subst hs
  zify
  rw [sq_abs]
  ring

lemma sq_cases (k : ℕ) : (2*k)^2 = 4*(k^2) ∧ (2*k+1)^2 = 4*(k^2+k) + 1 := by
  constructor <;> ring

/-- Given the three-square theorem, every t = 2 (mod 5) has the mixed representation. -/
theorem mixed_of_mod_five
    (legendre : ∀ n : ℕ, (¬ ∃ a b : ℕ, n = 4^a * (8*b+7)) → ∃ u v w : ℕ, n = u^2 + v^2 + w^2)
    (t : ℕ) (ht : t % 5 = 2) :
    ∃ x y z : ℕ, t = 2 + x^2 + y^2 + 5*z*(z+1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 5*s + 2 := ⟨t / 5, by omega⟩
  have hm : ¬ ∃ a b : ℕ, 4*s + 1 = 4^a * (8*b+7) := by
    rintro ⟨a, b, hab⟩
    rcases a with _ | a
    · simp at hab; omega
    · rw [pow_succ] at hab
      have : 4 ∣ 4*s + 1 := ⟨4^a * (8*b+7), by rw [hab]; ring⟩
      omega
  obtain ⟨u, v, w, huvw⟩ := legendre _ hm
  rcases Nat.even_or_odd' u with ⟨a, rfl | rfl⟩ <;>
  rcases Nat.even_or_odd' v with ⟨b, rfl | rfl⟩ <;>
  rcases Nat.even_or_odd' w with ⟨c, rfl | rfl⟩
  · obtain ⟨h1, -⟩ := sq_cases a; obtain ⟨h2, -⟩ := sq_cases b
    obtain ⟨h3, -⟩ := sq_cases c; omega
  · exact mixed_core s a b c huvw
  · exact mixed_core s a c b (by rw [huvw]; ring)
  · obtain ⟨h1, -⟩ := sq_cases a; obtain ⟨-, h2⟩ := sq_cases b
    obtain ⟨-, h3⟩ := sq_cases c; omega
  · exact mixed_core s b c a (by rw [huvw]; ring)
  · obtain ⟨-, h1⟩ := sq_cases a; obtain ⟨h2, -⟩ := sq_cases b
    obtain ⟨-, h3⟩ := sq_cases c; omega
  · obtain ⟨-, h1⟩ := sq_cases a; obtain ⟨-, h2⟩ := sq_cases b
    obtain ⟨h3, -⟩ := sq_cases c; omega
  · obtain ⟨-, h1⟩ := sq_cases a; obtain ⟨-, h2⟩ := sq_cases b
    obtain ⟨-, h3⟩ := sq_cases c; omega

/-- Given that x^2+y^2+5z^2 represents every m = 1 (mod 4), every t = 3 (mod 9) has the mixed representation. -/
theorem mixed_of_mod_nine
    (hG : ∀ m : ℕ, m % 4 = 1 → ∃ a b c : ℕ, m = a^2 + b^2 + 5*c^2)
    (t : ℕ) (ht : t % 9 = 3) :
    ∃ x y z : ℕ, t = 2 + x^2 + y^2 + 5*z*(z+1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 9*s + 3 := ⟨t / 9, by omega⟩
  obtain ⟨a, b, c, h⟩ := hG (4*s + 1) (by omega)
  rcases Nat.even_or_odd' a with ⟨p, rfl | rfl⟩ <;>
  rcases Nat.even_or_odd' b with ⟨q, rfl | rfl⟩ <;>
  rcases Nat.even_or_odd' c with ⟨r, rfl | rfl⟩
  · exfalso; ring_nf at h; omega
  · refine ⟨3*p, 3*q, 3*r + 1, ?_⟩
    zify at h ⊢
    nlinarith [h]
  · refine ⟨3*p, Int.natAbs (2*q + 1 - 5*r : ℤ), q + 2*r, ?_⟩
    zify at h ⊢
    simp only [sq_abs]
    nlinarith [h]
  · exfalso; ring_nf at h; omega
  · refine ⟨Int.natAbs (2*p + 1 - 5*r : ℤ), 3*q, p + 2*r, ?_⟩
    zify at h ⊢
    simp only [sq_abs]
    nlinarith [h]
  · exfalso; ring_nf at h; omega
  · exfalso; ring_nf at h; omega
  · exfalso; ring_nf at h; omega

/-- Given that x^2+y^2+5z^2 represents every m = 1 (mod 4), every t = 13 (mod 49) has the mixed representation. -/
theorem mixed_of_mod_fortynine
    (hG : ∀ m : ℕ, m % 4 = 1 → ∃ a b c : ℕ, m = a^2 + b^2 + 5*c^2)
    (t : ℕ) (ht : t % 49 = 13) :
    ∃ x y z : ℕ, t = 2 + x^2 + y^2 + 5*z*(z+1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 49*s + 13 := ⟨t / 49, by omega⟩
  obtain ⟨a, b, c, h⟩ := hG (4*s + 1) (by omega)
  rcases Nat.even_or_odd' a with ⟨p, rfl | rfl⟩ <;>
  rcases Nat.even_or_odd' b with ⟨q, rfl | rfl⟩ <;>
  rcases Nat.even_or_odd' c with ⟨r, rfl | rfl⟩
  · exfalso; ring_nf at h; omega
  · refine ⟨7*p, 7*q, 7*r + 3, ?_⟩
    zify at h ⊢
    nlinarith [h]
  · refine ⟨7*p, Int.natAbs (2*q + 1 - 15*r : ℤ), 3*q + 1 + 2*r, ?_⟩
    zify at h ⊢
    simp only [sq_abs]
    nlinarith [h]
  · exfalso; ring_nf at h; omega
  · refine ⟨Int.natAbs (2*p + 1 - 15*r : ℤ), 7*q, 3*p + 1 + 2*r, ?_⟩
    zify at h ⊢
    simp only [sq_abs]
    nlinarith [h]
  · exfalso; ring_nf at h; omega
  · exfalso; ring_nf at h; omega
  · exfalso; ring_nf at h; omega

/-- Five times a number that is 1 mod 4 is never of the form 4^a(8b+7). -/
theorem five_mul_not_exception {m : ℕ} (hm : m % 4 = 1) :
    ¬ ∃ a b : ℕ, 5*m = 4^a * (8*b+7) := by
  rintro ⟨a, b, hab⟩
  rcases a with _ | a
  · simp at hab; omega
  · rw [pow_succ] at hab
    have : 4 ∣ 5*m := ⟨4^a * (8*b+7), by rw [hab]; ring⟩
    omega

end OMA275675H2

namespace OMA.R_oeis_a275675_R1_H2_R1

/-- Legendre's three-square theorem (the merged step oeis-a275675.R1.H1). -/
def H1 : Prop := ∀ n : ℕ, (¬ ∃ a b : ℕ, n = 4^a * (8*b+7)) →
  ∃ u v w : ℕ, n = u^2 + v^2 + w^2

/-- The remaining hard case: family members avoiding the three residue classes. -/
def H2 : Prop := ∀ t : ℕ, 249999 < t → (∃ a b : ℕ, t = 4^a * (8*b+3)) →
  t % 5 ≠ 2 → t % 9 ≠ 3 → t % 49 ≠ 13 →
  ∃ x y z : ℕ, t = 2 + x^2 + y^2 + 5*z*(z+1)

theorem main : H1 → H2 → OMA.R_oeis_a275675_R1.H2 := by
  intro h1 h2 t ht hfam
  have hG : ∀ m : ℕ, m % 4 = 1 → ∃ a b c : ℕ, m = a^2 + b^2 + 5*c^2 := by
    intro m hm
    obtain ⟨u, v, w, h⟩ := h1 (5*m) (OMA275675H2.five_mul_not_exception hm)
    exact OMA275675H2.descend_five_squares h
  by_cases h5 : t % 5 = 2
  · exact OMA275675H2.mixed_of_mod_five h1 t h5
  by_cases h9 : t % 9 = 3
  · exact OMA275675H2.mixed_of_mod_nine hG t h9
  by_cases h49 : t % 49 = 13
  · exact OMA275675H2.mixed_of_mod_fortynine hG t h49
  exact h2 t ht hfam h5 h9 h49

end OMA.R_oeis_a275675_R1_H2_R1
