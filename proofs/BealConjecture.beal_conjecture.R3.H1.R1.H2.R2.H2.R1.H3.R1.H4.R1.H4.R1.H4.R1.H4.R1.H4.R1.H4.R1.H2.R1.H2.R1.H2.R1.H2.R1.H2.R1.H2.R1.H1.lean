import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One congruence suffices when its modulus contains one extra copy of
every prime dividing the proposed output. Its witness may be arbitrarily large. -/
theorem power_iff_support_congruence {N m r : ℕ} (hN : 0 < N)
    (covers : ∀ p ∈ N.primeFactors, p ∣ m) :
    (∃ c : ℕ, N = c^r) ↔ ∃ x : ℕ, x^r ≡ N [MOD N*m] := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc ▸ Nat.ModEq.refl _⟩
  · rintro ⟨x, eq⟩
    obtain ⟨t, ht⟩ : N ∣ x^r := (eq.dvd_iff (dvd_mul_right N m)).mpr dvd_rfl
    have small : t ≡ 1 [MOD m] := Nat.ModEq.mul_left_cancel' hN.ne' (by simpa only [mul_one, ← ht] using eq)
    have co : N.Coprime t := Nat.coprime_of_dvd' fun p hp pn pt =>
      (small.dvd_iff (covers p (Nat.mem_primeFactors.mpr ⟨hp, pn, hN.ne'⟩))).mp pt
    exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) ht.symm

theorem power_iff_radical_congruence {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∃ x : ℕ, x^r ≡ N [MOD N * ∏ p ∈ N.primeFactors, p] :=
  power_iff_support_congruence hN fun _ hp => Finset.dvd_prod_of_mem id hp

theorem power_iff_square_congruence {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∃ x : ℕ, x^r ≡ N [MOD N^2] := by
  simpa only [pow_two] using (power_iff_support_congruence (r := r) hN fun _ hp => Nat.dvd_of_mem_primeFactors hp)

end BealLayers.LocalGlobal

private theorem all_prime_power_marks : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s k
  constructor
  · rintro ⟨a, rfl⟩ p hp _
    exact ⟨(a : ℤ_[p]), by simp⟩
  · intro roots
    by_cases zero : s = 0
    · subst s
      by_cases k0 : k = 0
      · subst k
        obtain ⟨w, hw⟩ := roots 2 ⟨Nat.prime_two⟩ (dvd_zero _)
        simp at hw
      · exact ⟨0, (zero_pow k0).symm⟩
    · apply (BealLayers.LocalGlobal.power_iff_support_roots (r := k) (Nat.pos_of_ne_zero zero)).2
      intro p member hp
      exact roots p hp (Nat.dvd_of_mem_primeFactors member)


theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s k
  rw [← all_prime_power_marks s k]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, Nat.cast_pow ..⟩
  · rintro ⟨w, hw⟩
    by_cases zero : s = 0
    · subst s
      by_cases k0 : k = 0
      · subst k
        norm_num at hw
        exact False.elim ((by decide : (0 : ZMod 0) ≠ 1) hw)
      · exact ⟨0,(zero_pow k0).symm⟩
    · letI : NeZero (s^2) := ⟨pow_ne_zero _ zero⟩
      apply (BealLayers.LocalGlobal.power_iff_square_congruence (r:=k) (Nat.pos_of_ne_zero zero)).2
      refine ⟨w.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
      simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using hw.symm
