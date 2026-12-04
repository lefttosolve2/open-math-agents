import OMAReductions.R_Erdos269_erdos_269_variants_rational_R1
import Mathlib

-- Proof of Erdos269.erdos_269.variants.rational.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos269.erdos_269.variants.rational.R1.H1`

Proves infinitude of `P`-smooth numbers via powers `p ^ k` for `p ∈ P`, establishes `a P 0 = 1`,
`StrictMono (a P)`, closure of `HasPrimeFactorsIn P` under `lcm` (hence `P`-smoothness and
positivity of `partialLcm P n`), divisibility `partialLcm P n ∣ partialLcm P (n + 1)`, and the
rationality denominator-clearing equivalence.
-/

namespace OMA.P_Erdos269_erdos_269_variants_rational_R1_H1

open Erdos269

private lemma infinite_hasPrimeFactorsIn {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hcard : P.card ≥ 2) : {n : ℕ | HasPrimeFactorsIn (P : Set ℕ) n}.Infinite := by
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpP⟩ := hne
  have hp : p.Prime := hP p hpP
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  refine ⟨p ^ (N + 1), ⟨pow_pos hp.pos _, fun q hq hdvd => ?_⟩, ?_⟩
  · have hqp : q ∣ p := hq.dvd_of_dvd_pow hdvd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    rwa [heq]
  · calc N < N + 1 := Nat.lt_succ_self N
      _ < 2 ^ (N + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp.two_le _

private lemma hasPrimeFactorsIn_lcm {P : Set ℕ} {x y : ℕ}
    (hx : HasPrimeFactorsIn P x) (hy : HasPrimeFactorsIn P y) :
    HasPrimeFactorsIn P (Nat.lcm x y) := by
  refine ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero (ne_of_gt hx.1) (ne_of_gt hy.1)), fun q hq hdvd => ?_⟩
  have hmul : q ∣ x * y := dvd_trans hdvd (Nat.lcm_dvd_mul x y)
  rcases hq.dvd_mul.mp hmul with hqx | hqy
  · exact hx.2 q hq hqx
  · exact hy.2 q hq hqy

theorem proof : OMA.R_Erdos269_erdos_269_variants_rational_R1.H1 := by
  intro P hP hcard
  have hinf := infinite_hasPrimeFactorsIn hP hcard
  have hmono : StrictMono (a (P : Set ℕ)) := Nat.nth_strictMono hinf
  have hmem : ∀ k : ℕ, HasPrimeFactorsIn (P : Set ℕ) (a (P : Set ℕ) k) :=
    fun k => Nat.nth_mem_of_infinite hinf k
  have ha0 : a (P : Set ℕ) 0 = 1 := by
    have h1 : HasPrimeFactorsIn (P : Set ℕ) 1 := ⟨by norm_num, fun q hq hdvd => by
      exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by have := hq.two_le; omega)⟩
    have hle1 : a (P : Set ℕ) 0 ≤ 1 := by
      have h0 : Nat.nth (HasPrimeFactorsIn (P : Set ℕ)) 0 ≤ 1 := by
        rw [Nat.nth_zero]
        exact Nat.sInf_le h1
      exact h0
    have hge1 : 1 ≤ a (P : Set ℕ) 0 := (hmem 0).1
    omega
  have hlcm : ∀ n : ℕ, 1 ≤ partialLcm (P : Set ℕ) n ∧
      HasPrimeFactorsIn (P : Set ℕ) (partialLcm (P : Set ℕ) n) ∧
      partialLcm (P : Set ℕ) n ∣ partialLcm (P : Set ℕ) (n + 1) := by
    intro n
    have hsmooth : HasPrimeFactorsIn (P : Set ℕ) (partialLcm (P : Set ℕ) n) := by
      unfold partialLcm
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.lcm_empty]
        exact ⟨by norm_num, fun q hq hdvd =>
          absurd (Nat.le_of_dvd (by norm_num) hdvd) (by have := hq.two_le; omega)⟩
      | succ m ih =>
        rw [Finset.range_add_one, Finset.lcm_insert]
        exact hasPrimeFactorsIn_lcm (hmem m) ih
    have hdvd : partialLcm (P : Set ℕ) n ∣ partialLcm (P : Set ℕ) (n + 1) := by
      unfold partialLcm
      rw [Finset.range_add_one, Finset.lcm_insert]
      exact Nat.dvd_lcm_right _ _
    exact ⟨hsmooth.1, hsmooth, hdvd⟩
  refine ⟨ha0, hmono, hlcm, ?_⟩
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.den, q.den_pos, q.num, ?_⟩
    rw [← hq, ← Rat.cast_natCast, ← Rat.cast_mul, mul_comm, Rat.mul_den_eq_num, Rat.cast_intCast]
  · rintro ⟨d, hd, z, hz⟩
    refine ⟨(z : ℚ) / (d : ℚ), ?_⟩
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, hz, mul_div_cancel_left₀ _ hdR]

end OMA.P_Erdos269_erdos_269_variants_rational_R1_H1

theorem OMA.solution : OMA.R_Erdos269_erdos_269_variants_rational_R1.H1 :=
  OMA.P_Erdos269_erdos_269_variants_rational_R1_H1.proof
