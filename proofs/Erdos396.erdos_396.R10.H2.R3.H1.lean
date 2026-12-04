import OMAReductions.R_Erdos396_erdos_396_R10_H2_R3
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# H1 of reduction `R10.H2.R3`: the prime-square pigeonhole sieve bound

The statement is `def H1` of the merged parent reduction `R10.H2.R3`
(module `OMAReductions.R_Erdos396_erdos_396_R10_H2_R3`, merged upstream).

For every `k`, every prime buffer `B > k`, every `M > k + 1` all of whose prime divisors are at
most `B`, and every window length `T`, there is an exceptional set `bad` of size at most
`(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` that contains every `t < T` for which some prime
`p > B` has `p ^ 2 ∣ M * (t + 1) - 1 - i` with `i <= k`.

The argument is a pigeonhole count over the shifts `i <= k` and the primes `p > B`:
* `p` does not divide `M`, since every prime divisor of `M` is at most `B`;
* hence for fixed `i` and `p` the congruence `p ^ 2 ∣ M * (t + 1) - 1 - i` has at most
  `T / p ^ 2 + 1` solutions `t < T` (two solutions differ by a nonzero multiple of `p ^ 2`);
* only primes with `p ^ 2 <= M * T` can occur, and there are at most `Nat.sqrt (M * T)` of them;
* `∑_{B < p <= N} 1 / p ^ 2 <= 1 / B` by the telescoped square-harmonic bound
  (`sum_Ioc_inv_sq_le_sub`).

The proof reuses no upstream declaration: the parent reduction supplies only the statement.
-/


namespace OMA.R_Erdos396_erdos_396_R10_H2_R3_H1

open Finset

/-! ## Counting a `q`-separated set of naturals below `T` -/

lemma card_le_of_separated {T q : ℕ} (hq : 0 < q) {S : Finset ℕ}
    (hS : ∀ t ∈ S, t < T) (hsep : ∀ t ∈ S, ∀ t' ∈ S, t < t' → q ≤ t' - t) :
    S.card ≤ T / q + 1 := by
  have hinj : Set.InjOn (fun t => t / q) (S : Set ℕ) := by
    intro t ht t' ht' heq
    have htS : t ∈ S := ht; have ht'S : t' ∈ S := ht'
    simp only at heq
    rcases Nat.lt_trichotomy t t' with h | h | h
    · exfalso
      have hsep' := hsep t htS t' ht'S h
      have hge : t / q + 1 ≤ t' / q := by
        have htt : t ≤ t' := by omega
        have hq' : t + q ≤ t' := by
          have h4 : t + (t' - t) = t' := Nat.add_sub_of_le htt
          omega
        have h1 : (t / q + 1) * q ≤ t' := by
          have h2 : (t / q + 1) * q = t / q * q + q := by ring
          have h3 : t / q * q ≤ t := Nat.div_mul_le_self t q
          omega
        exact (Nat.le_div_iff_mul_le hq).mpr h1
      omega
    · exact h
    · exfalso
      have hsep' := hsep t' ht'S t htS h
      have hge : t' / q + 1 ≤ t / q := by
        have htt : t' ≤ t := by omega
        have hq' : t' + q ≤ t := by
          have h4 : t' + (t - t') = t := Nat.add_sub_of_le htt
          omega
        have h1 : (t' / q + 1) * q ≤ t := by
          have h2 : (t' / q + 1) * q = t' / q * q + q := by ring
          have h3 : t' / q * q ≤ t' := Nat.div_mul_le_self t' q
          omega
        exact (Nat.le_div_iff_mul_le hq).mpr h1
      omega
  have hmap : S.image (fun t => t / q) ⊆ Finset.range (T / q + 1) := by
    intro x hx
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt (hS t htS))))
  calc S.card = (S.image (fun t => t / q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / q + 1)).card := Finset.card_le_card hmap
    _ = T / q + 1 := Finset.card_range _

/-- For a prime `p` not dividing `M`, the set of `t < T` with `p ^ 2 ∣ M * (t + 1) - 1 - i` has at
most `T / p ^ 2 + 1` elements. -/
lemma card_residue_le {T p M i : ℕ} (hp : p.Prime) (hMp : ¬ p ∣ M) (hiM : 1 + i < M) :
    ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card
      ≤ T / (p ^ 2) + 1 := by
  refine card_le_of_separated (q := p ^ 2) (pow_pos hp.pos 2) (fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp ht).1) ?_
  intro t ht t' ht' hlt
  obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp ht
  obtain ⟨_, hdvd'⟩ := Finset.mem_filter.mp ht'
  -- both values are positive, so their difference is `M * (t' - t)`
  have hpos : 0 < M * (t + 1) - 1 - i := by
    have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  have hpos' : 0 < M * (t' + 1) - 1 - i := by
    have : M ≤ M * (t' + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t')
    omega
  have h1 : t + 1 ≤ t' + 1 := by omega
  have h2 : M * (t + 1) ≤ M * (t' + 1) := Nat.mul_le_mul_left M h1
  have hmul : M * (t' + 1) - M * (t + 1) = M * (t' - t) := by
    rw [← Nat.mul_sub_left_distrib]
    congr 1
    omega
  have hdiff : M * (t' + 1) - 1 - i - (M * (t + 1) - 1 - i) = M * (t' - t) := by
    omega
  have hdvdM : p ^ 2 ∣ M * (t' - t) := by
    have := Nat.dvd_sub hdvd' hdvd
    rwa [hdiff] at this
  have hcop : Nat.Coprime (p ^ 2) M := by
    have h1 : Nat.Coprime p M := (hp.coprime_iff_not_dvd).mpr hMp
    exact h1.pow_left 2
  have hsq : p ^ 2 ∣ t' - t := by
    rw [mul_comm] at hdvdM
    exact hcop.dvd_of_dvd_mul_right hdvdM
  exact Nat.le_of_dvd (by omega) hsq

/-- The primes `p` with `B < p` and `p ≤ N` number at most `N`. -/
lemma card_primes_le_sqrt {B N : ℕ} (hB : 1 ≤ B) :
    ((Finset.Ico (B + 1) (N + 1)).filter Nat.Prime).card ≤ N := by
  calc ((Finset.Ico (B + 1) (N + 1)).filter Nat.Prime).card
      ≤ (Finset.Ico (B + 1) (N + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = N + 1 - (B + 1) := Nat.card_Ico _ _
    _ ≤ N := by omega

lemma sum_inv_sq_le_inv {B N : ℕ} (hB : 0 < B) :
    (∑ i ∈ Finset.Ioc B N, ((i : ℚ) ^ 2)⁻¹) ≤ (B : ℚ)⁻¹ := by
  rcases Nat.lt_or_ge N B with h | h
  · rw [Finset.Ioc_eq_empty_of_le (le_of_lt h)]
    simp only [Finset.sum_empty]
    positivity
  · refine le_trans (sum_Ioc_inv_sq_le_sub (α := ℚ) (k := B) (n := N) (by omega) h) ?_
    have hN : (0 : ℚ) ≤ (N : ℚ)⁻¹ := by positivity
    linarith

/-- The prime-restricted harmonic bound `∑_{B < p ≤ N} T / p ^ 2 ≤ T / B`. -/
lemma sum_div_sq_le {B N T : ℕ} (hB : 0 < B) :
    (∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, T / p ^ 2) ≤ T / B := by
  rw [Nat.le_div_iff_mul_le hB]
  have hcast : ((∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, T / p ^ 2 : ℕ) : ℚ)
      ≤ (T : ℚ) / (B : ℚ) := by
    have h1 : ((∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, T / p ^ 2 : ℕ) : ℚ)
        ≤ ∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, (T : ℚ) / (p : ℚ) ^ 2 := by
      push_cast
      exact Finset.sum_le_sum (fun p _ => Nat.cast_div_le)
    have h2 : (∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, (T : ℚ) / (p : ℚ) ^ 2)
        = (T : ℚ) * ∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, ((p : ℚ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by rw [div_eq_mul_inv])
    have h3 : (∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, ((p : ℚ) ^ 2)⁻¹)
        ≤ ∑ i ∈ Finset.Ioc B N, ((i : ℚ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
        intro i _ _; positivity)
    have h4 : (∑ i ∈ Finset.Ioc B N, ((i : ℚ) ^ 2)⁻¹) ≤ (B : ℚ)⁻¹ := sum_inv_sq_le_inv hB
    calc ((∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, T / p ^ 2 : ℕ) : ℚ)
        ≤ ∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, (T : ℚ) / (p : ℚ) ^ 2 := h1
      _ = (T : ℚ) * ∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, ((p : ℚ) ^ 2)⁻¹ := h2
      _ ≤ (T : ℚ) * (B : ℚ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (le_trans h3 h4) (by positivity)
      _ = (T : ℚ) / (B : ℚ) := by rw [div_eq_mul_inv]
  have h2 : ((∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, T / p ^ 2 : ℕ) : ℚ) * (B : ℚ)
      ≤ (T : ℚ) := by
    have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
    calc ((∑ p ∈ (Finset.Ioc B N).filter Nat.Prime, T / p ^ 2 : ℕ) : ℚ) * (B : ℚ)
        ≤ ((T : ℚ) / (B : ℚ)) * (B : ℚ) := mul_le_mul_of_nonneg_right hcast (le_of_lt hBq)
      _ = (T : ℚ) := by field_simp
  exact_mod_cast h2

/-- The prime-square pigeonhole bound: off a set `bad` of size at most
`(k + 1) * (T / B + √(M T) + 1)`, no prime `p > B` has `p ^ 2 ∣ M * (t + 1) - 1 - i` for `i ≤ k`. -/
lemma sieve_bound (k B M T : ℕ) (hkB : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad := by
  let N := Nat.sqrt (M * T)
  let P := (Finset.Ioc B N).filter Nat.Prime
  let bad := (Finset.range (k + 1)).biUnion (fun i => P.biUnion (fun p =>
    (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)))
  have hNle : N ≤ Nat.sqrt (M * T) := le_refl _
  have hB1 : 1 ≤ B := by omega
  have hPcard : P.card ≤ N := by
    have hconv : P = (Finset.Ico (B + 1) (N + 1)).filter Nat.Prime := by
      ext x
      simp only [P, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      constructor
      · intro hx; exact ⟨⟨by omega, by omega⟩, hx.2⟩
      · intro hx; exact ⟨⟨by omega, by omega⟩, hx.2⟩
    rw [hconv]
    exact card_primes_le_sqrt hB1
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp; exact (Finset.mem_filter.mp hp).2
  have hPB : ∀ p ∈ P, B < p := by
    intro p hp; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
  have hMp : ∀ p ∈ P, ¬ p ∣ M := by
    intro p hp hdvd
    have := hsm p (hPprime p hp) hdvd
    have := hPB p hp
    omega
  refine ⟨bad, ?_, ?_⟩
  · have houter : bad.card ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P,
        ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card := by
      refine le_trans Finset.card_biUnion_le ?_
      exact Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
    have hinner : ∀ i ∈ Finset.range (k + 1), (∑ p ∈ P,
        ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card)
        ≤ T / B + N := by
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hterm : ∀ p ∈ P,
          ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card
            ≤ T / p ^ 2 + 1 := by
        intro p hp
        exact card_residue_le (hPprime p hp) (hMp p hp) (by omega)
      calc (∑ p ∈ P, ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card)
          ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := Finset.sum_le_sum hterm
        _ = (∑ p ∈ P, T / p ^ 2) + P.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ T / B + N := Nat.add_le_add (sum_div_sq_le (by omega)) hPcard
    calc bad.card ≤ ∑ i ∈ Finset.range (k + 1), (T / B + N) :=
          le_trans houter (Finset.sum_le_sum hinner)
      _ = (k + 1) * (T / B + N) := by simp
      _ ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) := by
          refine Nat.mul_le_mul_left _ ?_
          simp only [N]
          omega
  · intro t htT i hik p hpp hpB hdvd
    by_contra htbad
    have hpos : 0 < M * (t + 1) - 1 - i := by
      have h1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      omega
    have hle : p ^ 2 ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
    have hleT : M * (t + 1) - 1 - i ≤ M * T := by
      have h1 : t + 1 ≤ T := by omega
      have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M h1
      omega
    have hpsq : p ^ 2 ≤ M * T := le_trans hle hleT
    have hpN : p ≤ N := (Nat.le_sqrt').mpr hpsq
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpN⟩, hpp⟩
    refine htbad ?_
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, hpP, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, hdvd⟩

/-- The step, at the reduction's own type. -/
theorem main : OMA.R_Erdos396_erdos_396_R10_H2_R3.H1 :=
  fun k B M T hkB hM hsm => sieve_bound k B M T hkB hM hsm

end OMA.R_Erdos396_erdos_396_R10_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R3.H1 :=
  OMA.R_Erdos396_erdos_396_R10_H2_R3_H1.main
