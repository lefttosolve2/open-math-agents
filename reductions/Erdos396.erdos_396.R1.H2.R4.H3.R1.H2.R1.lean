import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1

/-!
Separate primes by digit length, not by multiplicity. Above the cutoff,
removing a factor p^e leaves a cofactor with fewer than r-e digit positions
to test. This is a bounded digit sieve for each fixed r. The density bound
for passing blocks must be uniform in r, but the blocks need not be nested.
Below the cutoff it suffices to bound exceptional individual integers:
one such integer spoils at most K starts, without any independence assumption.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1

open Finset
open scoped Classical

/-- A uniform positive upper density of starts passes each finite-depth
large-prime digit sieve. Multiplicities are tested on the cofactor. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ d : ℕ, ∀ r X₀ : ℕ, 0 < r → ∃ X ≥ X₀, ∃ S : Finset ℕ,
    S ⊆ range X ∧ X ≤ d * S.card ∧
    ∀ a ∈ S, ∀ j < K, ∀ p e m : ℕ, p.Prime → 4 * X < p ^ r →
      a + 1 + j = p ^ e * m →
      e ≤ ((Ico 1 (r - e)).filter fun s => p ^ s ≤ 2 * (m % p ^ s)).card

/-- The upper density of deficits at primes below the moving cutoff tends
to zero as its reciprocal exponent grows. No block correlations are needed. -/
def H2 : Prop :=
  ∀ D : ℕ, ∃ r > 0, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
    D * ((range Y).filter fun n => ∃ p ∈ n.primeFactors, p ^ r ≤ 2 * Y ∧
      n.centralBinom.factorization p < n.factorization p).card < Y

/-- Appending e zero base-p digits shifts every cofactor carry by e. -/
private theorem shift_carries {p e m r : ℕ} (hp : p.Prime)
    (hlog : Nat.log p (p ^ e * m + p ^ e * m) < r) :
    ((Ico 1 (r - e)).filter fun s => p ^ s ≤ 2 * (m % p ^ s)).card ≤
      (p ^ e * m).centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hlog]
  apply card_le_card_of_injOn (fun s => e + s)
  · intro s hs
    obtain ⟨hI, hc⟩ := mem_filter.mp hs
    obtain ⟨hs1, hsr⟩ := mem_Ico.mp hI
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨show 1 ≤ e + s by omega, show e + s < r by omega⟩, ?_⟩
    rw [pow_add, Nat.mul_mod_mul_left, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by simpa only [two_mul] using hc)
  · intro s _ t _ h
    exact Nat.add_left_cancel h

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H2 := by
  intro hlarge hsmall K
  obtain ⟨d, hd⟩ := hlarge K
  obtain ⟨r, hr, Y₀, hY⟩ := hsmall (2 * (d * K))
  obtain ⟨X, hX, S, hSX, hsize, htest⟩ := hd r (Y₀ + K + 1) hr
  let E := (range (2 * X)).filter fun n => ∃ p ∈ n.primeFactors, p ^ r ≤ 2 * (2 * X) ∧
    n.centralBinom.factorization p < n.factorization p
  have hthin : 2 * (d * K) * E.card < 2 * X := hY _ (by omega)
  let B := (range K).biUnion fun j => E.image (fun n => n - (1 + j))
  have hB : B.card ≤ K * E.card := calc
    _ ≤ ∑ j ∈ range K, (E.image (fun n => n - (1 + j))).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range K, E.card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp
  have hnot : ¬ S ⊆ B := by
    intro h
    have hx := hsize.trans (Nat.mul_le_mul_left d ((card_le_card h).trans hB))
    rw [← Nat.mul_assoc] at hx
    rw [Nat.mul_assoc 2] at hthin
    omega
  obtain ⟨a, ha, haB⟩ := Finset.not_subset.mp hnot
  refine ⟨a, ?_⟩
  intro j hj
  let n := a + 1 + j
  have hn : 0 < n := by dsimp [n]; omega
  have hlt : n < 2 * X := by
    have := mem_range.mp (hSX ha)
    dsimp [n]; omega
  apply (Nat.factorization_le_iff_dvd hn.ne' (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_contra! hdef
  have hp : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime n h] at hdef
    omega
  by_cases hcut : p ^ r ≤ 2 * (2 * X)
  · have hdiv := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
    have hnE : n ∈ E := mem_filter.mpr ⟨mem_range.mpr hlt,
      p, Nat.mem_primeFactors.mpr ⟨hp, hdiv, hn.ne'⟩, hcut, hdef⟩
    apply haB
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj,
      mem_image.mpr ⟨n, hnE, by dsimp [n]; omega⟩⟩
  · obtain ⟨m, hm⟩ := (hp.pow_dvd_iff_le_factorization hn.ne').mpr
      (le_refl (n.factorization p))
    have hco := htest a ha j hj p (n.factorization p) m hp (by omega) hm
    have hlog : Nat.log p (n + n) < r := Nat.log_lt_of_lt_pow (by omega) (by omega)
    have hshift := shift_carries (e := n.factorization p) (m := m) hp (hm ▸ hlog)
    have ht := hco.trans hshift
    rw [← hm] at ht
    omega

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1
