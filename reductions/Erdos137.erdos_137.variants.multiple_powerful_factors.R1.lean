import FormalConjectures.ErdosProblems.«137»

/-!
# Reduction of `Erdos137.erdos_137.variants.multiple_powerful_factors`

Proves the `k = 0` case and the `k = 1, m ≤ n` case (via Bertrand's postulate), reducing
`Erdos137.erdos_137.variants.multiple_powerful_factors` to:
- `H1`: The `k = 1, n < m` case.
- `H2`: The `k ≥ 2` case.
-/

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1

open Filter Finset

/-- The `k = 1` case for `n < m`. -/
def H1 : Prop :=
  ∀ᶠ n in atTop, ∀ (m : ℕ), n < m →
    let N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N

/-- The `k ≥ 2` case. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ (m : ℕ), 0 < m →
    let N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N

theorem main : H1 → H2 → type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := by
  intro h1 h2 k
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk_eq : k = 0 := by omega
    subst hk_eq
    filter_upwards with n m _
    exact ⟨∅, rfl, fun p hp => (Finset.notMem_empty p hp).elim⟩
  · filter_upwards [h1, eventually_ge_atTop 1] with n hn1 hn_pos m hm
    by_cases hmn : m ≤ n
    · obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul ((m + n) / 2) (by omega)
      have hp_mem : p ∈ Finset.Ioc m (m + n) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have h2p : m + n < 2 * p := by omega
      have h_ndvd_rest : ¬ p ∣ ∏ x ∈ (Finset.Ioc m (m + n)).erase p, x := by
        intro hdvd
        obtain ⟨x, hx, hpx⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
        have hx_ne : x ≠ p := (Finset.mem_erase.mp hx).1
        have hx_mem := Finset.mem_Ioc.mp (Finset.mem_erase.mp hx).2
        obtain ⟨q, rfl⟩ := hpx
        rcases q with _ | _ | q
        · omega
        · exact hx_ne (mul_one p)
        · nlinarith
      have h_split : ∏ x ∈ Finset.Ioc m (m + n), x =
          p * ∏ x ∈ (Finset.Ioc m (m + n)).erase p, x :=
        (Finset.mul_prod_erase (Finset.Ioc m (m + n)) id hp_mem).symm
      refine ⟨{p}, Finset.card_singleton p, fun q hq => ?_⟩
      rw [Finset.mem_singleton.mp hq]
      refine ⟨hp, Finset.dvd_prod_of_mem id hp_mem, ?_⟩
      rw [h_split, sq]
      intro hdvd
      exact h_ndvd_rest (mul_dvd_mul_iff_left hp.pos.ne' |>.mp hdvd)
    · obtain ⟨p, hp, hpdvd, hp2⟩ := hn1 m (not_le.mp hmn)
      exact ⟨{p}, Finset.card_singleton p, fun q hq => by
        rw [Finset.mem_singleton.mp hq]; exact ⟨hp, hpdvd, hp2⟩⟩
  · exact h2 k hk2

end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1
