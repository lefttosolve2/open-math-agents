import OMAStatements.S_mo_105477
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

-- Problem: What are the limits of the Erdős-Rankin method for covering intervals by arithmetic
-- progressions? (MathOverflow 105477)
-- Credit: @yhay81
-- Chinese remainder theorem (Nat.chineseRemainderOfFinset) for the residues p - (a_p mod p),
-- shifted by a multiple of M = ∏ p into (z, z + M]; each n + k is divisible by its covering
-- prime p < z < n + k.

namespace OMA.P105477

theorem sol :
    ∀ (z y : ℕ) (a : ℕ → ℕ), 2 ≤ z →
      (∀ k, 1 ≤ k → k ≤ y → ∃ p, p.Prime ∧ p < z ∧ Nat.ModEq p k (a p)) →
        ∃ n, z < n ∧ n ≤ z + ∏ p ∈ (Finset.range z).filter Nat.Prime, p ∧
          (∀ p, p.Prime → p < z → p ∣ n + a p) ∧
          ∀ k, 1 ≤ k → k ≤ y → ¬ (n + k).Prime := by
  intro z y a _ hcov
  set t := (Finset.range z).filter Nat.Prime with ht
  set M := ∏ p ∈ t, p with hM
  have hmem : ∀ p, p.Prime → p < z → p ∈ t := by
    intro p hp hpz; rw [ht, Finset.mem_filter, Finset.mem_range]; exact ⟨hpz, hp⟩
  have hs : ∀ p ∈ t, (fun p : ℕ => p) p ≠ 0 := by
    intro p hp
    rw [ht, Finset.mem_filter] at hp
    exact hp.2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ => p) := by
    intro p hp q hq hpq
    simp only [ht, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hp hq
    exact (Nat.coprime_primes hp.2 hq.2).2 hpq
  let c := Nat.chineseRemainderOfFinset (fun p => p - a p % p) (fun p : ℕ => p) t hs pp
  have hk := c.2
  have hkM : (c : ℕ) < M := Nat.chineseRemainderOfFinset_lt_prod _ _ hs pp
  set k := (c : ℕ) with hkdef
  have hMpos : 0 < M := by
    rw [hM]
    refine Finset.prod_pos fun p hp => ?_
    rw [ht, Finset.mem_filter] at hp
    exact hp.2.pos
  set r := (z + M - k) % M with hr
  set q := (z + M - k) / M with hq
  have hdm : M * q + r = z + M - k := Nat.div_add_mod (z + M - k) M
  have hrM : r < M := Nat.mod_lt _ hMpos
  refine ⟨k + M * q, by omega, by omega, ?_, ?_⟩
  · intro p hp hpz
    have hpt := hmem p hp hpz
    have hpM : p ∣ M := Finset.dvd_prod_of_mem _ hpt
    have hnk : Nat.ModEq p k (k + M * q) := by
      rw [Nat.modEq_iff_dvd' (Nat.le_add_right k _), Nat.add_sub_cancel_left]
      exact Dvd.dvd.mul_right hpM q
    have hn' : Nat.ModEq p (k + M * q) (p - a p % p) := hnk.symm.trans (hk p hpt)
    have h2 : Nat.ModEq p (k + M * q + a p) (p - a p % p + a p % p) :=
      hn'.add (Nat.mod_modEq (a p) p).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le] at h2
    exact (Nat.modEq_zero_iff_dvd).1 (h2.trans (Nat.modEq_zero_iff_dvd.2 (dvd_refl p)))
  · intro k' hk1 hky hprime
    obtain ⟨p, hp, hpz, hkp⟩ := hcov k' hk1 hky
    have hpt := hmem p hp hpz
    have hpM : p ∣ M := Finset.dvd_prod_of_mem _ hpt
    have hnk : Nat.ModEq p k (k + M * q) := by
      rw [Nat.modEq_iff_dvd' (Nat.le_add_right k _), Nat.add_sub_cancel_left]
      exact Dvd.dvd.mul_right hpM q
    have hn' : Nat.ModEq p (k + M * q) (p - a p % p) := hnk.symm.trans (hk p hpt)
    have h2 : Nat.ModEq p (k + M * q + k') (p - a p % p + a p % p) :=
      hn'.add (hkp.trans (Nat.mod_modEq (a p) p).symm)
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le] at h2
    have hdvd : p ∣ k + M * q + k' :=
      (Nat.modEq_zero_iff_dvd).1 (h2.trans (Nat.modEq_zero_iff_dvd.2 (dvd_refl p)))
    rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
    · exact hp.one_lt.ne' h
    · omega

end OMA.P105477

theorem OMA.solution : type_of% @OMA.S_mo_105477.main := OMA.P105477.sol
