import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R2_H2_R1

/-!
Each prime in `S` is odd, so the power of `2` in `∏ (1 + s)` is at least `S.card`.
The equation identifies that power with `a + 1`.
-/

open Finset
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro a c S ha hc hS u heq
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    rw [hk]
    exact Nat.succ_ne_zero _
  have h2c : ¬ 2 ∣ c := by
    intro h
    obtain ⟨k, hk⟩ := hc
    rw [Nat.dvd_iff_mod_eq_zero, hk] at h
    have hmod : (2 * k + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
        Nat.mod_mod]
    rw [hmod] at h
    exact Nat.one_ne_zero h
  have hprod_ne : (∏ s ∈ S, s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs => (hS s hs).1.ne_zero
  have hL_ne : (∏ s ∈ S, (1 + s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ =>
      (Nat.add_comm s 1 ▸ Nat.succ_ne_zero s : (1 + s) ≠ 0)
  have hR_ne : (2 * (2 ^ a * c)) * ∏ s ∈ S, s ≠ 0 := by
    refine Nat.mul_ne_zero ?_ hprod_ne
    refine Nat.mul_ne_zero (by decide) ?_
    exact Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hc0
  have hUL : u * ∏ s ∈ S, (1 + s) ≠ 0 := by
    rw [heq]
    exact hR_ne
  have hu : u ≠ 0 := (Nat.mul_ne_zero_iff.mp hUL).1
  have hfact {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      (x * y).factorization 2 = x.factorization 2 + y.factorization 2 := by
    rw [Nat.factorization_mul hx hy]
    exact Finsupp.add_apply _ _ 2
  have hs_ne_two {s : ℕ} (hs : s ∈ S) : s ≠ 2 := by
    intro hs2
    have h2a : 2 ∣ 2 ^ a := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left 2 (2 ^ a')
    obtain ⟨t, ht⟩ := h2a
    have hdiv : 2 ∣ 2 ^ a * c := ⟨t * c, by rw [ht, Nat.mul_assoc]⟩
    exact (hS s hs).2 (hs2 ▸ hdiv)
  have hs_odd {s : ℕ} (hs : s ∈ S) : Odd s :=
    (hS s hs).1.odd_of_ne_two (hs_ne_two hs)
  have htwo_one {s : ℕ} (hs : s ∈ S) : 2 ∣ 1 + s := by
    obtain ⟨k, hk⟩ := hs_odd hs
    refine ⟨k + 1, ?_⟩
    rw [hk, ← Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc, Nat.mul_add, Nat.mul_one,
      show (1 : ℕ) + 1 = 2 by decide]
  have hone {s : ℕ} (hs : s ∈ S) : 1 ≤ (1 + s).factorization 2 := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    rcases (Nat.factorization_eq_zero_iff (1 + s) 2).mp hz with hnp | hnd | h0
    · exact hnp Nat.prime_two
    · exact hnd (htwo_one hs)
    · rw [Nat.add_comm] at h0
      exact Nat.succ_ne_zero s h0
  have hsum : S.card ≤ (∏ s ∈ S, (1 + s)).factorization 2 := by
    rw [Nat.factorization_prod_apply (fun s _ => Nat.add_comm s 1 ▸ Nat.succ_ne_zero s),
      Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum ?_
    intro s hs
    exact hone hs
  have hprod2 : (∏ s ∈ S, s).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (fun s hs => (hS s hs).1.ne_zero)]
    refine Finset.sum_eq_zero ?_
    intro s hs
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2s
    have hdiv := (hS s hs).1.eq_one_or_self_of_dvd 2 h2s
    exact hs_ne_two hs (hdiv.resolve_left (by decide)).symm
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  have hodd2 : (c * ∏ s ∈ S, s).factorization 2 = 0 := by
    rw [hfact hc0 hprod_ne, hc2, hprod2]
  have hpow2 : (2 ^ (a + 1)).factorization 2 = a + 1 :=
    Nat.factorization_pow_self Nat.prime_two
  have htwo_pow : 2 * 2 ^ a = 2 ^ (a + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hrewrite :
      (2 * (2 ^ a * c)) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    calc
      (2 * (2 ^ a * c)) * ∏ s ∈ S, s = 2 * (2 ^ a * (c * ∏ s ∈ S, s)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = (2 * 2 ^ a) * (c * ∏ s ∈ S, s) := by rw [← Nat.mul_assoc]
      _ = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by rw [htwo_pow]
  have hright : ((2 * (2 ^ a * c)) * ∏ s ∈ S, s).factorization 2 = a + 1 := by
    rw [hrewrite, hfact (pow_ne_zero _ (by decide)) (Nat.mul_ne_zero hc0 hprod_ne), hpow2, hodd2]
  have hleft : u.factorization 2 + (∏ s ∈ S, (1 + s)).factorization 2 = a + 1 := by
    rw [← hfact hu hL_ne, heq, hright]
  refine hsum.trans ?_
  exact Nat.le_trans
    (Nat.le_add_left ((∏ s ∈ S, (1 + s)).factorization 2) (u.factorization 2))
    (le_of_eq hleft)
