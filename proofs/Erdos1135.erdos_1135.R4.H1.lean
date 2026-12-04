import OMAReductions.R_Erdos1135_erdos_1135_R4
import Mathlib

/-!
# Proof of Erdos1135.erdos_1135.R4.H1

Proves the Syracuse reachability and bounded-orbit periodicity bridge for `Erdos1135.R4`:
1. `collatzStep_two_pow_mul`: `collatzStep^[e] (2 ^ e * r) = r` for all `e r : ℕ`.
2. `odd_div_two_pow_val`: for every `n > 0`, `m₀ = n / 2 ^ (n.factorization 2)` is odd
   (since `2` does not divide `n / 2 ^ v₂(n)`) and `collatzStep^[n.factorization 2] n = m₀`.
3. For every odd `m`, `collatzStep m = 3 * m + 1 > 0`, so applying part (2) to `3 * m + 1`
   gives `Odd (syr m)` and `collatzStep^[(3 * m + 1).factorization 2 + 1] m = syr m`.
4. Bounded-orbit pigeonhole: if `∀ k, syr^[k] m₀ ≤ B`, the map
   `Fin (B + 2) → Fin (B + 1)` given by `k ↦ ⟨syr^[k] m₀, ...⟩` is not injective
   (`Fintype.exists_ne_map_eq_of_card_lt`), yielding `i < j` with `syr^[i] m₀ = syr^[j] m₀`,
   hence `syr^[j - i] (syr^[i] m₀) = syr^[i] m₀` with `1 ≤ j - i`.
-/

open CollatzConjecture Function

namespace OMA.P_Erdos1135_erdos_1135_R4_H1

private lemma collatzStep_even (r : ℕ) : collatzStep (2 * r) = r := by
  unfold collatzStep
  have hev : Even (2 * r) := even_two_mul r
  rw [if_pos hev]
  omega

private lemma collatzStep_odd {m : ℕ} (hm : Odd m) : collatzStep m = 3 * m + 1 := by
  unfold collatzStep
  have hnev : ¬ Even m := Nat.not_even_iff_odd.mpr hm
  rw [if_neg hnev]

private lemma collatzStep_two_pow_mul (e r : ℕ) : collatzStep^[e] (2 ^ e * r) = r := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply]
    have hmul : 2 ^ (e + 1) * r = 2 * (2 ^ e * r) := by ring
    rw [hmul, collatzStep_even, ih]

private lemma odd_part_spec {n : ℕ} (hn : 0 < n) :
    Odd (n / 2 ^ n.factorization 2) ∧
      collatzStep^[n.factorization 2] n = n / 2 ^ n.factorization 2 := by
  let e : ℕ := n.factorization 2
  let m₀ : ℕ := n / 2 ^ e
  have hdvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 ^ e * m₀ = n := Nat.mul_div_cancel' hdvd
  have hodd : Odd m₀ := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    obtain ⟨k, hk⟩ := hev
    have h2m₀ : 2 ∣ m₀ := ⟨k, by omega⟩
    have hpow : 2 ^ (e + 1) ∣ n := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left (2 ^ e) h2m₀
    have hle : e + 1 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hpow
    omega
  refine ⟨hodd, ?_⟩
  change collatzStep^[e] n = m₀
  rw [← hmul]
  exact collatzStep_two_pow_mul e m₀

end OMA.P_Erdos1135_erdos_1135_R4_H1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R4.H1 := by
  unfold OMA.R_Erdos1135_erdos_1135_R4.H1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hodd, hsteps⟩ := OMA.P_Erdos1135_erdos_1135_R4_H1.odd_part_spec hn
    exact ⟨hodd, n.factorization 2, hsteps⟩
  · intro m hm
    have hpos : 0 < 3 * m + 1 := by omega
    obtain ⟨hodd, hsteps⟩ := OMA.P_Erdos1135_erdos_1135_R4_H1.odd_part_spec hpos
    refine ⟨hodd, (3 * m + 1).factorization 2 + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, OMA.P_Erdos1135_erdos_1135_R4_H1.collatzStep_odd hm]
    exact hsteps
  · intro m₀ B hB
    let syr : ℕ → ℕ := fun m => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
    have hB' : ∀ k : ℕ, syr^[k] m₀ ≤ B := hB
    let f : Fin (B + 2) → Fin (B + 1) := fun k => ⟨syr^[k.val] m₀, by have := hB' k.val; omega⟩
    have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by
      simp
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hval : syr^[a.val] m₀ = syr^[b.val] m₀ := congrArg Fin.val hfab
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨a.val, b.val - a.val, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hval]
    · refine ⟨b.val, a.val - b.val, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hval]
