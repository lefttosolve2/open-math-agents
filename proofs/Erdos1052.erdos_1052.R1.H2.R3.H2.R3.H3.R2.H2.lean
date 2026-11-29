import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2
import Mathlib

open Finset
open scoped BigOperators Classical

private lemma fac_prod {s : Finset ℕ} (f : ℕ → ℕ) (q : ℕ) (h0 : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : f a ≠ 0 := h0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ x ∈ t, f x ≠ 0 := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hp0 : (∏ x ∈ t, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht0
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Nat.factorization_mul ha0 hp0,
      Finsupp.add_apply, ih ht0]

private lemma mod3_odd_dvd {p e : ℕ} (h : p % 3 = 2 ∧ Odd e) : 3 ∣ 1 + p ^ e := by
  rcases h with ⟨hp2, ⟨k, rfl⟩⟩
  have h1 : p ≡ 2 [MOD 3] := hp2
  have hsq : p ^ 2 ≡ 1 [MOD 3] := (h1.pow 2).trans (by decide)
  have hpow : p ^ (2 * k + 1) ≡ 2 [MOD 3] := by
    rw [pow_succ, pow_mul]
    simpa [one_pow] using (hsq.pow k).mul h1
  change p ^ (2 * k + 1) % 3 = 2 % 3 at hpow
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2.H2 := by
  intro P e
  rw [fac_prod (fun p => 1 + p ^ e p) 3 (fun _ _ => by positivity)]
  calc
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card =
        ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h3dvd : 3 ^ 1 ∣ 1 + p ^ e p := by
        simpa using mod3_odd_dvd (Finset.mem_filter.mp hp).2
      exact (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h3dvd
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ P)
