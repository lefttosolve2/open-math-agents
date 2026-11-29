import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H2.R1.H1

Primes `t ∈ S` with `ordCompl[2] (1 + t) = 1` have `1 + t = 2 ^ k` with distinct exponents `k ≥ 2`,
so `M.card * (M.card + 3) ≤ 2 * ∑_{t ∈ M} v_2(1 + t) ≤ 2 * (a + 1)`.
Credit: @ChristFollower873461, @DPS0340
-/

namespace ProofR2H2R3H2R3H1R1H2R1H1

open scoped BigOperators

private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma two_pow_sub_one_dvd {d e : ℕ} : 2 ^ d - 1 ∣ 2 ^ (d * e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (d * e) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h12 : 1 ≤ 2 ^ (d * e) * 2 ^ d := Nat.mul_pos h1 h2
    have hEq : 2 ^ (d * e) * 2 ^ d - 1 = (2 ^ (d * e) - 1) * 2 ^ d + (2 ^ d - 1) := by
      zify [h1, h2, h12]; ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

private lemma prime_of_mersenne {t k : ℕ} (ht : t.Prime) (hk : 1 + t = 2 ^ k) :
    2 ≤ k ∧ k.Prime := by
  have ht2 : 2 ≤ t := ht.two_le
  have hk2 : 2 ≤ k := by
    by_contra hklt; push Not at hklt; interval_cases k <;> omega
  refine ⟨hk2, Nat.prime_def.mpr ⟨hk2, ?_⟩⟩
  intro d hd
  obtain ⟨e, rfl⟩ := hd
  have hdiv : 2 ^ d - 1 ∣ t := by
    have hsub : 2 ^ (d * e) - 1 = t := by omega
    rw [← hsub]; exact two_pow_sub_one_dvd
  rcases ht.eq_one_or_self_of_dvd _ hdiv with h1 | hself
  · left
    have h2d : 2 ^ d = 2 ^ 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide); omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2d
  · right
    have h2eq : 2 ^ d = 2 ^ (d * e) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide); omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2eq

private lemma distinct_sum_ge_two_bound :
    ∀ n : ℕ, ∀ E : Finset ℕ, E.card = n → (∀ x ∈ E, 2 ≤ x) →
      n * (n + 3) ≤ 2 * ∑ x ∈ E, x := by
  intro n
  induction n with
  | zero => intro E hE _; simp [Finset.card_eq_zero.mp hE]
  | succ n ih =>
    intro E hE hge
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let m := E.max' hne
    have hmE : m ∈ E := Finset.max'_mem E hne
    let E' := E.erase m
    have hcard' : E'.card = n := by
      change (E.erase m).card = n
      rw [Finset.card_erase_of_mem hmE, hE]; omega
    have hsub : E' ⊆ Finset.Ico 2 m := by
      intro x hx
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      exact Finset.mem_Ico.mpr ⟨hge x hxE, lt_of_le_of_ne (Finset.le_max' E x hxE) hxm⟩
    have hm_ge : n + 2 ≤ m := by
      have h1 := Finset.card_le_card hsub
      rw [hcard', Nat.card_Ico] at h1
      have hm2 : 2 ≤ m := hge m hmE
      omega
    have hih := ih E' hcard' (fun x hx => hge x (Finset.mem_of_mem_erase hx))
    have hsum : ∑ x ∈ E, x = (∑ x ∈ E', x) + m := by
      rw [add_comm]; exact (Finset.add_sum_erase E id hmE).symm
    rw [hsum]; nlinarith

private lemma mersenne_prime_char :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (∀ t ∈ T, ordCompl[2] (1 + t) = 1 →
        2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
          1 + t = 2 ^ (1 + t).factorization 2) ∧
      Set.InjOn (fun t => (1 + t).factorization 2)
        ((T.filter (fun t => ordCompl[2] (1 + t) = 1) : Finset ℕ) : Set ℕ) := by
  intro T hT
  have hchar : ∀ t ∈ T, ordCompl[2] (1 + t) = 1 →
      2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
        1 + t = 2 ^ (1 + t).factorization 2 := by
    intro t ht hoc
    have heq : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [hoc, mul_one] at h; exact h.symm
    obtain ⟨h2, hp⟩ := prime_of_mersenne (hT t ht).1 heq
    exact ⟨h2, hp, heq⟩
  refine ⟨hchar, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hxT, hxoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyT, hyoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  have hxEq := (hchar x hxT hxoc).2.2
  have hyEq := (hchar y hyT hyoc).2.2
  dsimp only at hxy; rw [hxy] at hxEq; omega

end ProofR2H2R3H2R3H1R1H2R1H1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1.H1 := by
  intro c hc _hcf a S
  dsimp only
  intro _ha hSsub hS hEq
  have hS2 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hS p hp).1, by have := (Finset.mem_Icc.mp (hSsub hp)).1; omega⟩
  have hSodd : Odd (∏ q ∈ S, q) :=
    ProofR2H2R3H2R3H1R1H2R1H1.prod_odd_of_forall_odd fun q hq =>
      (hS2 q hq).1.odd_of_ne_two (hS2 q hq).2
  have hrhs_odd : Odd (c * ∏ q ∈ S, q) := hc.mul hSodd
  have hrhs_not2 : ¬ 2 ∣ c * ∏ q ∈ S, q := by rcases hrhs_odd with ⟨k, hk⟩; omega
  have hrhs_ne0 : c * ∏ q ∈ S, q ≠ 0 := by rcases hrhs_odd with ⟨k, hk⟩; omega
  have hP0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hdvd : (∏ q ∈ S, (1 + q)) ∣ 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    have hrew : 2 * (2 ^ a * c) * ∏ q ∈ S, q = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by ring
    rw [← hrew, ← hEq]
    exact dvd_mul_left _ _
  have hle := (Nat.factorization_le_iff_dvd hP0 (mul_ne_zero (by positivity) hrhs_ne0)).mpr hdvd 2
  rw [Nat.factorization_prod (g := fun q => 1 + q) (fun _ _ => by omega),
    Finsupp.finsetSum_apply] at hle
  rw [Nat.factorization_mul (by positivity) hrhs_ne0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hrhs_not2, add_zero] at hle
  obtain ⟨hchar, hinj⟩ := ProofR2H2R3H2R3H1R1H2R1H1.mersenne_prime_char S hS2
  let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
  let E := M.image (fun t => (1 + t).factorization 2)
  have hEcard : E.card = M.card := Finset.card_image_of_injOn hinj
  have hEge : ∀ x ∈ E, 2 ≤ x := by
    intro x hx
    obtain ⟨t, htM, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htS, htoc⟩ := Finset.mem_filter.mp htM
    exact (hchar t htS htoc).1
  have htri := ProofR2H2R3H2R3H1R1H2R1H1.distinct_sum_ge_two_bound M.card E hEcard hEge
  have hEsum : ∑ x ∈ E, x = ∑ t ∈ M, (1 + t).factorization 2 :=
    Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy
  have hMle : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ S, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  change M.card * (M.card + 3) ≤ 2 * (a + 1)
  omega
