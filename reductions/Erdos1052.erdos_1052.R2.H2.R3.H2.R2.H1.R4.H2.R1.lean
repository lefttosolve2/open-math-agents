import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4

/-!
The destination of a high jump is unique to its source. Destinations with
composite odd successor parts consume the excess in the odd factor count.
Destinations whose odd successor part is a single prime of the fixed core
consume its fixed prime-factor multiplicity.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R4.H2.R1
-- Credit: @Max-Henning-Junghans
-- The factor-count conservation law also appears in the parallel R3.H1.R1 reduction.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R1

open Finset
open scoped BigOperators

private theorem odd_part_eq {n : ℕ} (h : ¬ 2 ∣ n) : ordCompl[2] n = n :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (Or.inr h)

private theorem odd_weight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (ordCompl[2] (x * y)).primeFactorsList.length =
      (ordCompl[2] x).primeFactorsList.length + (ordCompl[2] y).primeFactorsList.length := by
  rw [Nat.ordCompl_mul]
  simpa only [List.length_append] using
    (Nat.perm_primeFactorsList_mul (Nat.ordCompl_pos 2 hx).ne'
      (Nat.ordCompl_pos 2 hy).ne').length_eq

private theorem odd_weight_prod {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ r ∈ S, f r ≠ 0) :
    (ordCompl[2] (∏ r ∈ S, f r)).primeFactorsList.length =
      ∑ r ∈ S, (ordCompl[2] (f r)).primeFactorsList.length := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    rw [Finset.prod_insert hr, Finset.sum_insert hr,
      odd_weight_mul (hf r (Finset.mem_insert_self r S))
        (Finset.prod_ne_zero_iff.mpr fun q hq => hf q (Finset.mem_insert_of_mem hq)),
      ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))]

private theorem odd_weight_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (ordCompl[2] p).primeFactorsList.length = 1 := by
  have hnd : ¬ 2 ∣ p := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  rw [odd_part_eq hnd, Nat.primeFactorsList_prime hp]
  rfl

private theorem prime_mem_of_dvd_prod {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ r ∈ S, r.Prime) (hd : p ∣ ∏ r ∈ S, r) : p ∈ S := by
  obtain ⟨r, hr, hdvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hS r hr)).mp hdvd]

private theorem high_child_injective {b u : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ b)
    (balance : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p))
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hdx : ordCompl[2] (1 + x) ∈ S)
    (eq : ordCompl[2] (1 + x) = ordCompl[2] (1 + y)) : x = y := by
  let p := ordCompl[2] (1 + x)
  obtain ⟨hp, hp2, hpb⟩ := hS p hdx
  by_contra hxy
  have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  have hdx' : p ∣ 1 + x := Nat.ordCompl_dvd _ _
  have hdy' : p ∣ 1 + y := by
    change ordCompl[2] (1 + x) ∣ 1 + y
    rw [eq]
    exact Nat.ordCompl_dvd _ _
  have hd : p * p ∣ (1 + x) * ∏ r ∈ S.erase x, (1 + r) :=
    Nat.mul_dvd_mul hdx' (hdy'.trans (Finset.dvd_prod_of_mem (fun r => 1 + r) hy'))
  rw [Finset.mul_prod_erase _ _ hx] at hd
  have hR : p * p ∣ (2 * b) * (∏ r ∈ S, r) := by
    rw [← balance]
    exact dvd_mul_of_dvd_right hd _
  have hsplit : (2 * b) * (∏ r ∈ S, r) =
      p * ((2 * b) * ∏ r ∈ S.erase p, r) := by
    calc
      _ = (2 * b) * (p * ∏ r ∈ S.erase p, r) := by
        have hpS : p ∈ S := hdx
        exact congrArg (fun t : ℕ => (2 * b) * t)
          (Finset.mul_prod_erase S (fun r : ℕ => r) hpS).symm
      _ = _ := by ac_rfl
  rw [hsplit] at hR
  have hpR := Nat.dvd_of_mul_dvd_mul_left hp.pos hR
  rcases hp.dvd_mul.mp hpR with h2b | hrest
  · rcases hp.dvd_mul.mp h2b with h2 | hb
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact hpb hb
  · exact Finset.notMem_erase p S
      (prime_mem_of_dvd_prod hp (fun r hr => (hS r (Finset.mem_of_mem_erase hr)).1) hrest)

private theorem high_destination_in_core {a c u p r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ 2 ^ a * c)
    (balance : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hr : r ∈ S) (hp : p.Prime) (hp2 : p ≠ 2) (hpS : p ∉ S) (hd : p ∣ 1 + r) : p ∣ c := by
  have hR : p ∣ (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
    rw [← balance]
    exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hr)) _
  rcases hp.dvd_mul.mp hR with ht | hs
  · have hpnd : ¬ p ∣ 2 := fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hbc := (hp.dvd_mul.mp ht).resolve_left hpnd
    rcases hp.dvd_mul.mp hbc with hpPow | hpC
    · exact (hpnd (hp.dvd_of_dvd_pow hpPow)).elim
    · exact hpC
  · exact (hpS (prime_mem_of_dvd_prod hp (fun q hq => (hS q hq).1) hs)).elim

private theorem core_destination_count {a c u : ℕ} {S C : Finset ℕ} {d : ℕ → ℕ}
    (hc : c ≠ 0) (hCS : C ⊆ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ 2 ^ a * c)
    (balance : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hC : ∀ r ∈ C, (d r).Prime ∧ d r ≠ 2 ∧ d r ∣ c ∧ d r ∣ 1 + r) :
    C.card ≤ c.primeFactorsList.length := by
  have hprod : (∏ r ∈ C, d r) ∣ ∏ p ∈ S, (1 + p) :=
    (Finset.prod_dvd_prod_of_dvd _ _ (fun r hr => (hC r hr).2.2.2)).trans
      (Finset.prod_dvd_prod_of_subset C S (fun p => 1 + p) hCS)
  have hR : (∏ r ∈ C, d r) ∣ (2 ^ (a + 1) * ∏ p ∈ S, p) * c := by
    have rearrange : (2 ^ (a + 1) * ∏ p ∈ S, p) * c =
        (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by rw [pow_succ]; ring
    rw [rearrange, ← balance]
    exact dvd_mul_of_dvd_right hprod _
  have hcop : Nat.Coprime (∏ r ∈ C, d r) (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun r hr => ?_
    obtain ⟨hp, hp2, hpc, _⟩ := hC r hr
    refine ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right (a + 1) |>.mul_right ?_
    refine Nat.coprime_prod_right_iff.mpr fun p hpS => ?_
    exact (Nat.coprime_primes hp (hS p hpS).1).mpr fun h =>
      (hS p hpS).2.2 (dvd_mul_of_dvd_right (h ▸ hpc) _)
  have hd := hcop.dvd_of_dvd_mul_left hR
  have hb := (Nat.primeFactorsList_sublist_of_dvd
    ((Nat.ordCompl_dvd (∏ r ∈ C, d r) 2).trans hd) hc).length_le
  rw [odd_weight_prod (fun r hr => (hC r hr).1.ne_zero)] at hb
  simpa only [Finset.sum_congr rfl (fun r hr => odd_weight_prime (hC r hr).1 (hC r hr).2.1),
    Finset.sum_const, smul_eq_mul, mul_one] using hb

private theorem composite_weight {n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ 1) (hp : ¬ n.Prime) :
    2 ≤ n.primeFactorsList.length := by
  by_contra! h
  cases hn : n.primeFactorsList with
  | nil => exact (Nat.primeFactorsList_eq_nil n).mp hn |>.elim h0 h1
  | cons p ps =>
    cases ps with
    | nil =>
      have hp' : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hn]; simp)
      have hpEq : p = n := by simpa [hn] using Nat.prod_primeFactorsList h0
      exact hp (hpEq ▸ hp')
    | cons q qs => simp [hn] at h

private theorem branching_count {a c u : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hu : u ≠ 0) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (balance : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => 2 ≤ (ordCompl[2] (1 + p)).primeFactorsList.length)).card +
        (ordCompl[2] u).primeFactorsList.length ≤
      (S.filter (fun p => ordCompl[2] (1 + p) = 1)).card + c.primeFactorsList.length := by
  have hSplus : ∀ p ∈ S, 1 + p ≠ 0 := fun p _ => by omega
  have hS0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have prod0 {f : ℕ → ℕ} (hf : ∀ p ∈ S, f p ≠ 0) :=
    Finset.prod_ne_zero_iff.mpr hf
  have h2c : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hcount := congrArg (fun n => (ordCompl[2] n).primeFactorsList.length) balance
  change (ordCompl[2] (u * (∏ p ∈ S, (1 + p)))).primeFactorsList.length =
    (ordCompl[2] ((2 * (2 ^ a * c)) * (∏ p ∈ S, p))).primeFactorsList.length at hcount
  have hrearrange : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by rw [pow_succ]; ring
  rw [odd_weight_mul hu (prod0 hSplus), odd_weight_prod hSplus, hrearrange,
    odd_weight_mul (mul_ne_zero (pow_ne_zero _ (by decide)) hc.pos.ne') (prod0 hS0),
    Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, one_mul, odd_part_eq h2c,
    odd_weight_prod hS0, Finset.sum_congr rfl (fun p hp => odd_weight_prime (hS p hp).1 (hS p hp).2),
    Finset.sum_const, smul_eq_mul, mul_one] at hcount
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (if 2 ≤ (ordCompl[2] (1 + p)).primeFactorsList.length then 1 else 0) + 1 ≤
        (if ordCompl[2] (1 + p) = 1 then 1 else 0) +
          (ordCompl[2] (1 + p)).primeFactorsList.length := by
    by_cases hone : ordCompl[2] (1 + p) = 1
    · simp [hone]
    have hpos : 0 < (ordCompl[2] (1 + p)).primeFactorsList.length := by
      have h0 := (Nat.ordCompl_pos 2 (hSplus p hp)).ne'
      have hn := Nat.primeFactorsList_eq_nil (ordCompl[2] (1 + p))
      by_contra! h
      exact (hn.mp (List.length_eq_zero_iff.mp (by omega))).elim h0 hone
    by_cases htwo : 2 ≤ (ordCompl[2] (1 + p)).primeFactorsList.length
    · simp [hone, htwo]
    · simpa [hone, htwo] using Nat.succ_le_of_lt hpos
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter, ← Finset.card_filter] at hsum
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * E.card + u.factorization 2 ≤ a + 1 →
      ((E.filter (fun q => d q ∉ E)).filter (fun q => ¬ 32 ∣ 1 + d q)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * E.card + u.factorization 2 ≤ a + 1 →
      ((E.filter (fun q => d q ∉ E)).filter (fun q => 32 ∣ 1 + d q ∧ d (d q) = 1)).card ≤ K

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * E.card + u.factorization 2 ≤ a + 1 →
      (S.filter (fun q => d q = 1)).card + c.primeFactorsList.length ≤
        K + (ordCompl[2] u).primeFactorsList.length

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4.H2 := by
  intro h1 h2 h3 c hc hpowers
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpowers
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpowers
  obtain ⟨K₃, hK₃⟩ := h3 c hc hpowers
  refine ⟨K₁ + K₂ + K₃ + c.primeFactorsList.length, ?_⟩
  intro a S b u d E ha hcard hsub hprime hbalance hcons hbudget
  let T := E.filter (fun q => d q ∉ E)
  let L := T.filter (fun q => ¬ 32 ∣ 1 + d q)
  let M := T.filter (fun q => 32 ∣ 1 + d q ∧ d (d q) = 1)
  let V := T.filter (fun q => 32 ∣ 1 + d q ∧ d (d q) ≠ 1)
  let C := S.filter (fun r => (d r).Prime ∧ d r ∣ c)
  let B := S.filter (fun r => 2 ≤ (d r).primeFactorsList.length)
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ b := by
    intro p hp
    have h3le := (Finset.mem_Icc.mp (hsub hp)).1
    exact ⟨(hprime p hp).1, by omega, (hprime p hp).2⟩
  have hu0 : u ≠ 0 := (Finset.prod_pos fun _ _ => by omega).ne'
  have dNotTwo (r : ℕ) : d r ≠ 2 := by
    intro h
    have hdvd : 2 ∣ d r := by simp [h]
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + r ≠ 0) hdvd
  have hC : C.card ≤ c.primeFactorsList.length := by
    apply core_destination_count (a := a) hc.pos.ne' (Finset.filter_subset _ _) hS hbalance
    intro r hr
    obtain ⟨_, hp, hdvd⟩ := Finset.mem_filter.mp hr
    exact ⟨hp, dNotTwo r, hdvd, Nat.ordCompl_dvd _ _⟩
  have hbranch := branching_count hc hu0 (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) hbalance
  have hmass := hK₃ a S ha hcard hsub hprime hbalance hcons hbudget
  have hB : B.card ≤ K₃ := by
    change B.card + (ordCompl[2] u).primeFactorsList.length ≤
      (S.filter (fun q => d q = 1)).card + c.primeFactorsList.length at hbranch
    change (S.filter (fun q => d q = 1)).card + c.primeFactorsList.length ≤
      K₃ + (ordCompl[2] u).primeFactorsList.length at hmass
    omega
  have vData {q : ℕ} (hq : q ∈ V) : q ∈ S ∧ d q ∈ S ∧ d q ∉ E ∧
      32 ∣ 1 + d q ∧ d (d q) ≠ 1 := by
    obtain ⟨hqT, hhi, hone⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqE, hdE⟩ := Finset.mem_filter.mp hqT
    obtain ⟨hqS, hdS, _⟩ := Finset.mem_filter.mp hqE
    exact ⟨hqS, hdS, hdE, hhi, hone⟩
  have hV : V.card ≤ (C ∪ B).card := by
    apply Finset.card_le_card_of_injOn d
    · intro q hq
      obtain ⟨_, hrS, hrE, hhi, hone⟩ := vData hq
      by_cases hpd : (d (d q)).Prime
      · have hpS : d (d q) ∉ S := fun h =>
          hrE (Finset.mem_filter.mpr ⟨hrS, h, hhi⟩)
        have hpc := high_destination_in_core hS hbalance hrS hpd (dNotTwo (d q)) hpS
          (Nat.ordCompl_dvd _ _)
        exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hrS, hpd, hpc⟩))
      · have hpos : d (d q) ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1 + d q ≠ 0)).ne'
        exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
          ⟨hrS, composite_weight hpos hone hpd⟩))
    · intro x hx y hy heq
      exact high_child_injective hS hbalance (vData hx).1 (vData hy).1 (vData hx).2.1 heq
  have hCover : T ⊆ (L ∪ M) ∪ V := by
    intro q hq
    by_cases hhi : 32 ∣ 1 + d q
    · by_cases hone : d (d q) = 1
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inr (Finset.mem_filter.mpr ⟨hq, hhi, hone⟩))))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hq, hhi, hone⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inl (Finset.mem_filter.mpr ⟨hq, hhi⟩))))
  have hL : L.card ≤ K₁ := hK₁ a S ha hcard hsub hprime hbalance hcons hbudget
  have hM : M.card ≤ K₂ := hK₂ a S ha hcard hsub hprime hbalance hcons hbudget
  have hTot := (Finset.card_le_card hCover).trans (Finset.card_union_le (L ∪ M) V)
  have hLM : (L ∪ M).card ≤ L.card + M.card := Finset.card_union_le L M
  have hCB : (C ∪ B).card ≤ C.card + B.card := Finset.card_union_le C B
  change T.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R1
