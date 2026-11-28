import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3 (PR #40581 H3)

We prove that the residual balance equation `(2^(b+10)+1) * prod(p+1) = 2^b * 1539 * prod(p)`
with `Odd (b+10)`, `(b+10).factorization 3 = 2`, `sum v_3(p+1) = 1`, and `2,3,5,19,23,137,547 notin Q`
has no solutions at all (yielding any bound `B = 10`).
Since `9 | b+10` and `Odd (b+10)`, `19 | 2^9 + 1 | 2^(b+10) + 1`, consuming the unique factor 19 of 1539
so `¬ 19 | p + 1` for all `p in Q`. Since `sum v_3(p+1) = 1`, `¬ 9 | p + 1` for all `p in Q` and
at most one 3-leaf exists (bounded by `beta 11`). Graham's disjoint prime-path sieve with `rho = 124/125`
and overrides at `{7, 11, 13, 31, 41, 43, 61, 127}` forces a contradiction.
Credit: @DPS0340
-/

namespace Proof40581H3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def rho : ℚ := 124 / 125

def w3 (p : ℕ) : ℚ := (1 + 1 / (p : ℚ)) * rho ^ ((p + 1).factorization 3)

def beta0 (p : ℕ) : ℚ :=
  (if p % 3 = 2 then (2 * (p : ℚ) + 2) / (2 * (p : ℚ) - 1)
   else ((p : ℚ) + 1) / ((p : ℚ) - 1)) * rho ^ ((p + 1).factorization 3)

lemma rho_pos : (0 : ℚ) < rho := by norm_num [rho]
lemma rho_le_one : rho ≤ 1 := by norm_num [rho]

lemma w3_pos {p : ℕ} : 0 < w3 p := by
  unfold w3
  have h1 : (0 : ℚ) < 1 + 1 / (p : ℚ) := by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  exact mul_pos h1 (pow_pos rho_pos _)

lemma w3_le_beta0 {p : ℕ} (hp : 2 ≤ p) : w3 p ≤ beta0 p := by
  unfold w3 beta0
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg rho_pos.le _)
  split_ifs
  · have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
    have h1 : (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by field_simp
    rw [h1, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exact one_add_le_B hp

lemma beta0_le_B {p : ℕ} (hp : 2 ≤ p) : beta0 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold beta0
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : rho ^ ((p + 1).factorization 3) ≤ 1 := pow_le_one₀ rho_pos.le rho_le_one
  have hBnn : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
  have hbase : (if p % 3 = 2 then (2 * (p : ℚ) + 2) / (2 * (p : ℚ) - 1)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    split_ifs
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · exact le_rfl
  calc _ ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) * rho ^ ((p + 1).factorization 3) :=
        mul_le_mul_of_nonneg_right hbase (pow_nonneg rho_pos.le _)
    _ ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) * 1 := mul_le_mul_of_nonneg_left hpow hBnn
    _ = ((p : ℚ) + 1) / ((p : ℚ) - 1) := mul_one _

lemma four_mul_le_of_mod3_eq2 {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hcp : c ∣ p + 1) : 4 * c ≤ p + 1 := by
  have h2c : 2 * c ∣ p + 1 := by
    have hodd : 2 ∣ p + 1 := by
      have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega
    exact ((Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm).mul_dvd_of_dvd_of_dvd hodd hcp
  obtain ⟨k, hk⟩ := h2c
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hc5 : 5 ≤ c := by have := hc.two_le; omega
    have h3 : 3 ∣ p := by omega
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
    omega
  have hk2 : 2 ≤ k := by omega
  nlinarith

lemma beta0_step {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hcp : c ∣ p + 1) : w3 c * beta0 p ≤ beta0 c := by
  have hbp := beta0_le_B hp.two_le
  have hw0 : (0 : ℚ) ≤ w3 c := w3_pos.le
  calc w3 c * beta0 p
      ≤ w3 c * (((p : ℚ) + 1) / ((p : ℚ) - 1)) := mul_le_mul_of_nonneg_left hbp hw0
    _ = ((1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
          rho ^ ((c + 1).factorization 3) := by unfold w3; ring
    _ ≤ beta0 c := by
        unfold beta0
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg rho_pos.le _)
        split_ifs with hmod
        · have h4c := four_mul_le_of_mod3_eq2 hc hc2 hmod hp hp2 hcp
          have hge : 4 * c - 1 ≤ p := by omega
          have hc2' : 2 ≤ c := hc.two_le
          have h4c2 : 2 ≤ 4 * c - 1 := by omega
          have hanti := B_anti h4c2 hge
          have h1c : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hanti h1c
          have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc2'
          have hcast : ((4 * c - 1 : ℕ) : ℚ) = 4 * (c : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 4 * c)]; push_cast; ring
          rw [hcast] at hmul
          have hid : (1 + 1 / (c : ℚ)) * ((4 * (c : ℚ) - 1 + 1) / (4 * (c : ℚ) - 1 - 1)) =
              (2 * (c : ℚ) + 2) / (2 * (c : ℚ) - 1) := by
            have h1 : (4 * (c : ℚ) - 1 - 1) = 2 * (2 * (c : ℚ) - 1) := by ring
            have h2 : (4 * (c : ℚ) - 1 + 1) = 4 * (c : ℚ) := by ring
            rw [h1, h2]
            have hc0 : (c : ℚ) ≠ 0 := by linarith
            have hd0 : 2 * (c : ℚ) - 1 ≠ 0 := by linarith
            field_simp
            ring
          linarith
        · exact B_step hc.two_le (two_mul_le hc hc2 hp hp2 hcp)

lemma path_bound_w3 (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, w3 p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → w3 (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, w3 p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le w3_pos (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have key : w3 q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h; have := hlt p hpP (hpq ▸ hqP); omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left; exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right; exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := fun h =>
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, w3 p
        = w3 q * ∏ p ∈ P.erase q, w3 p := (Finset.mul_prod_erase P w3 hqP).symm
      _ ≤ w3 q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' w3_pos.le
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

lemma master_lagrange {m K K' B3 : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hB3 : ∑ p ∈ P, (p + 1).factorization 3 ≤ B3)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, w3 p ≤ β p ∧ β p ≤ beta0 p)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ beta0 c → w3 c * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) * rho ^ B3 ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1; rw [h1] at this; exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound_w3 g β P.card P rfl
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le; omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = beta0 (g p)
      · rw [hsp]
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 w3_pos.le).trans
          (beta0_step hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1)
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h; exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]; field_simp; rw [pow_succ] at hcast; linarith
  have hw3_prod : ∏ p ∈ P, w3 p =
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) * rho ^ (∑ p ∈ P, (p + 1).factorization 3) := by
    unfold w3
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hrho_le : rho ^ B3 ≤ rho ^ (∑ p ∈ P, (p + 1).factorization 3) :=
    pow_le_pow_of_le_one rho_pos.le rho_le_one hB3
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  have hprod_nn : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  calc (2 : ℚ) * rho ^ B3
      = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ((∏ p ∈ P, (1 + 1 / (p : ℚ))) * rho ^ B3) := by
          rw [← mul_assoc, hEq]
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
          ((∏ p ∈ P, (1 + 1 / (p : ℚ))) * rho ^ (∑ p ∈ P, (p + 1).factorization 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrho_le hprod_nn) hfac
    _ = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, w3 p := by rw [hw3_prod]
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
          mul_le_mul_of_nonneg_left hpath hfac

lemma eq_two_pow_mul_three_pow {m : ℕ} (hm : 0 < m)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ m → c = 3) :
    ∃ a b : ℕ, m = 2 ^ a * 3 ^ b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, rfl⟩ := hpm
      have hk0 : 0 < k := Nat.pos_of_mul_pos_left hm
      have hklt : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
      obtain ⟨a, b, hk⟩ := ih k hklt hk0
        (fun c hc hc2 hck => h c hc hc2 (dvd_mul_of_dvd_right hck p))
      by_cases hp2 : p = 2
      · exact ⟨a + 1, b, by rw [hp2, hk]; ring⟩
      · have hp3 : p = 3 := h p hp hp2 (dvd_mul_right p k)
        exact ⟨a, b + 1, by rw [hp3, hk]; ring⟩

lemma three_leaf_beta0_le_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (honly3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3)
    (hnot : q ∉ ({5, 11, 17, 23, 47, 53, 71} : Finset ℕ)) :
    beta0 q ≤ 1 := by
  have hmod : q % 3 = 2 := by omega
  have hv1 : 1 ≤ (q + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h3)
  by_cases h187 : 187 ≤ q
  · unfold beta0
    rw [if_pos hmod]
    have hq' : (187 : ℚ) ≤ q := by exact_mod_cast h187
    have hpow : rho ^ ((q + 1).factorization 3) ≤ rho := by
      calc rho ^ ((q + 1).factorization 3) ≤ rho ^ 1 :=
            pow_le_pow_of_le_one rho_pos.le rho_le_one hv1
        _ = rho := pow_one rho
    have hfrac : (0 : ℚ) ≤ (2 * (q : ℚ) + 2) / (2 * (q : ℚ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    calc (2 * (q : ℚ) + 2) / (2 * (q : ℚ) - 1) * rho ^ ((q + 1).factorization 3)
        ≤ (2 * (q : ℚ) + 2) / (2 * (q : ℚ) - 1) * rho :=
          mul_le_mul_of_nonneg_left hpow hfrac
      _ ≤ 1 := by
          unfold rho
          rw [div_mul_div_comm, div_le_one (by linarith)]
          linarith
  · have hlt : q < 187 := by omega
    obtain ⟨a, b, hab⟩ := eq_two_pow_mul_three_pow (by omega : 0 < q + 1) honly3
    have ha1 : 1 ≤ a := by
      have h2d : 2 ∣ q + 1 := by
        have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2); omega
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero, one_mul] at hab
      rw [hab] at h2d
      exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h2d)
    have hb1 : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, pow_zero, mul_one] at hab
      rw [hab] at h3
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)
    have ha7 : a < 7 := by
      by_contra h; push Not at h
      have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h
      have h2 : 3 ≤ 3 ^ b := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb1
      nlinarith
    have hb5 : b < 5 := by
      by_contra h; push Not at h
      have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) h
      have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have h107 : q = 107 := by
      have hcheck : ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 5,
          1 ≤ a → 1 ≤ b → 2 ^ a * 3 ^ b < 188 →
          2 ^ a * 3 ^ b - 1 ∈ ({5, 11, 17, 23, 47, 53, 71, 107} : Finset ℕ) ∨
          ∃ d ∈ ([5, 7, 11] : List ℕ), d < 2 ^ a * 3 ^ b - 1 ∧ (2 ^ a * 3 ^ b - 1) % d = 0 := by
        decide
      have hqeq : q = 2 ^ a * 3 ^ b - 1 := by omega
      rcases hcheck a (Finset.mem_range.mpr ha7) b (Finset.mem_range.mpr hb5) ha1 hb1
          (by omega) with hm | ⟨d, hdmem, hdlt, hdmod⟩
      · rw [← hqeq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by decide) hnot
        · exact absurd (by decide) hnot
        · exact absurd (by decide) hnot
        · exact absurd (by decide) hnot
        · exact absurd (by decide) hnot
        · exact absurd (by decide) hnot
        · exact absurd (by decide) hnot
        · rfl
      · exfalso
        rw [← hqeq] at hdlt hdmod
        have hd1 : 1 < d := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
          rcases hdmem with rfl | rfl | rfl <;> norm_num
        rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h2 <;> omega
    subst h107
    unfold beta0 rho
    have hv : (107 + 1).factorization 3 = 3 := by
      have h108 : 107 + 1 = 2 ^ 2 * 3 ^ 3 := by norm_num
      rw [h108, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
      simp
    rw [hv]
    norm_num

lemma prod_le_prod_filter_pos {S F : Finset ℕ} {f : ℕ → ℚ}
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hle1 : ∀ x ∈ S, x ∉ F → f x ≤ 1)
    (hF1 : ∀ x ∈ F, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ F, f x := by
  have h1 : ∏ x ∈ S, f x = (∏ x ∈ S ∩ F, f x) * (∏ x ∈ S \ F, f x) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h2 : ∏ x ∈ S \ F, f x ≤ 1 :=
    Finset.prod_le_one (fun x hx => hf0 x (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hle1 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)
  have h3 : ∏ x ∈ S ∩ F, f x ≤ ∏ x ∈ F, f x := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right : S ∩ F ⊆ F)]
    have hnn : 0 ≤ ∏ x ∈ S ∩ F, f x :=
      Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_inter.mp hx).1
    have hge1 : 1 ≤ ∏ x ∈ F \ (S ∩ F), f x :=
      Finset.one_le_prod fun x hx => hF1 x (Finset.mem_sdiff.mp hx).1
    nlinarith
  have hnn : 0 ≤ ∏ x ∈ S ∩ F, f x :=
    Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_inter.mp hx).1
  rw [h1]
  calc (∏ x ∈ S ∩ F, f x) * (∏ x ∈ S \ F, f x)
      ≤ (∏ x ∈ S ∩ F, f x) * 1 := mul_le_mul_of_nonneg_left h2 hnn
    _ = ∏ x ∈ S ∩ F, f x := mul_one _
    _ ≤ ∏ x ∈ F, f x := h3


def validWit9 (c : ℕ) (allowed forbid : List ℕ) (k : ℕ) (w : ℕ × ℕ) : Bool :=
  let p := 2 * k * c - 1
  if w.1 == 0 then decide (p ∈ allowed)
  else if w.1 == 1 then decide (1 < w.2 ∧ w.2 < p ∧ p % w.2 = 0)
  else if w.1 == 2 then decide (5 ≤ w.2 ∧ w.2 < c ∧ w.2.Prime ∧ (p + 1) % w.2 = 0)
  else if w.1 == 3 then decide (w.2 ∈ forbid ∧ w.2.Prime ∧ w.2 ≠ 2 ∧ w.2 ≠ 3 ∧ (p + 1) % w.2 = 0)
  else if w.1 == 5 then decide ((p + 1) % 9 = 0)
  else decide (p ∈ forbid)

def allWits9 (c : ℕ) (allowed forbid : List ℕ) (wits : List (ℕ × ℕ)) : Bool :=
  (List.range wits.length).all (fun i => validWit9 c allowed forbid (i + 1) (wits.getD i (0, 0)))

lemma child_case_wit9 {c : ℕ} {allowed forbid : List ℕ} {wits : List (ℕ × ℕ)}
    (hdec : allWits9 c allowed forbid wits = true)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcp : c ∣ p + 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hnotf : p ∉ forbid) (hno9 : ¬ 9 ∣ p + 1)
    (hleast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → c ≤ r)
    (hndvd : ∀ r ∈ forbid, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ∣ p + 1) :
    p ∈ allowed ∨ 2 * (wits.length + 1) * c - 1 ≤ p := by
  have h2c : 2 * c ∣ p + 1 := by
    have hodd : 2 ∣ p + 1 := by
      have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2); omega
    exact ((Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm).mul_dvd_of_dvd_of_dvd hodd hcp
  obtain ⟨k, hk⟩ := h2c
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  by_cases hkm : k - 1 < wits.length
  · left
    have hpeq : p = 2 * ((k - 1) + 1) * c - 1 := by
      have : 2 * ((k - 1) + 1) * c = 2 * c * k := by rw [Nat.sub_add_cancel hk1]; ring
      omega
    have hv := (List.all_eq_true.mp hdec) (k - 1) (List.mem_range.mpr hkm)
    unfold validWit9 at hv
    set w := wits.getD (k - 1) (0, 0)
    by_cases h0 : w.1 == 0
    · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hv; rwa [hpeq]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases h1 : w.1 == 1
      · simp only [h1, ↓reduceIte, decide_eq_true_eq] at hv
        exfalso; rw [← hpeq] at hv
        have hdvd : w.2 ∣ p := Nat.dvd_of_mod_eq_zero hv.2.2
        rcases hp.eq_one_or_self_of_dvd w.2 hdvd with h1' | hp' <;> omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv
        by_cases h2 : w.1 == 2
        · simp only [h2, ↓reduceIte, decide_eq_true_eq] at hv
          exfalso
          have hdvd : w.2 ∣ p + 1 := by rw [hpeq]; exact Nat.dvd_of_mod_eq_zero hv.2.2.2
          have hle := hleast w.2 hv.2.2.1 (by omega) (by omega) hdvd; omega
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hv
          by_cases h3 : w.1 == 3
          · simp only [h3, ↓reduceIte, decide_eq_true_eq] at hv
            exfalso
            have hdvd : w.2 ∣ p + 1 := by rw [hpeq]; exact Nat.dvd_of_mod_eq_zero hv.2.2.2.2
            exact hndvd w.2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hdvd
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hv
            by_cases h5 : w.1 == 5
            · simp only [h5, ↓reduceIte, decide_eq_true_eq] at hv
              exfalso
              exact hno9 (by rw [hpeq]; exact Nat.dvd_of_mod_eq_zero hv)
            · simp only [h5, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hv
              exfalso; exact hnotf (hpeq ▸ hv)
  · right
    have hkle : wits.length + 1 ≤ k := by omega
    have : 2 * (wits.length + 1) * c ≤ 2 * c * k := by nlinarith
    omega

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  refine ⟨10, ?_⟩
  intro Q hQ
  dsimp only
  set b := ∑ p ∈ Q, (p + 1).factorization 2
  intro hodd hv3 hsum3 E0
  exfalso
  have hP : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hQ p hp).1, fun h => (hQ p hp).2 (by simp [h])⟩
  have hnotR : ∀ r ∈ ([3, 5, 19, 23, 137, 547] : List ℕ), r ∉ Q := by
    intro r hr hm
    have hrf := (hQ r hm).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hrf (by decide)
  have hnotf : ∀ p ∈ Q, p ∉ ([3, 5, 19, 23, 137, 547] : List ℕ) := fun p hp hm => hnotR p hm hp
  have hE : (2 ^ (b + 10) + 1) * 2 ^ 11 * ∏ p ∈ Q, (p + 1) =
      2 ^ ((b + 10) + 1) * 1539 * ∏ p ∈ Q, p := by
    have h1 : 2 ^ ((b + 10) + 1) = 2 ^ 11 * 2 ^ b := by rw [← pow_add]; congr 1; omega
    rw [h1]
    have := congrArg (· * 2 ^ 11) E0
    linarith
  have hK : ∀ c : ℕ, c.Prime → c ∣ 1539 → c ∈ ({3, 19} : Finset ℕ) := by
    intro c hc hd
    rw [show (1539 : ℕ) = 3 ^ 4 * 19 by norm_num] at hd
    rcases hc.dvd_mul.mp hd with h | h
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 19)).mp h]
  have h19seed : 19 ∣ 2 ^ (b + 10) + 1 := by
    have h9 : 9 ∣ b + 10 := by
      have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : b + 10 ≠ 0)).mpr
        (by omega : 2 ≤ (b + 10).factorization 3)
      simpa using this
    have hmod18 : (b + 10) % (2 * 9) = 9 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.odd_multiple_mod
        (by decide) hodd h9
    exact (by decide : 19 ∣ 2 ^ 9 + 1).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hmod18)
  have hno19 : ∀ p ∈ Q, ¬ 19 ∣ p + 1 := by
    have hp19 : Nat.Prime 19 := by norm_num
    have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
    have hd : ∀ p ∈ Q, p + 1 ≠ 0 := fun _ _ => by omega
    have hv := congrArg (fun x : ℕ => x.factorization 19) E0
    rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hd),
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hnq),
      Nat.factorization_mul (by positivity) (by norm_num),
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hd, Nat.factorization_prod_apply hnq] at hv
    have h2z : (2 ^ b).factorization 19 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => (by decide : ¬ 19 ∣ 2) (hp19.dvd_of_dvd_pow h))
    have h1539 : (1539 : ℕ).factorization 19 = 1 := by
      rw [show (1539 : ℕ) = 3 ^ 4 * 19 ^ 1 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow hp19,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 19 ∣ 3 ^ 4)]; simp
    have hq0 : ∑ q ∈ Q, q.factorization 19 = 0 := Finset.sum_eq_zero fun q hq =>
      Nat.factorization_eq_zero_of_not_dvd fun h =>
        hnotR 19 (by decide) (((Nat.prime_dvd_prime_iff_eq hp19 (hP q hq).1).mp h) ▸ hq)
    have hseed1 : 1 ≤ (2 ^ (b + 10) + 1).factorization 19 :=
      hp19.factorization_pos_of_dvd (by positivity) h19seed
    rw [h2z, h1539, hq0] at hv
    intro p hp hdiv
    have hp1 : 1 ≤ (p + 1).factorization 19 := hp19.factorization_pos_of_dvd (by omega) hdiv
    have hle := Finset.single_le_sum (f := fun q => (q + 1).factorization 19) (fun _ _ => Nat.zero_le _) hp
    omega
  have hno9 : ∀ p ∈ Q, ¬ 9 ∣ p + 1 := by
    intro p hp h9
    have h2 : 2 ≤ (p + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h9)
    have hle := Finset.single_le_sum (f := fun q => (q + 1).factorization 3) (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨S1, -, -, -, -, -, -, -⟩ := facts hP hK hE
  have hndvd_f : ∀ p ∈ Q, ∀ r ∈ ([3, 5, 19, 23, 137, 547] : List ℕ), r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ∣ p + 1 := by
    intro p hp r hr hrp hr2 hr3 hd
    by_cases hr19 : r = 19
    · exact hno19 p hp (hr19 ▸ hd)
    · exact hnotR r hr (S1 r hrp hr2 (by simp [hr3, hr19]) p hp hd)

  let β : ℕ → ℚ := fun p => if p = 7 then 64 / 51 else if p = 11 then 35712 / 32125 else if p = 13 then 56 / 51 else if p = 31 then 256 / 243 else if p = 41 then 3472 / 3375 else if p = 43 then 264 / 257 else if p = 61 then 248 / 243 else if p = 127 then 320 / 317 else beta0 p
  have b7 : β 7 = 64 / 51 := by simp [β]
  have b11 : β 11 = 35712 / 32125 := by simp [β]
  have b13 : β 13 = 56 / 51 := by simp [β]
  have b31 : β 31 = 256 / 243 := by simp [β]
  have b41 : β 41 = 3472 / 3375 := by simp [β]
  have b43 : β 43 = 264 / 257 := by simp [β]
  have b61 : β 61 = 248 / 243 := by simp [β]
  have b127 : β 127 = 320 / 317 := by simp [β]
  have bdef : ∀ p, p ∉ ({7, 11, 13, 31, 41, 43, 61, 127} : Finset ℕ) → β p = beta0 p := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    simp [β, h0, h1, h2, h3, h4, h5, h6, h7]
  have hf7 : (7 + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hf11 : (11 + 1).factorization 3 = 1 := by
    rw [show 11 + 1 = 4 * 3 ^ 1 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4)]; simp
  have hf13 : (13 + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hf31 : (31 + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hf41 : (41 + 1).factorization 3 = 1 := by
    rw [show 41 + 1 = 14 * 3 ^ 1 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 14)]; simp
  have hf43 : (43 + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hf61 : (61 + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hf127 : (127 + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hB : ∀ p ∈ Q, w3 p ≤ β p ∧ β p ≤ beta0 p := by
    intro p hp; by_cases h : p ∈ ({7, 11, 13, 31, 41, 43, 61, 127} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [b7]; unfold w3 beta0 rho; rw [hf7]; norm_num
      · rw [b11]; unfold w3 beta0 rho; rw [hf11]; norm_num
      · rw [b13]; unfold w3 beta0 rho; rw [hf13]; norm_num
      · rw [b31]; unfold w3 beta0 rho; rw [hf31]; norm_num
      · rw [b41]; unfold w3 beta0 rho; rw [hf41]; norm_num
      · rw [b43]; unfold w3 beta0 rho; rw [hf43]; norm_num
      · rw [b61]; unfold w3 beta0 rho; rw [hf61]; norm_num
      · rw [b127]; unfold w3 beta0 rho; rw [hf127]; norm_num
    · rw [bdef p h]; exact ⟨w3_le_beta0 (hP p hp).1.two_le, le_rfl⟩
  have hbeta_cut : ∀ p ∈ Q, ∀ cut : ℕ, 2 ≤ cut → cut ≤ p → β p ≤ ((cut : ℚ) + 1) / ((cut : ℚ) - 1) :=
    fun p hp cut hcut hle => ((hB p hp).2.trans (beta0_le_B (hP p hp).1.two_le)).trans (B_anti hcut hle)
  have hstep_ok : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 19} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ beta0 c → w3 c * β p ≤ β c := by
    intro p hp c hc hcp hleast hne
    have hcmem : c ∈ ({7, 11, 13, 31, 41, 43, 61, 127} : Finset ℕ) := by by_contra hnot; exact hne (bdef c hnot)
    have hleast' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → c ≤ r := fun r hr hr2 hr3 hd =>
      hleast r hr hr2 (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hr3, fun h => hno19 p hp (h ▸ hd)⟩) hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcmem
    rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hch := child_case_wit9 (c := 7) (allowed := [13, 41, 83, 97])
        (forbid := [3, 5, 19, 23, 137, 547])
        (wits := [(0, 0), (1, 3), (0, 0), (1, 5), (1, 3), (0, 0), (0, 0), (1, 3), (1, 5)])
        (by decide) (hP p hp).1 (hP p hp).2 hcp
        (by norm_num) (by norm_num) (hnotf p hp) (hno9 p hp) hleast' (hndvd_f p hp)
      rw [b7]; unfold w3 rho; rw [hf7]
      rcases hch with hm | hcut
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · rw [b13]; norm_num
        · rw [b41]; norm_num
        · have hle := (hB 83 hp).2
          have hv : (83 + 1).factorization 3 = 1 := by
            rw [show 83 + 1 = 28 * 3 ^ 1 by norm_num,
              Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_three,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 28)]; simp
          unfold beta0 rho at hle; rw [hv] at hle; norm_num at hle ⊢; linarith
        · have hle := hbeta_cut 97 hp 97 (by norm_num) le_rfl; norm_num at hle ⊢; linarith
      · have hle := hbeta_cut p hp 139 (by norm_num) (by norm_num at hcut; omega)
        norm_num at hle ⊢; linarith
    · have hch := child_case_wit9 (c := 11) (allowed := [43, 131])
        (forbid := [3, 5, 19, 23, 137, 547])
        (wits := [(1, 3), (0, 0), (1, 5), (1, 3), (2, 5), (0, 0), (1, 3)])
        (by decide) (hP p hp).1 (hP p hp).2 hcp
        (by norm_num) (by norm_num) (hnotf p hp) (hno9 p hp) hleast' (hndvd_f p hp)
      rw [b11]; unfold w3 rho; rw [hf11]
      rcases hch with hm | hcut
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · rw [b43]; norm_num
        · have hle := (hB 131 hp).2
          have hv : (131 + 1).factorization 3 = 1 := by
            rw [show 131 + 1 = 44 * 3 ^ 1 by norm_num,
              Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_three,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 44)]; simp
          unfold beta0 rho at hle; rw [hv] at hle; norm_num at hle ⊢; linarith
      · have hle := hbeta_cut p hp 175 (by norm_num) (by norm_num at hcut; omega)
        norm_num at hle ⊢; linarith
    · have hch := child_case_wit9 (c := 13) (allowed := [103])
        (forbid := [3, 5, 19, 23, 137, 547])
        (wits := [(1, 5), (1, 3), (1, 7), (0, 0), (1, 3), (1, 5), (2, 7)])
        (by decide) (hP p hp).1 (hP p hp).2 hcp
        (by norm_num) (by norm_num) (hnotf p hp) (hno9 p hp) hleast' (hndvd_f p hp)
      rw [b13]; unfold w3 rho; rw [hf13]
      rcases hch with hm | hcut
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        have hle := hbeta_cut 103 hp 103 (by norm_num) le_rfl; norm_num at hle ⊢; linarith
      · have hle := hbeta_cut p hp 207 (by norm_num) (by norm_num at hcut; omega)
        norm_num at hle ⊢; linarith
    · have hch := child_case_wit9 (c := 31) (allowed := [61])
        (forbid := [3, 5, 19, 23, 137, 547])
        (wits := [(0, 0), (1, 3), (1, 5), (1, 13), (1, 3), (1, 7), (2, 7)])
        (by decide) (hP p hp).1 (hP p hp).2 hcp
        (by norm_num) (by norm_num) (hnotf p hp) (hno9 p hp) hleast' (hndvd_f p hp)
      rw [b31]; unfold w3 rho; rw [hf31]
      rcases hch with hm | hcut
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        rw [b61]; norm_num
      · have hle := hbeta_cut p hp 495 (by norm_num) (by norm_num at hcut; omega)
        norm_num at hle ⊢; linarith
    · have hch := child_case_wit9 (c := 41) (allowed := [163])
        (forbid := [3, 5, 19, 23, 137, 547])
        (wits := [(1, 3), (0, 0), (1, 5)])
        (by decide) (hP p hp).1 (hP p hp).2 hcp
        (by norm_num) (by norm_num) (hnotf p hp) (hno9 p hp) hleast' (hndvd_f p hp)
      rw [b41]; unfold w3 rho; rw [hf41]
      rcases hch with hm | hcut
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        have hle := hbeta_cut 163 hp 163 (by norm_num) le_rfl; norm_num at hle ⊢; linarith
      · have hle := hbeta_cut p hp 327 (by norm_num) (by norm_num at hcut; omega)
        norm_num at hle ⊢; linarith
    · have hch := child_case_wit9 (c := 43) (allowed := [257])
        (forbid := [3, 5, 19, 23, 137, 547])
        (wits := [(1, 5), (1, 3), (0, 0), (1, 7), (1, 3)])
        (by decide) (hP p hp).1 (hP p hp).2 hcp
        (by norm_num) (by norm_num) (hnotf p hp) (hno9 p hp) hleast' (hndvd_f p hp)
      rw [b43]; unfold w3 rho; rw [hf43]
      rcases hch with hm | hcut
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        have hle := (hB 257 hp).2
        have hv : (257 + 1).factorization 3 = 1 := by
          rw [show 257 + 1 = 86 * 3 ^ 1 by norm_num,
            Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 86)]; simp
        unfold beta0 rho at hle; rw [hv] at hle; norm_num at hle ⊢; linarith
      · have hle := hbeta_cut p hp 515 (by norm_num) (by norm_num at hcut; omega)
        norm_num at hle ⊢; linarith
    · have hch := child_case_wit9 (c := 61) (allowed := [487])
        (forbid := [3, 5, 19, 23, 137, 547])
        (wits := [(1, 11), (1, 3), (1, 5), (0, 0)])
        (by decide) (hP p hp).1 (hP p hp).2 hcp
        (by norm_num) (by norm_num) (hnotf p hp) (hno9 p hp) hleast' (hndvd_f p hp)
      rw [b61]; unfold w3 rho; rw [hf61]
      rcases hch with hm | hcut
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        have hle := hbeta_cut 487 hp 487 (by norm_num) le_rfl; norm_num at hle ⊢; linarith
      · have hle := hbeta_cut p hp 609 (by norm_num) (by norm_num at hcut; omega)
        norm_num at hle ⊢; linarith
    · have hch := child_case_wit9 (c := 127) (allowed := [761])
        (forbid := [3, 5, 19, 23, 137, 547])
        (wits := [(1, 11), (1, 3), (0, 0), (1, 5)])
        (by decide) (hP p hp).1 (hP p hp).2 hcp
        (by norm_num) (by norm_num) (hnotf p hp) (hno9 p hp) hleast' (hndvd_f p hp)
      rw [b127]; unfold w3 rho; rw [hf127]
      rcases hch with hm | hcut
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        have hle := (hB 761 hp).2
        have hv : (761 + 1).factorization 3 = 1 := by
          rw [show 761 + 1 = 254 * 3 ^ 1 by norm_num,
            Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 254)]; simp
        unfold beta0 rho at hle; rw [hv] at hle; norm_num at hle ⊢; linarith
      · have hle := hbeta_cut p hp 1269 (by norm_num) (by norm_num at hcut; omega)
        norm_num at hle ⊢; linarith
  obtain ⟨L, hLP, hLleaf, hmain⟩ :=
    master_lagrange (N := ({3, 19} : Finset ℕ)) hP hK (by norm_num) hE (le_of_eq hsum3) β hB hstep_ok
  let L3 := L.filter (fun q => 3 ∣ q + 1)
  let LM := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hsplit : ∏ q ∈ L, β q = (∏ q ∈ L3, β q) * (∏ q ∈ LM, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hL3_card : L3.card ≤ 1 := by
    have h1 : L3.card = ∑ _q ∈ L3, (1 : ℕ) := by simp
    have h2 : ∑ _q ∈ L3, (1 : ℕ) ≤ ∑ q ∈ L3, (q + 1).factorization 3 :=
      Finset.sum_le_sum fun q hq =>
        Nat.prime_three.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hq).2
    have h3 : ∑ q ∈ L3, (q + 1).factorization 3 ≤ ∑ p ∈ Q, (p + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset ((Finset.filter_subset _ L).trans hLP)
    omega
  have hL3_bound : ∏ q ∈ L3, β q ≤ 35712 / 32125 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL3_card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; norm_num
    · obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp h1
      rw [hqeq, Finset.prod_singleton]
      have hqL3 : q ∈ L3 := by rw [hqeq]; simp
      obtain ⟨hqL, hq3d⟩ := Finset.mem_filter.mp hqL3
      have hqQ := hLP hqL
      by_cases hq11 : q = 11
      · rw [hq11, b11]
      · have honly3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := fun c hc hc2 hd => by
          have hm := hLleaf q hqL c hc hc2 hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · rfl
          · exact absurd hd (hno19 q hqQ)
        obtain ⟨u, v, huv⟩ := eq_two_pow_mul_three_pow (by omega : 0 < q + 1) honly3
        have hv1 : v = 1 := by
          have hge1 : 1 ≤ v := by
            by_contra hlt
            have hv0 : v = 0 := by omega
            rw [hv0, pow_zero, mul_one] at huv
            exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (huv ▸ hq3d))
          have hle1 : v ≤ 1 := by
            by_contra hgt
            have h9 : 9 ∣ q + 1 := by
              rw [huv]
              exact dvd_mul_of_dvd_right ((show 9 = 3 ^ 2 by norm_num) ▸ Nat.pow_dvd_pow 3 (by omega)) _
            exact hno9 q hqQ h9
          omega
        have hu1 : 1 ≤ u := by
          have h2d : 2 ∣ q + 1 := by
            have := Nat.odd_iff.mp ((hP q hqQ).1.odd_of_ne_two (hP q hqQ).2); omega
          by_contra hlt
          have hu0 : u = 0 := by omega
          rw [hu0, hv1, pow_zero, pow_one, one_mul] at huv
          omega
        have hu4 : 4 ≤ u := by
          by_contra hlt
          interval_cases u
          · rw [hv1] at huv; exact hnotR 5 (by decide) ((show q = 5 by omega) ▸ hqQ)
          · rw [hv1] at huv; exact hq11 (by omega)
          · rw [hv1] at huv; exact hnotR 23 (by decide) ((show q = 23 by omega) ▸ hqQ)
        have hq47 : 47 ≤ q := by
          have : 16 ≤ 2 ^ u := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu4
          rw [hv1, pow_one] at huv
          omega
        have hmod : q % 3 = 2 := by omega
        have hvq : 1 ≤ (q + 1).factorization 3 :=
          Nat.prime_three.factorization_pos_of_dvd (by omega) hq3d
        have hpow : rho ^ ((q + 1).factorization 3) ≤ rho := by
          calc rho ^ ((q + 1).factorization 3) ≤ rho ^ 1 :=
                pow_le_pow_of_le_one rho_pos.le rho_le_one hvq
            _ = rho := pow_one rho
        have hq' : (47 : ℚ) ≤ q := by exact_mod_cast hq47
        have hfrac : (2 * (q : ℚ) + 2) / (2 * (q : ℚ) - 1) ≤ (2 * 47 + 2) / (2 * 47 - 1) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hle0 : beta0 q ≤ ((2 * 47 + 2) / (2 * 47 - 1)) * rho := by
          unfold beta0; rw [if_pos hmod]
          calc (2 * (q : ℚ) + 2) / (2 * (q : ℚ) - 1) * rho ^ ((q + 1).factorization 3)
              ≤ (2 * (q : ℚ) + 2) / (2 * (q : ℚ) - 1) * rho :=
                mul_le_mul_of_nonneg_left hpow (div_nonneg (by linarith) (by linarith))
            _ ≤ ((2 * 47 + 2) / (2 * 47 - 1)) * rho :=
                mul_le_mul_of_nonneg_right hfrac rho_pos.le
        have hle := (hB q hqQ).2.trans hle0
        unfold rho at hle; norm_num at hle ⊢; linarith
  have hLM_mers : ∀ q ∈ LM, ∃ k, q + 1 = 2 ^ k := by
    intro q hq; obtain ⟨hqL, hqnot3⟩ := Finset.mem_filter.mp hq
    apply two_pow_of_no_odd_prime; intro c hc hc2 hcd
    have hm := hLleaf q hqL c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hqnot3 hcd
    · exact hno19 q (hLP hqL) hcd
  have hLM_bound : ∏ q ∈ LM, β q ≤ (64 / 51 : ℚ) * (256 / 243) * (320 / 317) * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun q => if q = 3 then 1 else β q
    have h3LM : 3 ∉ LM := fun h => hnotR 3 (by decide) (hLP (Finset.mem_filter.mp h).1)
    have hEqLM : ∏ q ∈ LM, β q = ∏ q ∈ LM, β' q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq3 : q ≠ 3 := fun h => h3LM (h ▸ hq)
      simp [β', hq3]
    have hMb := mersenne_bound β' LM
      (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1) hLM_mers
      (fun q hq => by
        have hq3 : q ≠ 3 := fun h => h3LM (h ▸ hq)
        have hqP := hLP (Finset.mem_filter.mp hq).1
        have hβeq : β' q = β q := by simp [β', hq3]
        rw [hβeq]; exact ⟨lt_of_lt_of_le w3_pos (hB q hqP).1, (hB q hqP).2.trans (beta0_le_B (hP q hqP).1.two_le)⟩)
    have hβ'3 : β' 3 = 1 := by simp [β']
    have hβ'7 : β' 7 = 64 / 51 := by simp [β', b7]
    have hβ'31 : β' 31 = 256 / 243 := by simp [β', b31]
    have hβ'127 : β' 127 = 320 / 317 := by simp [β', b127]
    rw [hEqLM]
    have hle := hMb ⟨by rw [hβ'3], by rw [hβ'7]; norm_num, by rw [hβ'31]; norm_num, by rw [hβ'127]; norm_num⟩
    rw [hβ'3, hβ'7, hβ'31, hβ'127] at hle
    linarith
  have hLM_nn : (0 : ℚ) ≤ ∏ q ∈ LM, β q := Finset.prod_nonneg fun q hq => le_trans w3_pos.le (hB q (hLP (Finset.mem_filter.mp hq).1)).1
  have hL3_nn : (0 : ℚ) ≤ ∏ q ∈ L3, β q := Finset.prod_nonneg fun q hq => le_trans w3_pos.le (hB q (hLP (Finset.mem_filter.mp hq).1)).1
  have hL_bound : ∏ q ∈ L, β q ≤ (35712 / 32125 : ℚ) * ((64 / 51) * (256 / 243) * (320 / 317) * (2048 / 2047)) := by
    rw [hsplit]; exact mul_le_mul hL3_bound hLM_bound hLM_nn (by norm_num)
  have h2a : (1 : ℚ) + 1 / (2 : ℚ) ^ (b + 10) ≤ 1025 / 1024 := by
    have hpow : (1024 : ℚ) ≤ (2 : ℚ) ^ (b + 10) := by
      have : (2 : ℕ) ^ 10 ≤ 2 ^ (b + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (1024 : ℕ) ≤ 2 ^ (b + 10) := by simpa using this
      exact_mod_cast this
    have hinv : 1 / (2 : ℚ) ^ (b + 10) ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hfac_bound : (1 + 1 / (2 : ℚ) ^ (b + 10)) * ((2 ^ 11 : ℚ) / 1539) ≤ (1025 / 1024) * ((2 ^ 11 : ℚ) / 1539) :=
    mul_le_mul_of_nonneg_right h2a (by norm_num)
  have hL_nn : (0 : ℚ) ≤ ∏ q ∈ L, β q := by rw [hsplit]; exact mul_nonneg hL3_nn hLM_nn
  have htot := mul_le_mul hfac_bound hL_bound hL_nn (by norm_num)
  unfold rho at hmain
  norm_num at htot hmain ⊢
  linarith

end Proof40581H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 :=
  Proof40581H3.h3
