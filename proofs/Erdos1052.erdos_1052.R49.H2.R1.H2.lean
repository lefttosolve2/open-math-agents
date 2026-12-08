import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1
import Mathlib

/-!
# Kernel-checked elimination of the phantom case `z = 65537`, `v_2(v_2(n)) = 4`

Proves `OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H2`: no unitary perfect number `n` has `z = 65537`
as its unique repeated odd prime factor together with `padicValNat 2 (padicValNat 2 n) = 4`.

Proof architecture:
1. Unitary-divisor balance and valuations: writing `a = padicValNat 2 n`, `e = n.factorization z`,
   and `P = (n.primeFactors.erase 2).erase z`, we show `a = 16` or `48 ≤ a`, `z ∣ 2 ^ a + 1`,
   `∑ p ∈ P, (p + 1).factorization 2 = a`, and `1 + ∑ p ∈ P, (p + 1).factorization z ≤ e`.
2. Graham path-bound framework and tail bounds: letting `g p` be the least odd prime `≠ z`
   dividing `p + 1` (or `0`), every root `g p = 0` in `P` lies either in the explicit `27`-element
   root set `R₀` (using kernel-checked composite divisors for `2 ^ k - 1`, `2 ^ (2 * m) * z - 1`,
   `2 ^ (2 * m + 1) * z ^ 2 - 1`, `2 ^ (2 * m) * z ^ 3 - 1`, and `2 ^ (2 * m + 1) * z ^ 4 - 1`)
   or in six geometric tails whose combined `B`-product is bounded by `tailNum / tailDen`.
3. Parity of `e`: if `e` were odd then `3 ∣ z ^ e + 1`, forcing `3 ∈ P` with no `p ∈ P` having
   `p % 3 = 2`, which contradicts the lower bound on `∏ p ∈ P, (p + 1) / p`. Hence `e % 2 = 0`.
4. Certified branch-and-bound refutation: a unified pure-`Bool` verifier `checkCert` with dynamic
   `v_2`/`v_z` lower bounds eliminates all three regimes (`a = 16`, `48 ≤ a ∧ e = 2`, and
   `48 ≤ a ∧ 4 ≤ e`) via `decide +kernel`, yielding `False`.
-/

namespace OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H2

open Finset
open scoped BigOperators

private def zVal : ℕ := 65537

private lemma zVal_prime : Nat.Prime zVal := by unfold zVal; norm_num

private lemma zVal_ne_two : zVal ≠ 2 := by decide

private lemma zVal_ge_four : 4 ≤ zVal := by decide

private lemma zVal_sq_ge_four : 4 ≤ zVal ^ 2 := by unfold zVal; norm_num

private lemma prod_primeFactors_pow_self {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma one_le_prod_rat {α : Type*} (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := h a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma coprime_two_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : Nat.Coprime 2 q :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm

private lemma contains_eq_false_iff {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    (l.contains a = false) ↔ a ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

private lemma frac_mono_rat {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (x + 1) ≤ y / (y + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma mul_lt_two_rat {x y : ℚ} (hx0 : 0 < x) (hx1 : x < 1) (hy1 : y < 1) :
    2 * x * y < 2 := by
  nlinarith

private lemma zVal_dvd_two_pow_odd_mul_add_one :
    ∀ k : ℕ, zVal ∣ 2 ^ (16 * (2 * k + 1)) + 1 := by
  intro k
  induction k with
  | zero =>
    unfold zVal
    norm_num
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    have hstep : 2 ^ (16 * (2 * (k + 1) + 1)) + 1 =
        2 ^ 32 * (2 ^ (16 * (2 * k + 1)) + 1) - (2 ^ 32 - 1) := by
      have hpow : 2 ^ (16 * (2 * (k + 1) + 1)) = 2 ^ 32 * 2 ^ (16 * (2 * k + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hge : 2 ^ 32 - 1 ≤ 2 ^ 32 * (2 ^ (16 * (2 * k + 1)) + 1) := by
        have hpos : 1 ≤ 2 ^ (16 * (2 * k + 1)) + 1 := Nat.succ_pos _
        have := Nat.mul_le_mul_left (2 ^ 32) hpos
        omega
      omega
    have hdiv32 : zVal ∣ 2 ^ 32 - 1 := by unfold zVal; decide
    rcases hdiv32 with ⟨d, hd⟩
    refine ⟨2 ^ 32 * c - d, ?_⟩
    have hle : d ≤ 2 ^ 32 * c := by
      have h1 : zVal * d = 2 ^ 32 - 1 := hd.symm
      have h2 : zVal * (2 ^ 32 * c) = 2 ^ 32 * (2 ^ (16 * (2 * k + 1)) + 1) := by
        calc zVal * (2 ^ 32 * c) = 2 ^ 32 * (zVal * c) := by ring
          _ = 2 ^ 32 * (2 ^ (16 * (2 * k + 1)) + 1) := by rw [← hc]
      have h3 : 2 ^ 32 - 1 ≤ 2 ^ 32 * (2 ^ (16 * (2 * k + 1)) + 1) := by
        have hpos : 1 ≤ 2 ^ (16 * (2 * k + 1)) + 1 := Nat.succ_pos _
        have := Nat.mul_le_mul_left (2 ^ 32) hpos
        omega
      have h4 : zVal * d ≤ zVal * (2 ^ 32 * c) := by omega
      exact Nat.le_of_mul_le_mul_left h4 zVal_prime.pos
    rw [hstep, Nat.mul_sub_left_distrib, ← hd]
    have h2 : zVal * (2 ^ 32 * c) = 2 ^ 32 * (2 ^ (16 * (2 * k + 1)) + 1) := by
      calc zVal * (2 ^ 32 * c) = 2 ^ 32 * (zVal * c) := by ring
        _ = 2 ^ 32 * (2 ^ (16 * (2 * k + 1)) + 1) := by rw [← hc]
    omega

/- Section 1: Unitary perfect product identity and basic structural facts -/

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := hn
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private lemma two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  by_contra h2not
  have h2ndvd : ¬ 2 ∣ n := fun hd => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have hne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hbal
    simp at hbal
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard_le1 : n.primeFactors.card ≤ 1 := by
    by_contra hge2
    have h4 : 2 ^ 2 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)).trans hdvd
    have h2 : 2 ∣ n := by rcases h4 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    exact h2ndvd h2
  have hcard1 : n.primeFactors.card = 1 := by
    have := Finset.card_pos.mpr hpf_ne
    omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hn_eq : n = p ^ n.factorization p := by
    have hself := prod_primeFactors_pow_self hpos.ne'
    rw [hp_eq, Finset.prod_singleton] at hself
    exact hself.symm
  rw [hp_eq, Finset.prod_singleton] at hbal
  have hpe : p ^ n.factorization p = 1 := by rw [← hn_eq] at hbal ⊢; omega
  exact hne1 (hn_eq.trans hpe)

/- Section 2: Graham path bound, tail bounds, and classification of roots -/

private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private lemma B_pos {p : ℕ} (hp : 2 ≤ p) : 0 < B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

private lemma one_le_B {p : ℕ} (hp : 2 ≤ p) : 1 ≤ B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [one_le_div (by linarith)]
  linarith

private lemma one_add_le_B {p : ℕ} (hp : 2 ≤ p) : ((p : ℚ) + 1) / (p : ℚ) ≤ B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_anti {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : B q ≤ B p := by
  dsimp only [B]
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (((c : ℚ) + 1) / (c : ℚ)) * B p ≤ B c := by
  dsimp only [B]
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hp
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private lemma path_bound (g : ℕ → ℕ) (S : Finset ℕ)
    (hge2 : ∀ p ∈ S, 2 ≤ p)
    (hstep : ∀ p ∈ S, g p ∈ S → 2 * g p ≤ p + 1)
    (hinj : ∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p') :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ q ∈ S.filter (fun q => g q ∉ S), B q := by
  classical
  let A := S.filter (fun p => g p ∈ S)
  let I := A.image g
  let W : ℕ → ℚ := fun p => ((p : ℚ) + 1) / (p : ℚ)
  have hI_sub : I ⊆ S := by
    rintro _ h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2
  have hInjOn : Set.InjOn g (A : Set ℕ) := fun p hp q hq eq =>
    hinj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hp).2 eq
  have hW_pos : ∀ p ∈ S, 0 ≤ W p := fun p hp => by
    dsimp only [W]
    have : (2 : ℚ) ≤ p := by exact_mod_cast hge2 p hp
    positivity
  have hB_pos : ∀ p ∈ S, 0 < B p := fun p hp => B_pos (hge2 p hp)
  have hedges : (∏ q ∈ I, W q) * (∏ p ∈ A, B p) ≤ ∏ q ∈ I, B q := by
    rw [show I = A.image g from rfl, Finset.prod_image hInjOn, Finset.prod_image hInjOn,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => mul_nonneg (hW_pos _ (Finset.mem_filter.mp hp).2)
      (hB_pos p (Finset.mem_filter.mp hp).1).le) ?_
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hgpS := (Finset.mem_filter.mp hp).2
    exact B_step (hge2 (g p) hgpS) (hstep p hpS hgpS)
  have hends : ∏ p ∈ S \ I, W p ≤ ∏ p ∈ S \ I, B p :=
    Finset.prod_le_prod (fun p hp => hW_pos p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => one_add_le_B (hge2 p (Finset.mem_sdiff.mp hp).1))
  have hE := mul_le_mul hends hedges
    (mul_nonneg (Finset.prod_nonneg fun p hp => hW_pos p (hI_sub hp))
      (Finset.prod_nonneg fun p hp => (hB_pos p (Finset.mem_filter.mp hp).1).le))
    (Finset.prod_nonneg fun p hp => (hB_pos p (Finset.mem_sdiff.mp hp).1).le)
  rw [← mul_assoc, Finset.prod_sdiff hI_sub, Finset.prod_sdiff hI_sub,
    ← Finset.prod_filter_mul_prod_filter_not S (fun p => g p ∈ S) B,
    mul_comm (∏ p ∈ A, B p)] at hE
  exact le_of_mul_le_mul_right hE (Finset.prod_pos fun p hp => hB_pos p (Finset.mem_filter.mp hp).1)

private lemma tail_bound_lt : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ p ∈ Q, a ≤ p) →
    (∀ p ∈ Q, ∀ q ∈ Q, p < q → 2 * p + 1 ≤ q) →
    ∏ p ∈ Q, B p < ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty]
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [lt_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let q : ℕ := Q.min' hne
    have hqQ : q ∈ Q := Finset.min'_mem Q hne
    have hqmin : ∀ p ∈ Q, q ≤ p := fun p hp => Finset.min'_le Q p hp
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1)
      (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl) (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    rw [← Finset.mul_prod_erase Q B hqQ]
    have hq' : (4 : ℚ) ≤ q := by exact_mod_cast (ha.trans haq)
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hstep : B q * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) ≤
        ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
      dsimp only [B]
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith
    have hmul := mul_lt_mul_of_pos_left ih' (B_pos (by omega : 2 ≤ q))
    exact lt_of_lt_of_le hmul hstep

private lemma tail_bound (n : ℕ) (Q : Finset ℕ) (a : ℕ) (h1 : Q.card = n) (h2 : 4 ≤ a)
    (h3 : ∀ p ∈ Q, a ≤ p) (h4 : ∀ p ∈ Q, ∀ q ∈ Q, p < q → 2 * p + 1 ≤ q) :
    ∏ p ∈ Q, B p ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) :=
  (tail_bound_lt n Q a h1 h2 h3 h4).le

private lemma tail_bound_z2 (z : ℕ) (hz4 : 4 ≤ z) :
    ∀ (n : ℕ) (J : Finset ℕ) (a : ℕ), J.card = n → 2 ≤ a →
    (∀ j ∈ J, a ≤ j) →
    ∏ j ∈ J, ((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2) ≤
      (((z ^ a : ℕ) : ℚ) + 2) / (((z ^ a : ℕ) : ℚ) - 2) := by
  have hzsq : 4 ≤ z ^ 2 := by nlinarith
  have hz1 : 1 ≤ z := by omega
  intro n
  induction n with
  | zero =>
    intro J a hJ ha _
    rw [Finset.card_eq_zero.mp hJ, Finset.prod_empty]
    have hz : (4 : ℚ) ≤ ((z ^ a : ℕ) : ℚ) := by
      have : 4 ≤ z ^ a := hzsq.trans (Nat.pow_le_pow_right hz1 ha)
      exact_mod_cast this
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro J a hcard ha hge
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    let j : ℕ := J.min' hne
    have hjJ : j ∈ J := Finset.min'_mem J hne
    have haj : a ≤ j := hge j hjJ
    have ih' := ih (J.erase j) (j + 1)
      (by rw [Finset.card_erase_of_mem hjJ, hcard]; rfl) (by omega)
      (fun x hx => by
        have hxJ := Finset.mem_of_mem_erase hx
        have hle := Finset.min'_le J x hxJ
        have hne' := (Finset.ne_of_mem_erase hx).symm
        omega)
    rw [← Finset.mul_prod_erase J (fun i => ((z ^ i : ℕ) : ℚ) / (((z ^ i : ℕ) : ℚ) - 2)) hjJ]
    have hzj_ge : (4 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) := by
      have : 4 ≤ z ^ j := hzsq.trans (Nat.pow_le_pow_right hz1 (by omega))
      exact_mod_cast this
    have hza_ge : (4 : ℚ) ≤ ((z ^ a : ℕ) : ℚ) := by
      have : 4 ≤ z ^ a := hzsq.trans (Nat.pow_le_pow_right hz1 ha)
      exact_mod_cast this
    have hza_le : ((z ^ a : ℕ) : ℚ) ≤ ((z ^ j : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right hz1 haj
    have hzq : (4 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz4
    have hstep1 : (((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2)) *
        ((((z ^ (j + 1) : ℕ) : ℚ) + 2) / (((z ^ (j + 1) : ℕ) : ℚ) - 2)) ≤
        (((z ^ j : ℕ) : ℚ) + 2) / (((z ^ j : ℕ) : ℚ) - 2) := by
      have hpow : ((z ^ (j + 1) : ℕ) : ℚ) = (z : ℚ) * ((z ^ j : ℕ) : ℚ) := by
        rw [pow_succ, Nat.cast_mul]; ring
      rw [hpow, div_mul_div_comm]
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by nlinarith)) (by linarith)]
      have hcore : ((z ^ j : ℕ) : ℚ) * ((z : ℚ) * ((z ^ j : ℕ) : ℚ) + 2) ≤
          (((z ^ j : ℕ) : ℚ) + 2) * ((z : ℚ) * ((z ^ j : ℕ) : ℚ) - 2) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcore (show (0 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) - 2 by linarith)
      linarith
    have hstep2 : (((z ^ j : ℕ) : ℚ) + 2) / (((z ^ j : ℕ) : ℚ) - 2) ≤
        (((z ^ a : ℕ) : ℚ) + 2) / (((z ^ a : ℕ) : ℚ) - 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hpos : (0 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left ih' hpos).trans (hstep1.trans hstep2)

private noncomputable def gFunc (p : ℕ) : ℕ :=
  let s := ((p + 1).primeFactors.erase 2).erase zVal
  if h : s.Nonempty then s.min' h else 0

private lemma gFunc_ne_zero {p : ℕ} (hg : gFunc p ≠ 0) :
    (gFunc p).Prime ∧ gFunc p ≠ 2 ∧ gFunc p ≠ zVal ∧ gFunc p ∣ p + 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p + 1 → gFunc p ≤ q := by
  unfold gFunc at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h
  · have hmem := Finset.min'_mem _ h
    have h1 := Finset.mem_erase.mp hmem
    have h2 := Finset.mem_erase.mp h1.2
    refine ⟨Nat.prime_of_mem_primeFactors h2.2, h2.1, h1.1, Nat.dvd_of_mem_primeFactors h2.2, ?_⟩
    intro q hq hq2 hqz hqd
    refine Finset.min'_le _ q ?_
    exact Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩⟩⟩
  · exact (hg rfl).elim

private lemma gFunc_eq_zero_form {p : ℕ} (hg : gFunc p = 0) :
    p + 1 = 2 ^ ((p + 1).factorization 2) * zVal ^ ((p + 1).factorization zVal) := by
  have hempty : ((p + 1).primeFactors.erase 2).erase zVal = ∅ := by
    by_contra hne
    have hnon : (((p + 1).primeFactors.erase 2).erase zVal).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hne
    have hg_eq : gFunc p = (((p + 1).primeFactors.erase 2).erase zVal).min' hnon := by
      unfold gFunc; exact dif_pos hnon
    have hmem := Finset.min'_mem _ hnon
    have hp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
    have hpos := hp.pos
    omega
  have hsub : (p + 1).primeFactors ⊆ {2, zVal} := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    have hmem : q ∈ ((p + 1).primeFactors.erase 2).erase zVal :=
      Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hq⟩⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty q hmem
  have hself := (prod_primeFactors_pow_self (by omega : p + 1 ≠ 0)).symm
  conv_lhs => rw [hself]
  have hdisj : (2 : ℕ) ∉ ({zVal} : Finset ℕ) := by simp [zVal]
  have hprod_big : ∏ q ∈ ({2, zVal} : Finset ℕ), q ^ (p + 1).factorization q =
      2 ^ (p + 1).factorization 2 * zVal ^ (p + 1).factorization zVal := by
    rw [Finset.prod_insert hdisj, Finset.prod_singleton]
  rw [← hprod_big]
  refine Finset.prod_subset hsub ?_
  intro q _ hq_not
  have hz : (p + 1).factorization q = 0 := by
    by_contra hne0
    exact hq_not (Nat.support_factorization (p + 1) ▸ Finsupp.mem_support_iff.mpr hne0)
  rw [hz, pow_zero]

private def R0List : List ℕ :=
  [3, 7, 31, 127, 8191, 131071, 262147, 524287, 1073758207, 2147483647,
   4295032831, 17180131327, 34360786951, 4398113619967, 70369817919487,
   4503668346847231, 4503805788946447, 9007474134745087, 144119586155921407,
   288234774198222847, 2305843009213693951, 1180645664737577664511,
   37780084793257861578751, 75561322543204970528767, 151120339173031446315007,
   302236066589675721064447, 2417999216559582106222591]

private def tailNum : ℕ :=
  2 ^ 80 * (2 ^ 64 * zVal) * (2 ^ 49 * zVal ^ 2) * (2 ^ 32 * zVal ^ 3) * (2 ^ 17 * zVal ^ 4) * (zVal ^ 5 + 2)
private def tailDen : ℕ :=
  (2 ^ 80 - 1) * (2 ^ 64 * zVal - 1) * (2 ^ 49 * zVal ^ 2 - 1) * (2 ^ 32 * zVal ^ 3 - 1) * (2 ^ 17 * zVal ^ 4 - 1) * (zVal ^ 5 - 2)

private def checkFamWits (bound : ℕ) (exempt : List ℕ) (f : ℕ → ℕ) (wits : List (ℕ × ℕ)) : Bool :=
  (List.range bound).all fun k =>
    if exempt.contains k then true
    else
      match wits.find? (fun x => x.1 == k) with
      | some (_, d) =>
        let v := f k
        decide (1 < d ∧ d < v ∧ v % d = 0)
      | none => false

private lemma checkFamWits_sound (bound : ℕ) (exempt : List ℕ) (f : ℕ → ℕ) (wits : List (ℕ × ℕ))
    (hok : checkFamWits bound exempt f wits = true)
    (hex : ∀ k ∈ exempt, f k ∈ R0List ∨ ¬ (f k).Prime)
    {k : ℕ} (hk : k < bound) (hp : (f k).Prime) : f k ∈ R0List := by
  have hall := List.all_eq_true.mp hok k (List.mem_range.mpr hk)
  by_cases hmem : k ∈ exempt
  · exact (hex k hmem).resolve_right (not_not.mpr hp)
  · exfalso
    have hcond : exempt.contains k = false := contains_eq_false_iff.mpr hmem
    rw [hcond, if_neg (by decide)] at hall
    cases hfind : wits.find? (fun x => x.1 == k) with
    | none => rw [hfind] at hall; simp at hall
    | some xd =>
      rw [hfind] at hall
      rcases xd with ⟨_, d⟩
      simp only [decide_eq_true_eq] at hall
      have hdvd : d ∣ f k := Nat.dvd_of_mod_eq_zero hall.2.2
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private def mExempt : List ℕ := [0, 1, 2, 3, 5, 7, 13, 17, 19, 31, 61]
private def z1Exempt : List ℕ := [0, 1, 7, 8, 9, 13, 15, 18, 21, 31]
private def z2Exempt : List ℕ := [1, 10, 12, 21, 22]
private def z3Exempt : List ℕ := [0, 2, 11, 14]
private def z4Exempt : List ℕ := [8]

private lemma mExempt_ok : ∀ k ∈ mExempt, 2 ^ k - 1 ∈ R0List ∨ ¬ (2 ^ k - 1).Prime := by
  intro k hk
  simp only [mExempt, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; decide
  · right; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide

private lemma z1Exempt_ok : ∀ m ∈ z1Exempt, 2 ^ (2 * m) * zVal - 1 ∈ R0List ∨ ¬ (2 ^ (2 * m) * zVal - 1).Prime := by
  intro m hm
  simp only [z1Exempt, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right
    have h2 : 2 ∣ 2 ^ (2 * 0) * zVal - 1 := by unfold zVal; decide
    have hgt : 2 < 2 ^ (2 * 0) * zVal - 1 := by unfold zVal; norm_num
    intro hp
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h3 <;> omega
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide

private lemma z2Exempt_ok : ∀ m ∈ z2Exempt, 2 ^ (2 * m + 1) * zVal ^ 2 - 1 ∈ R0List ∨ ¬ (2 ^ (2 * m + 1) * zVal ^ 2 - 1).Prime := by
  intro m hm
  simp only [z2Exempt, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> left <;> decide

private lemma z3Exempt_ok : ∀ m ∈ z3Exempt, 2 ^ (2 * m) * zVal ^ 3 - 1 ∈ R0List ∨ ¬ (2 ^ (2 * m) * zVal ^ 3 - 1).Prime := by
  intro m hm
  simp only [z3Exempt, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · right
    have h2 : 2 ∣ 2 ^ (2 * 0) * zVal ^ 3 - 1 := by unfold zVal; decide
    have hgt : 2 < 2 ^ (2 * 0) * zVal ^ 3 - 1 := by unfold zVal; norm_num
    intro hp
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h3 <;> omega
  · left; decide
  · left; decide
  · left; decide

private lemma z4Exempt_ok : ∀ m ∈ z4Exempt, 2 ^ (2 * m + 1) * zVal ^ 4 - 1 ∈ R0List ∨ ¬ (2 ^ (2 * m + 1) * zVal ^ 4 - 1).Prime := by
  intro m hm
  simp only [z4Exempt, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  left; decide

private lemma tail_fam_even {T : Finset ℕ} {j mMin : ℕ}
    (hform : ∀ p ∈ T, ∃ m : ℕ, mMin ≤ m ∧ p = 2 ^ (2 * m) * zVal ^ j - 1)
    (hmMin : 1 ≤ mMin) (hj : 1 ≤ j) :
    ∏ p ∈ T, B p ≤ ((2 ^ (2 * mMin - 2) * zVal ^ j : ℕ) : ℚ) / ((2 ^ (2 * mMin - 2) * zVal ^ j - 1 : ℕ) : ℚ) := by
  set Z := zVal ^ j
  have hZ4 : 4 ≤ Z := zVal_ge_four.trans (Nat.le_self_pow (by omega) zVal)
  set A := 2 ^ (2 * mMin - 2) * Z
  have hA4 : 4 ≤ A := le_trans hZ4 (Nat.le_mul_of_pos_left Z (Nat.pow_pos (by decide)))
  have hpow_eq : 2 ^ (2 * mMin) * Z = 4 * A := by
    have h2 : 2 * mMin = (2 * mMin - 2) + 2 := by omega
    calc 2 ^ (2 * mMin) * Z = 2 ^ ((2 * mMin - 2) + 2) * Z := by conv_lhs => rw [h2]
      _ = 4 * (2 ^ (2 * mMin - 2) * Z) := by rw [pow_add]; ring
  have htb := tail_bound T.card T (4 * A - 1) rfl (by omega)
    (fun p hp => by
      obtain ⟨m, hm, hp_eq⟩ := hform p hp
      have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * mMin ≤ 2 * m)
      have hmul := Nat.mul_le_mul_right Z hle
      omega)
    (fun p hp q hq hlt => by
      obtain ⟨mp, _, hp_eq⟩ := hform p hp
      obtain ⟨mq, _, hq_eq⟩ := hform q hq
      have hmlt : mp < mq := by
        by_contra hge
        have := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * mq ≤ 2 * mp))
        omega
      have hpow : 2 * 2 ^ (2 * mp) ≤ 2 ^ (2 * mq) := by
        calc 2 * 2 ^ (2 * mp) = 2 ^ (2 * mp + 1) := by ring
          _ ≤ 2 ^ (2 * mq) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul_right Z hpow
      have hre : 2 * (2 ^ (2 * mp) * Z) ≤ 2 ^ (2 * mq) * Z := by simpa [mul_assoc] using hmul
      have hpos : 1 ≤ 2 ^ (2 * mp) * Z := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      omega)
  refine htb.trans_eq ?_
  have hA1 : 1 ≤ A := by omega
  have hA2 : 2 ≤ A := by omega
  rw [Nat.cast_sub (by omega : 1 ≤ 4 * A), Nat.cast_sub hA1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hAq : (2 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA2
  rw [div_eq_div_iff (by linarith) (by linarith)]
  ring

private lemma tail_fam_odd {T : Finset ℕ} {j mMin : ℕ}
    (hform : ∀ p ∈ T, ∃ m : ℕ, mMin ≤ m ∧ p = 2 ^ (2 * m + 1) * zVal ^ j - 1)
    (hmMin : 1 ≤ mMin) (hj : 1 ≤ j) :
    ∏ p ∈ T, B p ≤ ((2 ^ (2 * mMin - 1) * zVal ^ j : ℕ) : ℚ) / ((2 ^ (2 * mMin - 1) * zVal ^ j - 1 : ℕ) : ℚ) := by
  set Z := zVal ^ j
  have hZ4 : 4 ≤ Z := zVal_ge_four.trans (Nat.le_self_pow (by omega) zVal)
  set A := 2 ^ (2 * mMin - 1) * Z
  have hA4 : 4 ≤ A := le_trans hZ4 (Nat.le_mul_of_pos_left Z (Nat.pow_pos (by decide)))
  have hA1 : 1 ≤ A := by omega
  have hpow_eq : 2 ^ (2 * mMin + 1) * Z = 4 * A := by
    have h2 : 2 * mMin + 1 = (2 * mMin - 1) + 2 := by omega
    calc 2 ^ (2 * mMin + 1) * Z = 2 ^ ((2 * mMin - 1) + 2) * Z := by conv_lhs => rw [h2]
      _ = 4 * (2 ^ (2 * mMin - 1) * Z) := by rw [pow_add]; ring
  have htb := tail_bound T.card T (4 * A - 1) rfl (by omega)
    (fun p hp => by
      obtain ⟨m, hm, hp_eq⟩ := hform p hp
      have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * mMin + 1 ≤ 2 * m + 1)
      have hmul := Nat.mul_le_mul_right Z hle
      omega)
    (fun p hp q hq hlt => by
      obtain ⟨mp, _, hp_eq⟩ := hform p hp
      obtain ⟨mq, _, hq_eq⟩ := hform q hq
      have hmlt : mp < mq := by
        by_contra hge
        have := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * mq + 1 ≤ 2 * mp + 1))
        omega
      have hpow : 2 * 2 ^ (2 * mp + 1) ≤ 2 ^ (2 * mq + 1) := by
        calc 2 * 2 ^ (2 * mp + 1) = 2 ^ (2 * mp + 2) := by ring
          _ ≤ 2 ^ (2 * mq + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul_right Z hpow
      have hre : 2 * (2 ^ (2 * mp + 1) * Z) ≤ 2 ^ (2 * mq + 1) * Z := by simpa [mul_assoc] using hmul
      have hpos : 1 ≤ 2 ^ (2 * mp + 1) * Z := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      omega)
  refine htb.trans_eq ?_
  rw [Nat.cast_sub (by omega : 1 ≤ 4 * A), Nat.cast_sub hA1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hAq : (4 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA4
  rw [div_eq_div_iff (by linarith) (by linarith)]
  ring

private lemma k_parity_of_zpow {p k j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (hpeq : p + 1 = 2 ^ k * zVal ^ j) :
    1 ≤ k ∧ (j % 2 = 1 → k % 2 = 0) ∧ (j % 2 = 0 → k % 2 = 1) := by
  have hk1 : 1 ≤ k := by
    have h2d : 2 ∣ p + 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · exact (hp2 h2).elim
      · omega
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero, one_mul] at hpeq
      have hodd : (zVal ^ j) % 2 = 1 := by
        have : zVal % 2 = 1 := by decide
        rw [Nat.pow_mod, this]; norm_num
      omega
    omega
  have hzmod : zVal % 3 = 2 := by decide
  have hp_gt3 : 3 < p := by
    have h1 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    have h2 : 4 ≤ zVal ^ j := zVal_ge_four.trans (Nat.le_self_pow (by omega) zVal)
    have h3 : 8 ≤ 2 ^ k * zVal ^ j := by nlinarith
    omega
  have h2pow_even : ∀ t : ℕ, 2 ^ (2 * t) % 3 = 1 := fun t => by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have h2pow_odd : ∀ t : ℕ, 2 ^ (2 * t + 1) % 3 = 2 := fun t => by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have hz2 : zVal ^ 2 % 3 = 1 := by unfold zVal; decide
  have hzpow_even : ∀ t : ℕ, zVal ^ (2 * t) % 3 = 1 := fun t => by
    rw [pow_mul, Nat.pow_mod, hz2]; norm_num
  have hzpow_odd : ∀ t : ℕ, zVal ^ (2 * t + 1) % 3 = 2 := fun t => by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hz2, pow_one, hzmod]; norm_num
  refine ⟨hk1, ?_, ?_⟩
  · intro hj_odd
    by_contra hk_odd
    obtain ⟨t1, ht1⟩ : ∃ t1, k = 2 * t1 + 1 := ⟨k / 2, by omega⟩
    obtain ⟨t2, ht2⟩ : ∃ t2, j = 2 * t2 + 1 := ⟨j / 2, by omega⟩
    have hmul : (2 ^ k * zVal ^ j) % 3 = 1 := by
      rw [ht1, ht2, Nat.mul_mod, h2pow_odd, hzpow_odd]
    have h3d : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 3 h3d with h1 | h2 <;> omega
  · intro hj_even
    by_contra hk_even
    obtain ⟨t1, ht1⟩ : ∃ t1, k = 2 * t1 := ⟨k / 2, by omega⟩
    obtain ⟨t2, ht2⟩ : ∃ t2, j = 2 * t2 := ⟨j / 2, by omega⟩
    have hmul : (2 ^ k * zVal ^ j) % 3 = 1 := by
      rw [ht1, ht2, Nat.mul_mod, h2pow_even, hzpow_even]
    have h3d : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 3 h3d with h1 | h2 <;> omega

private lemma tail_prod_lt {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal)
    (hg0 : ∀ p ∈ S, gFunc p = 0)
    (hnotR0 : ∀ p ∈ S, p ∉ R0List)
    (mwits z1wits z2wits z3wits z4wits : List (ℕ × ℕ))
    (hmok : checkFamWits 82 mExempt (fun k => 2 ^ k - 1) mwits = true)
    (hz1ok : checkFamWits 33 z1Exempt (fun m => 2 ^ (2 * m) * zVal - 1) z1wits = true)
    (hz2ok : checkFamWits 25 z2Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 2 - 1) z2wits = true)
    (hz3ok : checkFamWits 17 z3Exempt (fun m => 2 ^ (2 * m) * zVal ^ 3 - 1) z3wits = true)
    (hz4ok : checkFamWits 9 z4Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 4 - 1) z4wits = true) :
    ∏ p ∈ S, B p < (tailNum : ℚ) / (tailDen : ℚ) := by
  let T0 : Finset ℕ := S.filter (fun p => (p + 1).factorization zVal = 0)
  let T1 : Finset ℕ := S.filter (fun p => (p + 1).factorization zVal = 1)
  let T2 : Finset ℕ := S.filter (fun p => (p + 1).factorization zVal = 2)
  let T3 : Finset ℕ := S.filter (fun p => (p + 1).factorization zVal = 3)
  let T4 : Finset ℕ := S.filter (fun p => (p + 1).factorization zVal = 4)
  let T5 : Finset ℕ := S.filter (fun p => 5 ≤ (p + 1).factorization zVal)
  have hpart : S = T0 ∪ (T1 ∪ (T2 ∪ (T3 ∪ (T4 ∪ T5)))) := by
    ext p
    simp only [T0, T1, T2, T3, T4, T5, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      set v := (p + 1).factorization zVal
      by_cases h0 : v = 0; · exact Or.inl ⟨hp, h0⟩
      by_cases h1 : v = 1; · exact Or.inr (Or.inl ⟨hp, h1⟩)
      by_cases h2 : v = 2; · exact Or.inr (Or.inr (Or.inl ⟨hp, h2⟩))
      by_cases h3 : v = 3; · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, h3⟩)))
      by_cases h4 : v = 4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, h4⟩))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, by omega⟩))))
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint T0 (T1 ∪ (T2 ∪ (T3 ∪ (T4 ∪ T5)))) ∧
      Disjoint T1 (T2 ∪ (T3 ∪ (T4 ∪ T5))) ∧
      Disjoint T2 (T3 ∪ (T4 ∪ T5)) ∧
      Disjoint T3 (T4 ∪ T5) ∧
      Disjoint T4 T5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      have hv1 := (Finset.mem_filter.mp hp1).2
      simp only [T1, T2, T3, T4, T5, Finset.mem_union, Finset.mem_filter] at hp2
      rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      have hv1 := (Finset.mem_filter.mp hp1).2
      simp only [T2, T3, T4, T5, Finset.mem_union, Finset.mem_filter] at hp2
      rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      have hv1 := (Finset.mem_filter.mp hp1).2
      simp only [T3, T4, T5, Finset.mem_union, Finset.mem_filter] at hp2
      rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      have hv1 := (Finset.mem_filter.mp hp1).2
      simp only [T4, T5, Finset.mem_union, Finset.mem_filter] at hp2
      rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      have hv1 := (Finset.mem_filter.mp hp1).2
      have hv2 := (Finset.mem_filter.mp hp2).2
      omega
  rw [hpart, Finset.prod_union hdisj.1, Finset.prod_union hdisj.2.1,
    Finset.prod_union hdisj.2.2.1, Finset.prod_union hdisj.2.2.2.1,
    Finset.prod_union hdisj.2.2.2.2]
  have hT0 : ∏ p ∈ T0, B p < ((2 ^ 80 : ℕ) : ℚ) / ((2 ^ 80 - 1 : ℕ) : ℚ) := by
    have hform : ∀ p ∈ T0, ∃ k : ℕ, 82 ≤ k ∧ p = 2 ^ k - 1 := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hj0 := (Finset.mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj0, pow_zero, mul_one] at hfeq
      set k := (p + 1).factorization 2
      have hpeq : p = 2 ^ k - 1 := by omega
      have hpp := (hPrime p hpS).1
      have hk82 : 82 ≤ k := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq ▸ checkFamWits_sound 82 mExempt (fun k => 2 ^ k - 1) mwits hmok mExempt_ok (by omega) (hpeq ▸ hpp))
      exact ⟨k, hk82, hpeq⟩
    have htb := tail_bound_lt T0.card T0 (2 ^ 82 - 1) rfl (by decide)
      (fun p hp => by
        obtain ⟨k, hk, rfl⟩ := hform p hp
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk; omega)
      (fun p hp q hq hlt => by
        obtain ⟨kp, _, rfl⟩ := hform p hp
        obtain ⟨kq, _, rfl⟩ := hform q hq
        have hklt : kp < kq := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : kq ≤ kp); omega
        have hpow : 2 * 2 ^ kp ≤ 2 ^ kq := by
          calc 2 * 2 ^ kp = 2 ^ (kp + 1) := by ring
            _ ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide) hklt
        omega)
    exact lt_of_lt_of_eq htb (by norm_num)
  have hT1 : ∏ p ∈ T1, B p ≤ ((2 ^ 64 * zVal : ℕ) : ℚ) / ((2 ^ 64 * zVal - 1 : ℕ) : ℚ) := by
    have hform : ∀ p ∈ T1, ∃ m : ℕ, 33 ≤ m ∧ p = 2 ^ (2 * m) * zVal ^ 1 - 1 := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hj := (Finset.mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj] at hfeq
      obtain ⟨hk1, hkeven, _⟩ := k_parity_of_zpow (hPrime p hpS).1 (hPrime p hpS).2.1 (by decide) hfeq
      have hke := hkeven (by decide)
      obtain ⟨m, hm⟩ : ∃ m, (p + 1).factorization 2 = 2 * m := ⟨(p + 1).factorization 2 / 2, by omega⟩
      have hpeq : p = 2 ^ (2 * m) * zVal - 1 := by rw [hm, pow_one] at hfeq; omega
      have hm33 : 33 ≤ m := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq ▸ checkFamWits_sound 33 z1Exempt (fun m => 2 ^ (2 * m) * zVal - 1) z1wits hz1ok z1Exempt_ok (by omega) (hpeq ▸ (hPrime p hpS).1))
      exact ⟨m, hm33, by simpa only [pow_one] using hpeq⟩
    exact (tail_fam_even hform (by decide) (by decide)).trans_eq (by rw [show 2 * 33 - 2 = 64 from rfl, pow_one])
  have hT2 : ∏ p ∈ T2, B p ≤ ((2 ^ 49 * zVal ^ 2 : ℕ) : ℚ) / ((2 ^ 49 * zVal ^ 2 - 1 : ℕ) : ℚ) := by
    have hform : ∀ p ∈ T2, ∃ m : ℕ, 25 ≤ m ∧ p = 2 ^ (2 * m + 1) * zVal ^ 2 - 1 := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hj := (Finset.mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj] at hfeq
      obtain ⟨_, _, hkodd⟩ := k_parity_of_zpow (hPrime p hpS).1 (hPrime p hpS).2.1 (by decide) hfeq
      have hko := hkodd (by decide)
      obtain ⟨m, hm⟩ : ∃ m, (p + 1).factorization 2 = 2 * m + 1 := ⟨(p + 1).factorization 2 / 2, by omega⟩
      have hpeq : p = 2 ^ (2 * m + 1) * zVal ^ 2 - 1 := by rw [hm] at hfeq; omega
      have hm25 : 25 ≤ m := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq ▸ checkFamWits_sound 25 z2Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 2 - 1) z2wits hz2ok z2Exempt_ok (by omega) (hpeq ▸ (hPrime p hpS).1))
      exact ⟨m, hm25, hpeq⟩
    exact (tail_fam_odd hform (by decide) (by decide)).trans_eq (by rw [show 2 * 25 - 1 = 49 from rfl])
  have hT3 : ∏ p ∈ T3, B p ≤ ((2 ^ 32 * zVal ^ 3 : ℕ) : ℚ) / ((2 ^ 32 * zVal ^ 3 - 1 : ℕ) : ℚ) := by
    have hform : ∀ p ∈ T3, ∃ m : ℕ, 17 ≤ m ∧ p = 2 ^ (2 * m) * zVal ^ 3 - 1 := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hj := (Finset.mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj] at hfeq
      obtain ⟨_, hkeven, _⟩ := k_parity_of_zpow (hPrime p hpS).1 (hPrime p hpS).2.1 (by decide) hfeq
      have hke := hkeven (by decide)
      obtain ⟨m, hm⟩ : ∃ m, (p + 1).factorization 2 = 2 * m := ⟨(p + 1).factorization 2 / 2, by omega⟩
      have hpeq : p = 2 ^ (2 * m) * zVal ^ 3 - 1 := by rw [hm] at hfeq; omega
      have hm17 : 17 ≤ m := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq ▸ checkFamWits_sound 17 z3Exempt (fun m => 2 ^ (2 * m) * zVal ^ 3 - 1) z3wits hz3ok z3Exempt_ok (by omega) (hpeq ▸ (hPrime p hpS).1))
      exact ⟨m, hm17, hpeq⟩
    exact (tail_fam_even hform (by decide) (by decide)).trans_eq (by rw [show 2 * 17 - 2 = 32 from rfl])
  have hT4 : ∏ p ∈ T4, B p ≤ ((2 ^ 17 * zVal ^ 4 : ℕ) : ℚ) / ((2 ^ 17 * zVal ^ 4 - 1 : ℕ) : ℚ) := by
    have hform : ∀ p ∈ T4, ∃ m : ℕ, 9 ≤ m ∧ p = 2 ^ (2 * m + 1) * zVal ^ 4 - 1 := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hj := (Finset.mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj] at hfeq
      obtain ⟨_, _, hkodd⟩ := k_parity_of_zpow (hPrime p hpS).1 (hPrime p hpS).2.1 (by decide) hfeq
      have hko := hkodd (by decide)
      obtain ⟨m, hm⟩ : ∃ m, (p + 1).factorization 2 = 2 * m + 1 := ⟨(p + 1).factorization 2 / 2, by omega⟩
      have hpeq : p = 2 ^ (2 * m + 1) * zVal ^ 4 - 1 := by rw [hm] at hfeq; omega
      have hm9 : 9 ≤ m := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq ▸ checkFamWits_sound 9 z4Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 4 - 1) z4wits hz4ok z4Exempt_ok (by omega) (hpeq ▸ (hPrime p hpS).1))
      exact ⟨m, hm9, hpeq⟩
    exact (tail_fam_odd hform (by decide) (by decide)).trans_eq (by rw [show 2 * 9 - 1 = 17 from rfl])
  have hT5 : ∏ p ∈ T5, B p ≤ ((zVal ^ 5 + 2 : ℕ) : ℚ) / ((zVal ^ 5 - 2 : ℕ) : ℚ) := by
    set J : Finset ℕ := T5.image (fun p => (p + 1).factorization zVal)
    rw [← Finset.prod_fiberwise_of_maps_to (s := T5) (t := J)
      (g := fun p => (p + 1).factorization zVal) (f := B)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    have hfib : ∀ j ∈ J,
        ∏ p ∈ T5.filter (fun p => (p + 1).factorization zVal = j), B p ≤
          ((zVal ^ j : ℕ) : ℚ) / (((zVal ^ j : ℕ) : ℚ) - 2) := by
      intro j hj
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hj
      have hj5 : 5 ≤ (p₀ + 1).factorization zVal := (Finset.mem_filter.mp hp₀).2
      let Fj := T5.filter (fun p => (p + 1).factorization zVal = (p₀ + 1).factorization zVal)
      set Z := zVal ^ ((p₀ + 1).factorization zVal)
      have hZ_ge4 : 4 ≤ Z := zVal_ge_four.trans (Nat.le_self_pow (by omega) zVal)
      have hform : ∀ p ∈ Fj, ∃ k : ℕ, 1 ≤ k ∧ p = 2 ^ k * Z - 1 := by
        intro p hp
        have hpT5 := (Finset.mem_filter.mp hp).1
        have hpS := (Finset.mem_filter.mp hpT5).1
        have hj_eq := (Finset.mem_filter.mp hp).2
        have hfeq := gFunc_eq_zero_form (hg0 p hpS)
        rw [hj_eq] at hfeq
        obtain ⟨hk1, _, _⟩ := k_parity_of_zpow (hPrime p hpS).1 (hPrime p hpS).2.1 (by omega) hfeq
        exact ⟨(p + 1).factorization 2, hk1, by dsimp only [Z]; omega⟩
      have htb := tail_bound Fj.card Fj (2 * Z - 1) rfl (by omega)
        (fun p hp => by
          obtain ⟨k, hk, hp_eq⟩ := hform p hp
          have h2le : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          have := Nat.mul_le_mul_right Z h2le
          omega)
        (fun p hp q hq hlt => by
          obtain ⟨kp, _, hp_eq⟩ := hform p hp
          obtain ⟨kq, _, hq_eq⟩ := hform q hq
          have hklt : kp < kq := by
            by_contra hge
            have := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : kq ≤ kp))
            omega
          have hpow : 2 * 2 ^ kp ≤ 2 ^ kq := by
            calc 2 * 2 ^ kp = 2 ^ (kp + 1) := by ring
              _ ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide) hklt
          have hmul := Nat.mul_le_mul_right Z hpow
          have hre : 2 * (2 ^ kp * Z) ≤ 2 ^ kq * Z := by simpa [mul_assoc] using hmul
          have hpos : 1 ≤ 2 ^ kp * Z := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
          omega)
      refine htb.trans_eq ?_
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * Z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hz4 : (4 : ℚ) ≤ (Z : ℚ) := by exact_mod_cast hZ_ge4
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    have htb2 := tail_bound_z2 zVal zVal_ge_four J.card J 5 rfl (by decide) (fun j hj => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hp).2)
    have heq5 : (((zVal ^ 5 : ℕ) : ℚ) + 2) / (((zVal ^ 5 : ℕ) : ℚ) - 2) =
        ((zVal ^ 5 + 2 : ℕ) : ℚ) / ((zVal ^ 5 - 2 : ℕ) : ℚ) := by
      have h2 : 2 ≤ zVal ^ 5 := le_trans (by decide : 2 ≤ 4) (zVal_ge_four.trans (Nat.le_self_pow (by decide) zVal))
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_ofNat]
    refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun p hp =>
      (B_pos (hPrime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.two_le).le) hfib).trans
      (htb2.trans_eq heq5)
  have hpos : ∀ T : Finset ℕ, T ⊆ S → 0 < ∏ p ∈ T, B p := fun T hTS =>
    Finset.prod_pos fun p hp => B_pos (hPrime p (hTS hp)).1.two_le
  have hqnn : ∀ a b : ℕ, (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := fun a b =>
    div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  have h45 := mul_le_mul hT4 hT5 (hpos T5 (Finset.filter_subset _ _)).le (hqnn _ _)
  have h345 := mul_le_mul hT3 h45 (mul_pos (hpos T4 (Finset.filter_subset _ _)) (hpos T5 (Finset.filter_subset _ _))).le (hqnn _ _)
  have h2345 := mul_le_mul hT2 h345
    (mul_pos (hpos T3 (Finset.filter_subset _ _)) (mul_pos (hpos T4 (Finset.filter_subset _ _)) (hpos T5 (Finset.filter_subset _ _)))).le (hqnn _ _)
  have h12345 := mul_le_mul hT1 h2345
    (mul_pos (hpos T2 (Finset.filter_subset _ _)) (mul_pos (hpos T3 (Finset.filter_subset _ _)) (mul_pos (hpos T4 (Finset.filter_subset _ _)) (hpos T5 (Finset.filter_subset _ _))))).le (hqnn _ _)
  have h12345_pos : 0 < (∏ p ∈ T1, B p) * ((∏ p ∈ T2, B p) * ((∏ p ∈ T3, B p) * ((∏ p ∈ T4, B p) * ∏ p ∈ T5, B p))) :=
    mul_pos (hpos T1 (Finset.filter_subset _ _)) (mul_pos (hpos T2 (Finset.filter_subset _ _))
      (mul_pos (hpos T3 (Finset.filter_subset _ _)) (mul_pos (hpos T4 (Finset.filter_subset _ _)) (hpos T5 (Finset.filter_subset _ _)))))
  have h0_pos : (0 : ℚ) < ((2 ^ 80 : ℕ) : ℚ) / ((2 ^ 80 - 1 : ℕ) : ℚ) := by norm_num
  have h012345 : (∏ p ∈ T0, B p) * ((∏ p ∈ T1, B p) * ((∏ p ∈ T2, B p) * ((∏ p ∈ T3, B p) * ((∏ p ∈ T4, B p) * ∏ p ∈ T5, B p)))) <
      (((2 ^ 80 : ℕ) : ℚ) / ((2 ^ 80 - 1 : ℕ) : ℚ)) *
      ((((2 ^ 64 * zVal : ℕ) : ℚ) / ((2 ^ 64 * zVal - 1 : ℕ) : ℚ)) *
      ((((2 ^ 49 * zVal ^ 2 : ℕ) : ℚ) / ((2 ^ 49 * zVal ^ 2 - 1 : ℕ) : ℚ)) *
      ((((2 ^ 32 * zVal ^ 3 : ℕ) : ℚ) / ((2 ^ 32 * zVal ^ 3 - 1 : ℕ) : ℚ)) *
      ((((2 ^ 17 * zVal ^ 4 : ℕ) : ℚ) / ((2 ^ 17 * zVal ^ 4 - 1 : ℕ) : ℚ)) *
       (((zVal ^ 5 + 2 : ℕ) : ℚ) / ((zVal ^ 5 - 2 : ℕ) : ℚ)))))) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hT0 h12345_pos) (mul_le_mul_of_nonneg_left h12345 h0_pos.le)
  refine lt_of_lt_of_eq h012345 ?_
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  rfl

/- Section 3: Pure-Bool certificate verifier and soundness theorem -/

private inductive Cert where
  | ovf
  | vzOvf
  | v2Ovf
  | udf (aLB eLB : ℕ)
  | dr (m : ℕ) (cOut : Cert)
  | drz (m : ℕ) (cOut : Cert)
  | br (m : ℕ) (cIn cOut : Cert)
  | rf (q pf : ℕ) (nxt : Cert)
  | rd (q newLB pf : ℕ) (ds : List ℕ) (nxt : Cert)
  | bp (q pm : ℕ) (extra : List ℕ) (cIn cOut : Cert)

private structure Cfg where
  upNum : ℕ
  upDen : ℕ
  aMin : ℕ
  aMax : Option ℕ
  eMin : ℕ
  maxVz : Option ℕ

private structure State where
  pIn : List ℕ
  pNum : ℕ
  pDen : ℕ
  v2S : ℕ
  vzS : ℕ
  used : List ℕ
  hasMod2 : Bool
  roots : List ℕ
  lbs : List (ℕ × ℕ)

private def prodNum : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x + 1) * prodNum xs

private def prodDen : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prodDen xs

private def prodBNum : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x + 1) * prodBNum xs

private def prodBDen : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x - 1) * prodBDen xs

private def valAux (d : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | n, fuel + 1 => if n % d == 0 then 1 + valAux d (n / d) fuel else 0

private def v2Nat (n : ℕ) : ℕ := valAux 2 n (Nat.log2 n + 2)
private def vzNat (n : ℕ) : ℕ := valAux zVal n (Nat.log2 n + 2)

private lemma valAux_eq {d : ℕ} (hd : d.Prime) :
    ∀ (fuel n : ℕ), 0 < n → Nat.log2 n + 1 ≤ fuel → valAux d n fuel = n.factorization d := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro n hn hlog
    dsimp only [valAux]
    by_cases hdvd : d ∣ n
    · have hmod : (n % d == 0) = true := by simp [Nat.mod_eq_zero_of_dvd hdvd]
      rw [if_pos hmod]
      have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd.pos
      have hdiv_le : n / d ≤ n / 2 := Nat.div_le_div_left hd.two_le (by decide)
      have hlog_div : Nat.log2 (n / d) + 1 ≤ fuel := by
        have hlt : n / d < n := Nat.div_lt_self hn hd.one_lt
        have h2 : 2 * (n / d) ≤ n := by
          have := Nat.mul_le_mul_right (n / d) hd.two_le
          have := Nat.mul_div_le n d
          omega
        by_cases h1 : n / d = 0
        · omega
        · have hlog_le : Nat.log2 (n / d) + 1 ≤ Nat.log2 n := by
            rw [Nat.le_log2 hn.ne']
            have hpow : 2 ^ Nat.log2 (n / d) ≤ n / d := Nat.log2_self_le h1
            calc 2 ^ (Nat.log2 (n / d) + 1) = 2 * 2 ^ Nat.log2 (n / d) := by rw [pow_succ]; ring
              _ ≤ 2 * (n / d) := Nat.mul_le_mul_left 2 hpow
              _ ≤ n := h2
          omega
      rw [ih (n / d) hdiv_pos hlog_div]
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
      conv_rhs => rw [hmul]
      rw [Nat.factorization_mul hd.ne_zero hdiv_pos.ne', Finsupp.add_apply, hd.factorization_self]
    · have hmod : ¬ ((n % d == 0) = true) := by
        intro h; exact hdvd (Nat.dvd_of_mod_eq_zero (by simpa using h))
      rw [if_neg hmod, Nat.factorization_eq_zero_of_not_dvd hdvd]

private lemma v2Nat_eq {n : ℕ} (hn : 0 < n) : v2Nat n = n.factorization 2 :=
  valAux_eq Nat.prime_two _ n hn (by omega)

private lemma vzNat_eq {n : ℕ} (hn : 0 < n) : vzNat n = n.factorization zVal :=
  valAux_eq zVal_prime _ n hn (by omega)

private def lookupLB : List (ℕ × ℕ) → ℕ → ℕ
  | [], q => 2 * q - 1
  | (k, v) :: rest, q => if k == q then v else lookupLB rest q

private def genZPow (limit q : ℕ) : ℕ → ℕ → List ℕ
  | cur, 0 => [cur]
  | cur, fuel + 1 =>
    if 2 * (cur * zVal) * q - 1 < limit then
      cur :: genZPow limit q (cur * zVal) fuel
    else [cur]

private def genDsAux (limit q : ℕ) : List ℕ → List ℕ → List ℕ
  | acc, [] => acc
  | acc, r :: rs =>
    let acc' := acc ++ (acc.map (· * r)).filter (fun d => decide (2 * d * q - 1 < limit))
    genDsAux limit q acc' rs

private def genDs (limit q vzLeft : ℕ) (rs : List ℕ) : List ℕ :=
  genDsAux limit q (genZPow limit q 1 vzLeft) rs

private def checkKilled (st : State) (ds : List ℕ) (p : ℕ) : Bool :=
  (st.hasMod2 && p % 3 == 2) ||
  (3 < p && p % 3 == 0) ||
  (5 < p && p % 5 == 0) ||
  (7 < p && p % 7 == 0) ||
  p == zVal ||
  st.pIn.contains p ||
  ds.any (fun d => 1 < d && d < p && p % d == 0)

private def checkPow2 (st : State) (oldLB newLB : ℕ) (ds : List ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | cur, fuel + 1 =>
    if newLB ≤ cur - 1 then true
    else
      let ok := if cur - 1 < oldLB then true else checkKilled st ds (cur - 1)
      ok && checkPow2 st oldLB newLB ds (2 * cur) fuel

private def checkCert (cfg : Cfg) : Cert → State → Bool
  | .ovf, st => decide (cfg.upNum * st.pDen ≤ cfg.upDen * st.pNum)
  | .vzOvf, st =>
    match cfg.maxVz with
    | some M => decide (M < st.vzS)
    | none => false
  | .v2Ovf, st =>
    match cfg.aMax with
    | some M => decide (M < st.v2S)
    | none => false
  | .udf aLB eLB, st =>
    let aBound := max cfg.aMin st.v2S
    let eRaw := max cfg.eMin (1 + st.vzS)
    let eBound := if eRaw % 2 == 1 then eRaw + 1 else eRaw
    if !(decide (aLB ≤ aBound ∧ eLB ≤ eBound)) then false
    else
      let openQs := st.pIn.filter (fun q => !(st.used.contains q))
      let openLBs := openQs.map (lookupLB st.lbs)
      if !(openLBs.all (fun x => decide (2 ≤ x))) || !(st.roots.all (fun m => decide (2 ≤ m))) then false
      else
        let num := st.pNum * prodBNum st.roots * prodBNum openLBs * tailNum
        let den := st.pDen * prodBDen st.roots * prodBDen openLBs * tailDen
        let lowNum := 2 * 2 ^ aLB * zVal ^ eLB
        let lowDen := (2 ^ aLB + 1) * (zVal ^ eLB + 1)
        decide (num * lowDen ≤ den * lowNum)
  | .dr m cOut, st =>
    if !(st.roots.contains m) || st.pIn.contains m || m == 0 then false
    else if !(decide (cfg.upNum * st.pDen * m ≤ cfg.upDen * st.pNum * (m + 1))) then false
    else checkCert cfg cOut { st with roots := st.roots.filter (fun x => x != m) }
  | .drz m cOut, st =>
    match cfg.maxVz with
    | none => false
    | some M =>
      if !(st.roots.contains m) || st.pIn.contains m then false
      else if !(decide (M < st.vzS + vzNat (m + 1))) then false
      else checkCert cfg cOut { st with roots := st.roots.filter (fun x => x != m) }
  | .br m cIn cOut, st =>
    if !(st.roots.contains m) || st.pIn.contains m then false
    else
      let stIn := { st with
        pIn := m :: st.pIn
        pNum := (m + 1) * st.pNum
        pDen := m * st.pDen
        v2S := v2Nat (m + 1) + st.v2S
        vzS := vzNat (m + 1) + st.vzS
        hasMod2 := st.hasMod2 || (m % 3 == 2)
        roots := st.roots.filter (fun x => x != m) }
      let stOut := { st with roots := st.roots.filter (fun x => x != m) }
      checkCert cfg cIn stIn && checkCert cfg cOut stOut
  | .rf q pf nxt, st =>
    if pf < 2 then false
    else if !(decide (cfg.upNum * st.pDen * (pf - 1) ≤ cfg.upDen * st.pNum * pf)) then false
    else checkCert cfg nxt { st with lbs := (q, pf) :: st.lbs }
  | .rd q newLB pf ds nxt, st =>
    if !(st.pIn.contains q) || q < 2 || pf < 2 then false
    else
      let oldLB := max (lookupLB st.lbs q) pf
      if newLB < oldLB then false
      else if !(decide (cfg.upNum * st.pDen * (pf - 1) ≤ cfg.upDen * st.pNum * pf)) then false
      else if !(decide (newLB ≤ 2 * q * pf - 1)) then false
      else
        let vzLim := match cfg.maxVz with | some M => M - st.vzS | none => Nat.log2 newLB + 1
        let openAbove := st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r))
        let Ds := genDs newLB q vzLim openAbove
        let fuel := Nat.log2 newLB + 3
        if !(Ds.all (fun d => checkPow2 st oldLB newLB ds (2 * d * q) fuel)) then false
        else checkCert cfg nxt { st with lbs := (q, newLB) :: st.lbs }
  | .bp q pm extra cIn cOut, st =>
    if !(st.pIn.contains q) || st.used.contains q || st.pIn.contains pm || pm == zVal || pm < 2 then false
    else if (pm + 1) % q != 0 then false
    else if lookupLB st.lbs q != pm then false
    else if !(extra.all (fun r => st.pIn.contains r && decide ((pm + 1) % r = 0))) then false
    else
      let stIn := { st with
        pIn := pm :: st.pIn
        pNum := (pm + 1) * st.pNum
        pDen := pm * st.pDen
        v2S := v2Nat (pm + 1) + st.v2S
        vzS := vzNat (pm + 1) + st.vzS
        used := q :: (extra ++ st.used)
        hasMod2 := st.hasMod2 || (pm % 3 == 2) }
      let stOut := { st with lbs := (q, pm + 1) :: st.lbs }
      checkCert cfg cIn stIn && checkCert cfg cOut stOut

private structure H2Data (P : Finset ℕ) (a e : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal
  closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p + 1 → q ∈ P
  sqfree : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → ¬ q ^ 2 ∣ p + 1
  uniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
    ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂
  mod3 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂
  a_cases : a = 16 ∨ 48 ≤ a
  e_ge2 : 2 ≤ e
  e_even : e % 2 = 0
  v2_sum : ∑ p ∈ P, (p + 1).factorization 2 = a
  vz_sum : 1 + ∑ p ∈ P, (p + 1).factorization zVal ≤ e
  prod_eq : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
    2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) * (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ))

private structure CfgValid (cfg : Cfg) (P : Finset ℕ) (a e : ℕ) : Prop where
  upDen_pos : 0 < cfg.upDen
  prod_lt : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < (cfg.upNum : ℚ) / (cfg.upDen : ℚ)
  a_ge : cfg.aMin ≤ a
  a_le : ∀ M, cfg.aMax = some M → a ≤ M
  e_ge : cfg.eMin ≤ e
  vz_le : ∀ M, cfg.maxVz = some M → ∑ p ∈ P, (p + 1).factorization zVal ≤ M

private structure StateValid (P : Finset ℕ) (st : State) : Prop where
  nodup : st.pIn.Nodup
  sub : ∀ p ∈ st.pIn, p ∈ P
  pNum_eq : st.pNum = prodNum st.pIn
  pDen_eq : st.pDen = prodDen st.pIn
  v2S_eq : st.v2S = ∑ p ∈ st.pIn.toFinset, (p + 1).factorization 2
  vzS_eq : st.vzS = ∑ p ∈ st.pIn.toFinset, (p + 1).factorization zVal
  used_ok : ∀ q ∈ st.used, ∀ p ∈ P, p ∉ st.pIn → ¬ q ∣ p + 1
  mod2_ok : st.hasMod2 = true → ∀ p ∈ P, p ∉ st.pIn → p % 3 ≠ 2
  roots_ok : ∀ r ∈ R0List, r ∈ P → r ∈ st.pIn ∨ r ∈ st.roots
  lbs_ok : ∀ x ∈ st.lbs, ∀ p ∈ P, p ∉ st.pIn → gFunc p = x.1 → x.2 ≤ p

private lemma prodNum_div_prodDen : ∀ (xs : List ℕ), xs.Nodup → (∀ x ∈ xs, 0 < x) →
    ∏ x ∈ xs.toFinset, (((x : ℚ) + 1) / (x : ℚ)) = (prodNum xs : ℚ) / (prodDen xs : ℚ) := by
  intro xs
  induction xs with
  | nil => intro _ _; simp [prodNum, prodDen]
  | cons a rest ih =>
    intro hnd hpos
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_r⟩
    have hmem : a ∉ rest.toFinset := by simpa using ha_not
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    rw [List.toFinset_cons, Finset.prod_insert hmem, ih hnd_r hrest_pos]
    simp only [prodNum, prodDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_mul_div_comm]

private lemma prodDen_pos : ∀ (xs : List ℕ), (∀ x ∈ xs, 0 < x) → 0 < prodDen xs := by
  intro xs
  induction xs with
  | nil => intro _; decide
  | cons a rest ih =>
    intro h
    exact Nat.mul_pos (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma prodBDen_pos : ∀ (xs : List ℕ), (∀ x ∈ xs, 2 ≤ x) → 0 < prodBDen xs := by
  intro xs
  induction xs with
  | nil => intro _; decide
  | cons a rest ih =>
    intro h
    have ha := h a List.mem_cons_self
    exact Nat.mul_pos (by omega) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma prodB_list_ge : ∀ (xs : List ℕ), (∀ x ∈ xs, 2 ≤ x) →
    ∏ x ∈ xs.toFinset, B x ≤ (prodBNum xs : ℚ) / (prodBDen xs : ℚ) := by
  intro xs
  induction xs with
  | nil => intro _; simp [prodBNum, prodBDen]
  | cons a rest ih =>
    intro hge
    have ha : 2 ≤ a := hge a List.mem_cons_self
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hih := ih hrest
    have hBa : B a = ((a + 1 : ℕ) : ℚ) / ((a - 1 : ℕ) : ℚ) := by
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have hsplit : (prodBNum (a :: rest) : ℚ) / (prodBDen (a :: rest) : ℚ) =
        B a * ((prodBNum rest : ℚ) / (prodBDen rest : ℚ)) := by
      simp only [prodBNum, prodBDen, Nat.cast_mul, hBa]
      rw [div_mul_div_comm]
    rw [hsplit, List.toFinset_cons]
    by_cases hmem : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem hmem]
      calc ∏ x ∈ rest.toFinset, B x
          ≤ 1 * ((prodBNum rest : ℚ) / (prodBDen rest : ℚ)) := by rw [one_mul]; exact hih
        _ ≤ B a * ((prodBNum rest : ℚ) / (prodBDen rest : ℚ)) :=
            mul_le_mul_of_nonneg_right (one_le_B ha) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · rw [Finset.prod_insert hmem]
      exact mul_le_mul_of_nonneg_left hih (B_pos ha).le

private lemma prodB_map_ge : ∀ (xs : List ℕ) (f : ℕ → ℕ), xs.Nodup → (∀ x ∈ xs, 2 ≤ f x) →
    ∏ x ∈ xs.toFinset, B (f x) = (prodBNum (xs.map f) : ℚ) / (prodBDen (xs.map f) : ℚ) := by
  intro xs f
  induction xs with
  | nil => intro _ _; simp [prodBNum, prodBDen]
  | cons a rest ih =>
    intro hnd hge
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_r⟩
    have hmem : a ∉ rest.toFinset := by simpa using ha_not
    have ha : 2 ≤ f a := hge a List.mem_cons_self
    have hrest : ∀ x ∈ rest, 2 ≤ f x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hBa : B (f a) = ((f a + 1 : ℕ) : ℚ) / ((f a - 1 : ℕ) : ℚ) := by
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ f a), Nat.cast_one]
    rw [List.toFinset_cons, Finset.prod_insert hmem, ih hnd_r hrest]
    simp only [List.map_cons, prodBNum, prodBDen, Nat.cast_mul, hBa]
    rw [div_mul_div_comm]

private lemma prod_subset_le {P S : Finset ℕ} (hSP : S ⊆ P) (hP : ∀ p ∈ P, 0 < p) :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
  rw [← Finset.prod_sdiff hSP]
  have h1 : 1 ≤ ∏ p ∈ P \ S, (((p : ℚ) + 1) / (p : ℚ)) :=
    one_le_prod_rat _ _ fun p hp => by
      have hp' : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hP p (Finset.mem_sdiff.mp hp).1)
      rw [one_le_div hp']
      linarith
  have h2 : 0 ≤ ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp =>
      div_nonneg (by positivity) (Nat.cast_nonneg p)
  calc ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))
      = 1 * ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) := (one_mul _).symm
    _ ≤ (∏ p ∈ P \ S, (((p : ℚ) + 1) / (p : ℚ))) * ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) :=
        mul_le_mul_of_nonneg_right h1 h2

private lemma floor_valid {cfg : Cfg} {P : Finset ℕ} {a e : ℕ}
    (hD : H2Data P a e) (hC : CfgValid cfg P a e) {st : State} (hV : StateValid P st)
    {pf : ℕ} (hpf2 : 2 ≤ pf)
    (hchk : cfg.upNum * st.pDen * (pf - 1) ≤ cfg.upDen * st.pNum * pf) :
    ∀ p ∈ P, p ∉ st.pIn → pf ≤ p := by
  intro p hpP hpNot
  by_contra hlt
  have hp_le : p ≤ pf - 1 := by omega
  have hp_pos : 0 < p := (hD.prime p hpP).1.pos
  have hsub : insert p st.pIn.toFinset ⊆ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hpP
    · exact hV.sub x (List.mem_toFinset.mp hx')
  have hp_nmem : p ∉ st.pIn.toFinset := by simpa using hpNot
  have hprod_le := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
  rw [Finset.prod_insert hp_nmem,
    prodNum_div_prodDen st.pIn hV.nodup (fun x hx => (hD.prime x (hV.sub x hx)).1.pos),
    ← hV.pNum_eq, ← hV.pDen_eq] at hprod_le
  have hstep : ((pf : ℚ) / ((pf - 1 : ℕ) : ℚ)) ≤ ((p : ℚ) + 1) / (p : ℚ) := by
    have h1 : (0 : ℚ) < ((pf - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
    rw [div_le_div_iff₀ h1 h2]
    have hple : (p : ℚ) ≤ ((pf - 1 : ℕ) : ℚ) := by exact_mod_cast hp_le
    have hpf_eq : (pf : ℚ) = ((pf - 1 : ℕ) : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ pf)]; push_cast; ring
    nlinarith
  have hden_pos : (0 : ℚ) < (st.pDen : ℚ) :=
    Nat.cast_pos.mpr (hV.pDen_eq ▸ prodDen_pos st.pIn fun x hx => (hD.prime x (hV.sub x hx)).1.pos)
  have hupDen_pos : (0 : ℚ) < (cfg.upDen : ℚ) := Nat.cast_pos.mpr hC.upDen_pos
  have hpfm : (0 : ℚ) < ((pf - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hup_le : (cfg.upNum : ℚ) / (cfg.upDen : ℚ) ≤
      ((pf : ℚ) / ((pf - 1 : ℕ) : ℚ)) * ((st.pNum : ℚ) / (st.pDen : ℚ)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hupDen_pos (mul_pos hpfm hden_pos)]
    have hcast : ((cfg.upNum * st.pDen * (pf - 1) : ℕ) : ℚ) ≤ ((cfg.upDen * st.pNum * pf : ℕ) : ℚ) := by
      exact_mod_cast hchk
    simp only [Nat.cast_mul] at hcast
    linarith
  have hnum_nn : (0 : ℚ) ≤ (st.pNum : ℚ) / (st.pDen : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hup_le' : (cfg.upNum : ℚ) / (cfg.upDen : ℚ) ≤
      (((p : ℚ) + 1) / (p : ℚ)) * ((st.pNum : ℚ) / (st.pDen : ℚ)) :=
    hup_le.trans (mul_le_mul_of_nonneg_right hstep hnum_nn)
  linarith [hC.prod_lt]

private lemma lookupLB_valid {P : Finset ℕ} {a e : ℕ} (hD : H2Data P a e)
    {st : State} (hV : StateValid P st) (q : ℕ) :
    ∀ p ∈ P, p ∉ st.pIn → gFunc p = q → lookupLB st.lbs q ≤ p := by
  have aux : ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, ∀ p ∈ P, p ∉ st.pIn → gFunc p = x.1 → x.2 ≤ p) →
      ∀ p ∈ P, p ∉ st.pIn → gFunc p = q → lookupLB l q ≤ p := by
    intro l
    induction l with
    | nil =>
      intro _ p hpP _ hgp
      dsimp only [lookupLB]
      by_cases hq0 : q = 0
      · subst hq0; omega
      · have hg := gFunc_ne_zero (hgp.symm ▸ hq0)
        rw [hgp] at hg
        have h2d : 2 ∣ p + 1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime p hpP).2.1 h2).elim
          · omega
        have hcop : Nat.Coprime 2 q := coprime_two_of_prime hg.1 hg.2.1
        have h2q : 2 * q ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1
        have hle := Nat.le_of_dvd (by omega) h2q
        omega
    | cons kv rest ih =>
      intro hl p hpP hpNot hgp
      rcases kv with ⟨k, v⟩
      dsimp only [lookupLB]
      split_ifs with hk
      · have hkeq : k = q := by simpa using hk
        exact hl (k, v) List.mem_cons_self p hpP hpNot (hgp.trans hkeq.symm)
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) p hpP hpNot hgp
  exact aux st.lbs hV.lbs_ok

private lemma genZPow_complete (limit q : ℕ) :
    ∀ (fuel cur j : ℕ), j ≤ fuel → 2 * (cur * zVal ^ j) * q - 1 < limit →
      cur * zVal ^ j ∈ genZPow limit q cur fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur j hj _
    have : j = 0 := by omega
    subst this
    simp [genZPow]
  | succ fuel ih =>
    intro cur j hj hlt
    dsimp only [genZPow]
    cases j with
    | zero =>
      simp only [pow_zero, mul_one]
      split_ifs <;> exact List.mem_cons_self
    | succ j' =>
      have hcur_le : cur * zVal ≤ cur * zVal ^ (j' + 1) := by
        have h1 : zVal ≤ zVal ^ (j' + 1) := by
          calc zVal = zVal ^ 1 := (pow_one zVal).symm
            _ ≤ zVal ^ (j' + 1) := Nat.pow_le_pow_right (by have := zVal_ge_four; omega) (by omega)
        exact Nat.mul_le_mul_left cur h1
      have hcond : 2 * (cur * zVal) * q - 1 < limit := by
        have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hcur_le)
        omega
      rw [if_pos hcond]
      apply List.mem_cons_of_mem
      have heq : cur * zVal ^ (j' + 1) = (cur * zVal) * zVal ^ j' := by
        rw [pow_succ', mul_assoc]
      rw [heq] at hlt ⊢
      exact ih (cur * zVal) j' (by omega) hlt

private lemma genDsAux_complete (limit q : ℕ) :
    ∀ (rs acc : List ℕ) (d0 : ℕ) (T : Finset ℕ),
      d0 ∈ acc → T ⊆ rs.toFinset → (∀ r ∈ rs, 1 ≤ r) →
      2 * (d0 * ∏ r ∈ T, r) * q - 1 < limit →
      d0 * ∏ r ∈ T, r ∈ genDsAux limit q acc rs := by
  intro rs
  induction rs with
  | nil =>
    intro acc d0 T hd0 hT _ _
    have hTe : T = ∅ := Finset.subset_empty.mp (by simpa using hT)
    subst hTe
    simpa [genDsAux] using hd0
  | cons r rest ih =>
    intro acc d0 T hd0 hT hpos hlt
    dsimp only [genDsAux]
    by_cases hrT : r ∈ T
    · have hsub : T.erase r ⊆ rest.toFinset := by
        intro x hx
        have hxm := Finset.mem_erase.mp hx
        have hxin := hT hxm.2
        rw [List.toFinset_cons, Finset.mem_insert] at hxin
        exact hxin.resolve_left hxm.1
      have hmul_eq : d0 * ∏ x ∈ T, x = (d0 * r) * ∏ x ∈ T.erase r, x := by
        rw [← Finset.mul_prod_erase T (fun x => x) hrT]; ring
      have hprod_pos : 1 ≤ ∏ x ∈ T.erase r, x :=
        Finset.one_le_prod' fun x hx => hpos x (List.mem_cons_of_mem r (List.mem_toFinset.mp (hsub hx)))
      have hd0r_le : d0 * r ≤ d0 * ∏ x ∈ T, x := by
        rw [hmul_eq]
        exact Nat.le_mul_of_pos_right _ hprod_pos
      have hd0r_lt : 2 * (d0 * r) * q - 1 < limit := by
        have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hd0r_le)
        omega
      have hd0r_mem : d0 * r ∈ acc ++ (acc.map (· * r)).filter (fun d => decide (2 * d * q - 1 < limit)) := by
        rw [List.mem_append]; right
        rw [List.mem_filter, List.mem_map]
        exact ⟨⟨d0, hd0, rfl⟩, by simp [hd0r_lt]⟩
      rw [hmul_eq] at hlt ⊢
      exact ih _ (d0 * r) (T.erase r) hd0r_mem hsub
        (fun x hx => hpos x (List.mem_cons_of_mem r hx)) hlt
    · have hsub : T ⊆ rest.toFinset := by
        intro x hx
        have hxin := hT hx
        rw [List.toFinset_cons, Finset.mem_insert] at hxin
        exact hxin.resolve_left (fun heq => hrT (heq ▸ hx))
      have hd0_mem : d0 ∈ acc ++ (acc.map (· * r)).filter (fun d => decide (2 * d * q - 1 < limit)) :=
        List.mem_append.mpr (Or.inl hd0)
      exact ih _ d0 T hd0_mem hsub (fun x hx => hpos x (List.mem_cons_of_mem r hx)) hlt

private lemma checkPow2_sound (st : State) (oldLB newLB : ℕ) (ds : List ℕ) :
    ∀ (fuel cur : ℕ), checkPow2 st oldLB newLB ds cur fuel = true →
      ∀ m : ℕ, oldLB ≤ 2 ^ m * cur - 1 → 2 ^ m * cur - 1 < newLB →
        checkKilled st ds (2 ^ m * cur - 1) = true := by
  intro fuel
  induction fuel with
  | zero => intro cur h; simp [checkPow2] at h
  | succ fuel ih =>
    intro cur h m hlo hhi
    unfold checkPow2 at h
    by_cases hge : newLB ≤ cur - 1
    · have h1 : cur ≤ 2 ^ m * cur := Nat.le_mul_of_pos_left cur (Nat.pow_pos (by decide))
      omega
    · rw [if_neg hge, Bool.and_eq_true] at h
      cases m with
      | zero =>
        simp only [pow_zero, one_mul] at hlo hhi ⊢
        have hok := h.1
        rw [if_neg (by omega)] at hok
        exact hok
      | succ m' =>
        have heq : 2 ^ (m' + 1) * cur = 2 ^ m' * (2 * cur) := by ring
        rw [heq] at hlo hhi ⊢
        exact ih (2 * cur) h.2 m' hlo hhi

private lemma checkKilled_contradiction {P : Finset ℕ} {a e : ℕ} (hD : H2Data P a e)
    {st : State} (hV : StateValid P st) {ds : List ℕ} {p : ℕ}
    (hpP : p ∈ P) (hpNot : p ∉ st.pIn) (hk : checkKilled st ds p = true) : False := by
  unfold checkKilled at hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_iff_mem, List.any_eq_true] at hk
  have hpp := (hD.prime p hpP).1
  rcases hk with (((((⟨hm2, hmod⟩ | ⟨h3lt, h3d⟩) | ⟨h5lt, h5d⟩) | ⟨h7lt, h7d⟩) | hzeq) | hin) | ⟨d, _, ⟨h1d, hdp⟩, hmod⟩
  · exact hV.mod2_ok hm2 p hpP hpNot hmod
  · rcases hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3d) with h1 | h2 <;> omega
  · rcases hpp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h5d) with h1 | h2 <;> omega
  · rcases hpp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h7d) with h1 | h2 <;> omega
  · exact (hD.prime p hpP).2.2 hzeq
  · exact hpNot hin
  · rcases hpp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private lemma ite_false_eq_true {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hp : P
  · rw [if_pos hp] at h; exact (Bool.false_ne_true h).elim
  · rw [if_neg hp] at h; exact ⟨hp, h⟩

private lemma checkCert_sound {cfg : Cfg} {P : Finset ℕ} {a e : ℕ}
    (hD : H2Data P a e) (hC : CfgValid cfg P a e)
    (mwits z1wits z2wits z3wits z4wits : List (ℕ × ℕ))
    (hmok : checkFamWits 82 mExempt (fun k => 2 ^ k - 1) mwits = true)
    (hz1ok : checkFamWits 33 z1Exempt (fun m => 2 ^ (2 * m) * zVal - 1) z1wits = true)
    (hz2ok : checkFamWits 25 z2Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 2 - 1) z2wits = true)
    (hz3ok : checkFamWits 17 z3Exempt (fun m => 2 ^ (2 * m) * zVal ^ 3 - 1) z3wits = true)
    (hz4ok : checkFamWits 9 z4Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 4 - 1) z4wits = true) :
    ∀ (c : Cert) (st : State), checkCert cfg c st = true → StateValid P st → False := by
  intro c
  induction c with
  | ovf =>
    intro st hchk hV
    simp only [checkCert, decide_eq_true_eq] at hchk
    have hsub : st.pIn.toFinset ⊆ P := fun x hx => hV.sub x (List.mem_toFinset.mp hx)
    have hle := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
    rw [prodNum_div_prodDen st.pIn hV.nodup (fun x hx => (hD.prime x (hV.sub x hx)).1.pos),
      ← hV.pNum_eq, ← hV.pDen_eq] at hle
    have hden_pos : (0 : ℚ) < (st.pDen : ℚ) :=
      Nat.cast_pos.mpr (hV.pDen_eq ▸ prodDen_pos st.pIn fun x hx => (hD.prime x (hV.sub x hx)).1.pos)
    have hupDen_pos : (0 : ℚ) < (cfg.upDen : ℚ) := Nat.cast_pos.mpr hC.upDen_pos
    have hup_le : (cfg.upNum : ℚ) / (cfg.upDen : ℚ) ≤ (st.pNum : ℚ) / (st.pDen : ℚ) := by
      rw [div_le_div_iff₀ hupDen_pos hden_pos]
      have hcast : ((cfg.upNum * st.pDen : ℕ) : ℚ) ≤ ((cfg.upDen * st.pNum : ℕ) : ℚ) := by
        exact_mod_cast hchk
      simp only [Nat.cast_mul] at hcast
      linarith
    linarith [hC.prod_lt]
  | vzOvf =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    cases hM : cfg.maxVz with
    | none => rw [hM] at hchk; exact Bool.false_ne_true hchk
    | some M =>
      rw [hM] at hchk
      simp only [decide_eq_true_eq] at hchk
      have hsub : st.pIn.toFinset ⊆ P := fun x hx => hV.sub x (List.mem_toFinset.mp hx)
      have hle : st.vzS ≤ ∑ p ∈ P, (p + 1).factorization zVal := by
        rw [hV.vzS_eq]
        exact Finset.sum_le_sum_of_subset hsub
      have := hC.vz_le M hM
      omega
  | v2Ovf =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    cases hM : cfg.aMax with
    | none => rw [hM] at hchk; exact Bool.false_ne_true hchk
    | some M =>
      rw [hM] at hchk
      simp only [decide_eq_true_eq] at hchk
      have hsub : st.pIn.toFinset ⊆ P := fun x hx => hV.sub x (List.mem_toFinset.mp hx)
      have hle : st.v2S ≤ a := by
        rw [hV.v2S_eq, ← hD.v2_sum]
        exact Finset.sum_le_sum_of_subset hsub
      have := hC.a_le M hM
      omega
  | udf aLB eLB =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨hbnd, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨hge2_cond, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hbnd
    simp only [decide_eq_true_eq] at hchk
    let openQs := st.pIn.filter (fun q => !(st.used.contains q))
    let openLBs := openQs.map (lookupLB st.lbs)
    have hopen_ge2 : ∀ q ∈ openQs, 2 ≤ lookupLB st.lbs q := by
      intro q hq
      have hall : openLBs.all (fun x => decide (2 ≤ x)) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.eq_false_iff, not_not] at hge2_cond
        exact hge2_cond.1
      have hm : lookupLB st.lbs q ∈ openLBs := List.mem_map_of_mem hq
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hm)
    have hroots_ge2 : ∀ m ∈ st.roots, 2 ≤ m := by
      intro m hm
      have hall : st.roots.all (fun m => decide (2 ≤ m)) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.eq_false_iff, not_not] at hge2_cond
        exact hge2_cond.2
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall m hm)
    have hsub : st.pIn.toFinset ⊆ P := fun x hx => hV.sub x (List.mem_toFinset.mp hx)
    have haLB_le : aLB ≤ a := by
      have hv2_le : st.v2S ≤ a := by
        rw [hV.v2S_eq, ← hD.v2_sum]
        exact Finset.sum_le_sum_of_subset hsub
      have := hC.a_ge
      omega
    have heLB_le : eLB ≤ e := by
      have hvz_le : 1 + st.vzS ≤ e := by
        have h1 : st.vzS ≤ ∑ p ∈ P, (p + 1).factorization zVal := by
          rw [hV.vzS_eq]
          exact Finset.sum_le_sum_of_subset hsub
        have := hD.vz_sum
        omega
      have he_min := hC.e_ge
      have he_ev := hD.e_even
      have he_raw : max cfg.eMin (1 + st.vzS) ≤ e := max_le he_min hvz_le
      have he_bnd : (if max cfg.eMin (1 + st.vzS) % 2 == 1 then max cfg.eMin (1 + st.vzS) + 1
          else max cfg.eMin (1 + st.vzS)) ≤ e := by
        split_ifs with hodd
        · have : max cfg.eMin (1 + st.vzS) % 2 = 1 := by simpa using hodd
          omega
        · exact he_raw
      exact hbnd.2.trans he_bnd
    classical
    let S_in : Finset ℕ := st.pIn.toFinset
    let P' : Finset ℕ := P \ S_in
    have hP_split : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
        (∏ p ∈ S_in, (((p : ℚ) + 1) / (p : ℚ))) * (∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) := by
      rw [mul_comm, Finset.prod_sdiff hsub]
    have hP'_bound : ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ)) ≤
        ∏ r ∈ P'.filter (fun r => gFunc r ∉ P'), B r := by
      refine path_bound gFunc P' ?_ ?_ ?_
      · intro p hp; exact (hD.prime p (Finset.mem_sdiff.mp hp).1).1.two_le
      · intro p hp hgp
        have hpP := (Finset.mem_sdiff.mp hp).1
        have hgpP := (Finset.mem_sdiff.mp hgp).1
        have hg_ne0 : gFunc p ≠ 0 := (hD.prime (gFunc p) hgpP).1.ne_zero
        have hg := gFunc_ne_zero hg_ne0
        have h2d : 2 ∣ p + 1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime p hpP).2.1 h2).elim
          · omega
        have hcop : Nat.Coprime 2 (gFunc p) := coprime_two_of_prime hg.1 hg.2.1
        exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1)
      · intro p hp p' hp' hgp heq
        have hpP := (Finset.mem_sdiff.mp hp).1
        have hp'P := (Finset.mem_sdiff.mp hp').1
        have hgpP := (Finset.mem_sdiff.mp hgp).1
        have hg_ne0 : gFunc p ≠ 0 := (hD.prime (gFunc p) hgpP).1.ne_zero
        have hg := gFunc_ne_zero hg_ne0
        have hg' := gFunc_ne_zero (heq ▸ hg_ne0)
        exact hD.uniq (gFunc p) hg.1 hg.2.1 hg.2.2.1 p hpP p' hp'P hg.2.2.2.1 (heq ▸ hg'.2.2.2.1)
    let R_all := P'.filter (fun r => gFunc r ∉ P')
    let R_true := R_all.filter (fun r => gFunc r = 0)
    let R_att := R_all.filter (fun r => gFunc r ≠ 0)
    have hR_split : ∏ r ∈ R_all, B r = (∏ r ∈ R_true, B r) * (∏ r ∈ R_att, B r) :=
      (Finset.prod_filter_mul_prod_filter_not R_all (fun r => gFunc r = 0) B).symm
    let R_exp := R_true.filter (fun r => r ∈ R0List)
    let R_tail := R_true.filter (fun r => r ∉ R0List)
    have hRt_split : ∏ r ∈ R_true, B r = (∏ r ∈ R_exp, B r) * (∏ r ∈ R_tail, B r) :=
      (Finset.prod_filter_mul_prod_filter_not R_true (fun r => r ∈ R0List) B).symm
    have hRexp_le : ∏ r ∈ R_exp, B r ≤ (prodBNum st.roots : ℚ) / (prodBDen st.roots : ℚ) := by
      have hsub_r : R_exp ⊆ st.roots.toFinset := by
        intro r hr
        have hrRt := (Finset.mem_filter.mp hr).1
        have hrR0 := (Finset.mem_filter.mp hr).2
        have hrP' := (Finset.mem_filter.mp (Finset.mem_filter.mp hrRt).1).1
        have hrP := (Finset.mem_sdiff.mp hrP').1
        have hrNot : r ∉ st.pIn := fun h => (Finset.mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        exact List.mem_toFinset.mpr ((hV.roots_ok r hrR0 hrP).resolve_left hrNot)
      have hle1 : ∏ r ∈ R_exp, B r ≤ ∏ r ∈ st.roots.toFinset, B r := by
        rw [← Finset.prod_sdiff hsub_r]
        have h1 : 1 ≤ ∏ r ∈ st.roots.toFinset \ R_exp, B r :=
          one_le_prod_rat _ _ fun r hr => one_le_B (hroots_ge2 r (List.mem_toFinset.mp (Finset.mem_sdiff.mp hr).1))
        have h2 : 0 ≤ ∏ r ∈ R_exp, B r :=
          Finset.prod_nonneg fun r hr => (B_pos (hroots_ge2 r (List.mem_toFinset.mp (hsub_r hr)))).le
        exact le_mul_of_one_le_left h2 h1
      exact hle1.trans (prodB_list_ge st.roots hroots_ge2)
    have hRtail_lt : ∏ r ∈ R_tail, B r < (tailNum : ℚ) / (tailDen : ℚ) :=
      tail_prod_lt
        (fun r hr => hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1)
        (fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2)
        (fun r hr => (Finset.mem_filter.mp hr).2)
        mwits z1wits z2wits z3wits z4wits hmok hz1ok hz2ok hz3ok hz4ok
    have hRatt_le : ∏ r ∈ R_att, B r ≤ (prodBNum openLBs : ℚ) / (prodBDen openLBs : ℚ) := by
      have hmaps : ∀ r ∈ R_att, gFunc r ∈ openQs.toFinset := by
        intro r hr
        have hrRall := (Finset.mem_filter.mp hr).1
        have hne0 := (Finset.mem_filter.mp hr).2
        have hrP' := (Finset.mem_filter.mp hrRall).1
        have hnotP' := (Finset.mem_filter.mp hrRall).2
        have hrP := (Finset.mem_sdiff.mp hrP').1
        have hrNot : r ∉ st.pIn := fun h => (Finset.mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        have hg := gFunc_ne_zero hne0
        have hgrP : gFunc r ∈ P := hD.closed r hrP (gFunc r) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
        have hgr_in : gFunc r ∈ st.pIn := by
          by_contra hnot
          exact hnotP' (Finset.mem_sdiff.mpr ⟨hgrP, fun hm => hnot (List.mem_toFinset.mp hm)⟩)
        have hgr_nused : gFunc r ∉ st.used := fun hu => hV.used_ok (gFunc r) hu r hrP hrNot hg.2.2.2.1
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hgr_in, by simp [hgr_nused]⟩
      have hinj : Set.InjOn gFunc (R_att : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hne0 := (Finset.mem_filter.mp hr₁).2
        have hr₁P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1).1
        have hr₂P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1).1
        have hg1 := gFunc_ne_zero hne0
        have hg2 := gFunc_ne_zero (heq ▸ hne0)
        exact hD.uniq (gFunc r₁) hg1.1 hg1.2.1 hg1.2.2.1 r₁ hr₁P r₂ hr₂P hg1.2.2.2.1 (heq ▸ hg2.2.2.2.1)
      have hle1 : ∏ r ∈ R_att, B r ≤ ∏ r ∈ R_att, B (lookupLB st.lbs (gFunc r)) := by
        refine Finset.prod_le_prod (fun r hr =>
          (B_pos (hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1.two_le).le) ?_
        intro r hr
        have hq := hmaps r hr
        have hlb_ge2 := hopen_ge2 (gFunc r) (List.mem_toFinset.mp hq)
        have hrP' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hrP := (Finset.mem_sdiff.mp hrP').1
        have hrNot : r ∉ st.pIn := fun h => (Finset.mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        exact B_anti hlb_ge2 (lookupLB_valid hD hV (gFunc r) r hrP hrNot rfl)
      have hle2 : ∏ r ∈ R_att, B (lookupLB st.lbs (gFunc r)) ≤
          ∏ q ∈ openQs.toFinset, B (lookupLB st.lbs q) := by
        have himg := Finset.prod_image (f := fun q => B (lookupLB st.lbs q)) hinj
        rw [← himg]
        have hsub_i : R_att.image gFunc ⊆ openQs.toFinset := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
          exact hmaps r hr
        rw [← Finset.prod_sdiff hsub_i]
        have h1 : 1 ≤ ∏ q ∈ openQs.toFinset \ R_att.image gFunc, B (lookupLB st.lbs q) :=
          one_le_prod_rat _ _ fun q hq =>
            one_le_B (hopen_ge2 q (List.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1))
        have h2 : 0 ≤ ∏ q ∈ R_att.image gFunc, B (lookupLB st.lbs q) :=
          Finset.prod_nonneg fun q hq => (B_pos (hopen_ge2 q (List.mem_toFinset.mp (hsub_i hq)))).le
        exact le_mul_of_one_le_left h2 h1
      have hopen_nd : openQs.Nodup := hV.nodup.filter _
      have heq3 := prodB_map_ge openQs (lookupLB st.lbs) hopen_nd hopen_ge2
      exact (hle1.trans hle2).trans_eq heq3
    have hSin_eq : ∏ p ∈ S_in, (((p : ℚ) + 1) / (p : ℚ)) = (st.pNum : ℚ) / (st.pDen : ℚ) := by
      rw [hV.pNum_eq, hV.pDen_eq]
      exact prodNum_div_prodDen st.pIn hV.nodup (fun x hx => (hD.prime x (hV.sub x hx)).1.pos)
    have hP_lt : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) <
        ((st.pNum * prodBNum st.roots * prodBNum openLBs * tailNum : ℕ) : ℚ) /
        ((st.pDen * prodBDen st.roots * prodBDen openLBs * tailDen : ℕ) : ℚ) := by
      have hRexp_pos : 0 < ∏ r ∈ R_exp, B r :=
        Finset.prod_pos fun r hr =>
          B_pos (hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1).1.two_le
      have hRtail_pos : 0 < ∏ r ∈ R_tail, B r :=
        Finset.prod_pos fun r hr =>
          B_pos (hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1).1.two_le
      have hRatt_pos : 0 < ∏ r ∈ R_att, B r :=
        Finset.prod_pos fun r hr =>
          B_pos (hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1.two_le
      have hSin_pos : (0 : ℚ) < (st.pNum : ℚ) / (st.pDen : ℚ) := by
        rw [← hSin_eq]
        exact Finset.prod_pos fun p hp => div_pos (by positivity) (Nat.cast_pos.mpr (hD.prime p (hsub hp)).1.pos)
      have htail_pos : (0 : ℚ) < (tailNum : ℚ) / (tailDen : ℚ) := lt_trans hRtail_pos hRtail_lt
      have hRt_lt : (∏ r ∈ R_exp, B r) * (∏ r ∈ R_tail, B r) <
          ((prodBNum st.roots : ℚ) / (prodBDen st.roots : ℚ)) * ((tailNum : ℚ) / (tailDen : ℚ)) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hRtail_lt hRexp_pos)
          (mul_le_mul_of_nonneg_right hRexp_le htail_pos.le)
      have hRt_rhs_pos : (0 : ℚ) < ((prodBNum st.roots : ℚ) / (prodBDen st.roots : ℚ)) * ((tailNum : ℚ) / (tailDen : ℚ)) :=
        lt_trans (mul_pos hRexp_pos hRtail_pos) hRt_lt
      have hRall_lt : ((∏ r ∈ R_exp, B r) * (∏ r ∈ R_tail, B r)) * (∏ r ∈ R_att, B r) <
          (((prodBNum st.roots : ℚ) / (prodBDen st.roots : ℚ)) * ((tailNum : ℚ) / (tailDen : ℚ))) *
            ((prodBNum openLBs : ℚ) / (prodBDen openLBs : ℚ)) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hRt_lt hRatt_pos)
          (mul_le_mul_of_nonneg_left hRatt_le hRt_rhs_pos.le)
      have hcomb : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) <
          ((st.pNum : ℚ) / (st.pDen : ℚ)) *
          ((((prodBNum st.roots : ℚ) / (prodBDen st.roots : ℚ)) * ((tailNum : ℚ) / (tailDen : ℚ))) *
            ((prodBNum openLBs : ℚ) / (prodBDen openLBs : ℚ))) := by
        rw [hP_split, hSin_eq]
        refine mul_lt_mul_of_pos_left ?_ hSin_pos
        exact lt_of_le_of_lt hP'_bound (by rw [hR_split, hRt_split]; exact hRall_lt)
      refine lt_of_lt_of_eq hcomb ?_
      simp only [Nat.cast_mul]
      ring
    have hden_pos : (0 : ℚ) < ((st.pDen * prodBDen st.roots * prodBDen openLBs * tailDen : ℕ) : ℚ) := by
      have h1 := hV.pDen_eq ▸ prodDen_pos st.pIn fun x hx => (hD.prime x (hV.sub x hx)).1.pos
      have h2 := prodBDen_pos st.roots hroots_ge2
      have h3 := prodBDen_pos openLBs (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hopen_ge2 q hq)
      have h4 : 0 < tailDen := by
        dsimp only [tailDen]
        refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ?_) ?_) ?_) ?_) ?_ <;>
          (unfold zVal; norm_num)
      exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4)
    have hlowDen_pos : (0 : ℚ) < (((2 ^ aLB + 1) * (zVal ^ eLB + 1) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have hrat_le : ((st.pNum * prodBNum st.roots * prodBNum openLBs * tailNum : ℕ) : ℚ) /
        ((st.pDen * prodBDen st.roots * prodBDen openLBs * tailDen : ℕ) : ℚ) ≤
        ((2 * 2 ^ aLB * zVal ^ eLB : ℕ) : ℚ) / (((2 ^ aLB + 1) * (zVal ^ eLB + 1) : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ hden_pos hlowDen_pos]
      have hcast : (((st.pNum * prodBNum st.roots * prodBNum openLBs * tailNum) * ((2 ^ aLB + 1) * (zVal ^ eLB + 1)) : ℕ) : ℚ) ≤
          (((st.pDen * prodBDen st.roots * prodBDen openLBs * tailDen) * (2 * 2 ^ aLB * zVal ^ eLB) : ℕ) : ℚ) := by
        exact_mod_cast hchk
      simp only [Nat.cast_mul] at hcast ⊢
      linarith
    have hlow_le : ((2 * 2 ^ aLB * zVal ^ eLB : ℕ) : ℚ) / (((2 ^ aLB + 1) * (zVal ^ eLB + 1) : ℕ) : ℚ) ≤
        ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
      rw [hD.prod_eq]
      have h2a_ge : 2 ^ aLB ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) haLB_le
      have hze_ge : zVal ^ eLB ≤ zVal ^ e := Nat.pow_le_pow_right (by have := zVal_ge_four; omega) heLB_le
      have h2a_q : ((2 ^ aLB : ℕ) : ℚ) / ((2 ^ aLB + 1 : ℕ) : ℚ) ≤
          ((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact frac_mono_rat (Nat.cast_nonneg _) (by exact_mod_cast h2a_ge)
      have hze_q : ((zVal ^ eLB : ℕ) : ℚ) / ((zVal ^ eLB + 1 : ℕ) : ℚ) ≤
          ((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact frac_mono_rat (Nat.cast_nonneg _) (by exact_mod_cast hze_ge)
      have hlhs : ((2 * 2 ^ aLB * zVal ^ eLB : ℕ) : ℚ) / (((2 ^ aLB + 1) * (zVal ^ eLB + 1) : ℕ) : ℚ) =
          2 * (((2 ^ aLB : ℕ) : ℚ) / ((2 ^ aLB + 1 : ℕ) : ℚ)) * (((zVal ^ eLB : ℕ) : ℚ) / ((zVal ^ eLB + 1 : ℕ) : ℚ)) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hlhs]
      have hpos1 : (0 : ℚ) ≤ 2 * (((2 ^ aLB : ℕ) : ℚ) / ((2 ^ aLB + 1 : ℕ) : ℚ)) :=
        mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hpos2 : (0 : ℚ) ≤ ((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc 2 * (((2 ^ aLB : ℕ) : ℚ) / ((2 ^ aLB + 1 : ℕ) : ℚ)) * (((zVal ^ eLB : ℕ) : ℚ) / ((zVal ^ eLB + 1 : ℕ) : ℚ))
          ≤ 2 * (((2 ^ aLB : ℕ) : ℚ) / ((2 ^ aLB + 1 : ℕ) : ℚ)) * (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left hze_q hpos1
        _ ≤ 2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) * (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_q (by norm_num)) hpos2
    linarith
  | dr m cOut ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, beq_iff_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
    have hmNotP : m ∉ P := by
      intro hmP
      have hsub : insert m st.pIn.toFinset ⊆ P := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmP
        · exact hV.sub x (List.mem_toFinset.mp hx')
      have hm_nmem : m ∉ st.pIn.toFinset := by simpa using h1.1.2
      have hle := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
      rw [Finset.prod_insert hm_nmem,
        prodNum_div_prodDen st.pIn hV.nodup (fun x hx => (hD.prime x (hV.sub x hx)).1.pos),
        ← hV.pNum_eq, ← hV.pDen_eq] at hle
      have hden_pos : (0 : ℚ) < (st.pDen : ℚ) :=
        Nat.cast_pos.mpr (hV.pDen_eq ▸ prodDen_pos st.pIn fun x hx => (hD.prime x (hV.sub x hx)).1.pos)
      have hupDen_pos : (0 : ℚ) < (cfg.upDen : ℚ) := Nat.cast_pos.mpr hC.upDen_pos
      have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
      have hup_le : (cfg.upNum : ℚ) / (cfg.upDen : ℚ) ≤
          (((m : ℚ) + 1) / (m : ℚ)) * ((st.pNum : ℚ) / (st.pDen : ℚ)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hupDen_pos (mul_pos hm_pos hden_pos)]
        have hcast : ((cfg.upNum * st.pDen * m : ℕ) : ℚ) ≤ ((cfg.upDen * st.pNum * (m + 1) : ℕ) : ℚ) := by
          exact_mod_cast h2
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
        linarith
      linarith [hC.prod_lt]
    refine ih { st with roots := st.roots.filter (fun x => x != m) } hchk
      ⟨hV.nodup, hV.sub, hV.pNum_eq, hV.pDen_eq, hV.v2S_eq, hV.vzS_eq, hV.used_ok, hV.mod2_ok, ?_, hV.lbs_ok⟩
    intro r hrR0 hrP
    rcases hV.roots_ok r hrR0 hrP with hin | hrt
    · exact Or.inl hin
    · exact Or.inr (List.mem_filter.mpr ⟨hrt, by simp [show r ≠ m from fun heq => hmNotP (heq ▸ hrP)]⟩)
  | drz m cOut ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    cases hM : cfg.maxVz with
    | none => rw [hM] at hchk; exact Bool.false_ne_true hchk
    | some M =>
      rw [hM] at hchk
      obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
      obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
      simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
        List.contains_iff_mem, not_or, not_not] at h1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
      have hmNotP : m ∉ P := by
        intro hmP
        have hsub : insert m st.pIn.toFinset ⊆ P := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hmP
          · exact hV.sub x (List.mem_toFinset.mp hx')
        have hm_nmem : m ∉ st.pIn.toFinset := by simpa using h1.2
        have hsum_le : ∑ p ∈ insert m st.pIn.toFinset, (p + 1).factorization zVal ≤
            ∑ p ∈ P, (p + 1).factorization zVal := Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_insert hm_nmem, ← hV.vzS_eq, ← vzNat_eq (by omega : 0 < m + 1)] at hsum_le
        have := hC.vz_le M hM
        omega
      refine ih { st with roots := st.roots.filter (fun x => x != m) } hchk
        ⟨hV.nodup, hV.sub, hV.pNum_eq, hV.pDen_eq, hV.v2S_eq, hV.vzS_eq, hV.used_ok, hV.mod2_ok, ?_, hV.lbs_ok⟩
      intro r hrR0 hrP
      rcases hV.roots_ok r hrR0 hrP with hin | hrt
      · exact Or.inl hin
      · exact Or.inr (List.mem_filter.mpr ⟨hrt, by simp [show r ≠ m from fun heq => hmNotP (heq ▸ hrP)]⟩)
  | br m cIn cOut ihIn ihOut =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    rw [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, not_or, not_not] at h1
    by_cases hmP : m ∈ P
    · have hm_nmem : m ∉ st.pIn.toFinset := by simpa using h1.2
      refine ihIn _ hchk.1 ⟨List.nodup_cons.mpr ⟨h1.2, hV.nodup⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hmP
        · exact hV.sub p hp'
      · simp [prodNum, hV.pNum_eq]
      · simp [prodDen, hV.pDen_eq]
      · simp only [List.toFinset_cons, Finset.sum_insert hm_nmem, hV.v2S_eq, v2Nat_eq (Nat.succ_pos m)]
      · simp only [List.toFinset_cons, Finset.sum_insert hm_nmem, hV.vzS_eq, vzNat_eq (Nat.succ_pos m)]
      · intro q hq p hpP hpNot
        exact hV.used_ok q hq p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm))
      · intro hm2 p hpP hpNot
        simp only [Bool.or_eq_true, beq_iff_eq] at hm2
        rcases hm2 with hm2' | hm_mod
        · exact hV.mod2_ok hm2' p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm))
        · intro hp_mod
          exact hpNot ((hD.mod3 p hpP m hmP hp_mod hm_mod).symm ▸ List.mem_cons_self)
      · intro r hrR0 hrP
        by_cases hrm : r = m
        · subst hrm; exact Or.inl List.mem_cons_self
        · rcases hV.roots_ok r hrR0 hrP with hin | hrt
          · exact Or.inl (List.mem_cons_of_mem m hin)
          · exact Or.inr (List.mem_filter.mpr ⟨hrt, by simp [hrm]⟩)
      · intro x hx p hpP hpNot hgp
        exact hV.lbs_ok x hx p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm)) hgp
    · refine ihOut _ hchk.2 ⟨hV.nodup, hV.sub, hV.pNum_eq, hV.pDen_eq, hV.v2S_eq, hV.vzS_eq,
        hV.used_ok, hV.mod2_ok, ?_, hV.lbs_ok⟩
      intro r hrR0 hrP
      rcases hV.roots_ok r hrR0 hrP with hin | hrt
      · exact Or.inl hin
      · exact Or.inr (List.mem_filter.mpr ⟨hrt, by simp [show r ≠ m from fun heq => hmP (heq ▸ hrP)]⟩)
  | rf q pf nxt ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
    refine ih _ hchk ⟨hV.nodup, hV.sub, hV.pNum_eq, hV.pDen_eq, hV.v2S_eq, hV.vzS_eq,
      hV.used_ok, hV.mod2_ok, hV.roots_ok, ?_⟩
    intro x hx p hpP hpNot hgp
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact floor_valid hD hC hV (by omega) h2 p hpP hpNot
    · exact hV.lbs_ok x hx' p hpP hpNot hgp
  | rd q newLB pf ds nxt ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h3, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h4, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h5, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      decide_eq_true_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h3 h4
    have hall : (genDs newLB q (match cfg.maxVz with | some M => M - st.vzS | none => Nat.log2 newLB + 1)
        (st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r)))).all
        (fun d => checkPow2 st (max (lookupLB st.lbs q) pf) newLB ds (2 * d * q) (Nat.log2 newLB + 3)) = true := by
      simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using h5
    refine ih _ hchk ⟨hV.nodup, hV.sub, hV.pNum_eq, hV.pDen_eq, hV.v2S_eq, hV.vzS_eq,
      hV.used_ok, hV.mod2_ok, hV.roots_ok, ?_⟩
    intro x hx p hpP hpNot hgp
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_contra hlt
      have hp_lt : p < newLB := by omega
      have hp_ge_old : max (lookupLB st.lbs q) pf ≤ p :=
        max_le (lookupLB_valid hD hV q p hpP hpNot hgp) (floor_valid hD hC hV (by omega) h3 p hpP hpNot)
      have hqP : q ∈ P := hV.sub q h1.1.1
      have hqp : q.Prime := (hD.prime q hqP).1
      have hq2 : q ≠ 2 := (hD.prime q hqP).2.1
      have hqz : q ≠ zVal := (hD.prime q hqP).2.2
      have hg_ne0 : gFunc p ≠ 0 := by rw [hgp]; exact hqp.ne_zero
      have hg := gFunc_ne_zero hg_ne0
      rw [hgp] at hg
      let openAbove := st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r))
      let T : Finset ℕ := (((p + 1).primeFactors.erase 2).erase zVal).erase q
      have hT_sub : T ⊆ openAbove.toFinset := by
        intro r hr
        have hr1 := Finset.mem_erase.mp hr
        have hr2 := Finset.mem_erase.mp hr1.2
        have hr3 := Finset.mem_erase.mp hr2.2
        have hrp := Nat.prime_of_mem_primeFactors hr3.2
        have hrd := Nat.dvd_of_mem_primeFactors hr3.2
        have hrP : r ∈ P := hD.closed p hpP r hrp hr3.1 hr2.1 hrd
        have hqr : q < r := lt_of_le_of_ne (hg.2.2.2.2 r hrp hr3.1 hr2.1 hrd) hr1.1.symm
        have hr_nused : r ∉ st.used := fun hu => hV.used_ok r hu p hpP hpNot hrd
        have hr_in : r ∈ st.pIn := by
          by_contra hr_not
          have hpf_le := floor_valid hD hC hV (by omega) h3 r hrP hr_not
          have h2d : 2 ∣ p + 1 := by
            rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
            · exact ((hD.prime p hpP).2.1 h2p).elim
            · omega
          have hcop1 : Nat.Coprime 2 q := coprime_two_of_prime hqp hq2
          have h2q : 2 * q ∣ p + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1
          have hcop2 : Nat.Coprime (2 * q) r :=
            ((coprime_two_of_prime hrp hr3.1).mul_left
              ((hqp.coprime_iff_not_dvd).mpr fun h => (ne_of_lt hqr) ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp h)))
          have hle := Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd h2q hrd)
          have hmul := Nat.mul_le_mul_left (2 * q) hpf_le
          omega
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hr_in, by simp [hr_nused, hqr]⟩
      have h2mem : 2 ∈ (p + 1).primeFactors := by
        have h2d : 2 ∣ p + 1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
          · exact ((hD.prime p hpP).2.1 h2p).elim
          · omega
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, by omega⟩
      have hqmem : q ∈ ((p + 1).primeFactors.erase 2).erase zVal :=
        Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hq2,
          Nat.mem_primeFactors.mpr ⟨hqp, hg.2.2.2.1, by omega⟩⟩⟩
      have hfac_eq1 : ∀ r ∈ T, (p + 1).factorization r = 1 := by
        intro r hr
        have hr_in := hT_sub hr
        rw [List.mem_toFinset] at hr_in
        have hrP := hV.sub r (List.mem_filter.mp hr_in).1
        obtain ⟨hrp, hr2, hrz⟩ := hD.prime r hrP
        have hrd : r ∣ p + 1 := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).2
        have hge1 := (hrp.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp hrd
        have hlt2 : ¬ 2 ≤ (p + 1).factorization r := fun h2 =>
          hD.sqfree p hpP r hrp hr2 hrz ((hrp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
        omega
      have hq_fac1 : (p + 1).factorization q = 1 := by
        have hge1 := (hqp.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp hg.2.2.2.1
        have hlt2 : ¬ 2 ≤ (p + 1).factorization q := fun h2 =>
          hD.sqfree p hpP q hqp hq2 hqz ((hqp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
        omega
      have h2_ge1 : 1 ≤ (p + 1).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp (Nat.dvd_of_mem_primeFactors h2mem)
      set j := (p + 1).factorization zVal
      set D0 := ∏ r ∈ T, r
      set D := zVal ^ j * D0
      have hp1_eq : p + 1 = 2 ^ ((p + 1).factorization 2) * D * q := by
        have hself := (prod_primeFactors_pow_self (by omega : p + 1 ≠ 0)).symm
        rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _)] at hself
        by_cases hzmem : zVal ∈ (p + 1).primeFactors.erase 2
        · rw [← Finset.insert_erase hzmem, Finset.prod_insert (Finset.notMem_erase zVal _),
            ← Finset.insert_erase hqmem, Finset.prod_insert (Finset.notMem_erase q _)] at hself
          rw [hq_fac1, pow_one] at hself
          have hTprod : ∏ r ∈ T, r ^ (p + 1).factorization r = D0 :=
            Finset.prod_congr rfl fun r hr => by rw [hfac_eq1 r hr, pow_one]
          rw [hTprod] at hself
          exact hself.trans (by ring)
        · have hj0 : j = 0 := by
            by_contra hne0
            have hzm : zVal ∈ (p + 1).primeFactors :=
              Nat.support_factorization (p + 1) ▸ Finsupp.mem_support_iff.mpr hne0
            exact hzmem (Finset.mem_erase.mpr ⟨zVal_ne_two, hzm⟩)
          have herase_eq : ((p + 1).primeFactors.erase 2).erase zVal = (p + 1).primeFactors.erase 2 :=
            Finset.erase_eq_of_notMem hzmem
          rw [← herase_eq, ← Finset.insert_erase hqmem, Finset.prod_insert (Finset.notMem_erase q _)] at hself
          rw [hq_fac1, pow_one] at hself
          have hTprod : ∏ r ∈ T, r ^ (p + 1).factorization r = D0 :=
            Finset.prod_congr rfl fun r hr => by rw [hfac_eq1 r hr, pow_one]
          rw [hTprod] at hself
          calc p + 1 = 2 ^ (p + 1).factorization 2 * (q * D0) := hself
            _ = 2 ^ (p + 1).factorization 2 * (zVal ^ j * D0) * q := by rw [hj0, pow_zero, one_mul]; ring
      have hD_le : 2 * D * q - 1 < newLB := by
        have h2le : 2 ≤ 2 ^ ((p + 1).factorization 2) := by
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ ((p + 1).factorization 2) := Nat.pow_le_pow_right (by decide) h2_ge1
        have hmul := Nat.mul_le_mul_right q (Nat.mul_le_mul_right D h2le)
        omega
      have hD0_pos : 1 ≤ D0 :=
        Finset.one_le_prod' fun r hr => (hD.prime r (hV.sub r (List.mem_filter.mp (List.mem_toFinset.mp (hT_sub hr))).1)).1.pos
      have hz_lt : 2 * (1 * zVal ^ j) * q - 1 < newLB := by
        have hle : 1 * zVal ^ j ≤ D := by
          rw [one_mul]; exact Nat.le_mul_of_pos_right _ hD0_pos
        have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hle)
        omega
      have hj_le : j ≤ (match cfg.maxVz with | some M => M - st.vzS | none => Nat.log2 newLB + 1) := by
        cases hM : cfg.maxVz with
        | some M =>
          dsimp only
          have hsub_ins : insert p st.pIn.toFinset ⊆ P := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hpP
            · exact hV.sub y (List.mem_toFinset.mp hy')
          have hp_nmem : p ∉ st.pIn.toFinset := by simpa using hpNot
          have hsum_le : ∑ y ∈ insert p st.pIn.toFinset, (y + 1).factorization zVal ≤
              ∑ y ∈ P, (y + 1).factorization zVal := Finset.sum_le_sum_of_subset hsub_ins
          rw [Finset.sum_insert hp_nmem, ← hV.vzS_eq] at hsum_le
          have := hC.vz_le M hM
          omega
        | none =>
          dsimp only
          have h2j : 2 ^ j ≤ zVal ^ j := Nat.pow_le_pow_left (by have := zVal_ge_four; omega) j
          have hq2' : 2 ≤ q := hqp.two_le
          have hpow_le : 2 ^ j ≤ newLB := by
            have h2le : 2 * 2 ^ j ≤ 2 * zVal ^ j := Nat.mul_le_mul_left 2 h2j
            have h4le : 2 * 2 ^ j * 2 ≤ 2 * zVal ^ j * q := Nat.mul_le_mul h2le hq2'
            have h1 : 2 * (1 * zVal ^ j) * q = 2 * zVal ^ j * q := by rw [one_mul]
            omega
          have hne0 : newLB ≠ 0 := by omega
          have hlog : j ≤ Nat.log2 newLB := (Nat.le_log2 hne0).mpr hpow_le
          omega
      have hz_mem : 1 * zVal ^ j ∈ genZPow newLB q 1
          (match cfg.maxVz with | some M => M - st.vzS | none => Nat.log2 newLB + 1) :=
        genZPow_complete newLB q _ 1 j hj_le hz_lt
      have hD_mem : D ∈ genDs newLB q
          (match cfg.maxVz with | some M => M - st.vzS | none => Nat.log2 newLB + 1) openAbove := by
        dsimp only [genDs]
        have h1 : 1 * zVal ^ j * D0 = D := by rw [one_mul]
        rw [← h1]
        exact genDsAux_complete newLB q openAbove _ (1 * zVal ^ j) T hz_mem hT_sub
          (fun r hr => (hD.prime r (hV.sub r (List.mem_filter.mp hr).1)).1.pos) (by simpa [one_mul] using hD_le)
      have hpow_ok := List.all_eq_true.mp hall D hD_mem
      set m := (p + 1).factorization 2 - 1
      have hm_eq : 2 ^ m * (2 * D * q) - 1 = p := by
        have h1 : 2 ^ m * (2 * D * q) = 2 ^ (m + 1) * D * q := by rw [pow_succ]; ring
        have h2 : m + 1 = (p + 1).factorization 2 := Nat.sub_add_cancel h2_ge1
        rw [h1, h2]
        omega
      have hkilled := checkPow2_sound st (max (lookupLB st.lbs q) pf) newLB ds (Nat.log2 newLB + 3)
        (2 * D * q) hpow_ok m (hm_eq.symm ▸ hp_ge_old) (hm_eq.symm ▸ hp_lt)
      rw [hm_eq] at hkilled
      exact checkKilled_contradiction hD hV hpP hpNot hkilled
    · exact hV.lbs_ok x hx' p hpP hpNot hgp
  | bp q pm extra cIn cOut ihIn ihOut =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h3, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h4, hchk⟩ := ite_false_eq_true hchk
    rw [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq, not_or, not_not, not_lt] at h1
    have hq_dvd : q ∣ pm + 1 := Nat.dvd_of_mod_eq_zero (by simpa [bne_iff_ne] using h2)
    have hlb_eq : lookupLB st.lbs q = pm := by simpa [bne_iff_ne] using h3
    have hextra_ok : ∀ r ∈ extra, r ∈ st.pIn ∧ r ∣ pm + 1 := by
      intro r hr
      have ha : extra.all (fun r => st.pIn.contains r && decide ((pm + 1) % r = 0)) = true := by
        simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using h4
      have hmr := List.all_eq_true.mp ha r hr
      simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hmr
      exact ⟨hmr.1, Nat.dvd_of_mod_eq_zero hmr.2⟩
    by_cases hpmP : pm ∈ P
    · have hpm_nmem : pm ∉ st.pIn.toFinset := by simpa using h1.1.1.2
      refine ihIn _ hchk.1 ⟨List.nodup_cons.mpr ⟨h1.1.1.2, hV.nodup⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hpmP
        · exact hV.sub p hp'
      · simp [prodNum, hV.pNum_eq]
      · simp [prodDen, hV.pDen_eq]
      · simp only [List.toFinset_cons, Finset.sum_insert hpm_nmem, hV.v2S_eq, v2Nat_eq (Nat.succ_pos pm)]
      · simp only [List.toFinset_cons, Finset.sum_insert hpm_nmem, hV.vzS_eq, vzNat_eq (Nat.succ_pos pm)]
      · intro r hr p hpP hpNot hrd
        have hp_not_old : p ∉ st.pIn := fun hm => hpNot (List.mem_cons_of_mem pm hm)
        have hp_ne_pm : p ≠ pm := fun heq => hpNot (heq ▸ List.mem_cons_self)
        rcases List.mem_cons.mp hr with rfl | hr'
        · have hqP := hV.sub r h1.1.1.1.1
          obtain ⟨hqp, hq2, hqz⟩ := hD.prime r hqP
          exact hp_ne_pm (hD.uniq r hqp hq2 hqz p hpP pm hpmP hrd hq_dvd)
        · rcases List.mem_append.mp hr' with hre | hru
          · obtain ⟨hr_in, hrd_pm⟩ := hextra_ok r hre
            obtain ⟨hrp, hr2, hrz⟩ := hD.prime r (hV.sub r hr_in)
            exact hp_ne_pm (hD.uniq r hrp hr2 hrz p hpP pm hpmP hrd hrd_pm)
          · exact hV.used_ok r hru p hpP hp_not_old hrd
      · intro hm2 p hpP hpNot hp_mod
        have hp_not_old : p ∉ st.pIn := fun hm => hpNot (List.mem_cons_of_mem pm hm)
        simp only [Bool.or_eq_true, beq_iff_eq] at hm2
        rcases hm2 with hm2' | hpm_mod
        · exact hV.mod2_ok hm2' p hpP hp_not_old hp_mod
        · exact hpNot ((hD.mod3 p hpP pm hpmP hp_mod hpm_mod).symm ▸ List.mem_cons_self)
      · intro r hrR0 hrP
        rcases hV.roots_ok r hrR0 hrP with hin | hrt
        · exact Or.inl (List.mem_cons_of_mem pm hin)
        · exact Or.inr hrt
      · intro x hx p hpP hpNot hgp
        exact hV.lbs_ok x hx p hpP (fun hm => hpNot (List.mem_cons_of_mem pm hm)) hgp
    · refine ihOut _ hchk.2 ⟨hV.nodup, hV.sub, hV.pNum_eq, hV.pDen_eq, hV.v2S_eq, hV.vzS_eq,
        hV.used_ok, hV.mod2_ok, hV.roots_ok, ?_⟩
      intro x hx p hpP hpNot hgp
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hle := lookupLB_valid hD hV q p hpP hpNot hgp
        rw [hlb_eq] at hle
        have hne : p ≠ pm := fun heq => hpmP (heq ▸ hpP)
        omega
      · exact hV.lbs_ok x hx' p hpP hpNot hgp

/- Section 4: Extraction of H2Data (including parity of e) and configuration bounds -/

private lemma odd_e_ratio_lt :
    (4 * prodBNum (R0List.filter (fun r => r != 3)) * tailNum) * ((2 ^ 16 + 1) * (zVal ^ 2 + 1)) <
      (3 * prodBDen (R0List.filter (fun r => r != 3)) * tailDen) * (2 * 2 ^ 16 * zVal ^ 2) := by
  decide +kernel

private lemma extract_H2Data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = zVal)
    (ht : padicValNat 2 (padicValNat 2 n) = 4)
    (mwits z1wits z2wits z3wits z4wits : List (ℕ × ℕ))
    (hmok : checkFamWits 82 mExempt (fun k => 2 ^ k - 1) mwits = true)
    (hz1ok : checkFamWits 33 z1Exempt (fun m => 2 ^ (2 * m) * zVal - 1) z1wits = true)
    (hz2ok : checkFamWits 25 z2Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 2 - 1) z2wits = true)
    (hz3ok : checkFamWits 17 z3Exempt (fun m => 2 ^ (2 * m) * zVal ^ 3 - 1) z3wits = true)
    (hz4ok : checkFamWits 9 z4Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 4 - 1) z4wits = true) :
    ∃ (P : Finset ℕ) (a e : ℕ), H2Data P a e := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors hn
  have hz_all : zVal.Prime ∧ zVal ≠ 2 ∧ zVal ^ 2 ∣ n := (hrep zVal).mpr rfl
  have hz_dvd : zVal ∣ n := (dvd_pow_self zVal (by decide : 2 ≠ 0)).trans hz_all.2.2
  have hzmem : zVal ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz_all.1, hz_dvd, hpos.ne'⟩
  have hzmem_e2 : zVal ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hz_all.2.1, hzmem⟩
  let a : ℕ := n.factorization 2
  let e : ℕ := n.factorization zVal
  let P : Finset ℕ := (n.primeFactors.erase 2).erase zVal
  have ha_eq : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_pos : 0 < a := by
    rw [ha_eq]
    by_contra h0
    have h0' : padicValNat 2 n = 0 := by omega
    rw [h0', padicValNat_zero_right] at ht
    omega
  have ha_dvd16 : 16 ∣ a := by
    rw [ha_eq, show (16 : ℕ) = 2 ^ 4 by decide, ← ht]
    exact pow_padicValNat_dvd
  have ha_ndvd32 : ¬ 32 ∣ a := by
    intro h32
    have h32' : 2 ^ 5 ∣ padicValNat 2 n := by rw [← ha_eq]; exact h32
    have hge5 : 5 ≤ padicValNat 2 (padicValNat 2 n) := by
      have hne : padicValNat 2 n ≠ 0 := by omega
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h32'
      rw [Nat.factorization_def _ Nat.prime_two] at this
      exact this
    omega
  obtain ⟨m, hm_eq⟩ := ha_dvd16
  have hm_odd : m % 2 = 1 := by
    by_contra hne
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2m with ⟨k, rfl⟩
    exact ha_ndvd32 ⟨k, by omega⟩
  have ha_cases : a = 16 ∨ 48 ≤ a := by
    have hm_pos : 0 < m := by omega
    by_cases hm1 : m = 1
    · left; omega
    · right; omega
  have ha_ge16 : 16 ≤ a := by rcases ha_cases with h | h <;> omega
  have hz_dvd_2a1 : zVal ∣ 2 ^ a + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [hm_eq, hk]
    exact zVal_dvd_two_pow_odd_mul_add_one k
  have he_ge2 : 2 ≤ e := (zVal_prime.pow_dvd_iff_le_factorization hpos.ne').mp hz_all.2.2
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal := by
    intro p hp
    have hp1 := Finset.mem_erase.mp hp
    have hp2 := Finset.mem_erase.mp hp1.2
    exact ⟨Nat.prime_of_mem_primeFactors hp2.2, hp2.1, hp1.1⟩
  have hP_fac1 : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpp, hp2, hpz⟩ := hP_prime p hp
    have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hge1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hpos.ne').mp
      (Nat.dvd_of_mem_primeFactors hpm)
    have hlt2 : ¬ 2 ≤ n.factorization p := by
      intro h2
      have hd2 : p ^ 2 ∣ n := (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr h2
      exact hpz ((hrep p).mp ⟨hpp, hp2, hd2⟩)
    omega
  have hn_prod : n = 2 ^ a * zVal ^ e * ∏ p ∈ P, p := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
      ← Finset.insert_erase hzmem_e2, Finset.prod_insert (Finset.notMem_erase zVal _)] at hself
    rw [← mul_assoc] at hself
    have hPeq : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one]
    rw [hPeq] at hself
    exact hself
  have hbal' : (2 ^ a + 1) * (zVal ^ e + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * zVal ^ e * ∏ p ∈ P, p := by
    have hb := hbal
    rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
      ← Finset.insert_erase hzmem_e2, Finset.prod_insert (Finset.notMem_erase zVal _)] at hb
    rw [← mul_assoc] at hb
    have hPeq : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p + 1) :=
      Finset.prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one, add_comm]
    rw [hPeq, add_comm 1 (2 ^ a), add_comm 1 (zVal ^ e)] at hb
    rw [hb, hn_prod]
    ring
  have hdvd_rhs_mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      q ∣ 2 ^ (a + 1) * zVal ^ e * ∏ p ∈ P, p → q ∈ P := by
    intro q hq hq2 hqz hd
    have hqn : q ∣ n := by
      have h2n : q ∣ 2 * n := by
        rw [hn_prod]; convert hd using 1; ring
      rcases hq.dvd_mul.mp h2n with hq_2 | hq_n
      · exact (hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hq_2) hq.two_le)).elim
      · exact hq_n
    exact Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩⟩⟩
  have hnot_sq_rhs : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      ¬ q ^ 2 ∣ 2 ^ (a + 1) * zVal ^ e * ∏ p ∈ P, p := by
    intro q hq hq2 hqz hq2d
    have h2n : q ^ 2 ∣ 2 * n := by
      rw [hn_prod]; convert hq2d using 1; ring
    have hcop : Nat.Coprime (q ^ 2) 2 := (hq.coprime_iff_not_dvd.mpr fun h =>
      hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hq.two_le)).pow_left 2
    have hqn : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2n
    exact hqz ((hrep q).mp ⟨hq, hq2, hqn⟩)
  have hclosed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p + 1 → q ∈ P := by
    intro p hp q hq hq2 hqz hd
    refine hdvd_rhs_mem q hq hq2 hqz ?_
    rw [← hbal']
    exact hd.trans ((Finset.dvd_prod_of_mem (fun x => x + 1) hp).trans (dvd_mul_left _ _))
  have hsqfree : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → ¬ q ^ 2 ∣ p + 1 := by
    intro p hp q hq hq2 hqz hd
    refine hnot_sq_rhs q hq hq2 hqz ?_
    rw [← hbal']
    exact hd.trans ((Finset.dvd_prod_of_mem (fun x => x + 1) hp).trans (dvd_mul_left _ _))
  have huniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq hq2 hqz p₁ hp₁ p₂ hp₂ hd1 hd2
    by_contra hne
    refine hnot_sq_rhs q hq hq2 hqz ?_
    rw [← hbal']
    have hp₂' : p₂ ∈ P.erase p₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂⟩
    have hprod_eq : ∏ p ∈ P, (p + 1) = (p₁ + 1) * ((p₂ + 1) * ∏ p ∈ (P.erase p₁).erase p₂, (p + 1)) := by
      rw [← Finset.mul_prod_erase P (fun x => x + 1) hp₁,
        ← Finset.mul_prod_erase (P.erase p₁) (fun x => x + 1) hp₂']
    have hq2d : q ^ 2 ∣ (p₁ + 1) * (p₂ + 1) := by rw [sq]; exact mul_dvd_mul hd1 hd2
    have hprod_dvd : (p₁ + 1) * (p₂ + 1) ∣ ∏ p ∈ P, (p + 1) := by
      rw [hprod_eq, ← mul_assoc]; exact dvd_mul_right _ _
    exact (hq2d.trans hprod_dvd).trans (dvd_mul_left _ _)
  have hmod3 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h1 h2
    exact huniq 3 (by norm_num) (by decide) (by decide) p₁ hp₁ p₂ hp₂ (by omega) (by omega)
  have hP_ne0 : ∏ p ∈ P, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP_prime p hp).1.ne_zero
  have hP1_ne0 : ∏ p ∈ P, (p + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p
  have hv2_sum : ∑ p ∈ P, (p + 1).factorization 2 = a := by
    have hfac := congr_arg (fun x => x.factorization 2) hbal'
    rw [Nat.factorization_mul (mul_ne_zero (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _)) hP1_ne0,
      Nat.factorization_mul (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ zVal_prime.ne_zero)) hP_ne0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ zVal_prime.ne_zero),
      Nat.factorization_prod (fun p _ => Nat.add_one_ne_zero p),
      Nat.factorization_prod (fun p hp => (hP_prime p hp).1.ne_zero)] at hfac
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hfac
    have h2a1 : (2 ^ a + 1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
      intro h; omega
    have hze1 : (zVal ^ e + 1).factorization 2 = 1 := by
      have hz4 : zVal % 4 = 1 := by decide
      have hmod4 : (zVal ^ e + 1) % 4 = 2 := by
        rw [Nat.add_mod, Nat.pow_mod, hz4]; norm_num
      have hd2 : 2 ∣ zVal ^ e + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hnd4 : ¬ 2 ^ 2 ∣ zVal ^ e + 1 := by
        intro h; have : (zVal ^ e + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h; omega
      have hge1 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero _)).mp hd2
      have hlt2 : ¬ 2 ≤ (zVal ^ e + 1).factorization 2 := fun h2 =>
        hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero _)).mpr h2)
      omega
    have hr1 : (2 ^ (a + 1)).factorization 2 = a + 1 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hr2 : (zVal ^ e).factorization 2 = 0 := by
      rw [zVal_prime.factorization_pow, Finsupp.single_eq_of_ne zVal_ne_two.symm]
    have hr3 : ∑ p ∈ P, p.factorization 2 = 0 := Finset.sum_eq_zero fun p hp => by
      rw [(hP_prime p hp).1.factorization, Finsupp.single_eq_of_ne (hP_prime p hp).2.1.symm]
    omega
  have hvz_sum : 1 + ∑ p ∈ P, (p + 1).factorization zVal ≤ e := by
    have hfac := congr_arg (fun x => x.factorization zVal) hbal'
    rw [Nat.factorization_mul (mul_ne_zero (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _)) hP1_ne0,
      Nat.factorization_mul (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ zVal_prime.ne_zero)) hP_ne0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ zVal_prime.ne_zero),
      Nat.factorization_prod (fun p _ => Nat.add_one_ne_zero p),
      Nat.factorization_prod (fun p hp => (hP_prime p hp).1.ne_zero)] at hfac
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hfac
    have h2a1 : 1 ≤ (2 ^ a + 1).factorization zVal :=
      (zVal_prime.dvd_iff_one_le_factorization (Nat.add_one_ne_zero _)).mp hz_dvd_2a1
    have hr1 : (2 ^ (a + 1)).factorization zVal = 0 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne zVal_ne_two]
    have hr2 : (zVal ^ e).factorization zVal = e := by
      rw [zVal_prime.factorization_pow, Finsupp.single_eq_same]
    have hr3 : ∑ p ∈ P, p.factorization zVal = 0 := Finset.sum_eq_zero fun p hp => by
      rw [(hP_prime p hp).1.factorization, Finsupp.single_eq_of_ne (hP_prime p hp).2.2.symm]
    omega
  have hprod_pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hP_prime p hp).1.pos
  have hprod_eq_rat : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
      2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) * (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) := by
    have hbal_q : ((2 ^ a + 1 : ℕ) : ℚ) * ((zVal ^ e + 1 : ℕ) : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) =
        2 * ((2 ^ a : ℕ) : ℚ) * ((zVal ^ e : ℕ) : ℚ) * (∏ p ∈ P, (p : ℚ)) := by
      have hcast : (((2 ^ a + 1) * (zVal ^ e + 1) * ∏ p ∈ P, (p + 1) : ℕ) : ℚ) =
          (((2 ^ (a + 1) * zVal ^ e * ∏ p ∈ P, p : ℕ) : ℚ)) := by exact_mod_cast hbal'
      push_cast at hcast ⊢
      rw [pow_succ] at hcast
      linarith
    rw [Finset.prod_div_distrib]
    have h1 : (0 : ℚ) < ((2 ^ a + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h2 : (0 : ℚ) < ((zVal ^ e + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    field_simp [hprod_pos.ne', h1.ne', h2.ne']
    linarith
  have he_even : e % 2 = 0 := by
    by_contra hodd
    have hz3 : zVal % 3 = 2 := by decide
    have h3_dvd_ze1 : 3 ∣ zVal ^ e + 1 := by
      obtain ⟨t, ht⟩ : ∃ t, e = 2 * t + 1 := ⟨e / 2, by omega⟩
      apply Nat.dvd_of_mod_eq_zero
      have hz2 : zVal ^ 2 % 3 = 1 := by unfold zVal; decide
      rw [ht, Nat.add_mod, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hz2, pow_one, hz3]
      norm_num
    have h3P : 3 ∈ P := by
      refine hdvd_rhs_mem 3 (by norm_num) (by decide) (by decide) ?_
      rw [← hbal']
      exact h3_dvd_ze1.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
    have hno_mod2 : ∀ p ∈ P, ¬ 3 ∣ p + 1 := by
      intro p hp h3d
      refine hnot_sq_rhs 3 (by norm_num) (by decide) (by decide) ?_
      rw [← hbal']
      have h1 : 3 ^ 2 ∣ (zVal ^ e + 1) * (p + 1) := by rw [sq]; exact mul_dvd_mul h3_dvd_ze1 h3d
      have h2 : (zVal ^ e + 1) * (p + 1) ∣ (2 ^ a + 1) * (zVal ^ e + 1) * ∏ x ∈ P, (x + 1) := by
        have hpd : p + 1 ∣ ∏ x ∈ P, (x + 1) := Finset.dvd_prod_of_mem (fun x => x + 1) hp
        calc (zVal ^ e + 1) * (p + 1) ∣ (zVal ^ e + 1) * ∏ x ∈ P, (x + 1) := mul_dvd_mul_left _ hpd
          _ ∣ (2 ^ a + 1) * ((zVal ^ e + 1) * ∏ x ∈ P, (x + 1)) := dvd_mul_left _ _
          _ = (2 ^ a + 1) * (zVal ^ e + 1) * ∏ x ∈ P, (x + 1) := by ring
      exact h1.trans h2
    classical
    let P3 : Finset ℕ := P.erase 3
    have hP_split : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
        (4 / 3 : ℚ) * ∏ p ∈ P3, (((p : ℚ) + 1) / (p : ℚ)) := by
      dsimp only [P3]
      rw [← Finset.mul_prod_erase P (fun x => ((x : ℚ) + 1) / (x : ℚ)) h3P]
      norm_num
    have hP3_bound : ∏ p ∈ P3, (((p : ℚ) + 1) / (p : ℚ)) ≤
        ∏ r ∈ P3.filter (fun r => gFunc r ∉ P3), B r := by
      refine path_bound gFunc P3 ?_ ?_ ?_
      · intro p hp; exact (hP_prime p (Finset.mem_of_mem_erase hp)).1.two_le
      · intro p hp hgp
        have hpP := Finset.mem_of_mem_erase hp
        have hgpP := Finset.mem_of_mem_erase hgp
        have hg_ne0 : gFunc p ≠ 0 := (hP_prime (gFunc p) hgpP).1.ne_zero
        have hg := gFunc_ne_zero hg_ne0
        have h2d : 2 ∣ p + 1 := by
          rcases (hP_prime p hpP).1.eq_two_or_odd with h2 | hodd
          · exact ((hP_prime p hpP).2.1 h2).elim
          · omega
        have hcop : Nat.Coprime 2 (gFunc p) := coprime_two_of_prime hg.1 hg.2.1
        exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1)
      · intro p hp p' hp' hgp heq
        have hpP := Finset.mem_of_mem_erase hp
        have hp'P := Finset.mem_of_mem_erase hp'
        have hgpP := Finset.mem_of_mem_erase hgp
        have hg_ne0 : gFunc p ≠ 0 := (hP_prime (gFunc p) hgpP).1.ne_zero
        have hg := gFunc_ne_zero hg_ne0
        have hg' := gFunc_ne_zero (heq ▸ hg_ne0)
        exact huniq (gFunc p) hg.1 hg.2.1 hg.2.2.1 p hpP p' hp'P hg.2.2.2.1 (heq ▸ hg'.2.2.2.1)
    let R3 := P3.filter (fun r => gFunc r ∉ P3)
    have hR3_g0 : ∀ r ∈ R3, gFunc r = 0 := by
      intro r hr
      by_contra hne0
      have hrP3 := (Finset.mem_filter.mp hr).1
      have hrNot := (Finset.mem_filter.mp hr).2
      have hrP := Finset.mem_of_mem_erase hrP3
      have hg := gFunc_ne_zero hne0
      have hgrP : gFunc r ∈ P := hclosed r hrP (gFunc r) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
      have hgr_ne3 : gFunc r ≠ 3 := fun heq => hno_mod2 r hrP (heq ▸ hg.2.2.2.1)
      exact hrNot (Finset.mem_erase.mpr ⟨hgr_ne3, hgrP⟩)
    let R3_exp := R3.filter (fun r => r ∈ R0List)
    let R3_tail := R3.filter (fun r => r ∉ R0List)
    have hR3_split : ∏ r ∈ R3, B r = (∏ r ∈ R3_exp, B r) * (∏ r ∈ R3_tail, B r) :=
      (Finset.prod_filter_mul_prod_filter_not R3 (fun r => r ∈ R0List) B).symm
    let R0No3 := R0List.filter (fun r => r != 3)
    have hR0No3_ge2 : ∀ r ∈ R0No3, 2 ≤ r := by
      intro r hr
      have hall : R0No3.all (fun x => decide (2 ≤ x)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall r hr)
    have hR3exp_le : ∏ r ∈ R3_exp, B r ≤ (prodBNum R0No3 : ℚ) / (prodBDen R0No3 : ℚ) := by
      have hsub : R3_exp ⊆ R0No3.toFinset := by
        intro r hr
        have hrR3 := (Finset.mem_filter.mp hr).1
        have hrR0 := (Finset.mem_filter.mp hr).2
        have hr_ne3 : r ≠ 3 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hrR3).1
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hrR0, by simp [hr_ne3]⟩)
      have hle1 : ∏ r ∈ R3_exp, B r ≤ ∏ r ∈ R0No3.toFinset, B r := by
        rw [← Finset.prod_sdiff hsub]
        have h1 : 1 ≤ ∏ r ∈ R0No3.toFinset \ R3_exp, B r :=
          one_le_prod_rat _ _ fun r hr => one_le_B (hR0No3_ge2 r (List.mem_toFinset.mp (Finset.mem_sdiff.mp hr).1))
        have h2 : 0 ≤ ∏ r ∈ R3_exp, B r :=
          Finset.prod_nonneg fun r hr => (B_pos (hR0No3_ge2 r (List.mem_toFinset.mp (hsub hr)))).le
        exact le_mul_of_one_le_left h2 h1
      exact hle1.trans (prodB_list_ge R0No3 hR0No3_ge2)
    have hR3tail_lt : ∏ r ∈ R3_tail, B r < (tailNum : ℚ) / (tailDen : ℚ) :=
      tail_prod_lt
        (fun r hr => hP_prime r (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1))
        (fun r hr => hR3_g0 r (Finset.mem_filter.mp hr).1)
        (fun r hr => (Finset.mem_filter.mp hr).2)
        mwits z1wits z2wits z3wits z4wits hmok hz1ok hz2ok hz3ok hz4ok
    have hP_ub : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) ≤
        ((4 * prodBNum R0No3 * tailNum : ℕ) : ℚ) / ((3 * prodBDen R0No3 * tailDen : ℕ) : ℚ) := by
      have hR3tail_nn : 0 ≤ ∏ r ∈ R3_tail, B r :=
        Finset.prod_nonneg fun r hr =>
          (B_pos (hP_prime r (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).1.two_le).le
      have h1 : ∏ r ∈ R3, B r ≤ ((prodBNum R0No3 : ℚ) / (prodBDen R0No3 : ℚ)) * ((tailNum : ℚ) / (tailDen : ℚ)) := by
        rw [hR3_split]
        exact mul_le_mul hR3exp_le hR3tail_lt.le hR3tail_nn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have h2 : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) ≤
          (4 / 3 : ℚ) * (((prodBNum R0No3 : ℚ) / (prodBDen R0No3 : ℚ)) * ((tailNum : ℚ) / (tailDen : ℚ))) := by
        rw [hP_split]
        exact mul_le_mul_of_nonneg_left (hP3_bound.trans h1) (by norm_num)
      refine h2.trans_eq ?_
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hP_lb : ((2 * 2 ^ 16 * zVal ^ 2 : ℕ) : ℚ) / (((2 ^ 16 + 1) * (zVal ^ 2 + 1) : ℕ) : ℚ) ≤
        ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
      rw [hprod_eq_rat]
      have h2a_ge : 2 ^ 16 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_ge16
      have hze_ge : zVal ^ 2 ≤ zVal ^ e := Nat.pow_le_pow_right (by have := zVal_ge_four; omega) he_ge2
      have h2a_q : ((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ) ≤
          ((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact frac_mono_rat (Nat.cast_nonneg _) (by exact_mod_cast h2a_ge)
      have hze_q : ((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ) ≤
          ((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact frac_mono_rat (Nat.cast_nonneg _) (by exact_mod_cast hze_ge)
      have hlhs : ((2 * 2 ^ 16 * zVal ^ 2 : ℕ) : ℚ) / (((2 ^ 16 + 1) * (zVal ^ 2 + 1) : ℕ) : ℚ) =
          2 * (((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ)) * (((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ)) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hlhs]
      have hpos1 : (0 : ℚ) ≤ 2 * (((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ)) :=
        mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hpos2 : (0 : ℚ) ≤ ((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc 2 * (((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ)) * (((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ))
          ≤ 2 * (((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ)) * (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left hze_q hpos1
        _ ≤ 2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) * (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_q (by norm_num)) hpos2
    have hden1 : (0 : ℚ) < ((3 * prodBDen R0No3 * tailDen : ℕ) : ℚ) := by
      have h2 := prodBDen_pos R0No3 hR0No3_ge2
      have h4 : 0 < tailDen := by
        dsimp only [tailDen]
        refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ?_) ?_) ?_) ?_) ?_ <;>
          (unfold zVal; norm_num)
      exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) h2) h4)
    have hden2 : (0 : ℚ) < (((2 ^ 16 + 1) * (zVal ^ 2 + 1) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have hstrict : ((4 * prodBNum R0No3 * tailNum : ℕ) : ℚ) / ((3 * prodBDen R0No3 * tailDen : ℕ) : ℚ) <
        ((2 * 2 ^ 16 * zVal ^ 2 : ℕ) : ℚ) / (((2 ^ 16 + 1) * (zVal ^ 2 + 1) : ℕ) : ℚ) := by
      rw [div_lt_div_iff₀ hden1 hden2]
      have hcast : (((4 * prodBNum R0No3 * tailNum) * ((2 ^ 16 + 1) * (zVal ^ 2 + 1)) : ℕ) : ℚ) <
          (((3 * prodBDen R0No3 * tailDen) * (2 * 2 ^ 16 * zVal ^ 2) : ℕ) : ℚ) := by
        exact_mod_cast odd_e_ratio_lt
      simp only [Nat.cast_mul] at hcast ⊢
      linarith
    linarith
  exact ⟨P, a, e, ⟨hP_prime, hclosed, hsqfree, huniq, hmod3, ha_cases, he_ge2, he_even,
    hv2_sum, hvz_sum, hprod_eq_rat⟩⟩

/- Section 5: Certificate data and kernel verification -/
private def mersenneCompWits : List (ℕ × ℕ) :=
  [(4,3), (6,3), (8,3), (9,7), (10,3), (11,23), (12,3), (14,3), (15,7), (16,3), (18,3), (20,3), (21,7), (22,3), (23,47), (24,3), (25,31), (26,3), (27,7), (28,3), (29,233), (30,3), (32,3), (33,7), (34,3), (35,31), (36,3), (37,223), (38,3), (39,7), (40,3), (41,13367), (42,3), (43,431), (44,3), (45,7), (46,3), (47,2351), (48,3), (49,127), (50,3), (51,7), (52,3), (53,6361), (54,3), (55,23), (56,3), (57,7), (58,3), (59,179951), (60,3), (62,3), (63,7), (64,3), (65,31), (66,3), (67,193707721), (68,3), (69,7), (70,3), (71,228479), (72,3), (73,439), (74,3), (75,7), (76,3), (77,23), (78,3), (79,2687), (80,3), (81,7)]

private def z1CompWits : List (ℕ × ℕ) :=
  [(2,19), (3,53), (4,3079), (5,13), (6,37), (10,4159), (11,13), (12,2957), (14,241), (16,9014141), (17,13), (19,227), (20,19), (22,719), (23,13), (24,37), (25,571), (26,233), (27,107), (28,103), (29,13), (30,191842828699), (32,281)]

private def z2CompWits : List (ℕ × ℕ) :=
  [(0,401), (2,7), (3,41), (4,4721), (5,7), (6,433), (7,31489), (8,7), (9,23), (11,7), (13,41), (14,7), (15,71), (16,137), (17,7), (18,1489), (19,503), (20,7), (23,7), (24,263)]

private def z3CompWits : List (ℕ × ℕ) :=
  [(1,157), (3,13), (4,263), (5,593), (6,19), (7,570166963), (8,22901), (9,13), (10,3811751191), (12,97), (13,109), (15,13), (16,22215689)]

private def z4CompWits : List (ℕ × ℕ) :=
  [(0,7), (1,4447), (2,23), (3,7), (4,79), (5,15881), (6,7), (7,47777)]

private def certA16 : Cert :=
  (.br 3 (.bp 3 5 [] (.rd 5 19 5 [] (.br 7 (.bp 7 13 [] (.dr 31 (.rd 13 103 65 [] (.rd 5 79 65 [] (.bp 5 79 [] (.dr 127 (.rd 79 631 344 [] (.rd 13 1663 344 [] (.bp 79 631 [] (.rd 631 951547 754 [13,61,17] (.bp 13 1663 [] .v2Ovf (.rd 13 19603 754 [] (.udf 16 2)))) (.rd 79 10111 344 [] (.udf 16 2)))))) (.rd 5 649 65 [11] (.bp 13 103 [] (.dr 127 (.rd 103 823 172 [] (.udf 16 2))) (.rd 13 1663 65 [] (.br 127 (.rd 127 33273 131 [11,17] (.udf 16 2)) (.udf 16 2))))))))) (.rd 7 153 11 [] (.bp 5 19 [] (.rd 7 223 26 [] (.br 31 (.dr 127 (.rd 31 991 153 [13] (.rd 19 607 153 [] (.bp 7 223 [] .v2Ovf (.rd 7 433 153 [] (.bp 7 433 [31] (.rd 433 3463 235 [] (.udf 16 2)) (.rd 7 1063 153 [] (.bp 19 607 [] .v2Ovf (.rd 19 5813 153 [11] (.udf 16 2)))))))))) (.bp 19 37 [] (.rd 37 6363 86 [] (.br 127 (.rd 127 67055 264 [17] (.rd 7 1777 264 [11] (.udf 16 2))) (.udf 16 2))) (.rd 19 151 26 [] (.udf 16 2))))) (.rd 5 79 11 [] (.br 31 (.rd 7 223 17 [] (.bp 31 61 [] (.rd 61 487 24 [11] (.bp 5 79 [] (.br 127 .v2Ovf (.udf 16 2)) (.rd 5 139 24 [] (.br 127 .v2Ovf (.udf 16 2))))) (.rd 31 991 17 [13] (.udf 16 2)))) (.udf 16 2)))))) (.udf 16 2))) (.rd 3 11 3 [] (.br 7 (.bp 3 11 [] (.rd 11 43 5 [] (.bp 7 13 [] (.rd 13 103 9 [] (.br 31 (.bp 11 43 [] (.rd 43 1547 18 [] (.bp 31 61 [] (.rd 61 487 25 [11] (.rd 43 2149 25 [] (.bp 13 103 [] .v2Ovf (.rd 13 649 25 [] (.udf 16 2))))) (.rd 31 991 18 [13] (.udf 16 2)))) (.rd 11 285 13 [] (.udf 16 2))) (.udf 16 2))) (.rd 7 69 5 [] (.udf 16 2)))) (.rd 3 23 4 [] (.bp 7 13 [] (.rd 13 103 5 [] (.udf 16 2)) (.rd 7 55 4 [] (.udf 16 2))))) (.udf 16 2)))) (.udf 16 2))

private def cE2_0 : Cert :=
  (.rd 5 79 65 [] (.bp 5 79 [] (.dr 127 (.rd 79 631 342 [] (.rd 13 1663 342 [] (.bp 79 631 [] (.rd 631 940189 745 [13,61,17] (.bp 13 1663 [] (.rd 1663 3405823 1350 [53] (.udf 48 2)) (.rd 13 19369 745 [] (.udf 48 2)))) (.rd 79 10111 342 [] (.udf 48 2)))))) (.rd 5 649 65 [11] (.bp 13 103 [] (.dr 127 (.rd 103 823 171 [] (.udf 48 2))) (.rd 13 1663 65 [] (.br 127 (.rd 127 33273 131 [11,17] (.udf 48 2)) (.udf 48 2)))))))

private def cE2_1 : Cert :=
  (.rd 524287 16777183 2338344 [] (.rd 7933 23383440000 2338344 [67,11,17,19,181] (.rd 262147 23383440000 2338344 [] (.rd 155383 5091590143 2338344 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 5284498 [] (.rd 262147 34360131583 5284498 [] (.rd 7933 33273350167 5284498 [] (.bp 524287 16777183 [] (.rd 16777183 77143840000 7714384 [19,17,33773] (.udf 84 2)) (.rd 524287 52844980000 5284498 [59] (.udf 82 2)))))) (.rd 131071 67108351 2338344 [71] (.udf 77 2)))))))

private def cE2_2 : Cert :=
  (.bp 19423 155383 [] (.rd 155383 1626110000 162611 [89,37] (.rd 223 72524505 162611 [839,23,991,43] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 4282650000 428265 [2017,47] (.rd 223 116916223 428265 [] (.rd 155383 4282650000 428265 [] (.br 524287 cE2_1 (.bp 7933 1015423 [] (.rd 1015423 8123383 740635 [] (.udf 65 2)) (.rd 7933 4282650000 428265 [67,11,17,19] (.udf 58 2))))))))))))))) (.br 524287 (.rd 223 105131565 235721 [] (.rd 155383 2357210000 235721 [] (.bp 7933 1015423 [] (.rd 1015423 8123383 306985 [] (.udf 82 2)) (.rd 7933 2079620083 235721 [67] (.udf 75 2))))) (.udf 56 2))))) (.rd 19423 636452863 79458 [11,2693] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 1140160000 114016 [2017,47] (.udf 55 2)))))))))) (.udf 53 2))))

private def cE2_3 : Cert :=
  (.rd 223 6220361 13947 [11] (.bp 607 19423 [] (.rd 19423 155383 49469 [] (.rd 223 8662657 49469 [17] (.bp 7933 63463 [] (.dr 131071 (.rd 63463 2243320000 224332 [17,373] (.rd 19423 636452863 224332 [11,2693] (.br 262147 (.dr 524287 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 15551420000 1555142 [2017,47] (.udf 48 2))))))))))) (.udf 48 2))))) (.rd 7933 1015423 49469 [] (.br 131071 (.rd 131071 4194271 79458 [11,13] cE2_2) (.bp 19423 155383 [] (.rd 155383 725740000 72574 [89,37] (.udf 48 2)) (.rd 19423 494690000 49469 [11,2693] (.udf 48 2)))))))) (.rd 607 9630661 13947 [11,29] (.udf 48 2))))

private def cE2_4 : Cert :=
  (.rd 607 20367540223 10935853198 [163] (.rd 116916223 109358531980000 10935853198 [] (.bp 607 20367540223 [] (.rd 20367540223 236157571050000 23615757105 [173,11] (.rd 2147483647 236157571050000 23615757105 [] (.rd 116916223 236157571050000 23615757105 [] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 75522360396 [11] (.udf 84 2)) (.rd 262147 140738696310271 23615757105 [11,81371,127] (.udf 84 2)))))) (.rd 607 81455243263 10935853198 [19] (.udf 84 2)))))

private def cE2_5 : Cert :=
  (.rd 2147483647 93819784510000 9381978451 [17] (.rd 607 20367540223 9381978451 [587] (.rd 2147477503 70368542818303 9381978451 [] (.rd 116916223 93819784510000 9381978451 [] (.rd 16248703 93819784510000 9381978451 [] (.bp 607 20367540223 [] (.rd 20367540223 173944516830000 17394451683 [173,11] (.rd 2147483647 173944516830000 17394451683 [] (.rd 116916223 173944516830000 17394451683 [] (.rd 16248703 173944516830000 17394451683 [] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 35228511452 [11] (.udf 84 2)) (.rd 262147 173944516830000 17394451683 [11,23,81371,663599] (.udf 84 2))))))) (.rd 607 81455243263 9381978451 [11,19] (.udf 84 2))))))))

private def cE2_6 : Cert :=
  (.rd 607 5090952703 963473530 [13] (.bp 16248703 2079833983 [] (.rd 2079833983 4259499997183 1794998187 [11,13] (.rd 116916223 17949981870000 1794998187 [] (.bp 1048573 2147477503 [] (.dr 2147483647 (.rd 2147477503 70368542818303 10936012530 [29,1511,11] (.rd 607 20367540223 10936012530 [] (.rd 116916223 109360125300000 10936012530 [] (.bp 607 20367540223 [] (.rd 20367540223 236165001420000 23616500142 [173,11] (.rd 116916223 236165001420000 23616500142 [] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 75529959940 [11] (.udf 84 2)) (.rd 262147 236165001420000 23616500142 [11,23,81371] (.udf 84 2))))) (.rd 607 81455243263 10936012530 [19] (.udf 84 2))))))) (.rd 1048573 8796067856383 1794998187 [13] (.br 2147483647 (.rd 2147483647 109358531980000 10935853198 [17] cE2_4) (.udf 84 2)))))) (.rd 16248703 9634735300000 963473530 [3697,23] (.bp 1048573 2147477503 [] (.rd 2147477503 17474922190000 1747492219 [29,1511,11] (.rd 116916223 17474922190000 1747492219 [] (.rd 16248703 17474922190000 1747492219 [] (.br 2147483647 cE2_5 (.udf 84 2))))) (.rd 1048573 8796067856383 963473530 [13] (.br 2147483647 (.rd 2147483647 17474881500000 1747488150 [9241,17] (.udf 84 2)) (.udf 84 2)))))))

private def cE2_7 : Cert :=
  (.br 2147483647 (.rd 2147483647 109241597580000 10924159758 [17] (.rd 116917561 239447164927 10924159758 [4789,11] (.rd 607 20367540223 10924159758 [163] (.rd 16381 35177828993023 10924159758 [] (.bp 607 20367540223 [] (.rd 20367540223 235612939750000 23561293975 [173,11] (.udf 84 2)) (.rd 607 81455243263 10924159758 [] (.udf 84 2))))))) (.bp 116917561 3741361951 [] (.rd 3741361951 34492373370000 3449237337 [41,21647,971,11,311,13,137] (.rd 16381 34492373370000 3449237337 [] (.bp 607 5090952703 [16381] (.rd 5090952703 106960710190000 10696071019 [13,6701] (.udf 84 2)) (.rd 607 20367540223 3449237337 [11,163] (.udf 84 2))))) (.rd 116917561 239447164927 1794682865 [4789,11] (.udf 84 2))))

private def cE2_8 : Cert :=
  (.rd 16381 17471933660000 1747193366 [17] (.br 2147483647 (.rd 2147483647 93733706580000 9373370658 [17] (.rd 116917561 239447164927 9373370658 [4789,11] (.rd 607 20367540223 9373370658 [587] (.rd 2147477503 70368542818303 9373370658 [] (.rd 16248703 93733706580000 9373370658 [] (.rd 16381 93733706580000 9373370658 [559201,53,43,29] (.udf 84 2))))))) (.bp 116917561 3741361951 [] (.rd 3741361951 32779990750000 3277999075 [41,21647,971,11,311,13,137] (.rd 2147477503 32779990750000 3277999075 [] (.rd 16248703 32779990750000 3277999075 [] (.rd 16381 32779990750000 3277999075 [] (.bp 607 5090952703 [16381] (.rd 5090952703 92049449010000 9204944901 [13,6701] (.udf 84 2)) (.rd 607 20367540223 3277999075 [587] (.udf 84 2))))))) (.rd 116917561 239447164927 1747193366 [4789,11] (.udf 84 2)))))

private def cE2_9 : Cert :=
  (.rd 2147483647 17471892990000 1747189299 [9241,17] (.rd 16248703 17471892990000 1747189299 [] (.rd 16381 17471892990000 1747189299 [17] (.bp 116917561 3741361951 [] (.rd 3741361951 32779847600000 3277984760 [41,21647,971,11,311,13,137] (.rd 2147483647 32779847600000 3277984760 [17] (.rd 16248703 32779847600000 3277984760 [] (.rd 16381 32779847600000 3277984760 [] (.bp 607 5090952703 [16381] (.rd 5090952703 92048320180000 9204832018 [13,6701] (.udf 84 2)) (.rd 607 20367540223 3277984760 [587,11,163] (.udf 84 2))))))) (.rd 116917561 239447164927 1747189299 [4789,11] (.udf 84 2))))))

private def cE2_10 : Cert :=
  (.rd 16381 9633826770000 963382677 [11,13] (.bp 607 1272971263 [] (.dr 2147483647 (.rd 1272971263 39612521770000 3961252177 [13,4729] (.rd 116917561 239447164927 3961252177 [4789,11] (.rd 16248703 39612521770000 3961252177 [3697,23] (.rd 1048573 8796067856383 3961252177 [13] (.udf 84 2)))))) (.rd 607 5090952703 963382677 [] (.bp 16248703 2079833983 [] (.rd 2079833983 4259499997183 1794682865 [11,13] (.rd 16381 17946828650000 1794682865 [17] (.bp 1048573 2147477503 [] (.dr 2147483647 (.rd 2147477503 70368542818303 10924318750 [29,1511,11] (.rd 116917561 239447164927 10924318750 [4789,11] (.rd 607 20367540223 10924318750 [] (.rd 16381 109243187500000 10924318750 [559201,43] (.bp 607 20367540223 [] (.rd 20367540223 235620335880000 23562033588 [173,11] (.udf 84 2)) (.rd 607 81455243263 10924318750 [] (.udf 84 2)))))))) (.rd 1048573 8796067856383 1794682865 [13] cE2_7)))) (.rd 16248703 9633826770000 963382677 [3697,23] (.bp 1048573 2147477503 [] (.rd 2147477503 17471933660000 1747193366 [29,1511,11] (.rd 16248703 17471933660000 1747193366 [] cE2_8)) (.rd 1048573 8796067856383 963382677 [13] (.br 2147483647 cE2_9 (.udf 79 2)))))))))

private def cE2_11 : Cert :=
  (.rd 16381 1042639350000 104263935 [1381,7247,11,19,18719,1193] (.rd 607 318184543 104263935 [] (.rd 223 116916223 104263935 [] (.bp 223 116916223 [] (.rd 116916223 9634735300000 963473530 [11,19] (.rd 607 1272971263 963473530 [53] (.rd 16381 2198645763583 963473530 [11,13] (.bp 607 1272971263 [] (.dr 2147483647 (.rd 1272971263 39627886860000 3962788686 [13,4729] (.rd 16248703 39627886860000 3962788686 [3697,23] (.rd 1048573 8796067856383 3962788686 [13] (.udf 84 2))))) cE2_6)))) (.rd 223 116917561 104263935 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 963382677 [] (.rd 607 1272971263 963382677 [53] cE2_10)) (.rd 223 467579263 104263935 [] (.bp 607 318184543 [16381] (.rd 223 7482616927 155081703 [13,19,17,6917,11,73] (.udf 83 2)) (.rd 607 318246457 104263935 [] (.bp 607 318246457 [262147] (.rd 318246457 1550670000000 155067000 [37,193] (.rd 16381 1550670000000 155067000 [] (.bp 223 467579263 [16381] (.rd 467579263 957602330623 232010458 [37] (.udf 84 2)) (.rd 223 7482616927 155067000 [13,19,17,6917] (.udf 79 2))))) (.rd 607 1272971263 104263935 [53] (.udf 78 2))))))))))))

private def cE2_12 : Cert :=
  (.bp 223 17326207 [607] (.rd 17326207 745246400000 74524640 [307,59,43] (.rd 16381 745246400000 74524640 [1381,7247,11,19,18719,195743,1193,67] (.udf 78 2))) (.rd 223 69304831 14057893 [59] (.bp 607 19886533 [16381] (.rd 19886533 2545476223 47963629 [11] (.rd 223 116916223 47963629 [] (.bp 223 116916223 [] (.rd 116916223 813272730000 81327273 [17] (.udf 84 2)) (.rd 223 116917561 47963629 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 81326625 [13,79] (.udf 73 2)) (.rd 223 7482616927 47963629 [13,17,6917,11,73,3041,197] (.udf 72 2))))))) (.rd 607 318184543 14057893 [23] (.bp 16381 33548287 [] (.rd 33548287 241974700000 24197470 [397,1483,23] (.rd 607 318246457 24197470 [] (.bp 223 69304831 [607] (.udf 84 2) (.rd 223 116916223 24197470 [] (.udf 82 2))))) (.rd 16381 140578930000 14057893 [1381,7247,11,19,1193] (.udf 71 2)))))))

private def cE2_13 : Cert :=
  (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 3410450000 341045 [2017,47] (.br 524287 (.rd 262147 9757900000 975790 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 14057893 [13] (.rd 262147 34360131583 14057893 [] (.bp 126943 16248703 [] (.rd 16248703 2079833983 104263935 [2239] cE2_11) (.rd 126943 259979263 14057893 [] cE2_12)))) (.rd 524287 16777183 975790 [] (.udf 70 2)))) (.udf 51 2)))))))))))

private def cE2_14 : Cert :=
  (.dr 2147483647 (.rd 19886533 38885744460000 3888574446 [43,31] (.rd 2147477503 38885744460000 3888574446 [29,1511,11] (.rd 223 7482723967 3888574446 [] (.rd 3967 2524476045151 3888574446 [19,523,13,73,43,1117,64231,211] (.rd 33554167 38885744460000 3888574446 [] (.bp 223 7482723967 [262147] (.rd 7482723967 80956924650000 8095692465 [103,447263,2087,4014497] (.udf 84 2)) (.rd 223 35477574871 3888574446 [439,61,19,11] (.udf 84 2)))))))))

private def cE2_15 : Cert :=
  (.rd 1048573 8796067856383 1383458296 [13] (.br 2147483647 (.rd 19886533 38885543000000 3888554300 [43,31] (.rd 2147483647 38885543000000 3888554300 [9241,17] (.rd 33554167 38885543000000 3888554300 [] (.bp 223 7482616927 [1048573] (.rd 7482616927 80957304450000 8095730445 [19,84463,16381] (.udf 84 2)) (.rd 223 7482723967 3888554300 [] (.bp 223 7482723967 [262147] (.rd 7482723967 80956051490000 8095605149 [103,447263,2087,4014497] (.udf 84 2)) (.rd 223 35477574871 3888554300 [439,61,73,19,11] (.udf 84 2)))))))) (.bp 19886533 2545476223 [] (.rd 2545476223 30305558240000 3030555824 [953,19,1283] (.rd 33554167 30305558240000 3030555824 [] (.bp 223 7482616927 [1048573] (.rd 7482616927 50934809240000 5093480924 [19,84463] (.udf 84 2)) (.rd 223 7482723967 3030555824 [] (.bp 223 7482723967 [262147] (.udf 84 2) (.rd 223 119723583487 3030555824 [439,37,73,17,19,11] (.udf 84 2))))))) (.rd 19886533 13834582960000 1383458296 [43,31] (.udf 84 2)))))

private def cE2_16 : Cert :=
  (.rd 223 116916223 32759621 [461] (.bp 4194271 33554167 [] (.rd 33554167 13834582960000 1383458296 [17,79] (.rd 3967 2079874297 1383458296 [] (.rd 223 7482616927 1383458296 [13,6917,73,43] (.bp 3967 2079874297 [262147] (.dr 2147483647 (.rd 19886533 41317536410000 4131753641 [43,31] (.rd 1048573 8796067856383 4131753641 [13] (.rd 2079874297 41317536410000 4131753641 [29,563] (.rd 33554167 41317536410000 4131753641 [] (.bp 223 7482616927 [1048573] (.rd 7482616927 92263775320000 9226377532 [19,84463,16381] (.udf 84 2)) (.rd 223 35477574871 4131753641 [439,61,73] (.udf 84 2)))))))) (.rd 3967 133110050911 1383458296 [353,101,150889,7027,17] (.bp 1048573 2147477503 [] cE2_14 cE2_15)))))) (.rd 4194271 137437872127 32759621 [229,31,43] (.udf 84 2))))

private def cE2_17 : Cert :=
  (.rd 607 318246457 47169077 [23] (.bp 223 116916223 [] (.rd 116916223 790689020000 79068902 [17] (.rd 33548287 790689020000 79068902 [] (.bp 607 318246457 [262147] (.rd 318246457 1052080230000 105208023 [37,193] (.udf 84 2)) (.rd 607 1272971263 79068902 [53,41] (.udf 84 2))))) (.rd 223 116917561 47169077 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 79068290 [13,79] (.rd 607 1272971263 79068290 [53,41] (.udf 84 2))) (.rd 223 452936191 47169077 [] (.udf 84 2))))))

private def cE2_18 : Cert :=
  (.bp 16381 33548287 [] (.rd 33548287 196067330000 19606733 [397,1483,23] (.bp 4194271 33554167 [] (.rd 33554167 1073733343 47169077 [17] (.rd 33548287 471690770000 47169077 [677] (.bp 223 69304831 [607] (.rd 69304831 8871018367 147681654 [13] (.rd 33548287 1476816540000 147681654 [] (.bp 3967 519962623 [] (.rd 519962623 4159700983 206266091 [] (.udf 84 2)) (.rd 3967 2079874297 147681654 [] (.udf 84 2))))) (.rd 223 116916223 47169077 [461] (.bp 607 77055007 [3967] (.rd 223 7482616927 121616207 [13,17,6917,11,73] (.rd 77055007 1216162070000 121616207 [463,17] (.udf 84 2))) cE2_17))))) (.rd 4194271 137437872127 19606733 [229,31,43] (.bp 223 69304831 [607] (.udf 84 2) (.rd 223 116916223 19606733 [461] (.udf 84 2)))))) (.rd 16381 123746040000 12374604 [1381,7247,11] (.bp 4194271 33554167 [] (.rd 33554167 1073733343 19604725 [17] (.rd 16381 196047250000 19604725 [19,1193] (.bp 223 69304831 [607] (.udf 84 2) (.rd 223 116916223 19604725 [461] (.udf 84 2))))) (.rd 4194271 123746040000 12374604 [229,31,43] (.udf 84 2)))))

private def cE2_19 : Cert :=
  (.bp 131071 4194271 [] (.rd 4194271 33554167 12374604 [] (.rd 223 17326207 12374604 [] (.rd 262147 34360131583 12374604 [] (.bp 223 17326207 [607] (.rd 17326207 433001030000 43300103 [307,59,43] (.rd 4194271 137437872127 43300103 [229,31,43] (.rd 16381 433001030000 43300103 [1381,7247,11,19,1193] (.udf 84 2)))) (.rd 223 69304831 12374604 [43] (.bp 607 19886533 [16381] (.rd 19886533 2545476223 32759621 [11] cE2_16) (.rd 607 77055007 12374604 [] cE2_18))))))) (.rd 131071 67108351 3132527 [71] (.bp 223 7077127 [3967] (.rd 7077127 56201620000 5620162 [197,5783] (.rd 262147 34360131583 5620162 [] (.bp 607 19886533 [16381] (.udf 84 2) (.rd 607 318184543 5620162 [23,19] (.udf 84 2))))) (.rd 223 17326207 3132527 [17] (.udf 83 2)))))

private def cE2_20 : Cert :=
  (.rd 262147 3144400000 314440 [2017,47] (.br 524287 (.rd 262147 7856030000 785603 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 3132527 [13] (.rd 3967 519962623 3132527 [11,17] (.rd 223 7077127 3132527 [] (.rd 262147 31325270000 3132527 [] cE2_19)))) (.rd 524287 16777183 785603 [] (.bp 223 1769281 [3967] (.rd 1769281 14154247 1413015 [13] (.rd 262147 14130150000 1413015 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 2130896 [] (.rd 262147 21308960000 2130896 [] (.bp 1769281 14154247 [] (.rd 262147 25085550000 2508555 [] (.bp 524287 16777183 [] (.rd 16777183 29495820000 2949582 [19,17] (.udf 84 2)) (.rd 524287 25085550000 2508555 [59] (.udf 84 2)))) (.rd 1769281 56616991 2130896 [] (.udf 84 2))))) (.rd 131071 67108351 1413015 [71] (.udf 83 2))))) (.rd 223 7077127 785603 [] (.bp 3967 2031103 [] (.rd 2031103 16248823 1281124 [] (.rd 223 17326207 1281124 [17] (.rd 262147 12811240000 1281124 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 1844528 [] (.rd 262147 18445280000 1844528 [] (.bp 2031103 16248823 [] (.rd 16248823 20807270000 2080727 [37,11] (.udf 84 2)) (.rd 2031103 18445280000 1844528 [79] (.udf 84 2))))) (.rd 131071 67108351 1281124 [71] (.udf 84 2)))))) (.rd 3967 519962623 785603 [11,17] (.udf 82 2)))))))) (.udf 63 2)))

private def cE2_21 : Cert :=
  (.br 4295032831 (.dr 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 4295032831 218170180990000 21817018099 [29,13,204331,13807,241,61,109] (.rd 155383 166840907614207 21817018099 [47,11,389,13,257,109,1392851,67] (.udf 84 2))))))))) (.bp 155383 5091590143 [] (.rd 5091590143 121564921740000 12156492174 [281,137,89] (.rd 2147483647 121564921740000 12156492174 [] (.rd 33554167 121564921740000 12156492174 [73523] (.rd 16248703 121564921740000 12156492174 [13] (.br 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 17180131327 415734740620000 41573474062 [13,11] (.udf 84 2))))))) (.udf 84 2)))))) (.rd 155383 35885656500000 3588565650 [47,11,195887,251,1392851] (.udf 84 2))))

private def cE2_22 : Cert :=
  (.rd 524287 13435006660000 1343500666 [22039] (.bp 16248703 2079833983 [] (.dr 2147483647 (.rd 2079833983 4259499997183 3794828070 [11,13] (.rd 33554167 37948280700000 3794828070 [277] (.rd 524287 37948280700000 3794828070 [67,61] (.br 4295032831 (.dr 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 4295032831 325844781910000 32584478191 [29,13,204331,13807,241,61,109] (.rd 155383 166840907614207 32584478191 [47,11,389,13,257,1392851,67] (.udf 84 2))))))))) (.bp 155383 5091590143 [] (.rd 5091590143 148999647570000 14899964757 [281,137,89] (.rd 33554167 148999647570000 14899964757 [73523] (.rd 524287 148999647570000 14899964757 [13,137] (.br 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 17180131327 1122651978890000 112265197889 [13,11] (.udf 84 2))))))) (.udf 84 2))))) (.rd 155383 37948280700000 3794828070 [47,11,195887,251,1392851] (.udf 84 2)))))))) (.rd 16248703 13435006660000 1343500666 [3697,23,41] (.br 2147483647 (.rd 2147483647 35885656500000 3588565650 [9241,17] (.rd 33554167 35885656500000 3588565650 [277] (.rd 16248703 35885656500000 3588565650 [] (.rd 524287 17037967499521 3588565650 [] cE2_21)))) (.br 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 4295032831 19550454290000 1955045429 [19,29,13,204331,13807,241] (.udf 84 2)))))))) (.udf 84 2))))))

private def cE2_23 : Cert :=
  (.rd 524287 2444938290000 244493829 [] (.br 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 1073758207 3165784790000 316578479 [17,257] (.rd 8191 1064745010183 316578479 [11,23,7817,227] (.rd 1073733343 3165784790000 316578479 [] (.rd 524287 3165784790000 316578479 [] (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 443083850 [28201] (.udf 84 2)) (.rd 223 59860992511 316578479 [13,439,19,51361,107,73,19379,11] (.udf 84 2)))))))))))))) (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 313654885 [28201] (.udf 84 2)) (.rd 223 59860992511 244493829 [13,439,19,51361,107,73,19379,11] (.udf 84 2)))))

private def cE2_24 : Cert :=
  (.br 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 1073758207 2444925400000 244492540 [17,257] (.rd 8191 1064745010183 244492540 [11,23,5669,7817,227] (.rd 33554167 2444925400000 244492540 [] (.rd 524287 2444925400000 244492540 [] (.bp 223 1108813087 [155383] (.udf 84 2) (.rd 223 59860992511 244492540 [13,439,37,19,51361,107,73,19379,11] (.udf 84 2)))))))))))))) (.udf 84 2))

private def cE2_25 : Cert :=
  (.bp 4194271 33554167 [] (.rd 33554167 1073733343 199147144 [] (.rd 223 233803903 199147144 [] (.rd 524287 1991471440000 199147144 [19] (.bp 223 233803903 [8191] (.dr 1073758207 (.rd 233803903 478830393343 1343500666 [47] (.rd 33554167 13435006660000 1343500666 [17,79] cE2_22))) (.rd 223 1108813087 199147144 [17,13,113,31] (.bp 33554167 1073733343 [] (.rd 1073733343 2444938290000 244493829 [17] cE2_23) (.rd 33554167 1991471440000 199147144 [17,79] cE2_24))))))) (.rd 4194271 137437872127 28715853 [229,31,43] (.udf 84 2)))

private def cE2_26 : Cert :=
  (.rd 2147483647 28197919870000 2819791987 [9241,17] (.rd 1073758207 28197919870000 2819791987 [] (.rd 1073733343 28197919870000 2819791987 [] (.rd 16777183 28197919870000 2819791987 [] (.bp 126943 4159668223 [] (.rd 4159668223 87540914650000 8754091465 [11,193] (.rd 155383 5213778052177 8754091465 [47] (.udf 84 2))) (.rd 126943 39449568337 2819791987 [] (.bp 155383 5091590143 [] (.rd 5091590143 63197626280000 6319762628 [281,137,89] (.udf 84 2)) (.rd 155383 5213778052177 2819791987 [47] (.udf 84 2)))))))))

private def cE2_27 : Cert :=
  (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 1073758207 12190700950000 1219070095 [17,257] (.rd 1073733343 12190700950000 1219070095 [] (.rd 16777183 12190700950000 1219070095 [47] (.br 2147483647 cE2_26 (.bp 126943 4159668223 [] (.rd 4159668223 17244543170000 1724454317 [11,193] (.udf 84 2)) (.rd 126943 39449568337 1219070095 [] (.udf 84 2)))))))))))

private def cE2_28 : Cert :=
  (.rd 16777183 3727260440000 372726044 [] (.bp 33554167 1073733343 [] (.rd 1073733343 5709047290000 570904729 [17] (.rd 16777183 5709047290000 570904729 [] (.br 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 cE2_27))) (.br 2147483647 (.rd 2147483647 7776385660000 777638566 [9241,17] (.rd 1073733343 7776385660000 777638566 [] (.rd 16777183 7776385660000 777638566 [] (.bp 126943 4159668223 [] (.rd 4159668223 9564429530000 956442953 [11,193] (.udf 84 2)) (.rd 126943 39449568337 777638566 [19] (.udf 84 2)))))) (.udf 84 2))))) (.rd 33554167 3727260440000 372726044 [17,79] (.br 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 1073758207 5708977000000 570897700 [17,257] (.rd 33554167 5708977000000 570897700 [17] (.rd 16777183 5708977000000 570897700 [] (.br 2147483647 (.rd 2147483647 7776255250000 777625525 [9241,17] (.udf 84 2)) (.udf 84 2)))))))))))) (.udf 84 2)))))

private def cE2_29 : Cert :=
  (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 1073758207 7994082410000 799408241 [17,257] (.rd 8191 7994082410000 799408241 [11,23,503,61,227,71] (.rd 1073733343 7994082410000 799408241 [] (.rd 16777183 7994082410000 799408241 [] (.bp 223 1108813087 [155383] (.dr 2147483647 (.rd 1108813087 567712300543 2864836571 [28201] (.udf 84 2))) (.rd 223 119721977887 799408241 [13,439,211,37,19379,11] (.br 2147483647 (.rd 2147483647 12734570460000 1273457046 [9241,17] (.udf 84 2)) (.udf 84 2)))))))))))))

private def cE2_30 : Cert :=
  (.rd 1073733343 7810252020000 781025202 [] (.rd 16777183 7810252020000 781025202 [] (.br 2147483647 (.rd 2147483647 12274349460000 1227434946 [9241,17] (.rd 1073733343 12274349460000 1227434946 [] (.rd 16777183 12274349460000 1227434946 [47] (.br 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.udf 84 2))))))) (.udf 84 2))))) (.udf 84 2))))

private def cE2_31 : Cert :=
  (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 1073758207 4582415390000 458241539 [17,257] (.rd 8191 4582415390000 458241539 [11,23,503,5669,61,227,71] (.rd 33554167 4582415390000 458241539 [17] (.rd 16777183 4582415390000 458241539 [] (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 781012047 [28201] (.udf 84 2)) (.rd 223 119721977887 458241539 [13,439,211,37,19379,11] (.udf 84 2)))))))))))

private def cE2_32 : Cert :=
  (.rd 259979263 33277345663 321175389 [4021] (.rd 16777183 3211753890000 321175389 [] (.bp 33554167 1073733343 [] (.rd 1073733343 4582460680000 458246068 [17] (.rd 16777183 4582460680000 458246068 [] (.br 1073758207 (.drz 4295032831 (.drz 17180131327 cE2_29)) (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 781025202 [28201] cE2_30) (.rd 223 119721977887 458246068 [13,439,211,37,19379,11] (.br 2147483647 (.rd 2147483647 5825562670000 582556267 [9241,17] (.udf 84 2)) (.udf 84 2))))))) (.rd 33554167 3211753890000 321175389 [17,79] (.br 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 cE2_31))) (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 452141225 [28201] (.udf 84 2)) (.rd 223 119721977887 321175389 [13,439,211,37,19379,11] (.udf 84 2))))))))

private def cE2_33 : Cert :=
  (.rd 126943 4159668223 143677661 [] (.bp 33554167 1073733343 [] (.rd 1073733343 1658733970000 165873397 [17] (.rd 16777183 1658733970000 165873397 [] (.br 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.udf 84 2)))))))) (.udf 84 2)))) (.rd 33554167 1436776610000 143677661 [17,79] (.udf 84 2))))

private def cE2_34 : Cert :=
  (.rd 16777183 272015720000 27201572 [19,17,33773] (.bp 4194271 33554167 [] (.rd 33554167 1073733343 143677661 [] (.rd 223 233803903 143677661 [3041] (.rd 16777183 1436776610000 143677661 [17] (.bp 223 233803903 [8191] (.rd 126943 4159668223 372726044 [] (.rd 233803903 478830393343 372726044 [47] cE2_28)) (.rd 223 1108813087 143677661 [17,31] (.bp 126943 259979263 [] cE2_32 cE2_33)))))) (.rd 4194271 137437872127 27201572 [229,31,43] (.udf 84 2))))

private def cE2_35 : Cert :=
  (.rd 8191 2147205121 2986967 [1531,11,19] (.rd 155383 5091590143 2986967 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 10376959 [] (.rd 8191 8589017071 10376959 [33601,47,1447,53] (.bp 126943 16248703 [] (.rd 524287 287158530000 28715853 [59,20897] (.rd 16248703 2079833983 28715853 [2239] cE2_25)) (.rd 126943 259979263 10376959 [] (.bp 524287 16777183 [] cE2_34 (.rd 524287 103769590000 10376959 [59,20897] (.udf 84 2))))))) (.rd 131071 67108351 2986967 [71] (.udf 84 2)))))

private def cE2_36 : Cert :=
  (.rd 524221 274842779647 30772339 [13] (.bp 131071 67108351 [] (.rd 67108351 536866807 56832900 [31] (.bp 223 116916223 [] (.rd 116916223 1105912210000 110591221 [17] (.bp 67108351 536866807 [] (.rd 536866807 1392825620000 139282562 [29,59] (.rd 116916223 1392825620000 139282562 [] (.bp 19423 636452863 [] (.rd 636452863 1783026570000 178302657 [3623,31] (.udf 84 2)) (.rd 19423 1392825620000 139282562 [27823,6373,11,13,17,2797] (.udf 84 2))))) (.rd 67108351 1105912210000 110591221 [761,11,18583] (.udf 84 2)))) (.rd 223 554410111 56832900 [17] (.udf 84 2)))) (.rd 131071 68718952447 30772339 [11,8941,13,61] (.udf 84 2))))

private def cE2_37 : Cert :=
  (.rd 262147 17498810000 1749881 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 3002579 [] (.rd 2096893 30025790000 3002579 [] (.rd 262147 30025790000 3002579 [] (.bp 223 8662657 [19423] (.rd 2096893 45953980000 4595398 [] (.rd 262147 34360131583 4595398 [] (.bp 126943 16248703 [] (.rd 16248703 2079833983 6407560 [2239] (.rd 2096893 64075600000 6407560 [] (.bp 8662657 17325313 [] (.rd 17325313 101681160000 10168116 [13,29,109] (.udf 84 2)) (.rd 8662657 277205023 6407560 [] (.udf 84 2))))) (.rd 126943 259979263 4595398 [] (.udf 84 2))))) (.rd 223 116916223 3002579 [59,97] (.udf 84 2)))))) (.rd 131071 67108351 1749881 [71] (.udf 84 2))))

private def cE2_38 : Cert :=
  (.rd 262147 3383140000 338314 [] (.bp 8191 1048447 [] (.rd 262147 4994910000 499491 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 953868 [13] (.rd 262147 9538680000 953868 [] (.bp 1048447 2096893 [] (.rd 2096893 17498810000 1749881 [13,21407] cE2_37) (.rd 1048447 8588877823 953868 [29] (.udf 84 2))))) (.rd 524287 16777183 499491 [] (.udf 84 2)))) (.rd 8191 1272750343 338314 [1531,11,19] (.udf 84 2))))

private def cE2_39 : Cert :=
  (.rd 131071 4194271 115236 [11,13] (.bp 19423 155383 [] (.dr 262147 (.rd 155383 4460030000 446003 [89,37] (.rd 8191 1048447 446003 [] (.rd 223 116916223 446003 [839,23,59,37] (.br 524287 (.rd 524287 16777183 2986967 [] cE2_35) (.bp 8191 1048447 [] (.rd 155383 5091590143 776188 [] (.bp 1048447 2096893 [] (.rd 2096893 12323600000 1232360 [13,21407] (.udf 81 2)) (.rd 1048447 7761880000 776188 [29] (.udf 80 2)))) (.rd 8191 2147205121 446003 [1531,11,19] (.udf 73 2)))))))) (.rd 19423 636452863 115236 [11,2693] (.bp 8191 262111 [] (.br 262147 (.dr 524287 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 9541880000 954188 [2017,47] (.rd 262111 9541880000 954188 [13,137,761,41,5197,71] (.udf 77 2)))))))))))) (.bp 262111 524221 [] (.rd 524221 3384020000 338402 [17,41,1447,29,43] (.br 524287 (.rd 524221 9544570000 954457 [37] (.bp 524287 1048573 [] (.rd 1048573 2147477503 10633763 [13] (.rd 131071 67108351 10633763 [71] (.rd 223 116916223 10633763 [839,59,97] (.rd 524221 106337630000 10633763 [73,17] (.bp 126943 16248703 [] (.rd 16248703 2079833983 30772339 [2239] cE2_36) (.rd 126943 259979263 10633763 [] (.udf 84 2))))))) (.rd 524287 16777183 954457 [] (.udf 84 2)))) (.udf 76 2))) (.rd 262111 2056490000 205649 [13,137,761,41,5197] (.udf 75 2)))) (.rd 8191 1048447 115236 [] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 2056270000 205627 [2017,47] (.br 524287 cE2_38 (.udf 72 2))))))))))) (.udf 70 2)))))))

private def cE2_40 : Cert :=
  (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 4460810000 446081 [2017,47] (.rd 223 116916223 446081 [] (.rd 155383 4460810000 446081 [] (.bp 262111 524221 [] (.dr 524287 (.rd 524221 29926260000 2992626 [41,1447,29,17,43,37,73] (.udf 64 2))) (.rd 262111 4460810000 446081 [13,137,761,41,5197,71] (.br 524287 (.rd 524287 16777183 2990477 [] (.udf 82 2)) (.udf 63 2))))))))))))))

private def cE2_41 : Cert :=
  (.bp 19423 155383 [] (.rd 155383 1013010000 101301 [89,37] (.rd 223 45180245 101301 [37] (.bp 8191 262111 [] (.rd 223 73641289 165115 [839,23,59] (.rd 155383 1651150000 165115 [] (.br 262147 (.drz 1073758207 cE2_40) (.bp 262111 524221 [] (.rd 524221 2410330000 241033 [17,41,1447,29,43] (.udf 62 2)) (.rd 262111 1651150000 165115 [13,137,761,41,5197] (.udf 61 2)))))) (.rd 8191 1048447 101301 [] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 1651010000 165101 [2017,47] (.udf 58 2)))))))))) (.udf 56 2)))))) (.rd 19423 613220000 61322 [11,2693] (.bp 8191 262111 [] (.rd 19423 636452863 80051 [] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 1152410000 115241 [2017,47] (.udf 60 2)))))))))) (.udf 58 2))) (.rd 8191 1048447 61322 [] (.udf 53 2)))))

private def cE2_42 : Cert :=
  (.rd 262147 34360131583 58650461 [] (.bp 131071 67108351 [] (.rd 67108351 536866807 465356679 [] (.bp 67108351 536866807 [] (.dr 2147483647 (.rd 536866807 34936946950000 3493694695 [59,3299] (.bp 155383 5091590143 [] (.rd 5091590143 111324314080000 11132431408 [281,137,89] (.rd 536866807 70368206127103 11132431408 [] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 16467915683 [11] (.udf 84 2)) (.rd 262147 927623412613 11132431408 [11,991] (.udf 84 2))))) (.rd 155383 325865498407 3493694695 [23] (.udf 84 2))))) (.rd 67108351 2199006445567 465356679 [761,11,18583] (.udf 84 2)))) (.rd 131071 68718952447 58650461 [11,8941,13,61] (.udf 77 2))))

private def cE2_43 : Cert :=
  (.rd 67108351 536866807 74272380 [31] (.rd 16248823 742723800000 74272380 [17] (.bp 223 116916223 [] (.rd 116916223 2036318840000 203631884 [17] (.rd 16248823 2036318840000 203631884 [] (.bp 67108351 536866807 [] (.rd 536866807 3280664530000 328066453 [29,59] (.udf 84 2)) (.rd 67108351 2036318840000 203631884 [761,11,18583] (.udf 84 2))))) (.rd 223 116917561 74272380 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 203627825 [13,79] (.rd 16248823 2036278250000 203627825 [] (.bp 67108351 536866807 [] (.rd 536866807 3280559180000 328055918 [29,59] (.udf 84 2)) (.rd 67108351 2036278250000 203627825 [761,11,18583] (.udf 84 2))))) (.rd 223 1108813087 74272380 [13,11,31] (.udf 84 2)))))))

private def cE2_44 : Cert :=
  (.rd 131071 67108351 11122463 [71] (.rd 223 116916223 11122463 [23] (.rd 524221 111224630000 11122463 [73,17] (.rd 262147 34360131583 11122463 [] (.bp 2031103 16248823 [] (.rd 16248823 352544290000 35254429 [37,11,68699] (.rd 524221 274842779647 35254429 [] (.bp 131071 67108351 [] cE2_43 (.rd 131071 68718952447 35254429 [11,8941,13,61] (.udf 84 2))))) (.rd 2031103 111224630000 11122463 [79,317] (.udf 84 2)))))))

private def cE2_45 : Cert :=
  (.dr 524287 (.rd 524221 17174710000 1717471 [41,1447,29,17,43,37] (.rd 262147 17174710000 1717471 [] (.rd 155383 5091590143 1717471 [] (.bp 223 1769281 [3967] (.rd 1769281 57975799807 58650461 [11,2089,379,13] (.rd 131071 67108351 58650461 [] (.rd 524221 274842779647 58650461 [73,17] cE2_42))) (.rd 223 7077127 1717471 [] (.bp 3967 2031103 [] (.rd 2031103 16248823 11122463 [] cE2_44) (.rd 3967 519962623 1717471 [11] (.bp 131071 4194271 [] (.rd 4194271 33554167 2908406 [] (.rd 524221 29084060000 2908406 [73] (.rd 262147 29084060000 2908406 [] (.bp 223 7077127 [3967] (.udf 84 2) (.rd 223 116916223 2908406 [17,23,461] (.udf 81 2)))))) (.rd 131071 67108351 1717471 [71] (.udf 76 2)))))))))))

private def cE2_46 : Cert :=
  (.rd 34360131583 70369549481983 31643128735 [11] (.rd 262111 274842779713 31643128735 [] (.rd 155383 2199329516983 31643128735 [47,11] (.rd 2147483647 316431287350000 31643128735 [19] (.rd 524287 281474439839743 31643128735 [] (.bp 1769281 57975799807 [] (.rd 155383 166840907614207 69667664621 [11,1392851,67,829,17] (.rd 2147483647 696676646210000 69667664621 [] (.bp 57975799807 115951599613 [] (.rd 115951599613 1745330675840000 174533067584 [13,313,107] (.rd 2147483647 1745330675840000 174533067584 [] (.bp 262111 274842779713 [524287] (.rd 274842779713 4782104586740000 478210458674 [11,53,107] (.udf 84 2)) (.rd 262111 549686607871 174533067584 [] (.udf 84 2))))) (.rd 57975799807 474937752018943 69667664621 [11] (.udf 84 2))))) (.rd 1769281 316431287350000 31643128735 [11,131,61,37,13] (.udf 84 2))))))))

private def cE2_47 : Cert :=
  (.rd 536866807 18998143450000 1899814345 [59,3299] (.rd 524287 18998143450000 1899814345 [67] (.br 2147483647 (.rd 2147483647 164728539440000 16472853944 [17] (.rd 155383 325865498407 16472853944 [23,17] (.rd 536866807 70368206127103 16472853944 [] (.rd 524287 164728539440000 16472853944 [17] (.bp 262147 34360131583 [] cE2_46 (.rd 262147 927623412613 16472853944 [11] (.udf 84 2))))))) (.udf 84 2))))

private def cE2_48 : Cert :=
  (.rd 524287 578358910000 57835891 [59,20897] (.rd 131071 67108351 57835891 [] (.rd 262147 34360131583 57835891 [] (.rd 262111 137423224633 57835891 [131,28627] (.bp 131071 67108351 [] (.rd 67108351 536866807 418580519 [] (.rd 524287 4185805190000 418580519 [23] (.bp 67108351 536866807 [] cE2_47 (.rd 67108351 2199006445567 418580519 [761,11,18583] (.udf 84 2))))) (.rd 131071 68718952447 57835891 [11,8941,13,61,151] (.udf 84 2)))))))

private def cE2_49 : Cert :=
  (.bp 223 116917561 [262147] (.rd 116917561 3741361951 194134894 [13,79] (.rd 262111 274842779713 194134894 [] (.rd 16248823 1941348940000 194134894 [] (.rd 524287 1941348940000 194134894 [] (.bp 67108351 536866807 [] (.rd 536866807 3040994340000 304099434 [29,59] (.udf 84 2)) (.rd 67108351 1941348940000 194134894 [761,11,18583] (.udf 84 2))))))) (.rd 223 1108813087 72970903 [13,113,11,3347,31] (.udf 84 2)))

private def cE2_50 : Cert :=
  (.rd 524287 349584740000 34958474 [59,20897] (.rd 262111 137423224633 34958474 [28627] (.bp 131071 67108351 [] (.rd 67108351 536866807 72970903 [31] (.rd 16248823 729709030000 72970903 [17] (.rd 524287 729709030000 72970903 [] (.bp 223 116916223 [] (.rd 116916223 1941385830000 194138583 [17] (.udf 84 2)) (.rd 223 116917561 72970903 [] cE2_49))))) (.rd 131071 68718952447 34958474 [11,8941,13,61,151] (.udf 84 2)))))

private def cE2_51 : Cert :=
  (.bp 524287 16777183 [] (.rd 16777183 327401640000 32740164 [19,17,33773] (.rd 2031103 327401640000 32740164 [] (.rd 262111 137423224633 32740164 [28627] (.bp 131071 67108351 [] (.rd 67108351 536866807 63929424 [31] (.rd 16777183 639294240000 63929424 [17] (.rd 2031103 639294240000 63929424 [] (.bp 223 116916223 [] (.rd 116916223 1410612990000 141061299 [17] (.udf 84 2)) (.rd 223 116917561 63929424 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 141059352 [13,79] (.udf 84 2)) (.rd 223 1108813087 63929424 [47,11,3347,31] (.udf 84 2)))))))) (.rd 131071 68718952447 32740164 [11,8941,13,61,151] (.udf 84 2)))))) (.rd 524287 110928340000 11092834 [59,20897] (.udf 84 2)))

private def cE2_52 : Cert :=
  (.bp 3967 2031103 [] (.rd 2031103 16248823 11092834 [] (.rd 131071 67108351 11092834 [71] (.rd 223 116916223 11092834 [23] (.rd 262147 34360131583 11092834 [] (.rd 262111 110928340000 11092834 [131] (.bp 2031103 16248823 [] (.rd 16248823 349584740000 34958474 [37,11,68699] cE2_50) (.rd 2031103 110928340000 11092834 [79,317] cE2_51))))))) (.rd 3967 519962623 1716763 [11] (.bp 131071 4194271 [] (.rd 4194271 33554167 2906376 [] (.rd 262147 29063760000 2906376 [] (.rd 262111 29063760000 2906376 [] (.bp 223 7077127 [3967] (.rd 7077127 49316770000 4931677 [197,5783] (.udf 84 2)) (.rd 223 116916223 2906376 [17,23,461] (.udf 84 2)))))) (.rd 131071 67108351 1716763 [71] (.udf 84 2)))))

private def cE2_53 : Cert :=
  (.rd 262111 4016320000 401632 [13,137,761,41,5197,71] (.br 524287 (.rd 524287 16777183 1716763 [] (.rd 262147 17167630000 1716763 [] (.rd 262111 17167630000 1716763 [13] (.rd 155383 5091590143 1716763 [] (.bp 223 1769281 [3967] (.rd 1769281 57975799807 57835891 [11,2089,379,13] cE2_48) (.rd 223 7077127 1716763 [] cE2_52)))))) (.bp 223 1769281 [3967] (.udf 76 2) (.rd 223 7077127 401632 [] (.udf 75 2)))))

private def cE2_54 : Cert :=
  (.br 524287 (.rd 524221 4016790000 401679 [] (.rd 155383 4016790000 401679 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 651097 [13] (.rd 524221 6510970000 651097 [37] (.rd 155383 5091590143 651097 [] (.bp 223 1769281 [3967] (.rd 1769281 14154247 1030217 [13] (.udf 84 2)) (.rd 223 7077127 651097 [] (.bp 3967 2031103 [] (.rd 2031103 16248823 958288 [] (.udf 84 2)) (.rd 3967 519962623 651097 [11] (.udf 84 2)))))))) (.rd 524287 16777183 401679 [] (.bp 223 1769281 [3967] (.udf 84 2) (.rd 223 7077127 401679 [] (.udf 84 2))))))) (.udf 74 2))

private def cE2_55 : Cert :=
  (.rd 262147 2273940000 227394 [] (.rd 155383 2273940000 227394 [] (.bp 8191 1048447 [] (.rd 262147 2903710000 290371 [] (.rd 155383 2903710000 290371 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 401575 [13] (.rd 262147 4015750000 401575 [] (.rd 155383 4015750000 401575 [] (.bp 223 1769281 [3967] (.rd 1769281 14154247 519482 [13] (.udf 84 2)) (.rd 223 7077127 401575 [] (.bp 3967 2031103 [] (.rd 2031103 16248823 500538 [] (.udf 84 2)) (.rd 3967 519962623 401575 [11] (.udf 84 2)))))))) (.rd 524287 16777183 290371 [] (.bp 223 1769281 [3967] (.udf 84 2) (.rd 223 7077127 290371 [] (.udf 84 2))))))) (.rd 8191 2147205121 227394 [1531,11,19] (.bp 524287 1048573 [] (.rd 1048573 2147477503 290361 [13] (.udf 84 2)) (.rd 524287 16777183 227394 [] (.udf 84 2)))))))

private def cE2_56 : Cert :=
  (.bp 19423 155383 [] (.rd 155383 988180000 98818 [89,37] (.bp 8191 262111 [] (.rd 155383 1586170000 158617 [] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 4016320000 401632 [2017,47] (.rd 155383 4016320000 401632 [] (.bp 262111 524221 [] cE2_45 cE2_53))))))))))) (.bp 262111 524221 [] (.rd 524221 2274330000 227433 [17,41,1447,29,43] (.rd 155383 2274330000 227433 [] cE2_54)) (.rd 262111 1586170000 158617 [13,137,761,41,5197] (.br 524287 (.rd 262111 2274210000 227421 [71] (.rd 155383 2274210000 227421 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 290405 [13] (.udf 84 2)) (.rd 524287 16777183 227421 [] (.udf 84 2))))) (.udf 73 2)))))) (.rd 8191 1048447 98818 [] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 1586040000 158604 [2017,47] (.rd 155383 1586040000 158604 [] (.br 524287 cE2_55 (.udf 70 2)))))))))))) (.udf 68 2))))) (.rd 19423 604030000 60403 [11,2693] (.bp 8191 262111 [] (.rd 19423 636452863 78492 [] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 1120380000 112038 [2017,47] (.bp 262111 524221 [] (.rd 524221 1424920000 142492 [17,41,1447,29,43] (.udf 73 2)) (.rd 262111 1120380000 112038 [13,137,761,41,5197] (.udf 72 2)))))))))))) (.udf 70 2))) (.rd 8191 1048447 60403 [] (.udf 65 2)))))

private def cE2_57 : Cert :=
  (.bp 8191 16381 [] (.rd 16381 33548287 68379 [19,233] (.rd 607 19886533 68379 [11,29,13] (.bp 3967 126943 [] (.dr 131071 (.rd 126943 16248703 148218 [211] (.rd 223 17326207 148218 [17] (.br 262147 cE2_13 (.udf 49 2))))) (.rd 3967 2031103 68379 [] (.br 131071 (.rd 131071 4194271 142961 [11,13] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 cE2_20)))))))) (.udf 61 2))) (.udf 48 2)))))) (.rd 8191 262111 13215 [] (.bp 607 19423 [] (.rd 19423 155383 41348 [] (.bp 3967 126943 [] (.rd 126943 16248703 61322 [211] (.rd 223 8662657 61322 [17] (.br 131071 cE2_39 cE2_41))) (.rd 3967 2031103 41348 [] (.br 131071 (.rd 131071 4194271 60403 [11,13] cE2_56) (.bp 19423 155383 [] (.rd 155383 563410000 56341 [89,37] (.bp 8191 262111 [] (.rd 155383 717670000 71767 [] (.br 262147 (.drz 1073758207 (.drz 4295032831 (.drz 17180131327 (.drz 4398113619967 (.drz 70369817919487 (.drz 4503668346847231 (.drz 288234774198222847 (.drz 302236066589675721064447 (.rd 262147 988210000 98821 [2017,47] (.udf 58 2)))))))))) (.udf 56 2))) (.rd 8191 1048447 56341 [] (.udf 51 2)))) (.rd 19423 413480000 41348 [11,2693] (.udf 48 2))))))) (.rd 607 9943873 13215 [11,29] (.udf 48 2)))))

private def cE2_58 : Cert :=
  (.rd 7 223 26 [] (.br 31 (.dr 127 (.rd 31 991 152 [13] (.rd 19 607 152 [] (.bp 7 223 [] (.rd 223 1783 477 [] (.bp 19 607 [] (.rd 607 19423 2223 [] (.rd 223 991457 2223 [17,13,11] (.rd 31 3967 2223 [] (.bp 31 3967 [] (.rd 223 1769281 5057 [13] (.bp 3967 7933 [] (.dr 8191 (.rd 7933 63463 13947 [] cE2_3)) (.rd 3967 126943 5057 [] (.br 8191 cE2_57 (.udf 48 2))))) (.rd 31 37633 2223 [59] (.udf 48 2)))))) (.rd 19 18125 477 [11,71,37] (.bp 31 991 [] (.rd 991 7927 920 [] (.rd 19 34959 920 [] (.bp 223 1783 [] (.rd 1783 228223 1899 [17] (.rd 19 37657 1899 [] (.bp 991 7927 [] (.rd 7927 24970000 2497 [83,29,1367] (.udf 48 2)) (.rd 991 2029567 1899 [19,67] (.udf 48 2))))) (.rd 223 410319 920 [17] (.udf 48 2))))) (.rd 31 3967 477 [] (.udf 48 2)))))) (.rd 7 433 152 [] (.bp 7 433 [31] (.rd 433 3463 235 [] (.udf 48 2)) (.rd 7 1063 152 [] (.bp 19 607 [] (.rd 7 2841 203 [] (.udf 48 2)) (.rd 19 5775 152 [11] (.udf 48 2)))))))))) (.bp 19 37 [] (.rd 37 6363 86 [] (.br 127 (.rd 127 66801 263 [17] (.rd 7 1777 263 [11] (.udf 48 2))) (.udf 48 2))) (.rd 19 151 26 [] (.udf 48 2)))))

private def cE2_59 : Cert :=
  (.rd 5 79 11 [] (.br 31 (.rd 7 223 17 [] (.bp 31 61 [] (.rd 61 487 24 [11] (.bp 5 79 [] (.br 127 (.rd 127 11937 47 [11,17] (.bp 79 157 [] (.rd 127 17017 67 [] (.bp 7 223 [] (.rd 223 1783 97 [] (.rd 127 24637 97 [] (.bp 157 313 [] (.rd 313 2503 140 [] (.udf 48 2)) (.rd 157 5023 97 [] (.udf 48 2))))) (.rd 7 853 67 [] (.udf 48 2)))) (.rd 79 631 47 [] (.udf 48 2)))) (.udf 48 2)) (.rd 5 139 24 [] (.br 127 (.rd 127 7619 30 [11,17] (.udf 48 2)) (.udf 48 2))))) (.rd 31 991 17 [13] (.udf 48 2)))) (.udf 48 2)))

private def cE2_60 : Cert :=
  (.drz 2417999216559582106222591 (.br 3 (.bp 3 5 [] (.rd 5 19 5 [] (.br 7 (.bp 7 13 [] (.dr 31 (.rd 13 103 65 [] cE2_0)) (.rd 7 153 11 [] (.bp 5 19 [] cE2_58 cE2_59))) (.udf 48 2))) (.rd 3 11 3 [] (.br 7 (.bp 3 11 [] (.rd 11 43 5 [] (.bp 7 13 [] (.rd 13 103 9 [] (.br 31 (.bp 11 43 [] (.rd 43 1547 18 [] (.bp 31 61 [] (.rd 61 487 25 [11] (.rd 43 2149 25 [] (.bp 13 103 [] (.rd 103 823 33 [] (.udf 48 2)) (.rd 13 649 25 [] (.udf 48 2))))) (.rd 31 991 18 [13] (.udf 48 2)))) (.rd 11 285 13 [] (.udf 48 2))) (.udf 48 2))) (.rd 7 69 5 [] (.udf 48 2)))) (.rd 3 23 4 [] (.bp 7 13 [] (.rd 13 103 5 [] (.udf 48 2)) (.rd 7 55 4 [] (.udf 48 2))))) (.udf 48 2)))) (.udf 48 2)))

private def certE2 : Cert :=
  (.drz 34360786951 (.drz 4503805788946447 (.drz 9007474134745087 (.drz 144119586155921407 (.drz 1180645664737577664511 (.drz 37780084793257861578751 (.drz 75561322543204970528767 (.drz 151120339173031446315007 cE2_60))))))))

private def cE4_0 : Cert :=
  (.rd 155383 1626050000 162605 [89,37] (.rd 223 72521829 162605 [839,23,991,43] (.br 262147 (.rd 262147 4282220000 428222 [2017,47] (.rd 223 116916223 428222 [] (.rd 155383 4282220000 428222 [] (.br 524287 (.rd 524287 16777183 2337071 [] (.rd 7933 2079620083 2337071 [67] (.rd 262147 23370710000 2337071 [] (.rd 155383 5091590143 2337071 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 5278004 [] (.rd 262147 34360131583 5278004 [] (.bp 524287 16777183 [] (.rd 16777183 77005530000 7700553 [19,17,33773] (.udf 84 4)) (.rd 524287 52780040000 5278004 [59] (.udf 82 4))))) (.rd 131071 67108351 2337071 [71] (.udf 77 4))))))) (.bp 7933 1015423 [] (.rd 1015423 8123383 740507 [] (.udf 65 4)) (.rd 7933 2079620083 428222 [67] (.udf 58 4))))))) (.br 524287 (.rd 223 105125767 235708 [] (.rd 155383 2357080000 235708 [] (.bp 7933 1015423 [] (.rd 1015423 8123383 306963 [] (.udf 82 4)) (.rd 7933 2079620083 235708 [67] (.udf 75 4))))) (.udf 56 4)))))

private def cE4_1 : Cert :=
  (.bp 607 19423 [] (.rd 19423 155383 49468 [] (.rd 223 8662657 49468 [17] (.bp 7933 63463 [] (.dr 131071 (.rd 63463 2243200000 224320 [17,373] (.rd 19423 636452863 224320 [11,2693] (.br 262147 (.dr 524287 (.rd 262147 15545790000 1554579 [2017,47] (.udf 48 4))) (.udf 48 4))))) (.rd 7933 1015423 49468 [] (.br 131071 (.rd 131071 4194271 79456 [11,13] (.bp 19423 155383 [] cE4_0 (.rd 19423 636452863 79456 [11,2693] (.br 262147 (.rd 262147 1140130000 114013 [2017,47] (.udf 55 4)) (.udf 53 4))))) (.bp 19423 155383 [] (.rd 155383 725730000 72573 [89,37] (.udf 48 4)) (.rd 19423 494680000 49468 [11,2693] (.udf 48 4)))))))) (.rd 607 9630661 13947 [11,29] (.udf 48 4)))

private def cE4_2 : Cert :=
  (.rd 4295032831 1426052244050000 142605224405 [13,53] (.rd 1073758207 1426052244050000 142605224405 [17] (.rd 116916223 1426052244050000 142605224405 [12041] (.rd 16248703 1426052244050000 142605224405 [163] (.bp 1048573 274881314803 [] (.rd 274881314803 2963461610040000 296346161004 [11,7331] (.rd 17180131327 2963461610040000 296346161004 [] (.rd 4295032831 2963461610040000 296346161004 [19] (.rd 1073758207 2963461610040000 296346161004 [17] (.rd 116916223 2963461610040000 296346161004 [] (.rd 16248703 2180863999606783 296346161004 [] (.bp 81455243263 651641946103 [] (.rd 651641946103 5435234449030000 543523444903 [29,19] (.udf 84 6)) (.rd 81455243263 2963461610040000 296346161004 [331,19477] (.udf 84 6))))))))) (.rd 1048573 4398101036863 142605224405 [13] (.udf 84 6)))))))

private def cE4_3 : Cert :=
  (.rd 17180131327 518428947570000 51842894757 [] (.rd 4295032831 518428947570000 51842894757 [] (.rd 1073758207 518428947570000 51842894757 [] (.rd 116916223 518428947570000 51842894757 [11] (.rd 16248703 518428947570000 51842894757 [] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 142605224405 [] (.rd 17180131327 1426052244050000 142605224405 [] cE4_2)) (.rd 607 1262459228287 51842894757 [11,13,743,83,61,19] (.udf 84 6))))))))

private def cE4_4 : Cert :=
  (.rd 4295032831 1425939367480000 142593936748 [13,53] (.rd 1073758207 1425939367480000 142593936748 [17] (.rd 116916223 1425939367480000 142593936748 [12041] (.rd 16248703 1425939367480000 142593936748 [163] (.bp 1048573 274881314803 [] (.rd 274881314803 2962974199980000 296297419998 [11,7331] (.rd 262147 2962974199980000 296297419998 [23,3389,11,67,83,79159,13] (.rd 17180131327 2962974199980000 296297419998 [] (.rd 4295032831 2962974199980000 296297419998 [19] (.rd 1073758207 2962974199980000 296297419998 [17] (.rd 116916223 2962974199980000 296297419998 [] (.rd 16248703 2180863999606783 296297419998 [] (.bp 81455243263 651641946103 [] (.rd 651641946103 5433595094570000 543359509457 [29,19] (.udf 84 6)) (.rd 81455243263 2962974199980000 296297419998 [331,19477] (.udf 84 6)))))))))) (.rd 1048573 4398101036863 142593936748 [13] (.udf 84 6)))))))

private def cE4_5 : Cert :=
  (.rd 17180131327 518414028790000 51841402879 [] (.rd 4295032831 518414028790000 51841402879 [] (.rd 1073758207 518414028790000 51841402879 [] (.rd 116916223 518414028790000 51841402879 [11] (.rd 16248703 518414028790000 51841402879 [] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 142593936748 [] (.rd 17180131327 1425939367480000 142593936748 [] cE4_4)) (.rd 607 1262459228287 51841402879 [11,13,743,83,61,19,29,59] (.udf 84 6))))))))

private def cE4_6 : Cert :=
  (.rd 4295032831 206643404660000 20664340466 [109] (.rd 1073758207 206643404660000 20664340466 [83] (.rd 116916223 206643404660000 20664340466 [] (.rd 16248703 206643404660000 20664340466 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 51842894757 [11] (.rd 16381 15321637191703 51842894757 [11,31] cE4_3))) (.rd 262147 140738696310271 20664340466 [11,31,306253,2503,81371,663599,127] (.br 34360786951 (.rd 34360786951 4398180729727 51841402879 [59,37] cE4_5) (.udf 84 6))))))))

private def cE4_7 : Cert :=
  (.rd 4295032831 173908246520000 17390824652 [109] (.rd 1073758207 173908246520000 17390824652 [83] (.rd 116916223 173908246520000 17390824652 [] (.rd 16248703 173908246520000 17390824652 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 35213637528 [11] (.udf 84 4))) (.rd 262147 140738696310271 17390824652 [11,31,306253,2503,81371,663599,127] (.br 34360786951 (.rd 34360786951 4398180729727 35212949224 [59,37] (.udf 84 6)) (.udf 84 4))))))))

private def cE4_8 : Cert :=
  (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 12903921935 [11] (.rd 16381 15321637191703 12903921935 [11,31] (.rd 4295032831 129039219350000 12903921935 [] (.rd 1073758207 129039219350000 12903921935 [] (.rd 116916223 129039219350000 12903921935 [] (.rd 16248703 129039219350000 12903921935 [] (.br 34360786951 (.rd 34360786951 4398180729727 20664198247 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.rd 262147 93809231880000 9380923188 [11,31,306253,2503,81371,663599,127] (.udf 84 4)))

private def cE4_9 : Cert :=
  (.rd 1073758207 93809231880000 9380923188 [] (.rd 116916223 93809231880000 9380923188 [17] (.rd 16248703 93809231880000 9380923188 [13] (.bp 607 10183925503 [] (.dr 17180131327 (.dr 34360786951 (.rd 10183925503 20856679430143 118971790144 [23] (.rd 262147 140738696310271 118971790144 [11,31,306253,2503,81371,663599,127] (.rd 4295032831 1189717901440000 118971790144 [109,13,53] (.rd 1073758207 1189717901440000 118971790144 [83,17] (.rd 116916223 1189717901440000 118971790144 [12041,11] (.rd 16248703 1189717901440000 118971790144 [163] (.bp 1048573 274881314803 [] (.rd 274881314803 2097570508950000 209757050895 [11,7331] (.udf 84 6)) (.rd 1048573 4398101036863 118971790144 [13] (.udf 84 6))))))))))) (.rd 607 20367540223 9380923188 [587,163] (.br 17180131327 (.rd 607 81455243263 20664340466 [11] (.rd 17180131327 206643404660000 20664340466 [293,13,11] cE4_6)) (.bp 607 20367540223 [] (.rd 20367540223 173908246520000 17390824652 [173,11] cE4_7) (.rd 607 81455243263 9380923188 [11,19] cE4_8))))))))

private def cE4_10 : Cert :=
  (.rd 16248703 117934616610000 11793461661 [] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 17956787416 [11] (.rd 17180131327 179567874160000 17956787416 [11] (.rd 5090952703 179567874160000 17956787416 [13] (.rd 1073758207 179567874160000 17956787416 [83] (.rd 116916223 179567874160000 17956787416 [] (.rd 16248703 179567874160000 17956787416 [] (.br 34360786951 (.rd 34360786951 4398180729727 37613348218 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.rd 262147 117934616610000 11793461661 [11,31,306253,2503,81371,663599,127] (.udf 84 4))))

private def cE4_11 : Cert :=
  (.bp 607 5091943327 [262147] (.rd 16381 15321637191703 6991162247 [11,31] (.rd 1073758207 69911622470000 6991162247 [] (.rd 116916223 69911622470000 6991162247 [17] (.rd 16248703 69911622470000 6991162247 [13] (.bp 5091943327 10183886653 [] (.dr 17180131327 (.rd 10183886653 222998276220000 22299827622 [13,53,11] (.rd 1073758207 222998276220000 22299827622 [83] (.rd 116916223 222998276220000 22299827622 [] (.rd 16248703 222998276220000 22299827622 [] (.br 34360786951 (.rd 34360786951 4398180729727 63530570417 [59,37] (.udf 84 6)) (.udf 84 4))))))) (.rd 5091943327 69911622470000 6991162247 [14639,181] (.br 17180131327 (.rd 17180131327 117881489870000 11788148987 [293,13] (.udf 84 4)) (.udf 84 4)))))))) (.rd 607 10183925503 2946146728 [] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4145379368 [83,23] (.rd 1073758207 41453793680000 4145379368 [] (.rd 116916223 41453793680000 4145379368 [17] (.rd 16248703 41453793680000 4145379368 [] (.br 17180131327 (.rd 17180131327 54637143970000 5463714397 [293,13] (.udf 84 6)) (.udf 84 4)))))) (.rd 607 20367540223 2946146728 [587,163] (.br 17180131327 (.rd 17180131327 35559394740000 3555939474 [293,13] (.udf 84 4)) (.udf 84 4))))))

private def cE4_12 : Cert :=
  (.rd 1073758207 29461467280000 2946146728 [17,257] (.rd 16248703 29461467280000 2946146728 [3697,23,41] (.rd 1048573 274881314803 2946146728 [] (.rd 607 5090952703 2946146728 [] (.rd 116916223 29461467280000 2946146728 [] (.br 4295032831 (.rd 4295032831 93809231880000 9380923188 [29,13,204331,13807,241,61] (.rd 607 10183925503 9380923188 [] cE4_9)) (.bp 607 5090952703 [16381] (.rd 5090952703 69930305230000 6993030523 [13,6701] (.rd 1073758207 69930305230000 6993030523 [] (.rd 116916223 69930305230000 6993030523 [17] (.rd 16248703 69930305230000 6993030523 [13] (.br 17180131327 (.rd 17180131327 117934616610000 11793461661 [293,13] (.rd 5090952703 117934616610000 11793461661 [] (.rd 1073758207 117934616610000 11793461661 [] (.rd 116916223 117934616610000 11793461661 [] cE4_10)))) (.udf 84 4)))))) (.rd 607 5091943327 2946146728 [11] cE4_11))))))))

private def cE4_13 : Cert :=
  (.rd 116916223 13782764149440000 1378276414944 [17] (.bp 16381 2198645763583 [262147] (.rd 2198645763583 36938747233660000 3693874723366 [1237,211,2655017] (.rd 1272971263 36938747233660000 3693874723366 [] (.rd 116916223 36938747233660000 3693874723366 [17] (.bp 2079833983 4259499997183 [] (.dr 4398113619967 (.rd 4259499997183 278171080786300000 27817108078630 [67,13,14249] (.udf 84 4))) (.rd 2079833983 8723589103607743 3693874723366 [193,13] (.br 4398113619967 (.rd 4398113619967 230689909485260000 23068990948526 [2167447,127] (.udf 84 4)) (.udf 84 4))))))) (.rd 16381 15321637191703 1378276414944 [11,31] (.bp 2079833983 4259499997183 [] (.rd 4259499997183 20375955624410000 2037595562441 [67,13] (.rd 1272971263 20375955624410000 2037595562441 [] (.rd 116916223 20375955624410000 2037595562441 [17] (.br 4398113619967 (.rd 4398113619967 37964449230060000 3796444923006 [2167447,127] (.udf 84 4)) (.udf 84 4))))) (.rd 2079833983 8723589103607743 1378276414944 [193,13] (.udf 84 4))))))

private def cE4_14 : Cert :=
  (.rd 1048573 274881314803 229175006283 [] (.rd 262147 140738696310271 229175006283 [11,31,306253,2503,81371,127] (.rd 1272971263 2291750062830000 229175006283 [13,113] (.rd 116916223 2291750062830000 229175006283 [12041,17,11] (.bp 1048573 274881314803 [] (.rd 274881314803 9007310923464703 1378276414944 [11,7331] (.rd 262147 667411195363321 1378276414944 [23,79159] (.rd 1272971263 13782764149440000 1378276414944 [31,37] cE4_13))) (.rd 1048573 4398101036863 229175006283 [13] (.udf 84 4)))))))

private def cE4_15 : Cert :=
  (.rd 1272971263 20611286050000 2061128605 [13,4729] (.rd 116916223 20611286050000 2061128605 [] (.bp 16248703 2079833983 [] (.dr 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 2079833983 4259499997183 229175006283 [13] cE4_14))))) (.rd 16248703 20611286050000 2061128605 [3697,23,41] (.bp 1048573 2147477503 [] (.dr 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 2147477503 70368542818303 51259800288 [1511,11] (.rd 262147 512598002880000 51259800288 [11,23,31,306253,2503,81371,79159,663599] (.udf 84 4))))))) (.rd 1048573 274881314803 2061128605 [] (.br 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 2147483647 512562998940000 51256299894 [17,19] (.rd 262147 140738696310271 51256299894 [11,31,306253,2503,81371,663599,127] (.udf 84 4)))))) (.br 4295032831 (.rd 4295032831 39628444770000 3962844477 [19,29,13,204331,13807,241,61] (.udf 84 4)) (.udf 84 4)))))))))

private def cE4_16 : Cert :=
  (.rd 4295032831 300926718200000 30092671820 [109] (.rd 116916223 300926718200000 30092671820 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 242295937357 [11] (.rd 607 83426717723911 242295937357 [11,21521,3049,4597,263,23,421,13,83,223,19,479,743,71,751,69193,37,107] (.udf 84 4)))) (.rd 262147 300926718200000 30092671820 [11,23,31,306253,2503,81371,79159] (.br 34360786951 (.rd 34360786951 4398180729727 242263353600 [37] (.rd 607 83426717723911 242263353600 [11,21521,3049,4597,263,23,19913,13,83,223,19,479,743,71,751,69193,59,1753,313,15131,37,107,1201,31] (.udf 84 6))) (.udf 84 4))))))

private def cE4_17 : Cert :=
  (.rd 116916223 143614433920000 14361443392 [] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 24674672657 [11] (.rd 17180131327 246746726570000 24674672657 [] (.rd 5090952703 246746726570000 24674672657 [13] (.rd 116916223 246746726570000 24674672657 [] (.br 34360786951 (.rd 34360786951 4398180729727 87531609110 [37] (.udf 84 6)) (.udf 84 4)))))) (.rd 262147 143614433920000 14361443392 [11,23,31,306253,2503,81371] (.udf 84 4))))

private def cE4_18 : Cert :=
  (.rd 116916223 85872205809750000 8587220580975 [] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 195369971642720000 19536997164272 [11,23,2719] (.rd 4398113619967 195369971642720000 19536997164272 [] (.rd 4259499997183 195369971642720000 19536997164272 [14249] (.rd 34360786951 195369971642720000 19536997164272 [23] (.bp 2147477503 70368542818303 [] (.rd 70368542818303 270460007423790000 27046000742379 [316321,19] (.udf 84 6)) (.rd 2147477503 195369971642720000 19536997164272 [1381,13,11,44587] (.udf 84 6))))))) (.rd 16381 281427731283967 8587220580975 [559201,11,109,17911,59] (.udf 84 6))))

private def cE4_19 : Cert :=
  (.rd 116916223 85869647586340000 8586964758634 [] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 195356730289800000 19535673028980 [11,23,2719] (.rd 4398180729727 195356730289800000 19535673028980 [] (.rd 4259499997183 195356730289800000 19535673028980 [14249] (.bp 2147477503 70368542818303 [] (.rd 70368542818303 270434632103520000 27043463210352 [316321,19] (.udf 84 4)) (.rd 2147477503 195356730289800000 19535673028980 [1381,13,11,44587] (.udf 84 4)))))) (.rd 16381 281427731283967 8586964758634 [559201,11,109,17911,59] (.udf 84 4))))

private def cE4_20 : Cert :=
  (.rd 4259499997183 29084789971840000 2908478997184 [67,13] (.rd 10183886653 29084789971840000 2908478997184 [] (.rd 116916223 29084789971840000 2908478997184 [] (.br 4398113619967 (.rd 34360786951 85872205809750000 8587220580975 [577,11,19,2417,313,96935203] (.rd 4398113619967 85872205809750000 8587220580975 [2167447,127] (.rd 4259499997183 85872205809750000 8587220580975 [] (.rd 10183886653 85428633048449023 8587220580975 [11] cE4_18)))) (.bp 34360786951 4398180729727 [] (.rd 4398180729727 85869647586340000 8586964758634 [180797,29,31] (.rd 4259499997183 85869647586340000 8586964758634 [] (.rd 10183886653 85428633048449023 8586964758634 [11] cE4_19))) (.rd 34360786951 29084789971840000 2908478997184 [577,11,19,2417,313] (.udf 84 4)))))))

private def cE4_21 : Cert :=
  (.rd 2079833983 8723589103607743 1728334624034 [193,13] (.br 4398113619967 (.rd 4398113619967 28472064771660000 2847206477166 [2167447,127] (.rd 10183886653 28472064771660000 2847206477166 [] (.rd 116916223 28472064771660000 2847206477166 [] (.bp 34360786951 4398180729727 [] (.rd 4398180729727 80739758514670000 8073975851467 [180797,29,31] (.rd 4398113619967 80739758514670000 8073975851467 [] (.rd 10183886653 80739758514670000 8073975851467 [11] (.rd 116916223 80739758514670000 8073975851467 [] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 170684753168570000 17068475316857 [11,23,2719] (.udf 84 6)) (.rd 16381 281427731283967 8073975851467 [559201,11,109,17911,59,443] (.udf 84 6))))))) (.rd 34360786951 28472064771660000 2847206477166 [577,11,19,2417,313] (.udf 84 6)))))) (.bp 34360786951 4398180729727 [] (.rd 4398180729727 28471783529900000 2847178352990 [180797,29] (.udf 84 4)) (.rd 34360786951 17283346240340000 1728334624034 [577,11,19,313] (.udf 84 4)))))

private def cE4_22 : Cert :=
  (.br 4295032831 (.rd 4295032831 109364374320000 10936437432 [29,13,204331,13807,241,61] (.rd 607 20367540223 10936437432 [] (.rd 2147477503 70368542818303 10936437432 [] (.rd 116916223 109364374320000 10936437432 [] (.br 17180131327 (.rd 607 81455243263 30092671820 [] (.rd 17180131327 300926718200000 30092671820 [293,13,11] cE4_16)) (.bp 607 20367540223 [] (.rd 20367540223 236184817650000 23618481765 [173,11] (.rd 4295032831 236184817650000 23618481765 [109] (.rd 116916223 236184817650000 23618481765 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 75550232502 [11] (.udf 84 4))) (.rd 262147 236184817650000 23618481765 [11,23,31,306253,2503,81371] (.br 34360786951 (.rd 34360786951 4398180729727 75547064243 [37] (.udf 84 6)) (.udf 84 4))))))) (.rd 607 81455243263 10936437432 [19] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 16042620212 [11] (.rd 16381 15321637191703 16042620212 [11,31] (.rd 4295032831 160426202120000 16042620212 [109] (.rd 116916223 160426202120000 16042620212 [] (.br 34360786951 (.rd 34360786951 4398180729727 30092370217 [59,37] (.udf 84 6)) (.udf 84 4)))))) (.rd 262147 109364374320000 10936437432 [11,31,306253,2503,81371] (.udf 84 4)))))))))) (.bp 607 5090952703 [16381] (.rd 5090952703 78224212240000 7822421224 [13,6701] (.rd 2147477503 70368542818303 7822421224 [] (.rd 116916223 78224212240000 7822421224 [] (.br 17180131327 (.rd 17180131327 143614433920000 14361443392 [293,13,11] (.rd 5090952703 143614433920000 14361443392 [] cE4_17)) (.udf 84 4))))) (.rd 607 5091943327 3083901752 [] (.bp 607 5091943327 [262147] (.rd 16381 15321637191703 7820083578 [11,31] (.rd 2147477503 70368542818303 7820083578 [] (.rd 116916223 78200835780000 7820083578 [] (.bp 5091943327 10183886653 [] (.dr 17180131327 (.rd 10183886653 336909811120000 33690981112 [13,53,11] (.rd 116916223 336909811120000 33690981112 [] (.br 34360786951 (.rd 34360786951 4398180729727 1728334624034 [] (.rd 10183886653 17283346240340000 1728334624034 [95549] (.rd 116916223 17283346240340000 1728334624034 [12041,17,11] (.bp 2079833983 4259499997183 [] cE4_20 cE4_21)))) (.udf 84 4))))) (.rd 5091943327 78200835780000 7820083578 [14639,181] (.br 17180131327 (.rd 17180131327 143535659700000 14353565970 [293,13,11] (.udf 84 4)) (.udf 84 4))))))) (.rd 607 10183925503 3083901752 [] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4423397273 [83,23] (.rd 2147477503 44233972730000 4423397273 [] (.rd 116916223 44233972730000 4423397273 [] (.br 17180131327 (.rd 17180131327 59572101870000 5957210187 [293,13] (.udf 84 4)) (.udf 84 4))))) (.rd 607 20367540223 3083901752 [] (.br 17180131327 (.rd 17180131327 37585821670000 3758582167 [293,13] (.udf 84 4)) (.udf 84 4)))))))))

private def cE4_23 : Cert :=
  (.rd 70369549481983 12707774047538605970000 1270777404753860597 [127] (.rd 4398113619967 12707774047538605970000 1270777404753860597 [] (.rd 274881314803 12707774047538605970000 1270777404753860597 [20539751] (.rd 17180131327 12707774047538605970000 1270777404753860597 [149] (.rd 2147483647 12707774047538605970000 1270777404753860597 [] (.bp 607 2733684972540919807 [2147483647] (.rd 2733684972540919807 87477919121309433823 2374657956056072767 [] (.udf 84 6)) (.rd 607 10935240455561975743 1270777404753860597 [557,877,11,47,149,23,21163,31,9397,112216751] (.udf 84 6))))))))

private def cE4_24 : Cert :=
  (.rd 2147483647 8192687106451749430000 819268710645174943 [257,11,32531] (.bp 607 1366863343268115487 [70369817919487] (.rd 1366863343268115487 20449951518032991710000 2044995151803299171 [83,233] (.rd 144088799796789247 20449951518032991710000 2044995151803299171 [59] (.rd 72059793061183231 20449951518032991710000 2044995151803299171 [842981] (.rd 70369549481983 20449951518032991710000 2044995151803299171 [127] (.rd 4398113619967 20449951518032991710000 2044995151803299171 [125597221] (.rd 274881314803 20449951518032991710000 2044995151803299171 [20539751] (.rd 17180131327 20449951518032991710000 2044995151803299171 [19,149] (.rd 2147483647 20449951518032991710000 2044995151803299171 [17,1787] (.br 2305843009213693951 (.rd 2305843009213693951 180773490780209266760000 18077349078020926676 [31,1361,419,19] (.rd 4259499997183 571700412037908660223 18077349078020926676 [13,67] (.udf 84 6))) (.udf 84 6)))))))))) (.rd 607 2733684972540919807 819268710645174943 [11,13] (.br 2305843009213693951 (.rd 2305843009213693951 12707774047538605970000 1270777404753860597 [37,31,1361,419] (.rd 144088799796789247 12707774047538605970000 1270777404753860597 [] (.rd 72059793061183231 12707774047538605970000 1270777404753860597 [842981] (.rd 70369817919487 12707774047538605970000 1270777404753860597 [] cE4_23)))) (.udf 84 6)))))

private def cE4_25 : Cert :=
  (.dr 288234774198222847 (.rd 144088799796789247 8192687106451749430000 819268710645174943 [19,727] (.rd 72059793061183231 8192687106451749430000 819268710645174943 [13] (.rd 70369817919487 8192687106451749430000 819268710645174943 [257] (.rd 70369549481983 8192687106451749430000 819268710645174943 [59] (.rd 4398113619967 8192687106451749430000 819268710645174943 [19031] (.rd 274881314803 8192687106451749430000 819268710645174943 [11,4485001] (.rd 17180131327 8192687106451749430000 819268710645174943 [53] cE4_24))))))))

private def cE4_26 : Cert :=
  (.rd 144119586155921407 176301680031946004140000 17630168003194600414 [5209] (.rd 72059793061183231 176301680031946004140000 17630168003194600414 [29,3391,137] (.rd 70369549481983 176301680031946004140000 17630168003194600414 [2087] (.rd 4398113619967 176301680031946004140000 17630168003194600414 [71] (.rd 274881314803 176301680031946004140000 17630168003194600414 [346147,2417,83] (.rd 17180131327 146357538677920140103681 17630168003194600414 [] (.rd 2147483647 176301680031946004140000 17630168003194600414 [17,641,2579] (.bp 4259499997183 17865910484184465343 [] (.dr 1180645664737577664511 (.rd 17865910484184465343 13361147386064437361330000 1336114738606443736133 [529555121,2081,233] (.rd 116916223 263274942068641885126687 1336114738606443736133 [2633,11,89,17,24697,53,47,37,13,23,205220489,367,43,51991,4967] (.udf 84 6)))) (.rd 4259499997183 571700412037908660223 17630168003194600414 [13,67] (.udf 84 6))))))))))

private def cE4_27 : Cert :=
  (.rd 2305455974677741663 176281110450339217790000 17628111045033921779 [11,19] (.rd 1366863343268115487 176281110450339217790000 17628111045033921779 [] (.rd 144119586155921407 176281110450339217790000 17628111045033921779 [5209] (.rd 72059793061183231 176281110450339217790000 17628111045033921779 [29,3391,137] (.rd 70369549481983 176281110450339217790000 17628111045033921779 [2087] (.rd 274881314803 176281110450339217790000 17628111045033921779 [346147,2417,83] (.rd 17180131327 146357538677920140103681 17628111045033921779 [] (.rd 2147483647 176281110450339217790000 17628111045033921779 [17,2579] (.bp 4259499997183 17865910484184465343 [] (.dr 1180645664737577664511 (.rd 17865910484184465343 13244028457798808765970000 1324402845779880876597 [529555121,2081,233] (.rd 116916223 263274942068641885126687 1324402845779880876597 [2633,11,89,17,24697,53,13,23,205220489,367,43,51991,4967] (.udf 84 6)))) (.rd 4259499997183 571700412037908660223 17628111045033921779 [13,67] (.udf 84 6)))))))))))

private def cE4_28 : Cert :=
  (.rd 274881314803 24735240854230633781390000 2473524085423063378139 [154493446711] (.rd 2147483647 24735240854230633781390000 2473524085423063378139 [17,13,251,19] (.bp 2360822940270485014021 4721645880540970028041 [] (.rd 4721645880540970028041 604370672709244163589247 5195049856159660035503 [31,269] (.udf 84 6)) (.rd 2360822940270485014021 18886583522163880112167 2473524085423063378139 [] (.udf 84 6)))))

private def cE4_29 : Cert :=
  (.rd 2147483647 12079299175550147794670000 1207929917555014779467 [907,43,13,53,17,2343989,239,93805009,709,47,101,11,401,3918667] (.bp 16381 2360822940270485014021 [72059793061183231] (.rd 17865910484184465343 24735240854230633781390000 2473524085423063378139 [] (.rd 2305843009213693951 24735240854230633781390000 2473524085423063378139 [911] (.rd 1366863343268115487 24735240854230633781390000 2473524085423063378139 [70722649] (.rd 144119586155921407 24735240854230633781390000 2473524085423063378139 [] (.rd 70369549481983 24735240854230633781390000 2473524085423063378139 [1289327239] (.rd 4398113619967 24735240854230633781390000 2473524085423063378139 [] cE4_28)))))) (.rd 16381 2360822940820148584447 1207929917555014779467 [] (.bp 16381 2360822940820148584447 [] (.rd 2360822940820148584447 1208741345699916075236863 2473524084819667403853 [19,66509] (.udf 84 6)) (.rd 16381 16451984728124397682693 1207929917555014779467 [11,23,229,636469,103,13,265241,19,1229] (.udf 84 6))))))

private def cE4_30 : Cert :=
  (.rd 17180131327 151119906804927012274591 1207929917555014779467 [] (.rd 2305843009213693951 12079299175550147794670000 1207929917555014779467 [491,163,773,12517,23] (.rd 1366863343268115487 12079299175550147794670000 1207929917555014779467 [4787,23,563] (.rd 144119586155921407 12079299175550147794670000 1207929917555014779467 [947,89] (.rd 72059793061183231 12079299175550147794670000 1207929917555014779467 [11,41,13,31,53] (.rd 70369549481983 12079299175550147794670000 1207929917555014779467 [66931,29,13,643] (.rd 4398113619967 12079299175550147794670000 1207929917555014779467 [159561383,2287,176459,13] (.rd 274881314803 12079299175550147794670000 1207929917555014779467 [366133,11,71] cE4_29))))))))

private def cE4_31 : Cert :=
  (.rd 274881314803 176055157674399365630000 17605515767439936563 [346147,2417,83] (.rd 17180131327 146357538677920140103681 17605515767439936563 [] (.rd 2147483647 176055157674399365630000 17605515767439936563 [17,641,2579] (.bp 4259499997183 17865910484184465343 [] (.dr 1180645664737577664511 (.rd 17865910484184465343 12079299175550147794670000 1207929917555014779467 [529555121,2081,233] (.rd 116916223 263274942068641885126687 1207929917555014779467 [2633,11,89,17,24697,53,47,37,13,23,205220489,367,43,51991,4967] (.rd 16381 2360822940270485014021 1207929917555014779467 [281,41] cE4_30)))) (.rd 4259499997183 571700412037908660223 17605515767439936563 [13,67] (.udf 84 6))))))

private def cE4_32 : Cert :=
  (.br 2305843009213693951 (.rd 2305843009213693951 176055157674399365630000 17605515767439936563 [31,1361,419,19] (.rd 16381 128529169488986246143 17605515767439936563 [11,1021,88873] (.rd 1366863343268115487 176055157674399365630000 17605515767439936563 [] (.rd 144119586155921407 176055157674399365630000 17605515767439936563 [5209] (.rd 72059793061183231 176055157674399365630000 17605515767439936563 [29,3391,137] (.rd 70369549481983 176055157674399365630000 17605515767439936563 [2087] (.rd 4398113619967 176055157674399365630000 17605515767439936563 [71] cE4_31))))))) (.udf 84 6))

private def cE4_33 : Cert :=
  (.rd 4398113619967 20388139208034231640000 2038813920803423164 [125597221] (.rd 274881314803 20388139208034231640000 2038813920803423164 [20539751] (.rd 17180131327 20388139208034231640000 2038813920803423164 [19,149] (.rd 2147483647 20388139208034231640000 2038813920803423164 [17,1787] (.bp 16381 2305420796748627967 [] (.dr 2305843009213693951 (.rd 2305420796748627967 176301680031946004140000 17630168003194600414 [680516063,11,215488711] (.rd 1366863343268115487 176301680031946004140000 17630168003194600414 [] cE4_26))) (.rd 16381 2305455974677741663 2038813920803423164 [42509] (.bp 16381 2305455974677741663 [4398113619967] (.dr 2305843009213693951 cE4_27) (.rd 16381 9221788720514908183 2038813920803423164 [11,31,1117,701] cE4_32))))))))

private def cE4_34 : Cert :=
  (.rd 72059793061183231 12685155875005821530000 1268515587500582153 [842981] (.rd 70369817919487 12685155875005821530000 1268515587500582153 [] (.rd 70369549481983 12685155875005821530000 1268515587500582153 [127] (.rd 4398113619967 12685155875005821530000 1268515587500582153 [] (.rd 274881314803 12685155875005821530000 1268515587500582153 [20539751] (.rd 17180131327 12685155875005821530000 1268515587500582153 [149] (.rd 2147483647 12685155875005821530000 1268515587500582153 [] (.br 2305843009213693951 (.rd 607 10935240455561975743 2819744025166405504 [557,877,11,47,149,23,21163,31,9397,112216751] (.rd 2305843009213693951 28197440251664055040000 2819744025166405504 [37,31,1361,419,19] (.udf 84 6))) (.bp 607 2733684972540919807 [2147483647] (.rd 2733684972540919807 87477919121309433823 2366772084095101159 [] (.udf 84 6)) (.rd 607 10935240455561975743 1268515587500582153 [557,877,11,47,149,23,21163,31,9397,112216751] (.udf 84 6)))))))))))

private def cE4_35 : Cert :=
  (.br 2305843009213693951 (.rd 607 10935240455561975743 2819691402300718240 [557,877,11,149,23,21163,31,9397,112216751] (.rd 2305843009213693951 28196914023007182400000 2819691402300718240 [37,31,1361,419,19] (.udf 84 6))) (.bp 607 2733684972540919807 [2147483647] (.rd 2733684972540919807 87477919121309433823 2366735010107278842 [] (.udf 84 6)) (.rd 607 10935240455561975743 1268504937461541561 [557,877,11,149,23,21163,31,9397,112216751] (.udf 84 6))))

private def cE4_36 : Cert :=
  (.rd 2305455974677741663 12685049374615415610000 1268504937461541561 [11,19] (.rd 144119586155921407 12685049374615415610000 1268504937461541561 [] (.rd 72059793061183231 12685049374615415610000 1268504937461541561 [842981] (.rd 70369817919487 12685049374615415610000 1268504937461541561 [] (.rd 70369549481983 12685049374615415610000 1268504937461541561 [127] (.rd 274881314803 12685049374615415610000 1268504937461541561 [20539751] (.rd 17180131327 12685049374615415610000 1268504937461541561 [149] (.rd 2147483647 12685049374615415610000 1268504937461541561 [] cE4_35))))))))

private def cE4_37 : Cert :=
  (.rd 274881314803 12683877968820742750000 1268387796882074275 [20539751] (.rd 17180131327 12683877968820742750000 1268387796882074275 [149] (.rd 2147483647 12683877968820742750000 1268387796882074275 [] (.bp 607 2733684972540919807 [2147483647] (.rd 2733684972540919807 87477919121309433823 2366327266093150583 [] (.udf 84 6)) (.rd 607 10935240455561975743 1268387796882074275 [557,877,11,47,149,23,21163,31,9397,112216751,79,37,30697423,13] (.udf 84 6))))))

private def cE4_38 : Cert :=
  (.rd 16381 9221788720514908183 818274838162235076 [11,31,1117,144361937,701] (.br 2305843009213693951 (.rd 2305843009213693951 12683877968820742750000 1268387796882074275 [37,31,1361,419] (.rd 144119586155921407 12683877968820742750000 1268387796882074275 [] (.rd 72059793061183231 12683877968820742750000 1268387796882074275 [842981] (.rd 70369817919487 12683877968820742750000 1268387796882074275 [] (.rd 70369549481983 12683877968820742750000 1268387796882074275 [127] (.rd 4398113619967 12683877968820742750000 1268387796882074275 [] cE4_37)))))) (.udf 84 6)))

private def cE4_39 : Cert :=
  (.rd 274881314803 8182748381622350760000 818274838162235076 [11,4485001] (.rd 17180131327 8182748381622350760000 818274838162235076 [53] (.rd 2147483647 8182748381622350760000 818274838162235076 [257,11,32531] (.bp 607 1366863343268115487 [70369817919487] (.rd 1366863343268115487 20388139208034231640000 2038813920803423164 [83,233] (.rd 144119586155921407 20388139208034231640000 2038813920803423164 [31] (.rd 72059793061183231 20388139208034231640000 2038813920803423164 [842981] (.rd 70369549481983 20388139208034231640000 2038813920803423164 [127] cE4_33)))) (.rd 607 2733684972540919807 818274838162235076 [11,13,73,17] (.bp 16381 2305420796748627967 [] (.rd 2305420796748627967 12685155875005821530000 1268515587500582153 [29491339,680516063,11] (.rd 144119586155921407 12685155875005821530000 1268515587500582153 [] cE4_34)) (.rd 16381 2305455974677741663 818274838162235076 [42509] (.bp 16381 2305455974677741663 [4398113619967] cE4_36 cE4_38))))))))

private def cE4_40 : Cert :=
  (.br 144119586155921407 (.dr 288234774198222847 (.rd 144119586155921407 8182748381622350760000 818274838162235076 [2157523,16693,151] (.rd 16381 2305420796748627967 818274838162235076 [233] (.rd 72059793061183231 8182748381622350760000 818274838162235076 [13] (.rd 70369817919487 8182748381622350760000 818274838162235076 [257] (.rd 70369549481983 8182748381622350760000 818274838162235076 [59] (.rd 4398113619967 8182748381622350760000 818274838162235076 [19031] cE4_39))))))) (.br 288234774198222847 (.rd 288234774198222847 2131572861254634170000 213157286125463417 [11,13] (.rd 72059793061183231 2131572861254634170000 213157286125463417 [] (.rd 70369817919487 2131572861254634170000 213157286125463417 [] (.rd 70369549481983 2131572861254634170000 213157286125463417 [] (.rd 4398113619967 2131572861254634170000 213157286125463417 [] (.rd 274881314803 2131572861254634170000 213157286125463417 [] (.rd 17180131327 2131572861254634170000 213157286125463417 [] (.rd 2147483647 2131572861254634170000 213157286125463417 [] (.bp 16381 558198955630837783 [4259499997183] (.rd 558198955630837783 3448400150361666710000 344840015036166671 [216911,881,13] (.udf 84 6)) (.rd 16381 2305420796748627967 213157286125463417 [233,19] (.udf 84 6))))))))))) (.udf 84 6)))

private def cE4_41 : Cert :=
  (.rd 70369817919487 1225375252161257080000 122537525216125708 [109] (.rd 70369549481983 1225375252161257080000 122537525216125708 [119894771] (.rd 4398113619967 1225375252161257080000 122537525216125708 [39464983] (.rd 274881314803 1225375252161257080000 122537525216125708 [] (.rd 17180131327 1225375252161257080000 122537525216125708 [761,11] (.rd 2147483647 1225375252161257080000 122537525216125708 [19] (.bp 16381 144088799796789247 [] (.dr 144119586155921407 cE4_25) (.rd 16381 558198955630837783 122537525216125708 [4373,13,149,29] cE4_40))))))))

private def cE4_42 : Cert :=
  (.rd 144088799796789247 2947863022682137780000 294786302268213778 [19,727] (.rd 85428633071127361 10934865033104302207 294786302268213778 [23] (.rd 70369817919487 2947863022682137780000 294786302268213778 [257] (.rd 4398113619967 2947863022682137780000 294786302268213778 [19031,39464983] (.rd 274881314803 2947863022682137780000 294786302268213778 [4485001] (.rd 17180131327 2947863022682137780000 294786302268213778 [53,761] (.rd 2147483647 2947863022682137780000 294786302268213778 [13,19] (.bp 4295032831 576469548262227967 [] (.rd 576469548262227967 6032851755267721350000 603285175526772135 [23,132313] (.udf 84 6)) (.rd 4295032831 4611826755915726847 294786302268213778 [13] (.udf 84 6))))))))))

private def cE4_43 : Cert :=
  (.rd 4398113619967 6027460844387262970000 602746084438726297 [] (.rd 274881314803 6027460844387262970000 602746084438726297 [11] (.rd 17180131327 6027460844387262970000 602746084438726297 [] (.rd 2147483647 6027460844387262970000 602746084438726297 [257,11,32531] (.bp 16381 2305420796748627967 [] (.rd 2305420796748627967 8161179279738594360000 816117927973859436 [29491339,680516063,11] (.udf 84 6)) (.rd 16381 2305455974677741663 602746084438726297 [42509] (.bp 16381 2305455974677741663 [4398113619967] (.rd 2305455974677741663 8161135197187422450000 816113519718742245 [11,19] (.udf 84 6)) (.rd 16381 128529169488986246143 602746084438726297 [11,31,1021,1117,88873,144361937,701,211] (.udf 84 6)))))))))

private def cE4_44 : Cert :=
  (.rd 17180131327 2946575277477985570000 294657527747798557 [53,761] (.rd 2147483647 2946575277477985570000 294657527747798557 [13,19] (.bp 16381 558198955630837783 [4259499997183] (.rd 4295032831 4611826755915726847 624105005345047929 [13] (.rd 558198955630837783 6241050053450479290000 624105005345047929 [216911,881,13] (.udf 84 6))) (.rd 16381 2305420796748627967 294657527747798557 [233,19,281] (.bp 4295032831 576469548262227967 [] (.rd 576469548262227967 6027460844387262970000 602746084438726297 [23,132313] (.rd 144119586155921407 6027460844387262970000 602746084438726297 [] (.rd 70369817919487 6027460844387262970000 602746084438726297 [] cE4_43))) (.rd 4295032831 4611826755915726847 294657527747798557 [13] (.udf 84 6)))))))

private def cE4_45 : Cert :=
  (.rd 4398113619967 391801651822582805850000 39180165182258280585 [2287] (.rd 2147483647 391801651822582805850000 39180165182258280585 [53,65537,93805009,11] (.bp 17865910484184465343 142927283873475722743 [] (.rd 142927283873475722743 539765794159674468040000 53976579415967446804 [13,23,5923] (.udf 84 6)) (.rd 17865910484184465343 391801651822582805850000 39180165182258280585 [529555121] (.udf 84 6)))))

private def cE4_46 : Cert :=
  (.bp 116916223 64276170200081498137 [274881314803] (.rd 64276170200081498137 391801651822582805850000 39180165182258280585 [11,13,191] (.rd 17180131327 391801651822582805850000 39180165182258280585 [11,227,193] (.rd 21869730066208604287 391801651822582805850000 39180165182258280585 [] (.rd 2305843009213693951 391801651822582805850000 39180165182258280585 [491] (.rd 2305420796748627967 391801651822582805850000 39180165182258280585 [113] (.rd 288234774198222847 391801651822582805850000 39180165182258280585 [31] (.rd 70369817919487 391801651822582805850000 39180165182258280585 [4049] cE4_45))))))) (.rd 116916223 64276354081474216063 24342162869148256689 [] (.bp 116916223 64276354081474216063 [4295032831] (.rd 64276354081474216063 391800968590383115190000 39180096859038311519 [13,17] (.udf 84 6)) (.rd 116916223 243421628691482566890000 24342162869148256689 [2633,11,89,17,24697,439,47,37,13,23,181,163,205220489,367,31,43,51991,4967] (.udf 84 6)))))

private def cE4_47 : Cert :=
  (.rd 2305843009213693951 243421628691482566890000 24342162869148256689 [] (.rd 2305420796748627967 243421628691482566890000 24342162869148256689 [] (.rd 288234774198222847 243421628691482566890000 24342162869148256689 [] (.rd 70369817919487 243421628691482566890000 24342162869148256689 [] (.rd 4398113619967 243421628691482566890000 24342162869148256689 [] (.rd 274881314803 243421628691482566890000 24342162869148256689 [346147] (.rd 17180131327 151119906804927012274591 24342162869148256689 [] (.rd 2147483647 243421628691482566890000 24342162869148256689 [] cE4_46))))))))

private def cE4_48 : Cert :=
  (.rd 288234774198222847 115199031539487255760000 11519903153948725576 [] (.rd 70369817919487 115199031539487255760000 11519903153948725576 [] (.rd 4398113619967 115199031539487255760000 11519903153948725576 [] (.rd 274881314803 115199031539487255760000 11519903153948725576 [2417] (.rd 17180131327 115199031539487255760000 11519903153948725576 [] (.rd 2147483647 115199031539487255760000 11519903153948725576 [641,17] (.bp 170857266142254721 21869730066208604287 [] (.rd 21869730066208604287 243421628691482566890000 24342162869148256689 [8363,379,167] cE4_47) (.rd 170857266142254721 115199031539487255760000 11519903153948725576 [29,11,53,1657,107941] (.udf 84 6)))))))))

private def cE4_49 : Cert :=
  (.rd 4398113619967 70038407331299286980000 7003840733129928698 [71,125597221] (.rd 274881314803 70038407331299286980000 7003840733129928698 [83] (.rd 17180131327 70038407331299286980000 7003840733129928698 [19] (.rd 2147483647 70038407331299286980000 7003840733129928698 [17,1787] (.bp 4259499997183 17865910484184465343 [] (.rd 17865910484184465343 142927283873475722743 11519903153948725576 [] (.rd 2305843009213693951 115199031539487255760000 11519903153948725576 [] (.rd 2305420796748627967 115199031539487255760000 11519903153948725576 [] cE4_48))) (.rd 4259499997183 571700412037908660223 7003840733129928698 [13,67] (.udf 84 6)))))))

private def cE4_50 : Cert :=
  (.rd 17180131327 17347267253214140160000 1734726725321414016 [] (.rd 2147483647 17347267253214140160000 1734726725321414016 [] (.br 2305843009213693951 (.rd 2305843009213693951 70038407331299286980000 7003840733129928698 [31,1361,419,19] (.rd 4295032831 147578456180713193473 7003840733129928698 [29,5195929957,241,61,13] (.rd 2305420796748627967 70038407331299286980000 7003840733129928698 [215488711] (.rd 288234774198222847 70038407331299286980000 7003840733129928698 [] (.rd 70369817919487 70038407331299286980000 7003840733129928698 [17] cE4_49))))) (.bp 4295032831 4611826755915726847 [] (.rd 4611826755915726847 27806677004507147680000 2780667700450714768 [23,17,257] (.udf 84 6)) (.rd 4295032831 147578456180713193473 1734726725321414016 [29,5195929957,241,61,13] (.udf 84 6))))))

private def cE4_51 : Cert :=
  (.rd 17180131327 391700077683525419560000 39170007768352541956 [11,227] (.rd 21869730066208604287 391700077683525419560000 39170007768352541956 [] (.rd 2305843009213693951 391700077683525419560000 39170007768352541956 [491] (.rd 2305455974677741663 391700077683525419560000 39170007768352541956 [] (.rd 288234774198222847 391700077683525419560000 39170007768352541956 [31] (.rd 70369817919487 391700077683525419560000 39170007768352541956 [4049] (.rd 2147483647 391700077683525419560000 39170007768352541956 [53,65537,11] (.bp 17865910484184465343 142927283873475722743 [] (.rd 142927283873475722743 539573033312999630050000 53957303331299963005 [13,23,5923] (.udf 84 6)) (.rd 17865910484184465343 391700077683525419560000 39170007768352541956 [529555121] (.udf 84 6))))))))))

private def cE4_52 : Cert :=
  (.rd 2305455974677741663 243382417359624674180000 24338241735962467418 [] (.rd 288234774198222847 243382417359624674180000 24338241735962467418 [] (.rd 70369817919487 243382417359624674180000 24338241735962467418 [] (.rd 274881314803 243382417359624674180000 24338241735962467418 [346147] (.rd 17180131327 151119906804927012274591 24338241735962467418 [] (.rd 2147483647 243382417359624674180000 24338241735962467418 [] (.bp 116916223 64276170200081498137 [274881314803] (.rd 64276170200081498137 391700077683525419560000 39170007768352541956 [11,13,191] cE4_51) (.rd 116916223 64276354081474216063 24338241735962467418 [] (.bp 116916223 64276354081474216063 [4295032831] (.rd 64276354081474216063 391699394805533864000000 39169939480553386400 [13,17] (.udf 84 6)) (.rd 116916223 243382417359624674180000 24338241735962467418 [2633,11,89,17,24697,439,13,23,181,163,205220489,367,37,31,43,51991,4967] (.udf 84 6)))))))))))

private def cE4_53 : Cert :=
  (.rd 288234774198222847 115190248845032155190000 11519024884503215519 [] (.rd 70369817919487 115190248845032155190000 11519024884503215519 [] (.rd 274881314803 115190248845032155190000 11519024884503215519 [2417] (.rd 17180131327 115190248845032155190000 11519024884503215519 [] (.rd 2147483647 115190248845032155190000 11519024884503215519 [17] (.bp 170857266142254721 21869730066208604287 [] (.rd 21869730066208604287 243382417359624674180000 24338241735962467418 [8363,379,167] (.rd 2305843009213693951 243382417359624674180000 24338241735962467418 [] cE4_52)) (.rd 170857266142254721 115190248845032155190000 11519024884503215519 [29,11,53,1657,107941] (.udf 84 6))))))))

private def cE4_54 : Cert :=
  (.rd 70369817919487 70035160829696456920000 7003516082969645692 [17] (.rd 274881314803 70035160829696456920000 7003516082969645692 [83] (.rd 17180131327 70035160829696456920000 7003516082969645692 [19] (.rd 2147483647 70035160829696456920000 7003516082969645692 [17,1787] (.bp 4259499997183 17865910484184465343 [] (.rd 17865910484184465343 142927283873475722743 11519024884503215519 [] (.rd 2305843009213693951 115190248845032155190000 11519024884503215519 [] (.rd 2305455974677741663 115190248845032155190000 11519024884503215519 [] cE4_53))) (.rd 4259499997183 571700412037908660223 7003516082969645692 [13,67] (.udf 84 6)))))))

private def cE4_55 : Cert :=
  (.rd 274881314803 17347068084838240310000 1734706808483824031 [] (.rd 17180131327 17347068084838240310000 1734706808483824031 [] (.rd 2147483647 17347068084838240310000 1734706808483824031 [] (.br 2305843009213693951 (.rd 2305843009213693951 70035160829696456920000 7003516082969645692 [31,1361,419,19] (.rd 4295032831 147578456180713193473 7003516082969645692 [29,5195929957,241,61,13] (.rd 2305455974677741663 70035160829696456920000 7003516082969645692 [] (.rd 288234774198222847 70035160829696456920000 7003516082969645692 [] cE4_54)))) (.bp 4295032831 4611826755915726847 [] (.rd 4611826755915726847 27806165259727081300000 2780616525972708130 [23,17,257] (.udf 84 6)) (.rd 4295032831 147578456180713193473 1734706808483824031 [29,5195929957,241,61,13] (.udf 84 6)))))))

private def cE4_56 : Cert :=
  (.rd 288234774198222847 17344877498015180180000 1734487749801518018 [] (.rd 70369817919487 17344877498015180180000 1734487749801518018 [] (.rd 4398113619967 17344877498015180180000 1734487749801518018 [] (.rd 274881314803 17344877498015180180000 1734487749801518018 [] (.rd 17180131327 17344877498015180180000 1734487749801518018 [] (.rd 2147483647 17344877498015180180000 1734487749801518018 [] (.bp 4295032831 4611826755915726847 [] (.rd 4611826755915726847 27800537216312970850000 2780053721631297085 [23,17,257] (.udf 84 6)) (.rd 4295032831 147578456180713193473 1734487749801518018 [29,5195929957,241,61,13] (.udf 84 6)))))))))

private def cE4_57 : Cert :=
  (.rd 17180131327 9898834256385104350000 989883425638510435 [53,149] (.rd 2147483647 9898834256385104350000 989883425638510435 [257,11,32531] (.bp 16381 2305420796748627967 [] (.rd 2305420796748627967 17347267253214140160000 1734726725321414016 [29491339,680516063,11] (.rd 288234774198222847 17347267253214140160000 1734726725321414016 [] (.rd 70369817919487 17347267253214140160000 1734726725321414016 [] (.rd 4398113619967 17347267253214140160000 1734726725321414016 [] (.rd 274881314803 17347267253214140160000 1734726725321414016 [] cE4_50))))) (.rd 16381 2305455974677741663 989883425638510435 [42509,29] (.bp 16381 2305455974677741663 [4398113619967] (.rd 2305455974677741663 17347068084838240310000 1734706808483824031 [11,19] (.rd 288234774198222847 17347068084838240310000 1734706808483824031 [] (.rd 70369817919487 17347068084838240310000 1734706808483824031 [] cE4_55))) (.rd 16381 128529169488986246143 989883425638510435 [11,31,1021,1117,88873,144361937,13,151,701,211] (.br 2305843009213693951 (.rd 2305843009213693951 17344877498015180180000 1734487749801518018 [37,31,1361,419] cE4_56) (.udf 84 6))))))))

private def cE4_58 : Cert :=
  (.rd 2147483647 3720047060363451980000 372004706036345198 [13] (.bp 4295032831 576469548262227967 [] (.rd 576469548262227967 10488325645896697570000 1048832564589669757 [23,132313] (.rd 558198955630837783 10488325645896697570000 1048832564589669757 [] (.rd 70369817919487 10488325645896697570000 1048832564589669757 [] (.rd 4398113619967 10488325645896697570000 1048832564589669757 [] (.rd 274881314803 10488325645896697570000 1048832564589669757 [20539751,11] (.rd 17180131327 10488325645896697570000 1048832564589669757 [149] (.rd 2147483647 10488325645896697570000 1048832564589669757 [257,11,32531] (.br 2305843009213693951 (.rd 2305843009213693951 19239643132942496530000 1923964313294249653 [37,31,1361,419,19] (.udf 84 6)) (.udf 84 6))))))))) (.rd 4295032831 4611826755915726847 372004706036345198 [13] (.udf 84 6))))

private def cE4_59 : Cert :=
  (.rd 2147483647 2232335207400426470000 223233520740042647 [19] (.br 288234774198222847 (.rd 288234774198222847 9898834256385104350000 989883425638510435 [13,30161] (.rd 4295032831 4611826755915726847 989883425638510435 [13] (.rd 16381 2305420796748627967 989883425638510435 [233] (.rd 70369817919487 9898834256385104350000 989883425638510435 [257] (.rd 4398113619967 9898834256385104350000 989883425638510435 [19031] (.rd 274881314803 9898834256385104350000 989883425638510435 [20539751,11,4485001] cE4_57)))))) (.bp 16381 558198955630837783 [4259499997183] (.rd 558198955630837783 3720047060363451980000 372004706036345198 [216911,881,13] (.rd 70369817919487 3720047060363451980000 372004706036345198 [257] (.rd 4398113619967 3720047060363451980000 372004706036345198 [19031] (.rd 274881314803 3720047060363451980000 372004706036345198 [4485001] (.rd 17180131327 3720047060363451980000 372004706036345198 [53] cE4_58))))) (.rd 16381 2305420796748627967 223233520740042647 [233,19,281] (.bp 4295032831 576469548262227967 [] (.rd 576469548262227967 3643097442825725200000 364309744282572520 [23,132313] (.udf 84 6)) (.rd 4295032831 4611826755915726847 223233520740042647 [13] (.udf 84 6)))))))

private def cE4_60 : Cert :=
  (.rd 274881314803 1457076305687661530000 145707630568766153 [] (.rd 17180131327 1457076305687661530000 145707630568766153 [761] (.rd 2147483647 1457076305687661530000 145707630568766153 [19] (.bp 16381 558198955630837783 [4259499997183] (.rd 558198955630837783 1971771096002809180000 197177109600280918 [216911,881,13] (.udf 84 6)) (.rd 16381 2305420796748627967 145707630568766153 [233,19,281] (.udf 84 6))))))

private def cE4_61 : Cert :=
  (.rd 16381 558198955630837783 96782442864733993 [4373,13,149,29] (.br 144119586155921407 (.dr 288234774198222847 (.rd 144119586155921407 2946575277477985570000 294657527747798557 [2157523,16693,151] (.rd 85428633071127361 10934865033104302207 294657527747798557 [23] (.rd 70369817919487 2946575277477985570000 294657527747798557 [257] (.rd 4398113619967 2946575277477985570000 294657527747798557 [19031,39464983] (.rd 274881314803 2946575277477985570000 294657527747798557 [4485001] cE4_44)))))) (.bp 85428633071127361 170857266142254721 [] (.rd 170857266142254721 21869730066208604287 223233520740042647 [23,271] (.rd 70369817919487 2232335207400426470000 223233520740042647 [109] (.rd 4398113619967 2232335207400426470000 223233520740042647 [39464983] (.rd 274881314803 2232335207400426470000 223233520740042647 [] (.rd 17180131327 2232335207400426470000 223233520740042647 [761] cE4_59))))) (.rd 85428633071127361 10934865033104302207 96782442864733993 [23] (.br 288234774198222847 (.rd 288234774198222847 1457076305687661530000 145707630568766153 [11,13] (.rd 70369817919487 1457076305687661530000 145707630568766153 [109] (.rd 4398113619967 1457076305687661530000 145707630568766153 [39464983] cE4_60))) (.udf 84 6))))))

private def cE4_62 : Cert :=
  (.rd 70369817919487 967824428647339930000 96782442864733993 [] (.rd 4398113619967 967824428647339930000 96782442864733993 [] (.rd 274881314803 967824428647339930000 96782442864733993 [] (.rd 17180131327 967824428647339930000 96782442864733993 [11] (.rd 2147483647 967824428647339930000 96782442864733993 [] (.bp 16381 144088799796789247 [] (.dr 144119586155921407 (.dr 288234774198222847 cE4_42)) (.rd 16381 144090998383843327 96782442864733993 [] (.bp 16381 144090998383843327 [4295032831] (.dr 144119586155921407 (.dr 288234774198222847 (.rd 144090998383843327 2947771003655734290000 294777100365573429 [13,241,95947] (.rd 85428633071127361 10934865033104302207 294777100365573429 [23] (.udf 84 6))))) cE4_61))))))))

private def cE4_63 : Cert :=
  (.rd 576469548262227967 6027298622148750900000 602729862214875090 [23,132313] (.rd 144119586155921407 6027298622148750900000 602729862214875090 [] (.rd 85428958954239007 6027298622148750900000 602729862214875090 [] (.rd 70369817919487 6027298622148750900000 602729862214875090 [] (.rd 70369549481983 6027298622148750900000 602729862214875090 [59] (.rd 274881314803 6027298622148750900000 602729862214875090 [11] (.rd 17180131327 6027298622148750900000 602729862214875090 [] (.rd 2147483647 6027298622148750900000 602729862214875090 [257,11,32531] (.bp 16381 2305420796748627967 [] (.rd 2305420796748627967 8160881878143709350000 816088187814370935 [29491339,680516063,11] (.udf 84 6)) (.rd 16381 9221788720514908183 602729862214875090 [11,31,1117,144361937,42509,701] (.udf 84 6)))))))))))

private def cE4_64 : Cert :=
  (.rd 70369817919487 2946536508651948790000 294653650865194879 [257] (.rd 70369549481983 2946536508651948790000 294653650865194879 [] (.rd 274881314803 2946536508651948790000 294653650865194879 [4485001] (.rd 17180131327 2946536508651948790000 294653650865194879 [53,761] (.rd 2147483647 2946536508651948790000 294653650865194879 [13,19] (.bp 16381 558198955630837783 [4259499997183] (.rd 4295032831 4611826755915726847 624087613065331002 [13] (.rd 558198955630837783 6240876130653310020000 624087613065331002 [216911,881,13] (.udf 84 6))) (.rd 16381 2305420796748627967 294653650865194879 [233,19,281] (.bp 4295032831 576469548262227967 [] cE4_63 (.rd 4295032831 4611826755915726847 294653650865194879 [13] (.udf 84 6))))))))))

private def cE4_65 : Cert :=
  (.rd 70369817919487 1457066825541147900000 145706682554114790 [109] (.rd 70369549481983 1457066825541147900000 145706682554114790 [] (.rd 274881314803 1457066825541147900000 145706682554114790 [] (.rd 17180131327 1457066825541147900000 145706682554114790 [761] (.rd 2147483647 1457066825541147900000 145706682554114790 [19] (.bp 16381 558198955630837783 [4259499997183] (.rd 558198955630837783 1971753735493925290000 197175373549392529 [216911,881,13] (.udf 84 6)) (.rd 16381 2305420796748627967 145706682554114790 [233,19,281] (.udf 84 6))))))))

private def cE4_66 : Cert :=
  (.bp 16381 144088799796789247 [] (.dr 144119586155921407 (.dr 288234774198222847 (.rd 144088799796789247 2947824219962549580000 294782421996254958 [19,727] (.rd 85428958954239007 2947824219962549580000 294782421996254958 [] (.rd 70369817919487 2947824219962549580000 294782421996254958 [257] (.rd 70369549481983 2947824219962549580000 294782421996254958 [] (.rd 274881314803 2947824219962549580000 294782421996254958 [4485001] (.rd 17180131327 2947824219962549580000 294782421996254958 [53,761] (.rd 2147483647 2947824219962549580000 294782421996254958 [13,19] (.bp 4295032831 576469548262227967 [] (.rd 576469548262227967 6032689242722910170000 603268924272291017 [23,132313] (.udf 84 6)) (.rd 4295032831 4611826755915726847 294782421996254958 [13] (.udf 84 6)))))))))))) (.rd 16381 144090998383843327 96782024606435973 [] (.bp 16381 144090998383843327 [4295032831] (.dr 144119586155921407 (.dr 288234774198222847 (.rd 144090998383843327 2947732203358585150000 294773220335858515 [13,241,95947] (.udf 84 6)))) (.rd 16381 558198955630837783 96782024606435973 [4373,13,149,29] (.br 144119586155921407 (.dr 288234774198222847 (.rd 144119586155921407 2946536508651948790000 294653650865194879 [2157523,16693,151] (.rd 85428958954239007 2946536508651948790000 294653650865194879 [] cE4_64))) (.br 288234774198222847 (.rd 288234774198222847 1457066825541147900000 145706682554114790 [11,13] (.rd 85428958954239007 1457066825541147900000 145706682554114790 [] cE4_65)) (.udf 84 6)))))))

private def cE4_67 : Cert :=
  (.rd 70369817919487 2132246677974508590000 213224667797450859 [] (.rd 70369549481983 2132246677974508590000 213224667797450859 [] (.rd 4398113619967 2132246677974508590000 213224667797450859 [] (.rd 274881314803 2132246677974508590000 213224667797450859 [] (.rd 17180131327 2132246677974508590000 213224667797450859 [] (.rd 2147483647 2132246677974508590000 213224667797450859 [] (.bp 4295032831 576469548262227967 [] (.rd 576469548262227967 3383875025748067210000 338387502574806721 [23,132313] (.udf 84 6)) (.rd 4295032831 4611826755915726847 213224667797450859 [13] (.udf 84 6)))))))))

private def cE4_68 : Cert :=
  (.rd 4398113619967 1225597901427480880000 122559790142748088 [39464983] (.rd 274881314803 1225597901427480880000 122559790142748088 [] (.rd 17180131327 1225597901427480880000 122559790142748088 [761] (.rd 2147483647 1225597901427480880000 122559790142748088 [19] (.br 288234774198222847 (.rd 288234774198222847 2132246677974508590000 213224667797450859 [11,13] (.rd 144119586155921407 2132246677974508590000 213224667797450859 [] (.rd 144088799796789247 2132246677974508590000 213224667797450859 [] cE4_67))) (.udf 84 6))))))

private def cE4_69 : Cert :=
  (.rd 274881314803 662340915892473350000 66234091589247335 [] (.rd 17180131327 662340915892473350000 66234091589247335 [11] (.rd 2147483647 662340915892473350000 66234091589247335 [] (.br 144119586155921407 (.rd 144119586155921407 1225597901427480880000 122559790142748088 [1907,2157523,16693,151] (.rd 144088799796789247 1225597901427480880000 122559790142748088 [727] (.rd 70369817919487 1225597901427480880000 122559790142748088 [109] (.rd 70369549481983 1225597901427480880000 122559790142748088 [] cE4_68)))) (.udf 84 6)))))

private def cE4_70 : Cert :=
  (.rd 70369817919487 1225581995207923050000 122558199520792305 [109] (.rd 70369549481983 1225581995207923050000 122558199520792305 [] (.rd 4398113619967 1225581995207923050000 122558199520792305 [39464983] (.rd 274881314803 1225581995207923050000 122558199520792305 [] (.rd 17180131327 1225581995207923050000 122558199520792305 [761] (.rd 2147483647 1225581995207923050000 122558199520792305 [19] (.br 288234774198222847 (.rd 288234774198222847 2132198534028997520000 213219853402899752 [11,13] (.udf 84 6)) (.udf 84 6))))))))

private def cE4_71 : Cert :=
  (.rd 70369549481983 662336270347011800000 66233627034701180 [119894771] (.rd 4398113619967 662336270347011800000 66233627034701180 [] (.rd 274881314803 662336270347011800000 66233627034701180 [] (.rd 17180131327 662336270347011800000 66233627034701180 [11] (.rd 2147483647 662336270347011800000 66233627034701180 [] (.br 144119586155921407 (.rd 144119586155921407 1225581995207923050000 122558199520792305 [1907,2157523,16693,151] (.rd 144090998383843327 1225581995207923050000 122558199520792305 [95947] cE4_70)) (.udf 84 6)))))))

private def cE4_72 : Cert :=
  (.rd 144119586155921407 662275884114715550000 66227588411471555 [1907,2157523,16693] (.rd 70369817919487 662275884114715550000 66227588411471555 [] (.rd 70369549481983 662275884114715550000 66227588411471555 [119894771] (.rd 4398113619967 662275884114715550000 66227588411471555 [] (.rd 274881314803 662275884114715550000 66227588411471555 [] (.rd 17180131327 662275884114715550000 66227588411471555 [11] (.rd 2147483647 662275884114715550000 66227588411471555 [] (.br 288234774198222847 (.rd 288234774198222847 859841267021390370000 85984126702139037 [11,13] (.udf 84 6)) (.udf 84 6)))))))))

private def cE4_73 : Cert :=
  (.rd 607 85428958954239007 45375901309803239 [43,13] (.bp 607 85428958954239007 [4398113619967] (.rd 85428958954239007 967820246064359730000 96782024606435973 [153589,52257721,19] (.rd 70369817919487 967820246064359730000 96782024606435973 [] (.rd 70369549481983 967820246064359730000 96782024606435973 [119894771] (.rd 274881314803 967820246064359730000 96782024606435973 [] (.rd 17180131327 967820246064359730000 96782024606435973 [11] (.rd 2147483647 967820246064359730000 96782024606435973 [] cE4_66)))))) (.rd 607 1366863343268115487 45375901309803239 [11,107485517,97,13,199,3264073,142873,19,571,317,2857,53,14347,631,2153,1039,197,61858729,307577,59,37353083,43,894713899,41,30097] (.bp 16381 144088799796789247 [] (.rd 144088799796789247 662340915892473350000 66234091589247335 [2237,19] (.rd 70369817919487 662340915892473350000 66234091589247335 [] (.rd 70369549481983 662340915892473350000 66234091589247335 [119894771] (.rd 4398113619967 662340915892473350000 66234091589247335 [] cE4_69)))) (.rd 16381 144090998383843327 45375901309803239 [] (.bp 16381 144090998383843327 [4295032831] (.rd 144090998383843327 662336270347011800000 66233627034701180 [193,13,241] (.rd 70369817919487 662336270347011800000 66233627034701180 [] cE4_71)) (.rd 16381 558198955630837783 45375901309803239 [4373,13,149,29] (.br 144119586155921407 cE4_72 (.udf 84 6)))))))))

private def cE4_74 : Cert :=
  (.rd 4398113619967 453759013098032390000 45375901309803239 [1291,631,132523] (.rd 4259499997183 17865910484184465343 45375901309803239 [4206611] (.rd 17180131327 453759013098032390000 45375901309803239 [11,211,68713] (.rd 2147483647 453759013098032390000 45375901309803239 [17,146423,19,11,37] (.rd 116916223 64276170200081498137 45375901309803239 [17,31,47,13,157,140663,71] (.bp 4295032831 72059793061183231 [] (.rd 607 1366863343268115487 122537525216125708 [11,107485517,199,3264073,142873,19,571,317,2857,53,631,2153,1039,197,61858729,307577,59,37353083,43,41,17,30097] (.rd 72059793061183231 1225375252161257080000 122537525216125708 [23663,11,41,1637,151,23] cE4_41)) (.rd 4295032831 576469548262227967 45375901309803239 [47,67] (.bp 607 85428633071127361 [70369549481983] cE4_62 cE4_73))))))))

private def cE4_75 : Cert :=
  (.dr 4503805788946447 (.dr 9007474134745087 (.rd 70369817919487 453759013098032390000 45375901309803239 [17] (.rd 70369549481983 453759013098032390000 45375901309803239 [19,530543131,137,43] (.rd 274881314803 453759013098032390000 45375901309803239 [11,197,19,47,165559,4157] (.rd 4295032831 72059793061183231 45375901309803239 [] (.rd 16381 144088799796789247 45375901309803239 [39799,71] (.rd 607 85428633071127361 45375901309803239 [17,13099] cE4_74))))))))

private def cE4_76 : Cert :=
  (.br 288234774198222847 (.rd 288234774198222847 7113245504515047520000 711324550451504752 [13,30161] (.rd 4503668346847231 7113245504515047520000 711324550451504752 [43,239,29,181,2688611,621413119] (.rd 144119586155921407 7113245504515047520000 711324550451504752 [] (.rd 144119586122366431 7113245504515047520000 711324550451504752 [13] (.rd 144088799796789247 7113245504515047520000 711324550451504752 [] (.rd 562956395855863 2361246292173164379583 711324550451504752 [] (.rd 4398113619967 7113245504515047520000 711324550451504752 [19031] (.rd 274881314803 7113245504515047520000 711324550451504752 [11,4485001] (.rd 2147483647 7113245504515047520000 711324550451504752 [257,11] (.br 2305843009213693951 (.rd 2305843009213693951 10286508336905368230000 1028650833690536823 [37,31,1361,419] (.udf 84 6)) (.udf 84 6))))))))))) (.bp 4503668346847231 576469548396445567 [] (.rd 576469548396445567 295152408778980130303 318418093955328083 [11,1409] (.udf 84 6)) (.rd 4503668346847231 2051188620074044370000 205118862007404437 [43,239,29,2688611] (.udf 84 6))))

private def cE4_77 : Cert :=
  (.br 144119586155921407 (.rd 144119586155921407 2051188620074044370000 205118862007404437 [1907,2157523,16693,151] (.rd 144119586122366431 2051188620074044370000 205118862007404437 [10993] (.rd 144088799796789247 2051188620074044370000 205118862007404437 [727] (.rd 562956395855863 2051188620074044370000 205118862007404437 [] (.rd 4398113619967 2051188620074044370000 205118862007404437 [39464983] (.rd 274881314803 2051188620074044370000 205118862007404437 [] (.rd 2147483647 2051188620074044370000 205118862007404437 [19] cE4_76))))))) (.br 288234774198222847 (.rd 288234774198222847 1198392688039002420000 119839268803900242 [11,13] (.udf 84 6)) (.udf 84 6)))

private def cE4_78 : Cert :=
  (.rd 2147483647 533259775967049400000 53325977596704940 [] (.bp 4503737066323951 144119586122366431 [] (.rd 144119586122366431 846460223974417470000 84646022397441747 [577,13,142343273,311,227,66733] (.rd 144088799796789247 846460223974417470000 84646022397441747 [] (.rd 562956395855863 846460223974417470000 84646022397441747 [] (.rd 4398113619967 846460223974417470000 84646022397441747 [] (.rd 274881314803 846460223974417470000 84646022397441747 [] (.rd 2147483647 846460223974417470000 84646022397441747 [] cE4_77)))))) (.rd 4503737066323951 9223653511831451647 53325977596704940 [3659] (.br 144119586155921407 (.rd 144119586155921407 846460223858666660000 84646022385866666 [1907,2157523,16693] (.rd 144088799796789247 846460223858666660000 84646022385866666 [] (.rd 562956395855863 846460223858666660000 84646022385866666 [] (.rd 4398113619967 846460223858666660000 84646022385866666 [] (.rd 274881314803 846460223858666660000 84646022385866666 [] (.rd 2147483647 846460223858666660000 84646022385866666 [] (.br 288234774198222847 (.rd 288234774198222847 1198392687806991080000 119839268780699108 [11,13] (.udf 84 6)) (.udf 84 6)))))))) (.udf 84 6)))))

private def cE4_79 : Cert :=
  (.rd 274881314803 846354014388787500000 84635401438878750 [] (.rd 2147483647 846354014388787500000 84635401438878750 [] (.br 288234774198222847 (.rd 288234774198222847 1198179812260328820000 119817981226032882 [11,13] (.rd 144119586155921407 1198179812260328820000 119817981226032882 [151] (.rd 144119586122366431 1198179812260328820000 119817981226032882 [10993] (.rd 562956395855863 1198179812260328820000 119817981226032882 [] (.rd 4398113619967 1198179812260328820000 119817981226032882 [39464983] (.rd 274881314803 1198179812260328820000 119817981226032882 [] (.rd 2147483647 1198179812260328820000 119817981226032882 [19] (.bp 16381 558198955630837783 [4259499997183] (.rd 558198955630837783 1525665480281705770000 152566548028170577 [216911,881,13] (.udf 84 6)) (.rd 16381 2305420796748627967 119817981226032882 [233,19] (.udf 84 6)))))))))) (.udf 84 6))))

private def cE4_80 : Cert :=
  (.rd 4398113619967 533217621078384980000 53321762107838498 [] (.rd 274881314803 533217621078384980000 53321762107838498 [] (.rd 2147483647 533217621078384980000 53321762107838498 [] (.br 144119586155921407 (.rd 144119586155921407 846354014388787500000 84635401438878750 [1907,2157523,16693] (.rd 144119586122366431 846354014388787500000 84635401438878750 [] (.rd 562956395855863 846354014388787500000 84635401438878750 [] (.rd 4398113619967 846354014388787500000 84635401438878750 [] cE4_79)))) (.udf 84 6)))))

private def cE4_81 : Cert :=
  (.rd 4398113619967 389214840517450680000 38921484051745068 [132523] (.rd 2147483647 389214840517450680000 38921484051745068 [17] (.rd 116916223 64276170200081498137 38921484051745068 [31] (.bp 16381 144088799796789247 [] (.rd 144088799796789247 533259775967049400000 53325977596704940 [2237,19] (.rd 562956395855863 533259775967049400000 53325977596704940 [] (.rd 4398113619967 533259775967049400000 53325977596704940 [] (.rd 274881314803 533259775967049400000 53325977596704940 [] cE4_78)))) (.rd 16381 558198955630837783 38921484051745068 [4373,149,29] (.bp 4503737066323951 144119586122366431 [] (.rd 144119586122366431 533217621078384980000 53321762107838498 [577,13,142343273,311,227,66733] (.rd 562956395855863 533217621078384980000 53321762107838498 [] cE4_80)) (.rd 4503737066323951 9223653511831451647 38921484051745068 [3659] (.br 144119586155921407 (.rd 144119586155921407 533217621032452500000 53321762103245250 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))))))

private def cE4_82 : Cert :=
  (.rd 144088799796789247 7096143892644778350000 709614389264477835 [] (.rd 72059793061183231 7096143892644778350000 709614389264477835 [13] (.rd 4503805788946447 7096143892644778350000 709614389264477835 [17] (.rd 562956395855863 2361246292173164379583 709614389264477835 [] (.rd 4398113619967 7096143892644778350000 709614389264477835 [19031] (.rd 274881314803 7096143892644778350000 709614389264477835 [11,4485001] (.rd 2147483647 7096143892644778350000 709614389264477835 [257,11] (.br 2305843009213693951 (.rd 2305843009213693951 10250783366952777920000 1025078336695277792 [37,31,1361,419] (.udf 84 6)) (.udf 84 6)))))))))

private def cE4_83 : Cert :=
  (.rd 4503805788946447 2049764140180111100000 204976414018011110 [] (.rd 562956395855863 2049764140180111100000 204976414018011110 [] (.rd 4398113619967 2049764140180111100000 204976414018011110 [39464983] (.rd 274881314803 2049764140180111100000 204976414018011110 [] (.rd 2147483647 2049764140180111100000 204976414018011110 [19] (.br 288234774198222847 (.rd 288234774198222847 7096143892644778350000 709614389264477835 [13,30161] (.rd 4503668346847231 7096143892644778350000 709614389264477835 [43,239,29,181,2688611,621413119] cE4_82)) (.bp 4503668346847231 576469548396445567 [] (.rd 576469548396445567 295152408778980130303 318074951825395507 [11,1409] (.udf 84 6)) (.rd 4503668346847231 2049764140180111100000 204976414018011110 [43,239,29,2688611] (.udf 84 6)))))))))

private def cE4_84 : Cert :=
  (.rd 72059793061183231 18407479068099105290000 1840747906809910529 [] (.rd 4503805788946447 18407479068099105290000 1840747906809910529 [] (.rd 4398113619967 18407479068099105290000 1840747906809910529 [] (.rd 274881314803 18407479068099105290000 1840747906809910529 [] (.rd 2147483647 18407479068099105290000 1840747906809910529 [] (.bp 83426717723911 2733726686377115647 [] (.rd 2733726686377115647 56351861778596218310000 5635186177859621831 [43,73] (.udf 84 6)) (.rd 83426717723911 1399689420664820532991 1840747906809910529 [2521,17,2099359,13] (.udf 84 6))))))))

private def cE4_85 : Cert :=
  (.rd 4398113619967 10236060847576049360000 1023606084757604936 [] (.rd 274881314803 10236060847576049360000 1023606084757604936 [20539751] (.rd 2147483647 10236060847576049360000 1023606084757604936 [] (.br 2305843009213693951 (.rd 2305843009213693951 18407479068099105290000 1840747906809910529 [37,31,1361,419] (.rd 2305420796748627967 18407479068099105290000 1840747906809910529 [] (.rd 288234774198222847 18407479068099105290000 1840747906809910529 [] (.rd 144119586155921407 18407479068099105290000 1840747906809910529 [] cE4_84)))) (.udf 84 6)))))

private def cE4_86 : Cert :=
  (.rd 144119586155921407 18407254810809361220000 1840725481080936122 [] (.rd 72059793061183231 18407254810809361220000 1840725481080936122 [] (.rd 4503805788946447 18407254810809361220000 1840725481080936122 [] (.rd 274881314803 18407254810809361220000 1840725481080936122 [] (.rd 2147483647 18407254810809361220000 1840725481080936122 [] (.bp 83426717723911 2733726686377115647 [] (.rd 2733726686377115647 56349760113216701250000 5634976011321670125 [43,73] (.udf 84 6)) (.rd 83426717723911 1399689420664820532991 1840725481080936122 [2521,17,2099359,13] (.udf 84 6))))))))

private def cE4_87 : Cert :=
  (.rd 4503805788946447 10235991500843163760000 1023599150084316376 [17] (.rd 4503668346847231 9444877080927364186111 1023599150084316376 [] (.rd 274881314803 10235991500843163760000 1023599150084316376 [20539751] (.rd 2147483647 10235991500843163760000 1023599150084316376 [] (.br 2305843009213693951 (.rd 2305843009213693951 18407254810809361220000 1840725481080936122 [37,31,1361,419] (.rd 2305455974677741663 18407254810809361220000 1840725481080936122 [] (.rd 288234774198222847 18407254810809361220000 1840725481080936122 [] cE4_86))) (.udf 84 6))))))

private def cE4_88 : Cert :=
  (.rd 2147483647 7088686392375720060000 708868639237572006 [257,11] (.bp 16381 2305420796748627967 [] (.rd 2305420796748627967 10236060847576049360000 1023606084757604936 [29491339,680516063,11] (.rd 288234774198222847 10236060847576049360000 1023606084757604936 [] (.rd 144119586155921407 10236060847576049360000 1023606084757604936 [] (.rd 72059793061183231 10236060847576049360000 1023606084757604936 [842981] (.rd 4503805788946447 10236060847576049360000 1023606084757604936 [17] (.rd 4503668346847231 9444877080927364186111 1023606084757604936 [] cE4_85)))))) (.rd 16381 2305455974677741663 708868639237572006 [] (.bp 16381 2305455974677741663 [4398113619967] (.rd 2305455974677741663 10235991500843163760000 1023599150084316376 [11,19] (.rd 288234774198222847 10235991500843163760000 1023599150084316376 [] (.rd 144119586155921407 10235991500843163760000 1023599150084316376 [] (.rd 72059793061183231 10235991500843163760000 1023599150084316376 [842981] cE4_87)))) (.rd 16381 128529169488986246143 708868639237572006 [11,31,1021,1117,88873,19,73,701,211] (.br 2305843009213693951 (.rd 2305843009213693951 10235228736083091770000 1023522873608309177 [37,31,1361,419] (.udf 84 6)) (.udf 84 6)))))))

private def cE4_89 : Cert :=
  (.rd 4503668346847231 7088686392375720060000 708868639237572006 [43,239,29,181,2688611,621413119] (.rd 16381 2305420796748627967 708868639237572006 [233] (.rd 144119586155921407 7088686392375720060000 708868639237572006 [] (.rd 72059793061183231 7088686392375720060000 708868639237572006 [13] (.rd 4503805788946447 7088686392375720060000 708868639237572006 [17] (.rd 562956395855863 2361246292173164379583 708868639237572006 [] (.rd 4398113619967 7088686392375720060000 708868639237572006 [19031] (.rd 274881314803 7088686392375720060000 708868639237572006 [11,4485001] cE4_88))))))))

private def cE4_90 : Cert :=
  (.bp 4503668346847231 576469548396445567 [] (.rd 576469548396445567 295152408778980130303 738596257338287649 [11,1409] (.rd 558198955630837783 7385962573382876490000 738596257338287649 [] (.rd 144119586155921407 7385962573382876490000 738596257338287649 [] (.rd 72059793061183231 7385962573382876490000 738596257338287649 [] (.rd 4503805788946447 7385962573382876490000 738596257338287649 [17] (.rd 4398113619967 7385962573382876490000 738596257338287649 [] (.rd 274881314803 7385962573382876490000 738596257338287649 [11] (.rd 2147483647 7385962573382876490000 738596257338287649 [257,11] (.br 2305843009213693951 (.rd 2305843009213693951 10866744592559741780000 1086674459255974178 [37,31,1361,419] (.udf 84 6)) (.udf 84 6)))))))))) (.rd 4503668346847231 3237695399411768150000 323769539941176815 [43,239,29,181,2688611] (.udf 84 6)))

private def cE4_91 : Cert :=
  (.rd 558198955630837783 3237695399411768150000 323769539941176815 [216911,881,13] (.rd 144119586155921407 3237695399411768150000 323769539941176815 [] (.rd 72059793061183231 3237695399411768150000 323769539941176815 [13] (.rd 4503805788946447 3237695399411768150000 323769539941176815 [] (.rd 562956395855863 2361246292173164379583 323769539941176815 [] (.rd 4398113619967 3237695399411768150000 323769539941176815 [19031] (.rd 274881314803 3237695399411768150000 323769539941176815 [4485001] (.rd 2147483647 3237695399411768150000 323769539941176815 [13] cE4_90))))))))

private def cE4_92 : Cert :=
  (.rd 72059793061183231 2049141437223648640000 204914143722364864 [] (.rd 4503805788946447 2049141437223648640000 204914143722364864 [] (.rd 562956395855863 2049141437223648640000 204914143722364864 [] (.rd 4398113619967 2049141437223648640000 204914143722364864 [39464983] (.rd 274881314803 2049141437223648640000 204914143722364864 [] (.rd 2147483647 2049141437223648640000 204914143722364864 [19] (.br 288234774198222847 (.rd 288234774198222847 7088686392375720060000 708868639237572006 [13,30161] cE4_89) (.bp 16381 558198955630837783 [4259499997183] cE4_91 (.rd 16381 2305420796748627967 204914143722364864 [233,19] (.bp 4503668346847231 576469548396445567 [] (.rd 576469548396445567 295152408778980130303 317925031921669710 [11,1409] (.udf 84 6)) (.rd 4503668346847231 2049141437223648640000 204914143722364864 [43,239,29,2688611] (.udf 84 6))))))))))))

private def cE4_93 : Cert :=
  (.rd 288234774198222847 1197693612695551270000 119769361269555127 [11,13] (.rd 72059793061183231 1197693612695551270000 119769361269555127 [] (.rd 4503805788946447 1197693612695551270000 119769361269555127 [] (.rd 562956395855863 1197693612695551270000 119769361269555127 [] (.rd 4398113619967 1197693612695551270000 119769361269555127 [39464983] (.rd 274881314803 1197693612695551270000 119769361269555127 [] (.rd 2147483647 1197693612695551270000 119769361269555127 [19] (.bp 16381 558198955630837783 [4259499997183] (.rd 558198955630837783 1524877271905760370000 152487727190576037 [216911,881,13] (.udf 84 6)) (.rd 16381 2305420796748627967 119769361269555127 [233,19] (.udf 84 6))))))))))

private def cE4_94 : Cert :=
  (.rd 562956395855863 846111394479283190000 84611139447928319 [] (.rd 4398113619967 846111394479283190000 84611139447928319 [] (.rd 274881314803 846111394479283190000 84611139447928319 [] (.rd 2147483647 846111394479283190000 84611139447928319 [] (.bp 16381 144088799796789247 [] (.dr 144119586155921407 (.rd 144088799796789247 2049764140180111100000 204976414018011110 [2237,19,727] (.rd 72059793061183231 2049764140180111100000 204976414018011110 [] cE4_83))) (.rd 16381 558198955630837783 84611139447928319 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 2049141437223648640000 204914143722364864 [1907,2157523,16693,151] cE4_92) (.br 288234774198222847 cE4_93 (.udf 84 6)))))))))

private def cE4_95 : Cert :=
  (.rd 144119586155921407 1197906315268061890000 119790631526806189 [151] (.rd 144088799796789247 1197906315268061890000 119790631526806189 [727] (.rd 4503805788946447 1197906315268061890000 119790631526806189 [] (.rd 562956395855863 1197906315268061890000 119790631526806189 [] (.rd 4398113619967 1197906315268061890000 119790631526806189 [39464983] (.rd 274881314803 1197906315268061890000 119790631526806189 [] (.rd 2147483647 1197906315268061890000 119790631526806189 [19] (.bp 4295032831 576469548262227967 [] (.rd 576469548262227967 1512126982693894630000 151212698269389463 [23,132313] (.udf 84 6)) (.rd 4295032831 4611826755915726847 119790631526806189 [13] (.udf 84 6))))))))))

private def cE4_96 : Cert :=
  (.rd 144088799796789247 846217542945353320000 84621754294535332 [] (.rd 4503805788946447 846217542945353320000 84621754294535332 [6379517] (.rd 562956395855863 846217542945353320000 84621754294535332 [] (.rd 4398113619967 846217542945353320000 84621754294535332 [] (.rd 274881314803 846217542945353320000 84621754294535332 [] (.rd 2147483647 846217542945353320000 84621754294535332 [] (.br 288234774198222847 (.rd 288234774198222847 1197906315268061890000 119790631526806189 [11,13] cE4_95) (.udf 84 6))))))))

private def cE4_97 : Cert :=
  (.rd 144088799796789247 533163449365986500000 53316344936598650 [2237,19] (.rd 4503805788946447 533163449365986500000 53316344936598650 [] (.rd 562956395855863 533163449365986500000 53316344936598650 [] (.rd 4398113619967 533163449365986500000 53316344936598650 [] (.rd 274881314803 533163449365986500000 53316344936598650 [] (.rd 2147483647 533163449365986500000 53316344936598650 [] (.br 144119586155921407 (.rd 144119586155921407 846217542945353320000 84621754294535332 [1907,2157523,16693] cE4_96) (.udf 84 6))))))))

private def cE4_98 : Cert :=
  (.br 144119586155921407 (.rd 144119586155921407 846209960020551940000 84620996002055194 [1907,2157523,16693] (.rd 144090998383843327 846209960020551940000 84620996002055194 [] (.rd 4503805788946447 846209960020551940000 84620996002055194 [6379517] (.rd 562956395855863 846209960020551940000 84620996002055194 [] (.rd 4398113619967 846209960020551940000 84620996002055194 [] (.rd 274881314803 846209960020551940000 84620996002055194 [] (.rd 2147483647 846209960020551940000 84620996002055194 [] (.br 288234774198222847 (.rd 288234774198222847 1197891119705187530000 119789111970518753 [11,13] (.udf 84 6)) (.udf 84 6))))))))) (.udf 84 6))

private def cE4_99 : Cert :=
  (.rd 16381 144090998383843327 38916352265497900 [] (.bp 16381 144090998383843327 [4295032831] (.rd 144090998383843327 533160439169267610000 53316043916926761 [193,13,241] (.rd 4503805788946447 533160439169267610000 53316043916926761 [] (.rd 562956395855863 533160439169267610000 53316043916926761 [] (.rd 4398113619967 533160439169267610000 53316043916926761 [] (.rd 274881314803 533160439169267610000 53316043916926761 [] (.rd 2147483647 533160439169267610000 53316043916926761 [] cE4_98)))))) (.rd 16381 558198955630837783 38916352265497900 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 533121309658918680000 53312130965891868 [1907,2157523,16693] (.rd 4503805788946447 533121309658918680000 53312130965891868 [] (.rd 562956395855863 533121309658918680000 53312130965891868 [] (.rd 4398113619967 533121309658918680000 53312130965891868 [] (.rd 274881314803 533121309658918680000 53312130965891868 [] (.rd 2147483647 533121309658918680000 53312130965891868 [] (.br 288234774198222847 (.rd 288234774198222847 654105105389225450000 65410510538922545 [11,13] (.udf 84 6)) (.udf 84 6)))))))) (.udf 84 6)))))

private def cE4_100 : Cert :=
  (.rd 4295032831 72059793061183231 38916352265497900 [] (.rd 562956395855863 389163522654979000000 38916352265497900 [1051,13] (.rd 4398113619967 389163522654979000000 38916352265497900 [132523] (.rd 2147483647 389163522654979000000 38916352265497900 [17] (.rd 116916223 64276170200081498137 38916352265497900 [31] (.bp 4295032831 72059793061183231 [] (.rd 72059793061183231 846111394479283190000 84611139447928319 [23663,11,41,1637,151,23] (.rd 4503805788946447 846111394479283190000 84611139447928319 [6379517] cE4_94)) (.rd 4295032831 576469548262227967 38916352265497900 [47,67] (.bp 16381 144088799796789247 [] cE4_97 cE4_99))))))))

private def cE4_101 : Cert :=
  (.rd 4398113619967 533365172489024070000 53336517248902407 [] (.rd 2147483647 533365172489024070000 53336517248902407 [] (.rd 116916223 533365172489024070000 53336517248902407 [11] (.br 144119586155921407 (.rd 144119586155921407 846725814125420230000 84672581412542023 [1907,2157523,16693] (.rd 144088799796789247 846725814125420230000 84672581412542023 [] (.rd 9007336691597311 846725814125420230000 84672581412542023 [] (.rd 9007310923464703 846725814125420230000 84672581412542023 [] (.rd 562956395855863 846725814125420230000 84672581412542023 [] (.rd 4398113619967 846725814125420230000 84672581412542023 [] (.rd 2147483647 846725814125420230000 84672581412542023 [] (.rd 116916223 846725814125420230000 84672581412542023 [] (.br 288234774198222847 (.rd 288234774198222847 1198925107370991780000 119892510737099178 [11,13] (.udf 84 6)) (.udf 84 6)))))))))) (.udf 84 6)))))

private def cE4_102 : Cert :=
  (.rd 562956395855863 389270984630428720000 38927098463042872 [1051,13] (.rd 4398113619967 389270984630428720000 38927098463042872 [132523] (.rd 2147483647 389270984630428720000 38927098463042872 [17] (.bp 16381 144088799796789247 [] (.rd 144088799796789247 533365172489024070000 53336517248902407 [2237,19] (.rd 9007336691597311 533365172489024070000 53336517248902407 [] (.rd 9007310923464703 533365172489024070000 53336517248902407 [] (.rd 562956395855863 533365172489024070000 53336517248902407 [] cE4_101)))) (.rd 16381 558198955630837783 38927098463042872 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 533323000889953010000 53332300088995301 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))))

private def cE4_103 : Cert :=
  (.rd 144088799796789247 7123438425422704580000 712343842542270458 [] (.rd 72059793061183231 7123438425422704580000 712343842542270458 [13] (.rd 9007474134745087 7123438425422704580000 712343842542270458 [] (.rd 9007310923464703 7123438425422704580000 712343842542270458 [211] (.rd 562956395855863 2361246292173164379583 712343842542270458 [] (.rd 4398113619967 7123438425422704580000 712343842542270458 [19031] (.rd 2147483647 7123438425422704580000 712343842542270458 [257] (.rd 116916223 3984037212313175998471 712343842542270458 [] (.br 2305843009213693951 (.rd 2305843009213693951 10307837643326524700000 1030783764332652470 [37,31,1361,419] (.udf 84 6)) (.udf 84 6))))))))))

private def cE4_104 : Cert :=
  (.rd 9007310923464703 2052035324076063340000 205203532407606334 [] (.rd 562956395855863 2052035324076063340000 205203532407606334 [] (.rd 4398113619967 2052035324076063340000 205203532407606334 [39464983] (.rd 2147483647 2052035324076063340000 205203532407606334 [19] (.rd 116916223 2052035324076063340000 205203532407606334 [11,1021] (.br 288234774198222847 (.rd 288234774198222847 7123438425422704580000 712343842542270458 [13,30161] (.rd 4503668346847231 7123438425422704580000 712343842542270458 [43,239,29,181,2688611,621413119] cE4_103)) (.bp 4503668346847231 576469548396445567 [] (.rd 576469548396445567 295152408778980130303 318622180759803973 [11,1409] (.udf 84 6)) (.rd 4503668346847231 2052035324076063340000 205203532407606334 [43,239,29,2688611] (.udf 84 6)))))))))

private def cE4_105 : Cert :=
  (.rd 144119586155921407 18592274148979079310000 1859227414897907931 [] (.rd 72059793061183231 18592274148979079310000 1859227414897907931 [] (.rd 9007474134745087 18592274148979079310000 1859227414897907931 [] (.rd 9007310923464703 18592274148979079310000 1859227414897907931 [] (.rd 4398113619967 18592274148979079310000 1859227414897907931 [] (.rd 2147483647 18592274148979079310000 1859227414897907931 [] (.bp 83426717723911 2733726686377115647 [] (.rd 2733726686377115647 58120341158811292270000 5812034115881129227 [43,73] (.udf 84 6)) (.rd 83426717723911 1399689420664820532991 1859227414897907931 [2521,17,2099359,13] (.udf 84 6)))))))))

private def cE4_106 : Cert :=
  (.rd 9007310923464703 10292950900332526610000 1029295090033252661 [] (.rd 4503668346847231 9444877080927364186111 1029295090033252661 [] (.rd 4398113619967 10292950900332526610000 1029295090033252661 [] (.rd 2147483647 10292950900332526610000 1029295090033252661 [] (.br 2305843009213693951 (.rd 2305843009213693951 18592274148979079310000 1859227414897907931 [37,31,1361,419] (.rd 2305420796748627967 18592274148979079310000 1859227414897907931 [] (.rd 288234774198222847 18592274148979079310000 1859227414897907931 [] cE4_105))) (.udf 84 6))))))

private def cE4_107 : Cert :=
  (.rd 288234774198222847 18592045366419433870000 1859204536641943387 [] (.rd 144119586155921407 18592045366419433870000 1859204536641943387 [] (.rd 72059793061183231 18592045366419433870000 1859204536641943387 [] (.rd 9007474134745087 18592045366419433870000 1859204536641943387 [] (.rd 9007310923464703 18592045366419433870000 1859204536641943387 [] (.rd 2147483647 18592045366419433870000 1859204536641943387 [] (.bp 83426717723911 2733726686377115647 [] (.rd 2733726686377115647 58118105513858159380000 5811810551385815938 [43,73] (.udf 84 6)) (.rd 83426717723911 1399689420664820532991 1859204536641943387 [2521,17,2099359,13] (.udf 84 6)))))))))

private def cE4_108 : Cert :=
  (.rd 72059793061183231 10292880780628670940000 1029288078062867094 [842981] (.rd 9007474134745087 10292880780628670940000 1029288078062867094 [17] (.rd 9007310923464703 10292880780628670940000 1029288078062867094 [] (.rd 4503668346847231 9444877080927364186111 1029288078062867094 [] (.rd 2147483647 10292880780628670940000 1029288078062867094 [] (.br 2305843009213693951 (.rd 2305843009213693951 18592045366419433870000 1859204536641943387 [37,31,1361,419] (.rd 2305455974677741663 18592045366419433870000 1859204536641943387 [] cE4_107)) (.udf 84 6)))))))

private def cE4_109 : Cert :=
  (.rd 2147483647 7115923476299209480000 711592347629920948 [257] (.rd 116916223 3984037212313175998471 711592347629920948 [] (.bp 16381 2305420796748627967 [] (.rd 2305420796748627967 10292950900332526610000 1029295090033252661 [29491339,680516063,11] (.rd 288234774198222847 10292950900332526610000 1029295090033252661 [] (.rd 144119586155921407 10292950900332526610000 1029295090033252661 [] (.rd 72059793061183231 10292950900332526610000 1029295090033252661 [842981] (.rd 9007474134745087 10292950900332526610000 1029295090033252661 [17] cE4_106))))) (.rd 16381 2305455974677741663 711592347629920948 [] (.bp 16381 2305455974677741663 [4398113619967] (.rd 2305455974677741663 10292880780628670940000 1029288078062867094 [11,19] (.rd 288234774198222847 10292880780628670940000 1029288078062867094 [] (.rd 144119586155921407 10292880780628670940000 1029288078062867094 [] cE4_108))) (.rd 16381 128529169488986246143 711592347629920948 [11,31,1021,1117,88873,19,73,701,211] (.br 2305843009213693951 (.rd 2305843009213693951 10292109514085930500000 1029210951408593050 [37,31,1361,419] (.udf 84 6)) (.udf 84 6))))))))

private def cE4_110 : Cert :=
  (.rd 4503668346847231 7115923476299209480000 711592347629920948 [43,239,29,181,2688611,621413119] (.rd 16381 2305420796748627967 711592347629920948 [233] (.rd 144119586155921407 7115923476299209480000 711592347629920948 [] (.rd 72059793061183231 7115923476299209480000 711592347629920948 [13] (.rd 9007474134745087 7115923476299209480000 711592347629920948 [] (.rd 9007310923464703 7115923476299209480000 711592347629920948 [211] (.rd 562956395855863 2361246292173164379583 711592347629920948 [] (.rd 4398113619967 7115923476299209480000 711592347629920948 [19031] cE4_109))))))))

private def cE4_111 : Cert :=
  (.rd 116916223 3243365561392984070000 324336556139298407 [] (.bp 4503668346847231 576469548396445567 [] (.rd 576469548396445567 295152408778980130303 741553679160684154 [11,1409] (.rd 558198955630837783 7415536791606841540000 741553679160684154 [] (.rd 144119586155921407 7415536791606841540000 741553679160684154 [] (.rd 72059793061183231 7415536791606841540000 741553679160684154 [] (.rd 9007474134745087 7415536791606841540000 741553679160684154 [] (.rd 9007310923464703 7415536791606841540000 741553679160684154 [211] (.rd 4398113619967 7415536791606841540000 741553679160684154 [] (.rd 2147483647 7415536791606841540000 741553679160684154 [257] (.rd 116916223 7415536791606841540000 741553679160684154 [24697,47] (.br 2305843009213693951 (.rd 2305843009213693951 10930883016324184040000 1093088301632418404 [37,31,1361,419] (.udf 84 6)) (.udf 84 6))))))))))) (.rd 4503668346847231 3243365561392984070000 324336556139298407 [43,239,29,181,2688611] (.udf 84 6))))

private def cE4_112 : Cert :=
  (.rd 558198955630837783 3243365561392984070000 324336556139298407 [216911,881,13] (.rd 144119586155921407 3243365561392984070000 324336556139298407 [] (.rd 72059793061183231 3243365561392984070000 324336556139298407 [13] (.rd 9007474134745087 3243365561392984070000 324336556139298407 [] (.rd 9007310923464703 3243365561392984070000 324336556139298407 [] (.rd 562956395855863 2361246292173164379583 324336556139298407 [] (.rd 4398113619967 3243365561392984070000 324336556139298407 [19031] (.rd 2147483647 3243365561392984070000 324336556139298407 [13] cE4_111))))))))

private def cE4_113 : Cert :=
  (.rd 9007474134745087 2051411240627940640000 205141124062794064 [19] (.rd 9007310923464703 2051411240627940640000 205141124062794064 [] (.rd 562956395855863 2051411240627940640000 205141124062794064 [] (.rd 4398113619967 2051411240627940640000 205141124062794064 [39464983] (.rd 2147483647 2051411240627940640000 205141124062794064 [19] (.rd 116916223 2051411240627940640000 205141124062794064 [11,1021] (.br 288234774198222847 (.rd 288234774198222847 7115923476299209480000 711592347629920948 [13,30161] cE4_110) (.bp 16381 558198955630837783 [4259499997183] cE4_112 (.rd 16381 2305420796748627967 205141124062794064 [233,19] (.bp 4503668346847231 576469548396445567 [] (.rd 576469548396445567 295152408778980130303 318471744677858355 [11,1409] (.udf 84 6)) (.rd 4503668346847231 2051411240627940640000 205141124062794064 [43,239,29,2688611] (.udf 84 6))))))))))))

private def cE4_114 : Cert :=
  (.rd 72059793061183231 1198468673896172300000 119846867389617230 [] (.rd 9007474134745087 1198468673896172300000 119846867389617230 [19] (.rd 9007310923464703 1198468673896172300000 119846867389617230 [] (.rd 562956395855863 1198468673896172300000 119846867389617230 [] (.rd 4398113619967 1198468673896172300000 119846867389617230 [39464983] (.rd 2147483647 1198468673896172300000 119846867389617230 [19] (.rd 116916223 1198468673896172300000 119846867389617230 [11,1021] (.bp 16381 558198955630837783 [4259499997183] (.rd 558198955630837783 1526133854658366830000 152613385465836683 [216911,881,13] (.udf 84 6)) (.rd 16381 2305420796748627967 119846867389617230 [233,19] (.udf 84 6))))))))))

private def cE4_115 : Cert :=
  (.rd 562956395855863 846498132726586610000 84649813272658661 [] (.rd 4398113619967 846498132726586610000 84649813272658661 [] (.rd 2147483647 846498132726586610000 84649813272658661 [] (.bp 16381 144088799796789247 [] (.dr 144119586155921407 (.rd 144088799796789247 2052035324076063340000 205203532407606334 [2237,19,727] (.rd 72059793061183231 2052035324076063340000 205203532407606334 [] (.rd 9007474134745087 2052035324076063340000 205203532407606334 [19] cE4_104)))) (.rd 16381 558198955630837783 84649813272658661 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 2051411240627940640000 205141124062794064 [1907,2157523,16693,151] (.rd 72059793061183231 2051411240627940640000 205141124062794064 [] cE4_113)) (.br 288234774198222847 (.rd 288234774198222847 1198468673896172300000 119846867389617230 [11,13] cE4_114) (.udf 84 6))))))))

private def cE4_116 : Cert :=
  (.rd 9007474134745087 1198681651873860350000 119868165187386035 [19] (.rd 9007310923464703 1198681651873860350000 119868165187386035 [] (.rd 562956395855863 1198681651873860350000 119868165187386035 [] (.rd 4398113619967 1198681651873860350000 119868165187386035 [39464983] (.rd 2147483647 1198681651873860350000 119868165187386035 [19] (.bp 4295032831 576469548262227967 [] (.rd 576469548262227967 1513362630907060780000 151336263090706078 [23,132313] (.udf 84 6)) (.rd 4295032831 4611826755915726847 119868165187386035 [13] (.udf 84 6))))))))

private def cE4_117 : Cert :=
  (.rd 9007310923464703 846604378257017980000 84660437825701798 [] (.rd 562956395855863 846604378257017980000 84660437825701798 [] (.rd 4398113619967 846604378257017980000 84660437825701798 [] (.rd 2147483647 846604378257017980000 84660437825701798 [] (.br 288234774198222847 (.rd 288234774198222847 1198681651873860350000 119868165187386035 [11,13] (.rd 144119586155921407 1198681651873860350000 119868165187386035 [151] (.rd 144088799796789247 1198681651873860350000 119868165187386035 [727] cE4_116))) (.udf 84 6))))))

private def cE4_118 : Cert :=
  (.rd 9007310923464703 533316985061568290000 53331698506156829 [] (.rd 562956395855863 533316985061568290000 53331698506156829 [] (.rd 4398113619967 533316985061568290000 53331698506156829 [] (.rd 2147483647 533316985061568290000 53331698506156829 [] (.br 144119586155921407 (.rd 144119586155921407 846604378257017980000 84660437825701798 [1907,2157523,16693] (.rd 144088799796789247 846604378257017980000 84660437825701798 [] (.rd 9007474134745087 846604378257017980000 84660437825701798 [] cE4_117))) (.udf 84 6))))))

private def cE4_119 : Cert :=
  (.rd 144119586155921407 846596788397828600000 84659678839782860 [1907,2157523,16693] (.rd 144090998383843327 846596788397828600000 84659678839782860 [] (.rd 9007474134745087 846596788397828600000 84659678839782860 [] (.rd 9007310923464703 846596788397828600000 84659678839782860 [] (.rd 562956395855863 846596788397828600000 84659678839782860 [] (.rd 4398113619967 846596788397828600000 84659678839782860 [] (.rd 2147483647 846596788397828600000 84659678839782860 [] (.rd 116916223 846596788397828600000 84659678839782860 [] (.br 288234774198222847 (.rd 288234774198222847 1198666436634298470000 119866643663429847 [11,13] (.udf 84 6)) (.udf 84 6))))))))))

private def cE4_120 : Cert :=
  (.rd 144090998383843327 533313973130905010000 53331397313090501 [193,13,241] (.rd 116916223 533313973130905010000 53331397313090501 [11,31] (.rd 9007474134745087 533313973130905010000 53331397313090501 [] (.rd 9007310923464703 533313973130905010000 53331397313090501 [] (.rd 562956395855863 533313973130905010000 53331397313090501 [] (.rd 4398113619967 533313973130905010000 53331397313090501 [] (.rd 2147483647 533313973130905010000 53331397313090501 [] (.br 144119586155921407 cE4_119 (.udf 84 6)))))))))

private def cE4_121 : Cert :=
  (.rd 16381 558198955630837783 38924531621252021 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 533274821081925180000 53327482108192518 [1907,2157523,16693] (.rd 9007474134745087 533274821081925180000 53327482108192518 [] (.rd 9007310923464703 533274821081925180000 53327482108192518 [] (.rd 562956395855863 533274821081925180000 53327482108192518 [] (.rd 4398113619967 533274821081925180000 53327482108192518 [] (.rd 2147483647 533274821081925180000 53327482108192518 [] (.br 288234774198222847 (.rd 288234774198222847 654336211841547630000 65433621184154763 [11,13] (.udf 84 6)) (.udf 84 6)))))))) (.udf 84 6)))

private def cE4_122 : Cert :=
  (.rd 562956395855863 389245316212520210000 38924531621252021 [1051,13] (.rd 4398113619967 389245316212520210000 38924531621252021 [132523] (.rd 2147483647 389245316212520210000 38924531621252021 [17] (.bp 4295032831 72059793061183231 [] (.rd 72059793061183231 846498132726586610000 84649813272658661 [23663,11,41,1637,151,23] (.rd 116916223 846498132726586610000 84649813272658661 [11,31] (.rd 9007474134745087 846498132726586610000 84649813272658661 [] (.rd 9007310923464703 846498132726586610000 84649813272658661 [] cE4_115)))) (.rd 4295032831 576469548262227967 38924531621252021 [47,67] (.bp 16381 144088799796789247 [] (.rd 144088799796789247 533316985061568290000 53331698506156829 [2237,19] (.rd 9007474134745087 533316985061568290000 53331698506156829 [] cE4_118)) (.rd 16381 144090998383843327 38924531621252021 [] (.bp 16381 144090998383843327 [4295032831] cE4_120 cE4_121))))))))

private def cE4_123 : Cert :=
  (.rd 4398113619967 73147723792390510000 7314772379239051 [] (.rd 2147483647 73147723792390510000 7314772379239051 [] (.rd 116916223 64276354081474216063 7314772379239051 [31] (.bp 4295032831 9007336691597311 [] (.dr 9007474134745087 (.rd 9007336691597311 389270984630428720000 38927098463042872 [269,19,347,13,3539] (.rd 116916223 389270984630428720000 38927098463042872 [31] (.rd 9007310923464703 389270984630428720000 38927098463042872 [13] cE4_102)))) (.rd 4295032831 72059793061183231 7314772379239051 [37] (.br 9007474134745087 (.rd 9007474134745087 389245316212520210000 38924531621252021 [17] (.rd 9007310923464703 389245316212520210000 38924531621252021 [13] cE4_122)) (.udf 84 6)))))))

private def cE4_124 : Cert :=
  (.rd 9007474134745087 846581614667887540000 84658161466788754 [] (.rd 9007336691597311 846581614667887540000 84658161466788754 [] (.rd 562956395855863 846581614667887540000 84658161466788754 [] (.rd 4398113619967 846581614667887540000 84658161466788754 [] (.rd 274881314803 846581614667887540000 84658161466788754 [] (.rd 2147483647 846581614667887540000 84658161466788754 [] (.br 288234774198222847 (.rd 288234774198222847 1198636018500210710000 119863601850021071 [11,13] (.udf 84 6)) (.udf 84 6))))))))

private def cE4_125 : Cert :=
  (.rd 9007336691597311 533307951586092840000 53330795158609284 [] (.rd 562956395855863 533307951586092840000 53330795158609284 [] (.rd 4398113619967 533307951586092840000 53330795158609284 [] (.rd 274881314803 533307951586092840000 53330795158609284 [] (.rd 2147483647 533307951586092840000 53330795158609284 [] (.br 144119586155921407 (.rd 144119586155921407 846581614667887540000 84658161466788754 [1907,2157523,16693] (.rd 144088799796789247 846581614667887540000 84658161466788754 [] cE4_124)) (.udf 84 6)))))))

private def cE4_126 : Cert :=
  (.rd 9007336691597311 389240504132758460000 38924050413275846 [3539] (.rd 562956395855863 389240504132758460000 38924050413275846 [1051,13] (.rd 4398113619967 389240504132758460000 38924050413275846 [132523] (.rd 274881314803 389240504132758460000 38924050413275846 [4157] (.rd 2147483647 389240504132758460000 38924050413275846 [17] (.bp 16381 144088799796789247 [] (.rd 144088799796789247 533307951586092840000 53330795158609284 [2237,19] (.rd 9007474134745087 533307951586092840000 53330795158609284 [] cE4_125)) (.rd 16381 558198955630837783 38924050413275846 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 533265789034752230000 53326578903475223 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))))))

private def cE4_127 : Cert :=
  (.rd 9007336691597311 73147553853797130000 7314755385379713 [269,19,347,13] (.rd 562956395855863 73147553853797130000 7314755385379713 [] (.rd 4398113619967 73147553853797130000 7314755385379713 [] (.rd 274881314803 73147553853797130000 7314755385379713 [] (.rd 2147483647 73147553853797130000 7314755385379713 [] (.rd 116916223 64276170200081498137 7314755385379713 [31] (.br 9007474134745087 (.rd 9007474134745087 389240504132758460000 38924050413275846 [17] cE4_126) (.udf 84 6))))))))

private def cE4_128 : Cert :=
  (.rd 4295032831 72059793061183231 4036643358097781 [37] (.br 9007474134745087 (.rd 562956395855863 73146647457952980000 7314664745795298 [] (.rd 4398113619967 73146647457952980000 7314664745795298 [] (.rd 274881314803 73146647457952980000 7314664745795298 [] (.rd 2147483647 73146647457952980000 7314664745795298 [] (.rd 116916223 64276170200081498137 7314664745795298 [31] (.bp 9007474134745087 18014948269490173 [] (.rd 18014948269490173 2305913378494742143 12314936021308678 [] (.udf 84 6)) (.rd 9007474134745087 73146647457952980000 7314664745795298 [17] (.udf 84 6)))))))) (.udf 84 6)))

private def cE4_129 : Cert :=
  (.rd 2147483647 40366433580977810000 4036643358097781 [] (.rd 116916223 40366433580977810000 4036643358097781 [47] (.bp 4295032831 4503737066323951 [] (.dr 4503805788946447 (.dr 9007474134745087 (.rd 4503737066323951 144119586122366431 38921484051745068 [] (.rd 274881314803 389214840517450680000 38921484051745068 [11,197,19,47,165559,4157] (.rd 562956395855863 389214840517450680000 38921484051745068 [1051,13] cE4_81))))) (.rd 4295032831 9007336691597311 4036643358097781 [] (.br 4503805788946447 (.dr 9007474134745087 (.rd 4503805788946447 389163522654979000000 38916352265497900 [17,109] (.rd 274881314803 389163522654979000000 38916352265497900 [11,197,19,47,165559,4157] cE4_100))) (.bp 274881314803 9007310923464703 [] (.rd 9007310923464703 73147723792390510000 7314772379239051 [13,29,277] (.rd 562956395855863 73147723792390510000 7314772379239051 [] cE4_123)) (.rd 274881314803 40366433580977810000 4036643358097781 [11,197,19,47,165559] (.bp 4295032831 9007336691597311 [] cE4_127 cE4_128))))))))

private def cE4_130 : Cert :=
  (.rd 4503805788946447 7079124557564512350000 707912455756451235 [17] (.rd 562956395855863 2361246292173164379583 707912455756451235 [] (.rd 4398113619967 7079124557564512350000 707912455756451235 [19031] (.rd 274881314803 7079124557564512350000 707912455756451235 [11,4485001] (.rd 2147483647 7079124557564512350000 707912455756451235 [257,11] (.br 2305843009213693951 (.rd 2305843009213693951 10215306189055789720000 1021530618905578972 [37,31,1361,419] (.udf 84 6)) (.udf 84 6)))))))

private def cE4_131 : Cert :=
  (.rd 4398113619967 2048341657752282660000 204834165775228266 [39464983] (.rd 274881314803 2048341657752282660000 204834165775228266 [] (.rd 2147483647 2048341657752282660000 204834165775228266 [19] (.br 288234774198222847 (.rd 288234774198222847 7079124557564512350000 707912455756451235 [13,30161] (.rd 144119586155921407 7079124557564512350000 707912455756451235 [] (.rd 144119586122366431 7079124557564512350000 707912455756451235 [13] (.rd 144088799796789247 7079124557564512350000 707912455756451235 [] cE4_130)))) (.udf 84 6)))))

private def cE4_132 : Cert :=
  (.rd 274881314803 845975004961226600000 84597500496122660 [] (.rd 2147483647 845975004961226600000 84597500496122660 [] (.br 144119586155921407 (.rd 144119586155921407 2048341657752282660000 204834165775228266 [1907,2157523,16693,151] (.rd 144119586122366431 2048341657752282660000 204834165775228266 [10993] (.rd 144088799796789247 2048341657752282660000 204834165775228266 [727] (.rd 4503805788946447 2048341657752282660000 204834165775228266 [] (.rd 562956395855863 2048341657752282660000 204834165775228266 [] cE4_131))))) (.udf 84 6))))

private def cE4_133 : Cert :=
  (.rd 274881314803 533067159027999520000 53306715902799952 [] (.rd 2147483647 533067159027999520000 53306715902799952 [] (.bp 4503737066323951 144119586122366431 [] (.rd 144119586122366431 845975004961226600000 84597500496122660 [577,13,142343273,311,227,66733] (.rd 144088799796789247 845975004961226600000 84597500496122660 [] (.rd 4503805788946447 845975004961226600000 84597500496122660 [6379517] (.rd 562956395855863 845975004961226600000 84597500496122660 [] (.rd 4398113619967 845975004961226600000 84597500496122660 [] cE4_132))))) (.rd 4503737066323951 9223653511831451647 53306715902799952 [3659] (.br 144119586155921407 (.rd 144119586155921407 845975004845608460000 84597500484560846 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6))))))

private def cE4_134 : Cert :=
  (.rd 562956395855863 533025034585878520000 53302503458587852 [] (.rd 4398113619967 533025034585878520000 53302503458587852 [] (.rd 274881314803 533025034585878520000 53302503458587852 [] (.rd 2147483647 533025034585878520000 53302503458587852 [] (.br 144119586155921407 (.rd 144119586155921407 845868917098764830000 84586891709876483 [1907,2157523,16693] (.rd 144119586122366431 845868917098764830000 84586891709876483 [] (.rd 4503805788946447 845868917098764830000 84586891709876483 [6379517] (.rd 562956395855863 845868917098764830000 84586891709876483 [] (.rd 4398113619967 845868917098764830000 84586891709876483 [] (.rd 274881314803 845868917098764830000 84586891709876483 [] (.rd 2147483647 845868917098764830000 84586891709876483 [] (.br 288234774198222847 (.rd 288234774198222847 1197207814499174010000 119720781449917401 [11,13] (.udf 84 6)) (.udf 84 6))))))))) (.udf 84 6))))))

private def cE4_135 : Cert :=
  (.rd 4398113619967 389112219105940340000 38911221910594034 [132523] (.rd 2147483647 389112219105940340000 38911221910594034 [17] (.rd 116916223 64276170200081498137 38911221910594034 [31] (.bp 16381 144088799796789247 [] (.rd 144088799796789247 533067159027999520000 53306715902799952 [2237,19] (.rd 4503805788946447 533067159027999520000 53306715902799952 [] (.rd 562956395855863 533067159027999520000 53306715902799952 [] (.rd 4398113619967 533067159027999520000 53306715902799952 [] cE4_133)))) (.rd 16381 558198955630837783 38911221910594034 [4373,149,29] (.bp 4503737066323951 144119586122366431 [] (.rd 144119586122366431 533025034585878520000 53302503458587852 [577,13,142343273,311,227,66733] (.rd 4503805788946447 533025034585878520000 53302503458587852 [] cE4_134)) (.rd 4503737066323951 9223653511831451647 38911221910594034 [3659] (.br 144119586155921407 (.rd 144119586155921407 533025034539979210000 53302503453997921 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))))))

private def cE4_136 : Cert :=
  (.rd 144088799796789247 7106288070780164370000 710628807078016437 [] (.rd 9007474134745087 7106288070780164370000 710628807078016437 [] (.rd 9007310923464703 7106288070780164370000 710628807078016437 [211] (.rd 562956395855863 2361246292173164379583 710628807078016437 [] (.rd 4398113619967 7106288070780164370000 710628807078016437 [19031] (.rd 2147483647 7106288070780164370000 710628807078016437 [257] (.rd 116916223 3984037212313175998471 710628807078016437 [] (.br 2305843009213693951 (.rd 2305843009213693951 10271965136424628750000 1027196513642462875 [37,31,1361,419] (.udf 84 6)) (.udf 84 6)))))))))

private def cE4_137 : Cert :=
  (.rd 562956395855863 2050609688714225320000 205060968871422532 [] (.rd 4398113619967 2050609688714225320000 205060968871422532 [39464983] (.rd 2147483647 2050609688714225320000 205060968871422532 [19] (.rd 116916223 2050609688714225320000 205060968871422532 [11,1021] (.br 288234774198222847 (.rd 288234774198222847 7106288070780164370000 710628807078016437 [13,30161] (.rd 144119586155921407 7106288070780164370000 710628807078016437 [] (.rd 144119586122366431 7106288070780164370000 710628807078016437 [13] cE4_136))) (.udf 84 6))))))

private def cE4_138 : Cert :=
  (.rd 2147483647 846361618509009220000 84636161850900922 [] (.rd 116916223 846361618509009220000 84636161850900922 [] (.br 144119586155921407 (.rd 144119586155921407 2050609688714225320000 205060968871422532 [1907,2157523,16693,151] (.rd 144119586122366431 2050609688714225320000 205060968871422532 [10993] (.rd 144088799796789247 2050609688714225320000 205060968871422532 [727] (.rd 9007474134745087 2050609688714225320000 205060968871422532 [19] (.rd 9007310923464703 2050609688714225320000 205060968871422532 [] cE4_137))))) (.udf 84 6))))

private def cE4_139 : Cert :=
  (.rd 116916223 533220639262926830000 53322063926292683 [11] (.bp 4503737066323951 144119586122366431 [] (.rd 144119586122366431 846361618509009220000 84636161850900922 [577,13,142343273,311,227,66733] (.rd 144088799796789247 846361618509009220000 84636161850900922 [] (.rd 9007474134745087 846361618509009220000 84636161850900922 [] (.rd 9007310923464703 846361618509009220000 84636161850900922 [] (.rd 562956395855863 846361618509009220000 84636161850900922 [] (.rd 4398113619967 846361618509009220000 84636161850900922 [] cE4_138)))))) (.rd 4503737066323951 9223653511831451647 53322063926292683 [3659] (.br 144119586155921407 (.rd 144119586155921407 846361618393285380000 84636161839328538 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))

private def cE4_140 : Cert :=
  (.rd 4398113619967 533178490561406980000 53317849056140698 [] (.rd 2147483647 533178490561406980000 53317849056140698 [] (.rd 116916223 533178490561406980000 53317849056140698 [11] (.br 144119586155921407 (.rd 144119586155921407 846255433665424870000 84625543366542487 [1907,2157523,16693] (.rd 144119586122366431 846255433665424870000 84625543366542487 [] (.rd 9007474134745087 846255433665424870000 84625543366542487 [] (.rd 9007310923464703 846255433665424870000 84625543366542487 [] (.rd 562956395855863 846255433665424870000 84625543366542487 [] (.rd 4398113619967 846255433665424870000 84625543366542487 [] (.rd 2147483647 846255433665424870000 84625543366542487 [] (.rd 116916223 846255433665424870000 84625543366542487 [] (.br 288234774198222847 (.rd 288234774198222847 1197982246876698970000 119798224687669897 [11,13] (.udf 84 6)) (.udf 84 6)))))))))) (.udf 84 6)))))

private def cE4_141 : Cert :=
  (.rd 116916223 389193991096896740000 38919399109689674 [31] (.bp 16381 144088799796789247 [] (.rd 144088799796789247 533220639262926830000 53322063926292683 [2237,19] (.rd 9007474134745087 533220639262926830000 53322063926292683 [] (.rd 9007310923464703 533220639262926830000 53322063926292683 [] (.rd 562956395855863 533220639262926830000 53322063926292683 [] (.rd 4398113619967 533220639262926830000 53322063926292683 [] (.rd 2147483647 533220639262926830000 53322063926292683 [] cE4_139)))))) (.rd 16381 558198955630837783 38919399109689674 [4373,149,29] (.bp 4503737066323951 144119586122366431 [] (.rd 144119586122366431 533178490561406980000 53317849056140698 [577,13,142343273,311,227,66733] (.rd 9007474134745087 533178490561406980000 53317849056140698 [] (.rd 9007310923464703 533178490561406980000 53317849056140698 [] (.rd 562956395855863 533178490561406980000 53317849056140698 [] cE4_140)))) (.rd 4503737066323951 9223653511831451647 38919399109689674 [3659] (.br 144119586155921407 (.rd 144119586155921407 533178490515481240000 53317849051548124 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))))

private def cE4_142 : Cert :=
  (.rd 2147483647 73145911070060920000 7314591107006092 [] (.rd 116916223 73145911070060920000 7314591107006092 [31] (.br 9007474134745087 (.rd 9007474134745087 389193991096896740000 38919399109689674 [17] (.rd 9007310923464703 389193991096896740000 38919399109689674 [13] (.rd 562956395855863 389193991096896740000 38919399109689674 [1051,13] (.rd 4398113619967 389193991096896740000 38919399109689674 [132523] (.rd 2147483647 389193991096896740000 38919399109689674 [17] cE4_141))))) (.udf 84 6))))

private def cE4_143 : Cert :=
  (.rd 4398113619967 73144834788969060000 7314483478896906 [] (.rd 274881314803 73144834788969060000 7314483478896906 [] (.rd 2147483647 73144834788969060000 7314483478896906 [] (.rd 116916223 64276170200081498137 7314483478896906 [31] (.bp 9007474134745087 18014948269490173 [] (.rd 18014948269490173 2305913378494742143 12314422230163940 [] (.udf 84 6)) (.rd 9007474134745087 73144834788969060000 7314483478896906 [17] (.udf 84 6)))))))

private def cE4_144 : Cert :=
  (.rd 4398113619967 40365881535017000000 4036588153501700 [] (.rd 2147483647 40365881535017000000 4036588153501700 [] (.rd 116916223 40365881535017000000 4036588153501700 [47] (.br 4503805788946447 (.dr 9007474134745087 (.rd 4503805788946447 389112219105940340000 38911221910594034 [17,109] (.rd 274881314803 389112219105940340000 38911221910594034 [11,197,19,47,165559,4157] (.rd 562956395855863 389112219105940340000 38911221910594034 [1051,13] cE4_135)))) (.bp 274881314803 9007310923464703 [] (.rd 9007310923464703 73145911070060920000 7314591107006092 [13,29,277] (.rd 562956395855863 73145911070060920000 7314591107006092 [] (.rd 4398113619967 73145911070060920000 7314591107006092 [] cE4_142))) (.rd 274881314803 40365881535017000000 4036588153501700 [11,197,19,47,165559] (.br 9007474134745087 (.rd 562956395855863 73144834788969060000 7314483478896906 [] cE4_143) (.udf 84 6))))))))

private def cE4_145 : Cert :=
  (.rd 9007310923464703 533172479416372230000 53317247941637223 [] (.rd 4503805788946447 533172479416372230000 53317247941637223 [] (.rd 562956395855863 533172479416372230000 53317247941637223 [] (.rd 4398113619967 533172479416372230000 53317247941637223 [] (.rd 2147483647 533172479416372230000 53317247941637223 [] (.rd 116916223 533172479416372230000 53317247941637223 [11] (.br 144119586155921407 (.rd 144119586155921407 846240290661658730000 84624029066165873 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6))))))))

private def cE4_146 : Cert :=
  (.rd 9007310923464703 389168333614477350000 38916833361447735 [13] (.rd 4503805788946447 389168333614477350000 38916833361447735 [] (.rd 562956395855863 389168333614477350000 38916833361447735 [1051,13] (.rd 4398113619967 389168333614477350000 38916833361447735 [132523] (.rd 2147483647 389168333614477350000 38916833361447735 [17] (.bp 16381 144088799796789247 [] (.rd 144088799796789247 533172479416372230000 53317247941637223 [2237,19] (.rd 9007336691597311 533172479416372230000 53317247941637223 [] cE4_145)) (.rd 16381 558198955630837783 38916833361447735 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 533130338281930260000 53313033828193026 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))))))

private def cE4_147 : Cert :=
  (.rd 116916223 2049186012523571090000 204918601252357109 [11,1021] (.br 288234774198222847 (.rd 288234774198222847 7089219856433610460000 708921985643361046 [13,30161] (.rd 144088799796789247 7089219856433610460000 708921985643361046 [] (.rd 72059793061183231 7089219856433610460000 708921985643361046 [13] (.rd 9007474134745087 7089219856433610460000 708921985643361046 [] (.rd 9007310923464703 7089219856433610460000 708921985643361046 [211] (.rd 4503805788946447 7089219856433610460000 708921985643361046 [17] (.rd 562956395855863 2361246292173164379583 708921985643361046 [] (.rd 4398113619967 7089219856433610460000 708921985643361046 [19031] (.rd 2147483647 7089219856433610460000 708921985643361046 [257] (.rd 116916223 3984037212313175998471 708921985643361046 [] (.br 2305843009213693951 (.rd 2305843009213693951 10236340937004638390000 1023634093700463839 [37,31,1361,419] (.udf 84 6)) (.udf 84 6)))))))))))) (.udf 84 6)))

private def cE4_148 : Cert :=
  (.rd 144088799796789247 2049186012523571090000 204918601252357109 [2237,19,727] (.rd 72059793061183231 2049186012523571090000 204918601252357109 [] (.rd 9007474134745087 2049186012523571090000 204918601252357109 [19] (.rd 9007310923464703 2049186012523571090000 204918601252357109 [] (.rd 4503805788946447 2049186012523571090000 204918601252357109 [] (.rd 562956395855863 2049186012523571090000 204918601252357109 [] (.rd 4398113619967 2049186012523571090000 204918601252357109 [39464983] (.rd 2147483647 2049186012523571090000 204918601252357109 [19] cE4_147))))))))

private def cE4_149 : Cert :=
  (.rd 4503805788946447 18360960302837790220000 1836096030283779022 [] (.rd 4398113619967 18360960302837790220000 1836096030283779022 [] (.rd 2147483647 18360960302837790220000 1836096030283779022 [] (.bp 83426717723911 2733726686377115647 [] (.rd 2733726686377115647 55918151665888851390000 5591815166588885139 [43,73] (.udf 84 6)) (.rd 83426717723911 1399689420664820532991 1836096030283779022 [2521,17,2099359,13] (.udf 84 6))))))

private def cE4_150 : Cert :=
  (.br 2305843009213693951 (.rd 2305843009213693951 18360960302837790220000 1836096030283779022 [37,31,1361,419] (.rd 2305420796748627967 18360960302837790220000 1836096030283779022 [] (.rd 288234774198222847 18360960302837790220000 1836096030283779022 [] (.rd 144119586155921407 18360960302837790220000 1836096030283779022 [] (.rd 72059793061183231 18360960302837790220000 1836096030283779022 [] (.rd 9007474134745087 18360960302837790220000 1836096030283779022 [] (.rd 9007310923464703 18360960302837790220000 1836096030283779022 [] cE4_149))))))) (.udf 84 6))

private def cE4_151 : Cert :=
  (.rd 288234774198222847 10221659844101744170000 1022165984410174417 [] (.rd 144119586155921407 10221659844101744170000 1022165984410174417 [] (.rd 72059793061183231 10221659844101744170000 1022165984410174417 [842981] (.rd 9007474134745087 10221659844101744170000 1022165984410174417 [17] (.rd 9007310923464703 10221659844101744170000 1022165984410174417 [] (.rd 4503805788946447 10221659844101744170000 1022165984410174417 [17] (.rd 4398113619967 10221659844101744170000 1022165984410174417 [] (.rd 2147483647 10221659844101744170000 1022165984410174417 [] cE4_150))))))))

private def cE4_152 : Cert :=
  (.rd 9007310923464703 18360737177579981260000 1836073717757998126 [] (.rd 4503805788946447 18360737177579981260000 1836073717757998126 [] (.rd 2147483647 18360737177579981260000 1836073717757998126 [] (.bp 83426717723911 2733726686377115647 [] (.rd 2733726686377115647 55916082226208615060000 5591608222620861506 [43,73] (.udf 84 6)) (.rd 83426717723911 1399689420664820532991 1836073717757998126 [2521,17,2099359,13] (.udf 84 6))))))

private def cE4_153 : Cert :=
  (.rd 2147483647 10221590692357278240000 1022159069235727824 [] (.br 2305843009213693951 (.rd 2305843009213693951 18360737177579981260000 1836073717757998126 [37,31,1361,419] (.rd 2305455974677741663 18360737177579981260000 1836073717757998126 [] (.rd 288234774198222847 18360737177579981260000 1836073717757998126 [] (.rd 144119586155921407 18360737177579981260000 1836073717757998126 [] (.rd 72059793061183231 18360737177579981260000 1836073717757998126 [] (.rd 9007474134745087 18360737177579981260000 1836073717757998126 [] cE4_152)))))) (.udf 84 6)))

private def cE4_154 : Cert :=
  (.bp 16381 2305455974677741663 [4398113619967] (.rd 2305455974677741663 10221590692357278240000 1022159069235727824 [11,19] (.rd 288234774198222847 10221590692357278240000 1022159069235727824 [] (.rd 144119586155921407 10221590692357278240000 1022159069235727824 [] (.rd 72059793061183231 10221590692357278240000 1022159069235727824 [842981] (.rd 9007474134745087 10221590692357278240000 1022159069235727824 [17] (.rd 9007310923464703 10221590692357278240000 1022159069235727824 [] (.rd 4503805788946447 10221590692357278240000 1022159069235727824 [17] cE4_153))))))) (.rd 16381 128529169488986246143 708177689468886502 [11,31,1021,1117,88873,19,73,701,211] (.br 2305843009213693951 (.rd 2305843009213693951 10220830072244205190000 1022083007224420519 [37,31,1361,419] (.udf 84 6)) (.udf 84 6))))

private def cE4_155 : Cert :=
  (.rd 9007310923464703 7081776894688865020000 708177689468886502 [211] (.rd 4503805788946447 7081776894688865020000 708177689468886502 [17] (.rd 562956395855863 2361246292173164379583 708177689468886502 [] (.rd 4398113619967 7081776894688865020000 708177689468886502 [19031] (.rd 2147483647 7081776894688865020000 708177689468886502 [257] (.rd 116916223 3984037212313175998471 708177689468886502 [] (.bp 16381 2305420796748627967 [] (.rd 2305420796748627967 10221659844101744170000 1022165984410174417 [29491339,680516063,11] cE4_151) (.rd 16381 2305455974677741663 708177689468886502 [] cE4_154))))))))

private def cE4_156 : Cert :=
  (.rd 2147483647 2048563660725930540000 204856366072593054 [19] (.rd 116916223 2048563660725930540000 204856366072593054 [11,1021] (.br 288234774198222847 (.rd 288234774198222847 7081776894688865020000 708177689468886502 [13,30161] (.rd 16381 2305420796748627967 708177689468886502 [233] (.rd 144119586155921407 7081776894688865020000 708177689468886502 [] (.rd 72059793061183231 7081776894688865020000 708177689468886502 [13] (.rd 9007474134745087 7081776894688865020000 708177689468886502 [] cE4_155))))) (.bp 16381 558198955630837783 [4259499997183] (.rd 558198955630837783 3236253227753077400000 323625322775307740 [216911,881,13] (.udf 84 6)) (.rd 16381 2305420796748627967 204856366072593054 [233,19] (.udf 84 6))))))

private def cE4_157 : Cert :=
  (.br 144119586155921407 (.rd 144119586155921407 2048563660725930540000 204856366072593054 [1907,2157523,16693,151] (.rd 72059793061183231 2048563660725930540000 204856366072593054 [] (.rd 9007474134745087 2048563660725930540000 204856366072593054 [19] (.rd 9007310923464703 2048563660725930540000 204856366072593054 [] (.rd 4503805788946447 2048563660725930540000 204856366072593054 [] (.rd 562956395855863 2048563660725930540000 204856366072593054 [] (.rd 4398113619967 2048563660725930540000 204856366072593054 [39464983] cE4_156))))))) (.br 288234774198222847 (.rd 288234774198222847 1197496207603057680000 119749620760305768 [11,13] (.udf 84 6)) (.udf 84 6)))

private def cE4_158 : Cert :=
  (.rd 9007474134745087 846012870263777730000 84601287026377773 [] (.rd 9007310923464703 846012870263777730000 84601287026377773 [] (.rd 4503805788946447 846012870263777730000 84601287026377773 [6379517] (.rd 562956395855863 846012870263777730000 84601287026377773 [] (.rd 4398113619967 846012870263777730000 84601287026377773 [] (.rd 2147483647 846012870263777730000 84601287026377773 [] (.bp 16381 144088799796789247 [] (.dr 144119586155921407 cE4_148) (.rd 16381 558198955630837783 84601287026377773 [4373,149,29] cE4_157))))))))

private def cE4_159 : Cert :=
  (.rd 144119586155921407 846118994009128140000 84611899400912814 [1907,2157523,16693] (.rd 144088799796789247 846118994009128140000 84611899400912814 [] (.rd 9007474134745087 846118994009128140000 84611899400912814 [] (.rd 9007310923464703 846118994009128140000 84611899400912814 [] (.rd 4503805788946447 846118994009128140000 84611899400912814 [6379517] (.rd 562956395855863 846118994009128140000 84611899400912814 [] (.rd 4398113619967 846118994009128140000 84611899400912814 [] (.rd 2147483647 846118994009128140000 84611899400912814 [] (.br 288234774198222847 (.rd 288234774198222847 1197708840059409250000 119770884005940925 [11,13] (.udf 84 6)) (.udf 84 6))))))))))

private def cE4_160 : Cert :=
  (.rd 144088799796789247 533124326799164630000 53312432679916463 [2237,19] (.rd 9007474134745087 533124326799164630000 53312432679916463 [] (.rd 9007310923464703 533124326799164630000 53312432679916463 [] (.rd 4503805788946447 533124326799164630000 53312432679916463 [] (.rd 562956395855863 533124326799164630000 53312432679916463 [] (.rd 4398113619967 533124326799164630000 53312432679916463 [] (.rd 2147483647 533124326799164630000 53312432679916463 [] (.br 144119586155921407 cE4_159 (.udf 84 6)))))))))

private def cE4_161 : Cert :=
  (.rd 16381 144090998383843327 38914267873189535 [] (.bp 16381 144090998383843327 [4295032831] (.rd 144090998383843327 533121317044193840000 53312131704419384 [193,13,241] (.rd 116916223 533121317044193840000 53312131704419384 [11,31] (.rd 9007474134745087 533121317044193840000 53312131704419384 [] (.rd 9007310923464703 533121317044193840000 53312131704419384 [] (.rd 4503805788946447 533121317044193840000 53312131704419384 [] (.rd 562956395855863 533121317044193840000 53312131704419384 [] (.rd 4398113619967 533121317044193840000 53312131704419384 [] (.rd 2147483647 533121317044193840000 53312131704419384 [] (.br 144119586155921407 (.rd 144119586155921407 846111412850402910000 84611141285040291 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))))))) (.rd 16381 558198955630837783 38914267873189535 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 533082193275896090000 53308219327589609 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))

private def cE4_162 : Cert :=
  (.rd 9007310923464703 389142678731895350000 38914267873189535 [13] (.rd 4503805788946447 389142678731895350000 38914267873189535 [] (.rd 562956395855863 389142678731895350000 38914267873189535 [1051,13] (.rd 4398113619967 389142678731895350000 38914267873189535 [132523] (.rd 2147483647 389142678731895350000 38914267873189535 [17] (.bp 4295032831 72059793061183231 [] (.rd 72059793061183231 846012870263777730000 84601287026377773 [23663,11,41,1637,151,23] (.rd 116916223 846012870263777730000 84601287026377773 [11,31] cE4_158)) (.rd 4295032831 576469548262227967 38914267873189535 [47,67] (.bp 16381 144088799796789247 [] cE4_160 cE4_161))))))))

private def cE4_163 : Cert :=
  (.rd 562956395855863 73144098409915770000 7314409840991577 [] (.rd 4398113619967 73144098409915770000 7314409840991577 [] (.rd 2147483647 73144098409915770000 7314409840991577 [] (.rd 116916223 64276354081474216063 7314409840991577 [31] (.bp 4295032831 9007336691597311 [] (.dr 9007474134745087 (.rd 9007336691597311 389168333614477350000 38916833361447735 [269,19,347,13,3539] (.rd 116916223 389168333614477350000 38916833361447735 [31] cE4_146))) (.rd 4295032831 72059793061183231 7314409840991577 [37] (.br 9007474134745087 (.rd 9007474134745087 389142678731895350000 38914267873189535 [17] cE4_162) (.udf 84 6))))))))

private def cE4_164 : Cert :=
  (.rd 144088799796789247 533115299849056480000 53311529984905648 [2237,19] (.rd 9007474134745087 533115299849056480000 53311529984905648 [] (.rd 9007336691597311 533115299849056480000 53311529984905648 [] (.rd 4503805788946447 533115299849056480000 53311529984905648 [] (.rd 562956395855863 533115299849056480000 53311529984905648 [] (.rd 4398113619967 533115299849056480000 53311529984905648 [] (.rd 274881314803 533115299849056480000 53311529984905648 [] (.rd 2147483647 533115299849056480000 53311529984905648 [] (.br 144119586155921407 (.rd 144119586155921407 846096256514291810000 84609625651429181 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6))))))))))

private def cE4_165 : Cert :=
  (.rd 9007474134745087 389137869189513260000 38913786918951326 [17] (.rd 9007336691597311 389137869189513260000 38913786918951326 [3539] (.rd 4503805788946447 389137869189513260000 38913786918951326 [] (.rd 562956395855863 389137869189513260000 38913786918951326 [1051,13] (.rd 4398113619967 389137869189513260000 38913786918951326 [132523] (.rd 274881314803 389137869189513260000 38913786918951326 [4157] (.rd 2147483647 389137869189513260000 38913786918951326 [17] (.bp 16381 144088799796789247 [] cE4_164 (.rd 16381 558198955630837783 38913786918951326 [4373,149,29] (.br 144119586155921407 (.rd 144119586155921407 533073167752543180000 53307316775254318 [1907,2157523,16693] (.udf 84 6)) (.udf 84 6)))))))))))

private def cE4_166 : Cert :=
  (.rd 9007336691597311 73143928488167110000 7314392848816711 [269,19,347,13] (.rd 4503805788946447 73143928488167110000 7314392848816711 [] (.rd 562956395855863 73143928488167110000 7314392848816711 [] (.rd 4398113619967 73143928488167110000 7314392848816711 [] (.rd 274881314803 73143928488167110000 7314392848816711 [] (.rd 2147483647 73143928488167110000 7314392848816711 [] (.rd 116916223 64276170200081498137 7314392848816711 [31] (.br 9007474134745087 cE4_165 (.udf 84 6)))))))))

private def cE4_167 : Cert :=
  (.rd 4295032831 72059793061183231 4036532949573219 [37] (.br 9007474134745087 (.rd 4503805788946447 73143022182166420000 7314302218216642 [] (.rd 562956395855863 73143022182166420000 7314302218216642 [] (.rd 4398113619967 73143022182166420000 7314302218216642 [] (.rd 274881314803 73143022182166420000 7314302218216642 [] (.rd 2147483647 73143022182166420000 7314302218216642 [] (.rd 116916223 64276170200081498137 7314302218216642 [31] (.bp 9007474134745087 18014948269490173 [] (.rd 18014948269490173 2305913378494742143 12313908474050300 [] (.udf 84 6)) (.rd 9007474134745087 73143022182166420000 7314302218216642 [17] (.udf 84 6))))))))) (.udf 84 6)))

private def cE4_168 : Cert :=
  (.rd 4503805788946447 40365329495732190000 4036532949573219 [17,109] (.rd 562956395855863 40365329495732190000 4036532949573219 [] (.rd 4398113619967 40365329495732190000 4036532949573219 [] (.rd 2147483647 40365329495732190000 4036532949573219 [] (.rd 116916223 40365329495732190000 4036532949573219 [47] (.bp 274881314803 9007310923464703 [] (.rd 9007310923464703 73144098409915770000 7314409840991577 [13,29,277] (.rd 4503805788946447 73144098409915770000 7314409840991577 [] cE4_163)) (.rd 274881314803 40365329495732190000 4036532949573219 [11,197,19,47,165559] (.bp 4295032831 9007336691597311 [] cE4_166 cE4_167))))))))

private def cE4_169 : Cert :=
  (.rd 562956395855863 73146817419995210000 7314681741999521 [] (.rd 4398113619967 73146817419995210000 7314681741999521 [] (.rd 2147483647 73146817419995210000 7314681741999521 [] (.rd 116916223 73146817419995210000 7314681741999521 [31] (.bp 9007474134745087 18014948269490173 [] (.rd 18014948269490173 2305913378494742143 12314984197015905 [] (.udf 84 6)) (.rd 9007474134745087 73146817419995210000 7314681741999521 [17] (.udf 84 6)))))))

private def cE4_170 : Cert :=
  (.rd 9007310923464703 40366485342066040000 4036648534206604 [] (.rd 562956395855863 40366485342066040000 4036648534206604 [] (.rd 4398113619967 40366485342066040000 4036648534206604 [] (.rd 2147483647 40366485342066040000 4036648534206604 [] (.rd 116916223 40366485342066040000 4036648534206604 [47] (.br 9007474134745087 (.rd 9007336691597311 73146817419995210000 7314681741999521 [] (.rd 9007310923464703 73146817419995210000 7314681741999521 [] cE4_169)) (.udf 84 6)))))))

private def cE4_171 : Cert :=
  (.bp 274881314803 9007310923464703 [] (.rd 9007310923464703 27874496807397890000 2787449680739789 [13,29,277] (.rd 562956395855863 27874496807397890000 2787449680739789 [] (.rd 4398113619967 27874496807397890000 2787449680739789 [] (.rd 2147483647 27874496807397890000 2787449680739789 [] (.rd 116916223 27874496807397890000 2787449680739789 [] (.bp 4295032831 9007336691597311 [] (.rd 9007336691597311 40366485342066040000 4036648534206604 [269,19,347,13] cE4_170) (.rd 4295032831 72059793061183231 2787449680739789 [37] (.udf 84 6)))))))) (.rd 274881314803 21286931376110870000 2128693137611087 [11,19,47,165559] (.bp 4295032831 9007336691597311 [] (.rd 9007336691597311 27874472129674980000 2787447212967498 [269,19,347,13] (.udf 84 6)) (.rd 4295032831 72059793061183231 2128693137611087 [37] (.udf 84 6)))))

private def cE4_172 : Cert :=
  (.rd 4398113619967 21286931376110870000 2128693137611087 [1291,631] (.rd 4259499997183 17865910484184465343 2128693137611087 [] (.rd 2147483647 21286931376110870000 2128693137611087 [146423,37] (.rd 116916223 21286931376110870000 2128693137611087 [13,71] (.br 4503668346847231 (.rd 4503668346847231 576469548396445567 4036643358097781 [137,347] (.rd 562956395855863 40366433580977810000 4036643358097781 [] (.rd 4398113619967 40366433580977810000 4036643358097781 [] cE4_129))) (.bp 4295032831 4503737066323951 [] (.rd 4503737066323951 144119586122366431 4036588153501700 [358703] (.rd 562956395855863 40365881535017000000 4036588153501700 [] cE4_144)) (.rd 4295032831 9007336691597311 2128693137611087 [] (.br 4503805788946447 cE4_168 cE4_171))))))))

private def cE4_173 : Cert :=
  (.rd 83426717723911 2733726686377115647 445214505726944 [1762517,419,10103,17] (.rd 16381 144088799796789247 445214505726944 [5416303,8338021,19,23,13,11,39799,1107269,89,644383,47,23933983,5689,71] (.rd 4398113619967 4452145057269440000 445214505726944 [] (.rd 4259499997183 4452145057269440000 445214505726944 [4206611] (.rd 2147483647 4452145057269440000 445214505726944 [17] (.rd 116916223 4452145057269440000 445214505726944 [17,140663] (.bp 70369549481983 562956395855863 [] (.rd 562956395855863 21286931376110870000 2128693137611087 [181,3119,491] cE4_172) (.rd 70369549481983 4452145057269440000 445214505726944 [83,19,530543131] (.udf 84 6)))))))))

private def cE4_174 : Cert :=
  (.rd 70369549481983 562956395855863 70260856036562 [] (.rd 4398113619967 702608560365620000 70260856036562 [149] (.rd 4259499997183 702608560365620000 70260856036562 [] (.rd 17180131327 702608560365620000 70260856036562 [197] (.rd 2147483647 702608560365620000 70260856036562 [13] (.rd 116916223 702608560365620000 70260856036562 [] (.br 70369817919487 (.dr 4503668346847231 cE4_75) (.bp 607 83426717723911 [17180131327] cE4_173 (.rd 607 85296679228386267 70260856036562 [29,19,1901,73,37,13,67,17,3456227,887,137,113,601,2237,949973,11,181,5764721,13751,47,23,6733,43,15649,30539,1423,8849,7302187] (.udf 84 6))))))))))

private def cE4_175 : Cert :=
  (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 2733726686377115647 445203760882702 [1762517,419,10103,17] (.rd 16381 144088799796789247 445203760882702 [5416303,8338021,19,23,13,11,39799,1107269,89,43,644383,47,23933983,5689,71] (.udf 84 6))) (.rd 607 166852798967047 70260588429720 [949973,47,30539] (.bp 607 166852798967047 [34360131583] (.rd 166852798967047 85428633071128063 121367714553339 [13] (.rd 70369817919487 1213677145533390000 121367714553339 [] (.rd 4398113619967 1213677145533390000 121367714553339 [] (.rd 4259499997183 1213677145533390000 121367714553339 [4206611] (.rd 17180131327 1213677145533390000 121367714553339 [] (.rd 2147483647 1213677145533390000 121367714553339 [17] (.rd 116916223 1213677145533390000 121367714553339 [11] (.bp 16381 281427731283967 [] (.rd 281427731283967 2133964575009980000 213396457500998 [6551,13] (.udf 84 6)) (.rd 16381 144088799796789247 121367714553339 [5416303,8338021,19,23,13,11,39799,1107269,89,29,644383,47,23933983,5689,71] (.udf 84 6)))))))))) (.rd 607 85296354353680079 70260588429720 [29,19,1901,73,37,13,67,17,3456227,887,137,743,53,167,113,601,2237,11,181,5764721,13751,23,6733,43,15649,1423,8849,7302187] (.udf 84 6)))))

private def cE4_176 : Cert :=
  (.rd 34360131583 18014604667387903 35157580377306 [11] (.br 70369817919487 (.rd 70369817919487 702605884297200000 70260588429720 [41,13,17] (.rd 4398113619967 702605884297200000 70260588429720 [149] (.rd 4259499997183 702605884297200000 70260588429720 [] (.rd 17180131327 702605884297200000 70260588429720 [197] (.rd 2147483647 702605884297200000 70260588429720 [13] (.rd 116916223 702605884297200000 70260588429720 [] cE4_175)))))) (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 607651533718460000 60765153371846 [2053,1762517,419,10103] (.udf 84 6)) (.rd 607 166852798967047 35157580377306 [949973,47,30539] (.udf 84 6)))))

private def cE4_177 : Cert :=
  (.br 4398113619967 (.rd 4398113619967 351575803773060000 35157580377306 [2167447,127] (.rd 16381 281427731283967 35157580377306 [559201,109,17911,314339,53] (.rd 4259499997183 351575803773060000 35157580377306 [14249] (.rd 17180131327 351575803773060000 35157580377306 [11] (.rd 2147483647 351575803773060000 35157580377306 [31] (.rd 116916223 351575803773060000 35157580377306 [227] (.bp 34360131583 70369549481983 [] cE4_174 cE4_176))))))) (.udf 84 6))

private def cE4_178 : Cert :=
  (.rd 4295032831 4503737066323951 2038391416898 [] (.rd 2147483647 20383914168980000 2038391416898 [] (.rd 116916223 20383914168980000 2038391416898 [17] (.bp 2079833983 4259499997183 [] (.rd 4259499997183 39090967058550000 3909096705855 [67,13] (.rd 17180131327 39090967058550000 3909096705855 [13] (.rd 2147483647 39090967058550000 3909096705855 [257] (.rd 116916223 39090967058550000 3909096705855 [] cE4_177)))) (.rd 2079833983 8723589103607743 2038391416898 [193,13] (.br 4398113619967 (.rd 4398113619967 37992086703370000 3799208670337 [2167447,127] (.udf 84 6)) (.udf 84 6)))))))

private def cE4_179 : Cert :=
  (.rd 16381 15321637191703 242217748509 [11,31] (.rd 17180131327 2422177485090000 242217748509 [] (.rd 4295032831 2422177485090000 242217748509 [13,19,53] (.rd 2147483647 2422177485090000 242217748509 [17] (.rd 116916223 2422177485090000 242217748509 [12041,11] (.bp 1048573 274881314803 [] (.rd 274881314803 9007310923464703 2038391416898 [11,7331] (.rd 17180131327 20383914168980000 2038391416898 [421] cE4_178)) (.rd 1048573 4398101036863 242217748509 [13] (.udf 84 4))))))))

private def cE4_180 : Cert :=
  (.rd 2079833983 8723589103607743 27538665192982 [193,13] (.rd 17180131327 275386651929820000 27538665192982 [13] (.rd 2147483647 275386651929820000 27538665192982 [31,257] (.rd 116916223 275386651929820000 27538665192982 [227] (.br 70369817919487 (.rd 70369817919487 452448914403530000 45244891440353 [41,13] (.rd 2198645763583 452448914403530000 45244891440353 [] (.rd 34360786951 452448914403530000 45244891440353 [11] (.rd 17180131327 452448914403530000 45244891440353 [11] (.rd 2147483647 452448914403530000 45244891440353 [] (.rd 116916223 452448914403530000 45244891440353 [] (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 988594091495480000 98859409149548 [2053,1762517,419,10103,17] (.udf 84 6)) (.rd 607 667423925736223 45244891440353 [73,3456227,113,949973,11,29,47,13] (.udf 84 6))))))))) (.udf 84 6))))))

private def cE4_181 : Cert :=
  (.rd 34360786951 676231958137080000 67623195813708 [11] (.rd 17180131327 676231958137080000 67623195813708 [197] (.rd 2147483647 676231958137080000 67623195813708 [13] (.rd 116916223 676231958137080000 67623195813708 [] (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 2733726686377115647 356982532171925 [1762517,419,10103,17] (.rd 16381 144088799796789247 356982532171925 [5416303,8338021,19,23,13,11,39799,1107269,89,643,1327,644383,47,23933983,5689,71,1045393,127] (.udf 84 6))) (.rd 607 667421379774271 67623195813708 [73,3456227,113,949973,11,47,13,2113393,29,30539,1009] (.udf 84 6)))))))

private def cE4_182 : Cert :=
  (.rd 4259499997183 344845861961180000 34484586196118 [14249] (.rd 17180131327 344845861961180000 34484586196118 [11] (.rd 2147483647 344845861961180000 34484586196118 [31] (.rd 116916223 344845861961180000 34484586196118 [227] (.br 70369817919487 (.rd 70369817919487 676231958137080000 67623195813708 [41,13,17] (.rd 4398113619967 676231958137080000 67623195813708 [149] (.rd 4259499997183 676231958137080000 67623195813708 [] cE4_181))) (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 587823976725590000 58782397672559 [2053,1762517,419,10103] (.udf 84 6)) (.rd 607 667421379774271 34484586196118 [73,3456227,113,949973,11,47,13,2113393,29,30539,1009] (.udf 84 6))))))))

private def cE4_183 : Cert :=
  (.rd 17180131327 676073346270710000 67607334627071 [197] (.rd 2147483647 676073346270710000 67607334627071 [13] (.rd 116916223 676073346270710000 67607334627071 [] (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 2733726686377115647 356540959117749 [1762517,419,10103,17] (.rd 16381 144088799796789247 356540959117749 [5416303,8338021,19,23,13,11,39799,1107269,89,644383,47,23933983,5689,71,1045393,127] (.udf 84 6))) (.rd 607 667421379774271 67607334627071 [73,3456227,113,949973,11,47,13,2113393,29,30539,1009] (.udf 84 6))))))

private def cE4_184 : Cert :=
  (.rd 4259499997183 344804610033060000 34480461003306 [14249] (.rd 17180131327 344804610033060000 34480461003306 [11] (.rd 2147483647 344804610033060000 34480461003306 [31] (.rd 116916223 344804610033060000 34480461003306 [227] (.br 70369817919487 (.rd 70369817919487 676073346270710000 67607334627071 [41,13,17] (.rd 4398180729727 576478344606777343 67607334627071 [] (.rd 4259499997183 676073346270710000 67607334627071 [] cE4_183))) (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 587704122816440000 58770412281644 [2053,1762517,419,10103] (.udf 84 6)) (.rd 607 667421379774271 34480461003306 [73,3456227,113,949973,11,47,13,2113393,29,30539,1009] (.udf 84 6))))))))

private def cE4_185 : Cert :=
  (.rd 262147 18014604659523487 3900632644993 [6701,3919,277] (.rd 17180131327 39006326449930000 3900632644993 [13] (.rd 2147483647 39006326449930000 3900632644993 [257] (.rd 116916223 39006326449930000 3900632644993 [] (.br 4398113619967 (.rd 4398113619967 344845861961180000 34484586196118 [2167447,127] (.rd 34360786951 344845861961180000 34484586196118 [577,11,19,2417,313,96935203,23] (.rd 16381 281427731283967 34484586196118 [559201,109,17911,314339,53] cE4_182))) (.bp 34360786951 4398180729727 [] (.rd 4398180729727 344804610033060000 34480461003306 [29,31] (.rd 16381 281427731283967 34480461003306 [559201,109,17911,314339,53] cE4_184)) (.rd 34360786951 39006326449930000 3900632644993 [577,11,19,2417,313,96935203] (.udf 84 6))))))))

private def cE4_186 : Cert :=
  (.rd 17180131327 450644760002010000 45064476000201 [11] (.rd 2147483647 450644760002010000 45064476000201 [] (.rd 116916223 450644760002010000 45064476000201 [] (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 980021278662920000 98002127866292 [2053,1762517,419,10103,17] (.udf 84 6)) (.rd 607 667421379774271 45064476000201 [73,3456227,113,949973,11,29,47,13,2113393,30539,1009] (.udf 84 6))))))

private def cE4_187 : Cert :=
  (.rd 4398113619967 274717232036570000 27471723203657 [] (.rd 17180131327 274717232036570000 27471723203657 [] (.rd 2147483647 274717232036570000 27471723203657 [31] (.rd 116916223 274717232036570000 27471723203657 [227] (.br 70369817919487 (.rd 70369817919487 450644760002010000 45064476000201 [41,13] (.rd 4398180729727 450644760002010000 45064476000201 [] (.rd 4398113619967 450644760002010000 45064476000201 [] cE4_186))) (.udf 84 6))))))

private def cE4_188 : Cert :=
  (.br 4398113619967 (.rd 4398113619967 37912132982670000 3791213298267 [2167447,127] (.rd 17180131327 37912132982670000 3791213298267 [13] (.rd 2147483647 37912132982670000 3791213298267 [257] (.rd 116916223 37912132982670000 3791213298267 [] (.bp 34360786951 4398180729727 [] (.rd 4398180729727 274717232036570000 27471723203657 [29,31] (.rd 16381 281427731283967 27471723203657 [559201,109,17911,314339,53,443] cE4_187)) (.rd 34360786951 37912132982670000 3791213298267 [577,11,19,2417,313,96935203] (.udf 84 6))))))) (.bp 34360786951 4398180729727 [] (.rd 4398180729727 37911634331440000 3791163433144 [180797,29,31] (.udf 84 6)) (.rd 34360786951 20360875820190000 2036087582019 [577,11,19,2417,313] (.udf 84 6))))

private def cE4_189 : Cert :=
  (.rd 17180131327 20360875820190000 2036087582019 [421] (.rd 4295032831 4503737066323951 2036087582019 [] (.rd 2147483647 20360875820190000 2036087582019 [] (.rd 116916223 20360875820190000 2036087582019 [17] (.bp 16381 2198645763583 [262147] (.dr 4398113619967 (.rd 2198645763583 275386651929820000 27538665192982 [211,2655017,43] (.rd 34360786951 275386651929820000 27538665192982 [577,11,19,2417,313,96935203,23] cE4_180))) (.rd 16381 15321637191703 2036087582019 [11,31] (.bp 2079833983 4259499997183 [] (.rd 4259499997183 39006326449930000 3900632644993 [67,13] cE4_185) (.rd 2079833983 8723589103607743 2036087582019 [193,13] cE4_188))))))))

private def cE4_190 : Cert :=
  (.rd 607 83426717723911 242185185776 [11,21521,3049,4597,263,23,19913,13,83,29,2255867,2551,19,479,743,71,751,69193,181,59,1753,313,15131,37,107,1201,31] (.rd 17180131327 2421851857760000 242185185776 [] (.rd 4295032831 2421851857760000 242185185776 [13,19,53] (.rd 2147483647 2421851857760000 242185185776 [17] (.rd 116916223 2421851857760000 242185185776 [12041,11] (.bp 1048573 274881314803 [] (.rd 274881314803 9007310923464703 2036087582019 [11,7331] (.rd 262147 4361777913132007 2036087582019 [23,3389,11,16921,79159] cE4_189)) (.rd 1048573 4398101036863 242185185776 [13] (.udf 84 6))))))))

private def cE4_191 : Cert :=
  (.rd 17180131327 300914654050000 30091465405 [293,13,11] (.rd 4295032831 300914654050000 30091465405 [109] (.rd 2147483647 300914654050000 30091465405 [19] (.rd 116916223 300914654050000 30091465405 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 242217748509 [11] (.rd 607 83426717723911 242217748509 [11,21521,3049,4597,263,23,421,13,83,29,2255867,2551,19,479,743,71,751,69193,181,37,107] cE4_179))) (.rd 262147 140738696310271 30091465405 [11,31,306253,2503,81371,127] (.br 34360786951 (.rd 34360786951 4398180729727 242185185776 [37] cE4_190) (.bp 607 81455243263 [16381] (.udf 84 4) (.rd 607 36531039001669 30091465405 [11,21521,4597,23,13,29,2255867,19,743,71,751,69193,61,181,59,1753,37,107,1201] (.udf 84 4))))))))))

private def cE4_192 : Cert :=
  (.rd 20367540223 236177386040000 23617738604 [173,11] (.rd 4295032831 236177386040000 23617738604 [109] (.rd 2147483647 236177386040000 23617738604 [] (.rd 116916223 236177386040000 23617738604 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 75542628879 [11] (.udf 84 4))) (.rd 262147 140738696310271 23617738604 [11,31,306253,2503,81371,127] (.br 34360786951 (.rd 34360786951 4398180729727 75539461257 [37] (.udf 84 6)) (.udf 84 4))))))))

private def cE4_193 : Cert :=
  (.rd 607 81455243263 10936278087 [19] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 16042277338 [11] (.rd 16381 15321637191703 16042277338 [11,31] (.rd 4295032831 160422773380000 16042277338 [109] (.rd 2147483647 160422773380000 16042277338 [] (.rd 116916223 160422773380000 16042277338 [] (.br 34360786951 (.rd 34360786951 4398180729727 30091163826 [59,37] (.rd 4295032831 300911638260000 30091163826 [] (.rd 2147483647 300911638260000 30091163826 [19] (.rd 116916223 300911638260000 30091163826 [] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 47719789713 [] (.udf 84 6)) (.rd 607 36530672884763 30091163826 [11,21521,4597,23,29,2255867,19,13,743,71,751,69193,61,181,37,107] (.udf 84 6))))))) (.udf 84 4))))))) (.rd 262147 109362780870000 10936278087 [11,31,306253,2503,81371,127] (.br 34360786951 (.rd 34360786951 4398180729727 16042134483 [59,37] (.udf 84 6)) (.udf 84 4)))))

private def cE4_194 : Cert :=
  (.rd 5090952703 143611686150000 14361168615 [] (.rd 2147483647 143611686150000 14361168615 [] (.rd 116916223 143611686150000 14361168615 [] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 24673861544 [11] (.rd 17180131327 246738615440000 24673861544 [] (.rd 5090952703 246738615440000 24673861544 [13] (.rd 2147483647 246738615440000 24673861544 [] (.rd 116916223 246738615440000 24673861544 [] (.br 34360786951 (.rd 34360786951 4398180729727 87521402726 [37] (.udf 84 6)) (.udf 84 4))))))) (.rd 262147 140738696310271 14361168615 [11,31,306253,2503,81371,127] (.udf 84 4))))))

private def cE4_195 : Cert :=
  (.rd 34360786951 18385275706904930000 1838527570690493 [13] (.rd 2147483647 18385275706904930000 1838527570690493 [146423] (.rd 116916223 18385275706904930000 1838527570690493 [17,13,71] (.br 4503668346847231 (.rd 4503668346847231 576469548396445567 3106822160765945 [137,347] (.rd 281427731283967 31068221607659450000 3106822160765945 [] (.rd 8796067856383 31068221607659450000 3106822160765945 [] (.rd 4398113619967 31068221607659450000 3106822160765945 [] (.rd 34360786951 31068221607659450000 3106822160765945 [22861] (.rd 2147483647 31068221607659450000 3106822160765945 [] (.rd 116916223 31068221607659450000 3106822160765945 [] (.br 4503805788946447 (.dr 9007474134745087 (.rd 4503805788946447 100162402412040410000 10016240241204041 [17,109] (.udf 84 6))) (.udf 84 6))))))))) (.br 4503805788946447 (.rd 4503805788946447 31067567578111280000 3106756757811128 [17,109] (.udf 84 6)) (.udf 84 6))))))

private def cE4_196 : Cert :=
  (.rd 10183886653 85428633048449023 244067713427990 [] (.rd 2147483647 2440677134279900000 244067713427990 [17] (.rd 116916223 2440677134279900000 244067713427990 [227,17,1140389,140663] (.bp 16381 281427731283967 [] (.rd 281427731283967 18385275706904930000 1838527570690493 [13,277] (.rd 8796067856383 18385275706904930000 1838527570690493 [4097257] (.rd 4398113619967 18385275706904930000 1838527570690493 [1291,631] (.rd 4259499997183 17865910484184465343 1838527570690493 [] cE4_195)))) (.rd 16381 21353247649637503 244067713427990 [5416303,8338021,23,13,11,1107269,89,643,1327,23933983,5689] (.udf 84 6))))))

private def cE4_197 : Cert :=
  (.rd 116916223 84900896362480000 8490089636248 [] (.bp 1048573 8796067856383 [] (.dr 70369817919487 (.rd 8796067856383 2440677134279900000 244067713427990 [2339,13,26881] (.rd 16381 281427731283967 244067713427990 [] (.rd 4398113619967 2440677134279900000 244067713427990 [149] (.rd 4259499997183 2440677134279900000 244067713427990 [14249,4206611] (.rd 34360786951 2440677134279900000 244067713427990 [11,89,23,1417998167] cE4_196)))))) (.rd 1048573 18014621846994943 8490089636248 [13,359,683,479,3546451,23,11] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 190413770929190000 19041377092919 [11,23,2719] (.udf 84 6)) (.rd 16381 35177828993023 8490089636248 [11] (.udf 84 6))))))

private def cE4_198 : Cert :=
  (.br 4503668346847231 (.rd 4503668346847231 576469548396445567 3073692047744847 [137,347] (.rd 281427731283967 30736920477448470000 3073692047744847 [] (.rd 8796067856383 30736920477448470000 3073692047744847 [] (.rd 2147483647 30736920477448470000 3073692047744847 [] (.rd 116916223 30736920477448470000 3073692047744847 [] (.br 4503805788946447 (.dr 9007474134745087 (.rd 4503805788946447 96798678589302800000 9679867858930280 [17,109] (.udf 84 6))) (.udf 84 6))))))) (.br 4503805788946447 (.rd 4503805788946447 30736280322089400000 3073628032208940 [17,109] (.udf 84 6)) (.udf 84 6)))

private def cE4_199 : Cert :=
  (.rd 2147483647 2438612233205800000 243861223320580 [17] (.rd 116916223 2438612233205800000 243861223320580 [227,17,1140389,140663] (.bp 16381 281427731283967 [] (.rd 281427731283967 18268749092710590000 1826874909271059 [13,277] (.rd 8796067856383 18268749092710590000 1826874909271059 [4097257] (.rd 4259499997183 17865910484184465343 1826874909271059 [] (.rd 2147483647 18268749092710590000 1826874909271059 [146423] (.rd 116916223 18268749092710590000 1826874909271059 [17,13,71] cE4_198))))) (.rd 16381 21353247649637503 243861223320580 [5416303,8338021,23,13,11,1107269,89,23933983,5689] (.udf 84 4)))))

private def cE4_200 : Cert :=
  (.rd 116916223 84898395683590000 8489839568359 [] (.bp 1048573 8796067856383 [] (.dr 70369817919487 (.rd 8796067856383 2438612233205800000 243861223320580 [2339,13,26881] (.rd 16381 281427731283967 243861223320580 [] (.rd 4398180729727 576478344606777343 243861223320580 [] (.rd 4259499997183 2438612233205800000 243861223320580 [14249,4206611] (.rd 10183886653 85428633048449023 243861223320580 [] cE4_199)))))) (.rd 1048573 18014621846994943 8489839568359 [13,359,683,479,3546451,23,11] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 190401192853950000 19040119285395 [11,23,2719] (.udf 84 4)) (.rd 16381 35177828993023 8489839568359 [11] (.udf 84 4))))))

private def cE4_201 : Cert :=
  (.bp 1048573 4398101036863 [] (.dr 4398113619967 (.rd 34360786951 84901365265560000 8490136526556 [577,11,19,2417,313,96935203] (.rd 4398101036863 84901365265560000 8490136526556 [53,431] (.rd 4259499997183 84901365265560000 8490136526556 [] (.rd 10183886653 84901365265560000 8490136526556 [11] (.rd 2147483647 84901365265560000 8490136526556 [31,257] (.rd 116916223 84901365265560000 8490136526556 [] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 190416129550550000 19041612955055 [11,23,2719] (.udf 84 6)) (.rd 16381 281427731283967 8490136526556 [559201,11,109,17911,53] (.udf 84 6)))))))))) (.rd 1048573 8796067856383 2897252481328 [] (.br 4398113619967 (.rd 34360786951 84900896362480000 8490089636248 [577,11,19,2417,313,96935203] (.rd 4398113619967 84900896362480000 8490089636248 [2167447,127] (.rd 4259499997183 84900896362480000 8490089636248 [] (.rd 10183886653 84900896362480000 8490089636248 [11] (.rd 2147483647 84900896362480000 8490089636248 [31,257] cE4_197))))) (.bp 34360786951 4398180729727 [] (.rd 4398180729727 84898395683590000 8489839568359 [180797,29,31] (.rd 4259499997183 84898395683590000 8489839568359 [] (.rd 10183886653 84898395683590000 8489839568359 [11] (.rd 2147483647 84898395683590000 8489839568359 [31,257] cE4_200)))) (.rd 34360786951 28972524813280000 2897252481328 [577,11,19,2417,313] (.bp 1048573 8796067856383 [] (.rd 8796067856383 43202622564860000 4320262256486 [19,2339,13] (.udf 84 4)) (.rd 1048573 18014621846994943 2897252481328 [13,359,683,479,3546451,23,11] (.udf 84 4))))))))

private def cE4_202 : Cert :=
  (.rd 2147483647 28364523524740000 2836452352474 [] (.rd 116916223 28364523524740000 2836452352474 [] (.br 4398113619967 (.rd 34360786951 79883134604670000 7988313460467 [577,11,19,2417,313,96935203] (.rd 4398113619967 79883134604670000 7988313460467 [2167447,127] (.rd 4398101036863 79883134604670000 7988313460467 [] (.rd 10183886653 79883134604670000 7988313460467 [11] (.rd 2147483647 79883134604670000 7988313460467 [31,257] (.rd 116916223 79883134604670000 7988313460467 [] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 166901183011390000 16690118301139 [11,23,2719] (.udf 84 6)) (.rd 16381 281427731283967 7988313460467 [559201,11,109,17911,53,443] (.udf 84 6))))))))) (.bp 34360786951 4398180729727 [] (.rd 4398180729727 79880920774360000 7988092077436 [180797,29,31] (.rd 4398101036863 79880920774360000 7988092077436 [] (.rd 10183886653 79880920774360000 7988092077436 [11] (.rd 2147483647 79880920774360000 7988092077436 [31,257] (.rd 116916223 79880920774360000 7988092077436 [] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 166891519391180000 16689151939118 [11,23,2719] (.udf 84 6)) (.rd 16381 281427731283967 7988092077436 [559201,11,109,17911,53,443] (.udf 84 6)))))))) (.rd 34360786951 28364523524740000 2836452352474 [577,11,19,2417,313] (.udf 84 6))))))

private def cE4_203 : Cert :=
  (.rd 2147483647 79880505686520000 7988050568652 [31,257] (.rd 116916223 79880505686520000 7988050568652 [] (.bp 1048573 8796067856383 [] (.dr 70369817919487 (.rd 8796067856383 869578360623530000 86957836062353 [2339,13,26881] (.rd 16381 281427731283967 86957836062353 [17911,443] (.udf 84 6)))) (.rd 1048573 18014621846994943 7988050568652 [13,359,683,479,3546451,4253,13757,23,11] (.bp 16381 15321637191703 [116916223] (.rd 15321637191703 166889707550690000 16688970755069 [11,23,2719] (.udf 84 6)) (.rd 16381 35177828993023 7988050568652 [11] (.udf 84 6)))))))

private def cE4_204 : Cert :=
  (.rd 4398113619967 28364471188040000 2836447118804 [2167447,127] (.rd 10183886653 28364471188040000 2836447118804 [] (.rd 2147483647 28364471188040000 2836447118804 [] (.rd 116916223 28364471188040000 2836447118804 [] (.bp 34360786951 4398180729727 [] (.rd 4398180729727 79880505686520000 7988050568652 [180797,29,31] (.rd 4398113619967 79880505686520000 7988050568652 [] (.rd 10183886653 79880505686520000 7988050568652 [11] cE4_203))) (.rd 34360786951 28364471188040000 2836447118804 [577,11,19,2417,313] (.bp 1048573 8796067856383 [] (.rd 8796067856383 41864377662030000 4186437766203 [19,2339,13] (.udf 84 6)) (.rd 1048573 18014621846994943 2836447118804 [13,359,683,479,3546451,4253,13757,23,11] (.udf 84 6)))))))))

private def cE4_205 : Cert :=
  (.bp 34360786951 4398180729727 [] (.rd 4398180729727 28364192067840000 2836419206784 [180797,29] (.rd 10183886653 28364192067840000 2836419206784 [] (.rd 2147483647 28364192067840000 2836419206784 [] (.rd 116916223 28364192067840000 2836419206784 [] (.bp 1048573 8796067856383 [] (.rd 8796067856383 41863769626240000 4186376962624 [19,2339,13] (.udf 84 4)) (.rd 1048573 18014621846994943 2836419206784 [13,359,683,479,3546451,4253,13757,23,11] (.udf 84 4))))))) (.rd 34360786951 17243640845630000 1724364084563 [577,11,19,313] (.udf 84 4)))

private def cE4_206 : Cert :=
  (.rd 10183886653 17243640845630000 1724364084563 [95549] (.rd 2147483647 17243640845630000 1724364084563 [17] (.rd 116916223 17243640845630000 1724364084563 [12041,17,11] (.bp 2079833983 4259499997183 [] (.rd 4259499997183 28972524813280000 2897252481328 [67,13] (.rd 10183886653 28972524813280000 2897252481328 [] (.rd 2147483647 28972524813280000 2897252481328 [] (.rd 116916223 28972524813280000 2897252481328 [] cE4_201)))) (.rd 2079833983 8723589103607743 1724364084563 [193,13] (.bp 1048573 4398101036863 [] (.rd 4398101036863 28364523524740000 2836452352474 [53,431] (.rd 10183886653 28364523524740000 2836452352474 [] cE4_202)) (.rd 1048573 8796067856383 1724364084563 [] (.br 4398113619967 cE4_204 cE4_205))))))))

private def cE4_207 : Cert :=
  (.bp 5091943327 10183886653 [] (.dr 17180131327 (.rd 10183886653 336894689420000 33689468942 [13,53,11] (.rd 2147483647 336894689420000 33689468942 [19] (.rd 116916223 336894689420000 33689468942 [] (.br 34360786951 (.rd 34360786951 4398180729727 1724364084563 [] (.rd 1048573 4398101036863 1724364084563 [] cE4_206)) (.udf 84 4)))))) (.rd 5091943327 78200021050000 7820002105 [14639,181] (.br 17180131327 (.rd 17180131327 143532914940000 14353291494 [293,13,11] (.udf 84 4)) (.udf 84 4))))

private def cE4_208 : Cert :=
  (.rd 116916223 30838890810000 3083889081 [17] (.br 4295032831 (.rd 4295032831 109362780870000 10936278087 [29,13,204331,13807,241,61] (.rd 607 20367540223 10936278087 [163] (.rd 2147483647 109362780870000 10936278087 [] (.rd 116916223 109362780870000 10936278087 [] (.br 17180131327 (.rd 607 81455243263 30091465405 [] cE4_191) (.bp 607 20367540223 [] cE4_192 cE4_193)))))) (.bp 607 5090952703 [16381] (.rd 5090952703 78223397030000 7822339703 [13,6701] (.rd 2147483647 78223397030000 7822339703 [] (.rd 116916223 78223397030000 7822339703 [] (.br 17180131327 (.rd 17180131327 143611686150000 14361168615 [293,13,11] cE4_194) (.udf 84 4))))) (.rd 607 5091943327 3083889081 [11] (.bp 607 5091943327 [262147] (.rd 16381 15321637191703 7820002105 [11,31] (.rd 2147483647 78200021050000 7820002105 [] (.rd 116916223 78200021050000 7820002105 [] cE4_207))) (.rd 607 10183925503 3083889081 [] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4423371205 [83,23] (.rd 2147483647 44233712050000 4423371205 [] (.rd 116916223 44233712050000 4423371205 [] (.br 17180131327 (.rd 17180131327 59571629080000 5957162908 [293,13] (.udf 84 4)) (.udf 84 4))))) (.rd 607 20367540223 3083889081 [163] (.br 17180131327 (.rd 17180131327 37585633460000 3758563346 [293,13] (.udf 84 4)) (.udf 84 4))))))))))

private def cE4_209 : Cert :=
  (.rd 4295032831 17950096340000 1795009634 [19,29,13,204331,13807,241] (.rd 116916223 17950096340000 1795009634 [] (.bp 607 5090952703 [16381] (.rd 5090952703 27725931400000 2772593140 [13,6701] (.udf 84 4)) (.rd 607 5091943327 1795009634 [11] (.bp 607 5091943327 [262147] (.rd 16381 15321637191703 2772299408 [11,31] (.rd 4295032831 27722994080000 2772299408 [] (.rd 116916223 27722994080000 2772299408 [] (.bp 5091943327 10183886653 [] (.rd 10183886653 38092762050000 3809276205 [13,53,11] (.udf 84 4)) (.rd 5091943327 27722994080000 2772299408 [14639] (.udf 84 4)))))) (.rd 607 10183925503 1795009634 [] (.udf 84 4)))))))

private def cE4_210 : Cert :=
  (.rd 17180131327 518832080320000 51883208032 [] (.rd 4295032831 518832080320000 51883208032 [] (.rd 2147483647 518832080320000 51883208032 [19] (.rd 116916223 518832080320000 51883208032 [11] (.rd 16248703 518832080320000 51883208032 [] (.rd 262147 518832080320000 51883208032 [79159] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 142910668764 [] (.udf 84 6)) (.rd 607 1262459228287 51883208032 [11,13,743,83,29,59] (.udf 84 6)))))))))

private def cE4_211 : Cert :=
  (.rd 4295032831 206709795610000 20670979561 [109] (.rd 2147483647 206709795610000 20670979561 [] (.rd 116916223 206709795610000 20670979561 [] (.rd 16248703 206709795610000 20670979561 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 51884702318 [11] (.rd 16381 15321637191703 51884702318 [11,31] (.rd 17180131327 518847023180000 51884702318 [] (.rd 4295032831 518847023180000 51884702318 [] (.rd 2147483647 518847023180000 51884702318 [19] (.rd 116916223 518847023180000 51884702318 [11] (.rd 16248703 518847023180000 51884702318 [] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 142922006623 [] (.udf 84 4)) (.rd 607 1262459228287 51884702318 [11,13,743,83] (.udf 84 4))))))))))) (.rd 262147 206709795610000 20670979561 [11,23,31,306253,2503,81371,663599] (.br 34360786951 (.rd 34360786951 4398180729727 51883208032 [59,37] cE4_210) (.udf 84 4))))))))

private def cE4_212 : Cert :=
  (.rd 4295032831 173955266670000 17395526667 [109] (.rd 2147483647 173955266670000 17395526667 [] (.rd 116916223 173955266670000 17395526667 [] (.rd 16248703 173955266670000 17395526667 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 35232921025 [11] (.udf 84 4))) (.rd 262147 173955266670000 17395526667 [11,23,31,306253,2503,81371,663599] (.br 34360786951 (.rd 34360786951 4398180729727 35232231967 [59,37] (.udf 84 6)) (.udf 84 4))))))))

private def cE4_213 : Cert :=
  (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 12906510487 [11] (.rd 16381 15321637191703 12906510487 [11,31] (.rd 4295032831 129065104870000 12906510487 [] (.rd 2147483647 129065104870000 12906510487 [] (.rd 116916223 129065104870000 12906510487 [] (.rd 16248703 129065104870000 12906510487 [] (.br 34360786951 (.rd 34360786951 4398180729727 20670837250 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.rd 262147 93822911720000 9382291172 [11,31,306253,2503,81371,663599] (.udf 84 4)))

private def cE4_214 : Cert :=
  (.rd 2147477503 70368542818303 9382291172 [] (.rd 116916223 93822911720000 9382291172 [17] (.rd 16248703 93822911720000 9382291172 [13] (.bp 607 10183925503 [] (.dr 17180131327 (.dr 34360786951 (.rd 10183925503 20856679430143 119192193428 [23] (.rd 262147 1191921934280000 119192193428 [11,23,31,306253,2503,45179,81371,79159,663599,13] (.udf 84 4))))) (.rd 607 20367540223 9382291172 [587] (.br 17180131327 (.rd 607 81455243263 20670979561 [11] (.rd 17180131327 206709795610000 20670979561 [293,13,11] cE4_211)) (.bp 607 20367540223 [] (.rd 20367540223 173955266670000 17395526667 [173,11] cE4_212) (.rd 607 81455243263 9382291172 [11,19] cE4_213))))))))

private def cE4_215 : Cert :=
  (.rd 116916223 117956238240000 11795623824 [] (.rd 16248703 117956238240000 11795623824 [] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 17961800497 [11] (.rd 17180131327 179618004970000 17961800497 [11] (.rd 5090952703 179618004970000 17961800497 [13] (.rd 2147483647 179618004970000 17961800497 [] (.rd 116916223 179618004970000 17961800497 [] (.rd 16248703 179618004970000 17961800497 [] (.br 34360786951 (.rd 34360786951 4398180729727 37635350322 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.rd 262147 117956238240000 11795623824 [11,31,306253,2503,81371,663599] (.udf 84 4)))))

private def cE4_216 : Cert :=
  (.rd 16381 15321637191703 6991922000 [11,31] (.rd 2147483647 69919220000000 6991922000 [] (.rd 2147477503 69919220000000 6991922000 [] (.rd 116916223 69919220000000 6991922000 [17] (.rd 16248703 69919220000000 6991922000 [13] (.bp 5091943327 10183886653 [] (.dr 17180131327 (.rd 10183886653 223075594080000 22307559408 [13,53,11] (.rd 2147483647 223075594080000 22307559408 [] (.rd 2147477503 70368542818303 22307559408 [] (.rd 116916223 223075594080000 22307559408 [] (.rd 16248703 223075594080000 22307559408 [] (.br 34360786951 (.rd 34360786951 4398180729727 63593364802 [59,37] (.udf 84 4)) (.udf 84 4)))))))) (.rd 5091943327 69919220000000 6991922000 [14639,181] (.br 17180131327 (.rd 17180131327 117903092020000 11790309202 [293,13] (.udf 84 4)) (.udf 84 4)))))))))

private def cE4_217 : Cert :=
  (.rd 2147483647 29462816420000 2946281642 [9241,17] (.rd 2147477503 29462816420000 2946281642 [] (.rd 116916223 29462816420000 2946281642 [] (.rd 16248703 29462816420000 2946281642 [] (.br 4295032831 (.rd 4295032831 93822911720000 9382291172 [29,13,204331,13807,241,61] (.rd 607 10183925503 9382291172 [] (.rd 2147483647 93822911720000 9382291172 [] cE4_214))) (.bp 607 5090952703 [16381] (.rd 5090952703 69937906820000 6993790682 [13,6701] (.rd 2147483647 69937906820000 6993790682 [] (.rd 2147477503 69937906820000 6993790682 [] (.rd 116916223 69937906820000 6993790682 [17] (.rd 16248703 69937906820000 6993790682 [13] (.br 17180131327 (.rd 17180131327 117956238240000 11795623824 [293,13] (.rd 5090952703 117956238240000 11795623824 [] (.rd 2147483647 117956238240000 11795623824 [] (.rd 2147477503 70368542818303 11795623824 [] cE4_215)))) (.udf 84 4))))))) (.rd 607 5091943327 2946281642 [] (.bp 607 5091943327 [262147] cE4_216 (.rd 607 10183925503 2946281642 [] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4145646473 [83,23] (.udf 84 4)) (.rd 607 20367540223 2946281642 [587] (.udf 84 4))))))))))))

private def cE4_218 : Cert :=
  (.br 4295032831 (.rd 4295032831 17475030680000 1747503068 [19,29,13,204331,13807,241] (.rd 2147477503 17475030680000 1747503068 [] (.rd 116916223 17475030680000 1747503068 [] (.rd 16248703 17475030680000 1747503068 [] (.bp 607 5090952703 [16381] (.rd 5090952703 26608612170000 2660861217 [13,6701] (.udf 84 4)) (.rd 607 5091943327 1747503068 [] (.bp 607 5091943327 [262147] (.udf 84 4) (.rd 607 10183925503 1747503068 [] (.udf 84 4))))))))) (.udf 84 4))

private def cE4_219 : Cert :=
  (.bp 607 5091943327 [262147] (.rd 16381 15321637191703 2660581249 [11,31] (.rd 4295032831 26605812490000 2660581249 [] (.rd 2147483647 26605812490000 2660581249 [17] (.rd 116916223 26605812490000 2660581249 [] (.rd 16248703 26605812490000 2660581249 [] (.bp 5091943327 10183886653 [] (.rd 10183886653 36014831810000 3601483181 [13,53,11] (.udf 84 4)) (.rd 5091943327 26605812490000 2660581249 [14639] (.udf 84 4)))))))) (.rd 607 10183925503 1747498999 [] (.udf 84 4)))

private def cE4_220 : Cert :=
  (.rd 16248703 12421226380000 1242122638 [23] (.br 4295032831 (.rd 4295032831 17474989990000 1747498999 [19,29,13,204331,13807,241] (.rd 2147483647 17474989990000 1747498999 [] (.rd 116916223 17474989990000 1747498999 [] (.rd 16248703 17474989990000 1747498999 [] (.bp 607 5090952703 [16381] (.rd 5090952703 26608517840000 2660851784 [13,6701] (.udf 84 4)) (.rd 607 5091943327 1747498999 [11] cE4_219)))))) (.udf 84 4)))

private def cE4_221 : Cert :=
  (.rd 607 5090952703 786946279 [13] (.bp 16248703 2079833983 [] (.rd 2079833983 4259499997183 1265939499 [11,13] (.rd 116916223 12659394990000 1265939499 [] (.bp 1048573 2147477503 [] (.dr 2147483647 (.rd 2147477503 30839017520000 3083901752 [29,1511,11] (.rd 116916223 30839017520000 3083901752 [17] cE4_22))) (.rd 1048573 274881314803 1265939499 [] (.br 2147483647 (.rd 2147483647 30838890810000 3083889081 [9241,17] cE4_208) (.br 4295032831 cE4_209 (.udf 84 4))))))) (.rd 16248703 7869462790000 786946279 [3697,41] (.bp 1048573 2147477503 [] (.rd 2147477503 12421246930000 1242124693 [29,1511,11] (.rd 116916223 12421246930000 1242124693 [] (.rd 16248703 12421246930000 1242124693 [23] (.br 2147483647 cE4_217 cE4_218)))) (.rd 1048573 274881314803 786946279 [] (.br 2147483647 (.rd 2147483647 12421226380000 1242122638 [9241,17] (.rd 116916223 12421226380000 1242122638 [] cE4_220)) (.udf 84 4)))))))

private def cE4_222 : Cert :=
  (.rd 17180131327 5686697607000000 568669760700 [] (.rd 3741361951 5686697607000000 568669760700 [10928639,11,1493771] (.rd 1073758207 5686697607000000 568669760700 [17] (.rd 16248703 2180863999606783 568669760700 [163] (.bp 81455243263 651641946103 [] (.dr 4398113619967 (.rd 651641946103 44661842730590000 4466184273059 [29,19] (.rd 1048573 8796067856383 4466184273059 [] (.rd 17180131327 44661842730590000 4466184273059 [13,421] (.rd 3741361951 44661842730590000 4466184273059 [41,13] (.rd 1073758207 44661842730590000 4466184273059 [23] (.bp 1048573 8796067856383 [] (.rd 8796067856383 90729598542200000 9072959854220 [19,2339,13] (.udf 84 4)) (.rd 1048573 18014621846994943 4466184273059 [13,359,683,479,29,199,197,328007] (.udf 84 4))))))))) (.rd 81455243263 5686697607000000 568669760700 [331,19477] (.udf 84 4)))))))

private def cE4_223 : Cert :=
  (.rd 17180131327 712495803300000 71249580330 [13,11] (.rd 607 81455243263 71249580330 [11] (.rd 3741361951 712495803300000 71249580330 [11] (.rd 1073758207 712495803300000 71249580330 [83] (.rd 16248703 712495803300000 71249580330 [] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 568669760700 [] (.rd 1048573 4398101036863 568669760700 [] cE4_222)) (.rd 607 1262459228287 71249580330 [11,83,61,19] (.udf 84 4))))))))

private def cE4_224 : Cert :=
  (.dr 4295032831 (.rd 3741361951 138423740640000 13842374064 [21647,971,11,311,13,137,673] (.rd 607 20367540223 13842374064 [587,163] (.rd 1073758207 138423740640000 13842374064 [] (.rd 16248703 138423740640000 13842374064 [13] (.rd 16381 35177828993023 13842374064 [29] (.br 17180131327 (.dr 34360786951 cE4_223) (.bp 607 20367540223 [] (.dr 34360786951 (.rd 20367540223 432073457780000 43207345778 [173,11] (.udf 84 4))) (.rd 607 81455243263 13842374064 [11] (.br 34360786951 (.rd 34360786951 4398180729727 23180879959 [59,37] (.udf 84 6)) (.udf 84 4)))))))))))

private def cE4_225 : Cert :=
  (.rd 4295032831 2311097286970000 231109728697 [19] (.rd 1073758207 2311097286970000 231109728697 [17] (.rd 16248703 2180863999606783 231109728697 [] (.bp 1048573 274881314803 [] (.rd 274881314803 9007310923464703 1451346678036 [11,7331] (.rd 16381 281427731283967 1451346678036 [559201,109,17911,314339] (.rd 4295032831 4503737066323951 1451346678036 [] (.rd 1073758207 14513466780360000 1451346678036 [] (.br 4398113619967 (.rd 4398113619967 21661664182300000 2166166418230 [2167447,127] (.udf 84 6)) (.udf 84 6)))))) (.rd 1048573 4398101036863 231109728697 [13] (.udf 84 6))))))

private def cE4_226 : Cert :=
  (.dr 17180131327 (.dr 34360786951 (.rd 10183925503 20856679430143 117602292249 [23] (.rd 4295032831 1176022922490000 117602292249 [109,13,53] (.rd 1073758207 1176022922490000 117602292249 [83,17] (.rd 16248703 1176022922490000 117602292249 [163] (.bp 116917561 239447164927 [] (.rd 239447164927 7662309277663 231109728697 [6133] cE4_225) (.rd 116917561 245193896886271 117602292249 [13,101,59,11,41] (.udf 84 6)))))))))

private def cE4_227 : Cert :=
  (.rd 1073758207 3407717018250000 340771701825 [17] (.rd 16248703 2180863999606783 340771701825 [] (.bp 81455243263 651641946103 [] (.rd 651641946103 7143209716650000 714320971665 [29,19] (.rd 17180131327 7143209716650000 714320971665 [] (.rd 4295032831 4503737066323951 714320971665 [] (.rd 1073758207 7143209716650000 714320971665 [] (.bp 1048573 4398101036863 [] (.rd 4398101036863 8528347921240000 852834792124 [53,431] (.rd 651641946103 8528347921240000 852834792124 [] (.rd 17180131327 8528347921240000 852834792124 [] (.rd 1073758207 8528347921240000 852834792124 [] (.br 4398113619967 (.rd 4398113619967 10579885241640000 1057988524164 [2167447,127] (.udf 84 6)) (.udf 84 6)))))) (.rd 1048573 8796067856383 714320971665 [] (.br 4398113619967 (.rd 4398113619967 8528343189880000 852834318988 [2167447,127] (.udf 84 6)) (.udf 84 6)))))))) (.rd 81455243263 3407717018250000 340771701825 [331,19477] (.udf 84 6)))))

private def cE4_228 : Cert :=
  (.rd 4295032831 1406311007190000 140631100719 [13,53] (.rd 1073758207 1406311007190000 140631100719 [17] (.rd 16248703 1406311007190000 140631100719 [163] (.bp 116917561 239447164927 [] (.rd 1048573 4398101036863 340771701825 [13] (.rd 239447164927 7662309277663 340771701825 [6133] (.rd 17180131327 3407717018250000 340771701825 [] (.rd 4295032831 3407717018250000 340771701825 [19] cE4_227)))) (.rd 116917561 245193896886271 140631100719 [13,101,59,11,41] (.bp 1048573 274881314803 [] (.rd 274881314803 2879463703780000 287946370378 [11,7331] (.rd 17180131327 2879463703780000 287946370378 [] (.rd 4295032831 2879463703780000 287946370378 [19] (.rd 1073758207 2879463703780000 287946370378 [17] (.rd 16248703 2180863999606783 287946370378 [] (.bp 81455243263 651641946103 [] (.rd 651641946103 5159203072300000 515920307230 [29,19] (.udf 84 6)) (.rd 81455243263 2879463703780000 287946370378 [331,19477] (.udf 84 6)))))))) (.rd 1048573 4398101036863 140631100719 [13] (.udf 84 6))))))))

private def cE4_229 : Cert :=
  (.rd 34360786951 4398180729727 51579670835 [59,37] (.rd 17180131327 515796708350000 51579670835 [] (.rd 4295032831 515796708350000 51579670835 [] (.rd 1073758207 515796708350000 51579670835 [] (.rd 16248703 515796708350000 51579670835 [] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 140631100719 [] (.rd 17180131327 1406311007190000 140631100719 [] cE4_228)) (.rd 607 1262459228287 51579670835 [11,83,61,19] (.udf 84 6))))))))

private def cE4_230 : Cert :=
  (.rd 607 20367540223 9372317331 [587,163] (.br 17180131327 (.rd 607 81455243263 20622627878 [11] (.rd 17180131327 206226278780000 20622627878 [293,13,11] (.rd 4295032831 206226278780000 20622627878 [109] (.rd 1073758207 206226278780000 20622627878 [83] (.rd 16248703 206226278780000 20622627878 [] (.br 34360786951 cE4_229 (.udf 84 6))))))) (.bp 607 20367540223 [] (.rd 20367540223 173612715350000 17361271535 [173,11] (.rd 4295032831 173612715350000 17361271535 [109] (.rd 1073758207 173612715350000 17361271535 [83] (.rd 16248703 173612715350000 17361271535 [] (.br 34360786951 (.rd 34360786951 4398180729727 35091997496 [59,37] (.udf 84 6)) (.udf 84 4)))))) (.rd 607 81455243263 9372317331 [11] (.udf 84 4)))))

private def cE4_231 : Cert :=
  (.rd 116917561 239447164927 2945297381 [4789,11] (.br 4295032831 (.rd 4295032831 93723173310000 9372317331 [29,13,204331,13807,241,61] (.rd 607 10183925503 9372317331 [] (.rd 1073758207 93723173310000 9372317331 [] (.rd 16248703 93723173310000 9372317331 [13] (.rd 16381 35177828993023 9372317331 [29] (.bp 607 10183925503 [] cE4_226 cE4_230)))))) (.bp 607 5090952703 [16381] (.rd 5090952703 69882471390000 6988247139 [13,6701] (.rd 1073758207 69882471390000 6988247139 [] (.rd 16248703 69882471390000 6988247139 [13] (.br 17180131327 (.rd 17180131327 117798634070000 11779863407 [293,13] (.udf 84 4)) (.udf 84 4))))) (.rd 607 10183925503 2945297381 [11] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4143698034 [83,23] (.udf 84 4)) (.rd 607 20367540223 2945297381 [587,163] (.udf 84 4)))))))

private def cE4_232 : Cert :=
  (.bp 16381 35177828993023 [1048573] (.rd 35177828993023 457115728790390000 45711572879039 [139,17,13] (.rd 4259499997183 457115728790390000 45711572879039 [] (.rd 239447164927 251082381565132783 45711572879039 [] (.br 70369817919487 (.rd 70369817919487 1304519058446650000 130451905844665 [41,13,17] (.udf 84 4)) (.udf 84 4))))) (.rd 16381 281427731283967 19879413823387 [559201,109,17911,13] (.udf 84 4)))

private def cE4_233 : Cert :=
  (.rd 239447164927 173302934789420000 17330293478942 [23,1187,47] (.rd 1048573 18014621846994943 17330293478942 [13,359,683,479,4253,13757,17] (.rd 1272971263 85428958887148543 17330293478942 [] (.bp 16381 35177828993023 [1048573] (.rd 35177828993023 341583351897590000 34158335189759 [139,17,13] (.rd 4398113619967 341583351897590000 34158335189759 [] (.rd 239447164927 251082381565132783 34158335189759 [] (.br 70369817919487 (.rd 70369817919487 663799338369200000 66379933836920 [41,13,17] (.udf 84 4)) (.udf 84 4))))) (.rd 16381 281427731283967 17330293478942 [559201,109,17911,443,13] (.udf 84 4))))))

private def cE4_234 : Cert :=
  (.rd 1048573 4398101036863 3507877933288 [] (.rd 1272971263 35078779332880000 3507877933288 [31,37] (.bp 2079833983 4259499997183 [] (.dr 4398113619967 (.rd 4259499997183 198794138233870000 19879413823387 [67,13,14249] (.rd 239447164927 198794138233870000 19879413823387 [23,1187,47] (.rd 1048573 18014621846994943 19879413823387 [13,359,683,479,17] (.rd 1272971263 85428958887148543 19879413823387 [] cE4_232))))) (.rd 2079833983 8723589103607743 3507877933288 [193,13] (.bp 1048573 4398101036863 [] (.dr 4398113619967 (.rd 4398101036863 173304888556870000 17330488855687 [53,431,199] (.rd 239447164927 173304888556870000 17330488855687 [23,1187,47] (.rd 16381 281427731283967 17330488855687 [559201,109,17911,443,13] (.udf 84 4))))) (.rd 1048573 8796067856383 3507877933288 [] (.br 4398113619967 (.rd 4398113619967 173302934789420000 17330293478942 [2167447,127] cE4_233) (.bp 239447164927 7662309277663 [] (.rd 7662309277663 64698254478410000 6469825447841 [11,103,29] (.rd 1272971263 64698254478410000 6469825447841 [] (.bp 1048573 8796067856383 [] (.rd 8796067856383 244639266523430000 24463926652343 [19,2339,13] (.rd 16381 281427731283967 24463926652343 [559201,109,17911,443,13] (.udf 84 4))) (.rd 1048573 18014621846994943 6469825447841 [13,359,683,479,4253,13757,17] (.udf 84 4))))) (.rd 239447164927 35078779332880000 3507877933288 [23,1187,47] (.bp 1048573 8796067856383 [] (.rd 8796067856383 58348003346770000 5834800334677 [19,2339,13] (.udf 84 4)) (.rd 1048573 18014621846994943 3507877933288 [13,359,683,479,4253,13757,17] (.udf 84 4))))))))))))

private def cE4_235 : Cert :=
  (.bp 1048573 274881314803 [] (.rd 274881314803 9007310923464703 1214438824200 [11,7331] (.rd 16381 281427731283967 1214438824200 [559201,109,17911,443,13,43,93179] (.rd 1272971263 12144388242000000 1214438824200 [31,37] (.bp 2079833983 4259499997183 [] (.rd 4259499997183 16987843180810000 1698784318081 [67,13] (.udf 84 4)) (.rd 2079833983 8723589103607743 1214438824200 [193,13] (.udf 84 4)))))) (.rd 1048573 4398101036863 224146932551 [13] (.udf 84 4)))

private def cE4_236 : Cert :=
  (.dr 34360786951 (.rd 2079833983 4259499997183 224146932551 [13] (.rd 116917561 239447164927 224146932551 [] (.rd 1048573 274881314803 224146932551 [] (.rd 1272971263 2241469325510000 224146932551 [13,113] (.rd 16381 35177828993023 224146932551 [] (.bp 116917561 239447164927 [] (.rd 239447164927 7662309277663 3507877933288 [] cE4_234) (.rd 116917561 245193896886271 224146932551 [13,101,59,11,41] cE4_235))))))))

private def cE4_237 : Cert :=
  (.br 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 2147483647 510004279560000 51000427956 [17,19] (.rd 116917561 239447164927 51000427956 [11] (.udf 84 4)))))) (.bp 116917561 3741361951 [] (.dr 4295032831 (.rd 3741361951 45874375240000 4587437524 [41,21647,971,11,311,13,137] (.udf 84 4))) (.rd 116917561 239447164927 2060712862 [4789,11] (.br 4295032831 (.rd 4295032831 39613079250000 3961307925 [19,29,13,204331,13807,241,61] (.udf 84 4)) (.udf 84 4)))))

private def cE4_238 : Cert :=
  (.rd 70369817919487 478172157837070000 47817215783707 [41,13] (.rd 70368542818303 478172157837070000 47817215783707 [] (.rd 34360786951 478172157837070000 47817215783707 [11] (.rd 17180131327 478172157837070000 47817215783707 [11] (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 1120272159444800000 112027215944480 [2053,1762517,419,10103,17] (.rd 70369817919487 1120272159444800000 112027215944480 [17] (.rd 70368542818303 1120272159444800000 112027215944480 [] (.rd 34360786951 1120272159444800000 112027215944480 [11] (.bp 16381 281427731283967 [] (.rd 281427731283967 1861125697411920000 186112569741192 [6551,13] (.udf 84 6)) (.rd 16381 144088799796789247 112027215944480 [5416303,8338021,19,23,13,11,39799,1107269,89,17,643,1327,644383,47,14591] (.udf 84 6))))))) (.rd 607 667423925736223 47817215783707 [73,113,29,30539] (.udf 84 6)))))))

private def cE4_239 : Cert :=
  (.rd 17180131327 202697895715300000 20269789571530 [13,421] (.rd 4295032831 4503737066323951 20269789571530 [] (.bp 2147477503 70368542818303 [] (.rd 70368542818303 284708792723120000 28470879272312 [316321,19] (.rd 239447164927 251082381565132783 28470879272312 [] (.rd 34360786951 284708792723120000 28470879272312 [] (.rd 17180131327 284708792723120000 28470879272312 [] (.br 70369817919487 cE4_238 (.udf 84 6)))))) (.rd 2147477503 202697895715300000 20269789571530 [1381,13,11,44587] (.br 70369817919487 (.rd 70369817919487 284706705455000000 28470670545500 [41,13] (.udf 84 6)) (.udf 84 6))))))

private def cE4_240 : Cert :=
  (.rd 607 83426717723911 236651597958 [11,21521,3049,4597,263,23,19913,13,83,223,19,479,31,37,107] (.rd 17180131327 2366515979580000 236651597958 [] (.rd 4295032831 2366515979580000 236651597958 [13,19,53] (.bp 116917561 239447164927 [] (.dr 4398113619967 (.rd 239447164927 202697895715300000 20269789571530 [23,1187,47] (.rd 34360786951 202697895715300000 20269789571530 [577,11,19,2417,313,96935203,23] (.rd 2079833983 8723589103607743 20269789571530 [193,13] cE4_239)))) (.rd 116917561 245193896886271 236651597958 [13,101,59,11,41] (.udf 84 6))))))

private def cE4_241 : Cert :=
  (.rd 16381 109247427430000 10924742743 [559201,109,43] (.br 17180131327 (.rd 607 81455243263 30004293501 [] (.rd 17180131327 300042935010000 30004293501 [293,13,11] (.rd 4295032831 300042935010000 30004293501 [109] (.rd 16381 281427731283967 30004293501 [17911,314339,59,443,93179] (.br 34360786951 (.rd 34360786951 4398180729727 236651597958 [37] cE4_240) (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 47501689227 [] (.udf 84 4)) (.rd 607 36425212310213 30004293501 [11,21521,4597,23,13,223,19,31,37,107] (.udf 84 4)))))))) (.bp 607 20367540223 [] (.rd 20367540223 235640060810000 23564006081 [173,11] (.rd 4295032831 235640060810000 23564006081 [109] (.rd 16381 235640060810000 23564006081 [17911,314339] (.br 34360786951 (.rd 34360786951 4398180729727 74992518828 [37] (.udf 84 6)) (.udf 84 4))))) (.rd 607 81455243263 10924742743 [] (.br 34360786951 (.rd 34360786951 4398180729727 16017325900 [59,37] (.udf 84 6)) (.udf 84 4))))))

private def cE4_242 : Cert :=
  (.rd 2147477503 30829711340000 3082971134 [29,1511,11] (.rd 16381 30829711340000 3082971134 [11,17] (.bp 116917561 3741361951 [] (.dr 4295032831 (.dr 17180131327 (.rd 3741361951 175192462970000 17519246297 [21647,971,11,311,13,137,673] (.rd 607 20367540223 17519246297 [] (.rd 2147477503 70368542818303 17519246297 [] (.rd 16381 175192462970000 17519246297 [559201,109,17911,31] (.bp 607 20367540223 [] (.dr 34360786951 (.rd 20367540223 1252763804550000 125276380455 [173,11,353] (.udf 84 4))) (.rd 607 81455243263 17519246297 [] (.br 34360786951 (.rd 34360786951 4398180729727 35743469192 [59,37] (.udf 84 4)) (.udf 84 4)))))))))) (.rd 116917561 239447164927 3082971134 [4789,11] (.br 4295032831 (.rd 4295032831 109247427430000 10924742743 [29,13,204331,13807,241,61] (.rd 607 20367540223 10924742743 [] (.rd 2147477503 70368542818303 10924742743 [] cE4_241))) (.bp 607 5090952703 [16381] (.rd 5090952703 78164363970000 7816436397 [13,6701] (.rd 2147477503 70368542818303 7816436397 [] (.br 17180131327 (.rd 17180131327 143412835240000 14341283524 [293,13,11] (.udf 84 4)) (.udf 84 4)))) (.rd 607 10183925503 3082971134 [] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4421482905 [83,23] (.udf 84 4)) (.rd 607 20367540223 3082971134 [] (.udf 84 4))))))))))

private def cE4_243 : Cert :=
  (.rd 2147483647 175188374000000 17518837400 [] (.rd 16381 35177828993023 17518837400 [] (.bp 607 20367540223 [] (.dr 34360786951 (.rd 20367540223 1252554750470000 125255475047 [173,11,353] (.rd 3741361951 1252554750470000 125255475047 [11] (.rd 2147483647 1252554750470000 125255475047 [19] (.bp 1048573 274881314803 [] (.rd 274881314803 2301099176680000 230109917668 [11,7331] (.udf 84 4)) (.rd 1048573 4398101036863 125255475047 [13] (.udf 84 4))))))) (.rd 607 81455243263 17518837400 [] (.br 34360786951 (.rd 34360786951 4398180729727 35741767169 [59,37] (.rd 3741361951 357417671690000 35741767169 [] (.rd 2147483647 357417671690000 35741767169 [19] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 63687004100 [] (.udf 84 4)) (.rd 607 43390505343165 35741767169 [11,21521,4597,263,23,19913,29,2255867,2551,19,479,61,13,181,37,107] (.udf 84 4)))))) (.udf 84 4))))))

private def cE4_244 : Cert :=
  (.rd 239447164927 251082381565132783 44964475929661 [] (.rd 34360786951 449644759296610000 44964475929661 [11] (.rd 17180131327 449644759296610000 44964475929661 [11] (.rd 2147483647 449644759296610000 44964475929661 [] (.br 70369817919487 (.rd 607 667423925736223 124546325150143 [73,113,949973,11,29] (.rd 70369817919487 1245463251501430000 124546325150143 [41,13,17] (.udf 84 6))) (.bp 607 83426717723911 [17180131327] (.rd 83426717723911 975304211609500000 97530421160950 [2053,1762517,419,10103,17] (.udf 84 6)) (.rd 607 667423925736223 44964475929661 [73,113,949973,11,29] (.udf 84 6))))))))

private def cE4_245 : Cert :=
  (.rd 34360786951 197368000151790000 19736800015179 [577,11,19,2417,313,96935203,23] (.rd 2079833983 8723589103607743 19736800015179 [193,13] (.rd 1048573 18014621846994943 19736800015179 [13,359,683,479,3546451,4253,13757] (.rd 17180131327 197368000151790000 19736800015179 [13,421] (.rd 4295032831 4503737066323951 19736800015179 [] (.rd 2147483647 197368000151790000 19736800015179 [31,257] (.bp 16381 35177828993023 [1048573] (.rd 35177828993023 449644759296610000 44964475929661 [139,17,13] cE4_244) (.rd 16381 281427731283967 19736800015179 [559201,109,17911,314339,53,443] (.br 70369817919487 (.rd 70369817919487 274302240092890000 27430224009289 [41,13] (.udf 84 6)) (.udf 84 6))))))))))

private def cE4_246 : Cert :=
  (.rd 2147483647 28228621190260000 2822862119026 [] (.br 4398113619967 (.rd 34360786951 78814515177820000 7881451517782 [577,11,19,2417,313,96935203] (.rd 4398113619967 78814515177820000 7881451517782 [2167447,127] (.udf 84 6))) (.bp 34360786951 4398180729727 [] (.rd 4398180729727 78812360180610000 7881236018061 [180797,29,31] (.udf 84 6)) (.rd 34360786951 28228621190260000 2822862119026 [577,11,19,2417,313] (.udf 84 6)))))

private def cE4_247 : Cert :=
  (.rd 274881314803 9007310923464703 1697736008234 [11,7331] (.rd 16381 281427731283967 1697736008234 [559201,109,17911,314339,53,443,43,93179] (.rd 17180131327 16977360082340000 1697736008234 [] (.rd 4295032831 4503737066323951 1697736008234 [] (.rd 2147483647 16977360082340000 1697736008234 [] (.bp 2079833983 4259499997183 [] (.rd 4259499997183 28228621190260000 2822862119026 [67,13] (.rd 17180131327 28228621190260000 2822862119026 [421] cE4_246)) (.rd 2079833983 8723589103607743 1697736008234 [193,13] (.br 4398113619967 (.rd 4398113619967 27651080458080000 2765108045808 [2167447,127] (.rd 17180131327 27651080458080000 2765108045808 [421] (.rd 2147483647 27651080458080000 2765108045808 [] (.bp 34360786951 4398180729727 [] (.rd 4398180729727 74469710028440000 7446971002844 [180797,29,31] (.udf 84 6)) (.rd 34360786951 27651080458080000 2765108045808 [577,11,19,2417,313] (.udf 84 6)))))) (.udf 84 6)))))))))

private def cE4_248 : Cert :=
  (.rd 34360786951 4398180729727 236577008973 [37] (.rd 607 83426717723911 236577008973 [11,21521,3049,4597,263,23,19913,13,83,29,2255867,2551,19,479,31,181,37,107] (.rd 17180131327 2365770089730000 236577008973 [] (.rd 4295032831 2365770089730000 236577008973 [13,19,53] (.rd 2147483647 2365770089730000 236577008973 [17] (.bp 116917561 239447164927 [] (.dr 4398113619967 (.rd 239447164927 197368000151790000 19736800015179 [23,1187,47] cE4_245)) (.rd 116917561 245193896886271 236577008973 [13,101,59,11,41] (.bp 1048573 274881314803 [] cE4_247 (.rd 1048573 4398101036863 236577008973 [13] (.udf 84 6))))))))))

private def cE4_249 : Cert :=
  (.rd 2147483647 109245837390000 10924583739 [] (.rd 16381 35177828993023 10924583739 [] (.br 17180131327 (.rd 607 81455243263 30003094161 [] (.rd 17180131327 300030941610000 30003094161 [293,13,11] (.rd 4295032831 300030941610000 30003094161 [109] (.rd 2147483647 300030941610000 30003094161 [19] (.br 34360786951 cE4_248 (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 47498683266 [] (.udf 84 4)) (.rd 607 36423756311453 30003094161 [11,21521,4597,23,13,29,2255867,19,31,61,181,37,107] (.udf 84 4)))))))) (.bp 607 20367540223 [] (.rd 20367540223 235632663440000 23563266344 [173,11] (.rd 4295032831 235632663440000 23563266344 [109] (.rd 2147483647 235632663440000 23563266344 [] (.br 34360786951 (.rd 34360786951 4398180729727 74985027045 [37] (.rd 20367540223 749850270450000 74985027045 [353] (.rd 4295032831 749850270450000 74985027045 [13] (.rd 2147483647 749850270450000 74985027045 [19] (.bp 116917561 239447164927 [] (.rd 239447164927 7662309277663 109173773180 [6133] (.udf 84 6)) (.rd 116917561 245193896886271 74985027045 [13,101,59,11,41] (.udf 84 6))))))) (.udf 84 4))))) (.rd 607 81455243263 10924583739 [] (.br 34360786951 (.rd 34360786951 4398180729727 16016984107 [59,37] (.udf 84 6)) (.udf 84 4)))))))

private def cE4_250 : Cert :=
  (.rd 3741361951 283431059340000 28343105934 [673] (.br 34360786951 (.rd 34360786951 4398180729727 161838326392 [37] (.rd 17180131327 1618383263920000 161838326392 [] (.rd 5090952703 1618383263920000 161838326392 [61] (.rd 4295032831 1618383263920000 161838326392 [13,53] (.rd 3741361951 1618383263920000 161838326392 [11] (.bp 1048573 274881314803 [] (.rd 274881314803 3935346417250000 393534641725 [11,7331] (.udf 84 6)) (.rd 1048573 4398101036863 161838326392 [13] (.udf 84 6)))))))) (.udf 84 4)))

private def cE4_251 : Cert :=
  (.bp 607 5090952703 [16381] (.rd 5090952703 106964774800000 10696477480 [13,6701] (.rd 4295032831 106964774800000 10696477480 [61] (.rd 3741361951 106964774800000 10696477480 [] (.br 17180131327 (.rd 17180131327 283431059340000 28343105934 [293,13,11] (.rd 5090952703 283431059340000 28343105934 [13] (.rd 4295032831 283431059340000 28343105934 [109] cE4_250))) (.udf 84 4))))) (.rd 607 10183925503 3449279605 [11] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 5215895099 [83,23] (.udf 84 4)) (.rd 607 20367540223 3449279605 [163] (.udf 84 4)))))

private def cE4_252 : Cert :=
  (.br 2147483647 (.rd 2147483647 30829584710000 3082958471 [9241,17] (.rd 16381 30829584710000 3082958471 [11,17] (.bp 116917561 3741361951 [] (.dr 4295032831 (.dr 17180131327 (.rd 3741361951 175188374000000 17518837400 [21647,971,11,311,13,137,673] (.rd 607 20367540223 17518837400 [163] cE4_243)))) (.rd 116917561 239447164927 3082958471 [4789,11] (.br 4295032831 (.rd 4295032831 109245837390000 10924583739 [29,13,204331,13807,241,61] (.rd 607 20367540223 10924583739 [163] cE4_249)) (.bp 607 5090952703 [16381] (.rd 5090952703 78163550010000 7816355001 [13,6701] (.rd 2147483647 78163550010000 7816355001 [] (.br 17180131327 (.rd 17180131327 143410095170000 14341009517 [293,13,11] (.rd 5090952703 143410095170000 14341009517 [] (.rd 2147483647 143410095170000 14341009517 [] (.br 34360786951 (.rd 34360786951 4398180729727 24614078469 [59,37] (.udf 84 6)) (.udf 84 4))))) (.udf 84 4)))) (.rd 607 10183925503 3082958471 [11] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4421456860 [83,23] (.udf 84 4)) (.rd 607 20367540223 3082958471 [163] (.udf 84 4)))))))))) (.bp 116917561 3741361951 [] (.rd 3741361951 19129870170000 1912987017 [41,21647,971,11,311,13] (.rd 16381 19129870170000 1912987017 [11] (.br 4295032831 (.rd 4295032831 34492796050000 3449279605 [19,29,13,204331,13807,241] (.rd 3741361951 34492796050000 3449279605 [137] (.rd 16381 34492796050000 3449279605 [] cE4_251))) (.bp 607 5090952703 [16381] (.rd 5090952703 30645159160000 3064515916 [13,6701] (.udf 84 4)) (.rd 607 10183925503 1912987017 [11] (.udf 84 4)))))) (.rd 116917561 239447164927 1265782653 [4789,11] (.br 4295032831 (.rd 4295032831 17946943080000 1794694308 [19,29,13,204331,13807,241] (.rd 16381 17946943080000 1794694308 [11,17] (.bp 607 5090952703 [16381] (.rd 5090952703 27718409010000 2771840901 [13,6701] (.udf 84 4)) (.rd 607 10183925503 1794694308 [11] (.udf 84 4))))) (.udf 84 4)))))

private def cE4_253 : Cert :=
  (.rd 17180131327 5737408606480000 573740860648 [] (.rd 3741361951 5737408606480000 573740860648 [10928639,11,1493771] (.rd 2147483647 5737408606480000 573740860648 [17] (.rd 16248703 2180863999606783 573740860648 [163] (.bp 81455243263 651641946103 [] (.dr 4398113619967 (.rd 651641946103 47993376318680000 4799337631868 [29,19] (.udf 84 4))) (.rd 81455243263 5737408606480000 573740860648 [331,19477] (.udf 84 4)))))))

private def cE4_254 : Cert :=
  (.rd 17180131327 713285703250000 71328570325 [13,11] (.rd 607 81455243263 71328570325 [11] (.rd 3741361951 713285703250000 71328570325 [11] (.rd 2147483647 713285703250000 71328570325 [19] (.rd 16248703 713285703250000 71328570325 [] (.rd 16381 281427731283967 71328570325 [17911,59] (.bp 607 81455243263 [16381] (.rd 81455243263 651641946103 573740860648 [] cE4_253) (.rd 607 1262459228287 71328570325 [11,83] (.udf 84 4)))))))))

private def cE4_255 : Cert :=
  (.rd 3741361951 138453528600000 13845352860 [21647,971,11,311,13,137,673] (.rd 607 20367540223 13845352860 [587] (.rd 2147483647 138453528600000 13845352860 [] (.rd 2147477503 70368542818303 13845352860 [] (.rd 16248703 138453528600000 13845352860 [13] (.rd 16381 138453528600000 13845352860 [559201,109,31,53,29] (.br 17180131327 (.dr 34360786951 cE4_254) (.bp 607 20367540223 [] (.dr 34360786951 (.rd 20367540223 432363815370000 43236381537 [173,11] (.udf 84 4))) (.rd 607 81455243263 13845352860 [11] (.br 34360786951 (.rd 34360786951 4398180729727 23189234885 [59,37] (.udf 84 4)) (.udf 84 4)))))))))))

private def cE4_256 : Cert :=
  (.dr 17180131327 (.dr 34360786951 (.rd 10183925503 20856679430143 117817645971 [23] (.rd 4295032831 1178176459710000 117817645971 [109,13,53] (.rd 2147483647 1178176459710000 117817645971 [19] (.rd 16248703 1178176459710000 117817645971 [163] (.rd 16381 281427731283967 117817645971 [17911,314339,59,93179] (.bp 116917561 239447164927 [] (.rd 239447164927 7662309277663 231942883177 [6133] (.udf 84 4)) (.rd 116917561 245193896886271 117817645971 [13,101,59,11,41] (.udf 84 4))))))))))

private def cE4_257 : Cert :=
  (.rd 81455243263 651641946103 140939163563 [] (.rd 17180131327 1409391635630000 140939163563 [] (.rd 4295032831 1409391635630000 140939163563 [13,53] (.rd 2147483647 1409391635630000 140939163563 [] (.rd 16248703 1409391635630000 140939163563 [163] (.bp 116917561 239447164927 [] (.rd 239447164927 7662309277663 342586213050 [6133] (.rd 17180131327 3425862130500000 342586213050 [] (.rd 4295032831 3425862130500000 342586213050 [19] (.rd 2147483647 3425862130500000 342586213050 [17] (.rd 16248703 2180863999606783 342586213050 [] (.bp 81455243263 651641946103 [] (.rd 651641946103 7223407389180000 722340738918 [29,19] (.udf 84 6)) (.rd 81455243263 3425862130500000 342586213050 [331,19477] (.udf 84 6)))))))) (.rd 116917561 245193896886271 140939163563 [13,101,59,11,41] (.udf 84 6))))))))

private def cE4_258 : Cert :=
  (.br 34360786951 (.rd 34360786951 4398180729727 51621054761 [59,37] (.rd 17180131327 516210547610000 51621054761 [] (.rd 4295032831 516210547610000 51621054761 [] (.rd 2147483647 516210547610000 51621054761 [19] (.rd 16248703 516210547610000 51621054761 [] (.rd 16381 281427731283967 51621054761 [59,93179] (.bp 607 81455243263 [16381] cE4_257 (.rd 607 1262459228287 51621054761 [11,83] (.udf 84 6))))))))) (.udf 84 4))

private def cE4_259 : Cert :=
  (.rd 607 20367540223 9373682805 [587] (.br 17180131327 (.rd 607 81455243263 20629240192 [11] (.rd 17180131327 206292401920000 20629240192 [293,13,11] (.rd 4295032831 206292401920000 20629240192 [109] (.rd 2147483647 206292401920000 20629240192 [] (.rd 16248703 206292401920000 20629240192 [] (.rd 16381 206292401920000 20629240192 [17911,314339] cE4_258)))))) (.bp 607 20367540223 [] (.rd 20367540223 173659575810000 17365957581 [173,11] (.rd 4295032831 173659575810000 17365957581 [109] (.rd 2147483647 173659575810000 17365957581 [] (.rd 16248703 173659575810000 17365957581 [] (.rd 16381 173659575810000 17365957581 [17911,314339] (.br 34360786951 (.rd 34360786951 4398180729727 35111147963 [59,37] (.udf 84 6)) (.udf 84 4))))))) (.rd 607 81455243263 9373682805 [11] (.udf 84 4)))))

private def cE4_260 : Cert :=
  (.br 4295032831 (.rd 4295032831 93736828050000 9373682805 [29,13,204331,13807,241,61] (.rd 607 10183925503 9373682805 [] (.rd 2147483647 93736828050000 9373682805 [] (.rd 2147477503 70368542818303 9373682805 [] (.rd 16248703 93736828050000 9373682805 [13] (.rd 16381 93736828050000 9373682805 [559201,109,53,43,29] (.bp 607 10183925503 [] cE4_256 cE4_259))))))) (.bp 607 5090952703 [16381] (.rd 5090952703 69890062580000 6989006258 [13,6701] (.rd 2147483647 69890062580000 6989006258 [] (.rd 2147477503 69890062580000 6989006258 [] (.rd 16248703 69890062580000 6989006258 [13] (.br 17180131327 (.rd 17180131327 117820205860000 11782020586 [293,13] (.udf 84 4)) (.udf 84 4)))))) (.rd 607 10183925503 2945432217 [] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4143964923 [83,23] (.udf 84 4)) (.rd 607 20367540223 2945432217 [587] (.udf 84 4))))))

private def cE4_261 : Cert :=
  (.rd 3741361951 92052459310000 9205245931 [] (.rd 2147477503 70368542818303 9205245931 [] (.rd 16248703 92052459310000 9205245931 [13] (.br 17180131327 (.rd 17180131327 198306716840000 19830671684 [293,13,11] (.rd 5090952703 198306716840000 19830671684 [13] (.rd 4295032831 198306716840000 19830671684 [109] (.rd 3741361951 198306716840000 19830671684 [673] (.rd 16248703 198306716840000 19830671684 [] (.br 34360786951 (.rd 34360786951 4398180729727 46895531954 [59,37] (.udf 84 6)) (.udf 84 4))))))) (.udf 84 4)))))

private def cE4_262 : Cert :=
  (.rd 4295032831 32780372500000 3278037250 [19,29,13,204331,13807,241] (.rd 3741361951 32780372500000 3278037250 [137] (.rd 2147477503 32780372500000 3278037250 [] (.rd 16248703 32780372500000 3278037250 [] (.rd 16381 32780372500000 3278037250 [] (.bp 607 5090952703 [16381] (.rd 5090952703 92052459310000 9205245931 [13,6701] (.rd 4295032831 92052459310000 9205245931 [61] cE4_261)) (.rd 607 10183925503 3278037250 [] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4834032340 [83,23] (.udf 84 4)) (.rd 607 20367540223 3278037250 [587] (.udf 84 4))))))))))

private def cE4_263 : Cert :=
  (.rd 16381 12419736920000 1241973692 [11] (.br 2147483647 (.rd 2147483647 29454322170000 2945432217 [9241,17] (.rd 2147477503 29454322170000 2945432217 [] (.rd 16248703 29454322170000 2945432217 [] (.rd 16381 29454322170000 2945432217 [11,17] (.bp 116917561 3741361951 [] (.dr 4295032831 cE4_255) (.rd 116917561 239447164927 2945432217 [4789,11] cE4_260)))))) (.bp 116917561 3741361951 [] (.rd 3741361951 18591241680000 1859124168 [41,21647,971,11,311,13] (.rd 2147477503 18591241680000 1859124168 [] (.rd 16248703 18591241680000 1859124168 [] (.rd 16381 18591241680000 1859124168 [11] (.br 4295032831 cE4_262 (.bp 607 5090952703 [16381] (.rd 5090952703 29285938600000 2928593860 [13,6701] (.udf 84 4)) (.rd 607 10183925503 1859124168 [] (.udf 84 4)))))))) (.rd 116917561 239447164927 1241973692 [4789,11] (.br 4295032831 (.rd 4295032831 17472042110000 1747204211 [19,29,13,204331,13807,241] (.rd 2147477503 17472042110000 1747204211 [] (.rd 16248703 17472042110000 1747204211 [] (.rd 16381 17472042110000 1747204211 [17] (.bp 607 5090952703 [16381] (.rd 5090952703 26601683770000 2660168377 [13,6701] (.udf 84 4)) (.rd 607 10183925503 1747204211 [] (.udf 84 4))))))) (.udf 84 4))))))

private def cE4_264 : Cert :=
  (.rd 4295032831 92051330410000 9205133041 [61] (.rd 3741361951 92051330410000 9205133041 [] (.rd 2147483647 92051330410000 9205133041 [] (.rd 16248703 92051330410000 9205133041 [13] (.br 17180131327 (.rd 17180131327 198301477740000 19830147774 [293,13,11] (.rd 5090952703 198301477740000 19830147774 [13] (.rd 4295032831 198301477740000 19830147774 [109] (.rd 3741361951 198301477740000 19830147774 [673] (.rd 2147483647 198301477740000 19830147774 [] (.rd 16248703 198301477740000 19830147774 [] (.br 34360786951 (.rd 34360786951 4398180729727 46892602217 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.udf 84 4))))))

private def cE4_265 : Cert :=
  (.br 4295032831 (.rd 4295032831 32780229340000 3278022934 [19,29,13,204331,13807,241] (.rd 3741361951 32780229340000 3278022934 [137] (.rd 2147483647 32780229340000 3278022934 [] (.rd 16248703 32780229340000 3278022934 [] (.rd 16381 32780229340000 3278022934 [] (.bp 607 5090952703 [16381] (.rd 5090952703 92051330410000 9205133041 [13,6701] cE4_264) (.rd 607 10183925503 3278022934 [11] (.bp 607 10183925503 [] (.rd 10183925503 20856679430143 4834001208 [83,23] (.udf 84 4)) (.rd 607 20367540223 3278022934 [587,163] (.udf 84 4)))))))))) (.bp 607 5090952703 [16381] (.rd 5090952703 29285824340000 2928582434 [13,6701] (.udf 84 4)) (.rd 607 10183925503 1859119563 [11] (.udf 84 4))))

private def cE4_266 : Cert :=
  (.rd 2147483647 12419716370000 1241971637 [9241,17] (.rd 16248703 12419716370000 1241971637 [23] (.rd 16381 12419716370000 1241971637 [11] (.bp 116917561 3741361951 [] (.rd 3741361951 18591195630000 1859119563 [41,21647,971,11,311,13] (.rd 2147483647 18591195630000 1859119563 [17] (.rd 16248703 18591195630000 1859119563 [] (.rd 16381 18591195630000 1859119563 [11] cE4_265)))) (.rd 116917561 239447164927 1241971637 [4789,11] (.br 4295032831 (.rd 4295032831 17472001440000 1747200144 [19,29,13,204331,13807,241] (.rd 2147483647 17472001440000 1747200144 [] (.rd 16248703 17472001440000 1747200144 [] (.rd 16381 17472001440000 1747200144 [17] (.bp 607 5090952703 [16381] (.rd 5090952703 26601589490000 2660158949 [13,6701] (.udf 84 4)) (.rd 607 10183925503 1747200144 [11] (.udf 84 4))))))) (.udf 84 4)))))))

private def cE4_267 : Cert :=
  (.br 1073758207 (.dr 2147483647 (.rd 1073758207 29452973810000 2945297381 [17,257] (.rd 16248703 29452973810000 2945297381 [3697,23,41] (.rd 1048573 274881314803 2945297381 [] (.rd 607 5090952703 2945297381 [] (.rd 16381 29452973810000 2945297381 [11,17] (.bp 116917561 3741361951 [] cE4_224 cE4_231))))))) (.bp 607 1272971263 [] (.rd 1272971263 20607128620000 2060712862 [13,4729] (.rd 16381 20607128620000 2060712862 [11,17] (.bp 16248703 2079833983 [] (.dr 2147483647 (.dr 4295032831 (.dr 17180131327 cE4_236))) (.rd 16248703 20607128620000 2060712862 [3697,23,41] (.bp 1048573 2147477503 [] (.dr 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 2147477503 70368542818303 51003893488 [1511,11] (.rd 116917561 239447164927 51003893488 [11] (.udf 84 4))))))) (.rd 1048573 274881314803 2060712862 [] cE4_237)))))) (.rd 607 5090952703 786885667 [] (.bp 16248703 2079833983 [] (.rd 2079833983 4259499997183 1265782653 [11,13] (.rd 16381 12657826530000 1265782653 [11] (.bp 1048573 2147477503 [] (.dr 2147483647 cE4_242) (.rd 1048573 274881314803 1265782653 [] cE4_252)))) (.rd 16248703 7868856670000 786885667 [3697,41] (.bp 1048573 2147477503 [] (.rd 2147477503 12419736920000 1241973692 [29,1511,11] (.rd 16248703 12419736920000 1241973692 [23] cE4_263)) (.rd 1048573 274881314803 786885667 [] (.br 2147483647 cE4_266 (.bp 116917561 3741361951 [] (.rd 3741361951 9964622530000 996462253 [41,21647,971,11,311,13] (.rd 16248703 9964622530000 996462253 [23] (.rd 16381 9964622530000 996462253 [11] (.br 4295032831 (.rd 4295032831 12974826480000 1297482648 [19,29,13,204331,13807,241] (.udf 84 4)) (.udf 84 4))))) (.rd 116917561 239447164927 786885667 [4789,11] (.udf 79 4)))))))))))

private def cE4_268 : Cert :=
  (.bp 607 318246457 [262147] (.rd 318246457 1496636560000 149663656 [37,193] (.rd 16381 1496636560000 149663656 [13] (.bp 223 467579263 [16381] (.rd 467579263 957602330623 220120121 [37] (.rd 318246457 2201201210000 220120121 [] (.br 1073758207 (.rd 1073758207 2768805540000 276880554 [17,257] (.udf 84 4)) (.udf 84 4)))) (.rd 223 7482616927 149663656 [13,17,19,6917] (.udf 79 4))))) (.rd 607 1272971263 101792902 [11,53] (.bp 223 467579263 [16381] (.rd 467579263 957602330623 130120352 [37] (.udf 84 4)) (.rd 223 7482616927 101792902 [13,17,19,6917,11,73,23,29] (.udf 78 4)))))

private def cE4_269 : Cert :=
  (.rd 607 318184543 101792902 [] (.rd 223 116916223 101792902 [] (.bp 223 116916223 [] (.rd 116916223 7869462790000 786946279 [17,19] (.rd 607 1272971263 786946279 [53] (.rd 16381 2198645763583 786946279 [13,11] (.br 1073758207 (.dr 2147483647 cE4_12) (.bp 607 1272971263 [] cE4_15 cE4_221))))) (.rd 223 116917561 101792902 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 786885667 [79] (.rd 607 1272971263 786885667 [53] (.rd 16381 7868856670000 786885667 [13,31,11] cE4_267))) (.rd 223 467579263 101792902 [] (.bp 607 318184543 [16381] (.rd 223 7482616927 149677352 [13,17,19,6917,11,73] (.rd 318184543 2545476343 149677352 [] (.udf 83 4))) (.rd 607 318246457 101792902 [] cE4_268))))))))

private def cE4_270 : Cert :=
  (.rd 223 69304831 14012031 [839,59] (.bp 607 19886533 [16381] (.rd 19886533 2545476223 47433932 [11] (.rd 223 116916223 47433932 [] (.bp 223 116916223 [] (.rd 116916223 798159650000 79815965 [17] (.bp 126943 259979263 [] (.rd 259979263 33277345663 115176043 [4021] (.udf 84 4)) (.rd 126943 4159668223 79815965 [] (.udf 84 4)))) (.rd 223 116917561 47433932 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 79815342 [13,79] (.bp 126943 259979263 [] (.rd 259979263 33277345663 115174745 [4021] (.udf 84 4)) (.rd 126943 4159668223 79815342 [] (.udf 73 4)))) (.rd 223 7482616927 47433932 [13,17,6917,11,73,3041,197] (.udf 72 4))))))) (.rd 607 318184543 14012031 [23] (.bp 16381 33548287 [] (.rd 33548287 240619110000 24061911 [397,1483,23] (.rd 607 318246457 24061911 [] (.bp 223 69304831 [607] (.udf 84 4) (.rd 223 116916223 24061911 [] (.udf 82 4))))) (.rd 16381 140120310000 14012031 [1381,7247,11,19,31,37,1193] (.udf 71 4))))))

private def cE4_271 : Cert :=
  (.br 524287 (.rd 262147 9755680000 975568 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 14012031 [13] (.rd 262147 34360131583 14012031 [] (.bp 126943 16248703 [] (.rd 16248703 2079833983 101792902 [2239] (.rd 16381 1017929020000 101792902 [1381,7247,11,19,18719,31,37,148139,1193] cE4_269)) (.rd 126943 259979263 14012031 [] (.bp 223 17326207 [607] (.rd 17326207 732536100000 73253610 [307,59,43] (.rd 16381 732536100000 73253610 [1381,7247,11,19,18719,31,37,148139,195743,1193,67] (.udf 78 4))) cE4_270))))) (.rd 524287 16777183 975568 [] (.udf 70 4)))) (.udf 51 4))

private def cE4_272 : Cert :=
  (.dr 17180131327 (.dr 34360786951 (.rd 1073733343 35184094183423 41118626822 [17] (.rd 19886533 411186268220000 41118626822 [43,31,143333,1478759] (.rd 1048573 274881314803 41118626822 [] (.rd 262147 140738696310271 41118626822 [11,31,306253,2503,19,127] (.rd 3967 133110050911 41118626822 [11] (.rd 223 119723583487 41118626822 [17] (.bp 223 119723583487 [262147] (.rd 119723583487 626279761480000 62627976148 [19,11] (.rd 19886533 626279761480000 62627976148 [] (.bp 3967 133110050911 [1048573] (.udf 84 4) (.rd 3967 2524476045151 62627976148 [19,523,73,43,31] (.udf 84 4))))) (.rd 223 7420885338343 41118626822 [17,12497,19,107,2857,11,13,41,683,197,173617,641,239,193] (.udf 84 4)))))))))))

private def cE4_273 : Cert :=
  (.rd 223 119723583487 41082196725 [37,17] (.rd 33554167 410821967250000 41082196725 [73523,277] (.bp 223 119723583487 [262147] (.rd 119723583487 625435030070000 62543503007 [19,11] (.rd 1073758207 625435030070000 62543503007 [] (.rd 33554167 625435030070000 62543503007 [] (.rd 19886533 625435030070000 62543503007 [] (.bp 3967 133110050911 [1048573] (.udf 84 4) (.rd 3967 2524476045151 62543503007 [19,523,13,73,43,31] (.udf 84 4))))))) (.rd 223 7420885338343 41082196725 [17,12497,19,283369,29,1601,61,13,41,11,683,197,173617,641,239,193] (.udf 84 4)))))

private def cE4_274 : Cert :=
  (.rd 33554167 92266799660000 9226679966 [73523] (.rd 19886533 92266799660000 9226679966 [1478759] (.br 17180131327 (.rd 17180131327 199304133910000 19930413391 [293,13,11] (.rd 7482616927 199304133910000 19930413391 [] (.rd 4295032831 199304133910000 19930413391 [109] (.rd 2079874297 199304133910000 19930413391 [] (.rd 33554167 199304133910000 19930413391 [] (.rd 19886533 199304133910000 19930413391 [] (.br 34360786951 (.rd 34360786951 4398180729727 47457169805 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.udf 84 4))))

private def cE4_275 : Cert :=
  (.rd 4295032831 41318142910000 4131814291 [19,29,13,204331,13807,241,61] (.rd 2079874297 41318142910000 4131814291 [] (.rd 33554167 41318142910000 4131814291 [277] (.rd 19886533 41318142910000 4131814291 [] (.bp 223 7482616927 [1048573] (.rd 7482616927 92266799660000 9226679966 [19,84463,16381] (.rd 4295032831 92266799660000 9226679966 [] (.rd 2079874297 92266799660000 9226679966 [] cE4_274))) (.rd 223 35477574871 4131814291 [439,61,73] (.udf 84 4)))))))

private def cE4_276 : Cert :=
  (.rd 2079874297 21059214410000 2105921441 [29,563] (.rd 33554167 21059214410000 2105921441 [] (.bp 1048573 2147477503 [] (.dr 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 2147477503 70368542818303 108826934587 [1511,11] (.rd 19886533 1088269345870000 108826934587 [43,31,143333,1478759] (.rd 223 15324322285567 108826934587 [17,13,12497,19,11,1307,109,1601,61,413653] (.udf 84 4)))))))) (.rd 1048573 274881314803 2105921441 [] (.br 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 2147483647 1088111583820000 108811158382 [17,19] (.rd 19886533 1088111583820000 108811158382 [43,31,143333,1478759] (.rd 223 15324322285567 108811158382 [17,13,12497,19,3541,1307,11,109,1601,61,413653,41,53] (.udf 84 4))))))) (.bp 19886533 2545476223 [] (.dr 4295032831 (.rd 2545476223 121954604230000 12195460423 [953,19,1283,89] (.rd 223 5439175348657 12195460423 [439,17,12497,19,9029,1307,11,37,1601,61,73,41] (.rd 2079874297 121954604230000 12195460423 [] (.rd 33554167 121954604230000 12195460423 [73523,277] (.br 17180131327 (.dr 34360786951 (.rd 17180131327 420327872500000 42032787250 [13,11] (.udf 84 4))) (.udf 84 4))))))) (.rd 19886533 21059214410000 2105921441 [43,31,143333] (.br 4295032831 cE4_275 (.udf 84 4)))))))))

private def cE4_277 : Cert :=
  (.rd 2545476223 256893618050000 25689361805 [] (.rd 33554167 256893618050000 25689361805 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 101800632983 [11] (.rd 223 15324322285567 101800632983 [17,13,12497,19,97,9029,11,1601,61,197,173617,641,239] (.udf 84 4)))) (.rd 262147 70368993732391 25689361805 [11,31,306253,13] (.br 34360786951 (.rd 34360786951 4398180729727 101794880654 [37] (.rd 17180131327 1017948806540000 101794880654 [] (.rd 2545476223 1017948806540000 101794880654 [] (.rd 33554167 1017948806540000 101794880654 [] (.bp 223 119723583487 [262147] (.rd 119723583487 6797618325030000 679761832503 [19,11] (.udf 84 6)) (.rd 223 15324322285567 101794880654 [17,13,12497,19,97,9029,11,1601,61,683,239,197,173617,641,193] (.udf 84 6))))))) (.udf 84 4))))))

private def cE4_278 : Cert :=
  (.rd 2545476223 102951207790000 10295120779 [953,19,1283,89] (.rd 3967 81681488260585 10295120779 [19,523,11,23,203821,13,1759,1117,64231,211,17,131041] (.rd 223 119723583487 10295120779 [439,37,19,11] (.rd 2147477503 70368542818303 10295120779 [] (.rd 33554167 102951207790000 10295120779 [73523,277] (.br 17180131327 (.rd 17180131327 256893618050000 25689361805 [293,13,11] (.rd 3967 136306641993727 25689361805 [] cE4_277)) (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 14699420146 [11] (.rd 223 6555941385115 14699420146 [17,12497,19,9029,11,1601,61,197,173617,641,239] (.udf 84 4))) (.rd 262147 70368993732391 10295120779 [11,31,306253,13] (.udf 84 4)))))))))

private def cE4_279 : Cert :=
  (.rd 4295032831 596592098450000 59659209845 [13,204331,13807,241,61,109] (.rd 262147 70368993732391 59659209845 [11,31,306253,13,19] (.rd 223 119723583487 59659209845 [37] (.rd 4159764463 596592098450000 59659209845 [] (.rd 2147477503 70368542818303 59659209845 [] (.rd 33554167 596592098450000 59659209845 [73523] (.rd 19886533 596592098450000 59659209845 [1478759] (.bp 223 119723583487 [262147] (.rd 119723583487 1189159889230000 118915988923 [19,11] (.udf 84 4)) (.rd 223 15324322285567 59659209845 [17,13,12497,19,1327,53,11,1601,61,413653,683,239] (.udf 84 4))))))))))

private def cE4_280 : Cert :=
  (.rd 4159764463 86245714210000 8624571421 [] (.rd 2147477503 70368542818303 8624571421 [] (.rd 33554167 86245714210000 8624571421 [73523] (.rd 19886533 86245714210000 8624571421 [1478759] (.br 17180131327 (.rd 17180131327 173187110220000 17318711022 [293,13,11] (.rd 7482723967 173187110220000 17318711022 [] (.rd 4159764463 173187110220000 17318711022 [] (.rd 33554167 173187110220000 17318711022 [] (.rd 19886533 173187110220000 17318711022 [] (.br 34360786951 (.rd 34360786951 4398180729727 34918547609 [59,37] (.udf 84 6)) (.udf 84 4))))))) (.udf 84 4))))))

private def cE4_281 : Cert :=
  (.bp 3967 4159764463 [] (.rd 4159764463 40065874330000 4006587433 [11,19] (.rd 2147477503 40065874330000 4006587433 [] (.rd 33554167 40065874330000 4006587433 [277] (.rd 19886533 40065874330000 4006587433 [] (.br 4295032831 (.dr 17180131327 (.dr 34360786951 cE4_279)) (.bp 223 7482723967 [262147] (.rd 7482723967 86245714210000 8624571421 [103,447263,2087,4014497] cE4_280) (.rd 223 35477574871 4006587433 [439,61,19] (.br 17180131327 (.rd 17180131327 52251466140000 5225146614 [293,13] (.udf 84 4)) (.udf 84 4))))))))) (.rd 3967 2524476045151 2040869685 [353,19,523,11,13,73,43,7027,1117,64231,211] (.br 4295032831 (.rd 4295032831 38886281660000 3888628166 [19,29,13,204331,13807,241,61] (.rd 2147477503 38886281660000 3888628166 [] (.rd 33554167 38886281660000 3888628166 [277] (.rd 19886533 38886281660000 3888628166 [] (.bp 223 7482723967 [262147] (.rd 7482723967 80959253140000 8095925314 [103,447263,2087,4014497] (.rd 4295032831 80959253140000 8095925314 [] (.rd 2147477503 70368542818303 8095925314 [] (.rd 33554167 80959253140000 8095925314 [73523] (.rd 19886533 80959253140000 8095925314 [] (.br 17180131327 (.rd 17180131327 153110860670000 15311086067 [293,13,11] (.udf 84 4)) (.udf 84 4))))))) (.rd 223 35477574871 3888628166 [439,61,19,11] (.br 17180131327 (.rd 17180131327 50263045320000 5026304532 [293,13] (.udf 84 4)) (.udf 84 4)))))))) (.bp 223 7482723967 [262147] (.udf 84 4) (.rd 223 35477574871 2040869685 [439,61,19,11] (.udf 84 4))))))

private def cE4_282 : Cert :=
  (.rd 2147483647 1017810772660000 101781077266 [19] (.rd 33554167 1017810772660000 101781077266 [] (.bp 223 119723583487 [262147] (.rd 119723583487 6791467786550000 679146778655 [19,11] (.rd 1048573 4398101036863 679146778655 [] (.rd 3967 136307161948417 679146778655 [523,11,23,13,1759,31,41,79,31723] (.udf 84 6)))) (.rd 223 7420885338343 101781077266 [17,12497,19,9029,13,3541,1601,61,41,11,683,197,173617,641,239,193] (.bp 3967 133110050911 [1048573] (.rd 133110050911 4324458416630000 432445841663 [895861,31,13,11,37,47] (.udf 84 6)) (.rd 3967 136306641993727 101781077266 [19,523,11,23,13,1759,31,41,79,31723,1117,64231,211,17,131041] (.udf 84 6)))))))

private def cE4_283 : Cert :=
  (.rd 2147483647 256884826110000 25688482611 [] (.rd 33554167 256884826110000 25688482611 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 101786828035 [11] (.rd 223 7420885338343 101786828035 [17,12497,19,9029,13,3541,1601,61,41,197,173617,641,239] (.rd 17180131327 1017868280350000 101786828035 [] (.rd 2545476223 1017868280350000 101786828035 [] (.rd 2147483647 1017868280350000 101786828035 [19] (.rd 33554167 1017868280350000 101786828035 [] (.bp 3967 133110050911 [1048573] (.rd 133110050911 4325496745740000 432549674574 [895861,31,13,11,37,47] (.udf 84 4)) (.rd 3967 136307161948417 101786828035 [19,523,11,23,13,1759,31,41,79,31723] (.udf 84 4)))))))))) (.rd 262147 70368993732391 25688482611 [11,31,306253,13,127] (.br 34360786951 (.rd 34360786951 4398180729727 101781077266 [37] (.rd 17180131327 1017810772660000 101781077266 [] (.rd 2545476223 1017810772660000 101781077266 [] cE4_282))) (.bp 223 119723583487 [262147] (.rd 119723583487 327060551210000 32706055121 [19,11] (.udf 84 4)) (.rd 223 7420885338343 25688482611 [17,12497,19,9029,13,3541,1601,61,41,11,683,197,173617,641,239,193] (.udf 84 4))))))))

private def cE4_284 : Cert :=
  (.rd 2545476223 102949795740000 10294979574 [953,19,1283,89] (.rd 3967 133110050911 10294979574 [11,150889,17] (.rd 223 119723583487 10294979574 [439,37,73,17,19,11] (.rd 2147483647 102949795740000 10294979574 [] (.rd 33554167 102949795740000 10294979574 [73523,277] (.br 17180131327 (.rd 17180131327 256884826110000 25688482611 [293,13,11] (.rd 2545476223 256884826110000 25688482611 [] cE4_283)) (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 14699132284 [11] (.rd 223 6555812998663 14699132284 [17,12497,19,9029,13,3541,1601,61,41,197,173617,641,239] (.rd 2545476223 146991322840000 14699132284 [] (.rd 2147483647 146991322840000 14699132284 [] (.rd 33554167 146991322840000 14699132284 [] (.br 34360786951 (.rd 34360786951 4398180729727 25688262829 [59,37] (.udf 84 4)) (.udf 84 4))))))) (.rd 262147 70368993732391 10294979574 [11,31,306253,13,127] (.br 34360786951 (.rd 34360786951 4398180729727 14699012348 [59,37] (.udf 84 4)) (.udf 84 4))))))))))

private def cE4_285 : Cert :=
  (.rd 4295032831 596544683730000 59654468373 [13,204331,13807,241,61,109] (.rd 262147 70368993732391 59654468373 [11,31,306253,13,19,127] (.rd 223 119723583487 59654468373 [37,17] (.rd 4159764463 596544683730000 59654468373 [] (.rd 2147483647 596544683730000 59654468373 [19] (.rd 33554167 596544683730000 59654468373 [73523] (.rd 19886533 596544683730000 59654468373 [1478759] (.bp 223 119723583487 [262147] (.rd 119723583487 1188971522400000 118897152240 [19,11] (.udf 84 4)) (.rd 223 15324322285567 59654468373 [17,13,12497,19,1327,53,3541,1601,61,11,413653,41,683,239] (.udf 84 4))))))))))

private def cE4_286 : Cert :=
  (.rd 2147483647 173188848340000 17318884834 [] (.rd 33554167 173188848340000 17318884834 [] (.rd 19886533 173188848340000 17318884834 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 34919931065 [11] (.udf 84 4))) (.rd 262147 70368993732391 17318884834 [11,31,306253,13,19] (.br 34360786951 (.rd 34360786951 4398180729727 34919254194 [59,37] (.udf 84 6)) (.udf 84 4)))))))

private def cE4_287 : Cert :=
  (.rd 4159764463 86246145250000 8624614525 [] (.rd 2147483647 86246145250000 8624614525 [] (.rd 33554167 86246145250000 8624614525 [73523] (.rd 19886533 86246145250000 8624614525 [1478759] (.br 17180131327 (.rd 17180131327 173188848340000 17318884834 [293,13,11] (.rd 7482616927 173188848340000 17318884834 [] (.rd 4159764463 173188848340000 17318884834 [] cE4_286))) (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 11514938257 [11] (.udf 84 4)) (.rd 262147 70368993732391 8624614525 [11,31,306253,13,19] (.udf 84 4))))))))

private def cE4_288 : Cert :=
  (.bp 223 7482723967 [262147] (.rd 7482723967 86244723230000 8624472323 [103,447263,2087,4014497] (.rd 4159764463 86244723230000 8624472323 [] (.rd 2147483647 86244723230000 8624472323 [] (.rd 33554167 86244723230000 8624472323 [73523] (.rd 19886533 86244723230000 8624472323 [1478759] (.br 17180131327 (.rd 17180131327 173183114330000 17318311433 [293,13,11] (.rd 7482723967 173183114330000 17318311433 [] (.rd 4159764463 173183114330000 17318311433 [] (.rd 2147483647 173183114330000 17318311433 [] (.rd 33554167 173183114330000 17318311433 [] (.rd 19886533 173183114330000 17318311433 [] (.br 34360786951 (.rd 34360786951 4398180729727 34916923239 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.udf 84 4))))))) (.rd 223 35477574871 4006566046 [439,61,73,19] (.br 17180131327 (.rd 17180131327 52251102400000 5225110240 [293,13] (.udf 84 4)) (.udf 84 4))))

private def cE4_289 : Cert :=
  (.rd 7482616927 153112219170000 15311221917 [] (.rd 4295032831 153112219170000 15311221917 [109] (.rd 2147483647 153112219170000 15311221917 [] (.rd 33554167 153112219170000 15311221917 [] (.rd 19886533 153112219170000 15311221917 [1478759] (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 27618147651 [11] (.rd 17180131327 276181476510000 27618147651 [] (.rd 7482616927 276181476510000 27618147651 [] (.rd 4295032831 276181476510000 27618147651 [] (.rd 2147483647 276181476510000 27618147651 [] (.rd 33554167 276181476510000 27618147651 [] (.rd 19886533 276181476510000 27618147651 [] (.br 34360786951 (.rd 34360786951 4398180729727 140743297265 [37] (.udf 84 6)) (.udf 84 4))))))))) (.rd 262147 70368993732391 15311221917 [11,31,306253,13,19] (.udf 84 4))))))))

private def cE4_290 : Cert :=
  (.rd 7482616927 80959632960000 8095963296 [19,84463,16381] (.rd 3967 2524476045151 8095963296 [19,523,13,73,43,1117,64231,211] (.rd 4295032831 80959632960000 8095963296 [] (.rd 2147483647 80959632960000 8095963296 [] (.rd 33554167 80959632960000 8095963296 [73523] (.rd 19886533 80959632960000 8095963296 [] (.br 17180131327 (.rd 17180131327 153112219170000 15311221917 [293,13,11] cE4_289) (.udf 84 4))))))))

private def cE4_291 : Cert :=
  (.rd 223 7482723967 3888608020 [] (.bp 223 7482723967 [262147] (.rd 7482723967 80958379930000 8095837993 [103,447263,2087,4014497] (.rd 4295032831 80958379930000 8095837993 [] (.rd 2147483647 80958379930000 8095837993 [] (.rd 33554167 80958379930000 8095837993 [73523] (.rd 19886533 80958379930000 8095837993 [] (.br 17180131327 (.rd 17180131327 153107737500000 15310773750 [293,13,11] (.rd 7482723967 153107737500000 15310773750 [] (.rd 4295032831 153107737500000 15310773750 [109] (.rd 2147483647 153107737500000 15310773750 [] (.rd 33554167 153107737500000 15310773750 [] (.rd 19886533 153107737500000 15310773750 [1478759] (.br 34360786951 (.rd 34360786951 4398180729727 27616266157 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.udf 84 4))))))) (.rd 223 35477574871 3888608020 [439,61,73,19,11] (.br 17180131327 (.rd 17180131327 50262708740000 5026270874 [293,13] (.udf 84 4)) (.udf 84 4)))))

private def cE4_292 : Cert :=
  (.bp 3967 4159764463 [] (.rd 4159764463 40065660460000 4006566046 [11,19] (.rd 2147483647 40065660460000 4006566046 [] (.rd 33554167 40065660460000 4006566046 [277] (.rd 19886533 40065660460000 4006566046 [] (.br 4295032831 (.dr 17180131327 (.dr 34360786951 cE4_285)) (.bp 223 7482616927 [1048573] (.rd 7482616927 86246145250000 8624614525 [19,84463,16381] cE4_287) (.rd 223 7482723967 4006566046 [] cE4_288))))))) (.rd 3967 133110050911 2040864136 [353,11,101,150889,7027,17] (.br 4295032831 (.rd 4295032831 38886080200000 3888608020 [19,29,13,204331,13807,241,61] (.rd 2147483647 38886080200000 3888608020 [] (.rd 33554167 38886080200000 3888608020 [277] (.rd 19886533 38886080200000 3888608020 [] (.bp 223 7482616927 [1048573] cE4_290 cE4_291))))) (.bp 223 7482616927 [1048573] (.rd 7482616927 28062657600000 2806265760 [19,84463] (.udf 84 4)) (.rd 223 7482723967 2040864136 [] (.bp 223 7482723967 [262147] (.udf 84 4) (.rd 223 35477574871 2040864136 [439,61,73,19,11] (.udf 84 4))))))))

private def cE4_293 : Cert :=
  (.rd 33554167 111643658970000 11164365897 [73523,277] (.br 17180131327 (.rd 17180131327 318837684960000 31883768496 [293,13,11] (.rd 4295032831 318837684960000 31883768496 [109] (.rd 4159764463 318837684960000 31883768496 [] (.rd 2545476223 318837684960000 31883768496 [] (.rd 33554167 318837684960000 31883768496 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 442394932566 [11] (.rd 1048573 4398101036863 442394932566 [13] (.rd 223 15324322285567 442394932566 [17,13,12497,19,97,1327,53,9029,61,41] (.udf 84 6))))) (.rd 262147 70368993732391 31883768496 [11,31,306253,13,127] (.br 34360786951 (.rd 34360786951 4398180729727 442286319778 [37] (.rd 1048573 4398101036863 442286319778 [13] (.rd 223 15324322285567 442286319778 [17,13,12497,19,97,1327,53,9029,61,41,11,683,239] (.udf 84 6)))) (.udf 84 6))))))))) (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 16537892582 [11] (.rd 223 7375900091571 16537892582 [17,12497,19,13,9029,1601,61,41] (.rd 4295032831 165378925820000 16537892582 [109] (.rd 4159764463 165378925820000 16537892582 [] (.rd 2545476223 165378925820000 16537892582 [] (.rd 33554167 165378925820000 16537892582 [] (.br 34360786951 (.rd 34360786951 4398180729727 31883429923 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.rd 262147 70368993732391 11164365897 [11,31,306253,13,127] (.udf 84 4)))))

private def cE4_294 : Cert :=
  (.rd 4159764463 31017582840000 3101758284 [11,19] (.rd 2545476223 31017582840000 3101758284 [] (.rd 33554167 31017582840000 3101758284 [] (.br 4295032831 (.rd 4295032831 111643658970000 11164365897 [29,13,204331,13807,241,61] (.rd 223 119723583487 11164365897 [439,37,73,17,19] (.rd 4159764463 111643658970000 11164365897 [] (.rd 2545476223 111643658970000 11164365897 [89] cE4_293)))) (.bp 223 7482616927 [1048573] (.rd 7482616927 52978812900000 5297881290 [19,84463] (.rd 4159764463 52978812900000 5297881290 [] (.rd 2545476223 52978812900000 5297881290 [] (.rd 33554167 52978812900000 5297881290 [277] (.br 17180131327 (.rd 17180131327 76600219680000 7660021968 [293,13] (.udf 84 4)) (.udf 84 4)))))) (.rd 223 7482723967 3101758284 [] (.bp 223 7482723967 [262147] (.rd 7482723967 52978276320000 5297827632 [103,447263,2087] (.udf 84 4)) (.rd 223 119723583487 3101758284 [439,37,73,17,19] (.udf 84 4)))))))))

private def cE4_295 : Cert :=
  (.rd 3967 133110050911 1776842727 [353,11,101,150889,7027,17] (.br 4295032831 (.rd 4295032831 30305884530000 3030588453 [19,29,13,204331,13807,241] (.rd 2545476223 30305884530000 3030588453 [] (.rd 33554167 30305884530000 3030588453 [] (.bp 223 7482616927 [1048573] (.rd 7482616927 50935730940000 5093573094 [19,84463] (.rd 3967 40412408927795 5093573094 [19,523,11,23,13,1759,1117,64231,211,17,131041] (.rd 4295032831 50935730940000 5093573094 [61] (.rd 2545476223 50935730940000 5093573094 [] (.rd 33554167 50935730940000 5093573094 [277] (.br 17180131327 (.rd 17180131327 72401301510000 7240130151 [293,13] (.udf 84 4)) (.udf 84 4))))))) (.rd 223 7482723967 3030588453 [] (.bp 223 7482723967 [262147] (.rd 7482723967 50935234950000 5093523495 [103,447263,2087] (.rd 4295032831 50935234950000 5093523495 [61] (.rd 2545476223 50935234950000 5093523495 [] (.rd 33554167 50935234950000 5093523495 [277] (.br 17180131327 (.rd 17180131327 72400299390000 7240029939 [293,13] (.udf 84 4)) (.udf 84 4)))))) (.rd 223 119723583487 3030588453 [439,37,73,17,19,11] (.udf 84 4)))))))) (.udf 84 4)))

private def cE4_296 : Cert :=
  (.rd 33554167 13981094560000 1398109456 [] (.rd 19886533 13981094560000 1398109456 [] (.br 4295032831 (.rd 4295032831 20728632530000 2072863253 [19,29,13,204331,13807,241] (.rd 4159764463 20728632530000 2072863253 [] (.rd 33554167 20728632530000 2072863253 [] (.rd 19886533 20728632530000 2072863253 [] (.bp 223 7482616927 [1048573] (.rd 7482616927 28671253080000 2867125308 [19,84463] (.udf 84 4)) (.rd 223 7482723967 2072863253 [] (.bp 223 7482723967 [262147] (.udf 84 4) (.rd 223 35477574871 2072863253 [439,61,73,19] (.udf 84 4))))))))) (.udf 84 4))))

private def cE4_297 : Cert :=
  (.rd 3967 4159764463 1046408413 [] (.bp 1048573 2147477503 [] (.rd 2147477503 20408696850000 2040869685 [29,1511,11] (.rd 223 7482723967 2040869685 [] (.rd 33554167 20408696850000 2040869685 [] (.br 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 2147483647 411084456170000 41108445617 [17,19] (.rd 19886533 411084456170000 41108445617 [43,31,143333,1478759] (.rd 262147 70368993732391 41108445617 [11,31,306253,13,19] (.rd 3967 2524476045151 41108445617 [19,523,11,13,73,43,1117,64231,211] (.rd 223 119723583487 41108445617 [37] (.udf 84 4))))))))) (.bp 19886533 2545476223 [] (.dr 4295032831 cE4_278) (.rd 19886533 20408696850000 2040869685 [43,31,143333] cE4_281)))))) (.rd 1048573 274881314803 1046408413 [] (.br 2147483647 (.rd 2147483647 20408641360000 2040864136 [9241,17] (.rd 33554167 20408641360000 2040864136 [] (.bp 19886533 2545476223 [] (.dr 4295032831 cE4_284) (.rd 19886533 20408641360000 2040864136 [43,31,143333] cE4_292)))) (.bp 19886533 2545476223 [] (.rd 2545476223 17768427270000 1776842727 [953,19,1283] (.rd 33554167 17768427270000 1776842727 [] (.bp 3967 4159764463 [] cE4_294 cE4_295))) (.rd 19886533 10464084130000 1046408413 [43,31,143333] (.bp 3967 4159764463 [] (.rd 4159764463 13981094560000 1398109456 [11,19] cE4_296) (.rd 3967 133110050911 1046408413 [353,11,101,150889,7027,17] (.br 4295032831 (.rd 4295032831 13834650950000 1383465095 [19,29,13,204331,13807,241] (.udf 84 4)) (.udf 84 4))))))))))

private def cE4_298 : Cert :=
  (.bp 4194271 33554167 [] (.rd 33554167 1073733343 1046408413 [] (.rd 3967 2079874297 1046408413 [] (.rd 223 7482616927 1046408413 [13,6917,73,43] (.bp 33554167 1073733343 [] (.dr 1073758207 (.dr 2147483647 (.dr 4295032831 cE4_272))) (.rd 33554167 10464084130000 1046408413 [17,79] (.br 1073758207 (.dr 2147483647 (.dr 4295032831 (.dr 17180131327 (.dr 34360786951 (.rd 1073758207 410821967250000 41082196725 [257,83] (.rd 19886533 410821967250000 41082196725 [43,31,143333,1478759] (.rd 1048573 274881314803 41082196725 [] (.rd 262147 70368993732391 41082196725 [11,31,306253,13,19,127] (.rd 3967 133110050911 41082196725 [11] cE4_273))))))))) (.bp 3967 2079874297 [262147] cE4_276 cE4_297))))))) (.rd 4194271 137437872127 32511648 [229,31,43] (.udf 84 4)))

private def cE4_299 : Cert :=
  (.rd 519962623 4159700983 196814357 [] (.rd 33548287 1968143570000 196814357 [] (.bp 33554167 1073733343 [] (.rd 1073733343 2409870700000 240987070 [17] (.rd 33548287 2409870700000 240987070 [] (.br 1073758207 (.rd 1073758207 3107238390000 310723839 [17,257] (.rd 1073733343 3107238390000 310723839 [] (.rd 33548287 3107238390000 310723839 [] (.bp 1048573 2147477503 [] (.rd 2147477503 3632890280000 363289028 [29,1511] (.udf 84 4)) (.rd 1048573 274881314803 310723839 [] (.udf 84 4)))))) (.udf 84 4)))) (.rd 33554167 1968143570000 196814357 [17,79] (.br 1073758207 (.rd 1073758207 2409858180000 240985818 [17,257] (.udf 84 4)) (.udf 84 4))))))

private def cE4_300 : Cert :=
  (.bp 223 116916223 [] (.rd 116916223 776396260000 77639626 [17] (.rd 33548287 776396260000 77639626 [] (.bp 607 318246457 [262147] (.rd 318246457 1026925780000 102692578 [37,193] (.rd 116916223 1026925780000 102692578 [] (.rd 33548287 1026925780000 102692578 [] (.bp 3967 519962623 [] (.rd 519962623 4159700983 127965817 [] (.udf 84 4)) (.rd 3967 4159764463 102692578 [] (.udf 84 4)))))) (.rd 607 1272971263 77639626 [11,53,41] (.udf 84 4))))) (.rd 223 116917561 46656689 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 77639036 [13,79] (.rd 607 1272971263 77639036 [11,53,41] (.udf 84 4))) (.rd 223 452936191 46656689 [] (.udf 84 4)))))

private def cE4_301 : Cert :=
  (.rd 33548287 195176370000 19517637 [397,1483,23] (.bp 4194271 33554167 [] (.rd 33554167 1073733343 46656689 [17] (.rd 33548287 466566890000 46656689 [677] (.bp 223 69304831 [607] (.rd 69304831 8871018367 142772595 [13] (.rd 33548287 1427725950000 142772595 [] (.bp 3967 519962623 [] cE4_299 (.rd 3967 2079874297 142772595 [] (.bp 33554167 1073733343 [] (.rd 1073733343 1646682690000 164668269 [17] (.udf 84 4)) (.rd 33554167 1427725950000 142772595 [17,79] (.udf 84 4))))))) (.rd 223 116916223 46656689 [461] (.bp 607 77055007 [3967] (.rd 223 7482616927 118267450 [13,17,6917,11,73] (.rd 77055007 1182674500000 118267450 [463,17] (.udf 84 4))) (.rd 607 318246457 46656689 [23] cE4_300)))))) (.rd 4194271 137437872127 19517637 [229,31,43] (.bp 223 69304831 [607] (.udf 84 4) (.rd 223 116916223 19517637 [461] (.bp 607 77055007 [3967] (.udf 84 4) (.rd 607 318246457 19517637 [23] (.udf 84 4))))))))

private def cE4_302 : Cert :=
  (.rd 4194271 33554167 12339054 [] (.rd 223 17326207 12339054 [] (.rd 262147 34360131583 12339054 [] (.bp 223 17326207 [607] (.rd 17326207 428679390000 42867939 [307,59,43] (.rd 4194271 137437872127 42867939 [229,31,43] (.rd 16381 428679390000 42867939 [1381,7247,11,19,31,37,148139,1193] (.udf 84 4)))) (.rd 223 69304831 12339054 [839,43] (.bp 607 19886533 [16381] (.rd 19886533 2545476223 32511648 [11] (.rd 223 116916223 32511648 [461] cE4_298)) (.rd 607 77055007 12339054 [] (.bp 16381 33548287 [] cE4_301 (.rd 16381 123390540000 12339054 [1381,7247,11,31,37] (.bp 4194271 33554167 [] (.rd 33554167 1073733343 19515647 [17] (.rd 16381 195156470000 19515647 [19,1193] (.bp 223 69304831 [607] (.udf 84 4) (.rd 223 116916223 19515647 [461] (.bp 607 77055007 [3967] (.udf 84 4) (.rd 607 318184543 19515647 [23] (.udf 84 4))))))) (.rd 4194271 123390540000 12339054 [229,31,43] (.udf 84 4))))))))))))

private def cE4_303 : Cert :=
  (.br 524287 (.rd 262147 7854590000 785459 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 3130244 [13] (.rd 3967 519962623 3130244 [11,17] (.rd 223 7077127 3130244 [] (.rd 262147 31302440000 3130244 [] (.bp 131071 4194271 [] cE4_302 (.rd 131071 67108351 3130244 [71] (.bp 223 7077127 [3967] (.rd 7077127 56128170000 5612817 [197,5783] (.rd 262147 34360131583 5612817 [] (.bp 607 19886533 [16381] (.udf 84 4) (.rd 607 318184543 5612817 [23,19] (.udf 84 4))))) (.rd 223 17326207 3130244 [17] (.udf 83 4))))))))) (.rd 524287 16777183 785459 [] (.bp 223 1769281 [3967] (.rd 1769281 14154247 1412550 [13] (.rd 262147 14125500000 1412550 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 2129840 [] (.rd 262147 21298400000 2129840 [] (.bp 1769281 14154247 [] (.rd 262147 25070910000 2507091 [] (.bp 524287 16777183 [] (.rd 16777183 29475570000 2947557 [19,17] (.udf 84 4)) (.rd 524287 25070910000 2507091 [59] (.udf 84 4)))) (.rd 1769281 56616991 2129840 [] (.udf 84 4))))) (.rd 131071 67108351 1412550 [71] (.udf 83 4))))) (.rd 223 7077127 785459 [] (.bp 3967 2031103 [] (.rd 2031103 16248823 1280742 [] (.rd 223 17326207 1280742 [17] (.rd 262147 12807420000 1280742 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 1843736 [] (.rd 262147 18437360000 1843736 [] (.bp 2031103 16248823 [] (.rd 16248823 20797200000 2079720 [37,11] (.udf 84 4)) (.rd 2031103 18437360000 1843736 [79] (.udf 84 4))))) (.rd 131071 67108351 1280742 [71] (.udf 84 4)))))) (.rd 3967 519962623 785459 [11,17] (.udf 82 4)))))))) (.udf 63 4))

private def cE4_304 : Cert :=
  (.rd 16381 33548287 68378 [19,233] (.rd 607 19886533 68378 [11,29,13] (.bp 3967 126943 [] (.dr 131071 (.rd 126943 16248703 148213 [211] (.rd 223 17326207 148213 [17] (.br 262147 (.rd 262147 3410180000 341018 [2017,47] cE4_271) (.udf 49 4))))) (.rd 3967 2031103 68378 [] (.br 131071 (.rd 131071 4194271 142956 [11,13] (.br 262147 (.rd 262147 3144170000 314417 [2017,47] cE4_303) (.udf 61 4))) (.udf 48 4))))))

private def cE4_305 : Cert :=
  (.rd 2147483647 325957982690000 32595798269 [17,19] (.rd 155383 166840907614207 32595798269 [47,11,195887,251,389,13,257,1392851,67] (.rd 33554167 325957982690000 32595798269 [73523,277] (.rd 524287 281474439839743 32595798269 [13,61,137] (.br 34360786951 (.rd 34360786951 4398180729727 634574765970 [37] (.rd 233803903 7661286293503 634574765970 [] (.rd 2147483647 6345747659700000 634574765970 [17] (.rd 33554167 6345747659700000 634574765970 [17] (.bp 2079833983 4259499997183 [] (.rd 4259499997183 7456626113520000 745662611352 [67] (.udf 84 4)) (.rd 2079833983 6345747659700000 634574765970 [193,13] (.udf 84 4))))))) (.udf 84 4))))))

private def cE4_306 : Cert :=
  (.rd 33554167 37948792310000 3794879231 [277] (.rd 524287 37948792310000 3794879231 [61] (.bp 155383 5091590143 [] (.rd 5091590143 149007535210000 14900753521 [281,137,89] (.rd 4295032831 149007535210000 14900753521 [109] (.rd 33554167 149007535210000 14900753521 [73523] (.rd 524287 149007535210000 14900753521 [13,137] (.br 17180131327 (.dr 34360786951 (.rd 17180131327 1123099916080000 112309991608 [13,11] (.udf 84 4))) (.udf 84 4)))))) (.rd 155383 37948792310000 3794879231 [47,11,195887,251,1392851] (.udf 84 4)))))

private def cE4_307 : Cert :=
  (.br 4295032831 (.rd 4295032831 35886114010000 3588611401 [19,29,13,204331,13807,241,61] (.rd 2147483647 35886114010000 3588611401 [] (.rd 33554167 35886114010000 3588611401 [277] (.rd 16248703 35886114010000 3588611401 [] (.bp 155383 5091590143 [] (.rd 5091590143 121570172100000 12157017210 [281,137,89] (.rd 4295032831 121570172100000 12157017210 [] (.rd 2147483647 121570172100000 12157017210 [] (.rd 33554167 121570172100000 12157017210 [73523] (.rd 16248703 121570172100000 12157017210 [13] (.br 17180131327 (.dr 34360786951 (.rd 17180131327 415796152210000 41579615221 [13,11] (.udf 84 4))) (.udf 84 4))))))) (.rd 155383 35886114010000 3588611401 [47,11,195887,251,1392851] (.udf 84 4))))))) (.bp 155383 5091590143 [] (.rd 5091590143 31737557280000 3173755728 [281,137,89] (.udf 84 4)) (.rd 155383 19550861670000 1955086167 [47,11,195887,251,1392851] (.udf 84 4))))

private def cE4_308 : Cert :=
  (.br 1073758207 (.dr 2147483647 (.dr 4295032831 (.dr 17180131327 (.rd 1073758207 218153273560000 21815327356 [17,257,83] (.rd 16248703 218153273560000 21815327356 [3697,23,41,13] (.rd 155383 166840907614207 21815327356 [47,11,195887,251,389,13,257,109,1392851,67] (.rd 33554167 218153273560000 21815327356 [73523,277] (.rd 524287 17037967499521 21815327356 [] (.br 34360786951 (.rd 34360786951 4398180729727 59750048200 [59,37] (.udf 84 4)) (.udf 84 4)))))))))) (.bp 16248703 2079833983 [] (.rd 2079833983 4259499997183 2014747597 [11,13] (.rd 33554167 20147475970000 2014747597 [] (.rd 524287 20147475970000 2014747597 [67] (.br 2147483647 (.dr 4295032831 (.dr 17180131327 cE4_305)) (.br 4295032831 (.rd 4295032831 37948792310000 3794879231 [19,29,13,204331,13807,241,61] cE4_306) (.bp 155383 5091590143 [] (.rd 5091590143 33340246870000 3334024687 [281,137,89] (.udf 84 4)) (.rd 155383 20147475970000 2014747597 [47,11,195887,251,1392851] (.udf 84 4)))))))) (.rd 16248703 10233867460000 1023386746 [3697,23,41] (.br 2147483647 (.rd 2147483647 19550861670000 1955086167 [9241,17] (.rd 33554167 19550861670000 1955086167 [] (.rd 16248703 19550861670000 1955086167 [] (.rd 524287 17037967499521 1955086167 [] cE4_307)))) (.br 4295032831 (.rd 4295032831 13435070790000 1343507079 [19,29,13,204331,13807,241] (.udf 84 4)) (.udf 84 4))))))

private def cE4_309 : Cert :=
  (.br 1073758207 (.rd 1073758207 2948462680000 294846268 [17,257] (.rd 1073733343 2948462680000 294846268 [] (.rd 524287 2948462680000 294846268 [] (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 401649543 [28201] (.rd 1073758207 4016495430000 401649543 [] (.rd 1073733343 4016495430000 401649543 [] (.rd 524287 4016495430000 401649543 [] (.bp 16248703 2079833983 [] (.rd 2079833983 4259499997183 497778640 [11,13] (.udf 84 4)) (.rd 16248703 4016495430000 401649543 [3697] (.udf 84 4))))))) (.rd 223 59860992511 294846268 [13,439,19,51361,107,73,19379,11] (.udf 84 4)))))) (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 292308681 [28201] (.udf 84 4)) (.rd 223 59860992511 231325855 [13,439,19,51361,107,73,19379,11] (.udf 84 4))))

private def cE4_310 : Cert :=
  (.rd 33554167 1073733343 190322618 [] (.rd 223 233803903 190322618 [] (.rd 524287 1903226180000 190322618 [19] (.bp 223 233803903 [8191] (.rd 233803903 478830393343 1023386746 [47] (.rd 524287 10233867460000 1023386746 [22039] (.bp 33554167 1073733343 [] (.dr 1073758207 (.dr 2147483647 (.dr 4295032831 (.dr 17180131327 (.rd 1073733343 35184094183423 21825595593 [17] (.rd 16248703 218255955930000 21825595593 [3697,23,41,13] (.rd 155383 166840907614207 21825595593 [47,11,195887,251,389,109,1392851,67] (.rd 524287 17037967499521 21825595593 [] (.br 34360786951 (.rd 34360786951 4398180729727 59827139356 [59,37] (.udf 84 4)) (.udf 84 4)))))))))) (.rd 33554167 10233867460000 1023386746 [17,79] cE4_308)))) (.rd 223 1108813087 190322618 [17,13,113,31] (.bp 33554167 1073733343 [] (.rd 1073733343 2313258550000 231325855 [17] (.rd 524287 2313258550000 231325855 [] cE4_309)) (.rd 33554167 1903226180000 190322618 [17,79] (.br 1073758207 (.rd 1073758207 2313247010000 231324701 [17,257] (.rd 33554167 2313247010000 231324701 [] (.rd 524287 2313247010000 231324701 [] (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 292306838 [28201] (.udf 84 4)) (.rd 223 59860992511 231324701 [13,439,37,19,51361,107,73,19379,11] (.udf 84 4)))))) (.udf 84 4)))))))))

private def cE4_311 : Cert :=
  (.rd 1073733343 35184094183423 8754363729 [] (.rd 16777183 87543637290000 8754363729 [17] (.br 17180131327 (.rd 17180131327 178501384930000 17850138493 [293,13,11] (.rd 4295032831 178501384930000 17850138493 [109] (.rd 4159668223 178501384930000 17850138493 [233] (.rd 2147483647 178501384930000 17850138493 [] (.rd 1073758207 178501384930000 17850138493 [83] (.rd 16777183 178501384930000 17850138493 [17] (.br 34360786951 (.rd 34360786951 4398180729727 37148438315 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.udf 84 4))))

private def cE4_312 : Cert :=
  (.rd 1073733343 28813807180000 2881380718 [] (.rd 16777183 28813807180000 2881380718 [] (.br 4295032831 (.rd 4295032831 87543637290000 8754363729 [29,13,204331,13807,241,61] (.rd 155383 5213778052177 8754363729 [47,11,195887] (.rd 4159668223 87543637290000 8754363729 [] (.rd 2147483647 87543637290000 8754363729 [] (.rd 1073758207 87543637290000 8754363729 [] cE4_311))))) (.bp 155383 5091590143 [] (.rd 5091590143 66377464040000 6637746404 [281,137,89] (.rd 4159668223 66377464040000 6637746404 [] (.rd 2147483647 66377464040000 6637746404 [] (.rd 1073758207 66377464040000 6637746404 [] (.rd 1073733343 35184094183423 6637746404 [] (.rd 16777183 66377464040000 6637746404 [] (.br 17180131327 (.rd 17180131327 108170357820000 10817035782 [293,13] (.udf 84 4)) (.udf 84 4)))))))) (.rd 155383 5213778052177 2881380718 [47,11,195887] (.udf 84 4))))))

private def cE4_313 : Cert :=
  (.rd 2147483647 28198202350000 2819820235 [17] (.rd 1073758207 28198202350000 2819820235 [] (.rd 1073733343 28198202350000 2819820235 [] (.rd 16777183 28198202350000 2819820235 [] (.bp 155383 5091590143 [] (.rd 5091590143 63199045230000 6319904523 [281,137,89] (.rd 126943 63199045230000 6319904523 [80909,163,251,241,23,19] (.rd 4295032831 63199045230000 6319904523 [61] (.rd 2147483647 63199045230000 6319904523 [] (.rd 1073758207 63199045230000 6319904523 [] (.rd 1073733343 35184094183423 6319904523 [] (.rd 16777183 63199045230000 6319904523 [] (.br 17180131327 (.rd 17180131327 99976539740000 9997653974 [293,13] (.udf 84 4)) (.udf 84 4))))))))) (.rd 155383 5213778052177 2819820235 [47,11,195887] (.udf 84 4)))))))

private def cE4_314 : Cert :=
  (.rd 2147483647 17022446390000 1702244639 [9241,17] (.rd 1073758207 17022446390000 1702244639 [] (.rd 1073733343 17022446390000 1702244639 [] (.rd 16777183 17022446390000 1702244639 [] (.bp 126943 4159668223 [] (.rd 4159668223 28813807180000 2881380718 [11,193] (.rd 2147483647 28813807180000 2881380718 [17] (.rd 1073758207 28813807180000 2881380718 [] cE4_312))) (.rd 126943 39449568337 1702244639 [19] (.br 4295032831 (.rd 4295032831 28198202350000 2819820235 [19,29,13,204331,13807,241] cE4_313) (.bp 155383 5091590143 [] (.rd 5091590143 25571698180000 2557169818 [281,137,89] (.udf 84 4)) (.rd 155383 5213778052177 1702244639 [47,11,195887] (.udf 84 4))))))))))

private def cE4_315 : Cert :=
  (.bp 126943 4159668223 [] (.rd 4159668223 12304404180000 1230440418 [11,193] (.rd 1073758207 12304404180000 1230440418 [] (.rd 1073733343 12304404180000 1230440418 [] (.rd 16777183 12304404180000 1230440418 [] (.br 4295032831 (.rd 4295032831 17244648820000 1724464882 [19,29,13,204331,13807,241] (.udf 84 4)) (.udf 84 4)))))) (.rd 126943 39449568337 949558580 [19] (.br 4295032831 (.rd 4295032831 12190753750000 1219075375 [19,29,13,204331,13807,241] (.udf 84 4)) (.udf 84 4))))

private def cE4_316 : Cert :=
  (.bp 33554167 1073733343 [] (.rd 1073733343 5039232240000 503923224 [17] (.rd 16777183 5039232240000 503923224 [] (.br 1073758207 (.rd 1073758207 9495585800000 949558580 [17,257] (.rd 1073733343 9495585800000 949558580 [] (.rd 16777183 9495585800000 949558580 [47] (.br 2147483647 cE4_314 cE4_315)))) (.br 2147483647 (.rd 2147483647 6584284140000 658428414 [9241,17] (.rd 1073733343 6584284140000 658428414 [] (.rd 16777183 6584284140000 658428414 [] (.bp 126943 4159668223 [] (.rd 4159668223 7822496890000 782249689 [11] (.udf 84 4)) (.rd 126943 39449568337 658428414 [19] (.udf 84 4)))))) (.udf 84 4))))) (.rd 33554167 3429638490000 342963849 [17,79] (.br 1073758207 (.rd 1073758207 5039177480000 503917748 [17,257] (.rd 33554167 5039177480000 503917748 [17] (.rd 16777183 5039177480000 503917748 [] (.br 2147483647 (.rd 2147483647 6584190650000 658419065 [9241,17] (.rd 1073758207 6584190650000 658419065 [] (.rd 33554167 6584190650000 658419065 [] (.rd 16777183 6584190650000 658419065 [] (.bp 126943 4159668223 [] (.rd 4159668223 7822364930000 782236493 [11] (.udf 84 4)) (.rd 126943 39449568337 658419065 [19] (.udf 84 4))))))) (.udf 84 4))))) (.udf 84 4))))

private def cE4_317 : Cert :=
  (.rd 8191 86042005860000 8604200586 [11,23,503,587,97,13,53,229,61,55667,13691,67,43] (.rd 1073758207 86042005860000 8604200586 [] (.rd 1073733343 35184094183423 8604200586 [] (.rd 16777183 86042005860000 8604200586 [17] (.br 17180131327 (.rd 17180131327 172367642070000 17236764207 [293,13,11] (.rd 2147483647 172367642070000 17236764207 [] (.rd 1073758207 172367642070000 17236764207 [83] (.rd 16777183 172367642070000 17236764207 [17] (.rd 8191 172367642070000 17236764207 [11] (.bp 259979263 33277345663 [] (.dr 34360786951 (.rd 33277345663 357589132400000 35758913240 [47,383] (.udf 84 4))) (.rd 259979263 68153043836923 17236764207 [55381,797] (.br 34360786951 (.rd 34360786951 4398180729727 34587012145 [59,37] (.udf 84 6)) (.udf 84 4))))))))) (.bp 259979263 33277345663 [] (.rd 33277345663 116047206860000 11604720686 [47,383] (.udf 84 4)) (.rd 259979263 68153043836923 8604200586 [55381,797] (.udf 84 4))))))))

private def cE4_318 : Cert :=
  (.rd 1073758207 28648657290000 2864865729 [] (.rd 1073733343 28648657290000 2864865729 [] (.rd 16777183 28648657290000 2864865729 [] (.bp 8191 8589017071 [] (.rd 8589017071 42986949820000 4298694982 [37,787,13,11,59,709] (.rd 4295032831 42986949820000 4298694982 [61] (.rd 1073758207 42986949820000 4298694982 [] (.rd 1073733343 35184094183423 4298694982 [] (.rd 16777183 42986949820000 4298694982 [] (.br 17180131327 (.rd 17180131327 57332227820000 5733222782 [293,13] (.udf 84 6)) (.udf 84 4))))))) (.rd 8191 28648657290000 2864865729 [11,23,503,587,97,13,53,229,67,61,43] (.udf 84 4))))))

private def cE4_319 : Cert :=
  (.rd 4295032831 12734628070000 1273462807 [19,29,13,204331,13807,241] (.rd 2147483647 12734628070000 1273462807 [] (.rd 1073758207 12734628070000 1273462807 [] (.rd 1073733343 12734628070000 1273462807 [] (.rd 16777183 12734628070000 1273462807 [] (.bp 155383 5091590143 [] (.rd 5091590143 16982017900000 1698201790 [281,137,89] (.udf 84 4)) (.rd 155383 5213778052177 1273462807 [47,11,195887] (.udf 84 4))))))))

private def cE4_320 : Cert :=
  (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 1718556801 [28201] (.rd 1073758207 17185568010000 1718556801 [] (.rd 1073733343 17185568010000 1718556801 [] (.rd 16777183 17185568010000 1718556801 [47] (.br 2147483647 (.dr 4295032831 (.rd 2147483647 86042005860000 8604200586 [17] cE4_317)) (.br 4295032831 (.rd 4295032831 28648657290000 2864865729 [19,29,13,204331,13807,241] cE4_318) (.udf 84 4))))))) (.rd 223 119721977887 673968511 [13,439,211,37,19379,11] (.br 2147483647 (.rd 2147483647 9822337880000 982233788 [9241,17] (.rd 1073758207 9822337880000 982233788 [] (.rd 1073733343 9822337880000 982233788 [] (.rd 16777183 9822337880000 982233788 [47] (.br 4295032831 cE4_319 (.udf 84 4)))))) (.udf 84 4))))

private def cE4_321 : Cert :=
  (.rd 16777183 2988297400000 298829740 [] (.bp 33554167 1073733343 [] (.rd 1073733343 4140688660000 414068866 [17] (.rd 16777183 4140688660000 414068866 [] (.br 1073758207 (.rd 1073758207 6739685110000 673968511 [17,257] (.rd 1073733343 6739685110000 673968511 [] (.rd 16777183 6739685110000 673968511 [] cE4_320))) (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 660854690 [28201] (.rd 1073733343 6608546900000 660854690 [] (.rd 16777183 6608546900000 660854690 [] (.br 2147483647 (.rd 2147483647 9546259900000 954625990 [9241,17] (.udf 84 4)) (.udf 84 4))))) (.rd 223 119721977887 414068866 [13,439,211,37,19379,11] (.udf 84 4)))))) (.rd 33554167 2988297400000 298829740 [17,79] (.br 1073758207 (.rd 1073758207 4140651680000 414065168 [17,257] (.rd 33554167 4140651680000 414065168 [] (.rd 16777183 4140651680000 414065168 [] (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 660845272 [28201] (.rd 1073758207 6608452720000 660845272 [] (.rd 33554167 6608452720000 660845272 [17] (.rd 16777183 6608452720000 660845272 [] (.br 2147483647 (.rd 2147483647 9546063380000 954606338 [9241,17] (.udf 84 4)) (.udf 84 4)))))) (.rd 223 119721977887 414065168 [13,439,211,37,19379,11] (.udf 84 4)))))) (.bp 223 1108813087 [155383] (.rd 1108813087 567712300543 409077950 [28201] (.udf 84 4)) (.rd 223 119721977887 298829740 [13,439,211,37,19379,11] (.udf 84 4)))))))

private def cE4_322 : Cert :=
  (.bp 4194271 33554167 [] (.rd 33554167 1073733343 139026994 [] (.rd 223 233803903 139026994 [3041] (.rd 16777183 1390269940000 139026994 [17] (.bp 223 233803903 [8191] (.rd 126943 4159668223 342963849 [] (.rd 233803903 478830393343 342963849 [47] (.rd 16777183 3429638490000 342963849 [] cE4_316))) (.rd 223 1108813087 139026994 [17,31] (.bp 126943 259979263 [] (.rd 259979263 33277345663 298829740 [4021] cE4_321) (.rd 126943 4159668223 139026994 [] (.bp 33554167 1073733343 [] (.rd 1073733343 1597056860000 159705686 [17] (.rd 16777183 1597056860000 159705686 [] (.br 1073758207 (.rd 1073758207 1876098880000 187609888 [17,257] (.udf 84 4)) (.udf 84 4)))) (.rd 33554167 1390269940000 139026994 [17,79] (.udf 84 4)))))))))) (.rd 4194271 137437872127 27030384 [229,31,43] (.udf 84 4)))

private def cE4_323 : Cert :=
  (.rd 155383 5091590143 2984891 [] (.bp 131071 4194271 [] (.rd 4194271 33554167 10351949 [] (.rd 8191 8589017071 10351949 [33601,47,1447,53] (.bp 126943 16248703 [] (.rd 524287 285251420000 28525142 [59,20897] (.rd 16248703 2079833983 28525142 [2239] (.bp 4194271 33554167 [] cE4_310 (.rd 4194271 137437872127 28525142 [229,31,43] (.udf 84 4))))) (.rd 126943 259979263 10351949 [] (.bp 524287 16777183 [] (.rd 16777183 270303840000 27030384 [19,17,33773] cE4_322) (.rd 524287 103519490000 10351949 [59,20897] (.udf 84 4))))))) (.rd 131071 67108351 2984891 [71] (.udf 84 4))))

private def cE4_324 : Cert :=
  (.bp 131071 67108351 [] (.rd 67108351 536866807 56090706 [31] (.bp 223 116916223 [] (.rd 116916223 1078151700000 107815170 [17] (.bp 67108351 536866807 [] (.rd 536866807 1349077390000 134907739 [29,59] (.rd 116916223 1349077390000 134907739 [] (.bp 19423 636452863 [] (.rd 636452863 1711957960000 171195796 [3623,31] (.udf 84 4)) (.rd 19423 1349077390000 134907739 [27823,6373,11,13,17,2797] (.udf 84 4))))) (.rd 67108351 1078151700000 107815170 [761,11,18583] (.udf 84 4)))) (.rd 223 554410111 56090706 [17] (.udf 84 4)))) (.rd 131071 68718952447 30553438 [11,8941,13,61] (.udf 84 4)))

private def cE4_325 : Cert :=
  (.bp 131071 4194271 [] (.rd 4194271 33554167 3000481 [] (.rd 2096893 30004810000 3000481 [] (.rd 262147 30004810000 3000481 [] (.bp 223 8662657 [19423] (.rd 2096893 45904860000 4590486 [] (.rd 262147 34360131583 4590486 [] (.bp 126943 16248703 [] (.rd 16248703 2079833983 6398015 [2239] (.rd 2096893 63980150000 6398015 [] (.bp 8662657 17325313 [] (.rd 17325313 101441010000 10144101 [13,29,109] (.udf 84 4)) (.rd 8662657 277205023 6398015 [] (.udf 84 4))))) (.rd 126943 259979263 4590486 [] (.udf 84 4))))) (.rd 223 116916223 3000481 [839,59,97] (.udf 84 4)))))) (.rd 131071 67108351 1749168 [71] (.udf 84 4)))

private def cE4_326 : Cert :=
  (.bp 8191 1048447 [] (.rd 262147 4994320000 499432 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 953656 [13] (.rd 262147 9536560000 953656 [] (.bp 1048447 2096893 [] (.rd 2096893 17491680000 1749168 [13,21407] (.rd 262147 17491680000 1749168 [] cE4_325)) (.rd 1048447 8588877823 953656 [29] (.udf 84 4))))) (.rd 524287 16777183 499432 [] (.udf 84 4)))) (.rd 8191 1272750343 338288 [1531,11,19] (.udf 84 4)))

private def cE4_327 : Cert :=
  (.bp 19423 155383 [] (.dr 262147 (.rd 155383 4459570000 445957 [89,37] (.rd 8191 1048447 445957 [] (.rd 223 116916223 445957 [839,23,59,37] (.br 524287 (.rd 524287 16777183 2984891 [] (.rd 8191 2147205121 2984891 [1531,11,19] cE4_323)) (.bp 8191 1048447 [] (.rd 155383 5091590143 776048 [] (.bp 1048447 2096893 [] (.rd 2096893 12320070000 1232007 [13,21407] (.udf 81 4)) (.rd 1048447 7760480000 776048 [29] (.udf 80 4)))) (.rd 8191 2147205121 445957 [1531,11,19] (.udf 73 4)))))))) (.rd 19423 636452863 115233 [11,2693] (.bp 8191 262111 [] (.br 262147 (.dr 524287 (.rd 262147 9539760000 953976 [2017,47] (.rd 262111 9539760000 953976 [13,137,761,41,5197,71] (.udf 77 4)))) (.bp 262111 524221 [] (.rd 524221 3383750000 338375 [17,41,1447,29,43] (.br 524287 (.rd 524221 9542440000 954244 [37] (.bp 524287 1048573 [] (.rd 1048573 2147477503 10607501 [13] (.rd 131071 67108351 10607501 [71] (.rd 223 116916223 10607501 [839,59,97] (.rd 524221 106075010000 10607501 [73,17] (.bp 126943 16248703 [] (.rd 16248703 2079833983 30553438 [2239] (.rd 524221 274842779647 30553438 [13] cE4_324)) (.rd 126943 259979263 10607501 [] (.udf 84 4))))))) (.rd 524287 16777183 954244 [] (.udf 84 4)))) (.udf 76 4))) (.rd 262111 2056390000 205639 [13,137,761,41,5197] (.udf 75 4)))) (.rd 8191 1048447 115233 [] (.br 262147 (.rd 262147 2056170000 205617 [2017,47] (.br 524287 (.rd 262147 3382880000 338288 [] cE4_326) (.udf 72 4))) (.udf 70 4))))))

private def cE4_328 : Cert :=
  (.rd 155383 1012990000 101299 [89,37] (.rd 223 45179353 101299 [37] (.bp 8191 262111 [] (.rd 223 73638167 165108 [839,23,59] (.rd 155383 1651080000 165108 [] (.br 262147 (.rd 262147 4460350000 446035 [2017,47] (.rd 223 116916223 446035 [] (.rd 155383 4460350000 446035 [] (.bp 262111 524221 [] (.dr 524287 (.rd 524221 29905420000 2990542 [41,1447,29,17,43,37,73] (.udf 64 4))) (.rd 262111 4460350000 446035 [13,137,761,41,5197,71] (.br 524287 (.rd 524287 16777183 2988396 [] (.udf 82 4)) (.udf 63 4))))))) (.bp 262111 524221 [] (.rd 524221 2410200000 241020 [17,41,1447,29,43] (.udf 62 4)) (.rd 262111 1651080000 165108 [13,137,761,41,5197] (.udf 61 4)))))) (.rd 8191 1048447 101299 [] (.br 262147 (.rd 262147 1650940000 165094 [2017,47] (.udf 58 4)) (.udf 56 4))))))

private def cE4_329 : Cert :=
  (.bp 1769281 57975799807 [] (.rd 57975799807 474937752018943 142043219318 [11] (.rd 155383 1420432193180000 142043219318 [11,251,31,48079,6808861,29,26309] (.rd 2147483647 1420432193180000 142043219318 [] (.bp 524221 274842779647 [] (.rd 274842779647 2939735126430000 293973512643 [13,3623821] (.udf 84 4)) (.rd 524221 70359751589887 142043219318 [1423,41,17,31,19] (.udf 84 4)))))) (.rd 1769281 118736249750527 41171431013 [11,131,61,37,13,19,3943] (.udf 84 4)))

private def cE4_330 : Cert :=
  (.bp 155383 325865498407 [262147] (.rd 325865498407 10427695949023 2998758515418 [] (.rd 274842779647 29987585154180000 2998758515418 [] (.rd 2147483647 29987585154180000 2998758515418 [] (.br 4398113619967 (.rd 4398113619967 94249705644940000 9424970564494 [2167447,127] (.rd 34360786951 94249705644940000 9424970564494 [577,11,19,2417,313,96935203] (.rd 274842779647 94249705644940000 9424970564494 [] (.rd 2147483647 94249705644940000 9424970564494 [31,257] (.bp 325865498407 10427695949023 [] (.dr 70369817919487 (.rd 10427695949023 1334745081474943 98013602618753 [] (.rd 536866807 980136026187530000 98013602618753 [173,19,36587,73,109] (.udf 84 6)))) (.rd 325865498407 94249705644940000 9424970564494 [13,373] (.udf 84 6))))))) (.bp 34360786951 4398180729727 [] (.rd 4398180729727 94246623933470000 9424662393347 [29,31] (.rd 274842779647 94246623933470000 9424662393347 [] (.rd 2147483647 94246623933470000 9424662393347 [31,257] (.bp 325865498407 10427695949023 [] (.dr 70369817919487 (.rd 10427695949023 1334745081474943 97980285209654 [] (.rd 536866807 979802852096540000 97980285209654 [173,19,36587,73,109] (.udf 84 4)))) (.rd 325865498407 94246623933470000 9424662393347 [13,373] (.udf 84 4)))))) (.rd 34360786951 29987585154180000 2998758515418 [577,11,19,2417,313] (.udf 84 4))))))) (.rd 155383 1334745081479167 293925548924 [47,11,195887,251,31,6808861,59,572687] (.udf 84 4)))

private def cE4_331 : Cert :=
  (.bp 1769281 57975799807 [] (.rd 57975799807 474937752018943 142032020451 [11] (.rd 262147 4397534799583 142032020451 [] (.rd 2147483647 1420320204510000 142032020451 [] (.bp 524221 274842779647 [] (.rd 274842779647 2939255489240000 293925548924 [13,3623821] (.rd 262147 2939255489240000 293925548924 [23,3389,306253,2503,11,13] (.rd 2147483647 2939255489240000 293925548924 [17] cE4_330))) (.rd 524221 70359751589887 142032020451 [1423,41,17,31,19] (.bp 155383 325865498407 [262147] (.rd 325865498407 10427695949023 251767717441 [13] (.udf 84 4)) (.rd 155383 1334745081479167 142032020451 [47,11,195887,251,31,6808861,29,26309,59,572687] (.udf 84 4)))))))) (.rd 1769281 118736249750527 41170490100 [11,131,61,37,13,19,3943] (.udf 84 4)))

private def cE4_332 : Cert :=
  (.rd 2147483647 187293329890000 18729332989 [17] (.rd 155383 325865498407 18729332989 [11,23] (.rd 536866807 70368206127103 18729332989 [] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 41171431013 [11] (.rd 155383 2199329516983 41171431013 [47,195887,11] (.rd 2147483647 411714310130000 41171431013 [19] cE4_329)))) (.rd 262147 927623412613 18729332989 [11,31,991] (.br 34360786951 (.rd 34360786951 4398180729727 41170490100 [59,37] (.rd 2147483647 411704901000000 41170490100 [19] cE4_331)) (.udf 84 4)))))))

private def cE4_333 : Cert :=
  (.rd 4295032831 695955502240000 69595550224 [13] (.bp 57975799807 115951599613 [] (.rd 115951599613 1740811712980000 174081171298 [13,313,107] (.rd 17180131327 1740811712980000 174081171298 [] (.rd 5091590143 1740811712980000 174081171298 [] (.rd 4295032831 1740811712980000 174081171298 [53] (.bp 524221 274842779647 [] (.rd 274842779647 4748331610370000 474833161037 [13,3623821] (.udf 84 4)) (.rd 524221 70359751589887 174081171298 [1423,41,17,31,19] (.udf 84 4))))))) (.rd 57975799807 474937752018943 69595550224 [11] (.udf 84 4))))

private def cE4_334 : Cert :=
  (.rd 4295032831 316282432250000 31628243225 [109] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 397801980227 [11] (.rd 1769281 118736249750527 397801980227 [131,61,37,13,19,3943] (.rd 524221 70359751589887 397801980227 [1423,41,17,31,19,88379,13] (.udf 84 4))))) (.rd 262147 927623412613 31628243225 [11,31,991] (.br 34360786951 (.rd 34360786951 4398180729727 397714157827 [37] (.rd 1769281 118736249750527 397714157827 [131,61,37,13,19,3943] (.rd 524221 70359751589887 397714157827 [1423,41,17,31,19,88379,13] (.rd 17180131327 3977141578270000 397714157827 [] (.rd 5091590143 3977141578270000 397714157827 [11] (.rd 4295032831 3977141578270000 397714157827 [13,19,53] (.bp 262147 927623412613 [1769281] (.rd 927623412613 6962115890510000 696211589051 [11,89] (.udf 84 6)) (.rd 262147 4397534799583 397714157827 [] (.udf 84 6))))))))) (.bp 1769281 57975799807 [] (.rd 262147 4397534799583 69595550224 [] (.rd 17180131327 695955502240000 69595550224 [] (.rd 5091590143 695955502240000 69595550224 [] cE4_333))) (.rd 1769281 118736249750527 31628243225 [11,131,61,37,13,19,3943] (.udf 84 4)))))))

private def cE4_335 : Cert :=
  (.rd 4295032831 695939370860000 69593937086 [13] (.bp 57975799807 115951599613 [] (.rd 115951599613 1740710788340000 174071078834 [13,313,107] (.rd 5091590143 1740710788340000 174071078834 [] (.rd 4295032831 1740710788340000 174071078834 [53] (.bp 524221 274842779647 [] (.rd 274842779647 4747580796660000 474758079666 [13,3623821] (.udf 84 6)) (.rd 524221 70359751589887 174071078834 [1423,41,17,31,19] (.udf 84 6)))))) (.rd 57975799807 474937752018943 69593937086 [11] (.udf 84 6))))

private def cE4_336 : Cert :=
  (.rd 5091590143 164688791930000 16468879193 [] (.rd 4295032831 164688791930000 16468879193 [109] (.br 34360786951 (.rd 34360786951 4398180729727 31627910056 [59,37] (.rd 5091590143 316279100560000 31627910056 [3793] (.rd 4295032831 316279100560000 31627910056 [] (.bp 1769281 57975799807 [] (.rd 5091590143 695939370860000 69593937086 [] cE4_335) (.rd 1769281 118736249750527 31627910056 [11,131,61,37,13,19,3943] (.udf 84 6)))))) (.udf 84 4))))

private def cE4_337 : Cert :=
  (.rd 536866807 34937380590000 3493738059 [] (.bp 155383 5091590143 [] (.rd 5091590143 111328717100000 11132871710 [281,137,89] (.rd 4295032831 111328717100000 11132871710 [61] (.rd 536866807 70368206127103 11132871710 [] (.br 17180131327 (.rd 17180131327 316282432250000 31628243225 [293,13,11] (.rd 5091590143 316282432250000 31628243225 [3793] cE4_334)) (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 16468879193 [11] cE4_336) (.rd 262147 927623412613 11132871710 [11,31,991] (.br 34360786951 (.rd 34360786951 4398180729727 16468728640 [59,37] (.udf 84 6)) (.udf 84 4)))))))) (.rd 155383 325865498407 3493738059 [11,23] (.udf 84 4))))

private def cE4_338 : Cert :=
  (.bp 131071 67108351 [] (.rd 67108351 536866807 419865894 [] (.bp 67108351 536866807 [] (.dr 1073758207 (.rd 536866807 19265837810000 1926583781 [59,3299] (.br 2147483647 (.dr 4295032831 (.dr 17180131327 cE4_332)) (.br 4295032831 (.rd 4295032831 34937380590000 3493738059 [19,29,13,204331,13807,241] cE4_337) (.bp 155383 5091590143 [] (.rd 5091590143 30993223590000 3099322359 [281,137,89] (.udf 84 4)) (.rd 155383 325865498407 1926583781 [11,23] (.udf 84 4))))))) (.rd 67108351 2199006445567 419865894 [761,11,18583] (.br 1073758207 (.rd 1073758207 6894628370000 689462837 [17,257] (.br 2147483647 (.rd 2147483647 10154931660000 1015493166 [9241,17] (.rd 1073758207 10154931660000 1015493166 [] (.br 4295032831 (.rd 4295032831 13299355810000 1329935581 [19,29,13,204331,13807,241] (.udf 84 4)) (.udf 84 4)))) (.udf 84 4))) (.udf 84 4))))) (.rd 131071 68718952447 57860366 [11,8941,13,61] (.udf 77 4)))

private def cE4_339 : Cert :=
  (.rd 16248823 730098670000 73009867 [17] (.bp 223 116916223 [] (.rd 116916223 1944146290000 194414629 [17] (.rd 16248823 1944146290000 194414629 [] (.bp 67108351 536866807 [] (.rd 536866807 3047863840000 304786384 [29,59] (.rd 116916223 3047863840000 304786384 [] (.rd 16248823 3047863840000 304786384 [] (.br 1073758207 (.rd 1073758207 4255902110000 425590211 [17,257] (.udf 84 4)) (.udf 84 4))))) (.rd 67108351 1944146290000 194414629 [761,11,18583] (.udf 84 4))))) (.rd 223 116917561 73009867 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 194410929 [13,79] (.rd 16248823 1944109290000 194410929 [] (.bp 67108351 536866807 [] (.rd 536866807 3047772910000 304777291 [29,59] (.rd 16248823 3047772910000 304777291 [] (.br 1073758207 (.rd 1073758207 4255724830000 425572483 [17,257] (.rd 536866807 4255724830000 425572483 [] (.rd 16248823 4255724830000 425572483 [] (.br 2147483647 (.rd 2147483647 5307532510000 530753251 [9241,17] (.udf 84 4)) (.udf 84 4))))) (.udf 84 4)))) (.rd 67108351 1944109290000 194410929 [761,11,18583] (.udf 84 4))))) (.rd 223 1108813087 73009867 [17,13,11,31] (.udf 84 4))))))

private def cE4_340 : Cert :=
  (.rd 223 116916223 11093734 [839,23] (.rd 524221 110937340000 11093734 [73,17] (.rd 262147 34360131583 11093734 [] (.bp 2031103 16248823 [] (.rd 16248823 349674140000 34967414 [37,11,68699] (.rd 524221 274842779647 34967414 [13] (.bp 131071 67108351 [] (.rd 67108351 536866807 73009867 [31] cE4_339) (.rd 131071 68718952447 34967414 [11,8941,13,61] (.udf 84 4))))) (.rd 2031103 110937340000 11093734 [79,317] (.udf 84 4))))))

private def cE4_341 : Cert :=
  (.rd 524221 17167850000 1716785 [41,1447,29,17,43,37] (.rd 262147 17167850000 1716785 [] (.rd 155383 5091590143 1716785 [] (.bp 223 1769281 [3967] (.rd 1769281 57975799807 57860366 [11,2089,379,13] (.rd 131071 67108351 57860366 [] (.rd 524221 274842779647 57860366 [73,17,13] (.rd 262147 34360131583 57860366 [] cE4_338)))) (.rd 223 7077127 1716785 [] (.bp 3967 2031103 [] (.rd 2031103 16248823 11093734 [] (.rd 131071 67108351 11093734 [71] cE4_340)) (.rd 3967 519962623 1716785 [11] (.bp 131071 4194271 [] (.rd 4194271 33554167 2906438 [] (.rd 524221 29064380000 2906438 [73] (.rd 262147 29064380000 2906438 [] (.bp 223 7077127 [3967] (.rd 7077127 49318550000 4931855 [197,5783] (.udf 84 4)) (.rd 223 116916223 2906438 [17,839,23,461] (.udf 81 4)))))) (.rd 131071 67108351 1716785 [71] (.udf 76 4))))))))))

private def cE4_342 : Cert :=
  (.rd 262147 14784345339200000 1478434533920 [23,3389,306253,2503,11,6701,3919,13,367,17,137,857581,8837683] (.rd 17180131327 14784345339200000 1478434533920 [] (.rd 4295032831 4503737066323951 1478434533920 [] (.rd 2147483647 14784345339200000 1478434533920 [] (.bp 155383 2199329516983 [1769281] (.dr 4398113619967 (.rd 2199329516983 17594636135863 4510455455744 [] (.udf 84 4))) (.rd 155383 166840907614207 1478434533920 [11,251,23,1392851,67,59,47] (.udf 84 4)))))))

private def cE4_343 : Cert :=
  (.rd 262147 927623412613 400703709046 [11] (.rd 262111 549686607871 400703709046 [] (.rd 155383 2199329516983 400703709046 [47,195887,11] (.rd 4295032831 4007037090460000 400703709046 [13,19,53] (.rd 2147483647 4007037090460000 400703709046 [19,17] (.rd 524287 281474439839743 400703709046 [] (.bp 262111 549686607871 [] (.rd 549686607871 4503032691679231 1478434533920 [41,7129,1279661] cE4_342) (.rd 262111 2198771594143 400703709046 [61,47,839] (.bp 262147 927623412613 [1769281] (.rd 927623412613 7054246396850000 705424639685 [11,89] (.rd 262111 17590239853567 705424639685 [23,13] (.rd 155383 166840907614207 705424639685 [11,251,1392851,67,829,17] (.udf 84 4)))) (.rd 262147 4007037090460000 400703709046 [23,3389,306253,2503,11,13,17,137,857581] (.udf 84 4)))))))))))

private def cE4_344 : Cert :=
  (.rd 4295032831 4006502393700000 400650239370 [13,19,53] (.rd 2147483647 4006502393700000 400650239370 [17] (.bp 262111 549686607871 [] (.rd 549686607871 4503032691679231 1477706906285 [41,7129,1279661] (.rd 4295032831 4503737066323951 1477706906285 [] (.rd 2147483647 14777069062850000 1477706906285 [] (.bp 155383 2199329516983 [1769281] (.dr 4398113619967 (.rd 2199329516983 17594636135863 4503689834911 [] (.rd 34360786951 45036898349110000 4503689834911 [577,11,19,2417,313,96935203] (.udf 84 6)))) (.rd 155383 166840907614207 1477706906285 [11,251,23,1392851,67] (.br 4398113619967 (.rd 4398113619967 22254170422240000 2225417042224 [2167447,127] (.rd 2147483647 22254170422240000 2225417042224 [] (.bp 34360786951 4398180729727 [] (.rd 4398180729727 45047634066280000 4504763406628 [180797,29,31] (.udf 84 6)) (.rd 34360786951 22254170422240000 2225417042224 [577,11,19,2417,313] (.udf 84 6))))) (.udf 84 6))))))) (.rd 262111 17590239853567 400650239370 [61,23,47,839,9811,13] (.udf 84 6)))))

private def cE4_345 : Cert :=
  (.rd 2147483647 696849120190000 69684912019 [] (.bp 57975799807 115951599613 [] (.rd 115951599613 1746413551010000 174641355101 [13,313,107] (.rd 4295032831 1746413551010000 174641355101 [53] (.rd 2147483647 1746413551010000 174641355101 [] (.bp 262111 274842779713 [524287] (.rd 274842779713 4790242820870000 479024282087 [11,53,107] (.udf 84 4)) (.rd 262111 549686607871 174641355101 [197] (.udf 84 4)))))) (.rd 57975799807 474937752018943 69684912019 [11] (.udf 84 4))))

private def cE4_346 : Cert :=
  (.rd 155383 2199329516983 31646686369 [47,195887,11] (.rd 4295032831 316466863690000 31646686369 [] (.rd 2147483647 316466863690000 31646686369 [19] (.rd 524287 281474439839743 31646686369 [] (.br 34360786951 (.rd 34360786951 4398180729727 400650239370 [37] (.rd 1769281 118736249750527 400650239370 [131,61,37,13,19,3943] (.rd 262111 549686607871 400650239370 [] cE4_344))) (.bp 1769281 57975799807 [] (.rd 155383 166840907614207 69684912019 [11,251,1392851,67,829,17] (.rd 4295032831 696849120190000 69684912019 [13] cE4_345)) (.rd 1769281 118736249750527 31646686369 [11,131,61,37,13,19,3943] (.udf 84 4))))))))

private def cE4_347 : Cert :=
  (.rd 4295032831 4503737066323951 1192454352786 [] (.rd 2147483647 11924543527860000 1192454352786 [] (.br 4398113619967 (.rd 4398113619967 16360284400360000 1636028440036 [2167447,127] (.rd 115951599613 16360284400360000 1636028440036 [] (.rd 2147483647 16360284400360000 1636028440036 [] (.bp 34360786951 4398180729727 [] (.rd 4398180729727 26050514249730000 2605051424973 [180797,29] (.udf 84 6)) (.rd 34360786951 16360284400360000 1636028440036 [577,11,19,313] (.udf 84 6)))))) (.udf 84 6))))

private def cE4_348 : Cert :=
  (.bp 155383 325865498407 [262147] (.rd 325865498407 10427695949023 376247504092 [13] (.rd 115951599613 3762475040920000 376247504092 [] (.rd 4295032831 3762475040920000 376247504092 [19] (.rd 2147483647 3762475040920000 376247504092 [17] (.bp 262111 549686607871 [] (.rd 549686607871 4503032691679231 1192454352786 [41,7129,1279661] (.rd 115951599613 11924543527860000 1192454352786 [13] cE4_347)) (.rd 262111 17590239853567 376247504092 [61,23,47,13] (.udf 84 6))))))) (.rd 155383 166840907614207 174624426565 [47,11,195887,251,1392851,67,59,829,17] (.udf 84 6)))

private def cE4_349 : Cert :=
  (.bp 57975799807 115951599613 [] (.rd 262111 274842779713 174624426565 [] (.rd 115951599613 1746244265650000 174624426565 [13,313,107] (.rd 4295032831 1746244265650000 174624426565 [53] (.rd 2147483647 1746244265650000 174624426565 [] (.rd 262147 1746244265650000 174624426565 [11,13] (.bp 262111 274842779713 [524287] (.rd 155383 1334745081479167 478896941483 [47,11,195887,251,31,6808861,59,572687] (.rd 274842779713 4788969414830000 478896941483 [11,53,107] (.udf 84 6))) (.rd 262111 549686607871 174624426565 [197] cE4_348))))))) (.rd 57975799807 474937752018943 69682216589 [11] (.bp 262111 137423224633 [262147] (.rd 137423224633 1413612696320000 141361269632 [23,13] (.rd 155383 166840907614207 141361269632 [47,11,195887,251,1392851,67] (.udf 84 6))) (.rd 262111 274842779713 69682216589 [] (.bp 262111 274842779713 [524287] (.rd 274842779713 933495883050000 93349588305 [11,53,107] (.udf 84 6)) (.rd 262111 549686607871 69682216589 [197] (.udf 84 6)))))))

private def cE4_350 : Cert :=
  (.rd 34360786951 4398180729727 31646130444 [59,37] (.rd 4295032831 316461304440000 31646130444 [] (.rd 2147483647 316461304440000 31646130444 [19] (.rd 524287 281474439839743 31646130444 [] (.bp 1769281 57975799807 [] (.rd 262147 696822165890000 69682216589 [23,306253,2503,17,137,857581] (.rd 4295032831 696822165890000 69682216589 [13] (.rd 2147483647 696822165890000 69682216589 [] cE4_349))) (.rd 1769281 118736249750527 31646130444 [11,131,61,37,13,19,3943] (.udf 84 6)))))))

private def cE4_351 : Cert :=
  (.rd 155383 325865498407 16473818032 [11,23,17] (.rd 2147483647 164738180320000 16473818032 [] (.rd 536866807 70368206127103 16473818032 [] (.rd 524287 164738180320000 16473818032 [13] (.br 17180131327 (.dr 34360786951 (.rd 17180131327 4007037090460000 400703709046 [13,11] (.rd 1769281 118736249750527 400703709046 [131,61,37,13,19,3943] cE4_343))) (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 31646686369 [11] (.rd 262111 274842779713 31646686369 [] cE4_346)) (.rd 262147 927623412613 16473818032 [11,31] (.br 34360786951 cE4_350 (.udf 84 4)))))))))

private def cE4_352 : Cert :=
  (.rd 2147483647 1018593281600000 101859328160 [19] (.rd 524287 281474439839743 101859328160 [] (.bp 262111 137423224633 [262147] (.rd 137423224633 3935968418230000 393596841823 [23,13] (.udf 84 6)) (.rd 262111 274842779713 101859328160 [] (.bp 262111 274842779713 [524287] (.rd 274842779713 1618380292450000 161838029245 [11,53,107] (.udf 84 6)) (.rd 262111 549686607871 101859328160 [197] (.udf 84 6)))))))

private def cE4_353 : Cert :=
  (.rd 2147483647 461428557250000 46142855725 [19] (.rd 524287 281474439839743 46142855725 [] (.bp 57975799807 115951599613 [] (.rd 115951599613 766428048120000 76642804812 [13,313,107] (.rd 17180131327 766428048120000 76642804812 [] (.rd 5091590143 766428048120000 76642804812 [] (.rd 2147483647 766428048120000 76642804812 [] (.rd 262147 766428048120000 76642804812 [] (.bp 262111 137423224633 [262147] (.rd 137423224633 1732877366280000 173287736628 [23,13] (.udf 84 4)) (.rd 262111 274842779713 76642804812 [] (.udf 84 4)))))))) (.rd 57975799807 461428557250000 46142855725 [11] (.udf 84 4)))))

private def cE4_354 : Cert :=
  (.rd 524287 256934643690000 25693464369 [13] (.bp 262147 34360131583 [] (.dr 34360786951 (.rd 34360131583 70369549481983 101865087776 [11] (.rd 1769281 118736249750527 101865087776 [11,131,61,37,13,19,3943] (.rd 262111 274842779713 101865087776 [] (.udf 84 4))))) (.rd 262147 927623412613 25693464369 [11,31] (.br 34360786951 (.rd 34360786951 4398180729727 101859328160 [37] (.rd 1769281 118736249750527 101859328160 [11,131,61,37,13,19,3943] (.rd 17180131327 1018593281600000 101859328160 [] (.rd 5091590143 1018593281600000 101859328160 [] cE4_352)))) (.bp 1769281 57975799807 [] (.rd 262147 461428557250000 46142855725 [23,306253,2503,17,137,857581] (.rd 17180131327 461428557250000 46142855725 [] (.rd 5091590143 461428557250000 46142855725 [] cE4_353))) (.rd 1769281 118736249750527 25693464369 [11,131,61,37,13,19,3943] (.udf 84 4)))))))

private def cE4_355 : Cert :=
  (.bp 1769281 57975799807 [] (.rd 5091590143 461421466030000 46142146603 [] (.rd 2147483647 461421466030000 46142146603 [19] (.rd 524287 281474439839743 46142146603 [] (.bp 57975799807 115951599613 [] (.rd 115951599613 766408484440000 76640848444 [13,313,107] (.udf 84 4)) (.rd 57975799807 461421466030000 46142146603 [11] (.udf 84 4)))))) (.rd 1769281 118736249750527 25693244502 [11,131,61,37,13,19,3943] (.udf 84 4)))

private def cE4_356 : Cert :=
  (.rd 5091590143 102957796040000 10295779604 [281,137,89] (.rd 2147483647 102957796040000 10295779604 [] (.rd 536866807 70368206127103 10295779604 [] (.rd 524287 102957796040000 10295779604 [] (.br 17180131327 (.rd 17180131327 256934643690000 25693464369 [293,13,11] (.rd 5091590143 256934643690000 25693464369 [3793] (.rd 2147483647 256934643690000 25693464369 [] cE4_354))) (.bp 262147 34360131583 [] (.rd 34360131583 70369549481983 14700763280 [11] (.rd 262111 274842779713 14700763280 [] (.rd 5091590143 147007632800000 14700763280 [] (.rd 2147483647 147007632800000 14700763280 [] (.rd 524287 147007632800000 14700763280 [13] (.br 34360786951 (.rd 34360786951 4398180729727 25693244502 [59,37] (.rd 5091590143 256932445020000 25693244502 [3793] (.rd 2147483647 256932445020000 25693244502 [] (.rd 524287 256932445020000 25693244502 [] cE4_355)))) (.udf 84 4))))))) (.rd 262147 927623412613 10295779604 [11,31] (.br 34360786951 (.rd 34360786951 4398180729727 14700643318 [59,37] (.udf 84 4)) (.udf 84 4)))))))))

private def cE4_357 : Cert :=
  (.rd 536866807 13171920050000 1317192005 [59,3299] (.rd 524287 13171920050000 1317192005 [22039] (.br 2147483647 (.rd 2147483647 34068129130000 3406812913 [9241,17] (.rd 536866807 34068129130000 3406812913 [] (.rd 524287 34068129130000 3406812913 [67,17] (.br 4295032831 (.rd 4295032831 164738180320000 16473818032 [29,13,204331,13807,241,61,109] cE4_351) (.bp 155383 5091590143 [] cE4_356 (.rd 155383 325865498407 3406812913 [11,23,17] (.udf 84 4))))))) (.br 4295032831 (.rd 4295032831 18998271680000 1899827168 [19,29,13,204331,13807,241] (.rd 536866807 18998271680000 1899827168 [] (.rd 524287 18998271680000 1899827168 [67] (.bp 155383 5091590143 [] (.rd 5091590143 30306577770000 3030657777 [281,137,89] (.udf 84 4)) (.rd 155383 325865498407 1899827168 [11,23,17] (.udf 84 4)))))) (.udf 84 4)))))

private def cE4_358 : Cert :=
  (.rd 131071 67108351 57067446 [] (.rd 262147 34360131583 57067446 [] (.rd 262111 137423224633 57067446 [131,28627] (.bp 131071 67108351 [] (.rd 67108351 536866807 381410051 [] (.rd 524287 3814100510000 381410051 [23] (.bp 67108351 536866807 [] (.dr 1073758207 cE4_357) (.rd 67108351 2199006445567 381410051 [761,11,18583] (.br 1073758207 (.rd 1073758207 5915263430000 591526343 [17,257] (.rd 524287 5915263430000 591526343 [] (.br 2147483647 (.rd 2147483647 8164061730000 816406173 [9241,17] (.udf 84 4)) (.udf 84 4)))) (.udf 84 4)))))) (.rd 131071 68718952447 57067446 [11,8941,13,61,151] (.udf 84 4))))))

private def cE4_359 : Cert :=
  (.rd 116917561 3741361951 185739617 [13,79] (.rd 262111 274842779713 185739617 [] (.rd 16248823 1857396170000 185739617 [] (.rd 524287 1857396170000 185739617 [] (.bp 67108351 536866807 [] (.rd 536866807 2839923480000 283992348 [29,59] (.rd 16248823 2839923480000 283992348 [] (.rd 524287 2839923480000 283992348 [] (.br 1073758207 (.rd 1073758207 3861133150000 386113315 [17,257] (.udf 84 4)) (.udf 84 4))))) (.rd 67108351 1857396170000 185739617 [761,11,18583] (.udf 84 4)))))))

private def cE4_360 : Cert :=
  (.rd 262111 137423224633 34676239 [28627] (.bp 131071 67108351 [] (.rd 67108351 536866807 71751885 [31] (.rd 16248823 717518850000 71751885 [17] (.rd 524287 717518850000 71751885 [19] (.bp 223 116916223 [] (.rd 116916223 1857429940000 185742994 [17] (.rd 16248823 1857429940000 185742994 [] (.rd 524287 1857429940000 185742994 [] (.bp 67108351 536866807 [] (.rd 536866807 2840002420000 284000242 [29,59] (.rd 116916223 2840002420000 284000242 [] (.rd 16248823 2840002420000 284000242 [] (.rd 524287 2840002420000 284000242 [] (.br 1073758207 (.rd 1073758207 3861279080000 386127908 [17,257] (.udf 84 4)) (.udf 84 4)))))) (.rd 67108351 1857429940000 185742994 [761,11,18583] (.udf 84 4)))))) (.rd 223 116917561 71751885 [] (.bp 223 116917561 [262147] cE4_359 (.rd 223 1108813087 71751885 [17,13,113,11,3347,31] (.udf 84 4)))))))) (.rd 131071 68718952447 34676239 [11,8941,13,61,151] (.udf 84 4))))

private def cE4_361 : Cert :=
  (.rd 223 116917561 62991836 [] (.bp 223 116917561 [262147] (.rd 116917561 3741361951 136573997 [13,79] (.rd 262111 549686607871 136573997 [197] (.rd 16777183 1365739970000 136573997 [] (.rd 2031103 1365739970000 136573997 [] (.bp 67108351 536866807 [] (.rd 536866807 1831710280000 183171028 [29,59] (.udf 84 4)) (.rd 67108351 1365739970000 136573997 [761,11,18583] (.udf 84 4))))))) (.rd 223 1108813087 62991836 [17,47,11,3347,31] (.udf 84 4))))

private def cE4_362 : Cert :=
  (.rd 16777183 324924840000 32492484 [19,17,33773] (.rd 2031103 324924840000 32492484 [] (.rd 262111 137423224633 32492484 [28627] (.bp 131071 67108351 [] (.rd 67108351 536866807 62991836 [31] (.rd 16777183 629918360000 62991836 [17] (.rd 2031103 629918360000 62991836 [11] (.bp 223 116916223 [] (.rd 116916223 1365758230000 136575823 [17] (.rd 16777183 1365758230000 136575823 [] (.rd 2031103 1365758230000 136575823 [] (.bp 67108351 536866807 [] (.rd 536866807 1831743120000 183174312 [29,59] (.udf 84 4)) (.rd 67108351 1365758230000 136575823 [761,11,18583] (.udf 84 4)))))) cE4_361)))) (.rd 131071 68718952447 32492484 [11,8941,13,61,151] (.udf 84 4))))))

private def cE4_363 : Cert :=
  (.rd 2031103 16248823 11064259 [] (.rd 131071 67108351 11064259 [71] (.rd 223 116916223 11064259 [839,23] (.rd 262147 34360131583 11064259 [] (.rd 262111 110642590000 11064259 [131] (.bp 2031103 16248823 [] (.rd 16248823 346762390000 34676239 [37,11,68699] (.rd 524287 346762390000 34676239 [59,20897] cE4_360)) (.rd 2031103 110642590000 11064259 [79,317] (.bp 524287 16777183 [] cE4_362 (.rd 524287 110642590000 11064259 [59,20897] (.udf 84 4))))))))))

private def cE4_364 : Cert :=
  (.br 524287 (.rd 524287 16777183 1716077 [] (.rd 262147 17160770000 1716077 [] (.rd 262111 17160770000 1716077 [13] (.rd 155383 5091590143 1716077 [] (.bp 223 1769281 [3967] (.rd 1769281 57975799807 57067446 [11,2089,379,13] (.rd 524287 570674460000 57067446 [59,20897,19] cE4_358)) (.rd 223 7077127 1716077 [] (.bp 3967 2031103 [] cE4_363 (.rd 3967 519962623 1716077 [11] (.bp 131071 4194271 [] (.rd 4194271 33554167 2904411 [] (.rd 262147 29044110000 2904411 [] (.rd 262111 29044110000 2904411 [] (.bp 223 7077127 [3967] (.rd 7077127 49260210000 4926021 [197,5783] (.udf 84 4)) (.rd 223 116916223 2904411 [17,839,23,461] (.udf 84 4)))))) (.rd 131071 67108351 1716077 [71] (.udf 84 4))))))))))) (.bp 223 1769281 [3967] (.udf 76 4) (.rd 223 7077127 401594 [] (.udf 75 4))))

private def cE4_365 : Cert :=
  (.rd 524221 4016420000 401642 [] (.rd 155383 4016420000 401642 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 650998 [13] (.rd 524221 6509980000 650998 [37] (.rd 155383 5091590143 650998 [] (.bp 223 1769281 [3967] (.rd 1769281 14154247 1029970 [13] (.udf 84 4)) (.rd 223 7077127 650998 [] (.bp 3967 2031103 [] (.rd 2031103 16248823 958074 [] (.udf 84 4)) (.rd 3967 519962623 650998 [11] (.udf 84 4)))))))) (.rd 524287 16777183 401642 [] (.bp 223 1769281 [3967] (.udf 84 4) (.rd 223 7077127 401642 [] (.udf 84 4)))))))

private def cE4_366 : Cert :=
  (.rd 155383 2273820000 227382 [] (.bp 8191 1048447 [] (.rd 262147 2903510000 290351 [] (.rd 155383 2903510000 290351 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 401538 [13] (.rd 262147 4015380000 401538 [] (.rd 155383 4015380000 401538 [] (.bp 223 1769281 [3967] (.rd 1769281 14154247 519420 [13] (.udf 84 4)) (.rd 223 7077127 401538 [] (.bp 3967 2031103 [] (.rd 2031103 16248823 500480 [] (.udf 84 4)) (.rd 3967 519962623 401538 [11] (.udf 84 4)))))))) (.rd 524287 16777183 290351 [] (.bp 223 1769281 [3967] (.udf 84 4) (.rd 223 7077127 290351 [] (.udf 84 4))))))) (.rd 8191 2147205121 227382 [1531,11,19] (.bp 524287 1048573 [] (.rd 1048573 2147477503 290342 [13] (.udf 84 4)) (.rd 524287 16777183 227382 [] (.udf 84 4))))))

private def cE4_367 : Cert :=
  (.rd 155383 988150000 98815 [89,37] (.bp 8191 262111 [] (.rd 155383 1586110000 158611 [] (.br 262147 (.rd 262147 4015940000 401594 [2017,47] (.rd 155383 4015940000 401594 [] (.bp 262111 524221 [] (.dr 524287 cE4_341) (.rd 262111 4015940000 401594 [13,137,761,41,5197,71] cE4_364)))) (.bp 262111 524221 [] (.rd 524221 2274210000 227421 [17,41,1447,29,43] (.rd 155383 2274210000 227421 [] (.br 524287 cE4_365 (.udf 74 4)))) (.rd 262111 1586110000 158611 [13,137,761,41,5197] (.br 524287 (.rd 262111 2274090000 227409 [71] (.rd 155383 2274090000 227409 [] (.bp 524287 1048573 [] (.rd 1048573 2147477503 290386 [13] (.udf 84 4)) (.rd 524287 16777183 227409 [] (.udf 84 4))))) (.udf 73 4)))))) (.rd 8191 1048447 98815 [] (.br 262147 (.rd 262147 1585980000 158598 [2017,47] (.rd 155383 1585980000 158598 [] (.br 524287 (.rd 262147 2273820000 227382 [] cE4_366) (.udf 70 4)))) (.udf 68 4)))))

private def cE4_368 : Cert :=
  (.rd 8191 262111 13215 [] (.bp 607 19423 [] (.rd 19423 155383 41348 [] (.bp 3967 126943 [] (.rd 126943 16248703 61322 [211] (.rd 223 8662657 61322 [17] (.br 131071 (.rd 131071 4194271 115233 [11,13] cE4_327) (.bp 19423 155383 [] cE4_328 (.rd 19423 613220000 61322 [11,2693] (.bp 8191 262111 [] (.rd 19423 636452863 80049 [] (.br 262147 (.rd 262147 1152380000 115238 [2017,47] (.udf 60 4)) (.udf 58 4))) (.rd 8191 1048447 61322 [] (.udf 53 4)))))))) (.rd 3967 2031103 41348 [] (.br 131071 (.rd 131071 4194271 60403 [11,13] (.bp 19423 155383 [] cE4_367 (.rd 19423 604030000 60403 [11,2693] (.bp 8191 262111 [] (.rd 19423 636452863 78490 [] (.br 262147 (.rd 262147 1120350000 112035 [2017,47] (.bp 262111 524221 [] (.rd 524221 1424870000 142487 [17,41,1447,29,43] (.udf 73 4)) (.rd 262111 1120350000 112035 [13,137,761,41,5197] (.udf 72 4)))) (.udf 70 4))) (.rd 8191 1048447 60403 [] (.udf 65 4)))))) (.bp 19423 155383 [] (.rd 155383 563400000 56340 [89,37] (.bp 8191 262111 [] (.rd 155383 717660000 71766 [] (.br 262147 (.rd 262147 988190000 98819 [2017,47] (.udf 58 4)) (.udf 56 4))) (.rd 8191 1048447 56340 [] (.udf 51 4)))) (.rd 19423 413480000 41348 [11,2693] (.udf 48 4))))))) (.rd 607 9943873 13215 [11,29] (.udf 48 4))))

private def cE4_369 : Cert :=
  (.br 31 (.dr 127 (.rd 31 991 152 [13] (.rd 19 607 152 [] (.bp 7 223 [] (.rd 223 1783 477 [] (.bp 19 607 [] (.rd 607 19423 2223 [] (.rd 223 991457 2223 [17,13,11] (.rd 31 3967 2223 [] (.bp 31 3967 [] (.rd 223 1769281 5057 [13] (.bp 3967 7933 [] (.dr 8191 (.rd 7933 63463 13947 [] (.rd 223 6220361 13947 [11] cE4_1))) (.rd 3967 126943 5057 [] (.br 8191 (.bp 8191 16381 [] cE4_304 cE4_368) (.udf 48 4))))) (.rd 31 37633 2223 [59] (.udf 48 4)))))) (.rd 19 18125 477 [11,71,37] (.bp 31 991 [] (.rd 991 7927 920 [] (.rd 19 34959 920 [] (.bp 223 1783 [] (.rd 1783 228223 1899 [17] (.rd 19 37657 1899 [] (.bp 991 7927 [] (.rd 7927 24970000 2497 [83,29,1367] (.udf 48 4)) (.rd 991 2029567 1899 [19,67] (.udf 48 4))))) (.rd 223 410319 920 [17] (.udf 48 4))))) (.rd 31 3967 477 [] (.udf 48 4)))))) (.rd 7 433 152 [] (.bp 7 433 [31] (.rd 433 3463 235 [] (.udf 48 4)) (.rd 7 1063 152 [] (.bp 19 607 [] (.rd 7 2841 203 [] (.udf 48 4)) (.rd 19 5775 152 [11] (.udf 48 4)))))))))) (.bp 19 37 [] (.rd 37 6363 86 [] (.br 127 (.rd 127 66801 263 [17] (.rd 7 1777 263 [11] (.udf 48 4))) (.udf 48 4))) (.rd 19 151 26 [] (.udf 48 4))))

private def cE4_370 : Cert :=
  (.br 31 (.rd 7 223 17 [] (.bp 31 61 [] (.rd 61 487 24 [11] (.bp 5 79 [] (.br 127 (.rd 127 11937 47 [11,17] (.bp 79 157 [] (.rd 127 17017 67 [] (.bp 7 223 [] (.rd 223 1783 97 [] (.rd 127 24637 97 [] (.bp 157 313 [] (.rd 313 2503 140 [] (.udf 48 4)) (.rd 157 5023 97 [] (.udf 48 4))))) (.rd 7 853 67 [] (.udf 48 4)))) (.rd 79 631 47 [] (.udf 48 4)))) (.udf 48 4)) (.rd 5 139 24 [] (.br 127 (.rd 127 7619 30 [11,17] (.udf 48 4)) (.udf 48 4))))) (.rd 31 991 17 [13] (.udf 48 4)))) (.udf 48 4))

private def certE4 : Cert :=
  (.br 3 (.bp 3 5 [] (.rd 5 19 5 [] (.br 7 (.bp 7 13 [] (.dr 31 (.rd 13 103 65 [] (.rd 5 79 65 [] (.bp 5 79 [] (.dr 127 (.rd 79 631 342 [] (.rd 13 1663 342 [] (.bp 79 631 [] (.rd 631 940189 745 [13,61,17] (.bp 13 1663 [] (.rd 1663 3405823 1350 [53] (.udf 48 4)) (.rd 13 19369 745 [] (.udf 48 4)))) (.rd 79 10111 342 [] (.udf 48 4)))))) (.rd 5 649 65 [11] (.bp 13 103 [] (.dr 127 (.rd 103 823 171 [] (.udf 48 4))) (.rd 13 1663 65 [] (.br 127 (.rd 127 33273 131 [11,17] (.udf 48 4)) (.udf 48 4))))))))) (.rd 7 153 11 [] (.bp 5 19 [] (.rd 7 223 26 [] cE4_369) (.rd 5 79 11 [] cE4_370)))) (.udf 48 4))) (.rd 3 11 3 [] (.br 7 (.bp 3 11 [] (.rd 11 43 5 [] (.bp 7 13 [] (.rd 13 103 9 [] (.br 31 (.bp 11 43 [] (.rd 43 1547 18 [] (.bp 31 61 [] (.rd 61 487 25 [11] (.rd 43 2149 25 [] (.bp 13 103 [] (.rd 103 823 33 [] (.udf 48 4)) (.rd 13 649 25 [] (.udf 48 4))))) (.rd 31 991 18 [13] (.udf 48 4)))) (.rd 11 285 13 [] (.udf 48 4))) (.udf 48 4))) (.rd 7 69 5 [] (.udf 48 4)))) (.rd 3 23 4 [] (.bp 7 13 [] (.rd 13 103 5 [] (.udf 48 4)) (.rd 7 55 4 [] (.udf 48 4))))) (.udf 48 4)))) (.udf 48 4))

private def initState : State :=
  { pIn := [], pNum := 1, pDen := 1, v2S := 0, vzS := 0, used := [], hasMod2 := false, roots := R0List, lbs := [] }

private def cfgA16 : Cfg :=
  { upNum := 2 * 65536, upDen := 65537, aMin := 16, aMax := some 16, eMin := 2, maxVz := none }

private def cfgE2 : Cfg :=
  { upNum := 2 * zVal ^ 2, upDen := zVal ^ 2 + 1, aMin := 48, aMax := none, eMin := 2, maxVz := some 1 }

private def cfgE4 : Cfg :=
  { upNum := 2, upDen := 1, aMin := 48, aMax := none, eMin := 4, maxVz := none }

private theorem mWits_ok : checkFamWits 82 mExempt (fun k => 2 ^ k - 1) mersenneCompWits = true := by
  decide +kernel

private theorem z1Wits_ok : checkFamWits 33 z1Exempt (fun m => 2 ^ (2 * m) * zVal - 1) z1CompWits = true := by
  decide +kernel

private theorem z2Wits_ok : checkFamWits 25 z2Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 2 - 1) z2CompWits = true := by
  decide +kernel

private theorem z3Wits_ok : checkFamWits 17 z3Exempt (fun m => 2 ^ (2 * m) * zVal ^ 3 - 1) z3CompWits = true := by
  decide +kernel

private theorem z4Wits_ok : checkFamWits 9 z4Exempt (fun m => 2 ^ (2 * m + 1) * zVal ^ 4 - 1) z4CompWits = true := by
  decide +kernel

private theorem certA16_ok : checkCert cfgA16 certA16 initState = true := by decide +kernel
private theorem certE2_ok : checkCert cfgE2 certE2 initState = true := by decide +kernel
private theorem certE4_ok : checkCert cfgE4 certE4 initState = true := by decide +kernel

end OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H2

open OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H2 := by
  intro n hn hrep ht
  obtain ⟨P, a, e, hD⟩ := extract_H2Data hn hrep ht
    mersenneCompWits z1CompWits z2CompWits z3CompWits z4CompWits
    mWits_ok z1Wits_ok z2Wits_ok z3Wits_ok z4Wits_ok
  have hInit : StateValid P initState :=
    ⟨List.nodup_nil, by simp [initState], rfl, rfl, by simp [initState], by simp [initState],
      by simp [initState], by simp [initState], fun r hr _ => Or.inr hr, by simp [initState]⟩
  have hlt1_2a : (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (Nat.succ_pos _))]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
  have hlt1_ze : (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (Nat.succ_pos _))]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
  have hpos_2a : (0 : ℚ) < ((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ) :=
    div_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hpos_ze : (0 : ℚ) < ((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ) :=
    div_pos (Nat.cast_pos.mpr (Nat.pow_pos zVal_prime.pos)) (Nat.cast_pos.mpr (Nat.succ_pos _))
  rcases hD.a_cases with ha16 | ha48
  · have hC : CfgValid cfgA16 P a e := by
      refine ⟨by decide, ?_, by dsimp [cfgA16]; omega, fun M hM => by simp [cfgA16] at hM; omega, hD.e_ge2, fun M hM => by simp [cfgA16] at hM⟩
      rw [hD.prod_eq, ha16]
      dsimp only [cfgA16]
      have h1 : (2 * (((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ))) = ((2 * 65536 : ℕ) : ℚ) / (65537 : ℚ) := by
        norm_num
      have h2 : (0 : ℚ) < 2 * (((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ)) := by norm_num
      calc 2 * (((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ)) * (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ))
          < 2 * (((2 ^ 16 : ℕ) : ℚ) / ((2 ^ 16 + 1 : ℕ) : ℚ)) * 1 := mul_lt_mul_of_pos_left hlt1_ze h2
        _ = ((2 * 65536 : ℕ) : ℚ) / (65537 : ℚ) := by rw [mul_one, h1]
    exact checkCert_sound hD hC mersenneCompWits z1CompWits z2CompWits z3CompWits z4CompWits
      mWits_ok z1Wits_ok z2Wits_ok z3Wits_ok z4Wits_ok certA16 initState certA16_ok hInit
  · by_cases he2 : e = 2
    · have hC : CfgValid cfgE2 P a e := by
        refine ⟨Nat.succ_pos _, ?_, ha48, fun M hM => by simp [cfgE2] at hM, by dsimp [cfgE2]; omega,
          fun M hM => by simp [cfgE2] at hM; subst hM; have := hD.vz_sum; omega⟩
        rw [hD.prod_eq, he2]
        dsimp only [cfgE2]
        have hpos_z2 : (0 : ℚ) < ((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ) := by
          rw [← he2]; exact hpos_ze
        have hlt : 2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) * (((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ)) <
            2 * 1 * (((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ)) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt1_2a (by norm_num)) hpos_z2
        refine lt_of_lt_of_eq hlt ?_
        rw [mul_one, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      exact checkCert_sound hD hC mersenneCompWits z1CompWits z2CompWits z3CompWits z4CompWits
        mWits_ok z1Wits_ok z2Wits_ok z3Wits_ok z4Wits_ok certE2 initState certE2_ok hInit
    · have he4 : 4 ≤ e := by have := hD.e_ge2; have := hD.e_even; omega
      have hC : CfgValid cfgE4 P a e := by
        refine ⟨by decide, ?_, ha48, fun M hM => by simp [cfgE4] at hM, he4, fun M hM => by simp [cfgE4] at hM⟩
        rw [hD.prod_eq]
        dsimp only [cfgE4]
        simpa using mul_lt_two_rat hpos_2a hlt1_2a hlt1_ze
      exact checkCert_sound hD hC mersenneCompWits z1CompWits z2CompWits z3CompWits z4CompWits
        mWits_ok z1Wits_ok z2Wits_ok z3Wits_ok z4Wits_ok certE4 initState certE4_ok hInit
