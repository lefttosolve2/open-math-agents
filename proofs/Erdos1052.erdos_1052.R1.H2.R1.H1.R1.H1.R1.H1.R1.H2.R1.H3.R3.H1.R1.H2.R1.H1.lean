import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1
import Mathlib

/-!
Proof of `H1` of the reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R1`
(reduction by epowell40, PR 72638): a prime `q ∈ P` below `2 ^ 258` with `q % 3 = 2` that divides the
Fermat number `2 ^ 2 ^ t + 1` (`20 ≤ t ≤ 256`) has the form `k * 2 ^ (t + 2) + 1` with `2048 < k`.

* Part A (Lucas): the order of `2` modulo `q` is `2 ^ (t + 1)`, so `q ≡ 1 (mod 8)`, `2` is a square
  modulo `q`, Euler's criterion gives `2 ^ (q / 2) = 1`, hence `2 ^ (t + 2) ∣ q - 1`.
* Part B (finite check by the kernel): among `k ≤ 2048` with `k * 2 ^ (t + 2) + 1 < 2 ^ 258` and residue
  `2` mod `3`, exactly fourteen pairs `(t, k)` give a divisor of `2 ^ 2 ^ t + 1`. For each level `t` one
  squaring chain for `2 ^ 2 ^ t` runs modulo the product of all candidates of that level.
* Part C (successor factors): every prime above `3` dividing `p + 1` for `p ∈ P` lies in `P`, no prime
  above `3` divides the product of the `p + 1` twice, and `3` divides it at most seven times. Each of the
  fourteen divisors breaks one of these rules after at most three successor steps; the last one
  (`t = 228`, `k = 58`) needs the 228-bit prime factor of `q + 1`, certified by Lucas's test.
-/

namespace Desk2FermatSmall

/-! Part A: prime divisors of Fermat numbers (Lucas). -/

theorem fermat_div_form {q t : ℕ} (hq : q.Prime) (ht : 2 ≤ t) (hd : q ∣ 2 ^ 2 ^ t + 1) :
    2 ^ (t + 2) ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : (2:ℕ) ∣ 2 ^ 2 ^ t := dvd_pow_self 2 (by positivity)
    have h3 : (2:ℕ) ∣ 1 := (Nat.dvd_add_right h2).mp hd
    omega
  have : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have h1 : (2 : ZMod q) ^ 2 ^ t = -1 := by
    have h0 : ((2 ^ 2 ^ t + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : ¬ (2 : ZMod q) ^ 2 ^ t = 1 := by
    rw [h1]; exact ZMod.neg_one_ne_one
  have hord : orderOf (2 : ZMod q) = 2 ^ (t + 1) := by
    apply orderOf_eq_prime_pow hne
    rw [pow_succ, pow_mul, h1]; norm_num
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  have hdvd1 : 2 ^ (t + 1) ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one h20
  have h8 : q % 8 = 1 := by
    have h8d : 2 ^ 3 ∣ q - 1 := dvd_trans (pow_dvd_pow 2 (by omega : 3 ≤ t + 1)) hdvd1
    norm_num at h8d
    have := hq.two_le
    omega
  have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
  have heu : (2 : ZMod q) ^ (q / 2) = 1 := (ZMod.euler_criterion q h20).mp hsq
  have hh : 2 ^ (t + 1) ∣ q / 2 := hord ▸ orderOf_dvd_of_pow_eq_one heu
  obtain ⟨c, hc⟩ := hh
  refine ⟨c, ?_⟩
  rw [pow_succ, mul_comm (2 ^ (t + 1)) 2, mul_assoc, ← hc]
  omega


/-! Part B: for multipliers k ≤ 2048, the only Fermat divisors k * 2 ^ (t + 2) + 1 with residue 2 mod 3
are the fourteen listed in `hits`. Checked by one squaring chain per level t modulo the product of all candidates. -/

def qv (t k : ℕ) : ℕ := k * 2 ^ (t + 2) + 1

def sq (M : ℕ) : ℕ → ℕ
  | 0 => 2 % M
  | i + 1 => sq M i * sq M i % M

theorem sq_eq (M i : ℕ) : sq M i = 2 ^ 2 ^ i % M := by
  induction i with
  | zero => simp [sq]
  | succ i ih =>
    rw [sq, ih, ← Nat.mul_mod, ← pow_add, ← two_mul, pow_succ, mul_comm (2 ^ i) 2]

def hits : List (ℕ × ℕ) := [(23, 5), (36, 10), (55, 29), (58, 190), (62, 697), (71, 683), (73, 5), (77, 425), (81, 542), (91, 1421), (117, 14), (125, 5), (144, 34), (228, 58)]

def ks (t : ℕ) : List ℕ :=
  (List.range 2049).filter (fun k => decide (qv t k < 2 ^ 258) && decide (qv t k % 3 = 2))

def chk (t : ℕ) : Bool :=
  let M := ((ks t).map (qv t)).prod
  let R := sq M t
  (ks t).all (fun k => decide ((R + 1) % qv t k ≠ 0) || decide ((t, k) ∈ hits))

theorem chunk0 : (List.range' 20 10).all chk = true := by decide +kernel

theorem chunk1 : (List.range' 30 10).all chk = true := by decide +kernel

theorem chunk2 : (List.range' 40 10).all chk = true := by decide +kernel

theorem chunk3 : (List.range' 50 10).all chk = true := by decide +kernel

theorem chunk4 : (List.range' 60 10).all chk = true := by decide +kernel

theorem chunk5 : (List.range' 70 10).all chk = true := by decide +kernel

theorem chunk6 : (List.range' 80 10).all chk = true := by decide +kernel

theorem chunk7 : (List.range' 90 10).all chk = true := by decide +kernel

theorem chunk8 : (List.range' 100 10).all chk = true := by decide +kernel

theorem chunk9 : (List.range' 110 10).all chk = true := by decide +kernel

theorem chunk10 : (List.range' 120 10).all chk = true := by decide +kernel

theorem chunk11 : (List.range' 130 10).all chk = true := by decide +kernel

theorem chunk12 : (List.range' 140 10).all chk = true := by decide +kernel

theorem chunk13 : (List.range' 150 10).all chk = true := by decide +kernel

theorem chunk14 : (List.range' 160 10).all chk = true := by decide +kernel

theorem chunk15 : (List.range' 170 10).all chk = true := by decide +kernel

theorem chunk16 : (List.range' 180 10).all chk = true := by decide +kernel

theorem chunk17 : (List.range' 190 10).all chk = true := by decide +kernel

theorem chunk18 : (List.range' 200 10).all chk = true := by decide +kernel

theorem chunk19 : (List.range' 210 10).all chk = true := by decide +kernel

theorem chunk20 : (List.range' 220 10).all chk = true := by decide +kernel

theorem chunk21 : (List.range' 230 10).all chk = true := by decide +kernel

theorem chunk22 : (List.range' 240 10).all chk = true := by decide +kernel

theorem chunk23 : (List.range' 250 7).all chk = true := by decide +kernel

theorem chk_of (t : ℕ) (h1 : 20 ≤ t) (h2 : t ≤ 256) : chk t = true := by
  have key : ∀ a n, (List.range' a n).all chk = true → a ≤ t → t < a + n → chk t = true :=
    fun a n h ha hb => List.all_eq_true.mp h t (List.mem_range'_1.mpr ⟨ha, hb⟩)
  by_cases c0 : t < 30
  · exact key 20 10 chunk0 (by omega) c0
  by_cases c1 : t < 40
  · exact key 30 10 chunk1 (by omega) c1
  by_cases c2 : t < 50
  · exact key 40 10 chunk2 (by omega) c2
  by_cases c3 : t < 60
  · exact key 50 10 chunk3 (by omega) c3
  by_cases c4 : t < 70
  · exact key 60 10 chunk4 (by omega) c4
  by_cases c5 : t < 80
  · exact key 70 10 chunk5 (by omega) c5
  by_cases c6 : t < 90
  · exact key 80 10 chunk6 (by omega) c6
  by_cases c7 : t < 100
  · exact key 90 10 chunk7 (by omega) c7
  by_cases c8 : t < 110
  · exact key 100 10 chunk8 (by omega) c8
  by_cases c9 : t < 120
  · exact key 110 10 chunk9 (by omega) c9
  by_cases c10 : t < 130
  · exact key 120 10 chunk10 (by omega) c10
  by_cases c11 : t < 140
  · exact key 130 10 chunk11 (by omega) c11
  by_cases c12 : t < 150
  · exact key 140 10 chunk12 (by omega) c12
  by_cases c13 : t < 160
  · exact key 150 10 chunk13 (by omega) c13
  by_cases c14 : t < 170
  · exact key 160 10 chunk14 (by omega) c14
  by_cases c15 : t < 180
  · exact key 170 10 chunk15 (by omega) c15
  by_cases c16 : t < 190
  · exact key 180 10 chunk16 (by omega) c16
  by_cases c17 : t < 200
  · exact key 190 10 chunk17 (by omega) c17
  by_cases c18 : t < 210
  · exact key 200 10 chunk18 (by omega) c18
  by_cases c19 : t < 220
  · exact key 210 10 chunk19 (by omega) c19
  by_cases c20 : t < 230
  · exact key 220 10 chunk20 (by omega) c20
  by_cases c21 : t < 240
  · exact key 230 10 chunk21 (by omega) c21
  by_cases c22 : t < 250
  · exact key 240 10 chunk22 (by omega) c22
  exact key 250 7 chunk23 (by omega) (by omega)

theorem B_sound (t k : ℕ) (ht1 : 20 ≤ t) (ht2 : t ≤ 256) (hk : k ≤ 2048) (hq : qv t k < 2 ^ 258)
    (h3 : qv t k % 3 = 2) (hd : qv t k ∣ 2 ^ 2 ^ t + 1) : (t, k) ∈ hits := by
  have hc := chk_of t ht1 ht2
  have hmem : k ∈ ks t := by
    simp only [ks, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, hq, h3⟩
  have hM : qv t k ∣ ((ks t).map (qv t)).prod := List.dvd_prod (List.mem_map_of_mem hmem)
  have h := List.all_eq_true.mp hc k hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exfalso; apply h
    rw [sq_eq, Nat.add_mod, Nat.mod_mod_of_dvd _ hM, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hd
  · exact h

/-! Part C: the successor-factor ledger. Every prime above 3 dividing p + 1 for some p ∈ P is in P,
no prime above 3 divides the product of the p + 1 twice, and 3 divides it at most seven times. -/

theorem cop23 {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (a : ℕ) : Nat.Coprime r (2 ^ a * 3 ^ 7) :=
  Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)))
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)))

theorem mem_succ {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    {s r : ℕ} (hs : s ∈ P) (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ s + 1) : r ∈ P := by
  obtain ⟨a, ha⟩ := hl
  have h1 : r ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p :=
    dvd_trans hd (dvd_trans (Finset.dvd_prod_of_mem (fun p => p + 1) hs) ha)
  have h2 := (cop23 hr hr3 a).dvd_of_dvd_mul_left h1
  obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp h2
  have := (Nat.prime_dvd_prime_iff_eq hr (hP p (Finset.mem_of_mem_erase hp)).1).mp hrp
  rw [this]; exact Finset.mem_of_mem_erase hp

theorem sq_contra {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    {F : Finset ℕ} (hF : F ⊆ P) {r : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (hd : r ^ 2 ∣ ∏ p ∈ F, (p + 1)) : False := by
  obtain ⟨a, ha⟩ := hl
  have h1 : r ^ 2 ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p :=
    dvd_trans hd (dvd_trans (Finset.prod_dvd_prod_of_subset F P _ hF) ha)
  have h2 : r ^ 2 ∣ ∏ p ∈ P.erase 547, p := (Nat.Coprime.pow_left 2 (cop23 hr hr3 a)).dvd_of_dvd_mul_left h1
  have hS : ∀ p ∈ P.erase 547, p.Prime := fun p hp => (hP p (Finset.mem_of_mem_erase hp)).1
  have hrS : r ∈ P.erase 547 := by
    obtain ⟨p, hp, hrp⟩ :=
      (Prime.dvd_finset_prod_iff hr.prime _).mp (dvd_trans (dvd_pow_self r two_ne_zero) h2)
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hp)).mp hrp]
  rw [← Finset.mul_prod_erase (P.erase 547) (fun p => p) hrS, pow_two] at h2
  have h3 : r ∣ ∏ p ∈ (P.erase 547).erase r, p := Nat.dvd_of_mul_dvd_mul_left hr.pos h2
  obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp h3
  have := (Nat.prime_dvd_prime_iff_eq hr (hS p (Finset.mem_of_mem_erase hp))).mp hrp
  exact (Finset.ne_of_mem_erase hp) this.symm

theorem three_contra {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    {F : Finset ℕ} (hF : F ⊆ P) (hd : 3 ^ 8 ∣ ∏ p ∈ F, (p + 1)) : False := by
  obtain ⟨a, ha⟩ := hl
  have h1 : 3 ^ 8 ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p :=
    dvd_trans hd (dvd_trans (Finset.prod_dvd_prod_of_subset F P _ hF) ha)
  have h2 : 3 ∣ 2 ^ a * ∏ p ∈ P.erase 547, p := by
    have h4 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ a * ∏ p ∈ P.erase 547, p) := by
      have e : 3 ^ 7 * (2 ^ a * ∏ p ∈ P.erase 547, p) = 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p := by ring
      rw [e]; exact h1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h2 with h | h
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    norm_num at this
  · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finset_prod_iff Nat.prime_three.prime _).mp h
    have hpP := hP p (Finset.mem_of_mem_erase hp)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP.1).mp h3p
    omega

/-! Part D: primality certificates (Lucas), with a fast modular power. -/

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | k + 1, a, n =>
    if n = 0 then 1 % m
    else if n % 2 = 1 then a * pm m k (a * a % m) (n / 2) % m
    else pm m k (a * a % m) (n / 2)

theorem pm_eq (m : ℕ) : ∀ k a n, n < 2 ^ k → pm m k a n = a ^ n % m := by
  intro k
  induction k with
  | zero =>
    intro a n h
    have : n = 0 := by simpa using h
    subst this; simp [pm]
  | succ k ih =>
    intro a n h
    have hn2 : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
    have e := ih (a * a % m) (n / 2) hn2
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [e, ← Nat.pow_mod, Nat.mul_mod_mod, ← pow_two, ← pow_mul, ← pow_succ']
      congr 2; omega
    · rw [e, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega

theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ f ∈ L, f.Prime) → q ∣ L.prod → q ∈ L
  | [], _, h => by
    simp at h
    exact absurd h hq.one_lt.ne'
  | f :: L, hL, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq (hL f (by simp))).mp h
      simp [this]
    · exact List.mem_cons_of_mem _
        (prime_mem_of_dvd_prod hq L (fun g hg => hL g (List.mem_cons_of_mem _ hg)) h)

theorem prime_of_lucas (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (hbig : p - 1 < 2 ^ 300)
    (hL : ∀ f ∈ L, f.Prime) (hprod : L.prod = p - 1)
    (ha : pm p 300 a (p - 1) = 1) (hd : ∀ f ∈ L, pm p 300 a ((p - 1) / f) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have e := pm_eq p 300 a (p - 1) hbig
    rw [ha] at e
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← e, Nat.cast_one]
  · intro q hq hqd h
    have hqL : q ∈ L := prime_mem_of_dvd_prod hq L hL (hprod ▸ hqd)
    apply hd q hqL
    rw [pm_eq p 300 a _ (lt_of_le_of_lt (Nat.div_le_self _ _) hbig)]
    have h' : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    rw [h', Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem prime_A : Nat.Prime 275415303169 := by
  apply prime_of_lucas 275415303169 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 174763]
    (by norm_num) (by decide +kernel)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_B : Nat.Prime 160465489 := by
  apply prime_of_lucas 160465489 17 [2, 2, 2, 2, 3, 19, 175949] (by norm_num) (by decide +kernel)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_C : Nat.Prime 427672316360953738964974188047080637010859316651583782264344449765341 := by
  apply prime_of_lucas 427672316360953738964974188047080637010859316651583782264344449765341 2
    [2, 2, 5, 7, 29, 229, 457, 571, 32377, 131101, 160969, 174763, 524287, 525313, 1212847, 160465489, 275415303169] (by norm_num) (by decide +kernel)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_A | exact prime_B | norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem hit0 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 167772161 ∈ P) : False := by
  have m0 : 27962027 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have m1 : 7541 ∈ P := mem_succ hP hl m0 (by norm_num) (by norm_num) (by norm_num)
  have hF : ({5, 23, 137, 167772161, 27962027, 7541} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  exact three_contra hP hl hF (by decide +kernel)

theorem hit1 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 2748779069441 ∈ P) : False := by
  have hF : ({137, 2748779069441} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 23) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit2 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 4179340454199820289 ∈ P) : False := by
  have m0 : 11299 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have hF : ({11299} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 5) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit3 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 219055085875300925441 ∈ P) : False := by
  have m0 : 1667 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have hF : ({219055085875300925441, 1667} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 139) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit4 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 12857380619375557476353 ∈ P) : False := by
  have m0 : 101055959 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have m1 : 280711 ∈ P := mem_succ hP hl m0 (by norm_num) (by norm_num) (by norm_num)
  have m2 : 35089 ∈ P := mem_succ hP hl m1 (by norm_num) (by norm_num) (by norm_num)
  have hF : ({35089} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 11) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit5 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 6450752615599935361908737 ∈ P) : False := by
  have m0 : 5435519 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have hF : ({6450752615599935361908737, 5435519} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 19) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit6 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 188894659314785808547841 ∈ P) : False := by
  have hF : ({188894659314785808547841} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 7) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit7 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 256896736668108699625062401 ∈ P) : False := by
  have hF : ({256896736668108699625062401} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 11) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit8 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 5241902353849032101525979137 ∈ P) : False := by
  have m0 : 13 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have hF : ({5241902353849032101525979137, 13} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 7) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit9 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 14072902366596202965053244178433 ∈ P) : False := by
  have m0 : 690233 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have m1 : 67 ∈ P := mem_succ hP hl m0 (by norm_num) (by norm_num) (by norm_num)
  have hF : ({690233, 67} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 17) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit10 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 9304595970494411110326649421962412033 ∈ P) : False := by
  have m0 : 971 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have hF : ({9304595970494411110326649421962412033, 971} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact three_contra hP hl hF (by decide +kernel)

theorem hit11 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 850705917302346158658436518579420528641 ∈ P) : False := by
  have hF : ({137, 850705917302346158658436518579420528641} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 23) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit12 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 3032901347000164747248857685080177164813336577 ∈ P) : False := by
  have m0 : 167 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have m1 : 749423 ∈ P := mem_succ hP hl hq (by norm_num) (by norm_num) (by norm_num)
  have m2 : 13 ∈ P := mem_succ hP hl m1 (by norm_num) (by norm_num) (by norm_num)
  have hF : ({167, 13} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 7) (by norm_num) (by norm_num) (by decide +kernel)

theorem hit13 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hl : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h5 : 5 ∈ P) (h23 : 23 ∈ P) (h137 : 137 ∈ P)
    (hq : 100075322028463174917803960003016869060541080096470605049856601245089793 ∈ P) : False := by
  have m0 : 427672316360953738964974188047080637010859316651583782264344449765341 ∈ P := mem_succ hP hl hq prime_C (by norm_num) (by norm_num)
  have hF : ({100075322028463174917803960003016869060541080096470605049856601245089793, 427672316360953738964974188047080637010859316651583782264344449765341} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    all_goals assumption
  exact sq_contra hP hl hF (r := 13) (by norm_num) (by norm_num) (by decide +kernel)

end Desk2FermatSmall

open Desk2FermatSmall in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro P q t hP anch hl hqP hlt h3 ht1 ht2 hdiv
  have h5 : 5 ∈ P := anch (by simp)
  have h23 : 23 ∈ P := anch (by simp)
  have h137 : 137 ∈ P := anch (by simp)
  have hqprime := (hP q hqP).1
  obtain ⟨c, hc⟩ := fermat_div_form hqprime (by omega) hdiv
  have hq2 := hqprime.two_le
  have hqv : q = qv t c := by
    unfold qv; rw [mul_comm c]; omega
  refine ⟨c, ?_, by rw [mul_comm c]; omega⟩
  by_contra hk
  push_neg at hk
  have hmem := B_sound t c ht1 ht2 hk (hqv ▸ hlt) (hqv ▸ h3) (hqv ▸ hdiv)
  simp only [hits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show qv 23 5 = 167772161 by norm_num [qv]] at hqv; subst hqv; exact hit0 hP hl h5 h23 h137 hqP
  · rw [show qv 36 10 = 2748779069441 by norm_num [qv]] at hqv; subst hqv; exact hit1 hP hl h5 h23 h137 hqP
  · rw [show qv 55 29 = 4179340454199820289 by norm_num [qv]] at hqv; subst hqv; exact hit2 hP hl h5 h23 h137 hqP
  · rw [show qv 58 190 = 219055085875300925441 by norm_num [qv]] at hqv; subst hqv; exact hit3 hP hl h5 h23 h137 hqP
  · rw [show qv 62 697 = 12857380619375557476353 by norm_num [qv]] at hqv; subst hqv; exact hit4 hP hl h5 h23 h137 hqP
  · rw [show qv 71 683 = 6450752615599935361908737 by norm_num [qv]] at hqv; subst hqv; exact hit5 hP hl h5 h23 h137 hqP
  · rw [show qv 73 5 = 188894659314785808547841 by norm_num [qv]] at hqv; subst hqv; exact hit6 hP hl h5 h23 h137 hqP
  · rw [show qv 77 425 = 256896736668108699625062401 by norm_num [qv]] at hqv; subst hqv; exact hit7 hP hl h5 h23 h137 hqP
  · rw [show qv 81 542 = 5241902353849032101525979137 by norm_num [qv]] at hqv; subst hqv; exact hit8 hP hl h5 h23 h137 hqP
  · rw [show qv 91 1421 = 14072902366596202965053244178433 by norm_num [qv]] at hqv; subst hqv; exact hit9 hP hl h5 h23 h137 hqP
  · rw [show qv 117 14 = 9304595970494411110326649421962412033 by norm_num [qv]] at hqv; subst hqv; exact hit10 hP hl h5 h23 h137 hqP
  · rw [show qv 125 5 = 850705917302346158658436518579420528641 by norm_num [qv]] at hqv; subst hqv; exact hit11 hP hl h5 h23 h137 hqP
  · rw [show qv 144 34 = 3032901347000164747248857685080177164813336577 by norm_num [qv]] at hqv; subst hqv; exact hit12 hP hl h5 h23 h137 hqP
  · rw [show qv 228 58 = 100075322028463174917803960003016869060541080096470605049856601245089793 by norm_num [qv]] at hqv; subst hqv; exact hit13 hP hl h5 h23 h137 hqP
