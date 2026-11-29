import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1

/-!
Even dyadic exponent with a single repeated prime z = 7 or z = 31.

The mathematical idea is the split-core argument of AtTheGallows (open PR #44492, `EvenMersenne.bound`):
for even a = v₂(n) the seed 2^a + 1 is 2 mod 3, so it has a prime factor x = 2 mod 3; x is simple,
3 divides x + 1, and x is the only prime supplying 3.  Every other simple odd prime is then 1 mod 3.
This file re-derives the bound in its own structure on top of the merged forest-weight library of
`OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1` (adammcarter): the primes 3 and x are moved into the kernel
(N = {z, 3, x}, K = z^e·3x, K' = (1 + z^e)·4(x + 1)), and `master_gen` runs on the remaining primes,
whose leaves are Mersenne primes or 1 mod 3 primes of the form 2^k z^j − 1.  Six weight tables close the
cases (z = 7; z = 31 with x ≥ 11; z = 31, x = 5 split by 7, 13 and two lower-bound eliminations); the tables
were recomputed with study/W1_gen/tables.py of ptc-prover-bot.
-/

namespace EvenTwoSplitCore

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound kernel_balance_one exists_prime_mod3 zleaf_form zleaf_bound
   fiber_bound prime_dvd_prime_pow B_anti one_add_le_B)

/-- The hypotheses shared by all cases, with the seed prime `x`. -/
structure Setting (z m e x : ℕ) (P : Finset ℕ) : Prop where
  zs : z = 7 ∨ z = 31
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  zP : z ∉ P
  E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p
  big : 40 ≤ m
  twice : 2 ≤ e
  xp : x.Prime
  xmod : x % 3 = 2
  xP : x ∈ P
  threeP : 3 ∈ P
  only3 : ∀ p ∈ P, 3 ∣ p + 1 → p = x
  noX : ∀ p ∈ P, ¬ x ∣ p + 1
  closeP : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  sqfree : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1
  uniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ q ∈ P, c ∣ p + 1 → c ∣ q + 1 → p = q

theorem z_mod {z : ℕ} (zs : z = 7 ∨ z = 31) : z % 3 = 1 := by
  rcases zs with rfl | rfl <;> norm_num

theorem setting_of {z m e : ℕ} {P : Finset ℕ} (zs : z = 7 ∨ z = 31) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (zP : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : Even m) (big : 40 ≤ m) (twice : 2 ≤ e) : ∃ x, Setting z m e x P := by
  have hz : z.Prime := by rcases zs with rfl | rfl <;> norm_num
  have hz3 := z_mod zs
  have hK := prime_dvd_prime_pow (e := e) hz
  obtain ⟨close, seed, unique, seedOnly, _, sq, _, _⟩ := facts hP hK E
  have hmod : (2 ^ m + 1) % 3 = 2 := by
    obtain ⟨t, rfl⟩ := hm
    rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨x, hx, hxd, hx3⟩ := exists_prime_mod3 _ hmod
  have hodd : (2 ^ m + 1) % 2 = 1 := by
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega
  have hx2 : x ≠ 2 := by
    rintro rfl
    omega
  have notN : ∀ c : ℕ, c ≠ z → c ∉ ({z} : Finset ℕ) := fun c h => by simpa using h
  have hxz : x ≠ z := by omega
  have xP := seed x hx hx2 (notN x hxz) hxd
  have h3x : 3 ∣ x + 1 := by omega
  have threeP := close 3 Nat.prime_three (by decide) (notN 3 (by omega)) x xP h3x
  refine ⟨x, zs, hP, zP, E, big, twice, hx, hx3, xP, threeP, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp h
    exact unique 3 Nat.prime_three (by decide) (notN 3 (by omega)) p hp x xP h h3x
  · exact seedOnly x hx hx2 (notN x hxz) hxd
  · exact fun c hc hc2 hcz => close c hc hc2 (notN c hcz)
  · exact fun c hc hc2 hcz => sq c hc hc2 (notN c hcz)
  · exact fun c hc hc2 hcz => unique c hc hc2 (notN c hcz)

theorem mem_core {P : Finset ℕ} {x p : ℕ} : p ∈ (P.erase 3).erase x ↔ p ∈ P ∧ p ≠ 3 ∧ p ≠ x := by
  simp only [mem_erase]
  tauto

namespace Setting

variable {z m e x : ℕ} {P : Finset ℕ}

theorem x_ne_three (S : Setting z m e x P) : x ≠ 3 := by
  have := S.xmod
  omega

theorem z_prime (S : Setting z m e x P) : z.Prime := by
  rcases S.zs with rfl | rfl <;> norm_num

/-- Moving 3 and x into the kernel. -/
theorem balance_core (S : Setting z m e x P) :
    (2 ^ m + 1) * ((1 + z ^ e) * (4 * (x + 1))) * ∏ p ∈ (P.erase 3).erase x, (p + 1) =
      2 ^ (m + 1) * (z ^ e * (3 * x)) * ∏ p ∈ (P.erase 3).erase x, p := by
  have hx3 : x ∈ P.erase 3 := mem_erase.mpr ⟨S.x_ne_three, S.xP⟩
  have f1 := Finset.mul_prod_erase P (fun p => p + 1) S.threeP
  have f2 := Finset.mul_prod_erase (P.erase 3) (fun p => p + 1) hx3
  have g1 := Finset.mul_prod_erase P (fun p => p) S.threeP
  have g2 := Finset.mul_prod_erase (P.erase 3) (fun p => p) hx3
  have E := S.E
  rw [← f1, ← f2, ← g1, ← g2] at E
  calc (2 ^ m + 1) * ((1 + z ^ e) * (4 * (x + 1))) * ∏ p ∈ (P.erase 3).erase x, (p + 1)
      = (2 ^ m + 1) * (1 + z ^ e) * ((3 + 1) * ((x + 1) * ∏ p ∈ (P.erase 3).erase x, (p + 1))) := by
        ring
    _ = 2 ^ (m + 1) * z ^ e * (3 * (x * ∏ p ∈ (P.erase 3).erase x, p)) := E
    _ = _ := by ring

/-- A subset of the simple odd primes with abundance at least 2 is impossible. -/
theorem kill (S : Setting z m e x P) {T : Finset ℕ} (hT : T ⊆ P)
    (h2 : (2 : ℚ) ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ))) : False := by
  have hpos : ∀ p ∈ P, (0 : ℚ) < p := fun p hp => by exact_mod_cast (S.hP p hp).1.pos
  have cast := congrArg (Nat.cast : ℕ → ℚ) S.E
  push_cast at cast
  have hprod : ∏ p ∈ P, ((p : ℚ) + 1) = (∏ p ∈ P, (p : ℚ)) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have := (hpos p hp).ne'
    field_simp
  have hle : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hT (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  set Q := ∏ p ∈ P, (1 + 1 / (p : ℚ))
  set Y := ∏ p ∈ P, (p : ℚ)
  have hY : 0 < Y := prod_pos hpos
  have ha : (0 : ℚ) < 2 ^ m := by positivity
  have hb : (0 : ℚ) < (z : ℚ) ^ e := by have := S.z_prime.pos; positivity
  rw [hprod, pow_succ] at cast
  have key : ((2 : ℚ) ^ m + 1) * (1 + (z : ℚ) ^ e) * Q * Y = 2 * (2 : ℚ) ^ m * (z : ℚ) ^ e * Y := by
    linear_combination cast
  have key2 := mul_right_cancel₀ hY.ne' key
  have hQ : 2 ≤ Q := h2.trans hle
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ (2 : ℚ) ^ m + 1)
    (by linarith : (0 : ℚ) ≤ 1 + (z : ℚ) ^ e)) (by linarith : (0 : ℚ) ≤ Q - 2), mul_pos ha hb]

end Setting

/-- The odd 1 mod 3 primes 2^k z^j − 1 with 1 ≤ k ≤ 12 and j ≤ 2. -/
def tinySet (z : ℕ) : Finset ℕ :=
  if z = 7 then {13, 223, 3583, 97, 1567, 6271, 25087} else {61, 991, 3967, 63487, 7687, 123007}

theorem tiny_mem {z k j : ℕ} (zs : z = 7 ∨ z = 31) (hk : 1 ≤ k) (hk12 : k ≤ 12) (hj : j = 1 ∨ j = 2)
    (hq : (2 ^ k * z ^ j - 1).Prime) (h3 : (2 ^ k * z ^ j - 1) % 3 = 1) :
    2 ^ k * z ^ j - 1 ∈ tinySet z := by
  rcases zs with rfl | rfl <;> rcases hj with rfl | rfl <;> interval_cases k <;>
    first
      | (norm_num [tinySet]; done)
      | (norm_num at hq; done)
      | (norm_num at h3; done)
      | (norm_num [tinySet] at hq h3 ⊢; done)

theorem far_le {c N p : ℕ} {wp wc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ wc) : (1 + 1 / (c : ℚ)) * wp ≤ wc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans h

theorem split_le {L : Finset ℕ} {β : ℕ → ℚ} (r : ℕ → Prop) [DecidablePred r] {a b : ℚ}
    (h0 : ∀ q ∈ L, 0 ≤ β q) (ha : ∏ q ∈ L.filter r, β q ≤ a)
    (hb : ∏ q ∈ L.filter (fun q => ¬ r q), β q ≤ b) (ha0 : 0 ≤ a) : ∏ q ∈ L, β q ≤ a * b := by
  rw [← prod_filter_mul_prod_filter_not L r]
  exact mul_le_mul ha hb (prod_nonneg fun q hq => h0 q (mem_filter.mp hq).1) ha0

theorem B_le_of {L : Finset ℕ} {β : ℕ → ℚ}
    (hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) :
    ∏ q ∈ L, β q ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
  prod_le_prod (fun q hq => (hβ q hq).1.le) (fun q hq => (hβ q hq).2)

/-- The leaves: Mersenne primes and 1 mod 3 primes 2^k z^j − 1. -/
theorem leaves_le {z : ℕ} (zs : z = 7 ∨ z = 31) (β : ℕ → ℚ) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z)
    (hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (hS : ∀ q ∈ tinySet z, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (∏ q ∈ tinySet z, β q) *
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) * (((4096 * z : ℕ) : ℚ) / (((4096 * z : ℕ) : ℚ) - 2)) *
      (((4096 * z ^ 2 : ℕ) : ℚ) / (((4096 * z ^ 2 : ℕ) : ℚ) - 2)) := by
  classical
  have hz : z.Prime := by rcases zs with rfl | rfl <;> norm_num
  have hz4 : 4 ≤ z := by rcases zs with rfl | rfl <;> norm_num
  have h0 : ∀ q ∈ L, 0 ≤ β q := fun q hq => (hβ q hq).1.le
  have hT0 : 0 ≤ ∏ q ∈ tinySet z, β q := prod_nonneg fun q hq => by linarith [hS q hq]
  have hC0 : 0 ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by positivity
    positivity
  have hzq : (4 : ℚ) ≤ z := by exact_mod_cast hz4
  have hW3 : 0 ≤ (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) := by
    apply div_nonneg (by positivity)
    nlinarith [sq_nonneg ((z : ℚ) - 4), mul_nonneg (sq_nonneg (z : ℚ)) (by linarith : (0 : ℚ) ≤ z - 4)]
  -- the Mersenne leaves
  have hM := mersenne_bound β (L.filter (fun q => ∃ k, q + 1 = 2 ^ k))
    (fun q hq => (hL q (mem_filter.mp hq).1).1) (fun q hq => (mem_filter.mp hq).2)
    (fun q hq => hβ q (mem_filter.mp hq).1) h1
  -- the z-leaves
  set Z := L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k) with hZdef
  have hform : ∀ q ∈ Z, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
    intro q hq
    obtain ⟨hqL, hnm⟩ := mem_filter.mp hq
    obtain ⟨hqp, hq2, _, hc⟩ := hL q hqL
    exact zleaf_form hz (by omega) hqp hq2 (fun c hc' hc2 hd => mem_singleton.mpr (hc c hc' hc2 hd)) hnm
  choose! K J hKJ using hform
  have hZ0 : ∀ q ∈ Z, 0 ≤ β q := fun q hq => h0 q (mem_filter.mp hq).1
  have hZβ : ∀ q ∈ Z, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    fun q hq => hβ q (mem_filter.mp hq).1
  -- j ≥ 3
  have hbig : ∏ q ∈ Z.filter (fun q => 3 ≤ J q), β q ≤ (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) :=
    (B_le_of (fun q hq => hZβ q (mem_filter.mp hq).1)).trans
      (zleaf_bound hz4 3 (by norm_num) _ (fun q hq => by
        obtain ⟨hqZ, hj⟩ := mem_filter.mp hq
        exact ⟨K q, J q, (hKJ q hqZ).1, hj, (hKJ q hqZ).2.2⟩))
  set Y := Z.filter (fun q => ¬ 3 ≤ J q) with hYdef
  have hY : ∀ q ∈ Y, q ∈ Z ∧ (J q = 1 ∨ J q = 2) := fun q hq => by
    obtain ⟨hqZ, hj⟩ := mem_filter.mp hq
    have := (hKJ q hqZ).2.1
    exact ⟨hqZ, by omega⟩
  have hY0 : ∀ q ∈ Y, 0 ≤ β q := fun q hq => hZ0 q (hY q hq).1
  -- small k: the explicit list
  have htiny : ∏ q ∈ Y.filter (fun q => q ∈ tinySet z), β q ≤ ∏ q ∈ tinySet z, β q :=
    Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (mem_filter.mp hq).2)
      (fun q hq => by linarith [hS q (mem_filter.mp hq).2]) (fun q hq _ => hS q hq)
  set W := Y.filter (fun q => q ∉ tinySet z) with hWdef
  have hW : ∀ q ∈ W, q ∈ Z ∧ (J q = 1 ∨ J q = 2) ∧ 13 ≤ K q := fun q hq => by
    obtain ⟨hqY, hnt⟩ := mem_filter.mp hq
    obtain ⟨hqZ, hj⟩ := hY q hqY
    refine ⟨hqZ, hj, ?_⟩
    by_contra hk
    obtain ⟨hk1, _, he⟩ := hKJ q hqZ
    obtain ⟨hqp, _, h3, _⟩ := hL q (mem_filter.mp hqZ).1
    have hq' : q = 2 ^ K q * z ^ J q - 1 := by omega
    rw [hq'] at hqp h3 hnt
    exact hnt (tiny_mem zs hk1 (by omega) hj hqp h3)
  have hu1 : 3 ≤ 4096 * z := by omega
  have hu2 : 3 ≤ 4096 * z ^ 2 := by nlinarith
  have hW1 : ∏ q ∈ W.filter (fun q => J q = 1), β q ≤
      ((4096 * z : ℕ) : ℚ) / (((4096 * z : ℕ) : ℚ) - 2) :=
    (B_le_of (fun q hq => hZβ q (hW q (mem_filter.mp hq).1).1)).trans
      (fiber_bound hu1 _ (fun q hq => by
        obtain ⟨hqW, hj⟩ := mem_filter.mp hq
        obtain ⟨hqZ, _, hk⟩ := hW q hqW
        refine ⟨K q - 12, by omega, ?_⟩
        rw [(hKJ q hqZ).2.2, hj, pow_one]
        generalize hd : K q - 12 = d
        rw [show K q = d + 12 by omega, pow_add]
        ring))
  have hW2 : ∏ q ∈ W.filter (fun q => ¬ J q = 1), β q ≤
      ((4096 * z ^ 2 : ℕ) : ℚ) / (((4096 * z ^ 2 : ℕ) : ℚ) - 2) :=
    (B_le_of (fun q hq => hZβ q (hW q (mem_filter.mp hq).1).1)).trans
      (fiber_bound hu2 _ (fun q hq => by
        obtain ⟨hqW, hj⟩ := mem_filter.mp hq
        obtain ⟨hqZ, hj2, hk⟩ := hW q hqW
        have hj' : J q = 2 := by omega
        refine ⟨K q - 12, by omega, ?_⟩
        rw [(hKJ q hqZ).2.2, hj']
        generalize hd : K q - 12 = d
        rw [show K q = d + 12 by omega, pow_add]
        ring))
  have hu1q : (0 : ℚ) ≤ ((4096 * z : ℕ) : ℚ) / (((4096 * z : ℕ) : ℚ) - 2) := by
    have : (3 : ℚ) ≤ ((4096 * z : ℕ) : ℚ) := by exact_mod_cast hu1
    exact div_nonneg (by linarith) (by linarith)
  have hWb : ∏ q ∈ W, β q ≤ (((4096 * z : ℕ) : ℚ) / (((4096 * z : ℕ) : ℚ) - 2)) *
      (((4096 * z ^ 2 : ℕ) : ℚ) / (((4096 * z ^ 2 : ℕ) : ℚ) - 2)) :=
    split_le (fun q => J q = 1) (fun q hq => hY0 q (mem_filter.mp hq).1) hW1 hW2 hu1q
  have hYb := split_le (fun q => q ∈ tinySet z) hY0 htiny hWb hT0
  have hZb := split_le (fun q => 3 ≤ J q) hZ0 hbig hYb hW3
  have hLb := split_le (fun q => ∃ k, q + 1 = 2 ^ k) h0 hM hZb hC0
  calc ∏ q ∈ L, β q ≤ _ := hLb
    _ = _ := by ring

end EvenTwoSplitCore

namespace EvenTwoSplitCore

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen)

namespace Setting

variable {z m e x : ℕ} {P : Finset ℕ}

theorem core_facts (S : Setting z m e x P) {p : ℕ} (hp : p ∈ (P.erase 3).erase x) :
    p ∈ P ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ x ∧ p ≠ z ∧ ¬ 3 ∣ p + 1 ∧ ¬ x ∣ p + 1 := by
  obtain ⟨hpP, hp3, hpx⟩ := mem_core.mp hp
  refine ⟨hpP, (S.hP p hpP).1, (S.hP p hpP).2, hp3, hpx, fun h => S.zP (h ▸ hpP),
    fun h => hpx (S.only3 p hpP h), S.noX p hpP⟩

/-- One weight table closes the case. -/
theorem run (S : Setting z m e x P) (β : ℕ → ℚ) (x0 : ℕ) (hx0 : 1 ≤ x0) (hxx : x0 ≤ x)
    (hB : ∀ p ∈ (P.erase 3).erase x, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ (P.erase 3).erase x, ∀ c ∈ (P.erase 3).erase x, c ∣ p + 1 →
      (∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ z → u ∣ p + 1 → c ≤ u) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (hS : ∀ q ∈ tinySet z, 1 ≤ β q)
    (num : (1 + 1 / (2 : ℚ) ^ 40) * (1 + 1 / (z : ℚ) ^ 2) * (4 / 3) * (1 + 1 / (x0 : ℚ)) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (∏ q ∈ tinySet z, β q) *
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) * (((4096 * z : ℕ) : ℚ) / (((4096 * z : ℕ) : ℚ) - 2)) *
      (((4096 * z ^ 2 : ℕ) : ℚ) / (((4096 * z ^ 2 : ℕ) : ℚ) - 2))) < 2) : False := by
  classical
  have hz := S.z_prime
  have hQ : ∀ p ∈ (P.erase 3).erase x, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(S.core_facts hp).2.1, (S.core_facts hp).2.2.1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e * (3 * x) → c ∈ ({z, 3, x} : Finset ℕ) := by
    intro c hc hd
    simp only [mem_insert, mem_singleton]
    rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
    · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hc S.xp).mp h))
  have hK0 : 0 < z ^ e * (3 * x) := by have := hz.pos; have := S.xp.pos; positivity
  obtain ⟨L, hLQ, hleaf, hmain⟩ := master_gen hQ hK hK0 S.balance_core β hB (by
    intro p hp c hc hd hl hne
    refine h4 p hp c hc hd (fun u hu hu2 huz hud => ?_) hne
    obtain ⟨_, _, _, _, _, _, h3, hx⟩ := S.core_facts hp
    refine hl u hu hu2 ?_ hud
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨huz, fun h => h3 (h ▸ hud), fun h => hx (h ▸ hud)⟩)
  have hLprop : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := by
    intro q hq
    obtain ⟨_, hqp, hq2, hq3, _, _, h3, hx⟩ := S.core_facts (hLQ hq)
    refine ⟨hqp, hq2, ?_, ?_⟩
    · have : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h).symm
      omega
    · intro c hc hc2 hd
      have := hleaf q hq c hc hc2 hd
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact h
      · exact absurd (h ▸ hd) h3
      · exact absurd (h ▸ hd) hx
  have hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨lt_of_lt_of_le (by positivity) (hB q (hLQ hq)).1, (hB q (hLQ hq)).2⟩
  have hprod := leaves_le S.zs β L hLprop hLβ h1 hS
  have hP0 : 0 ≤ ∏ q ∈ L, β q := prod_nonneg fun q hq => (hLβ q hq).1.le
  -- the kernel ratio
  have hzq : (1 : ℚ) ≤ z := by exact_mod_cast hz.one_lt.le
  have hxq : (0 : ℚ) < x := by exact_mod_cast S.xp.pos
  have hx0q : (0 : ℚ) < x0 := by exact_mod_cast hx0
  have hratio : ((((1 + z ^ e) * (4 * (x + 1)) : ℕ) : ℚ) / (((z ^ e * (3 * x)) : ℕ) : ℚ)) ≤
      (1 + 1 / (z : ℚ) ^ 2) * (4 / 3) * (1 + 1 / (x0 : ℚ)) := by
    have hzpos : (0 : ℚ) < (z : ℚ) ^ e := by positivity
    have eq : ((((1 + z ^ e) * (4 * (x + 1)) : ℕ) : ℚ) / (((z ^ e * (3 * x)) : ℕ) : ℚ)) =
        (1 + 1 / (z : ℚ) ^ e) * (4 / 3) * (1 + 1 / (x : ℚ)) := by
      push_cast
      field_simp
      ring
    rw [eq]
    have h2 : 1 / (z : ℚ) ^ e ≤ 1 / (z : ℚ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hzq S.twice)
    have h3 : 1 / (x : ℚ) ≤ 1 / (x0 : ℚ) :=
      one_div_le_one_div_of_le hx0q (by exact_mod_cast hxx)
    have : (0 : ℚ) ≤ 1 / (z : ℚ) ^ e := by positivity
    have : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    gcongr
  have hm : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 40 := by
    gcongr
    · norm_num
    · exact S.big
  have hr0 : (0 : ℚ) ≤ ((((1 + z ^ e) * (4 * (x + 1)) : ℕ) : ℚ) / (((z ^ e * (3 * x)) : ℕ) : ℚ)) := by
    positivity
  set C := ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (∏ q ∈ tinySet z, β q) *
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) * (((4096 * z : ℕ) : ℚ) / (((4096 * z : ℕ) : ℚ) - 2)) *
      (((4096 * z ^ 2 : ℕ) : ℚ) / (((4096 * z ^ 2 : ℕ) : ℚ) - 2)) with hC
  have hC0 : 0 ≤ C := hP0.trans hprod
  have hstep : (1 + 1 / (2 : ℚ) ^ m) * ((((1 + z ^ e) * (4 * (x + 1)) : ℕ) : ℚ) /
      (((z ^ e * (3 * x)) : ℕ) : ℚ)) * ∏ q ∈ L, β q ≤
      (1 + 1 / (2 : ℚ) ^ 40) * ((1 + 1 / (z : ℚ) ^ 2) * (4 / 3) * (1 + 1 / (x0 : ℚ))) * C :=
    mul_le_mul (mul_le_mul hm hratio hr0 (by positivity)) hprod hP0 (by positivity)
  have hre : (1 + 1 / (2 : ℚ) ^ 40) * ((1 + 1 / (z : ℚ) ^ 2) * (4 / 3) * (1 + 1 / (x0 : ℚ))) * C =
      (1 + 1 / (2 : ℚ) ^ 40) * (1 + 1 / (z : ℚ) ^ 2) * (4 / 3) * (1 + 1 / (x0 : ℚ)) * C := by ring
  have := hmain.trans hstep
  linarith

end Setting

end EvenTwoSplitCore

namespace EvenTwoSplitCore

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)

/-- Weights of table z7 (numeric total 1.999247 < 2). -/
def tZ7_w (p : ℕ) : ℚ :=
  if p = 3 then 1 else if p = 7 then 1 else if p = 13 then (56 / 51 : ℚ) else if p = 31 then (256 / 243 : ℚ) else if p = 61 then (248 / 243 : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem tZ7_upper {p : ℕ} (hp : 2 ≤ p) : tZ7_w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold tZ7_w
  split_ifs
  all_goals first | exact h1 | exact le_refl _ | (subst_vars; norm_num)

theorem tZ7_lower {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) (hz : p ≠ 7)  :
    1 + 1 / (p : ℚ) ≤ tZ7_w p := by
  unfold tZ7_w
  split_ifs
  all_goals first | (exfalso; omega) | exact one_add_le_B hp | (subst_vars; norm_num)

theorem tZ7_e13 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 7)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 7 → u ∣ p + 1 → 13 ≤ u) :
    (1 + 1 / (13 : ℚ)) * tZ7_w p ≤ tZ7_w 13 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 8 ≤ k
  · exact far_le (N := 103) (by norm_num) (by omega) (tZ7_upper hp.two_le) (by norm_num [tZ7_w])
  · have hk' : k < 8 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 12 := by omega
      norm_num at hp
    · obtain rfl : p = 25 := by omega
      norm_num at hp
    · obtain rfl : p = 38 := by omega
      omega
    · obtain rfl : p = 51 := by omega
      norm_num at hp
    · obtain rfl : p = 64 := by omega
      norm_num at hp
    · obtain rfl : p = 77 := by omega
      omega
    · obtain rfl : p = 90 := by omega
      norm_num at hp

theorem tZ7_e31 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 7)
    (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 7 → u ∣ p + 1 → 31 ≤ u) :
    (1 + 1 / (31 : ℚ)) * tZ7_w p ≤ tZ7_w 31 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 4 ≤ k
  · exact far_le (N := 123) (by norm_num) (by omega) (tZ7_upper hp.two_le) (by norm_num [tZ7_w])
  · have hk' : k < 4 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 30 := by omega
      norm_num at hp
    · obtain rfl : p = 61 := by omega
      norm_num [tZ7_w]
    · obtain rfl : p = 92 := by omega
      omega

theorem tZ7_e61 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 7)
    (hd : 61 ∣ p + 1) (hsq : ¬ 61 * 61 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 7 → u ∣ p + 1 → 61 ≤ u) :
    (1 + 1 / (61 : ℚ)) * tZ7_w p ≤ tZ7_w 61 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 8 ≤ k
  · exact far_le (N := 487) (by norm_num) (by omega) (tZ7_upper hp.two_le) (by norm_num [tZ7_w])
  · have hk' : k < 8 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 60 := by omega
      norm_num at hp
    · obtain rfl : p = 121 := by omega
      norm_num at hp
    · obtain rfl : p = 182 := by omega
      omega
    · obtain rfl : p = 243 := by omega
      norm_num at hp
    · obtain rfl : p = 304 := by omega
      norm_num at hp
    · obtain rfl : p = 365 := by omega
      omega
    · obtain rfl : p = 426 := by omega
      norm_num at hp

theorem tZ7_edge {p c : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 7) (hc3 : c ≠ 3) (hcz : c ≠ 7)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 7 → u ∣ p + 1 → c ≤ u)
    (hne : tZ7_w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * tZ7_w p ≤ tZ7_w c := by
  by_cases hc13 : c = 13
  · subst hc13
    exact tZ7_e13 hp h3 hpz   hd hsq hmin
  by_cases hc31 : c = 31
  · subst hc31
    exact tZ7_e31 hp h3 hpz   hd hsq hmin
  by_cases hc61 : c = 61
  · subst hc61
    exact tZ7_e61 hp h3 hpz   hd hsq hmin
  exfalso
  apply hne
  unfold tZ7_w
  simp only [if_neg hc3, if_neg hcz, if_neg hc13, if_neg hc31, if_neg hc61]

/-- Weights of table z31x11 (numeric total 1.989713 < 2). -/
def tX11_w (p : ℕ) : ℚ :=
  if p = 3 then 1 else if p = 31 then 1 else if p = 7 then (48 / 37 : ℚ) else if p = 13 then (42 / 37 : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem tX11_upper {p : ℕ} (hp : 2 ≤ p) : tX11_w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold tX11_w
  split_ifs
  all_goals first | exact h1 | exact le_refl _ | (subst_vars; norm_num)

theorem tX11_lower {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) (hz : p ≠ 31)  :
    1 + 1 / (p : ℚ) ≤ tX11_w p := by
  unfold tX11_w
  split_ifs
  all_goals first | (exfalso; omega) | exact one_add_le_B hp | (subst_vars; norm_num)

theorem tX11_e7 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31)
    (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 7 ≤ u) :
    (1 + 1 / (7 : ℚ)) * tX11_w p ≤ tX11_w 7 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 3 ≤ k
  · exact far_le (N := 20) (by norm_num) (by omega) (tX11_upper hp.two_le) (by norm_num [tX11_w])
  · have hk' : k < 3 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 6 := by omega
      norm_num at hp
    · obtain rfl : p = 13 := by omega
      norm_num [tX11_w]

theorem tX11_e13 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 13 ≤ u) :
    (1 + 1 / (13 : ℚ)) * tX11_w p ≤ tX11_w 13 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 3 ≤ k
  · exact far_le (N := 38) (by norm_num) (by omega) (tX11_upper hp.two_le) (by norm_num [tX11_w])
  · have hk' : k < 3 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 12 := by omega
      norm_num at hp
    · obtain rfl : p = 25 := by omega
      norm_num at hp

theorem tX11_edge {p c : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hc3 : c ≠ 3) (hcz : c ≠ 31)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → c ≤ u)
    (hne : tX11_w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * tX11_w p ≤ tX11_w c := by
  by_cases hc7 : c = 7
  · subst hc7
    exact tX11_e7 hp h3 hpz   hd hsq hmin
  by_cases hc13 : c = 13
  · subst hc13
    exact tX11_e13 hp h3 hpz   hd hsq hmin
  exfalso
  apply hne
  unfold tX11_w
  simp only [if_neg hc3, if_neg hcz, if_neg hc7, if_neg hc13]

/-- Weights of table z31x5no7 (numeric total 1.687111 < 2). -/
def tNo7_w (p : ℕ) : ℚ :=
  if p = 3 then 1 else if p = 31 then 1 else if p = 5 then 1 else if p = 7 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem tNo7_upper {p : ℕ} (hp : 2 ≤ p) : tNo7_w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold tNo7_w
  split_ifs
  all_goals first | exact h1 | exact le_refl _ | (subst_vars; norm_num)

theorem tNo7_lower {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) (hz : p ≠ 31) (he5 : p ≠ 5) (he7 : p ≠ 7) :
    1 + 1 / (p : ℚ) ≤ tNo7_w p := by
  unfold tNo7_w
  split_ifs
  all_goals first | (exfalso; omega) | exact one_add_le_B hp | (subst_vars; norm_num)

theorem tNo7_edge {p c : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe7 : p ≠ 7) (hex5 : ¬ 5 ∣ p + 1) (hex7 : ¬ 7 ∣ p + 1) (hc3 : c ≠ 3) (hcz : c ≠ 31) (hce5 : c ≠ 5) (hce7 : c ≠ 7)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → c ≤ u)
    (hne : tNo7_w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * tNo7_w p ≤ tNo7_w c := by
  exfalso
  apply hne
  unfold tNo7_w
  simp only [if_neg hc3, if_neg hcz, if_neg hce5, if_neg hce7]

/-- Weights of table z31x5no13 (numeric total 1.999539 < 2). -/
def tNo13_w (p : ℕ) : ℚ :=
  if p = 3 then 1 else if p = 31 then 1 else if p = 5 then 1 else if p = 13 then 1 else if p = 7 then (32 / 27 : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem tNo13_upper {p : ℕ} (hp : 2 ≤ p) : tNo13_w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold tNo13_w
  split_ifs
  all_goals first | exact h1 | exact le_refl _ | (subst_vars; norm_num)

theorem tNo13_lower {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) (hz : p ≠ 31) (he5 : p ≠ 5) (he13 : p ≠ 13) :
    1 + 1 / (p : ℚ) ≤ tNo13_w p := by
  unfold tNo13_w
  split_ifs
  all_goals first | (exfalso; omega) | exact one_add_le_B hp | (subst_vars; norm_num)

theorem tNo13_e7 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe13 : p ≠ 13) (hex5 : ¬ 5 ∣ p + 1) (hex13 : ¬ 13 ∣ p + 1)
    (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 7 ≤ u) :
    (1 + 1 / (7 : ℚ)) * tNo13_w p ≤ tNo13_w 7 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 8 ≤ k
  · exact far_le (N := 55) (by norm_num) (by omega) (tNo13_upper hp.two_le) (by norm_num [tNo13_w])
  · have hk' : k < 8 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 6 := by omega
      norm_num at hp
    · obtain rfl : p = 13 := by omega
      exact (hpe13 rfl).elim
    · obtain rfl : p = 20 := by omega
      omega
    · obtain rfl : p = 27 := by omega
      norm_num at hp
    · obtain rfl : p = 34 := by omega
      norm_num at hp
    · obtain rfl : p = 41 := by omega
      omega
    · obtain rfl : p = 48 := by omega
      norm_num at hp

theorem tNo13_edge {p c : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe13 : p ≠ 13) (hex5 : ¬ 5 ∣ p + 1) (hex13 : ¬ 13 ∣ p + 1) (hc3 : c ≠ 3) (hcz : c ≠ 31) (hce5 : c ≠ 5) (hce13 : c ≠ 13)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → c ≤ u)
    (hne : tNo13_w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * tNo13_w p ≤ tNo13_w c := by
  by_cases hc7 : c = 7
  · subst hc7
    exact tNo13_e7 hp h3 hpz hpe5 hpe13 hex5 hex13 hd hsq hmin
  exfalso
  apply hne
  unfold tNo13_w
  simp only [if_neg hc3, if_neg hcz, if_neg hce5, if_neg hce13, if_neg hc7]

/-- Weights of table z31x5no103 (numeric total 1.999847 < 2). -/
def tNo103_w (p : ℕ) : ℚ :=
  if p = 3 then 1 else if p = 31 then 1 else if p = 5 then 1 else if p = 61 then 1 else if p = 103 then 1 else if p = 7 then (448 / 363 : ℚ) else if p = 13 then (392 / 363 : ℚ) else if p = 127 then (2816 / 2793 : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem tNo103_upper {p : ℕ} (hp : 2 ≤ p) : tNo103_w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold tNo103_w
  split_ifs
  all_goals first | exact h1 | exact le_refl _ | (subst_vars; norm_num)

theorem tNo103_lower {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) (hz : p ≠ 31) (he5 : p ≠ 5) (he61 : p ≠ 61) (he103 : p ≠ 103) :
    1 + 1 / (p : ℚ) ≤ tNo103_w p := by
  unfold tNo103_w
  split_ifs
  all_goals first | (exfalso; omega) | exact one_add_le_B hp | (subst_vars; norm_num)

theorem tNo103_e7 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe103 : p ≠ 103) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex103 : ¬ 103 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13)
    (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 7 ≤ u) :
    (1 + 1 / (7 : ℚ)) * tNo103_w p ≤ tNo103_w 7 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 4 ≤ k
  · exact far_le (N := 27) (by norm_num) (by omega) (tNo103_upper hp.two_le) (by norm_num [tNo103_w])
  · have hk' : k < 4 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 6 := by omega
      norm_num at hp
    · obtain rfl : p = 13 := by omega
      norm_num [tNo103_w]
    · obtain rfl : p = 20 := by omega
      omega

theorem tNo103_e13 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe103 : p ≠ 103) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex103 : ¬ 103 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 13 ≤ u) :
    (1 + 1 / (13 : ℚ)) * tNo103_w p ≤ tNo103_w 13 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 56 ≤ k
  · exact far_le (N := 727) (by norm_num) (by omega) (tNo103_upper hp.two_le) (by norm_num [tNo103_w])
  · have hk' : k < 56 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 12 := by omega
      norm_num at hp
    · obtain rfl : p = 25 := by omega
      norm_num at hp
    · obtain rfl : p = 38 := by omega
      omega
    · obtain rfl : p = 51 := by omega
      norm_num at hp
    · obtain rfl : p = 64 := by omega
      norm_num at hp
    · obtain rfl : p = 77 := by omega
      omega
    · obtain rfl : p = 90 := by omega
      norm_num at hp
    · obtain rfl : p = 103 := by omega
      exact (hpe103 rfl).elim
    · obtain rfl : p = 116 := by omega
      omega
    · obtain rfl : p = 129 := by omega
      norm_num at hp
    · obtain rfl : p = 142 := by omega
      norm_num at hp
    · obtain rfl : p = 155 := by omega
      omega
    · obtain rfl : p = 168 := by omega
      norm_num at hp
    · obtain rfl : p = 181 := by omega
      exact absurd (hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · obtain rfl : p = 194 := by omega
      omega
    · obtain rfl : p = 207 := by omega
      norm_num at hp
    · obtain rfl : p = 220 := by omega
      norm_num at hp
    · obtain rfl : p = 233 := by omega
      omega
    · obtain rfl : p = 246 := by omega
      norm_num at hp
    · obtain rfl : p = 259 := by omega
      norm_num at hp
    · obtain rfl : p = 272 := by omega
      omega
    · obtain rfl : p = 285 := by omega
      norm_num at hp
    · obtain rfl : p = 298 := by omega
      norm_num at hp
    · obtain rfl : p = 311 := by omega
      omega
    · obtain rfl : p = 324 := by omega
      norm_num at hp
    · obtain rfl : p = 337 := by omega
      exact absurd (by norm_num) hsq
    · obtain rfl : p = 350 := by omega
      omega
    · obtain rfl : p = 363 := by omega
      norm_num at hp
    · obtain rfl : p = 376 := by omega
      norm_num at hp
    · obtain rfl : p = 389 := by omega
      omega
    · obtain rfl : p = 402 := by omega
      norm_num at hp
    · obtain rfl : p = 415 := by omega
      norm_num at hp
    · obtain rfl : p = 428 := by omega
      omega
    · obtain rfl : p = 441 := by omega
      norm_num at hp
    · obtain rfl : p = 454 := by omega
      norm_num at hp
    · obtain rfl : p = 467 := by omega
      omega
    · obtain rfl : p = 480 := by omega
      norm_num at hp
    · obtain rfl : p = 493 := by omega
      norm_num at hp
    · obtain rfl : p = 506 := by omega
      omega
    · obtain rfl : p = 519 := by omega
      norm_num at hp
    · obtain rfl : p = 532 := by omega
      norm_num at hp
    · obtain rfl : p = 545 := by omega
      omega
    · obtain rfl : p = 558 := by omega
      norm_num at hp
    · obtain rfl : p = 571 := by omega
      exact absurd (hmin 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · obtain rfl : p = 584 := by omega
      omega
    · obtain rfl : p = 597 := by omega
      norm_num at hp
    · obtain rfl : p = 610 := by omega
      norm_num at hp
    · obtain rfl : p = 623 := by omega
      omega
    · obtain rfl : p = 636 := by omega
      norm_num at hp
    · obtain rfl : p = 649 := by omega
      norm_num at hp
    · obtain rfl : p = 662 := by omega
      omega
    · obtain rfl : p = 675 := by omega
      norm_num at hp
    · obtain rfl : p = 688 := by omega
      norm_num at hp
    · obtain rfl : p = 701 := by omega
      omega
    · obtain rfl : p = 714 := by omega
      norm_num at hp

theorem tNo103_e127 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe103 : p ≠ 103) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex103 : ¬ 103 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13)
    (hd : 127 ∣ p + 1) (hsq : ¬ 127 * 127 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 127 ≤ u) :
    (1 + 1 / (127 : ℚ)) * tNo103_w p ≤ tNo103_w 127 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 44 ≤ k
  · exact far_le (N := 5587) (by norm_num) (by omega) (tNo103_upper hp.two_le) (by norm_num [tNo103_w])
  · have hk' : k < 44 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 126 := by omega
      norm_num at hp
    · obtain rfl : p = 253 := by omega
      norm_num at hp
    · obtain rfl : p = 380 := by omega
      omega
    · obtain rfl : p = 507 := by omega
      norm_num at hp
    · obtain rfl : p = 634 := by omega
      norm_num at hp
    · obtain rfl : p = 761 := by omega
      omega
    · obtain rfl : p = 888 := by omega
      norm_num at hp
    · obtain rfl : p = 1015 := by omega
      norm_num at hp
    · obtain rfl : p = 1142 := by omega
      omega
    · obtain rfl : p = 1269 := by omega
      norm_num at hp
    · obtain rfl : p = 1396 := by omega
      norm_num at hp
    · obtain rfl : p = 1523 := by omega
      omega
    · obtain rfl : p = 1650 := by omega
      norm_num at hp
    · obtain rfl : p = 1777 := by omega
      exact absurd (hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · obtain rfl : p = 1904 := by omega
      omega
    · obtain rfl : p = 2031 := by omega
      norm_num at hp
    · obtain rfl : p = 2158 := by omega
      norm_num at hp
    · obtain rfl : p = 2285 := by omega
      omega
    · obtain rfl : p = 2412 := by omega
      norm_num at hp
    · obtain rfl : p = 2539 := by omega
      exact absurd (hmin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · obtain rfl : p = 2666 := by omega
      omega
    · obtain rfl : p = 2793 := by omega
      norm_num at hp
    · obtain rfl : p = 2920 := by omega
      norm_num at hp
    · obtain rfl : p = 3047 := by omega
      omega
    · obtain rfl : p = 3174 := by omega
      norm_num at hp
    · obtain rfl : p = 3301 := by omega
      exact absurd (hmin 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · obtain rfl : p = 3428 := by omega
      omega
    · obtain rfl : p = 3555 := by omega
      norm_num at hp
    · obtain rfl : p = 3682 := by omega
      norm_num at hp
    · obtain rfl : p = 3809 := by omega
      omega
    · obtain rfl : p = 3936 := by omega
      norm_num at hp
    · obtain rfl : p = 4063 := by omega
      norm_num at hp
    · obtain rfl : p = 4190 := by omega
      omega
    · obtain rfl : p = 4317 := by omega
      norm_num at hp
    · obtain rfl : p = 4444 := by omega
      norm_num at hp
    · obtain rfl : p = 4571 := by omega
      omega
    · obtain rfl : p = 4698 := by omega
      norm_num at hp
    · obtain rfl : p = 4825 := by omega
      norm_num at hp
    · obtain rfl : p = 4952 := by omega
      omega
    · obtain rfl : p = 5079 := by omega
      norm_num at hp
    · obtain rfl : p = 5206 := by omega
      norm_num at hp
    · obtain rfl : p = 5333 := by omega
      omega
    · obtain rfl : p = 5460 := by omega
      norm_num at hp

theorem tNo103_edge {p c : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe103 : p ≠ 103) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex103 : ¬ 103 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13) (hc3 : c ≠ 3) (hcz : c ≠ 31) (hce5 : c ≠ 5) (hce61 : c ≠ 61) (hce103 : c ≠ 103)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → c ≤ u)
    (hne : tNo103_w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * tNo103_w p ≤ tNo103_w c := by
  by_cases hc7 : c = 7
  · subst hc7
    exact tNo103_e7 hp h3 hpz hpe5 hpe61 hpe103 hex5 hex61 hex103 hf hd hsq hmin
  by_cases hc13 : c = 13
  · subst hc13
    exact tNo103_e13 hp h3 hpz hpe5 hpe61 hpe103 hex5 hex61 hex103 hf hd hsq hmin
  by_cases hc127 : c = 127
  · subst hc127
    exact tNo103_e127 hp h3 hpz hpe5 hpe61 hpe103 hex5 hex61 hex103 hf hd hsq hmin
  exfalso
  apply hne
  unfold tNo103_w
  simp only [if_neg hc3, if_neg hcz, if_neg hce5, if_neg hce61, if_neg hce103, if_neg hc7, if_neg hc13, if_neg hc127]

/-- Weights of table z31x5no127 (numeric total 1.999938 < 2). -/
def tNo127_w (p : ℕ) : ℚ :=
  if p = 3 then 1 else if p = 31 then 1 else if p = 5 then 1 else if p = 61 then 1 else if p = 127 then 1 else if p = 7 then (10240 / 8229 : ℚ) else if p = 13 then (8960 / 8229 : ℚ) else if p = 103 then (640 / 633 : ℚ) else if p = 823 then (8240 / 8229 : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem tNo127_upper {p : ℕ} (hp : 2 ≤ p) : tNo127_w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold tNo127_w
  split_ifs
  all_goals first | exact h1 | exact le_refl _ | (subst_vars; norm_num)

theorem tNo127_lower {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) (hz : p ≠ 31) (he5 : p ≠ 5) (he61 : p ≠ 61) (he127 : p ≠ 127) :
    1 + 1 / (p : ℚ) ≤ tNo127_w p := by
  unfold tNo127_w
  split_ifs
  all_goals first | (exfalso; omega) | exact one_add_le_B hp | (subst_vars; norm_num)

theorem tNo127_e7 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe127 : p ≠ 127) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex127 : ¬ 127 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13)
    (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 7 ≤ u) :
    (1 + 1 / (7 : ℚ)) * tNo127_w p ≤ tNo127_w 7 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 4 ≤ k
  · exact far_le (N := 27) (by norm_num) (by omega) (tNo127_upper hp.two_le) (by norm_num [tNo127_w])
  · have hk' : k < 4 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 6 := by omega
      norm_num at hp
    · obtain rfl : p = 13 := by omega
      norm_num [tNo127_w]
    · obtain rfl : p = 20 := by omega
      omega

theorem tNo127_e13 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe127 : p ≠ 127) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex127 : ¬ 127 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 13 ≤ u) :
    (1 + 1 / (13 : ℚ)) * tNo127_w p ≤ tNo127_w 13 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 20 ≤ k
  · exact far_le (N := 259) (by norm_num) (by omega) (tNo127_upper hp.two_le) (by norm_num [tNo127_w])
  · have hk' : k < 20 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 12 := by omega
      norm_num at hp
    · obtain rfl : p = 25 := by omega
      norm_num at hp
    · obtain rfl : p = 38 := by omega
      omega
    · obtain rfl : p = 51 := by omega
      norm_num at hp
    · obtain rfl : p = 64 := by omega
      norm_num at hp
    · obtain rfl : p = 77 := by omega
      omega
    · obtain rfl : p = 90 := by omega
      norm_num at hp
    · obtain rfl : p = 103 := by omega
      norm_num [tNo127_w]
    · obtain rfl : p = 116 := by omega
      omega
    · obtain rfl : p = 129 := by omega
      norm_num at hp
    · obtain rfl : p = 142 := by omega
      norm_num at hp
    · obtain rfl : p = 155 := by omega
      omega
    · obtain rfl : p = 168 := by omega
      norm_num at hp
    · obtain rfl : p = 181 := by omega
      exact absurd (hmin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · obtain rfl : p = 194 := by omega
      omega
    · obtain rfl : p = 207 := by omega
      norm_num at hp
    · obtain rfl : p = 220 := by omega
      norm_num at hp
    · obtain rfl : p = 233 := by omega
      omega
    · obtain rfl : p = 246 := by omega
      norm_num at hp

theorem tNo127_e103 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe127 : p ≠ 127) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex127 : ¬ 127 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13)
    (hd : 103 ∣ p + 1) (hsq : ¬ 103 * 103 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 103 ≤ u) :
    (1 + 1 / (103 : ℚ)) * tNo127_w p ≤ tNo127_w 103 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 20 ≤ k
  · exact far_le (N := 2059) (by norm_num) (by omega) (tNo127_upper hp.two_le) (by norm_num [tNo127_w])
  · have hk' : k < 20 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 102 := by omega
      norm_num at hp
    · obtain rfl : p = 205 := by omega
      norm_num at hp
    · obtain rfl : p = 308 := by omega
      omega
    · obtain rfl : p = 411 := by omega
      norm_num at hp
    · obtain rfl : p = 514 := by omega
      norm_num at hp
    · obtain rfl : p = 617 := by omega
      omega
    · obtain rfl : p = 720 := by omega
      norm_num at hp
    · obtain rfl : p = 823 := by omega
      norm_num [tNo127_w]
    · obtain rfl : p = 926 := by omega
      omega
    · obtain rfl : p = 1029 := by omega
      norm_num at hp
    · obtain rfl : p = 1132 := by omega
      norm_num at hp
    · obtain rfl : p = 1235 := by omega
      omega
    · obtain rfl : p = 1338 := by omega
      norm_num at hp
    · obtain rfl : p = 1441 := by omega
      norm_num at hp
    · obtain rfl : p = 1544 := by omega
      omega
    · obtain rfl : p = 1647 := by omega
      norm_num at hp
    · obtain rfl : p = 1750 := by omega
      norm_num at hp
    · obtain rfl : p = 1853 := by omega
      omega
    · obtain rfl : p = 1956 := by omega
      norm_num at hp

theorem tNo127_e823 {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe127 : p ≠ 127) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex127 : ¬ 127 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13)
    (hd : 823 ∣ p + 1) (hsq : ¬ 823 * 823 ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → 823 ≤ u) :
    (1 + 1 / (823 : ℚ)) * tNo127_w p ≤ tNo127_w 823 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hbig : 20 ≤ k
  · exact far_le (N := 16459) (by norm_num) (by omega) (tNo127_upper hp.two_le) (by norm_num [tNo127_w])
  · have hk' : k < 20 := by omega
    interval_cases k
    · omega
    · obtain rfl : p = 822 := by omega
      norm_num at hp
    · obtain rfl : p = 1645 := by omega
      norm_num at hp
    · obtain rfl : p = 2468 := by omega
      omega
    · obtain rfl : p = 3291 := by omega
      norm_num at hp
    · obtain rfl : p = 4114 := by omega
      norm_num at hp
    · obtain rfl : p = 4937 := by omega
      omega
    · obtain rfl : p = 5760 := by omega
      norm_num at hp
    · obtain rfl : p = 6583 := by omega
      norm_num at hp
    · obtain rfl : p = 7406 := by omega
      omega
    · obtain rfl : p = 8229 := by omega
      norm_num at hp
    · obtain rfl : p = 9052 := by omega
      norm_num at hp
    · obtain rfl : p = 9875 := by omega
      omega
    · obtain rfl : p = 10698 := by omega
      norm_num at hp
    · obtain rfl : p = 11521 := by omega
      norm_num at hp
    · obtain rfl : p = 12344 := by omega
      omega
    · obtain rfl : p = 13167 := by omega
      norm_num at hp
    · obtain rfl : p = 13990 := by omega
      norm_num at hp
    · obtain rfl : p = 14813 := by omega
      omega
    · obtain rfl : p = 15636 := by omega
      norm_num at hp

theorem tNo127_edge {p c : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p + 1) (hpz : p ≠ 31) (hpe5 : p ≠ 5) (hpe61 : p ≠ 61) (hpe127 : p ≠ 127) (hex5 : ¬ 5 ∣ p + 1) (hex61 : ¬ 61 ∣ p + 1) (hex127 : ¬ 127 ∣ p + 1) (hf : 7 ∣ p + 1 → p = 13) (hc3 : c ≠ 3) (hcz : c ≠ 31) (hce5 : c ≠ 5) (hce61 : c ≠ 61) (hce127 : c ≠ 127)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hmin : ∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 31 → u ∣ p + 1 → c ≤ u)
    (hne : tNo127_w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * tNo127_w p ≤ tNo127_w c := by
  by_cases hc7 : c = 7
  · subst hc7
    exact tNo127_e7 hp h3 hpz hpe5 hpe61 hpe127 hex5 hex61 hex127 hf hd hsq hmin
  by_cases hc13 : c = 13
  · subst hc13
    exact tNo127_e13 hp h3 hpz hpe5 hpe61 hpe127 hex5 hex61 hex127 hf hd hsq hmin
  by_cases hc103 : c = 103
  · subst hc103
    exact tNo127_e103 hp h3 hpz hpe5 hpe61 hpe127 hex5 hex61 hex127 hf hd hsq hmin
  by_cases hc823 : c = 823
  · subst hc823
    exact tNo127_e823 hp h3 hpz hpe5 hpe61 hpe127 hex5 hex61 hex127 hf hd hsq hmin
  exfalso
  apply hne
  unfold tNo127_w
  simp only [if_neg hc3, if_neg hcz, if_neg hce5, if_neg hce61, if_neg hce127, if_neg hc7, if_neg hc13, if_neg hc103, if_neg hc823]

end EvenTwoSplitCore

namespace EvenTwoSplitCore

open Finset

theorem bound_core {z m e : ℕ} {P : Finset ℕ} (zs : z = 7 ∨ z = 31) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (zP : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : Even m) (big : 40 ≤ m) (twice : 2 ≤ e) : False := by
  obtain ⟨x, S⟩ := setting_of zs hP zP E hm big twice
  have hx2 : x ≠ 2 := (S.hP x S.xP).2
  have hxp := S.xp
  have hx3 := S.xmod
  have hx5 : 5 ≤ x := by have := hxp.two_le; omega
  rcases zs with rfl | rfl
  · have hxx : 5 ≤ x := hx5
    exact S.run tZ7_w 5 (by norm_num) hxx
      (fun p hp => by
        obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
        exact ⟨tZ7_lower hpp.two_le hp3 hpz , tZ7_upper hpp.two_le⟩)
      (fun p hp c hc hd hmin hne => by
        obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
        obtain ⟨hcP, hcp, hc2, hc3, hcx, hcz, -, -⟩ := S.core_facts hc
        exact tZ7_edge hpp h3 hpz hc3 hcz hd (S.sqfree c hcp hc2 hcz p hpP) hmin hne)
      (by norm_num [tZ7_w])
      (by
        intro q hq
        norm_num [tinySet] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [tZ7_w])
      (by norm_num [tZ7_w, tinySet, prod_insert])
  · by_cases h5 : x = 5
    · subst h5
      have hxx : 5 ≤ 5 := le_refl 5
      by_cases h7 : 7 ∈ P
      · by_cases h13 : 13 ∈ P
        · have h61 : 61 ∉ P := fun h => S.kill (T := {3, 5, 7, 13, 61}) (by
            intro t ht
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl
            exacts [S.threeP, S.xP, h7, h13, h]) (by norm_num [prod_insert])
          by_cases h103 : 103 ∈ P
          · have h127 : 127 ∉ P := fun h => S.kill (T := {3, 5, 7, 13, 103, 127}) (by
              intro t ht
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
              exacts [S.threeP, S.xP, h7, h13, h103, h]) (by norm_num [prod_insert])
            exact S.run tNo127_w 5 (by norm_num) hxx
              (fun p hp => by
                obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
                exact ⟨tNo127_lower hpp.two_le hp3 hpz hpx (fun h => h61 (h ▸ hpP)) (fun h => h127 (h ▸ hpP)), tNo127_upper hpp.two_le⟩)
              (fun p hp c hc hd hmin hne => by
                obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
                obtain ⟨hcP, hcp, hc2, hc3, hcx, hcz, -, -⟩ := S.core_facts hc
                exact tNo127_edge hpp h3 hpz hpx (fun h => h61 (h ▸ hpP)) (fun h => h127 (h ▸ hpP)) hx (fun hd => h61 (S.closeP 61 (by norm_num) (by norm_num) (by norm_num) p hpP hd)) (fun hd => h127 (S.closeP 127 (by norm_num) (by norm_num) (by norm_num) p hpP hd)) (fun hd7 => S.uniq 7 (by norm_num) (by norm_num) (by norm_num) p hpP 13 h13 hd7 (by norm_num)) hc3 hcz hcx (fun h => h61 (h ▸ hcP)) (fun h => h127 (h ▸ hcP)) hd (S.sqfree c hcp hc2 hcz p hpP) hmin hne)
              (by norm_num [tNo127_w])
              (by
                intro q hq
                norm_num [tinySet] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [tNo127_w])
              (by norm_num [tNo127_w, tinySet, prod_insert])
          · exact S.run tNo103_w 5 (by norm_num) hxx
              (fun p hp => by
                obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
                exact ⟨tNo103_lower hpp.two_le hp3 hpz hpx (fun h => h61 (h ▸ hpP)) (fun h => h103 (h ▸ hpP)), tNo103_upper hpp.two_le⟩)
              (fun p hp c hc hd hmin hne => by
                obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
                obtain ⟨hcP, hcp, hc2, hc3, hcx, hcz, -, -⟩ := S.core_facts hc
                exact tNo103_edge hpp h3 hpz hpx (fun h => h61 (h ▸ hpP)) (fun h => h103 (h ▸ hpP)) hx (fun hd => h61 (S.closeP 61 (by norm_num) (by norm_num) (by norm_num) p hpP hd)) (fun hd => h103 (S.closeP 103 (by norm_num) (by norm_num) (by norm_num) p hpP hd)) (fun hd7 => S.uniq 7 (by norm_num) (by norm_num) (by norm_num) p hpP 13 h13 hd7 (by norm_num)) hc3 hcz hcx (fun h => h61 (h ▸ hcP)) (fun h => h103 (h ▸ hcP)) hd (S.sqfree c hcp hc2 hcz p hpP) hmin hne)
              (by norm_num [tNo103_w])
              (by
                intro q hq
                norm_num [tinySet] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [tNo103_w])
              (by norm_num [tNo103_w, tinySet, prod_insert])
        · exact S.run tNo13_w 5 (by norm_num) hxx
            (fun p hp => by
              obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
              exact ⟨tNo13_lower hpp.two_le hp3 hpz hpx (fun h => h13 (h ▸ hpP)), tNo13_upper hpp.two_le⟩)
            (fun p hp c hc hd hmin hne => by
              obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
              obtain ⟨hcP, hcp, hc2, hc3, hcx, hcz, -, -⟩ := S.core_facts hc
              exact tNo13_edge hpp h3 hpz hpx (fun h => h13 (h ▸ hpP)) hx (fun hd => h13 (S.closeP 13 (by norm_num) (by norm_num) (by norm_num) p hpP hd)) hc3 hcz hcx (fun h => h13 (h ▸ hcP)) hd (S.sqfree c hcp hc2 hcz p hpP) hmin hne)
            (by norm_num [tNo13_w])
            (by
              intro q hq
              norm_num [tinySet] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [tNo13_w])
            (by norm_num [tNo13_w, tinySet, prod_insert])
      · exact S.run tNo7_w 5 (by norm_num) hxx
          (fun p hp => by
            obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
            exact ⟨tNo7_lower hpp.two_le hp3 hpz hpx (fun h => h7 (h ▸ hpP)), tNo7_upper hpp.two_le⟩)
          (fun p hp c hc hd hmin hne => by
            obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
            obtain ⟨hcP, hcp, hc2, hc3, hcx, hcz, -, -⟩ := S.core_facts hc
            exact tNo7_edge hpp h3 hpz hpx (fun h => h7 (h ▸ hpP)) hx (fun hd => h7 (S.closeP 7 (by norm_num) (by norm_num) (by norm_num) p hpP hd)) hc3 hcz hcx (fun h => h7 (h ▸ hcP)) hd (S.sqfree c hcp hc2 hcz p hpP) hmin hne)
          (by norm_num [tNo7_w])
          (by
            intro q hq
            norm_num [tinySet] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [tNo7_w])
          (by norm_num [tNo7_w, tinySet, prod_insert])
    · have h8 : x ≠ 8 := by
        rintro rfl
        norm_num at hxp
      have hxx : 11 ≤ x := by omega
      exact S.run tX11_w 11 (by norm_num) hxx
        (fun p hp => by
          obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
          exact ⟨tX11_lower hpp.two_le hp3 hpz , tX11_upper hpp.two_le⟩)
        (fun p hp c hc hd hmin hne => by
          obtain ⟨hpP, hpp, hp2, hp3, hpx, hpz, h3, hx⟩ := S.core_facts hp
          obtain ⟨hcP, hcp, hc2, hc3, hcx, hcz, -, -⟩ := S.core_facts hc
          exact tX11_edge hpp h3 hpz hc3 hcz hd (S.sqfree c hcp hc2 hcz p hpP) hmin hne)
        (by norm_num [tX11_w])
        (by
          intro q hq
          norm_num [tinySet] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [tX11_w])
        (by norm_num [tX11_w, tinySet, prod_insert])

end EvenTwoSplitCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1.H4 := by
  refine ⟨40, ?_⟩
  intro n hn z hz hrep heven
  by_contra! hlarge
  have hzp : z.Prime := ((hrep z).mpr rfl).1
  have hz2 : z ≠ 2 := ((hrep z).mpr rfl).2.1
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hrep
  have hzmem := Nat.mem_primeFactors.mpr ⟨hzp, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzmem hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he := (hzp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hrep z).mpr rfl).2.2
  refine EvenTwoSplitCore.bound_core hz hP ?_ E heven (by omega) he
  simp

