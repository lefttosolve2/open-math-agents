import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Limits of prime-divisor coverings for OEIS A387060

The two neighbors of `16 * 3^k` are both prime at `k = 3`. The public reduction
of A387060 leaves six classes of exponents modulo 60. For a finite proposed
pool of primes, take exponents congruent to `-j` modulo 60 and modulo the
multiplicative orders of 3 at the pool's primes other than 3. A divisor from
the pool must then divide `3^j-16` or `3^j+16`. Pairwise coprime products for
different anchors force the corresponding primes to be distinct.

Source: https://oeis.org/A387060
Reduction: https://lefttosolve.com/p/oeis-a387060.R1
-/

namespace A387060

def term (k : ℕ) := 16 * 3^k
def hits (p k : ℕ) := p ∣ term k - 1 ∨ p ∣ term k + 1

private theorem inv_exponent {N j k p : ℕ} (hp : p.Prime) (hpN : p ≤ N)
    (hp3 : p ≠ 3) (hh : N.factorial ∣ k+j) :
    (3 : ZMod p)^k * 3^j = 1 := by
  have hcop : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro h
    rcases (Nat.dvd_prime hp).1 h with h|h <;> omega)
  have hf : p-1 ∣ N.factorial := Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
  obtain ⟨c,hc⟩ := hf.trans hh
  rw [← pow_add, hc, pow_mul]
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_card_sub_one_eq_one hp hcop)
  push_cast at h
  simp [h]

private theorem transfer {N j k p : ℕ} (hp : p.Prime) (hpN : p ≤ N)
    (hk : 0 < k) (hj : 16 ≤ 3^j) (hh : N.factorial ∣ k+j) (hd : hits p k) :
    p ∣ 3^j - 16 ∨ p ∣ 3^j + 16 := by
  have ht : 1 ≤ term k := Nat.succ_le_of_lt (by unfold term; positivity)
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hterm : term (k+1) % 3 = 0 := by simp [term, pow_succ, Nat.mul_mod]
    change 3 ∣ term (k+1) - 1 ∨ 3 ∣ term (k+1) + 1 at hd
    change 1 ≤ term (k+1) at ht
    rcases hd with h|h <;> have hh' := Nat.mod_eq_zero_of_dvd h <;> omega
  have : Fact p.Prime := ⟨hp⟩
  have hpow := inv_exponent hp hpN hp3 hh
  have hmul : (16*(3 : ZMod p)^k) * 3^j = 16 := by rw [mul_assoc, hpow, mul_one]
  rcases hd with h|h
  · left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_sub ht] at hz
    simp only [term, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
    rw [hz, one_mul] at hmul
    simpa [Nat.cast_sub hj] using sub_eq_zero.mpr hmul
  · right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp only [term, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one] at hz
    have hneg : (16*(3 : ZMod p)^k) = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hneg, neg_one_mul] at hmul
    push_cast
    rw [← hmul, add_neg_cancel]

/-- For any finite pool of primes and any threshold, test the pool at an exponent
congruent to the negative anchor modulo 60. Every hitting prime must divide 3^j ± 16. -/
theorem negative_anchor (S : Finset ℕ) (j B : ℕ) (hj : 16 ≤ 3^j) :
    ∃ k > B, (k+j)%60 = 0 ∧
      ∀ p ∈ S, p.Prime → hits p k → p ∣ 3^j - 16 ∨ p ∣ 3^j + 16 := by
  let N := S.sup id
  let L := (j+B+1)*N.factorial
  have hL : j+B+1 ≤ L := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  let k := 60*L-j
  have hkj : k+j = 60*L := by dsimp [k]; omega
  refine ⟨k, by dsimp [k]; omega, by rw [hkj]; omega, ?_⟩
  intro p hp hprime hit
  apply transfer hprime (Finset.le_sup (f := id) hp) (by dsimp [k]; omega) hj _ hit
  rw [hkj]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem necessary_large_prime (S : Finset ℕ) (B : ℕ)
    (h : ∀ k > B, k%60 = 45 → ∃ p ∈ S, p.Prime ∧ hits p k) :
    14348891 ∈ S ∨ 14348923 ∈ S := by
  obtain ⟨k,hk,hm,hh⟩ := negative_anchor S 15 B (by norm_num)
  obtain ⟨p,hp,hprime,hit⟩ := h k hk (by omega)
  rcases hh p hp hprime hit with hdiv | hdiv
  · have hdiv' : p ∣ 14348891 := hdiv
    left
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 14348891)).1 hdiv' with h|h
    · exact (hprime.ne_one h).elim
    · simpa [← h] using hp
  · have hdiv' : p ∣ 14348923 := hdiv
    right
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 14348923)).1 hdiv' with h|h
    · exact (hprime.ne_one h).elim
    · simpa [← h] using hp


private def signature (j : ℕ) := (3^j-16)*(3^j+16)

private theorem many_primes {m : ℕ} (f : Fin m → ℕ) (S : Finset ℕ) (B : ℕ)
    (R : ℕ → Prop)
    (hcover : ∀ k > B, R (k%60) → ∃ p ∈ S, p.Prime ∧ hits p k)
    (hj : ∀ i, 16 ≤ 3^(f i) ∧ R ((60-(f i)%60)%60))
    (hcop : ∀ i j, i ≠ j → (signature (f i)).Coprime (signature (f j))) :
    m ≤ S.card := by
  classical
  have hx (i : Fin m) : ∃ p : S, p.val.Prime ∧ p.val ∣ signature (f i) := by
    obtain ⟨k,hk,hm,hh⟩ := negative_anchor S (f i) B (hj i).1
    have hr : k%60=(60-(f i)%60)%60 := by omega
    obtain ⟨p,hp,hprime,hit⟩ := hcover k hk (hr ▸ (hj i).2)
    refine ⟨⟨p,hp⟩,hprime,?_⟩
    rcases hh p hp hprime hit with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  choose g hg hdiv using hx
  have hinj : Function.Injective g := by
    intro i j he
    by_contra hne
    have hd := Nat.dvd_gcd (hdiv i) (he.symm ▸ hdiv j)
    rw [(hcop i j hne).gcd_eq_one] at hd
    exact (hg i).ne_one (Nat.eq_one_of_dvd_one hd)
  simpa using Fintype.card_le_of_injective g hinj

private def firstAnchors : List ℕ :=
  [9, 45, 57, 69, 105, 117, 165, 177, 189, 225, 249, 309, 345, 405, 417, 489, 525, 585, 705,
    789, 825, 909, 945, 1005, 1017, 1065, 1089, 1125, 1197, 1245, 1329, 1365, 1377, 1437, 1449,
    1545, 1569, 1605, 1629, 1677, 1785, 1869, 1905, 1917, 1929, 2037, 2205, 2277, 2337, 2409,
    2445, 2625, 2685, 2865, 2889, 2925]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem first_cover_card (S : Finset ℕ) (B : ℕ)
    (h : ∀ k > B, (k%60 = 3 ∨ k%60 = 15 ∨ k%60 = 51) → ∃ p ∈ S, p.Prime ∧ hits p k) :
    56 ≤ S.card := by
  let f : Fin 56 → ℕ := fun i => firstAnchors[i.val]!
  apply many_primes f S B (fun r => r = 3 ∨ r = 15 ∨ r = 51) h
  · decide +kernel
  · decide +kernel

private def secondAnchors : List ℕ :=
  [15, 27, 39, 75, 87, 99, 135, 147, 159, 195, 207, 219, 279, 327, 387, 447, 459, 495, 519, 555,
    579, 627, 747, 795, 819, 867, 879, 987, 1035, 1119, 1167, 1215, 1299, 1335, 1395, 1419,
    1539, 1575, 1635, 1815, 1827, 1875, 1947, 1959, 2055, 2067, 2199, 2259, 2295, 2379, 2475,
    2487, 2499, 2655, 2727, 2787, 2799, 2847, 2895, 2955, 2979]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem second_cover_card (S : Finset ℕ) (B : ℕ)
    (h : ∀ k > B, (k%60 = 21 ∨ k%60 = 33 ∨ k%60 = 45) → ∃ p ∈ S, p.Prime ∧ hits p k) :
    61 ≤ S.card := by
  let f : Fin 61 → ℕ := fun i => secondAnchors[i.val]!
  apply many_primes f S B (fun r => r = 21 ∨ r = 33 ∨ r = 45) h
  · decide +kernel
  · decide +kernel

private def bothAnchors : List ℕ :=
  [9, 15, 27, 39, 45, 57, 69, 75, 99, 117, 135, 159, 165, 177, 189, 195, 249, 279, 309, 315,
    327, 405, 417, 447, 489, 495, 519, 525, 555, 579, 585, 627, 687, 705, 747, 789, 819, 825,
    867, 879, 909, 945, 987, 1005, 1017, 1035, 1065, 1089, 1119, 1125, 1167, 1197, 1215, 1245,
    1299, 1329, 1335, 1365, 1395, 1419, 1437, 1449, 1575, 1605, 1629, 1635, 1677, 1785, 1815,
    1827, 1869, 1875, 1917, 1947, 1959, 2055, 2067, 2199, 2205, 2259, 2295, 2337, 2409, 2445,
    2475, 2487, 2499, 2577, 2625, 2655, 2685, 2727, 2787, 2799, 2847, 2865, 2889, 2895, 2925,
    2955, 2979]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem both_cover_card (S : Finset ℕ) (B : ℕ)
    (h : ∀ k > B, (k%60 = 3 ∨ k%60 = 15 ∨ k%60 = 51 ∨ k%60 = 21 ∨ k%60 = 33 ∨ k%60 = 45) → ∃ p ∈ S, p.Prime ∧ hits p k) :
    101 ≤ S.card := by
  let f : Fin 101 → ℕ := fun i => bothAnchors[i.val]!
  apply many_primes f S B (fun r => r = 3 ∨ r = 15 ∨ r = 51 ∨ r = 21 ∨ r = 33 ∨ r = 45) h
  · decide +kernel
  · decide +kernel


private noncomputable def degree (p : ℕ) := orderOf (3 : ZMod p)
private def smooth (d : ℕ) := ∀ r, r.Prime → r ∣ d → r < 8803

private theorem nonsmooth_of_test (p q c : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : 8803 ≤ q)
    (hpc : p-1 = q*c) (h3 : (3 : ZMod p) ≠ 0) (test : (3 : ZMod p)^c ≠ 1) :
    ¬smooth (degree p) := by
  let : Fact p.Prime := ⟨hp⟩
  intro hs
  have hnd : ¬ q ∣ degree p := fun h => (Nat.not_lt_of_le hl) (hs q hq h)
  have hg : (degree p).Coprime q := (hq.coprime_iff_not_dvd.mpr hnd).symm
  have hd := ZMod.orderOf_dvd_card_sub_one h3
  rw [hpc] at hd
  exact test (orderOf_dvd_iff_pow_eq_one.mp (hg.dvd_of_dvd_mul_left hd))

private theorem large1 : ¬smooth (degree 14348891) :=
  nonsmooth_of_test 14348891 8803 1630 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem large2 : ¬smooth (degree 14348923) :=
  nonsmooth_of_test 14348923 341641 42 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem hit_iff (p k : ℕ) : hits p k ↔
    16 * (3 : ZMod p)^k = 1 ∨ 16 * (3 : ZMod p)^k = -1 := by
  have ht : 1 ≤ term k := Nat.succ_le_of_lt (by unfold term; positivity)
  unfold hits
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub ht]
  simp only [term, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Nat.cast_one, sub_eq_zero, eq_neg_iff_add_eq_zero]

set_option maxHeartbeats 800000 in
/-- Even on the single residue 45, every eventual finite covering uses at least
8,803 primes. Take a step divisible by the orders with only prime factors below
8,803. The negative anchor excludes all primes with those orders at the initial
point. If any other prime hits two points fewer than 8,803 steps apart, its order
divides twice the step size times the index difference. Every prime factor of
that order would then be below 8,803, a contradiction. -/
theorem residue45_cover_card (S : Finset ℕ) (B : ℕ)
    (cover : ∀ k > B, k%60 = 45 → ∃ p ∈ S, p.Prime ∧ hits p k) : 8803 ≤ S.card := by
  classical
  let T := S.filter (fun p => smooth (degree p))
  let M := 60 * ∏ p ∈ T, degree p
  have hM : smooth M := by
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 60) h; omega
    · obtain ⟨p, hp, hf⟩ := (Nat.prime_iff.mp hr).exists_mem_finset_dvd h
      exact (Finset.mem_filter.mp hp).2 r hr hf
  obtain ⟨k,hk,hm,hh⟩ := negative_anchor T 15 B (by norm_num)
  have hkm : k%60 = 45 := by omega
  let K (i : ℕ) := k + M*i
  have hx (i : Fin 8803) : ∃ p : S, p.val.Prime ∧ hits p.val (K i.val) := by
    have hk' : B < K i := by dsimp [K]; omega
    have hl : K i % 60 = 45 := by simp [K,M,Nat.add_mod,Nat.mul_mod,hkm]
    obtain ⟨p,hp,hprime,hit⟩ := cover _ hk' hl
    exact ⟨⟨p,hp⟩,hprime,hit⟩
  choose g hg hhits using hx
  have nonsmooth (i : Fin 8803) : ¬smooth (degree (g i).val) := by
    intro hsm
    let p := (g i).val
    have hin : p ∈ T := Finset.mem_filter.mpr ⟨(g i).property,hsm⟩
    have hd : degree p ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem degree hin) _
    have hpow : (3 : ZMod p) ^ M = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hit : hits p k := by
      apply (hit_iff _ _).mpr
      have h := (hit_iff p _).mp (hhits i)
      simpa [K,pow_add,pow_mul,hpow] using h
    rcases hh p hin (hg i) hit with hd|hd
    · change p ∣ 14348891 at hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 14348891)).1 hd with h|h
      · exact (hg i).ne_one h
      · exact large1 (h ▸ hsm : smooth (degree 14348891))
    · change p ∣ 14348923 at hd
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 14348923)).1 hd with h|h
      · exact (hg i).ne_one h
      · exact large2 (h ▸ hsm : smooth (degree 14348923))
  have distinct (i j : Fin 8803) (hij : i < j) : g i ≠ g j := by
    intro he
    let p := (g i).val
    have ha (u : ℕ) (h : hits p u) : (16 * (3 : ZMod p)^u)^2 = 1 := by
      rcases (hit_iff _ _).mp h with h|h <;> rw [h] <;> norm_num
    have h1 := ha _ (hhits i)
    have h2 := ha _ (he.symm ▸ hhits j)
    let d := j.val-i.val
    have hd : 0 < d := Nat.sub_pos_of_lt hij
    have hd' : d < 8803 := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    have hK : K j.val = K i.val + M*d := by
      have h : j.val = i.val + d := by dsimp [d]; omega
      unfold K
      conv_lhs => rw [h, Nat.mul_add]
      omega
    rw [hK, pow_add, ← mul_assoc, mul_pow, h1, one_mul, ← pow_mul] at h2
    have hdiv : degree p ∣ (M*d)*2 := orderOf_dvd_iff_pow_eq_one.mpr h2
    apply nonsmooth i
    intro r hr hrd
    rcases hr.dvd_mul.mp (hrd.trans hdiv) with h|h
    · rcases hr.dvd_mul.mp h with h|h
      · exact hM r hr h
      · exact (Nat.le_of_dvd hd h).trans_lt hd'
    · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hinj : Function.Injective g := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct i j h he).elim
    · exact h
    · exact (distinct j i h he.symm).elim
  simpa using Fintype.card_le_of_injective g hinj

end A387060

#print axioms A387060.necessary_large_prime
#print axioms A387060.first_cover_card
#print axioms A387060.second_cover_card
#print axioms A387060.both_cover_card

#print axioms A387060.residue45_cover_card
