import OMAReductions.R_oeis_a402036_R1

-- Reduction oeis-a402036.R1.H2.R2 of step oeis-a402036.R1.H2
-- Credit: @connoranderson

/-!
Any escaping orbit has arbitrarily large terms with at least five prime factors
counted with multiplicity. They are tail minima or successors of tail minima.
The proof uses four explicit growth factors, retaining the mod 3 restriction
in the two-step transition from an even multiple of 3.
-/

namespace OMA.R_oeis_a402036_R1_H2_R2

open OMA.S_oeis_a402036
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

private lemma link (n : ℕ) (hn : 1 < n) : σ 1 n = chowla n + 1 + n := by
  have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hn⟩
  have he : n.properDivisors.filter (1 < ·) = n.properDivisors.erase 1 := by
    ext d
    simp only [mem_filter, mem_erase, Nat.mem_properDivisors]
    have hp (h : d ∣ n) := Nat.pos_of_dvd_of_pos h (by omega)
    constructor
    · rintro ⟨hd, h⟩; exact ⟨by omega, hd⟩
    · rintro ⟨h, hd, hl⟩; exact ⟨⟨hd, hl⟩, lt_of_le_of_ne (hp hd) (Ne.symm h)⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, chowla, he,
    sum_erase_add _ _ h1]

private lemma split_prime {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∃ a u : ℕ, 0 < u ∧ ¬ p ∣ u ∧ n = p^a*u ∧
      n.primeFactorsList.length = a + u.primeFactorsList.length ∧
      σ 1 n = (∑ k ∈ range (a+1), p^k) * σ 1 u := by
  obtain ⟨a,u,hpu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hu := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
  refine ⟨a,u,hu,hpu,rfl,?_,?_⟩
  · rw [(Nat.perm_primeFactorsList_mul (pow_ne_zero a hp.ne_zero) hu.ne').length_eq,
      hp.primeFactorsList_pow, List.length_append, List.length_replicate]
  · rw [isMultiplicative_sigma.map_mul_of_coprime
      ((hp.coprime_iff_not_dvd.mpr hpu).pow_left a), sigma_one_apply_prime_pow hp]

private lemma mul_prime_bound {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    σ 1 (p*n) ≤ (p+1)*σ 1 n := by
  obtain ⟨a,u,_,hpu,rfl,_,he⟩ := split_prime hp hn
  rw [he, ← mul_assoc, ← pow_succ', isMultiplicative_sigma.map_mul_of_coprime
    ((hp.coprime_iff_not_dvd.mpr hpu).pow_left _), sigma_one_apply_prime_pow hp, ← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [sum_range_succ', show p^(0:ℕ) = 1 by simp, add_mul, one_mul, mul_sum]
  simp_rw [pow_succ']
  exact Nat.add_le_add_left (by
    simpa using (single_le_sum (f := fun k => p^k) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.zero_lt_succ a)))) _

private lemma rough {l : List ℕ} {b : ℕ}
    (hl : ∀ p ∈ l, Nat.Prime p ∧ b ≤ p) :
    b^l.length * σ 1 l.prod ≤ (b+1)^l.length * l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hbp⟩ := hl p List.mem_cons_self
    have h := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have h0 : 0 < l.prod := by
      apply Nat.pos_of_ne_zero
      rw [Ne, List.prod_eq_zero_iff]
      exact fun hq => (hl 0 (List.mem_cons_of_mem _ hq)).1.ne_zero rfl
    simp only [List.length_cons, List.prod_cons]
    calc
      _ ≤ b^(l.length+1)*((p+1)*σ 1 l.prod) := Nat.mul_le_mul_left _ (mul_prime_bound hp h0)
      _ = (b*(p+1))*(b^l.length * σ 1 l.prod) := by rw [pow_succ]; ring
      _ ≤ ((b+1)*p)*((b+1)^l.length * l.prod) := Nat.mul_le_mul (by nlinarith) h
      _ = _ := by rw [pow_succ]; ring

/-- One factor in the rough part exceeds 100. Charge that factor at 101/100
and each remaining occurrence at 12/11, even for repeated primes. -/
private lemma tail_bound {m : ℕ} (hm : 0 < m)
    (hl : ∀ q ∈ m.primeFactorsList, 11 ≤ q)
    (hb : ∃ p ∈ m.primeFactorsList, 100 < p) :
    ∃ t : ℕ, m.primeFactorsList.length = t+1 ∧
      100 * 11^t * σ 1 m ≤ 101 * 12^t * m ∧ (t = 0 → σ 1 m = m+1) := by
  obtain ⟨p,hp,hb⟩ := hb
  have hq := Nat.prime_of_mem_primeFactorsList hp
  let l := m.primeFactorsList.erase p
  have hperm : m.primeFactorsList.Perm (p::l) := List.perm_cons_erase hp
  have he : m = p * l.prod := (Nat.prod_primeFactorsList hm.ne').symm.trans hperm.prod_eq
  have h0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (he ▸ hm.ne' : p*l.prod ≠ 0))
  have hr := rough (b := 11) (l := l) (fun q h => by
    have hh := List.mem_of_mem_erase h
    exact ⟨Nat.prime_of_mem_primeFactorsList hh, hl _ hh⟩)
  refine ⟨l.length, hperm.length_eq, ?_, ?_⟩
  · calc
      _ ≤ 100 * 11^l.length * ((p+1) * σ 1 l.prod) :=
        Nat.mul_le_mul_left _ (he.symm ▸ mul_prime_bound hq h0)
      _ = (100*(p+1)) * (11^l.length * σ 1 l.prod) := by ring
      _ ≤ (101*p) * (12^l.length * l.prod) := Nat.mul_le_mul (by omega) hr
      _ = 101 * 12^l.length * m := by
        conv_rhs => rw [he]
        ring
  · intro ht
    have he' := List.length_eq_zero_iff.mp ht
    rw [he', List.prod_nil, mul_one] at he
    rw [he, ← pow_one p, sigma_one_apply_prime_pow hq]
    simp [sum_range_succ, add_comm]

private lemma big_prime {n : ℕ} (hn : 100^4 < n) (hk : n.primeFactorsList.length ≤ 4) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 100 < p := by
  by_contra! h
  have hl : ∀ p ∈ n.primeFactorsList, p ≤ 100 := fun p hp =>
    h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  have h0 : 0 < n := by omega
  exact hn.not_ge (calc
    n = n.primeFactorsList.prod := (Nat.prod_primeFactorsList h0.ne').symm
    _ ≤ 100^n.primeFactorsList.length := List.prod_le_pow_card _ _ hl
    _ ≤ 100^4 := Nat.pow_le_pow_right (by decide) hk)

private lemma pass_prime {p n d a : ℕ} (hp : p.Prime) (hl : d < p) (hd : 0 < d)
    (h : p ∣ d^a*n) : p ∣ n := by
  exact (hp.dvd_mul.mp h).resolve_left
    (fun he => hl.not_ge (Nat.le_of_dvd hd (hp.dvd_of_dvd_pow he)))

set_option maxHeartbeats 900000 in
/-- A kernel check of the 35 possible exponent vectors. The four bounds are
indexed by the divisibility of n by 2 and by 3. In the nondecreasing cases the vector
also certifies a parity flip, and a multiple of 3 loses its factor 3. -/
private lemma small_table (a b c d t : ℕ) (h : a+b+c+d+t ≤ 3) :
    let A := 2^a * 3^b * 5^c * 7^d
    let B := (∑ i ∈ range (a+1), 2^i) * (∑ i ∈ range (b+1), 3^i) *
      (∑ i ∈ range (c+1), 5^i) * (∑ i ∈ range (d+1), 7^i)
    let k : ℕ := if a = 0 then (if b = 0 then 160 else 185)
      else (if b = 0 then 214 else 243)
    B * (101*12^t) ≤ k*A*11^t ∧
      (200*A*11^t ≤ B*(101*12^t) →
        (2 ∣ B ∨ t = 0) ∧
        (b ≠ 0 → 3 ∣ B ∨ (t = 0 ∧ B = 28))) := by
  have T : ∀ a b c d t : Fin 4, a.val+b.val+c.val+d.val+t.val ≤ 3 →
      let A := 2^a.val * 3^b.val * 5^c.val * 7^d.val
      let B := (∑ i ∈ range (a.val+1), 2^i) * (∑ i ∈ range (b.val+1), 3^i) *
        (∑ i ∈ range (c.val+1), 5^i) * (∑ i ∈ range (d.val+1), 7^i)
      let k : ℕ := if a.val = 0 then (if b.val = 0 then 160 else 185)
        else (if b.val = 0 then 214 else 243)
      B * (101*12^t.val) ≤ k*A*11^t.val ∧
        (200*A*11^t.val ≤ B*(101*12^t.val) →
          (2 ∣ B ∨ t.val = 0) ∧
          (b.val ≠ 0 → 3 ∣ B ∨ (t.val = 0 ∧ B = 28))) := by decide +kernel
  exact T ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨t,by omega⟩ h

private lemma prime_split_dvd {p n u a : ℕ} (h : n = p^a*u) (hu : ¬ p ∣ u) :
    p ∣ n ↔ a ≠ 0 := by
  rw [h]
  by_cases ha : a = 0
  · simp [ha, hu]
  · exact iff_of_true (dvd_mul_of_dvd_left (dvd_pow_self p ha) _) ha

private lemma peel {n : ℕ} (hn : 100^4 < n) (hk : n.primeFactorsList.length ≤ 4) :
    ∃ a b c d t m : ℕ, 0 < m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧
      (2 ∣ n ↔ a ≠ 0) ∧ (3 ∣ n ↔ b ≠ 0) ∧
      a+b+c+d+t ≤ 3 ∧
      n = 2^a * 3^b * 5^c * 7^d * m ∧
      σ 1 n = (∑ i ∈ range (a+1), 2^i) * (∑ i ∈ range (b+1), 3^i) *
        (∑ i ∈ range (c+1), 5^i) * (∑ i ∈ range (d+1), 7^i) * σ 1 m ∧
      100 * 11^t * σ 1 m ≤ 101 * 12^t * m ∧ (t = 0 → σ 1 m = m+1) := by
  obtain ⟨p,hp,hpn,hp100⟩ := big_prime hn hk
  obtain ⟨a,x,hx,h2,e2,l2,s2⟩ := split_prime Nat.prime_two (show 0 < n by omega)
  obtain ⟨b,y,hy,h3,e3,l3,s3⟩ := split_prime Nat.prime_three hx
  obtain ⟨c,z,hz,h5,e5,l5,s5⟩ := split_prime (by decide : Nat.Prime 5) hy
  obtain ⟨d,m,hm,h7,e7,l7,s7⟩ := split_prime (by decide : Nat.Prime 7) hz
  have hmz : m ∣ z := e7.symm ▸ dvd_mul_left _ _
  have hmy : m ∣ y := hmz.trans (e5.symm ▸ dvd_mul_left _ _)
  have hmx : m ∣ x := hmy.trans (e3.symm ▸ dvd_mul_left _ _)
  have hm2 : ¬ 2 ∣ m := fun h => h2 (h.trans hmx)
  have hm3 : ¬ 3 ∣ m := fun h => h3 (h.trans hmy)
  have hm5 : ¬ 5 ∣ m := fun h => h5 (h.trans hmz)
  have hpm : p ∣ m := by
    rw [e2,e3,e5,e7] at hpn
    have hpx := pass_prime hp (d := 2) (by omega) (by decide) hpn
    have hpy := pass_prime hp (d := 3) (by omega) (by decide) hpx
    have hpz := pass_prime hp (d := 5) (by omega) (by decide) hpy
    exact pass_prime hp (d := 7) (by omega) (by decide) hpz
  have hl : ∀ q ∈ m.primeFactorsList, 11 ≤ q := by
    intro q hq
    have hqd := Nat.dvd_of_mem_primeFactorsList hq
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    by_contra! ht
    interval_cases q <;> contradiction
  have hp' := (Nat.mem_primeFactorsList hm.ne').mpr ⟨hp, hpm⟩
  obtain ⟨t,lt',ht,ht0⟩ := tail_bound hm hl ⟨p,hp',hp100⟩
  refine ⟨a,b,c,d,t,m,hm,hm2,hm3,prime_split_dvd e2 h2,?_,by omega,?_,?_,ht,ht0⟩
  · rw [← prime_split_dvd e3 h3, e2, Nat.prime_three.dvd_mul]
    simp [show ¬ 3 ∣ 2^a from fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)]
  · rw [e2,e3,e5,e7]; simp only [mul_assoc]
  · rw [s2,s3,s5,s7]; simp only [mul_assoc]

/-- Four one-step estimates, and the two congruence restrictions on rises. -/
theorem light_step {n : ℕ} (hn : 100^4 < n) (hk : n.primeFactorsList.length ≤ 4) :
    100 * chowla n < (if 2 ∣ n then (if 3 ∣ n then 143 else 114)
      else (if 3 ∣ n then 85 else 60)) * n ∧
    (n ≤ chowla n → ¬ 2 ∣ chowla n ∧ (3 ∣ n → ¬ 3 ∣ chowla n)) := by
  obtain ⟨a,b,c,d,t,m,hm,hm2,hm3,h2,h3,hk',he,hs,ht,ht0⟩ := peel hn hk
  let A := 2^a * 3^b * 5^c * 7^d
  let B := (∑ i ∈ range (a+1), 2^i) * (∑ i ∈ range (b+1), 3^i) *
    (∑ i ∈ range (c+1), 5^i) * (∑ i ∈ range (d+1), 7^i)
  let k : ℕ := if a = 0 then (if b = 0 then 160 else 185)
    else (if b = 0 then 214 else 243)
  change n = A*m at he
  change σ 1 n = B * σ 1 m at hs
  obtain ⟨cap,attr⟩ := small_table a b c d t hk'
  have upper : 100 * σ 1 n * 11^t ≤ B * (101*12^t) * m := by
    calc
      _ = B * (100*11^t*σ 1 m) := by rw [hs]; ring
      _ ≤ B * (101*12^t*m) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
  have hb : 100 * σ 1 n ≤ k*n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 11^t by positivity)
    exact upper.trans ((Nat.mul_le_mul_right m cap).trans_eq (by
      change k*A*11^t*m = k*n*11^t
      rw [he]; ring))
  have hlink := link n (by omega)
  constructor
  · simp only [h2,h3]
    unfold k at hb
    by_cases ha : a = 0 <;> by_cases hb' : b = 0 <;> simp [ha,hb'] at hb ⊢ <;> omega
  intro hr
  have ha : a ≠ 0 := by
    intro hh
    unfold k at hb
    by_cases hb' : b = 0 <;> simp [hh,hb'] at hb <;> omega
  have h2n := h2.mpr ha
  have high : 200*A*11^t ≤ B*(101*12^t) := by
    apply Nat.le_of_mul_le_mul_right _ hm
    apply le_trans _ upper
    calc
      _ = 200*n*11^t := by rw [he]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨par,three⟩ := attr high
  constructor
  · have hσ : 2 ∣ σ 1 n := by
      rw [hs]
      rcases par with h | h
      · exact dvd_mul_of_dvd_left h _
      · rw [ht0 h]
        exact dvd_mul_of_dvd_right (by omega : 2 ∣ m+1) _
    omega
  · intro h3n
    rcases three (h3.mp h3n) with h | ⟨h,hb'⟩
    · have hσ : 3 ∣ σ 1 n := hs.symm ▸ dvd_mul_of_dvd_left h _
      omega
    · rw [ht0 h, show B = 28 from hb'] at hs
      omega

/-- A failure of one-step descent with at most four factors has either a
five-factor successor or a two-step contraction by a factor below 0.969. -/
theorem two_step {n : ℕ} (hn : 100^4 < n) (hk : n.primeFactorsList.length ≤ 4)
    (hu : n ≤ chowla n) (hk' : (chowla n).primeFactorsList.length ≤ 4) :
    1000 * chowla (chowla n) < 969 * n := by
  obtain ⟨h,h'⟩ := light_step hn hk
  obtain ⟨h2,h3⟩ := h' hu
  have hnext := (light_step (hn.trans_le hu) hk').1
  rw [if_neg h2] at hnext
  by_cases hd : 3 ∣ n
  · rw [if_neg (h3 hd)] at hnext
    simp only [if_pos hd] at h
    split at h <;> omega
  · simp only [if_neg hd] at h
    split at h <;> split at hnext <;> omega

private lemma goes_up (f : ℕ → ℕ) (hi : Function.Injective f) (B : ℕ) :
    ∃ j : ℕ, ∀ k ≥ j, B ≤ f k := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨j,hj⟩ := ih
    by_cases he : ∃ i, f i = b
    · obtain ⟨i,hi'⟩ := he
      refine ⟨max j (i+1), fun k hk => ?_⟩
      obtain ⟨hj',hi''⟩ := max_le_iff.mp hk
      have hne : f k ≠ b := fun h => (show k ≠ i by omega) (hi (h.trans hi'.symm))
      exact lt_of_le_of_ne (hj k hj') hne.symm
    · refine ⟨j, fun k hk => ?_⟩
      exact lt_of_le_of_ne (hj k hk) (fun h => he ⟨k,h.symm⟩)

private lemma tail_minimum {n : ℕ} (hi : Function.Injective (fun i : ℕ => chowla^[i] n))
    (B : ℕ) : ∃ j : ℕ, B < chowla^[j] n ∧
      ∀ i : ℕ, 0 < i → chowla^[j] n < chowla^[j+i] n := by
  classical
  obtain ⟨k,hk⟩ := goes_up _ hi (B+1)
  have h : ∃ m : ℕ, ∃ j ≥ k, chowla^[j] n = m := ⟨_,k,le_rfl,rfl⟩
  obtain ⟨j,hj,hmin⟩ := Nat.find_spec h
  refine ⟨j,hk j hj,fun i hi' => ?_⟩
  have hm : Nat.find h ≤ chowla^[j+i] n := Nat.find_min' h ⟨j+i,by omega,rfl⟩
  exact lt_of_le_of_ne (hmin.le.trans hm) (fun he => (show j ≠ j+i by omega) (hi he))

private lemma no_repeat {n : ℕ}
    (hn : ¬ ∃ i p : ℕ, 0 < p ∧ chowla^[i+p] n = chowla^[i] n) :
    Function.Injective (fun i : ℕ => chowla^[i] n) := by
  have h (i j : ℕ) (hij : i < j) (he : chowla^[j] n = chowla^[i] n) : False :=
    hn ⟨i,j-i,by omega,by rwa [Nat.add_sub_of_le hij.le]⟩
  intro i j he
  rcases lt_trichotomy i j with hl|hl|hl
  · exact False.elim (h i j hl he.symm)
  · exact hl
  · exact False.elim (h j i hl he)

/-- A finite witness for large even starts with at least five prime factors
counted with multiplicity. A repeat or any return at or below the start suffices. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → 5 ≤ n.primeFactorsList.length → 2 ∣ n →
    ∃ i j : ℕ, i < j ∧ (chowla^[i] n = chowla^[j] n ∨ chowla^[j] n ≤ n)

/-- For large odd starts with at least five factors, a repeat also suffices.
The drop required otherwise depends on whether the start is divisible by 3. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → 5 ≤ n.primeFactorsList.length → ¬ 2 ∣ n →
    ∃ i j : ℕ, i < j ∧ (chowla^[i] n = chowla^[j] n ∨
      (if 3 ∣ n then 114 else 143) * chowla^[j] n ≤ 100 * n)

/-- Every injective orbit has arbitrarily large terms with at least five
prime factors at a tail minimum or immediately following one. -/
theorem obstruction {n : ℕ} (hi : Function.Injective (fun i : ℕ => chowla^[i] n))
    (B : ℕ) : ∃ j : ℕ, B < chowla^[j] n ∧ 5 ≤ (chowla^[j] n).primeFactorsList.length ∧
      ∀ i : ℕ, 0 < i →
        100 * chowla^[j] n < (if 2 ∣ chowla^[j] n then 100
          else if 3 ∣ chowla^[j] n then 114 else 143) * chowla^[j+i] n := by
  obtain ⟨j,hj,ht⟩ := tail_minimum hi (max (100^4) B)
  obtain ⟨hbig,hB⟩ := max_lt_iff.mp hj
  by_cases hk : 5 ≤ (chowla^[j] n).primeFactorsList.length
  · refine ⟨j,hB,hk,fun i hi' => ?_⟩
    have := ht i hi'
    split <;> first | omega | split <;> omega
  have hu := ht 1 (by decide)
  have hn : chowla^[j+1] n = chowla (chowla^[j] n) := Function.iterate_succ_apply' _ _ _
  rw [hn] at hu
  have hk' : (chowla^[j] n).primeFactorsList.length ≤ 4 := by omega
  have hh : 5 ≤ (chowla (chowla^[j] n)).primeFactorsList.length := by
    by_contra! he
    have hs := two_step hbig hk' hu.le (by omega)
    have ha := ht 2 (by decide)
    rw [show j+2 = (j+1)+1 from rfl, Function.iterate_succ_apply', hn] at ha
    omega
  obtain ⟨hc,hd⟩ := light_step hbig hk'
  obtain ⟨hodd,h3⟩ := hd hu.le
  refine ⟨j+1,by rw [hn]; omega,by rw [hn]; exact hh,fun i _ => ?_⟩
  rw [hn, if_neg hodd, Nat.add_assoc]
  have hv := ht (1+i) (by omega)
  by_cases h : 3 ∣ chowla (chowla^[j] n)
  · rw [if_pos h]
    simp only [if_neg (show ¬ 3 ∣ chowla^[j] n from fun hh => h3 hh h)] at hc
    split at hc <;> omega
  · rw [if_neg h]
    split at hc <;> split at hc <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a402036_R1.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩ n _ _
  by_contra hn
  have hi := no_repeat hn
  obtain ⟨j,hj,hk,hd⟩ := obstruction hi (max A B)
  obtain ⟨hA,hB⟩ := max_lt_iff.mp hj
  have hshift (i : ℕ) : chowla^[i] (chowla^[j] n) = chowla^[j+i] n := by
    rw [Nat.add_comm j, Function.iterate_add_apply]
  have hne (i k : ℕ) (h : i < k) :
      chowla^[i] (chowla^[j] n) ≠ chowla^[k] (chowla^[j] n) := by
    rw [hshift, hshift]
    exact fun he => h.ne (Nat.add_left_cancel (hi he))
  by_cases h : 2 ∣ chowla^[j] n
  · obtain ⟨i,k,hik,hw⟩ := ha _ hA hk h
    have hu := hw.resolve_left (hne i k hik)
    rw [hshift] at hu
    have hl := hd k (by omega)
    rw [if_pos h] at hl
    omega
  · obtain ⟨i,k,hik,hw⟩ := hb _ hB hk h
    have hu := hw.resolve_left (hne i k hik)
    rw [hshift] at hu
    have hl := hd k (by omega)
    rw [if_neg h] at hl
    exact hl.not_ge hu

end OMA.R_oeis_a402036_R1_H2_R2
