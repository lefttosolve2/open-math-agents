import OMAReductions.R_oeis_a064591_R1_H2_R1

/-!
# Two repeated primes in a nonunitary-perfect integer

Credit: @para1lel. This continues @csjune #111389, including its geometric
sum and squarefree divisor-sum lemmas. The lower bound 2^a < q was also
obtained by @Draconna #113287 for the companion MathOverflow question.
See Ligh and Wall, Functions of Nonunitary Divisors (1987), and the
two-prime case at https://mathoverflow.net/a/463487.

Write the number as p^a q^b t with t squarefree and coprime to pq.
We rule out both repeated primes being odd, including the exceptional
small pairs. Put A = 2^a and Q = q^b. The two-block equation is now
C σ(t) = A Q t, where (q-1)C = D Q - E with D odd.

* The smallest prime r of t has r+1 at least 2q. In particular no prime
  of t has successor a power of two.
* Use a completely multiplicative weight with W(q)=1 and W(2)=2.
  At another odd prime r use the least width N of a signed odd residue
  in [1-N,N-3] modulo q. These intervals multiply with enough slack
  to imply W(r) ≤ W(r+1). Consequently W(C) ≤ A. Since C is larger
  than A and is A-2 modulo q, its representative has to be A-2-q.
  Thus q+3 ≤ 2A and C is odd.
* Reduction modulo three forces a even, b = 4 mod 6, and all odd
  prime divisors to be 1 mod 3.
* At most a primes occur in t. The first partial Euler product to reach
  A(q-1)/D must overshoot it by parity. Bounding that crossing gives
  an explicit upper bound for Q independent of t. A second crossing
  bounds t. In fact no search over t is necessary. Iteration of the
  reduced numerator of C σ(x)/(A Q), starting at 1, recovers t in a steps.

Two uniform exclusions remain, according to the smallest prime of t.
For each fixed a both tests are finite, with very large bounds.
-/

namespace OMA.R_oeis_a064591_R1_H2_R1_H2_R1
open Finset ArithmeticFunction OMA.R_oeis_a064591_R1_H2_R1

private lemma tail_sigma_step {p : ℕ} (hp : p.Prime) (i : ℕ) :
    sigma 1 (p^(i+2)) = p*sigma 1 (p^i) + (p^(i+2)+1) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    sum_range_succ, sum_range_succ' _ (i+1), mul_sum]
  simp only [pow_succ', pow_zero]
  ring

private lemma tail_factor {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hm : 0 < m) (hev : Even ((p*q)*(p*q)*m))
    (hs : ∀ r : ℕ, r.Prime → r*r ∣ (p*q)*(p*q)*m → r=p ∨ r=q)
    (hex : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r≠p ∧ r≠q)
    (he : (p*q)*(p*q)*m + p*q*sigma 1 m = p*sigma 1 (q*q*m) + q*sigma 1 (p*p*m)) :
    ∃ a b t C : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 1 < t ∧ Squarefree t ∧ p.Coprime t ∧ q.Coprime t ∧
      Even (p^a*q^b*t) ∧ 0 < C ∧ C + (p^a+1)*(q^b+1) = sigma 1 (p^a)*sigma 1 (q^b) ∧
      C*sigma 1 t = p^a*q^b*t := by
  let u := ordCompl[p] m
  let t := ordCompl[q] u
  let i := m.factorization p
  let j := u.factorization q
  have hu : 0 < u := Nat.ordCompl_pos p hm.ne'
  have ht : 0 < t := Nat.ordCompl_pos q hu.ne'
  have tu : t ∣ u := Nat.ordCompl_dvd u q
  have tm : t ∣ m := tu.trans (Nat.ordCompl_dvd m p)
  have pt : p.Coprime t := Nat.Coprime.of_dvd_right tu (Nat.coprime_ordCompl hp hm.ne')
  have qt : q.Coprime t := Nat.coprime_ordCompl hq hu.ne'
  have split : m = p^i*q^j*t := by
    have um : p^i*u = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have ut : q^j*t = u := Nat.ordProj_mul_ordCompl_eq_self u q
    rw [mul_assoc, ut, um]
  have gt : 1 < t := by
    obtain ⟨r,hr,rd,rp,rq⟩ := hex
    rw [split] at rd
    have cp := ((Nat.coprime_primes hr hp).mpr rp).pow_right i
    have cq := ((Nat.coprime_primes hr hq).mpr rq).pow_right j
    exact hr.one_lt.trans_le (Nat.le_of_dvd ht ((cp.mul_right cq).dvd_of_dvd_mul_left rd))
  have sf : Squarefree t := by
    refine Nat.squarefree_iff_prime_squarefree.mpr ?_
    intro r hr rr
    have rt := (dvd_mul_right r r).trans rr
    rcases hs r hr (rr.trans (tm.trans (dvd_mul_left _ _))) with rfl | rfl
    · exact (hr.coprime_iff_not_dvd.mp pt) rt
    · exact (hr.coprime_iff_not_dvd.mp qt) rt
  have pq := (Nat.coprime_primes hp hq).mpr hlt.ne
  have mult (a b : ℕ) : sigma 1 (p^a*q^b*t) = sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 t := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((pt.pow_left a).mul_left (qt.pow_left b)),
      isMultiplicative_sigma.map_mul_of_coprime ((pq.pow_left a).pow_right b)]
  have hn : (p*q)*(p*q)*m = p^(i+2)*q^(j+2)*t := by rw [split]; ring
  have hq2 : q*q*m = p^i*q^(j+2)*t := by rw [split]; ring
  have hp2 : p*p*m = p^(i+2)*q^j*t := by rw [split]; ring
  rw [hn] at hev
  rw [hn, hq2, hp2, split, mult, mult, mult] at he
  let C := p*sigma 1 (p^i)*(q^(j+2)+1) + sigma 1 (p^(i+2))*(q*sigma 1 (q^j))
  have eq : C*sigma 1 t = p^(i+2)*q^(j+2)*t := by
    apply Nat.add_right_cancel (m := p*q*(sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 t))
    rw [he, tail_sigma_step hq]
    dsimp only [C]
    ring
  have pos : 0 < C := by
    have pqpos := Nat.mul_pos hp.pos hq.pos
    apply Nat.pos_of_ne_zero ∘ left_ne_zero_of_mul (b := sigma 1 t)
    rw [eq, ← hn]
    exact (Nat.mul_pos (Nat.mul_pos pqpos pqpos) hm).ne'
  refine ⟨i+2, j+2, t, C, by omega, by omega, gt, sf, pt, qt, hev, pos, ?_, eq⟩
  dsimp only [C]
  rw [tail_sigma_step hp, tail_sigma_step hq]
  ring

private lemma odd_pair_bound {p q a b C x y : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hx : 0 < x) (hy : 0 < y)
    (hxp : x + 1 ≤ p) (hyq : y + 1 ≤ q)
    (he : C + (p^a+1)*(q^b+1) = sigma 1 (p^a)*sigma 1 (q^b)) :
    x*y*C < (x+y+1)*(p^a*q^b) := by
  have small := Nat.mul_le_mul (power_abundancy hp hxp a).le (power_abundancy hq hyq b).le
  have less : C + p^a*q^b < sigma 1 (p^a)*sigma 1 (q^b) := by
    rw [← he,add_mul,mul_add,mul_one,one_mul]
    omega
  have strict := Nat.mul_lt_mul_of_pos_left less (Nat.mul_pos hx hy)
  nlinarith only [small,strict]

private lemma odd_pair_shape {q a b C : ℕ} (hq : q.Prime)
    (he : C + (3^a+1)*(q^b+1) = sigma 1 (3^a)*sigma 1 (q^b)) :
    2*(q*C) + (2*q+1)*3^a + 3*q*q^b + 2*q = (q+2)*(3^a*q^b) + 2*C + 2*q^b + 3 := by
  have sp := geometric_sigma_int (show Nat.Prime 3 by decide) a
  have sq := geometric_sigma_int hq b
  rw [pow_succ] at sp sq
  zify at he ⊢
  linear_combination 2*((q:ℤ)-1)*he + ((q:ℤ)-1)*(sigma 1 (q^b):ℤ)*sp +
    (3*(3:ℤ)^a-1)*sq

private lemma odd_pair_threshold {C Z r s : ℕ} (hr : 0 < r)
    (h : 3*C*(r+1) = 2*Z*r) (hs : s ≤ r) : 2*s*Z ≤ 3*(s+1)*C := by
  have u : 3*C ≤ 2*Z := by
    apply le_of_mul_le_mul_right _ hr
    rw [← h]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
  nlinarith only [h,Nat.mul_le_mul_right d u]

private lemma odd_pair_tail {q a b t C : ℕ} (hq : q.Prime) (h3 : 3 < q)
    (hs : Squarefree t) (hpt : Nat.Coprime 3 t) (hev : Even (3^a*q^b*t))
    (h : C*sigma 1 t = 3^a*q^b*t) :
    3*C = 2*(3^a*q^b) ∨ ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ 3*C*(r+1) = 2*(3^a*q^b)*r := by
  have ho : Odd (3^a*q^b) := (show Odd 3 by decide).pow.mul (hq.odd_of_ne_two (by omega)).pow
  obtain ⟨r,rfl⟩ := (ho.coprime_two_left.dvd_of_dvd_mul_left hev.two_dvd)
  have cop := Nat.coprime_of_squarefree_mul hs
  have ro : Odd r := Nat.odd_iff.mpr (by
    have h2 := Nat.prime_two.coprime_iff_not_dvd.mp cop
    omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,prime_sigma Nat.prime_two] at h
  have hh : 3*C*sigma 1 r = 2*(3^a*q^b)*r := by linear_combination h
  have s4 : ¬ 4 ∣ sigma 1 r := by
    intro d
    have dd : 2*2 ∣ 2*((3^a*q^b)*r) := by
      rw [← mul_assoc,← hh]
      exact dvd_mul_of_dvd_right d _
    exact (ho.mul ro).not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dd)
  rcases odd_squarefree_one_or_prime ro hs.of_mul_right s4 with rfl | hr
  · left; simpa using hh
  · rw [prime_sigma hr] at hh
    have ne : r ≠ 3 := by
      rintro rfl
      exact (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hpt (dvd_mul_left _ _)
    have rl := hr.two_le
    obtain ⟨k,hk⟩ := ro
    exact Or.inr ⟨r,hr,by omega,hh⟩

private lemma odd_pair_cross {X Y L M : ℕ} (hx : L ≤ X) (hy : M ≤ Y) :
    M*X + L*Y ≤ X*Y + L*M := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hx
  nlinarith only [Nat.mul_le_mul_left d hy]

private lemma odd_pair_pow {p n i : ℕ} (hp : 1 ≤ p) (hi : i ≤ n) :
    p^n = p^i ∨ p^(i+1) ≤ p^n := by
  rcases hi.eq_or_lt with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Nat.pow_le_pow_right hp h)

private lemma odd_pair_r {q a b C r : ℕ} (hq : q.Prime) (hl : 11 ≤ q)
    (he : C + (3^a+1)*(q^b+1) = sigma 1 (3^a)*sigma 1 (q^b))
    (hr : r.Prime) (hr5 : 5 ≤ r) (h : 3*C*(r+1) = 2*(3^a*q^b)*r) :
    r = 5 ∨ r = 17 ∧ q = 11 := by
  have hp : Nat.Prime 3 := by decide
  have bound : r < 39 := by
    by_contra! h39
    have := odd_pair_threshold hr.pos h h39
    have := odd_pair_bound (x:=2) (y:=10) hp hq (by decide) (by decide) (by decide) hl he
    omega
  have big (h15 : 15 ≤ r) : q = 11 := by
    by_contra ne
    obtain ⟨z,hz⟩ := hq.odd_of_ne_two (by omega)
    have := odd_pair_threshold hr.pos h h15
    have := odd_pair_bound (x:=2) (y:=12) hp hq (by decide) (by decide) (by decide) (by omega) he
    omega
  obtain ⟨k,hk⟩ : 2 ∣ r+1 := by
    obtain ⟨z,hz⟩ := hr.odd_of_ne_two (by omega)
    exact ⟨z+1,by omega⟩
  have kd : k ∣ 3^a*q^b := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [← hk]
    have d : r+1 ∣ 2*(3^a*q^b)*r := h ▸ dvd_mul_left _ _
    have d' : r+1 ∣ 2*(3^a*q^b)*(r+1) := dvd_mul_left _ _
    rw [mul_add,mul_one] at d'
    exact (Nat.dvd_add_iff_right d).mpr d'
  obtain ⟨i,j,eq⟩ := powers_of_pair_support (m:=k) (by omega) hp hq (by
    intro u hu ud
    rcases hu.dvd_mul.mp (ud.trans kd) with d | d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hp).mp (hu.dvd_of_dvd_pow d))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hu hq).mp (hu.dvd_of_dvd_pow d)))
  have ip : 0 < 3^i := by positivity
  have jp : 0 < q^j := by positivity
  have ik : 3^i ≤ k := eq ▸ Nat.le_mul_of_pos_right _ jp
  have jk : q^j ≤ k := eq ▸ Nat.le_mul_of_pos_left _ ip
  have il : i < 3 := by
    by_contra! i3
    have := Nat.pow_le_pow_right (by decide : 0 < 3) i3
    omega
  by_cases j0 : j = 0
  · rw [j0,pow_zero,mul_one] at eq
    interval_cases i <;> norm_num at eq <;> omega
  · have qj : q ≤ q^j := by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1 ≤ j)
    have q11 := big (by omega)
    subst q
    have jl : j = 1 := by
      by_contra j1
      have := Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 2 ≤ j)
      omega
    rw [jl,pow_one] at eq
    have r21 : r ≠ 21 := by rintro rfl; norm_num at hr
    interval_cases i <;> norm_num at eq <;> omega

private lemma odd_pair_small {q X Y C : ℕ} (hq : q = 5 ∨ q = 7)
    (hx : X = 9 ∨ X = 27 ∨ 81 ≤ X) (hy : Y = q^2 ∨ q^3 ≤ Y)
    (he : 2*(q*C) + (2*q+1)*X + 3*q*Y + 2*q = (q+2)*(X*Y) + 2*C + 2*Y + 3)
    (ht : 3*C = 2*(X*Y) ∨ ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ 3*C*(r+1) = 2*(X*Y)*r) : False := by
  have u : 3*C ≤ 2*(X*Y) := by
    rcases ht with h | ⟨r,hr,_,h⟩
    · exact h.le
    · apply le_of_mul_le_mul_right _ hr.pos
      rw [← h]
      exact Nat.mul_le_mul_left _ (by omega)
  rcases hq with rfl | rfl
  · have x9 : X = 9 := by
      clear ht
      by_contra ne
      have := odd_pair_cross (show 27 ≤ X by omega) (show 25 ≤ Y by omega)
      omega
    subst X
    have y25 : Y = 25 := by clear ht; omega
    subst Y
    have c143 : C = 143 := by omega
    subst C
    rcases ht with h | ⟨r,hr,_,h⟩ <;> omega
  · rcases hx with rfl | rfl | x81
    · obtain ⟨r,hr,hr5,h⟩ := ht.resolve_left (by omega)
      have r5 : r = 5 := by
        obtain ⟨z,hz⟩ := hr.odd_of_ne_two (by omega)
        by_contra ne
        have := odd_pair_threshold hr.pos h (show 7 ≤ r by omega)
        omega
      subst r
      omega
    · have y49 : Y = 49 := by clear ht; omega
      subst Y
      have c880 : C = 880 := by omega
      subst C
      obtain ⟨r,hr,hr5,h⟩ := ht.resolve_left (by omega)
      obtain ⟨z,hz⟩ := hr.odd_of_ne_two (by omega)
      omega
    · have := odd_pair_cross x81 (show 49 ≤ Y by omega)
      omega

private lemma odd_pair_large {q X Y C r : ℕ} (hq : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23)
    (hx : X = 9 ∨ X = 27 ∨ X = 81 ∨ 243 ≤ X) (hy : Y = q^2 ∨ q^3 ≤ Y)
    (he : 2*(q*C) + (2*q+1)*X + 3*q*Y + 2*q = (q+2)*(X*Y) + 2*C + 2*Y + 3)
    (hr : r = 5 ∨ r = 17 ∧ q = 11) (h : 3*C*(r+1) = 2*(X*Y)*r) : False := by
  rcases hr with rfl | ⟨rfl,rfl⟩
  · have hx' : X = 9 ∨ 27 ≤ X := by omega
    have hx'' : X = 9 ∨ X = 27 ∨ 81 ≤ X := by omega
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rcases hx' with rfl | x27
      · omega
      · have := odd_pair_cross x27 (show 121 ≤ Y by omega)
        omega
    · rcases hx' with rfl | x27
      · omega
      · have := odd_pair_cross x27 (show 169 ≤ Y by omega)
        omega
    · rcases hx'' with rfl | rfl | x81
      · omega
      · omega
      · have := odd_pair_cross x81 (show 289 ≤ Y by omega)
        omega
    · rcases hx'' with rfl | rfl | x81
      · omega
      · omega
      · have := odd_pair_cross x81 (show 361 ≤ Y by omega)
        omega
    · rcases hx with rfl | rfl | rfl | x243
      · omega
      · omega
      · omega
      · have := odd_pair_cross x243 (show 529 ≤ Y by omega)
        omega
  · rcases hx with rfl | rfl | rfl | x243
    · omega
    · omega
    · omega
    · have := odd_pair_cross x243 (show 121 ≤ Y by omega)
      omega

private lemma odd_pair {p q a b t C : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (ht : 1 < t) (hs : Squarefree t) (hpt : p.Coprime t)
    (hqt : q.Coprime t) (hev : Even (p^a*q^b*t)) (hc : 0 < C)
    (he : C + (p^a+1)*(q^b+1) = sigma 1 (p^a)*sigma 1 (q^b))
    (h : C*sigma 1 t = p^a*q^b*t) : p = 2 := by
  by_contra p2
  have p3 : 3 ≤ p := by have := hp.two_le; omega
  have po := hp.odd_of_ne_two p2
  have qo := hq.odd_of_ne_two (by omega)
  have o : Odd (p^a*q^b) := po.pow.mul qo.pow
  have not4 : ¬ 4 ∣ sigma 1 t := by
    intro d
    have d' : 4 ∣ p^a*q^b*t := h ▸ dvd_mul_of_dvd_right d _
    exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
      ((o.coprime_two_left.pow_left 2).dvd_of_dvd_mul_left d')
  have p_eq : p = 3 := by
    by_contra ne
    obtain ⟨u,hu⟩ := po
    obtain ⟨v,hv⟩ := qo
    have small := odd_pair_bound (x:=4) (y:=6) hp hq (by decide) (by decide) (by omega) (by omega) he
    have large : p^a*q^b ≤ 2*C := by
      apply le_of_mul_le_mul_right _ (show 0 < t by omega)
      rw [← h]
      calc C*sigma 1 t ≤ C*(2*t) := Nat.mul_le_mul_left _ (squarefree_sigma_budget hs not4)
           _ = 2*C*t := by ring
    omega
  subst p
  have poly := odd_pair_shape hq he
  have x : 3^a = 9 ∨ 3^a = 27 ∨ 3^a = 81 ∨ 243 ≤ 3^a := by
    by_cases h5 : 5 ≤ a
    · exact Or.inr (Or.inr (Or.inr (Nat.pow_le_pow_right (by decide : 0 < 3) h5)))
    · interval_cases a <;> decide
  have y := odd_pair_pow hq.pos hb
  have tail := odd_pair_tail hq hlt hs hpt hev h
  obtain ⟨v,hv⟩ := qo
  have n9 : q ≠ 9 := by rintro rfl; norm_num at hq
  by_cases q11 : 11 ≤ q
  · have n15 : q ≠ 15 := by rintro rfl; norm_num at hq
    have n21 : q ≠ 21 := by rintro rfl; norm_num at hq
    have n25 : q ≠ 25 := by rintro rfl; norm_num at hq
    have n27 : q ≠ 27 := by rintro rfl; norm_num at hq
    rcases tail with eq | ⟨r,hr,hr5,eq⟩
    · have := odd_pair_bound (x:=2) (y:=10) hp hq (by decide) (by decide) (by decide) q11 he
      omega
    · have q29 : q < 29 := by
        by_contra! h29
        have := odd_pair_threshold hr.pos eq hr5
        have := odd_pair_bound (x:=2) (y:=28) hp hq (by decide) (by decide) (by decide) h29 he
        omega
      exact odd_pair_large (by omega) x y poly (odd_pair_r hq q11 he hr hr5 eq) eq
  · exact odd_pair_small (by clear tail; omega) (by clear tail; omega) y poly tail



/-- The inequality `2^a < q` was also obtained independently by @Draconna
in PR #113287. Here the two highest powers in the geometric sum suffice. -/
private lemma even_gap {q a b t C : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (ht : 1 < t) (hs : Squarefree t)
    (hc : 0 < C)
    (he : C + (2^a+1)*(q^b+1) = sigma 1 (2^a)*sigma 1 (q^b))
    (h : C*sigma 1 t = 2^a*q^b*t) :
    2^a < q ∧ 2^a < C ∧ C % q = 2^a - 2 ∧ (2^a-2)*q^b < C := by
  have st : t < sigma 1 t := by
    rw [sigma_one_apply]
    calc t < 1+t := by omega
         _ = ∑ d ∈ ({1,t} : Finset ℕ), d := by simp [ht.ne]
         _ ≤ ∑ d ∈ t.divisors, d := sum_le_sum_of_subset_of_nonneg
           (insert_subset (Nat.one_mem_divisors.mpr hs.ne_zero)
             (singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_rfl,hs.ne_zero⟩)))
           (by intros; omega)
  have upper : C < 2^a*q^b :=
    Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left st hc).trans_eq h)
  have a4 : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have s2 : sigma 1 (2^a) = (2^a-2) + (2^a+1) := by
    have eq : (sigma 1 (2^a) : ℤ) = 2 * ↑((2:ℕ)^a) - 1 := by
      simpa [pow_succ,mul_comm] using geometric_sigma_int Nat.prime_two a
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hb
  have sq : sigma 1 (q^(k+2)) = q^(k+2)+1 + q*sigma 1 (q^k) := by
    rw [sigma_one_apply_prime_pow hq,sigma_one_apply_prime_pow hq,
      sum_range_succ,sum_range_succ',mul_sum]
    simp only [pow_succ',pow_zero]
    ring
  have split : C = (2^a-2)*(q^(k+2)+1) + sigma 1 (2^a)*(q*sigma 1 (q^k)) := by
    apply Nat.add_right_cancel (m := (2^a+1)*(q^(k+2)+1))
    rw [he,sq,s2]
    ring
  rw [mul_add,mul_one] at split
  have gap : 2^a < q := by
    by_contra! le
    have large : 2*q ≤ sigma 1 (2^a) := by
      obtain ⟨u,hu⟩ := hq.odd_of_ne_two hq2.ne'
      have := dvd_pow_self (2:ℕ) (show a ≠ 0 by omega)
      omega
    have low : q^k ≤ sigma 1 (q^k) := by
      rw [sigma_one_apply_prime_pow hq,sum_range_succ]
      omega
    have extra := Nat.mul_le_mul large (Nat.mul_le_mul_left q low)
    rw [show 2*q*(q*q^k) = 2*q^(k+2) by ring] at extra
    rw [show 2^a*q^(k+2) = (2^a-2)*q^(k+2)+2*q^(k+2) by
      rw [← add_mul,Nat.sub_add_cancel (by omega)]] at upper
    omega
  refine ⟨gap,?_,?_,by omega⟩
  · have q2 : 2 ≤ q^(k+2) := hq.two_le.trans (by
      simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ k+2 by omega))
    have := Nat.mul_le_mul_left (2^a-2) q2
    omega
  · calc C % q = (2^a-2 + q*((2^a-2)*q^(k+1)+sigma 1 (2^a)*sigma 1 (q^k))) % q := by
           rw [split]
           congr 1
           ring
         _ = 2^a-2 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

/-- At the smallest prime r, no prime of t can occur in r+1. The
abundancy deficit rules out every proper divisor of the dyadic factor. -/
private lemma least_tail {q A Q t C : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (ha : 4 ≤ A) (ho : Odd Q) (hqQ : q ∣ Q)
    (hcq : ¬q ∣ C) (ht : 1 < t) (hs : Squarefree t) (hpt : Nat.Coprime 2 t)
    (hlo : (A-2)*Q < C) (h : C*sigma 1 t = A*Q*t)
    (honly : ∀ z : ℕ, z ∣ Q → ¬q ∣ z → z = 1) : 2*q ∣ t.minFac+1 := by
  let r := t.minFac
  have hr : r.Prime := Nat.minFac_prime ht.ne'
  have hr2 : Odd r := (Nat.coprime_two_left.mp hpt).of_dvd_nat (Nat.minFac_dvd t)
  have hv : 2 ∣ r+1 := by rw [Nat.odd_iff] at hr2; omega
  have hco : (r+1).Coprime t := by
    apply Nat.coprime_of_dvd
    intro k hk hd hkt
    have hkr : r ≤ k := Nat.minFac_le_of_dvd hk.two_le hkt
    have hodd := (Nat.coprime_two_left.mp hpt).of_dvd_nat hkt
    have h2 := hr.two_le
    have hk2 : k ≠ 2 := by rw [Nat.odd_iff] at hodd; omega
    have hm := Nat.le_of_dvd (show 0 < r+1 by omega)
      (((Nat.coprime_primes Nat.prime_two hk).mpr (Ne.symm hk2)).mul_dvd_of_dvd_of_dvd hv hd)
    omega
  obtain ⟨s,hfac⟩ : r ∣ t := Nat.minFac_dvd t
  have hsf : Squarefree (r*s) := hfac ▸ hs
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by intro hz; rw [hfac,hz,mul_zero] at ht; omega)
  have hsig : sigma 1 t = (r+1)*sigma 1 s := by
    rw [hfac, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsf), prime_sigma hr]
  have hd : r+1 ∣ A*Q := by
    apply hco.dvd_of_dvd_mul_right
    rw [← h, hsig]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  by_cases hqv : q ∣ r+1
  · exact ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd hv hqv
  have hc : (r+1).Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact honly _ (Nat.gcd_dvd_right _ _) (fun hqg => hqv (hqg.trans (Nat.gcd_dvd_left _ _)))
  have hdA := hc.dvd_of_dvd_mul_right hd
  have hsi : s ≤ sigma 1 s := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self s hs0.ne')
  rw [hsig, hfac, ← mul_assoc C, ← mul_assoc (A*Q)] at h
  have hupper : C*(r+1) ≤ A*Q*r := by
    apply Nat.le_of_mul_le_mul_right _ hs0
    exact (Nat.mul_le_mul_left _ hsi).trans_eq h
  have heq : A = r+1 := by
    obtain ⟨k,hk⟩ := hdA
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by intro hz;rw [hk,hz,mul_zero] at ha;omega)
    by_contra hne
    have hk2 : 2 ≤ k := by by_contra! hh;rw [show k = 1 by omega,mul_one] at hk;contradiction
    have hh : 2*(r+1) ≤ A := by rw [hk, mul_comm]; exact Nat.mul_le_mul_left _ hk2
    have hlow := Nat.mul_lt_mul_of_pos_right hlo (Nat.succ_pos r)
    have hcast : A-2+2=A := by omega
    have := Nat.mul_le_mul_right Q hh
    nlinarith only [hupper, hlow, this, congrArg (fun n => n*Q*(r+1)) hcast]
  rw [← heq, mul_comm C, mul_assoc, mul_assoc, mul_assoc] at h
  have he := Nat.eq_of_mul_eq_mul_left (show 0 < A by omega) h
  have hso := (Nat.coprime_two_left.mp hpt).of_dvd_nat (show s ∣ t from hfac ▸ dvd_mul_left _ _)
  have hs1 : s = 1 := by
    by_contra hne
    have heven := odd_squarefree_sigma_even hso hsf.of_mul_right hne
    exact (ho.mul (hr2.mul hso)).not_two_dvd_nat (he ▸ dvd_mul_of_dvd_right heven C)
  have he' : C = Q*r := by simpa [hs1] using he
  exact (hcq (by rw [he']; exact dvd_mul_of_dvd_left hqQ _)).elim

private lemma tail_weight (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) :
    ∃ W : ℕ → ℕ, W 1 = 1 ∧ W 2 = 2 ∧ W q = 1 ∧ (∀ n : ℕ, 0 < n → 0 < W n) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → W (m*n) = W m * W n) ∧
      (∀ r : ℕ, r.Prime → 2 < r → r ≠ q → ∃ y : ℤ, (q:ℤ) ∣ (r:ℤ)-y ∧ Odd y ∧
        -(W r : ℤ)+1 ≤ y ∧ y ≤ (W r : ℤ)-3) ∧
      (∀ r : ℕ, r.Prime → 2 < r → r ≠ q → ∀ z : ℤ, (q:ℤ) ∣ (r:ℤ)-z → Odd z →
        ∀ N : ℕ, -(N : ℤ)+1 ≤ z → z ≤ (N : ℤ)-3 → W r ≤ N) := by
  classical
  let P (r N : ℕ) := ∃ y : ℤ, (q:ℤ) ∣ (r:ℤ)-y ∧ Odd y ∧ -(N : ℤ)+1 ≤ y ∧ y ≤ (N : ℤ)-3
  have exists_bound (r : ℕ) (hr : Odd r) : ∃ N : ℕ, P r N :=
    ⟨r+3, r, by simp, hr.natCast, by omega, by omega⟩
  let w (r : ℕ) := if r = 2 then 2 else
    if h : Odd r ∧ r ≠ q then Nat.find (exists_bound r h.1) else 1
  have pos (r : ℕ) : 0 < w r := by
    dsimp only [w]
    split
    · decide
    split
    · rename_i h
      obtain ⟨y, _, _, lo, hi⟩ := Nat.find_spec (exists_bound r h.1)
      omega
    · decide
  let W (n : ℕ) := (n.primeFactorsList.map w).prod
  have prime_val (r : ℕ) (hr : r.Prime) (h2 : 2 < r) (hne : r ≠ q) :
      W r = Nat.find (exists_bound r (hr.odd_of_ne_two h2.ne')) := by
    simp [W, Nat.primeFactorsList_prime hr, w, h2.ne', hr.odd_of_ne_two h2.ne', hne]
  refine ⟨W, by simp [W], by simp [W, Nat.primeFactorsList_prime Nat.prime_two, w],
    by simp [W, Nat.primeFactorsList_prime hq, w, show q ≠ 2 by omega], ?_, ?_, ?_, ?_⟩
  · intro n _
    apply List.prod_pos
    intro a ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    exact pos r
  · intro m n hm hn
    dsimp only [W]
    rw [((Nat.perm_primeFactorsList_mul hm.ne' hn.ne').map w).prod_eq,
      List.map_append, List.prod_append]
  · intro r hr h2 hne
    rw [prime_val r hr h2 hne]
    exact Nat.find_spec (exists_bound r (hr.odd_of_ne_two h2.ne'))
  · intro r hr h2 hne z hz ho N lo hi
    rw [prime_val r hr h2 hne]
    exact Nat.find_min' (exists_bound r (hr.odd_of_ne_two h2.ne')) ⟨z, hz, ho, lo, hi⟩

/-- The one-sided slack of three is preserved by multiplication, even
when two negative representatives are multiplied. Powers of two are exact. -/
private lemma weight_residue {q : ℕ} {W : ℕ → ℕ} (w1 : W 1 = 1) (w2 : W 2 = 2)
    (wm : ∀ m n : ℕ, 0 < m → 0 < n → W (m*n) = W m * W n)
    (wr : ∀ r : ℕ, r.Prime → 2 < r → r ≠ q → ∃ y : ℤ, (q:ℤ) ∣ (r:ℤ)-y ∧ Odd y ∧
      -(W r : ℤ)+1 ≤ y ∧ y ≤ (W r : ℤ)-3)
    (n : ℕ) (hn : 0 < n) (hqn : ¬q ∣ n) :
    ((∃ k : ℕ, n = 2^k) ∧ W n = n) ∨
    ∃ y : ℤ, (q:ℤ) ∣ (n:ℤ)-y ∧ (2:ℤ) ∣ (n:ℤ)-y ∧ -(W n : ℤ)+1 ≤ y ∧ y ≤ (W n : ℤ)-3 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => exact Or.inl ⟨⟨0,rfl⟩, w1⟩
  | prime r hr =>
    by_cases he : r = 2
    · subst r; exact Or.inl ⟨⟨1, by simp⟩, w2⟩
    have h2 := hr.two_le
    obtain ⟨y, hd, ho, hl, hu⟩ := wr r hr (by omega) (by rintro rfl; exact hqn (dvd_refl _))
    rw [Int.odd_iff] at ho
    have := hr.eq_two_or_odd
    exact Or.inr ⟨y, hd, by omega, hl, hu⟩
  | mul a b ia ib =>
    have ha := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn.ne')
    have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    specialize ia ha (fun h => hqn (dvd_mul_of_dvd_left h _))
    specialize ib hb (fun h => hqn (dvd_mul_of_dvd_right h _))
    rw [wm a b ha hb]
    rcases ia with ⟨⟨k,hk⟩,hwa⟩ | ⟨x,hx,hx2,lx,ux⟩ <;>
      rcases ib with ⟨⟨j,hj⟩,hwb⟩ | ⟨y,hy,hy2,ly,uy⟩
    · exact Or.inl ⟨⟨k+j,by rw [hk,hj,pow_add]⟩, by rw [hwa,hwb]⟩
    · right
      rw [hwa]
      refine ⟨a*y, ?_, ?_, ?_, ?_⟩
      · rw [Nat.cast_mul, ← mul_sub]; exact dvd_mul_of_dvd_right hy _
      · rw [Nat.cast_mul, ← mul_sub]; exact dvd_mul_of_dvd_right hy2 _
      · push_cast; nlinarith only [show (1:ℤ) ≤ a by omega, ly]
      · push_cast; nlinarith only [show (1:ℤ) ≤ a by omega, uy]
    · right
      rw [hwb]
      refine ⟨x*b, ?_, ?_, ?_, ?_⟩
      · rw [Nat.cast_mul, ← sub_mul]; exact dvd_mul_of_dvd_left hx _
      · rw [Nat.cast_mul, ← sub_mul]; exact dvd_mul_of_dvd_left hx2 _
      · push_cast; nlinarith only [show (1:ℤ) ≤ b by omega, lx]
      · push_cast; nlinarith only [show (1:ℤ) ≤ b by omega, ux]
    · right
      have aux (d : ℤ) (dx : d ∣ (a:ℤ)-x) (dy : d ∣ (b:ℤ)-y) : d ∣ ((a*b:ℕ):ℤ)-x*y := by
        rw [Nat.cast_mul, show (a:ℤ)*b-x*y=((a:ℤ)-x)*b+x*((b:ℤ)-y) by ring]
        exact dvd_add (dvd_mul_of_dvd_left dx _) (dvd_mul_of_dvd_right dy _)
      have xabs : |x| ≤ (W a : ℤ)-1 := abs_le.mpr ⟨by omega, by omega⟩
      have yabs : |y| ≤ (W b : ℤ)-1 := abs_le.mpr ⟨by omega, by omega⟩
      have hxy := mul_le_mul xabs yabs (abs_nonneg y) ((abs_nonneg x).trans xabs)
      rw [← abs_mul] at hxy
      have := abs_le.mp hxy
      refine ⟨x*y, aux q hx hy, aux 2 hx2 hy2, ?_, ?_⟩ <;> push_cast <;>
        nlinarith only [this.1, this.2, show (2:ℤ) ≤ W a by omega, show (2:ℤ) ≤ W b by omega]

private lemma weight_pow {W : ℕ → ℕ} (w1 : W 1 = 1)
    (wm : ∀ m n : ℕ, 0 < m → 0 < n → W (m*n) = W m * W n)
    (p : ℕ) (hp : 0 < p) (a : ℕ) : W (p^a) = (W p)^a := by
  induction a with
  | zero => simpa using w1
  | succ a ih => rw [pow_succ, wm _ _ (pow_pos hp _) hp, ih, pow_succ]

private lemma weight_sigma {W : ℕ → ℕ}
    (wm : ∀ m n : ℕ, 0 < m → 0 < n → W (m*n) = W m * W n)
    {t : ℕ} (hs : Squarefree t)
    (hw : ∀ r : ℕ, r.Prime → r ∣ t → W r ≤ W (r+1)) : W t ≤ W (sigma 1 t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t = 1
    · simp [ht]
    obtain ⟨r,hr,s,hfac⟩ := Nat.exists_prime_and_dvd ht
    have hr0 := hr.pos
    have hs0 : 0 < s := Nat.pos_of_ne_zero (by intro e; apply hs.ne_zero; simp [hfac,e])
    have hlt : s < t := hfac.symm ▸ (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hs0 : s < r*s)
    have hsf : Squarefree (r*s) := hfac ▸ hs
    have hs' := ih s hlt hsf.of_mul_right (fun k hk hd => hw k hk (hd.trans (by rw [hfac]; exact dvd_mul_left _ _)))
    have hw' := hw r hr ⟨s,hfac⟩
    rw [hfac, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsf),
      prime_sigma hr, wm _ _ hr0 hs0, wm _ _ (by omega) (sigma_pos_iff.mpr hs0)]
    exact Nat.mul_le_mul hw' hs'

/-- Every step r ↦ r+1 can only increase the weight. Since q has weight
one, the entire residue of C is controlled by the power of two alone. -/
private lemma tail_window {q a b t C : ℕ} (hq : q.Prime) (ha : 2 ≤ a)
    (hqA : 2^a < q) (hmin : 2*q ≤ t.minFac+1) (hs : Squarefree t)
    (hC : 2^a < C) (hcq : C % q = 2^a-2) (h : C*sigma 1 t = 2^a*q^b*t) :
    q+3 ≤ 2*2^a ∧ Odd C := by
  have hA : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  obtain ⟨W,w1,w2,wq,wp,wm,wr,wl⟩ := tail_weight q hq (by omega)
  have ht : 0 < t := Nat.pos_of_ne_zero hs.ne_zero
  have hc : 0 < C := by omega
  have hq0 := hq.pos
  have hw (r : ℕ) (hr : r.Prime) (hd : r ∣ t) : W r ≤ W (r+1) := by
    have hsmall := Nat.minFac_le_of_dvd hr.two_le hd
    have hr2 : 2 < r := by omega
    have hrq : r ≠ q := by omega
    have hro := hr.eq_two_or_odd
    have htwo : 2 ∣ r+1 := by omega
    have hw2 : 2 ≤ W (r+1) := by
      obtain ⟨s,he⟩ := htwo
      have hs0 : 0 < s := by omega
      rw [he, wm _ _ (by decide) hs0, w2]
      have := wp s hs0
      omega
    by_cases hdq : q ∣ r+1
    · apply wl r hr hr2 hrq (-1) _ (by rw [Int.odd_iff]; decide) _ (by omega) (by omega)
      rw [sub_neg_eq_add]
      exact_mod_cast hdq
    rcases weight_residue w1 w2 wm wr (r+1) (by omega) hdq with ⟨⟨k,hk⟩,_⟩ | ⟨y,hy,hy2,hl,hu⟩
    · have hrsg : r+1 ∣ sigma 1 t := by
        obtain ⟨s,he⟩ := hd
        have hsf : Squarefree (r*s) := he ▸ hs
        rw [he,isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsf),prime_sigma hr]
        exact dvd_mul_right _ _
      have hdiv : 2^k ∣ 2^a*(q^b*t) := by rw [← mul_assoc, ← h, ← hk]; exact dvd_mul_of_dvd_right hrsg _
      have ht2 : Nat.Coprime 2 t := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
        have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h2
        omega
      have hcop := (((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_right b).mul_right ht2
      have := Nat.le_of_dvd (show 0 < 2^a by positivity) ((hcop.pow_left k).dvd_of_dvd_mul_right hdiv)
      omega
    · apply wl r hr hr2 hrq (y-1) _ _ _ _ _
      · push_cast at hy; convert hy using 1; ring
      · rw [Int.odd_iff]; omega
      · have he : 2 ∣ W (r+1) := by
          obtain ⟨s,he⟩ := htwo
          rw [he,wm _ _ (by decide) (by omega),w2]
          exact dvd_mul_right _ _
        omega
      · omega
  have hweight : W C ≤ 2^a := by
    have hx := congrArg W h
    rw [wm _ _ hc (sigma_pos_iff.mpr ht), wm _ _ (by positivity) ht,
        wm _ _ (by positivity) (by positivity), weight_pow w1 wm 2 (by decide),
        weight_pow w1 wm q hq0, wq, w2, one_pow, mul_one] at hx
    apply Nat.le_of_mul_le_mul_right _ (wp t ht)
    exact (Nat.mul_le_mul_left _ (weight_sigma wm hs hw)).trans_eq hx
  have hnd : ¬q ∣ C := by rw [Nat.dvd_iff_mod_eq_zero,hcq];omega
  obtain ⟨y,hy,hpar,hlo,hhi⟩ := (weight_residue w1 w2 wm wr C hc hnd).resolve_left (by rintro ⟨_,e⟩; omega)
  have hmod : (q:ℤ) ∣ (↑(2^a:ℕ):ℤ) - 2 - y := by
    have hd : (q:ℤ) ∣ (C:ℤ) - (↑(2^a:ℕ)-2) := by
      have hz : 2^a-2 ≡ C [MOD q] := by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt (by omega : 2^a-2 < q),hcq]
      have := Nat.modEq_iff_dvd.mp hz
      rwa [Nat.cast_sub (by omega : 2 ≤ 2^a),Nat.cast_ofNat] at this
    have hz := dvd_sub hy hd
    rw [show (C:ℤ)-y-((C:ℤ)-(↑(2^a:ℕ)-2)) = (↑(2^a:ℕ):ℤ)-2-y by ring] at hz
    exact hz
  have hval : (↑(2^a:ℕ):ℤ)-2-y = q := by
    obtain ⟨k,hk⟩ := hmod
    have hk1 : 1 ≤ k := by
      by_contra! hne
      have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ q by omega) (show k ≤ 0 by omega)
      omega
    have hk2 : k < 2 := by
      by_contra! hne
      have := mul_le_mul_of_nonneg_left hne (show (0:ℤ) ≤ q by omega)
      omega
    rwa [show k = 1 by omega, mul_one] at hk
  have hqodd := hq.eq_two_or_odd
  have ha2 : 2 ∣ 2^a := dvd_pow_self _ (by omega)
  rw [Nat.odd_iff]
  omega

private lemma three_tail {q a b t C : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (ht : 1 < t) (hs : Squarefree t)
    (hpt : Nat.Coprime 2 t) (hqt : q.Coprime t) (hc : 0 < C)
    (he : C + (2^a+1)*(q^b+1) = sigma 1 (2^a)*sigma 1 (q^b))
    (h : C*sigma 1 t = 2^a*q^b*t) (hbig : 2^a < q) (hmin : 2*q ≤ t.minFac+1)
    (ho : Odd C) : q%3 = 1 ∧ Even a ∧ b%6 = 4 ∧ (∀ r ∈ t.primeFactors, r%3 = 1) := by
  have h4 : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h3q : ¬ 3 ∣ q := by rw [hq.dvd_iff_eq (by decide)]; omega
  have h3t : ¬ 3 ∣ t := by
    intro hd
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
    omega
  have h3n : ¬ 3 ∣ C*sigma 1 t := by
    rw [h]
    exact Nat.prime_three.not_dvd_mul (Nat.prime_three.not_dvd_mul
      (fun d => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d))
      (fun d => h3q (Nat.prime_three.dvd_of_dvd_pow d))) h3t
  have h3C : (C : ZMod 3) ≠ 0 := fun hz =>
    h3n (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp hz) _)
  have hr3 : ∀ r ∈ t.primeFactors, r%3 = 1 := by
    intro r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    have hn : ¬ 3 ∣ r := fun d => h3t (d.trans rd)
    have hn' : ¬ 3 ∣ r+1 := by
      intro d
      apply h3n
      apply dvd_mul_of_dvd_right
      obtain ⟨s,rfl⟩ := rd
      rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hs),
        prime_sigma rp]
      exact dvd_mul_of_dvd_left d _
    omega
  have geom {p : ℕ} (hp : p.Prime) (j m : ℕ) :
      ((p : ZMod m)-1)*(sigma 1 (p^j) : ZMod m) = (p : ZMod m)^j*p-1 := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    simp only [Nat.cast_pow, mul_geom_sum, pow_succ]
  have core (m : ℕ) : (C : ZMod m) + (2^a+1)*((q : ZMod m)^b+1) =
      (2*2^a-1)*(sigma 1 (q^b) : ZMod m) := by
    have h2 := geom Nat.prime_two a m
    norm_num at h2
    have e := congrArg (Nat.cast : ℕ → ZMod m) he
    push_cast at e
    rw [e,h2]
    ring
  have sum_one (m : ℕ) (hq1 : (q : ZMod m) = 1) :
      (sigma 1 (q^b) : ZMod m) = b+1 := by
    rw [sigma_one_apply_prime_pow hq]
    simp [hq1]
  have e3 := core 3
  rw [show (2 : ZMod 3) = -1 by decide] at e3
  have hea : Even a := by
    by_contra hn
    rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at e3
    exact h3C (by simpa using e3)
  rw [hea.neg_one_pow] at e3
  have hq3 : q%3 = 1 := by
    by_contra hn
    have hneg : (q : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod, show q%3 = 2 by omega]
      decide
    have g := geom hq b 3
    rw [hneg,show (-1-1 : ZMod 3) = 1 by decide] at g
    rw [hneg] at e3
    apply h3C
    linear_combination e3 - 2*g
  have hqC : ¬ q ∣ C := by
    intro hd
    have g := geom hq b q
    have e := core q
    have hz : (q : ZMod q) = 0 := by simp
    rw [hz,zero_pow (by omega : b ≠ 0)] at g e
    rw [(ZMod.natCast_eq_zero_iff C q).mpr hd] at e
    have hmod : ((2^a : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) := by
      push_cast
      linear_combination -e + (2*2^a-1)*g
    have heq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hmod
    rw [Nat.mod_eq_of_lt hbig,Nat.mod_eq_of_lt hq2] at heq
    omega
  have hCt : C ∣ t := by
    have hcop := (ho.coprime_two_right.pow_right a).mul_right
      ((hq.coprime_iff_not_dvd.mpr hqC).symm.pow_right b)
    exact hcop.dvd_of_dvd_mul_left (h ▸ dvd_mul_right C (sigma 1 t))
  have hC1 : (C : ZMod 3) = 1 := by
    rw [Nat.prod_primeFactors_pow_factorization hc.ne', Nat.cast_prod]
    apply prod_eq_one
    intro r hr
    rw [Nat.cast_pow, ← ZMod.natCast_mod, hr3 r (Nat.primeFactors_mono hCt hs.ne_zero hr),
      Nat.cast_one, one_pow]
  have hb3 : b%3 = 1 := by
    have hq1 : (q : ZMod 3) = 1 := by rw [← ZMod.natCast_mod,hq3,Nat.cast_one]
    rw [hC1,hq1,one_pow,sum_one 3 hq1,show (-1*1-1 : ZMod 3) = 1 by decide,
      show ((1+1)*(1+1) : ZMod 3) = 1 by decide] at e3
    have hb1 : (b : ZMod 3) = 1 := by linear_combination -e3
    exact (ZMod.natCast_eq_natCast_iff' b 1 3).mp (by simpa using hb1)
  have hb2 : Even b := by
    have hq1 := (hq.odd_of_ne_two hq2.ne').natCast_zmod_two
    have e := core 2
    rw [ho.natCast_zmod_two,hq1,one_pow,sum_one 2 hq1,show (2 : ZMod 2) = 0 by decide,
      zero_pow (by omega : a ≠ 0),show (1+1 : ZMod 2) = 0 by decide,
      show (0*0-1 : ZMod 2) = 1 by decide] at e
    apply ZMod.natCast_eq_zero_iff_even.mp
    linear_combination -e
  exact ⟨hq3,hea,by rw [Nat.even_iff] at hb2; omega,hr3⟩

private lemma min_shape {q t : ℕ} (hq3 : q%3 = 1) (ht : 1 < t)
    (hmin : 2*q ∣ t.minFac+1) (hr3 : ∀ r ∈ t.primeFactors, r%3 = 1) :
    t.minFac+1 = 2*q ∨ 8*q ≤ t.minFac+1 := by
  have hmod := hr3 _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ht.ne',Nat.minFac_dvd t,by omega⟩)
  obtain ⟨k,hk⟩ := hmin
  have h3 : k%3 = 1 := by
    have hx : (t.minFac+1)%3 = (2*q*k)%3 := congrArg (·%3) hk
    rw [Nat.mul_mod (2*q) k, Nat.mul_mod 2 q, hq3] at hx
    change (t.minFac+1)%3 = (2*(k%3))%3 at hx
    omega
  rcases (show k = 1 ∨ 4 ≤ k by omega) with he|he
  · exact Or.inl (by rw [hk,he,mul_one])
  · right
    rw [hk]
    exact le_trans (by ring_nf; omega : 8*q ≤ 2*q*4) (Nat.mul_le_mul_left _ he)


/-- The least factor bounds the increase when every factor is incremented. -/
private lemma cross_product (m : ℕ) (S : Finset ℕ) (hs : ∀ r ∈ S, m+1 ≤ r) :
    (m+1)*(∏ r ∈ S, (r+1)) ≤ (m+2^S.card)*(∏ r ∈ S, r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h := ih fun r hr => hs r (mem_insert_of_mem hr)
    have step : (p+1)*(m+2^S.card) ≤ (m+2^(S.card+1))*p := by
      rw [pow_succ]
      have lower := Nat.mul_le_mul_right (2^S.card) (hs p (mem_insert_self _ _))
      have upper := Nat.le_mul_of_pos_right m (show 0 < 2^S.card by positivity)
      linarith only [lower,upper]
    rw [prod_insert hp,prod_insert hp,card_insert_of_notMem hp,
      mul_left_comm (m+1),← mul_assoc (m+2^(S.card+1))]
    exact (Nat.mul_le_mul_left (p+1) h).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ step)

/-- Carrying the denominator in the bound absorbs the newly selected factor
when the crossing problem is passed to the remaining set. -/
private lemma cross_weighted (D R n : ℕ) (S : Finset ℕ) (hd : 0 < D) (hr : 0 < R)
    (hs : ∀ r ∈ S, 1 < r) (hk : S.card ≤ n)
    (h : R*(∏ r ∈ S, r) ≤ D*(∏ r ∈ S, (r+1))) :
    ∃ P ⊆ S, R*(∏ r ∈ P, r) ≤ D*(∏ r ∈ P, (r+1)) ∧
      D*(∏ r ∈ P, (r+1)) ≤ (2^(n+1)*D)^(2^n) := by
  induction n generalizing D R S with
  | zero =>
    have : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    exact ⟨∅,Subset.rfl,h,by simp; omega⟩
  | succ n ih =>
    by_cases done : R ≤ D
    · refine ⟨∅,empty_subset _,by simpa using done,?_⟩
      rw [prod_empty,mul_one]
      refine (Nat.le_mul_of_pos_left D (show 0 < 2^(n+1+1) by positivity)).trans ?_
      simpa using Nat.pow_le_pow_right (show 0 < 2^(n+1+1)*D by positivity)
        (show 1 ≤ 2^(n+1) from Nat.one_le_pow _ _ (by decide))
    have ne : S.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      rintro rfl
      exact done (by simpa using h)
    let p := S.min' ne
    have hp : p ∈ S := S.min'_mem ne
    have pos : 0 < p := lt_trans Nat.zero_lt_one (hs p hp)
    have small : p+1 ≤ 2^(n+1)*D := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' pos
      have prod : (m+1)*(∏ r ∈ S, (r+1)) ≤ (m+2^(n+1))*(∏ r ∈ S, r) :=
        (cross_product m S (fun r hr => hm ▸ S.min'_le r hr)).trans
          (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hk) _))
      have bound : (m+1)*(D+1) ≤ D*(m+2^(n+1)) := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ r ∈ S, r from
          prod_pos fun r hr => lt_trans Nat.zero_lt_one (hs r hr))
        calc (m+1)*(D+1)*(∏ r ∈ S, r) ≤ (m+1)*(R*(∏ r ∈ S, r)) := by
               rw [mul_assoc]
               exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
             _ ≤ (m+1)*(D*(∏ r ∈ S, (r+1))) := Nat.mul_le_mul_left _ h
             _ = D*((m+1)*(∏ r ∈ S, (r+1))) := mul_left_comm _ _ _
             _ ≤ D*((m+2^(n+1))*(∏ r ∈ S, r)) := Nat.mul_le_mul_left D prod
             _ = _ := (mul_assoc _ _ _).symm
      rw [hm]
      linarith only [bound,hd]
    have tail : R*p*(∏ r ∈ S.erase p, r) ≤ D*(p+1)*(∏ r ∈ S.erase p, (r+1)) := by
      rw [← S.prod_erase_mul (fun r => r) hp,← S.prod_erase_mul (fun r => r+1) hp] at h
      simpa only [mul_assoc,mul_comm,mul_left_comm] using h
    obtain ⟨P,hP,hit,cap⟩ := ih (D*(p+1)) (R*p) (S.erase p) (by positivity) (by positivity)
      (fun r hr => hs r (mem_erase.mp hr).2) (by have := card_erase_add_one hp; omega) tail
    have fresh : p ∉ P := fun hmem => notMem_erase p S (hP hmem)
    refine ⟨insert p P,insert_subset hp (hP.trans (erase_subset p S)),?_,?_⟩
    · rw [prod_insert fresh,prod_insert fresh,← mul_assoc,← mul_assoc D]
      exact hit
    · rw [prod_insert fresh,← mul_assoc]
      have step : 2^(n+1)*(D*(p+1)) ≤ (2^(n+1+1)*D)^2 := by
        have grow := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show n+1 ≤ n+1+1 by omega))
        rw [← mul_assoc,sq]
        exact Nat.mul_le_mul grow (small.trans grow)
      exact cap.trans ((Nat.pow_le_pow_left step (2^n)).trans_eq (by
        rw [← pow_mul,← pow_succ']))

private lemma cross_bound (D R n : ℕ) (S : Finset ℕ) (hd : 0 < D) (hr : 0 < R)
    (hs : ∀ r ∈ S, 1 < r) (hk : S.card ≤ n)
    (h : R*(∏ r ∈ S, r) ≤ D*(∏ r ∈ S, (r+1))) :
    ∃ P ⊆ S, R*(∏ r ∈ P, r) ≤ D*(∏ r ∈ P, (r+1)) ∧
      (∏ r ∈ P, (r+1)) ≤ (2^(n+1)*D)^(2^n) := by
  obtain ⟨P,hP,hit,cap⟩ := cross_weighted D R n S hd hr hs hk h
  exact ⟨P,hP,hit,(Nat.le_mul_of_pos_left _ hd).trans cap⟩

private lemma prefix_ratio (C N : ℕ) (S P : Finset ℕ) (hc : 0 < C) (hp : P ⊆ S)
    (h : C*(∏ r ∈ S, (r+1)) = N*(∏ r ∈ S, r)) :
    C*(∏ r ∈ P, (r+1)) ≤ N*(∏ r ∈ P, r) ∧
    (N*(∏ r ∈ P, r) ≤ C*(∏ r ∈ P, (r+1)) → P = S) := by
  by_cases he : P = S
  · subst P; exact ⟨h.le, fun _ => rfl⟩
  have hn : (S \ P).Nonempty := Finset.sdiff_nonempty.mpr (fun hs => he (Finset.Subset.antisymm hp hs))
  have hl : (∏ r ∈ S \ P, r) < (∏ r ∈ S \ P, (r+1)) := by
    by_cases h0 : 0 ∈ S \ P
    · rw [Finset.prod_eq_zero h0 rfl]; exact Finset.prod_pos (fun _ _ => Nat.succ_pos _)
    exact Finset.prod_lt_prod_of_nonempty (fun r hr => Nat.pos_of_ne_zero (by rintro rfl; contradiction))
      (fun _ _ => Nat.lt_succ_self _) hn
  have hh : C*(∏ r ∈ P, (r+1)) < N*(∏ r ∈ P, r) := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ r ∈ S \ P, r)
    calc
      _ < C*(∏ r ∈ P, (r+1))*(∏ r ∈ S \ P, (r+1)) := Nat.mul_lt_mul_of_pos_left hl
        (Nat.mul_pos hc (Finset.prod_pos fun _ _ => Nat.succ_pos _))
      _ = _ := by rw [mul_assoc, mul_comm (∏ r ∈ P, (r+1)), Finset.prod_sdiff hp, h,
        mul_assoc, mul_comm (∏ r ∈ P, r), Finset.prod_sdiff hp]
  exact ⟨hh.le, fun he' => (hh.not_ge he').elim⟩

/-- The limiting ratio has one more factor of two in its numerator
than any partial product can supply. Its first crossing bounds Q. -/
private lemma bounded_powers (a Q C D E L : ℕ) (S : Finset ℕ)
    (hq : 0 < Q) (hc : 0 < C) (hd : 0 < D) (hl : 0 < L)
    (hD : Odd D) (hL : Even L) (hs : ∀ r ∈ S, 1 < r) (hk : S.card ≤ a)
    (hy : ¬ 2^(a+1) ∣ (∏ r ∈ S, (r+1))) (hg : D*Q = C*L+E)
    (h : C*(∏ r ∈ S, (r+1)) = 2^a*Q*(∏ r ∈ S, r)) :
    Q ≤ E*(2^(a+1)*D)^(2^a) ∧ (∏ r ∈ S, r) ≤ (2^(a+1)*C)^(2^a) := by
  have hn : 0 < 2^a*Q := by positivity
  constructor
  · have hlim : 2^a*L*(∏ r ∈ S, r) ≤ D*(∏ r ∈ S, (r+1)) := by
      apply Nat.le_of_mul_le_mul_right _ hq
      calc
        _ = (C*(∏ r ∈ S, (r+1)))*L := by rw [h]; ring
        _ = C*L*(∏ r ∈ S, (r+1)) := by ring
        _ ≤ D*Q*(∏ r ∈ S, (r+1)) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    obtain ⟨P,hp,hcross,hbound⟩ := cross_bound D (2^a*L) a S hd (by positivity) hs hk hlim
    let X := ∏ r ∈ P, (r+1)
    let Y := ∏ r ∈ P, r
    have hne : 2^a*L*Y ≠ D*X := by
      intro he
      have hv : 2^(a+1) ∣ D*X := by
        rw [← he, pow_succ]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl _) (even_iff_two_dvd.mp hL)) _
      have hdx := ((Nat.coprime_two_left.mpr hD).pow_left _).dvd_of_dvd_mul_left hv
      exact hy (hdx.trans (Finset.prod_dvd_prod_of_subset P S (fun r => r+1) hp))
    have hstep : 2^a*L*Y+1 ≤ D*X := lt_of_le_of_ne hcross hne
    have hpre : C*X ≤ 2^a*Q*Y := (prefix_ratio _ _ _ _ hc hp h).1
    apply le_trans _ (Nat.mul_le_mul_left E hbound)
    apply Nat.le_of_add_le_add_left (a := 2^a*L*Y*Q)
    calc
      _ = (2^a*L*Y+1)*Q := by ring
      _ ≤ D*X*Q := Nat.mul_le_mul_right _ hstep
      _ = D*Q*X := by ring
      _ = C*X*L+E*X := by rw [hg]; ring
      _ ≤ (2^a*Q*Y)*L+E*X := Nat.add_le_add_right (Nat.mul_le_mul_right _ hpre) _
      _ = _ := by unfold X; ring
  · obtain ⟨P,hp,he,hbound⟩ := cross_bound C (2^a*Q) a S hc hn hs hk h.ge
    have hps := (prefix_ratio _ _ _ _ hc hp h).2 he
    subst P
    exact (Finset.prod_le_prod' (fun r _ => Nat.le_succ r)).trans hbound

private lemma sqfree_products {t : ℕ} (hs : Squarefree t) :
    sigma 1 t = ∏ r ∈ t.primeFactors, (r+1) := by
  have e := Nat.prod_primeFactors_of_squarefree hs
  conv_lhs => rw [← e]
  rw [isMultiplicative_sigma.map_prod]
  · exact Finset.prod_congr rfl (fun r hr => prime_sigma (Nat.prime_of_mem_primeFactors hr))
  · intro r hr s hs' hn
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr) (Nat.prime_of_mem_primeFactors hs')).mpr hn

private lemma odd_budget {t : ℕ} (hs : Squarefree t) (ho : Odd t) :
    2^t.primeFactors.card ∣ sigma 1 t := by
  rw [sqfree_products hs, ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr => ?_
  have h := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.odd_iff] at h
  omega

private lemma odd_terminal {s : ℕ} (hs : Squarefree s) (ho : Odd s) (hd : s ∣ sigma 1 s) : s = 1 := by
  by_contra hn
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hn
  have hne : s.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hdp,hs.ne_zero⟩⟩
  have hle := Nat.le_of_dvd (sigma_pos_iff.mpr (Nat.pos_of_ne_zero hs.ne_zero))
    (((Nat.coprime_two_left.mpr ho).pow_left _).mul_dvd_of_dvd_of_dvd (odd_budget hs ho) hd)
  apply (not_lt_of_ge hle)
  rw [sqfree_products hs]
  calc
    _ < ∏ r ∈ s.primeFactors, (2*r) := Finset.prod_lt_prod_of_nonempty
      (fun _ _ => Nat.succ_pos _) (fun r hr => by have := (Nat.prime_of_mem_primeFactors hr).two_le; omega) hne
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.prod_primeFactors_of_squarefree hs]

private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm

/-- From a divisor x of the tail, the reduced numerator of C σ(x)/N
produces another divisor. Iteration from one recovers the entire tail. -/
private lemma tail_iteration {t C N a : ℕ} (hs : Squarefree t) (ho : Odd t)
    (hn : 0 < N) (h : C*sigma 1 t = N*t) (hk : t.primeFactors.card ≤ a) :
    (fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) N)^[a] 1 = t := by
  let f := fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) N
  have hft : f t = t := by
    unfold f
    rw [h, Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hn]
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 x ∣ C*sigma 1 (x*z) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul sy)]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := dx
    have hsf : Squarefree (x*s) := he ▸ hs
    have hd : C*sigma 1 x ∣ N*x := (strip_divides hn).mp (dvd_of_eq e)
    have xpos := Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero
    have hmul : N*x*s = C*sigma 1 x*sigma 1 s := by
      rw [he, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsf)] at h
      rw [mul_assoc, ← h, mul_assoc]
    have hdiv : s ∣ sigma 1 s := by
      have hcx := Nat.pos_of_ne_zero (show C*sigma 1 x ≠ 0 from left_ne_zero_of_mul
        (show C*sigma 1 x*sigma 1 s ≠ 0 by rw [← hmul]; exact mul_ne_zero (mul_ne_zero hn.ne' xpos.ne') hsf.of_mul_right.ne_zero))
      apply Nat.dvd_of_mul_dvd_mul_left hcx
      rw [← hmul]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    rw [he, odd_terminal hsf.of_mul_right (ho.of_dvd_nat (by rw [he];exact dvd_mul_left _ _)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n] 1 ∣ t ∧ f^[n] 1 ∣ f (f^[n] 1) ∧
      (f^[n] 1 = t ∨ n ≤ (f^[n] 1).primeFactors.card) := by
    induction n with
    | zero => exact ⟨one_dvd _, one_dvd _, Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n] 1
      have dt : f x ∣ t := (hmono x t dx (dvd_refl t)).trans (dvd_of_eq hft)
      rw [Function.iterate_succ_apply']
      refine ⟨dt,hmono x (f x) df dt,?_⟩
      rcases ih with he|he
      · exact Or.inl (by rw [he,hft])
      by_cases eq : f x = x
      · exact Or.inl (eq.trans (fixed x dx eq))
      right
      have sy := hs.squarefree_of_dvd dt
      have sx := hs.squarefree_of_dvd dx
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,df,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))

private lemma finite_search {q a b t C : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (ha : 2 ≤ a) (hs : Squarefree t) (ht : Odd t) (hc : 0 < C)
    (he : C + (2^a+1)*(q^b+1) = sigma 1 (2^a)*sigma 1 (q^b))
    (h : C*sigma 1 t = 2^a*q^b*t) :
    let D := (2^a-2)*q+2^a+1
    let E := (q+1)*2^a+q-2
    q^b ≤ E*(2^(a+1)*D)^(2^a) ∧
    t = (fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) (2^a*q^b))^[a] 1 ∧
    t ≤ (2^(a+1)*C)^(2^a) := by
  let D := (2^a-2)*q+2^a+1
  let E := (q+1)*2^a+q-2
  have h4 : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h2 : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
  have hqo := hq.odd_of_ne_two (by omega)
  have hdiv : ¬2^(a+1) ∣ sigma 1 t := by
    intro d
    have hd := dvd_mul_of_dvd_right d C
    rw [h,pow_succ,mul_assoc] at hd
    exact ((show Odd (q^b) from hqo.pow).mul ht).not_two_dvd_nat ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hd)
  have hk : t.primeFactors.card ≤ a := by
    by_contra! hn
    exact hdiv ((pow_dvd_pow 2 hn).trans (odd_budget hs ht))
  have hodd : Odd D := by
    rw [Nat.odd_iff]
    unfold D
    rw [Nat.add_mod, Nat.add_mod ((2^a-2)*q), Nat.mul_mod, show (2^a-2)%2=0 by omega,show (2^a)%2=0 by omega]
    simp
  have hgeom : D*q^b = C*(q-1)+E := by
    have e2 : (sigma 1 (2^a) : ℤ) = 2 * ↑((2:ℕ)^a) - 1 := by
      simpa [pow_succ,mul_comm] using geometric_sigma_int Nat.prime_two a
    have eq : ((q:ℤ)-1)*(sigma 1 (q^b) : ℤ) = q * ↑(q^b:ℕ) - 1 := by
      simpa [pow_succ,mul_comm] using geometric_sigma_int hq b
    have es := congrArg (Nat.cast : ℕ → ℤ) he
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,e2] at es
    apply Int.ofNat_inj.mp
    unfold D E
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub (show 2 ≤ 2^a by omega),
      Nat.cast_sub (show 2 ≤ (q+1)*2^a+q by omega),Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_ofNat]
    linear_combination -((q:ℤ)-1)*es - (2*↑((2:ℕ)^a)-1)*eq
  have hv : C*(∏ r ∈ t.primeFactors, (r+1)) = 2^a*q^b*(∏ r ∈ t.primeFactors, r) := by
    rw [Nat.prod_primeFactors_of_squarefree hs, ← sqfree_products hs,h]
  have hq0 := hq.pos
  obtain ⟨hQ, hT⟩ := bounded_powers a (q^b) C D E (q-1) t.primeFactors
    (by positivity) hc (by unfold D; omega) (by omega) hodd (by rw [Nat.even_iff]; rw [Nat.odd_iff] at hqo;omega)
    (fun r hr => (Nat.prime_of_mem_primeFactors hr).one_lt) hk (by rw [← sqfree_products hs];exact hdiv) hgeom hv
  rw [Nat.prod_primeFactors_of_squarefree hs] at hT
  exact ⟨hQ, (tail_iteration hs ht (by positivity) h hk).symm, hT⟩

/-- The smallest tail prime is 2q−1. -/
def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a → Even a → ∀ q : ℕ, q.Prime → q%3 = 1 → 2^a < q → q+3 ≤ 2*2^a →
    let D := (2^a-2)*q+2^a+1
    let E := (q+1)*2^a+q-2
    ∀ b : ℕ, b%6 = 4 → q^b ≤ E*(2^(a+1)*D)^(2^a) →
      let N := 2^a*q^b
      let C := sigma 1 (2^a)*sigma 1 (q^b) - (2^a+1)*(q^b+1)
      let t := (fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) N)^[a] 1
      1 < t → t ≤ (2^(a+1)*C)^(2^a) → Squarefree t → (2*q).Coprime t →
      (∀ r ∈ t.primeFactors, r%3 = 1) → t.minFac+1 = 2*q → C*sigma 1 t ≠ N*t

/-- Without 2q−1 the smallest tail prime is at least 8q−1. -/
def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → Even a → ∀ q : ℕ, q.Prime → q%3 = 1 → 2^a < q → q+3 ≤ 2*2^a →
    let D := (2^a-2)*q+2^a+1
    let E := (q+1)*2^a+q-2
    ∀ b : ℕ, b%6 = 4 → q^b ≤ E*(2^(a+1)*D)^(2^a) →
      let N := 2^a*q^b
      let C := sigma 1 (2^a)*sigma 1 (q^b) - (2^a+1)*(q^b+1)
      let t := (fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) N)^[a] 1
      1 < t → t ≤ (2^(a+1)*C)^(2^a) → Squarefree t → (2*q).Coprime t →
      (∀ r ∈ t.primeFactors, r%3 = 1) → 8*q ≤ t.minFac+1 → C*sigma 1 t ≠ N*t

theorem main : H1 → H2 → OMA.R_oeis_a064591_R1_H2_R1.H2 := by
  intro h1 h2 p q m hp hq hlt hm n hev hs hex he
  obtain ⟨a,b,t,C,ha,hb,ht,hsf,hpt,hqt,hevn,hc,hcore,h⟩ := tail_factor hp hq hlt hm hev hs hex he
  obtain rfl := odd_pair hp hq hlt ha hb ht hsf hpt hqt hevn hc hcore h
  obtain ⟨hbig,hC,hcq,hlo⟩ := even_gap hq hlt ha hb ht hsf hc hcore h
  have hA : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hqC : ¬q ∣ C := by rw [Nat.dvd_iff_mod_eq_zero,hcq];omega
  have hd := least_tail hq hlt hA (show Odd (q^b) from (hq.odd_of_ne_two (by omega)).pow)
    (dvd_pow_self q (by omega : b ≠ 0)) hqC ht hsf hpt hlo h (by
      intro z hz hn
      obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hz
      by_cases hk : k = 0
      · simp [hk]
      exact (hn (dvd_pow_self _ hk)).elim)
  have hmin := Nat.le_of_dvd (Nat.succ_pos _) hd
  obtain ⟨hw,ho⟩ := tail_window hq ha hbig hmin hsf hC hcq h
  obtain ⟨hq3,ha2,hb6,hr3⟩ := three_tail hq hlt ha hb ht hsf hpt hqt hc hcore h hbig hmin ho
  obtain ⟨hQ,hiter,hT⟩ := finite_search hq hlt ha hsf (Nat.coprime_two_left.mp hpt) hc hcore h
  have e : sigma 1 (2^a)*sigma 1 (q^b) - (2^a+1)*(q^b+1) = C := by omega
  rcases min_shape hq3 ht hd hr3 with hsmall|hlarge
  · have step := h1 a ha ha2 q hq hq3 hbig hw b hb6 hQ
    dsimp only at step
    rw [e, ← hiter] at step
    exact step ht hT hsf (hpt.mul_left hqt) hr3 hsmall h
  · have step := h2 a ha ha2 q hq hq3 hbig hw b hb6 hQ
    dsimp only at step
    rw [e, ← hiter] at step
    exact step ht hT hsf (hpt.mul_left hqt) hr3 hlarge h

end OMA.R_oeis_a064591_R1_H2_R1_H2_R1

