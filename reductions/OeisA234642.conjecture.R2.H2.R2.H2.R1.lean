import OMAReductions.R_OeisA234642_conjecture_R2_H2_R2

-- Reduction OeisA234642.conjecture.R2.H2.R2.H2.R1 of step OeisA234642.conjecture.R2.H2.R2.H2
-- Credit: @vovakirdan
/-!
## A second partition of twice a prime

The given partition is 3 + (2t-3). For t up to 1722419 inclusive,
the kernel checks all possible midpoints using factorial gcd tests
and four small prime pools. The last pool has 43 elements.

Above the cutoff we restrict to r congruent to t modulo six and
sieve each endpoint to its own cube root. No possible second
partition is lost. Each surviving endpoint is prime or semiprime.
The sum of the two first Liouville moments equals twice the excess
of double composites over double primes. A negative total therefore
forces the desired partition without estimating a product of signs.
The separate first-moment bounds remain open.
-/
namespace OMA.R_OeisA234642_conjecture_R2_H2_R2_H2_R1

/-- The candidate list need not contain all primes. Every relevant
midpoint must have at least one successful candidate. For numbers up
to B squared coprimality with B factorial certifies primality. -/
private theorem window (B lo k stride z : ℕ) (ps : List ℕ)
    (pr : ∀ p ∈ ps, 5 ≤ p ∧ Nat.Prime p) :
    let M := B.factorial
    let pass (i : ℕ) :=
      let t := stride*i+z
      (Nat.gcd (t * (2*t-3)) M != 1) ||
      ps.any (fun r => decide (r < t) && (Nat.gcd (2*t-r) M == 1))
    let check : ℕ → ℕ → Bool := Nat.rec pass
      (fun j f t => f t && f (t + 2^j))
    (10 ≤ B ∧ B < stride*lo+z ∧ 2*(stride*(lo+2^k)+z) ≤ B^2 ∧ check k lo = true) →
    ∀ j : ℕ, lo ≤ j → j < lo + 2^k →
      let t := stride*j+z
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime := by
  intro M pass check cert j tl th t tp qp
  obtain ⟨hb,floor,bound,ok⟩ := cert
  have covers (i a : ℕ) (h : check i a = true) (l : a ≤ j) (u : j < a+2^i) :
      pass j = true := by
    induction i generalizing a with
    | zero =>
      have : j = a := by rw [pow_zero] at u; omega
      subst j
      exact h
    | succ i ih =>
      change (check i a && check i (a+2^i)) = true at h
      rw [pow_succ] at u
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
      by_cases hlt : j < a+2^i
      · exact ih a left l hlt
      exact ih (a+2^i) right (by omega) (by omega)
  have low : B < t := floor.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left stride tl) z)
  have high : 2*t ≤ B^2 :=
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left stride th.le) z)).trans bound
  have both : Nat.gcd (t*(2*t-3)) M = 1 :=
    ((tp.coprime_factorial_of_lt (by omega : B < t)).mul_left
      (qp.coprime_factorial_of_lt (by omega : B < 2*t-3))).gcd_eq_one
  have valid := covers k lo ok tl th
  change ((Nat.gcd (t * (2*t-3)) M != 1) ||
      ps.any (fun r => decide (r < t) && (Nat.gcd (2*t-r) M == 1))) = true at valid
  rw [both] at valid
  simp only [bne_self_eq_false,Bool.false_or] at valid
  obtain ⟨r,mem,h⟩ := List.any_eq_true.mp valid
  obtain ⟨lt,hit⟩ := Bool.and_eq_true_iff.mp h
  have hrt := of_decide_eq_true lt
  obtain ⟨lr,rp⟩ := pr r mem
  refine ⟨r,lr,hrt,rp,?_⟩
  have cop : Nat.Coprime (2*t-r) B.factorial := eq_of_beq hit
  have big := (Nat.coprime_factorial_iff (by omega : 2*t-r ≠ 1)).mp cop
  by_contra no
  have le := Nat.minFac_sq_le_self (by omega : 0 < 2*t-r) no
  exact big.not_ge ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (le.trans (by omega)))

private lemma small_pool {q : ℕ} {L : List ℕ} (a : 5 ≤ q ∧ Nat.Prime q)
    (b : ∀ p ∈ L, 5 ≤ p ∧ Nat.Prime p) : ∀ p ∈ q::L, 5 ≤ p ∧ Nat.Prime p := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|e
  · exact a
  exact b x e

private lemma pool0 : ∀ p ∈ [5, 7, 11, 19], 5 ≤ p ∧ Nat.Prime p :=
    (small_pool (q := 5) (by norm_num)
      (small_pool (q := 7) (by norm_num)
      (small_pool (q := 11) (by norm_num)
      (small_pool (q := 19) (by norm_num)
      (by simp)))))

private lemma pool1 : ∀ p ∈ [23, 7, 43, 41, 13, 29], 5 ≤ p ∧ Nat.Prime p :=
    (small_pool (q := 23) (by norm_num)
      (small_pool (q := 7) (by norm_num)
      (small_pool (q := 43) (by norm_num)
      (small_pool (q := 41) (by norm_num)
      (small_pool (q := 13) (by norm_num)
      (small_pool (q := 29) (by norm_num)
      (by simp)))))))

private lemma pool2 : ∀ p ∈ [113, 73, 31, 5, 263, 283, 43, 293], 5 ≤ p ∧ Nat.Prime p :=
    (small_pool (q := 113) (by norm_num)
      (small_pool (q := 73) (by norm_num)
      (small_pool (q := 31) (by norm_num)
      (small_pool (q := 5) (by norm_num)
      (small_pool (q := 263) (by norm_num)
      (small_pool (q := 283) (by norm_num)
      (small_pool (q := 43) (by norm_num)
      (small_pool (q := 293) (by norm_num)
      (by simp)))))))))

private lemma pool3 : ∀ p ∈ [773, 73, 1193, 283, 1123, 353, 983, 223, 883, 563, 523, 1433, 823, 113, 373, 653, 13, 953, 43, 1103, 193, 293, 643, 83, 463, 23, 1213, 1013, 313, 443, 1063, 59, 103, 173, 1423, 163, 281, 571, 587, 7, 383, 661, 89], 5 ≤ p ∧ Nat.Prime p :=
    (small_pool (q := 773) (by norm_num)
      (small_pool (q := 73) (by norm_num)
      (small_pool (q := 1193) (by norm_num)
      (small_pool (q := 283) (by norm_num)
      (small_pool (q := 1123) (by norm_num)
      (small_pool (q := 353) (by norm_num)
      (small_pool (q := 983) (by norm_num)
      (small_pool (q := 223) (by norm_num)
      (small_pool (q := 883) (by norm_num)
      (small_pool (q := 563) (by norm_num)
      (small_pool (q := 523) (by norm_num)
      (small_pool (q := 1433) (by norm_num)
      (small_pool (q := 823) (by norm_num)
      (small_pool (q := 113) (by norm_num)
      (small_pool (q := 373) (by norm_num)
      (small_pool (q := 653) (by norm_num)
      (small_pool (q := 13) (by norm_num)
      (small_pool (q := 953) (by norm_num)
      (small_pool (q := 43) (by norm_num)
      (small_pool (q := 1103) (by norm_num)
      (small_pool (q := 193) (by norm_num)
      (small_pool (q := 293) (by norm_num)
      (small_pool (q := 643) (by norm_num)
      (small_pool (q := 83) (by norm_num)
      (small_pool (q := 463) (by norm_num)
      (small_pool (q := 23) (by norm_num)
      (small_pool (q := 1213) (by norm_num)
      (small_pool (q := 1013) (by norm_num)
      (small_pool (q := 313) (by norm_num)
      (small_pool (q := 443) (by norm_num)
      (small_pool (q := 1063) (by norm_num)
      (small_pool (q := 59) (by norm_num)
      (small_pool (q := 103) (by norm_num)
      (small_pool (q := 173) (by norm_num)
      (small_pool (q := 1423) (by norm_num)
      (small_pool (q := 163) (by norm_num)
      (small_pool (q := 281) (by norm_num)
      (small_pool (q := 571) (by norm_num)
      (small_pool (q := 587) (by norm_num)
      (small_pool (q := 7) (by norm_num)
      (small_pool (q := 383) (by norm_num)
      (small_pool (q := 661) (by norm_num)
      (small_pool (q := 89) (by norm_num)
      (by simp))))))))))))))))))))))))))))))))))))))))))))


private theorem pool_cons {P : ℕ → Prop} {x : ℕ} {l : List ℕ}
    (a : P x) (b : ∀ q ∈ l, P q) : ∀ q ∈ x::l, P q := by
  intro q h
  rcases List.mem_cons.mp h with rfl|e
  · exact a
  exact b q e

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w1 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+1
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 1 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w11 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+11
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 11 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w13 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+13
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 13 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w17 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+17
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 17 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w23 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+23
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 23 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w31 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+31
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 31 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w37 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+37
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 37 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w41 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+41
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 41 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w43 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+43
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 43 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w53 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+53
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 53 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w67 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+67
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 67 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w71 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+71
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 71 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w73 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+73
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 73 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w83 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+83
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 83 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w97 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+97
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 97 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w101 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+101
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 101 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w107 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+107
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 107 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w113 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+113
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 113 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w121 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+121
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 121 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w127 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+127
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 127 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w137 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+137
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 137 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w143 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+143
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 143 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w151 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+151
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 151 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w157 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+157
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 157 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w163 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+163
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 163 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w167 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+167
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 167 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w181 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+181
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 181 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w191 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+191
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 191 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w193 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+193
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 193 _ pool3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem w197 : ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+197
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime :=
  window 1860 10 13 210 197 _ pool3 (by decide +kernel)

private theorem residue (t : ℕ) (ht : 11 ≤ t) (tp : t.Prime) (qp : (2*t-3).Prime) :
    t % 210 ∈ [1, 11, 13, 17, 23, 31, 37, 41, 43, 53, 67, 71, 73, 83, 97, 101, 107, 113, 121, 127, 137, 143, 151, 157, 163, 167, 181, 191, 193, 197] := by
  have check : ∀ i : Fin 210, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → ¬ 5 ∣ i.val → ¬ 7 ∣ i.val →
      ¬ 5 ∣ 2*i.val+207 → ¬ 7 ∣ 2*i.val+207 → i.val ∈ [1, 11, 13, 17, 23, 31, 37, 41, 43, 53, 67, 71, 73, 83, 97, 101, 107, 113, 121, 127, 137, 143, 151, 157, 163, 167, 181, 191, 193, 197] := by decide +kernel
  have a2 : ¬ 2 ∣ t := fun d => by have := (Nat.dvd_prime tp).mp d; omega
  have a3 : ¬ 3 ∣ t := fun d => by have := (Nat.dvd_prime tp).mp d; omega
  have a5 : ¬ 5 ∣ t := fun d => by have := (Nat.dvd_prime tp).mp d; omega
  have a7 : ¬ 7 ∣ t := fun d => by have := (Nat.dvd_prime tp).mp d; omega
  have b5 : ¬ 5 ∣ 2*t-3 := fun d => by have := (Nat.dvd_prime qp).mp d; omega
  have b7 : ¬ 7 ∣ 2*t-3 := fun d => by have := (Nat.dvd_prime qp).mp d; omega
  apply check ⟨t%210,by omega⟩ <;> dsimp only <;> omega

private theorem wheels : ∀ z ∈ [1, 11, 13, 17, 23, 31, 37, 41, 43, 53, 67, 71, 73, 83, 97, 101, 107, 113, 121, 127, 137, 143, 151, 157, 163, 167, 181, 191, 193, 197], ∀ j : ℕ, 10 ≤ j → j < 10 + 2^13 →
      let t := 210*j+z
      t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime := by
  refine pool_cons w1 ?_
  refine pool_cons w11 ?_
  refine pool_cons w13 ?_
  refine pool_cons w17 ?_
  refine pool_cons w23 ?_
  refine pool_cons w31 ?_
  refine pool_cons w37 ?_
  refine pool_cons w41 ?_
  refine pool_cons w43 ?_
  refine pool_cons w53 ?_
  refine pool_cons w67 ?_
  refine pool_cons w71 ?_
  refine pool_cons w73 ?_
  refine pool_cons w83 ?_
  refine pool_cons w97 ?_
  refine pool_cons w101 ?_
  refine pool_cons w107 ?_
  refine pool_cons w113 ?_
  refine pool_cons w121 ?_
  refine pool_cons w127 ?_
  refine pool_cons w137 ?_
  refine pool_cons w143 ?_
  refine pool_cons w151 ?_
  refine pool_cons w157 ?_
  refine pool_cons w163 ?_
  refine pool_cons w167 ?_
  refine pool_cons w181 ?_
  refine pool_cons w191 ?_
  refine pool_cons w193 ?_
  refine pool_cons w197 ?_
  simp

set_option maxRecDepth 8192 in
theorem finite_prefix :
    ∀ t : ℕ, 11 ≤ t → t < 1722420 → t.Prime → (2*t-3).Prime →
      ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime := by
  intro t ht cut p q
  by_cases a : t < 43
  · simpa only [one_mul, add_zero] using
      window 10 11 5 1 0 _ pool0 (by decide +kernel) t ht (by omega)
        (by simpa using p) (by simpa using q)
  by_cases b : t < 555
  · simpa only [one_mul, add_zero] using
      window 42 43 9 1 0 _ pool1 (by decide +kernel) t (by omega) (by omega)
      (by simpa using p) (by simpa using q)
  by_cases c : t < 2100
  · simpa only [one_mul, add_zero] using
      window 550 555 11 1 0 _ pool2 (by decide +kernel) t (by omega) (by omega)
        (by simpa using p) (by simpa using q)
  have h := wheels _ (residue t ht p q) (t/210) (by omega) (by omega)
  dsimp only at h
  rw [Nat.div_add_mod] at h
  exact h p q
open ArithmeticFunction Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private lemma prime_sign {p : ℕ} (h : p.Prime) : liouville p = -1 := by
  rw [liouville_apply h.ne_zero, cardFactors_apply_prime h, pow_one]

private lemma sign_cases {m : ℕ} (hm : 1 < m) (hr : m < m.minFac ^ 3) :
    (liouville m = -1 ∧ m.Prime) ∨ liouville m = 1 := by
  by_cases hp : m.Prime
  · exact Or.inl ⟨prime_sign hp,hp⟩
  obtain ⟨s,hs,_,eq⟩ := semiprime_of_rough_composite hm hp hr
  have hf := Nat.minFac_prime (show m ≠ 1 by omega)
  right
  calc liouville m = liouville (m.minFac * s) := congrArg _ eq
       _ = 1 := by rw [liouville_apply_mul, prime_sign hf, prime_sign hs]; norm_num


/-- The wheel and the two sifting cutoffs are necessary for every
second partition. -/
theorem admissible {t r : ℕ} (ht : t.Prime) (lo : 5 ≤ r) (lt : r < t)
    (left : r.Prime) (right : (2*t-r).Prime) :
    r%6 = t%6 ∧ r < r.minFac^3 ∧ 2*t-r < (2*t-r).minFac^3 := by
  have residue {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) : p%6 = 1 ∨ p%6 = 5 := by
    have nd : ¬ 3 ∣ p := fun d => by have := (Nat.dvd_prime hp).mp d; omega
    have odd := hp.eq_two_or_odd
    omega
  have cube {p : ℕ} (hp : p.Prime) : p < p.minFac^3 := by
    rw [hp.minFac_eq]
    exact lt_of_le_of_lt (by simp : p ≤ p^1) (Nat.pow_lt_pow_right hp.one_lt (by decide))
  have a := residue left lo
  have b := residue ht (by omega)
  have c := residue right (by omega)
  exact ⟨by omega,cube left,cube right⟩

private lemma sign_eq {a : ℕ} (lo : 1 < a) (rough : a < a.minFac^3) :
    liouville a = if a.Prime then -1 else 1 := by
  split
  next hp => exact prime_sign hp
  next h => exact (sign_cases lo rough).resolve_left fun x => h x.2

/-- Mixed pairs cancel. This identity holds on any set of cube-rough
pairs, irrespective of how their joint set was selected. -/
theorem excess (t : ℕ) (W : Finset ℕ)
    (hw : ∀ r ∈ W, 5 ≤ r ∧ r < t ∧ r < r.minFac^3 ∧ 2*t-r < (2*t-r).minFac^3) :
    (∑ r ∈ W, liouville r) + (∑ r ∈ W, liouville (2*t-r)) =
      2 * (((W.filter (fun r => ¬r.Prime ∧ ¬(2*t-r).Prime)).card : ℤ)
        - ((W.filter (fun r => r.Prime ∧ (2*t-r).Prime)).card : ℤ)) := by
  rw [card_filter,card_filter]
  push_cast
  rw [← sum_add_distrib, ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro r hr
  obtain ⟨lo,lt,h1,h2⟩ := hw r hr
  rw [sign_eq (by omega) h1,sign_eq (by omega) h2]
  split_ifs <;> first | omega | tauto

/-- Strict negative first moment at the smaller endpoint. -/
def H1 : Prop :=
  ∀ t : ℕ, 1722419 < t → t.Prime → (2*t-3).Prime →
    let W := (Ico 5 t).filter fun r =>
      r%6 = t%6 ∧ r < r.minFac^3 ∧ 2*t-r < (2*t-r).minFac^3
    (∑ r ∈ W, liouville r) < 0

/-- Nonpositive first moment at the larger endpoint. -/
def H2 : Prop :=
  ∀ t : ℕ, 1722419 < t → t.Prime → (2*t-3).Prime →
    let W := (Ico 5 t).filter fun r =>
      r%6 = t%6 ∧ r < r.minFac^3 ∧ 2*t-r < (2*t-r).minFac^3
    (∑ r ∈ W, liouville (2*t-r)) ≤ 0

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H2_R2.H2 := by
  intro lower upper t ht prime first
  suffices ∃ r : ℕ, 5 ≤ r ∧ r < t ∧ r.Prime ∧ (2*t-r).Prime by
    obtain ⟨r,lo,lt,p,q⟩ := this
    exact ⟨3,r,by omega,by omega,lt,Nat.prime_three,first,p,q⟩
  by_cases small : t < 1722420
  · exact finite_prefix t ht small prime first
  let W := (Ico 5 t).filter fun r =>
    r%6 = t%6 ∧ r < r.minFac^3 ∧ 2*t-r < (2*t-r).minFac^3
  have hw (r : ℕ) (hr : r ∈ W) :
      5 ≤ r ∧ r < t ∧ r < r.minFac^3 ∧ 2*t-r < (2*t-r).minFac^3 := by
    obtain ⟨mem,_,a,b⟩ := mem_filter.mp hr
    exact ⟨(mem_Ico.mp mem).1,(mem_Ico.mp mem).2,a,b⟩
  have tot : (∑ r ∈ W, liouville r) + (∑ r ∈ W, liouville (2*t-r)) < 0 :=
    add_neg_of_neg_of_nonpos (lower t (by omega) prime first) (upper t (by omega) prime first)
  rw [excess t W hw] at tot
  have pos : 0 < (W.filter (fun r => r.Prime ∧ (2*t-r).Prime)).card := by omega
  obtain ⟨r,hr⟩ := card_pos.mp pos
  obtain ⟨mem,p,q⟩ := mem_filter.mp hr
  exact ⟨r,(hw r mem).1,(hw r mem).2.1,p,q⟩

end OMA.R_OeisA234642_conjecture_R2_H2_R2_H2_R1
