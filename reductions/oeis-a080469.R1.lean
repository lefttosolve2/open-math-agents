import OMAStatements.S_oeis_a080469

/-!
A080469. Split the infinitude question into a large-prime-factor
problem and avoidance of one fixed set of ternary-sparse integers.

The prime and digit tests are due to Guedes and Machado Junior,
arXiv:2606.30232, Theorem 3.1 (cf. notes #872121 and #889167).
We prove the tests here, together with a restriction on small candidate
primes and a convergent reciprocal series for the exceptional ambient set.
Convergence alone does not prove the avoidance hypothesis.

Credit: @tibbar213.
-/

namespace OMA.R_oeis_a080469_R1

open Finset

/-- Unbounded large prime factors of D(k) = binom(3n,n) - 3^n,
where n = 3^k. Here large means at least n^4. -/
def H1 : Prop := ∀ B : ℕ, ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ B < p ∧ 3^(4*k) ≤ p ∧
  (3 * 3^k).choose (3^k) ≡ 3^(3^k) [MOD p]

/-- Only finitely many of those prime factors belong to the fixed
thin set of p with p > 9 raised to the ternary digit sum of 2p. -/
def H2 : Prop := Set.Finite {p : ℕ | p.Prime ∧ 9^((3:ℕ).digits (2*p)).sum < p ∧
  ∃ k : ℕ, 0 < k ∧ 3^(4*k) ≤ p ∧ (3 * 3^k).choose (3^k) ≡ 3^(3^k) [MOD p]}

lemma valuation (t : ℕ) (ht : 0 < t) :
    2 * padicValNat 3 ((3*t).choose t) = ((3:ℕ).digits (2*t)).sum := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p:=3) (k:=t) (n:=3*t) (by omega)
  rw [show 3*t-t=2*t by omega, Nat.digits_base_mul (by decide : 1 < 3) ht,
    List.sum_cons] at h
  omega

lemma triple_test (k p : ℕ) (hp : 0 < p) :
    (3 * (3^k*p)).choose (3^k*p) ≡ 3^(3^k*p) [MOD 3^k] ↔
      2*k ≤ ((3:ℕ).digits (2*p)).sum := by
  have hm : 0 < 3^k*p := by positivity
  have hv := valuation _ hm
  rw [show 2*(3^k*p) = 3^k*(2*p) by ring,
    Nat.digits_base_pow_mul (by decide : 1 < 3) (by omega : 0 < 2*p)] at hv
  simp only [List.sum_append, List.sum_replicate, smul_zero, zero_add] at hv
  have hk : k ≤ 3^k*p := (Nat.lt_pow_self (by decide : 1 < 3)).le.trans
    (Nat.le_mul_of_pos_right _ hp)
  have hz : 3^(3^k*p) ≡ 0 [MOD 3^k] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hk)
  rw [show ∀ n : ℕ, n ≡ 3^(3^k*p) [MOD 3^k] ↔ n ≡ 0 [MOD 3^k] from
    fun _ => ⟨fun h => h.trans hz, fun h => h.trans hz.symm⟩, Nat.modEq_zero_iff_dvd,
    padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne']
  omega

lemma fermat {p : ℕ} (hp : p.Prime) (a : ℕ) : a^p ≡ a [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card]

theorem criterion (k : ℕ) {p : ℕ} (hp : p.Prime) (hn : p ≠ 3) :
    (3 * (3^k*p)).choose (3^k*p) ≡ 3^(3^k*p) [MOD 3^k*p] ↔
      2*k ≤ ((3:ℕ).digits (2*p)).sum ∧
      (3 * 3^k).choose (3^k) ≡ 3^(3^k) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hc := ((Nat.coprime_primes Nat.prime_three hp).mpr hn.symm).pow_left k
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc, triple_test k p hp.pos]
  have hb : (3 * (3^k*p)).choose (3^k*p) ≡ (3*3^k).choose (3^k) [MOD p] := by
    rw [show 3 * (3^k*p) = p*(3*3^k) by ring, mul_comm (3^k) p]
    exact Choose.choose_mul_mul_modEq_choose_nat
  have he : 3^(3^k*p) ≡ 3^(3^k) [MOD p] := by rw [pow_mul]; exact fermat hp _
  exact and_congr_right fun _ =>
    ⟨fun h => hb.symm.trans (h.trans he), fun h => hb.trans (h.trans he.symm)⟩

/-- If 2p is smaller than twice 3^k, its ternary digits can miss
the maximum by at most one unit. This leaves at most k+1 odd-prime
candidates, described by a single missing power of three. -/
lemma nearTop (k x : ℕ) (hx : x < 2*3^k) :
    ((3:ℕ).digits x).sum ≤ 2*k+1 ∧
    (2*k+1 ≤ ((3:ℕ).digits x).sum → x+1 = 2*3^k) ∧
    (2*k ≤ ((3:ℕ).digits x).sum → x+1 = 2*3^k ∨
      ∃ i ≤ k, x+1+3^i = 2*3^k) := by
  induction k generalizing x with
  | zero =>
    norm_num at hx
    interval_cases x <;> decide
  | succ k ih =>
    have h3 : 0 < 3^k := by positivity
    rw [pow_succ] at hx ⊢
    rcases x.eq_zero_or_pos with e|e
    · subst x; simp
    rw [Nat.digits_def' (by decide : 1 < 3) e, List.sum_cons]
    obtain ⟨h₁,h₂,h₃⟩ := ih (x/3) (by omega)
    refine ⟨by omega,by omega,fun hs => ?_⟩
    by_cases h : x%3 = 2
    · rcases h₃ (by omega) with he|⟨i,hi,he⟩
      · left; omega
      · exact Or.inr ⟨i+1,by omega,by rw [pow_succ]; omega⟩
    exact Or.inr ⟨0,by omega,by rw [pow_zero]; omega⟩

lemma smallPrimeShape {k p : ℕ} (hlt : p < 3^k)
    (hs : 2*k ≤ ((3:ℕ).digits (2*p)).sum) :
    ∃ i ≤ k, 2*p+1+3^i = 2*3^k := by
  exact ((nearTop k (2*p) (by omega)).2.2 hs).resolve_left (by omega)

/-- A cutoff for exhaustive searches. -/
lemma sizeBound {k p : ℕ} (hs : 2*k ≤ ((3:ℕ).digits (2*p)).sum) : 3^k ≤ 2*p+1 := by
  by_cases h : p < 3^k
  · obtain ⟨i,hi,he⟩ := smallPrimeShape h hs
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hi
    omega
  omega

lemma lucasShift {p a b : ℕ} (hp : p.Prime) (hb : 3*b < p) :
    (3*(p*a+b)).choose (p*a+b) ≡ (3*b).choose b * (3*a).choose a [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show 3*(p*a+b) = p*(3*a)+3*b by ring]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p:=p) (n:=p*(3*a)+3*b) (k:=p*a+b)
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (by omega : b < p),
    Nat.mul_add_div hp.pos,Nat.mul_add_div hp.pos,Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt (by omega : b < p),add_zero,add_zero] at h
  exact h

/-- The smallest possible ternary candidate n = 2p+1 fails the
prime test: Lucas gives 45 while Fermat gives 27 modulo p. -/
lemma exclude {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    ¬ (3*(2*p+1)).choose (2*p+1) ≡ 3^(2*p+1) [MOD p] := by
  intro he
  have hc : (3*(2*p+1)).choose (2*p+1) ≡ 45 [MOD p] := by
    rw [mul_comm 2 p]
    have e := lucasShift (a:=2) (b:=1) hp (by omega)
    simpa only [show (3*1).choose 1 * (3*2).choose 2 = 45 by decide] using e
  have hb : 3^(2*p+1) ≡ 27 [MOD p] := by
    rw [pow_succ,mul_comm 2 p,pow_mul]
    exact ((fermat hp 3).pow 2).mul_right 3
  have hd : p ∣ 18 :=
    (Nat.modEq_iff_dvd' (by decide : 27 ≤ 45)).mp ((hc.symm.trans he).trans hb).symm
  have hu := Nat.le_of_dvd (by decide : 0 < 18) hd
  interval_cases p <;> contradiction

/-- Sharp search window below n = 3^k, with descent of the
binomial test to the smaller index u = (3^i+1)/2. -/
theorem descent {k p : ℕ} (hp : p.Prime) (h : 3 < p) (hlt : p < 3^k)
    (hc : (3 * (3^k*p)).choose (3^k*p) ≡ 3^(3^k*p) [MOD 3^k*p]) :
    ∃ i < k, ∃ u : ℕ, 2*u = 3^i+1 ∧ p+u = 3^k ∧ 3*u < p ∧
      (3*u).choose u ≡ 3^u [MOD p] := by
  obtain ⟨hs,hd⟩ := (criterion k hp (by omega)).mp hc
  obtain ⟨i,hi,he⟩ := smallPrimeShape hlt hs
  have hik : i < k := by
    by_contra! hw
    have hi' : i = k := by omega
    subst i
    rw [show 3^k = 2*p+1 by omega] at hd
    exact exclude hp h hd
  have hr := Nat.pow_le_pow_right (by decide : 0 < 3) hik
  rw [pow_succ] at hr
  let u := 3^k-p
  have hu : 2*u = 3^i+1 := by unfold u; omega
  have ht : p+u = 3^k := by unfold u; omega
  have hv : 3*u < p := by omega
  refine ⟨i,hik,u,hu,ht,hv,?_⟩
  rw [← ht] at hd
  have hg := lucasShift (a:=1) hp hv
  rw [mul_one,mul_one, Nat.choose_one_right] at hg
  have he' : 3^(p+u) ≡ 3^u * 3 [MOD p] := by
    rw [pow_add, mul_comm (3^p)]
    exact (fermat hp 3).mul_left _
  apply Nat.ModEq.cancel_right_of_coprime
    (show p.gcd 3 = 1 from (Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
  exact hg.symm.trans (hd.trans he')

theorem lowerBound {k p : ℕ} (hp : p.Prime) (h : 3 < p)
    (hc : (3 * (3^k*p)).choose (3^k*p) ≡ 3^(3^k*p) [MOD 3^k*p]) :
    5 * 3^k ≤ 6*p + 3 := by
  by_cases hl : p < 3^k
  · obtain ⟨i,hi,u,hu,he,_⟩ := descent hp h hl hc
    have hm := Nat.pow_le_pow_right (by decide : 0 < 3) hi
    rw [pow_succ] at hm
    omega
  omega

theorem noPurePower (k : ℕ) (hk : 0 < k) :
    ¬ (3 * (3^k*3)).choose (3^k*3) ≡ 3^(3^k*3) [MOD 3^k*3] := by
  have h := triple_test (k+1) 1 (by decide)
  rw [mul_one, mul_one, show ((3:ℕ).digits 2).sum = 2 by decide] at h
  rw [← pow_succ,h]
  omega

theorem searchCutoff {k p : ℕ} (hp : 0 < p)
    (hc : (3 * (3^k*p)).choose (3^k*p) ≡ 3^(3^k*p) [MOD 3^k*p]) :
    3^k * (3^k - 1) ≤ 2*(3^k*p) := by
  have ht := (triple_test k p hp).mp (hc.of_dvd (dvd_mul_right _ _))
  have hs := sizeBound ht
  rw [← mul_assoc, mul_comm 2 (3^k), mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma digitStep (n : ℕ) :
    ((3:ℕ).digits n).sum = n%3 + ((3:ℕ).digits (n/3)).sum := by
  rcases n.eq_zero_or_pos with h|h
  · subst n; decide
  rw [Nat.digits_def' (by decide : 1 < 3) h,List.sum_cons]

lemma moment (m : ℕ) :
    ∑ a ∈ range (3^m), ((1:ℝ)/2)^((3:ℕ).digits a).sum = (7/4:ℝ)^m := by
  let w := fun a : ℕ => ((1:ℝ)/2)^((3:ℕ).digits a).sum
  have hw (n j : ℕ) (h : j < 3) : w (3*n+j) = ((1:ℝ)/2)^j * w n := by
    unfold w
    rw [digitStep (3*n+j), Nat.mul_add_mod, Nat.mod_eq_of_lt h,
      Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt h, add_zero, pow_add]
  have hsum (n : ℕ) : (∑ a ∈ range (3*n), w a) = 7/4 * ∑ a ∈ range n, w a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
      have h0 := hw n 0 (by decide)
      rw [add_zero] at h0
      rw [h0,hw n 1 (by decide),hw n 2 (by decide)]
      ring
  change (∑ a ∈ range (3^m), w a) = _
  induction m with
  | zero => simp [w]
  | succ m ih => rw [pow_succ' 3, hsum, ih, pow_succ']

/-- In the shell [9^m,9^(m+1)), sparse p have s₃(2p) ≤ m. Weight
each by 2^(m-s₃(2p)), then extend the sum to all (2m+3)-digit strings. -/
lemma shell (m : ℕ) :
    (∑ p ∈ Ico (9^m) (9^(m+1)), if 9^((3:ℕ).digits (2*p)).sum < p
      then (1:ℝ)/p else 0) ≤ (7/4:ℝ)^3*(49/72:ℝ)^m := by
  let w := fun a : ℕ => ((1:ℝ)/2)^((3:ℕ).digits a).sum
  let S := Ico (9^m) (9^(m+1))
  have hi : Set.InjOn (fun p : ℕ => 2*p) (↑S : Set ℕ) := by
    intro a _ b _ h
    change 2*a = 2*b at h
    omega
  have hs : S.image (fun p => 2*p) ⊆ range (3^(2*m+3)) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have h := (mem_Ico.mp hp).2
    rw [mem_range,pow_add,pow_mul]
    rw [pow_succ] at h
    norm_num
    omega
  calc
    _ ≤ ∑ p ∈ S, ((2:ℝ)^m/9^m)*w (2*p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hr⟩ := mem_Ico.mp hp
      dsimp only [w]
      split
      · rename_i e
        have hd := (Nat.pow_lt_pow_iff_right (by decide : 1 < 9)).mp (e.trans hr)
        have he : (2:ℝ)^((3:ℕ).digits (2*p)).sum ≤ 2^m :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hu : (9:ℝ)^m ≤ p := by exact_mod_cast hl
        have hpos : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hu
        rw [div_pow,one_pow]
        field_simp
        nlinarith [mul_le_mul he hu (by positivity) (by positivity)]
      · positivity
    _ = ((2:ℝ)^m/9^m)*∑ x ∈ S.image (fun p => 2*p), w x := by
      rw [sum_image hi, mul_sum]
    _ ≤ ((2:ℝ)^m/9^m)*(7/4:ℝ)^(2*m+3) := by
      rw [← moment]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = _ := by
      rw [pow_add, pow_mul, ← div_pow]
      have h : (49/72:ℝ) = 2/9*(7/4)^2 := by norm_num
      rw [h,mul_pow]
      ring

/-- Even without imposing primality or the divisibility test, the
exceptional integers have a convergent sum of reciprocals. -/
theorem sparse : Summable (fun p : ℕ =>
    if 9^((3:ℕ).digits (2*p)).sum < p then (1:ℝ)/p else 0) := by
  let f := fun p : ℕ => if 9^((3:ℕ).digits (2*p)).sum < p then (1:ℝ)/p else 0
  have hf : ∀ p, 0 ≤ f p := by intro p; unfold f; split <;> positivity
  have bound (m : ℕ) : (∑ p ∈ range (9^m), f p) ≤ 17*(1-(49/72:ℝ)^m) := by
    induction m with
    | zero => simp [f]
    | succ m ih =>
      have h : (∑ p ∈ Ico (9^m) (9^(m+1)), f p) ≤ (7/4:ℝ)^3*(49/72:ℝ)^m := shell m
      rw [← sum_range_add_sum_Ico f (Nat.pow_le_pow_right (by decide : 0 < 9) (Nat.le_succ m)),
        pow_succ (49/72:ℝ)]
      linarith [show 0 ≤ (49/72:ℝ)^m by positivity]
  apply summable_of_sum_range_le (c:=17) hf
  intro n
  refine (sum_le_sum_of_subset_of_nonneg (range_mono
    (Nat.lt_pow_self (n:=n) (by decide : 1 < 9)).le) (fun i _ _ => hf i)).trans ?_
  exact (bound n).trans (by linarith [show 0 ≤ (49/72:ℝ)^n by positivity])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080469.main := by
  intro h₁ h₂ hfin
  obtain ⟨a,ha⟩ := hfin.bddAbove
  obtain ⟨b,hb⟩ := h₂.bddAbove
  obtain ⟨k,p,hk,hp,hlarge,hpow,hd⟩ := h₁ (max 3 (max a b))
  have hsum : 2*k ≤ ((3:ℕ).digits (2*p)).sum := by
    by_contra! h
    have he : 9^((3:ℕ).digits (2*p)).sum < p := by
      rw [show (9:ℕ) = 3^2 by decide, ← pow_mul]
      exact lt_of_lt_of_le (pow_lt_pow_right₀ (by decide) (by omega)) hpow
    exact (not_le.mpr (by omega : b < p)) (hb (show p ∈ _ from ⟨hp,he,k,hk,hpow,hd⟩))
  have hl : 1 < 3^k := one_lt_pow₀ (by decide) hk.ne'
  have hm : p ≤ 3^k*p := Nat.le_mul_of_pos_left _ (by omega)
  have hmp : ¬ Nat.Prime (3^k*p) := Nat.not_prime_mul hl.ne' hp.ne_one
  have hv := (criterion k hp (by omega)).2 ⟨hsum,hd⟩
  exact (not_le.mpr (by omega : a < 3^k*p))
    (ha (show 3^k*p ∈ _ from ⟨by omega,hmp,hv,k,hk,p,hp,rfl⟩))

end OMA.R_oeis_a080469_R1
