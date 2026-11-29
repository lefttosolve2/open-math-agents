import OMAStatements.S_oeis_a341015

-- Problem: oeis-a341015
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a341015.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A341015
open Finset OMA.S_oeis_a341015

private def pool (s : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun k => ∀ p ∈ s, ¬ p ∣ k)

private def W (s : Finset ℕ) (N : ℕ) : ℤ :=
  ∑ k ∈ pool s N, (k : ℤ)

private lemma mem_pool {s : Finset ℕ} {N k : ℕ} :
    k ∈ pool s N ↔ 1 ≤ k ∧ k ≤ N ∧ ∀ p ∈ s, ¬ p ∣ k := by
  simp [pool, and_assoc]

private lemma sieve_step (s : Finset ℕ) (p N : ℕ) (hp : p.Prime)
    (hf : ∀ q ∈ s, q.Prime) (hs : p ∉ s) :
    W (insert p s) N = W s N - p * W s (N / p) := by
  classical
  let D := (pool s N).filter (fun k => p ∣ k)
  have split : pool (insert p s) N ∪ D = pool s N := by
    ext k
    simp only [D, mem_union, mem_filter, mem_pool, forall_mem_insert]
    tauto
  have dis : Disjoint (pool (insert p s) N) D := by
    rw [disjoint_left]
    intro k hk hd
    exact (mem_pool.mp hk).2.2 p (mem_insert_self ..) (mem_filter.mp hd).2
  have hmul (q) (hq : q ∈ s) : ¬ q ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h
    · exact (hf q hq).ne_one h
    · exact hs (h ▸ hq)
  have hm : (∑ k ∈ D, (k : ℤ)) = p * W s (N / p) := by
    symm
    unfold W
    rw [mul_sum]
    apply sum_bij (fun j _ => p * j)
    · intro j hj
      obtain ⟨ha, hb, hc⟩ := mem_pool.mp hj
      refine mem_filter.mpr ⟨mem_pool.mpr ⟨Nat.mul_pos hp.pos ha, ?_, ?_⟩, dvd_mul_right ..⟩
      · simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hb
      · intro q hq h
        exact ((hf q hq).dvd_mul.mp h).elim (hmul q hq) (hc q hq)
    · intro i hi j hj h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro k hk
      obtain ⟨hk', j, rfl⟩ := mem_filter.mp hk
      obtain ⟨ha,hb,hc⟩ := mem_pool.mp hk'
      refine ⟨j, mem_pool.mpr ⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hb), ?_⟩, rfl⟩
      · by_contra! hz
        have : j = 0 := by omega
        simp [this] at ha
      · intro q hq hd
        exact hc q hq (dvd_mul_of_dvd_right hd _)
    · intro j hj
      simp
  have hh := sum_union (f := fun k : ℕ => (k : ℤ)) dis
  rw [split, hm] at hh
  change W s N = W (insert p s) N + (p : ℤ) * W s (N / p) at hh
  linarith

private lemma empty_sum (N : ℕ) : 2 * W ∅ N = (N : ℤ)^2 + N := by
  induction N with
  | zero => simp [W,pool]
  | succ N ih =>
    have h : W ∅ (N+1) = W ∅ N + (N+1 : ℕ) := by
      simp only [W, pool, notMem_empty, false_implies, implies_true, filter_true_of_mem]
      have hs : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by ext; simp; omega
      rw [hs, sum_insert (by simp)]
      ring
    rw [h]
    push_cast
    linarith

private def rad (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
private def weight (s : Finset ℕ) : ℕ := ∏ p ∈ s, (p-1)
private def sign (s : Finset ℕ) : ℤ := (-1)^s.card

private lemma full_formula (s : Finset ℕ) (hf : ∀ p ∈ s, Nat.Prime p) (x : ℕ) :
    2 * W s (rad s * x) =
      (weight s : ℤ) * rad s * (x : ℤ)^2 + (if s = ∅ then (x : ℤ) else 0) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [rad, weight] using empty_sum x
  | @insert p s hp ih =>
    have P := hf p (mem_insert_self ..)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q h => hf q (mem_insert_of_mem h)
    have hrad : rad (insert p s) = p * rad s := by simp [rad,hp]
    have hB : weight (insert p s) = (p-1) * weight s := by simp [weight,hp]
    have hN : (p * rad s * x) / p = rad s * x := by rw [mul_assoc, Nat.mul_div_cancel_left _ P.pos]
    have ha := ih hs (p*x)
    have hb := ih hs x
    rw [hrad, hB, sieve_step s p _ P hs hp, hN]
    rw [show p * rad s * x = rad s * (p*x) by ring]
    simp only [insert_ne_empty, if_false, Nat.cast_mul, Nat.cast_sub (by have := P.two_le; omega : 1 ≤ p), Nat.cast_one] at *
    split_ifs at ha hb <;> linear_combination ha - (p : ℤ) * hb

private lemma half_formula (s : Finset ℕ) (hf : ∀ p ∈ s, Nat.Prime p ∧ Odd p)
    (x : ℕ) (hx : Odd x) :
    8 * W s (rad s * x / 2) =
      (weight s : ℤ) * ((rad s : ℤ) * (x : ℤ)^2 - sign s) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    obtain ⟨k, rfl⟩ := hx
    have hh := empty_sum k
    simp only [rad, weight, sign, prod_empty, card_empty, pow_zero, Nat.cast_one, one_mul]
    rw [show (2*k+1)/2 = k by omega]
    push_cast
    linarith
  | @insert p s hp ih =>
    obtain ⟨P,Po⟩ := hf p (mem_insert_self ..)
    have hs : ∀ q ∈ s, Nat.Prime q ∧ Odd q := fun q h => hf q (mem_insert_of_mem h)
    have hrad : rad (insert p s) = p * rad s := by simp [rad,hp]
    have hB : weight (insert p s) = (p-1) * weight s := by simp [weight,hp]
    have he : sign (insert p s) = - sign s := by simp [sign,hp,pow_succ]
    have hN : (p * rad s * x / 2) / p = rad s * x / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm 2 p, ← Nat.div_div_eq_div_mul,
        mul_assoc, Nat.mul_div_cancel_left _ P.pos]
    have ha := ih hs (p*x) (Po.mul hx)
    have hb := ih hs x hx
    rw [hrad,hB,he,sieve_step s p _ P (fun q h => (hs q h).1) hp,hN]
    rw [show p * rad s * x = rad s * (p*x) by ring]
    push_cast [Nat.cast_sub (by have := P.two_le; omega : 1 ≤ p)] at *
    linear_combination ha - (p : ℤ) * hb

private lemma coprime_pool {k n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime k n ↔ ∀ p ∈ n.primeFactors, ¬p ∣ k := by
  constructor
  · intro h p hp hd
    obtain ⟨P, pd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,P,hd,pd⟩) h
  · intro h
    by_contra hh
    obtain ⟨p,P,hk,hp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact h p (Nat.mem_primeFactors.mpr ⟨P,hp,hn⟩) hk

private lemma lower_eq {n : ℕ} (hn : n ≠ 0) :
    (lowerSum n : ℤ) = W n.primeFactors (n / 2) := by
  unfold lowerSum W pool
  push_cast
  simp_rw [coprime_pool hn]

private lemma total_eq {n : ℕ} (hn : 2 < n) :
    (lowerSum n : ℤ) + upperSum n = W n.primeFactors n := by
  classical
  let lo := pool n.primeFactors (n/2)
  let hi := (Icc ((n+1)/2) n).filter (fun k => Nat.Coprime k n)
  have sep (k : ℕ) (hk : Nat.Coprime k n) (ha : (n+1)/2 ≤ k) : n/2 < k := by
    by_contra! hb
    have hn' : n = 2*k := by omega
    rw [hn', Nat.coprime_iff_gcd_eq_one] at hk
    simp at hk
    omega
  have dis : Disjoint lo hi := by
    rw [disjoint_left]
    intro k hl hh
    obtain ⟨ha,hb⟩ := mem_filter.mp hh
    exact (not_lt_of_ge (mem_pool.mp hl).2.1) (sep k hb (mem_Icc.mp ha).1)
  have hun : lo ∪ hi = pool n.primeFactors n := by
    ext k
    simp only [lo,hi,mem_union,mem_pool,mem_filter,mem_Icc,← coprime_pool (by omega : n ≠ 0)]
    constructor
    · rintro (⟨a,b,c⟩ | ⟨⟨a,b⟩,c⟩) <;> exact ⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩
      by_cases hk : k ≤ n/2
      · exact Or.inl ⟨a,hk,c⟩
      · exact Or.inr ⟨⟨by omega,b⟩,c⟩
  rw [lower_eq (by omega : n ≠ 0)]
  unfold upperSum W
  push_cast
  change (∑ k ∈ lo, (k : ℤ)) + (∑ k ∈ hi, (k : ℤ)) = _
  rw [← sum_union dis,hun]

private lemma sum_formulas {m : ℕ} (hm : 1 < m) (ho : Odd m) :
    ∃ C e : ℤ, Odd C ∧ Odd e ∧
      8 * (lowerSum m : ℤ) = (weight m.primeFactors : ℤ) * (C-e) ∧
      2 * ((lowerSum m : ℤ) + upperSum m) = (weight m.primeFactors : ℤ) * C ∧
      4 * (lowerSum (2*m) : ℤ) = (weight m.primeFactors : ℤ) * (C+e) ∧
      (lowerSum (2*m) : ℤ) + upperSum (2*m) = (weight m.primeFactors : ℤ) * C := by
  let s := m.primeFactors
  have hn : 2 < m := by obtain ⟨z,hz⟩ := ho; omega
  have hn' : 2 < 2*m := by omega
  have hs : s ≠ ∅ := (Nat.nonempty_primeFactors.mpr hm).ne_empty
  have hf (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Odd p :=
    ⟨Nat.prime_of_mem_primeFactors hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩
  have hf' := fun p hp => (hf p hp).1
  obtain ⟨x, hmx⟩ : rad s ∣ m := Nat.prod_primeFactors_dvd m
  have hxodd := Nat.odd_mul.mp (hmx ▸ ho : Odd (rad s*x))
  let C : ℤ := rad s * (x : ℤ)^2
  have hc : Odd C := by
    have hr : Odd (rad s : ℤ) := by exact_mod_cast hxodd.1
    have hx : Odd (x : ℤ) := by exact_mod_cast hxodd.2
    exact hr.mul (hx.pow)
  have he : Odd (sign s) := odd_neg_one.pow
  refine ⟨C, sign s, hc, he, ?_⟩
  have half : 8 * W s (m/2) = (weight s : ℤ) * (C-sign s) := by
    simpa only [← hmx,C] using half_formula s hf x hxodd.2
  have full : 2 * W s m = (weight s : ℤ) * C := by
    simpa only [← hmx,hs,if_false,add_zero,C,mul_assoc] using full_formula s hf' x
  have twice : 2 * W s (2*m) = 4 * (weight s : ℤ) * C := by
    have h := full_formula s hf' (2*x)
    rw [show rad s * (2*x) = 2*m by rw [hmx]; ring] at h
    simp only [hs,if_false,add_zero,Nat.cast_mul,Nat.cast_ofNat] at h
    dsimp only [C]
    linear_combination h
  have h2 : 2 ∉ s := by
    intro h
    obtain ⟨k,hk⟩ := (hf 2 h).2
    omega
  have hu : (2*m).primeFactors = insert 2 s := by
    rw [Nat.primeFactors_mul (by decide) (by omega), Nat.prime_two.primeFactors]
    exact singleton_union ..
  have lower2 : (lowerSum (2*m) : ℤ) = W s m - 2 * W s (m/2) := by
    rw [lower_eq (by omega), hu, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      sieve_step _ _ _ Nat.prime_two hf' h2]
    norm_num
  have total2 : (lowerSum (2*m) : ℤ) + upperSum (2*m) =
      W s (2*m) - 2 * W s m := by
    rw [total_eq hn', hu, sieve_step _ _ _ Nat.prime_two hf' h2,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lower_eq (by omega)]
    exact half
  · rw [total_eq hn]
    exact full
  · rw [lower2]
    change 4 * _ = (weight s : ℤ) * _
    linear_combination 2 * full - half
  · rw [total2]
    change _ = (weight s : ℤ) * _
    linarith only [twice, full]

theorem factor_bound_of_term {m n d : ℕ} (ht : IsTerm n)
    (hl : (∏ p ∈ m.primeFactors, (p - 1)) ∣ d * lowerSum n)
    (hs : (∏ p ∈ m.primeFactors, (p - 1)) ∣ d * (lowerSum n + upperSum n)) :
    (∏ p ∈ m.primeFactors, (p - 1)) ∣ d := by
  have h := Nat.dvd_gcd hl hs
  simpa only [Nat.gcd_mul_left, Nat.gcd_self_add_right, ht.2, mul_one] using h

theorem prime_limit {m d p : ℕ} (hm : 1 < m) (ho : Odd m)
    (hB : (∏ q ∈ m.primeFactors, (q - 1)) ∣ d) (hd : 0 < d)
    (hp : p.Prime) (hpm : p ∣ m) : 3 ≤ p ∧ p ≤ d + 1 := by
  have hin : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
  have hpp := (Finset.dvd_prod_of_mem (fun q : ℕ => q - 1) hin).trans hB
  have hle := Nat.le_of_dvd hd hpp
  have hn2 : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hpm)
  have := hp.two_le
  omega

theorem classify_odd {m : ℕ} (hm : 1 < m) (ho : Odd m) (ht : IsTerm m)
    (hl : (∏ p ∈ m.primeFactors, (p - 1)) ∣ 4 * lowerSum m)
    (hs : (∏ p ∈ m.primeFactors, (p - 1)) ∣ 4 * (lowerSum m + upperSum m)) :
    SpecialForm m := by
  have hB := factor_bound_of_term ht hl hs
  have h35 {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : p = 3 ∨ p = 5 := by
    obtain ⟨hlo, hhi⟩ := prime_limit hm ho hB (by decide) hp hpm
    have hn4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  by_cases h3 : 3 ∈ m.primeFactors
  · refine ⟨m.primeFactorsList.length, Or.inl (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_)⟩
    intro p hp hpm
    rcases h35 hp hpm with h | rfl
    · exact h
    · have h5 := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
      have hsub : ({3, 5} : Finset ℕ) ⊆ m.primeFactors := by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      have h8 := (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q - 1) hsub).trans hB
      norm_num at h8
  · refine ⟨m.primeFactorsList.length, Or.inr (Or.inr (Nat.eq_prime_pow_of_unique_prime_dvd
      (by omega) ?_))⟩
    intro p hp hpm
    rcases h35 hp hpm with rfl | h
    · exact (h3 (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)).elim
    · exact h

theorem classify_twice {m : ℕ} (hm : 1 < m) (ho : Odd m) (ht : IsTerm (2*m))
    (hl : (∏ p ∈ m.primeFactors, (p - 1)) ∣ 2 * lowerSum (2*m))
    (hs : (∏ p ∈ m.primeFactors, (p - 1)) ∣ 2 * (lowerSum (2*m) + upperSum (2*m))) :
    SpecialForm (2*m) := by
  have hB := factor_bound_of_term ht hl hs
  refine ⟨m.primeFactorsList.length, Or.inr (Or.inl (congrArg (2 * ·)
    (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_)))⟩
  intro p hp hpm
  obtain ⟨hlo, hhi⟩ := prime_limit hm ho hB (by decide) hp hpm
  omega

theorem classify_odd_formula {m : ℕ} (hm : 1 < m) (ho : Odd m) (ht : IsTerm m)
    {C e : ℤ} (hc : Odd C) (he : Odd e)
    (hL : 8 * (lowerSum m : ℤ) = ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℤ) * (C - e))
    (hS : 2 * ((lowerSum m : ℤ) + upperSum m) = ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℤ) * C) :
    SpecialForm m := by
  let B := ∏ p ∈ m.primeFactors, (p - 1)
  change 8 * (lowerSum m : ℤ) = (B : ℤ) * (C - e) at hL
  change 2 * ((lowerSum m : ℤ) + upperSum m) = (B : ℤ) * C at hS
  obtain ⟨c,hc⟩ := hc
  obtain ⟨b,he⟩ := he
  rw [show C-e = 2*(c-b) by omega] at hL
  have hl : (B : ℤ) ∣ 4 * (lowerSum m : ℤ) := ⟨c-b, by linarith only [hL]⟩
  have hs : (B : ℤ) ∣ 4 * ((lowerSum m : ℤ) + upperSum m) := ⟨2*C, by linarith only [hS]⟩
  apply classify_odd hm ho ht
  · exact_mod_cast hl
  · exact_mod_cast hs

theorem classify_twice_formula {m : ℕ} (hm : 1 < m) (ho : Odd m) (ht : IsTerm (2*m))
    {C e : ℤ} (hc : Odd C) (he : Odd e)
    (hL : 4 * (lowerSum (2*m) : ℤ) = ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℤ) * (C + e))
    (hS : (lowerSum (2*m) : ℤ) + upperSum (2*m) = ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℤ) * C) :
    SpecialForm (2*m) := by
  let B := ∏ p ∈ m.primeFactors, (p - 1)
  change 4 * (lowerSum (2*m) : ℤ) = (B : ℤ) * (C + e) at hL
  change (lowerSum (2*m) : ℤ) + upperSum (2*m) = (B : ℤ) * C at hS
  obtain ⟨c,hc⟩ := hc
  obtain ⟨b,he⟩ := he
  rw [show C+e = 2*(c+b+1) by omega] at hL
  have hl : (B : ℤ) ∣ 2 * (lowerSum (2*m) : ℤ) := ⟨c+b+1, by linarith only [hL]⟩
  have hs : (B : ℤ) ∣ 2 * ((lowerSum (2*m) : ℤ) + upperSum (2*m)) := ⟨2*C, by linarith only [hS]⟩
  apply classify_twice hm ho ht
  · exact_mod_cast hl
  · exact_mod_cast hs

theorem classify_four_mul {t : ℕ} (ht : IsTerm (4*t)) : 4*t = 4 := by
  classical
  let h := 2*t
  have htpos := ht.1
  have hh : 1 < h := by dsimp [h]; omega
  have hhalf : 4*t / 2 = h := by dsimp [h]; omega
  have hceil : (4*t + 1) / 2 = h := by dsimp [h]; omega
  have hdouble : 4*t = 2*h := by dsimp [h]; omega
  have red (x : ℕ) : x.Coprime (4*t) ↔ x.Coprime h := by
    rw [hdouble, Nat.coprime_mul_iff_right]
    exact ⟨And.right, fun hx => ⟨hx.of_dvd_right (dvd_mul_right 2 t), hx⟩⟩
  let a := (Icc 1 h).filter (fun x => x.Coprime h)
  let u := (Icc h (2*h)).filter (fun x => x.Coprime h)
  have hL : lowerSum (4*t) = ∑ x ∈ a, x := by
    simp only [lowerSum, hhalf, red, a]
  have hU : upperSum (4*t) = ∑ x ∈ u, x := by
    unfold upperSum
    rw [hceil]
    simp only [red]
    rw [hdouble]
  have hhn : ¬h.Coprime h := by simp [Nat.Coprime]; omega
  have ha {x : ℕ} : x ∈ a ↔ 1 ≤ x ∧ x < h ∧ x.Coprime h := by
    simp only [a, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,hc⟩
      have hne : x ≠ h := fun e => hhn (e ▸ hc)
      exact ⟨h1, by omega, hc⟩
    · rintro ⟨h1,h2,hc⟩
      exact ⟨⟨h1,h2.le⟩,hc⟩
  have hu {x : ℕ} : x ∈ u ↔ h < x ∧ x ≤ 2*h ∧ x.Coprime h := by
    simp only [u, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,hc⟩
      have hne : x ≠ h := fun e => hhn (e ▸ hc)
      exact ⟨by omega,h2,hc⟩
    · rintro ⟨h1,h2,hc⟩
      exact ⟨⟨h1.le,h2⟩,hc⟩
  have refmap (x : ℕ) (hx : x ∈ a) : h-x ∈ a := by
    obtain ⟨h1,h2,hc⟩ := ha.mp hx
    exact ha.mpr ⟨by omega, by omega, (Nat.coprime_self_sub_left h2.le).mpr hc⟩
  have inv (x : ℕ) (hx : x ∈ a) : h-(h-x) = x := by
    have := (ha.mp hx).2.1
    omega
  have hrefl : (∑ x ∈ a, (h-x)) = ∑ x ∈ a, x :=
    sum_nbij' (h-·) (h-·) refmap refmap inv inv (fun _ _ => rfl)
  have hpair : (∑ x ∈ a, x) + (∑ x ∈ a, (h-x)) = a.card*h := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ a, h := sum_congr rfl fun x hx => by have := (ha.mp hx).2.1; omega
      _ = _ := by simp
  have htrans : (∑ x ∈ a, (h+x)) = ∑ y ∈ u, y := by
    apply sum_nbij' (h+·) (·-h)
    · intro x hx
      obtain ⟨h1,h2,hc⟩ := ha.mp hx
      exact hu.mpr ⟨by omega, by omega, Nat.coprime_self_add_left.mpr hc⟩
    · intro y hy
      obtain ⟨h1,h2,hc⟩ := hu.mp hy
      have he : h+(y-h) = y := by omega
      have hc' : (y-h).Coprime h := Nat.coprime_self_add_left.mp (by simpa only [he] using hc : (h+(y-h)).Coprime h)
      have hne : y-h ≠ h := fun e => hhn (by simpa only [e] using hc')
      exact ha.mpr ⟨by omega, by omega, hc'⟩
    · intro x hx; omega
    · intro y hy; have := (hu.mp hy).1; omega
    · intro x hx; rfl
  rw [hrefl] at hpair
  have lval : lowerSum (4*t) = a.card*t := by rw [hL]; dsimp [h] at hpair; nlinarith
  have uval : upperSum (4*t) = (3*a.card)*t := by
    rw [hU, ← htrans, sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul, ← hL, lval]
    dsimp [h]
    ring
  have hone := Nat.eq_one_of_dvd_coprimes (show (lowerSum (4*t)).Coprime (upperSum (4*t)) from ht.2)
    (show t ∣ lowerSum (4*t) by rw [lval]; exact dvd_mul_left _ _)
    (show t ∣ upperSum (4*t) by rw [uval]; exact dvd_mul_left _ _)
  omega

theorem four_term : IsTerm 4 := by unfold IsTerm; decide

theorem four_not_special : ¬SpecialForm 4 := by
  rintro ⟨j,h | h | h⟩
  · obtain ⟨k,hk⟩ : Odd (3^j : ℕ) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
    omega
  · obtain ⟨k,hk⟩ : Odd (3^j : ℕ) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
    omega
  · obtain ⟨k,hk⟩ : Odd (5^j : ℕ) := (show Odd (5:ℕ) from ⟨2,rfl⟩).pow
    omega

private lemma term_cases {k : ℕ} (hk : IsTerm k) : k = 4 ∨ SpecialForm k := by
  have hkpos := hk.1
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨m,hm⟩ := he
    have hkm : k = 2*m := by omega
    clear hm
    subst k
    rcases Nat.even_or_odd m with hem | hom
    · obtain ⟨t,ht⟩ := hem
      have h4 : 2*m = 4*t := by omega
      exact Or.inl (h4.trans (classify_four_mul (h4 ▸ hk)))
    · by_cases h1 : m = 1
      · subst m
        exact Or.inr ⟨0,Or.inr (Or.inl (by decide))⟩
      have hgt : 1 < m := by omega
      obtain ⟨C,e,hC,he,_,_,hL,hS⟩ := sum_formulas hgt hom
      exact Or.inr (classify_twice_formula hgt hom hk hC he hL hS)
  · by_cases h1 : k = 1
    · subst k
      exact Or.inr ⟨0,Or.inl (by decide)⟩
    have hgt : 1 < k := by omega
    obtain ⟨C,e,hC,he,hL,hS,_,_⟩ := sum_formulas hgt ho
    exact Or.inr (classify_odd_formula hgt ho hk hC he hL hS)

end A341015

theorem OMA.solution : type_of% @OMA.S_oeis_a341015.main := by
  ext k
  change (OMA.S_oeis_a341015.IsTerm k ∧ ¬ OMA.S_oeis_a341015.SpecialForm k) ↔ k = 4
  constructor
  · rintro ⟨hk,hn⟩
    exact (A341015.term_cases hk).resolve_right hn
  · rintro rfl
    exact ⟨A341015.four_term,A341015.four_not_special⟩

