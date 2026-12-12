import OMAStatements.S_oeis_a226525

/-!
For the first fourteen semiprime products the kernel checks a semiprime
witness, then excludes each composite offset at most that witness.
For every larger product, the gcd with a least offset is a proper divisor
of the resulting semiprime, so it is either one or prime. An offset
cannot have any of the preceding semiprimes as a divisor.
-/

namespace OMA.R_oeis_a226525_R1

open OMA.S_oeis_a226525
open ArithmeticFunction

private abbrev Semi (a : ℕ) : Prop := cardFactors a = 2

private theorem semi_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : Semi (p * q) := by
  change cardFactors (p * q) = 2
  rw [cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_eq_one_iff_prime.mpr hp,
    cardFactors_eq_one_iff_prime.mpr hq]

private theorem proper_divisor_prime {a d : ℕ} (ha : Semi a) (hd : d ∣ a)
    (hlo : 1 < d) (hhi : d < a) : d.Prime := by
  obtain ⟨b, rfl⟩ := hd
  have hb : 1 < b := by
    by_contra! h
    interval_cases b <;> simp at hhi
  have hsum : cardFactors d + cardFactors b = 2 :=
    (cardFactors_mul (by omega) (by omega)).symm.trans ha
  have hdpos := cardFactors_pos_iff_one_lt.mpr hlo
  have hbpos := cardFactors_pos_iff_one_lt.mpr hb
  exact cardFactors_eq_one_iff_prime.mp (by omega)

private theorem quotient_prime {d b : ℕ} (ha : Semi (d * b)) (hd : d.Prime)
    (hb : b ≠ 0) : b.Prime := by
  have h := (cardFactors_mul hd.ne_zero hb).symm.trans ha
  rw [cardFactors_eq_one_iff_prime.mpr hd] at h
  exact cardFactors_eq_one_iff_prime.mp (by omega)

private theorem semi_infinite : (Set.ofPred Semi).Infinite := by
  have h := Nat.infinite_setOfPred_prime.image (f := fun p : ℕ => 2 * p)
    (by
      intro x _ y _ h
      change 2 * x = 2 * y at h
      omega)
  apply h.mono
  rintro _ ⟨p, hp, rfl⟩
  exact semi_mul Nat.prime_two hp

private theorem spr_pos (n : ℕ) : 0 < spr n := by
  unfold spr
  apply Finset.prod_pos
  intro j _
  have hs : cardFactors (Nat.nth Semi j) = 2 := Nat.nth_mem_of_infinite semi_infinite j
  have hp : 0 < cardFactors (Nat.nth Semi j) := by rw [hs]; decide
  exact Nat.zero_lt_one.trans (cardFactors_pos_iff_one_lt.mp hp)

/-- Every semiprime already included in the prefix is excluded as a divisor. -/
theorem previous_not_dvd {n m j : ℕ} (hj : j < n) (hm : 0 < m)
    (hs : Semi (m + spr n)) : ¬ Nat.nth Semi j ∣ m := by
  intro hd
  have hp : Nat.nth Semi j ∣ spr n := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
  have hu := Nat.le_of_dvd hm hd
  have hsemi := Nat.nth_mem_of_infinite semi_infinite j
  have hlow : 1 < Nat.nth Semi j := cardFactors_pos_iff_one_lt.mp (by omega)
  have hprime := proper_divisor_prime hs (dvd_add hd hp) hlow (by have := spr_pos n; omega)
  have he := cardFactors_eq_one_iff_prime.mpr hprime
  omega

private theorem nth_intro {j d : ℕ} (hd : Semi d) (hprev : ∀ k < j, Nat.nth Semi k < d)
    (hmin : ∀ x < d, Semi x → ¬ ∀ k < j, Nat.nth Semi k < x) : Nat.nth Semi j = d := by
  rw [Nat.nth_eq_sInf]
  have h : IsLeast {x | Semi x ∧ ∀ k < j, Nat.nth Semi k < x} d := by
    refine ⟨⟨hd, hprev⟩, ?_⟩
    intro x hx
    exact le_of_not_gt (fun hlt => hmin x hlt hx.1 hx.2)
  exact h.csInf_eq

private theorem nth0 : Nat.nth Semi 0 = 4 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · omega
  · intro x hx hs _
    interval_cases x <;> revert hs <;> decide +kernel

private theorem nth1 : Nat.nth Semi 1 = 6 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    simp [nth0]
  · intro x hx hs hprev
    have hlow := hprev 0 (by decide)
    rw [nth0] at hlow
    have hx5 : x = 5 := by omega
    subst x
    exact (by decide +kernel : ¬ Semi 5) hs

private theorem nth2 : Nat.nth Semi 2 = 9 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1]
  · intro x hx hs hprev
    have hlow := hprev 1 (by decide)
    rw [nth1] at hlow
    interval_cases x <;> revert hs <;> decide +kernel

private theorem nth3 : Nat.nth Semi 3 = 10 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2]
  · intro x hx hs hprev
    have hlow := hprev 2 (by decide)
    rw [nth2] at hlow
    omega

private theorem nth4 : Nat.nth Semi 4 = 14 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3]
  · intro x hx hs hprev
    have hlow := hprev 3 (by decide)
    rw [nth3] at hlow
    interval_cases x <;> revert hs <;> decide +kernel

private theorem nth5 : Nat.nth Semi 5 = 15 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4]
  · intro x hx hs hprev
    have hlow := hprev 4 (by decide)
    rw [nth4] at hlow
    omega

private theorem nth6 : Nat.nth Semi 6 = 21 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4, nth5]
  · intro x hx hs hprev
    have hlow := hprev 5 (by decide)
    rw [nth5] at hlow
    interval_cases x <;> revert hs <;> decide +kernel

private theorem nth7 : Nat.nth Semi 7 = 22 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4, nth5, nth6]
  · intro x hx hs hprev
    have hlow := hprev 6 (by decide)
    rw [nth6] at hlow
    omega

private theorem nth8 : Nat.nth Semi 8 = 25 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4, nth5, nth6, nth7]
  · intro x hx hs hprev
    have hlow := hprev 7 (by decide)
    rw [nth7] at hlow
    interval_cases x <;> revert hs <;> decide +kernel

private theorem nth9 : Nat.nth Semi 9 = 26 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4, nth5, nth6, nth7, nth8]
  · intro x hx hs hprev
    have hlow := hprev 8 (by decide)
    rw [nth8] at hlow
    omega

private theorem nth10 : Nat.nth Semi 10 = 33 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4, nth5, nth6, nth7, nth8, nth9]
  · intro x hx hs hprev
    have hlow := hprev 9 (by decide)
    rw [nth9] at hlow
    interval_cases x <;> revert hs <;> decide +kernel

private theorem nth11 : Nat.nth Semi 11 = 34 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4, nth5, nth6, nth7, nth8, nth9, nth10]
  · intro x hx hs hprev
    have hlow := hprev 10 (by decide)
    rw [nth10] at hlow
    omega

private theorem nth12 : Nat.nth Semi 12 = 35 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4, nth5, nth6, nth7, nth8, nth9, nth10, nth11]
  · intro x hx hs hprev
    have hlow := hprev 11 (by decide)
    rw [nth11] at hlow
    omega

private theorem nth13 : Nat.nth Semi 13 = 38 := by
  refine nth_intro (by decide +kernel) ?_ ?_
  · intro k hk
    interval_cases k <;> simp [nth0, nth1, nth2, nth3, nth4, nth5, nth6, nth7, nth8, nth9, nth10, nth11, nth12]
  · intro x hx hs hprev
    have hlow := hprev 12 (by decide)
    rw [nth12] at hlow
    interval_cases x <;> revert hs <;> decide +kernel

private theorem spr_succ (n : ℕ) : spr (n + 1) = spr n * Nat.nth Semi n :=
  Finset.prod_range_succ _ _

private theorem finite_row {n N c p q m : ℕ} (hN : spr n = N) (hc : 1 < c)
    (hp : p.Prime) (hq : q.Prime) (he : c + N = p * q)
    (hcert : ∀ j ∈ Finset.Icc 2 c, j.Prime ∨ ∃ d ∈ Finset.Icc 2 c,
      Semi d ∧ d ∣ j ∧ d ∣ N)
    (hm : IsLeast {j : ℕ | 1 < j ∧ Semi (j + spr n)} m) : m.Prime := by
  have hw : c ∈ {j : ℕ | 1 < j ∧ Semi (j + spr n)} := by
    refine ⟨hc, ?_⟩
    rw [hN, he]
    exact semi_mul hp hq
  have hm2 : 1 < m := hm.1.1
  have hmc : m ≤ c := hm.2 hw
  obtain hp' | ⟨d, hd, hsd, hdm, hdN⟩ := hcert m (Finset.mem_Icc.mpr ⟨hm2, hmc⟩)
  · exact hp'
  · have hdlo := (Finset.mem_Icc.mp hd).1
    have huv := Nat.le_of_dvd (by omega : 0 < m) hdm
    have hds : d ∣ spr n := hN.symm ▸ hdN
    have hdp := proper_divisor_prime hm.1.2 (dvd_add hdm hds) (by omega)
      (by have := spr_pos n; omega)
    have heq := cardFactors_eq_one_iff_prime.mpr hdp
    omega

-- Modular powering and Lucas certification follow the checked A076980 reduction.
private def pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      let b := pm m a f (e / 2)
      if e % 2 = 1 then (b * b % m) * a % m else b * b % m

private theorem pm_spec (m a : ℕ) : ∀ f e, e < 2 ^ f → pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst e; simp [pm]
  | succ f ih =>
    intro e he
    simp only [pm]
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [ih _ h2]
    split_ifs with h0 h1
    · subst e; simp
    · rw [← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ]
      congr 1; congr 1; omega
    · rw [← Nat.mul_mod, ← pow_add]
      congr 1; congr 1; omega

private def lucasTest (p a : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 64) && (pm p a 64 (p - 1) == 1) &&
    ((xs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    xs.all (fun x => pm p a 64 ((p - 1) / x.1) != 1)

private theorem cast_pow_eq_one {p : ℕ} (hp : 1 < p) (a e : ℕ) :
    (a : ZMod p) ^ e = 1 ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

private theorem certify (p a : ℕ) (xs : List (ℕ × ℕ)) (h : lucasTest p a xs = true)
    (hprime : ∀ q ∈ xs.map Prod.fst, q.Prime) : p.Prime := by
  simp only [lucasTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hp, hpbound⟩, ha⟩, hprod⟩, hall⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [cast_pow_eq_one hp, ← pm_spec p a 64 _ (by omega)]
    exact ha
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨_, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxprime := hprime _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqy)
    subst q
    rw [ne_eq, cast_pow_eq_one hp, ← pm_spec p a 64 _ ((Nat.div_le_self _ _).trans_lt (by omega))]
    exact hall x hx

private theorem prime109 : Nat.Prime 109 := by
  refine certify 109 6 [(2, 2), (3, 3)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · decide +kernel

private theorem prime433 : Nat.Prime 433 := by
  refine certify 433 5 [(2, 4), (3, 3)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · decide +kernel

private theorem prime15121 : Nat.Prime 15121 := by
  refine certify 15121 11 [(2, 4), (3, 3), (5, 1), (7, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime151201 : Nat.Prime 151201 := by
  refine certify 151201 17 [(2, 5), (3, 3), (5, 2), (7, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime360779 : Nat.Prime 360779 := by
  refine certify 360779 2 [(2, 1), (11, 1), (23, 2), (31, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime9439 : Nat.Prime 9439 := by
  refine certify 9439 22 [(2, 1), (3, 1), (11, 2), (13, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime377561 : Nat.Prime 377561 := by
  refine certify 377561 3 [(2, 3), (5, 1), (9439, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact prime9439

private theorem prime4762801 : Nat.Prime 4762801 := by
  refine certify 4762801 23 [(2, 4), (3, 5), (5, 2), (7, 2)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime29937601 : Nat.Prime 29937601 := by
  refine certify 29937601 13 [(2, 6), (3, 5), (5, 2), (7, 1), (11, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime283 : Nat.Prime 283 := by
  refine certify 283 3 [(2, 1), (3, 1), (47, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime11321 : Nat.Prime 11321 := by
  refine certify 11321 3 [(2, 3), (5, 1), (283, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact prime283

private theorem prime37563079 : Nat.Prime 37563079 := by
  refine certify 37563079 3 [(2, 1), (3, 1), (7, 1), (79, 1), (11321, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime11321

private theorem prime241 : Nat.Prime 241 := by
  refine certify 241 7 [(2, 4), (3, 1), (5, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime1231 : Nat.Prime 1231 := by
  refine certify 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime36931 : Nat.Prime 36931 := by
  refine certify 36931 2 [(2, 1), (3, 1), (5, 1), (1231, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime1231

private theorem prime142405937 : Nat.Prime 142405937 := by
  refine certify 142405937 3 [(2, 4), (241, 1), (36931, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · exact prime241
  · exact prime36931

private theorem prime1746360001 : Nat.Prime 1746360001 := by
  refine certify 1746360001 29 [(2, 6), (3, 4), (5, 4), (7, 2), (11, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime408648240001 : Nat.Prime 408648240001 := by
  refine certify 408648240001 29 [(2, 7), (3, 6), (5, 4), (7, 2), (11, 1), (13, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime50944813920001 : Nat.Prime 50944813920001 := by
  refine certify 50944813920001 29 [(2, 8), (3, 5), (5, 4), (7, 2), (11, 2), (13, 1), (17, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime40653961508160001 : Nat.Prime 40653961508160001 := by
  refine certify 40653961508160001 67 [(2, 9), (3, 6), (5, 4), (7, 3), (11, 2), (13, 1), (17, 1), (19, 1)] (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem sprValue0 : spr 0 = 1 := by simp [spr]

private theorem sprValue1 : spr 1 = 4 := by
  change spr (0 + 1) = 4
  rw [spr_succ, sprValue0, nth0]

private theorem sprValue2 : spr 2 = 24 := by
  change spr (1 + 1) = 24
  rw [spr_succ, sprValue1, nth1]

private theorem sprValue3 : spr 3 = 216 := by
  change spr (2 + 1) = 216
  rw [spr_succ, sprValue2, nth2]

private theorem sprValue4 : spr 4 = 2160 := by
  change spr (3 + 1) = 2160
  rw [spr_succ, sprValue3, nth3]

private theorem sprValue5 : spr 5 = 30240 := by
  change spr (4 + 1) = 30240
  rw [spr_succ, sprValue4, nth4]

private theorem sprValue6 : spr 6 = 453600 := by
  change spr (5 + 1) = 453600
  rw [spr_succ, sprValue5, nth5]

private theorem sprValue7 : spr 7 = 9525600 := by
  change spr (6 + 1) = 9525600
  rw [spr_succ, sprValue6, nth6]

private theorem sprValue8 : spr 8 = 209563200 := by
  change spr (7 + 1) = 209563200
  rw [spr_succ, sprValue7, nth7]

private theorem sprValue9 : spr 9 = 5239080000 := by
  change spr (8 + 1) = 5239080000
  rw [spr_succ, sprValue8, nth8]

private theorem sprValue10 : spr 10 = 136216080000 := by
  change spr (9 + 1) = 136216080000
  rw [spr_succ, sprValue9, nth9]

private theorem sprValue11 : spr 11 = 4495130640000 := by
  change spr (10 + 1) = 4495130640000
  rw [spr_succ, sprValue10, nth10]

private theorem sprValue12 : spr 12 = 152834441760000 := by
  change spr (11 + 1) = 152834441760000
  rw [spr_succ, sprValue11, nth11]

private theorem sprValue13 : spr 13 = 5349205461600000 := by
  change spr (12 + 1) = 5349205461600000
  rw [spr_succ, sprValue12, nth12]

private theorem sprValue14 : spr 14 = 203269807540800000 := by
  change spr (13 + 1) = 203269807540800000
  rw [spr_succ, sprValue13, nth13]

private theorem finite_prefix {n m : ℕ} (hlo : 1 ≤ n) (hhi : n ≤ 14)
    (hm : IsLeast {j : ℕ | 1 < j ∧ Semi (j + spr n)} m) : m.Prime := by
  interval_cases n
  · refine finite_row (n := 1) (N := 4) (c := 2) (p := 2) (q := 3)
      ?_ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hm
    exact sprValue1
  · refine finite_row (n := 2) (N := 24) (c := 2) (p := 2) (q := 13)
      ?_ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hm
    exact sprValue2
  · refine finite_row (n := 3) (N := 216) (c := 2) (p := 2) (q := 109)
      ?_ (by decide) (by decide) prime109 (by decide) (by decide +kernel) hm
    exact sprValue3
  · refine finite_row (n := 4) (N := 2160) (c := 5) (p := 5) (q := 433)
      ?_ (by decide) (by decide) prime433 (by decide) (by decide +kernel) hm
    exact sprValue4
  · refine finite_row (n := 5) (N := 30240) (c := 2) (p := 2) (q := 15121)
      ?_ (by decide) (by decide) prime15121 (by decide) (by decide +kernel) hm
    exact sprValue5
  · refine finite_row (n := 6) (N := 453600) (c := 3) (p := 3) (q := 151201)
      ?_ (by decide) (by decide) prime151201 (by decide) (by decide +kernel) hm
    exact sprValue6
  · refine finite_row (n := 7) (N := 9525600) (c := 2) (p := 2) (q := 4762801)
      ?_ (by decide) (by decide) prime4762801 (by decide) (by decide +kernel) hm
    exact sprValue7
  · refine finite_row (n := 8) (N := 209563200) (c := 7) (p := 7) (q := 29937601)
      ?_ (by decide) (by decide) prime29937601 (by decide) (by decide +kernel) hm
    exact sprValue8
  · refine finite_row (n := 9) (N := 5239080000) (c := 3) (p := 3) (q := 1746360001)
      ?_ (by decide) (by decide) prime1746360001 (by decide) (by decide +kernel) hm
    exact sprValue9
  · refine finite_row (n := 10) (N := 136216080000) (c := 19) (p := 360779) (q := 377561)
      ?_ (by decide) prime360779 prime377561 (by decide) (by decide +kernel) hm
    exact sprValue10
  · refine finite_row (n := 11) (N := 4495130640000) (c := 11) (p := 11) (q := 408648240001)
      ?_ (by decide) (by decide) prime408648240001 (by decide) (by decide +kernel) hm
    exact sprValue11
  · refine finite_row (n := 12) (N := 152834441760000) (c := 3) (p := 3) (q := 50944813920001)
      ?_ (by decide) (by decide) prime50944813920001 (by decide) (by decide +kernel) hm
    exact sprValue12
  · refine finite_row (n := 13) (N := 5349205461600000) (c := 23) (p := 37563079) (q := 142405937)
      ?_ (by decide) prime37563079 prime142405937 (by decide) (by decide +kernel) hm
    exact sprValue13
  · refine finite_row (n := 14) (N := 203269807540800000) (c := 5) (p := 5) (q := 40653961508160001)
      ?_ (by decide) (by decide) prime40653961508160001 (by decide) (by decide +kernel) hm
    exact sprValue14

/-- The remaining least offsets coprime to the product are prime. -/
def H1 : Prop := ∀ n m : ℕ, 14 < n →
  IsLeast {j : ℕ | 1 < j ∧ Semi (j + spr n)} m → Nat.Coprime m (spr n) → m.Prime

/-- At a nontrivial gcd the semiprime splits into that prime and another prime. -/
def H2 : Prop := ∀ n m p q : ℕ, 14 < n →
  IsLeast {j : ℕ | 1 < j ∧ Semi (j + spr n)} m →
  p = m.gcd (spr n) → p.Prime → q.Prime → m + spr n = p * q → m.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226525.main := by
  intro h₁ h₂ n m hn hm
  by_cases hb : n ≤ 14
  · exact finite_prefix hn hb hm
  by_cases hg : Nat.Coprime m (spr n)
  · exact h₁ n m (by omega) hm hg
  let p := m.gcd (spr n)
  have hm2 : 1 < m := hm.1.1
  have hpD : p ∣ m := Nat.gcd_dvd_left _ _
  have hpN : p ∣ spr n := Nat.gcd_dvd_right _ _
  have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hpD (by omega)
  have hp1 : p ≠ 1 := hg
  have hA : Semi (m + spr n) := hm.1.2
  have hN := spr_pos n
  have hpM := Nat.le_of_dvd (by omega : 0 < m) hpD
  have hd : p ∣ m + spr n := dvd_add hpD hpN
  have hp := proper_divisor_prime hA hd (by omega) (by omega)
  obtain ⟨q, hq⟩ := hd
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; omega
  exact h₂ n m p q (by omega) hm rfl hp (quotient_prime (hq ▸ hA) hp hq0) hq

end OMA.R_oeis_a226525_R1
