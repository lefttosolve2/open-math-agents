import OMAReductions.R_oeis_a024451_R1_H2_R1

namespace OMA.P_oeis_a024451_R1_H2_R1_H2

open OMA.S_oeis_a024451 (a)

/-! ## Part 1: Exact numerator/denominator recurrence for `a (Nat.count Nat.Prime r)` -/

private noncomputable def denRec : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.nth Nat.Prime k * denRec k

private noncomputable def numRec : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.nth Nat.Prime k * numRec k + denRec k

private theorem nth_prime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private theorem nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem denRec_pos (n : ℕ) : 0 < denRec n := by
  induction n with
  | zero => decide
  | succ n ih => exact mul_pos (nth_prime_prime n).pos ih

private theorem prime_not_dvd_denRec {i n : ℕ} (hi : n ≤ i) :
    ¬ Nat.nth Nat.Prime i ∣ denRec n := by
  induction n with
  | zero => exact (nth_prime_prime i).not_dvd_one
  | succ n ih =>
    rw [denRec, (nth_prime_prime i).dvd_mul]
    push Not
    refine ⟨?_, ih (by omega)⟩
    rw [Nat.prime_dvd_prime_iff_eq (nth_prime_prime i) (nth_prime_prime n)]
    exact (nth_prime_strictMono (show n < i by omega)).ne'

private theorem numRec_coprime_denRec (n : ℕ) : (numRec n).Coprime (denRec n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [numRec, denRec, Nat.coprime_mul_iff_right]
    have hp : (Nat.nth Nat.Prime n).Coprime (denRec n) :=
      (nth_prime_prime n).coprime_iff_not_dvd.mpr (prime_not_dvd_denRec le_rfl)
    constructor
    · rw [add_comm, mul_comm (Nat.nth Nat.Prime n), Nat.coprime_add_mul_right_left]
      exact hp.symm
    · rw [Nat.coprime_add_self_left, Nat.coprime_mul_iff_left]
      exact ⟨hp, ih⟩

private theorem reciprocal_sum_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.nth Nat.Prime i : ℚ)) =
      (numRec n : ℚ) / (denRec n : ℚ) := by
  induction n with
  | zero => simp [numRec, denRec]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, numRec, denRec]
    push_cast
    have hp : (Nat.nth Nat.Prime n : ℚ) ≠ 0 := by exact_mod_cast (nth_prime_prime n).ne_zero
    have hd : (denRec n : ℚ) ≠ 0 := by exact_mod_cast (denRec_pos n).ne'
    (field_simp) <;> ring

private theorem a_eq_numRec (n : ℕ) : a n = numRec n := by
  unfold OMA.S_oeis_a024451.a
  rw [reciprocal_sum_eq]
  have hcop : Nat.Coprime (Int.ofNat (numRec n)).natAbs (Int.ofNat (denRec n)).natAbs := by
    simpa using numRec_coprime_denRec n
  have hpos : 0 < Int.ofNat (denRec n) := Int.natCast_pos.mpr (denRec_pos n)
  have hnum := Rat.num_div_eq_of_coprime hpos hcop
  simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast] using
    congrArg Int.natAbs hnum

private noncomputable def ndUpTo : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | x + 1 =>
    let p := ndUpTo x
    if (x + 1).Prime then ((x + 1) * p.1 + p.2, (x + 1) * p.2) else p

private theorem ndUpTo_eq_numDen (x : ℕ) :
    ndUpTo x = (numRec (Nat.count Nat.Prime (x + 1)), denRec (Nat.count Nat.Prime (x + 1))) := by
  induction x with
  | zero =>
    have hc : Nat.count Nat.Prime 1 = 0 := by
      rw [Nat.count_succ, Nat.count_zero]
      simp [Nat.not_prime_zero]
    rw [hc]
    rfl
  | succ x ih =>
    dsimp only [ndUpTo]
    rw [ih]
    have hc : Nat.count Nat.Prime (x + 1 + 1) =
        Nat.count Nat.Prime (x + 1) + if (x + 1).Prime then 1 else 0 :=
      Nat.count_succ Nat.Prime (x + 1)
    rw [hc]
    by_cases hp : (x + 1).Prime
    · rw [if_pos hp, if_pos hp]
      have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1)) = x + 1 := Nat.nth_count hp
      simp only [numRec, denRec, hnth]
    · rw [if_neg hp, if_neg hp, add_zero]

private theorem a_count_eq_ndUpTo {r : ℕ} (hr : 1 ≤ r) :
    a (Nat.count Nat.Prime r) = (ndUpTo (r - 1)).1 := by
  rw [a_eq_numRec, ndUpTo_eq_numDen (r - 1), Nat.sub_add_cancel hr]

/-! ## Part 2: Fast primality kernel via `P313` and `gcdFuel` -/

private def P313List : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313]

private def P313 : ℕ :=
  26440229206031686623064477657574829069418244107462498479941773409008988992935170332113765872210633604555056844646302921442091

private theorem P313_eq_prod : P313 = P313List.prod := by decide +kernel

private theorem P313List_bounds : ∀ q ∈ P313List, 0 < q ∧ q ≤ 313 := by decide +kernel

private theorem P313_dvd_of_prime :
    ∀ p : Fin 317, p.1.Prime → 13 ≤ p.1 → p.1 ∣ P313 := by
  decide +kernel

private theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
  | x :: l, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hx | hl
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨q, hq, hd⟩ := prime_dvd_list_prod hp l hl
      exact ⟨q, List.mem_cons_of_mem x hq, hd⟩

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | k + 1, x, y => if y == 0 then x else gcdFuel k y (x % y)

private theorem gcdFuel_eq_gcd :
    ∀ m x y : ℕ, y ≤ x → x < 2 ^ m → gcdFuel (2 * m + 1) x y = Nat.gcd x y := by
  intro m
  induction m with
  | zero =>
    intro x y hyx hx
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    rfl
  | succ m ih =>
    intro x y hyx hx
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2]
    unfold gcdFuel
    by_cases hy0 : y = 0
    · subst hy0
      simp
    · simp only [beq_iff_eq, hy0, ↓reduceIte]
      unfold gcdFuel
      by_cases hxy0 : x % y = 0
      · simp only [beq_iff_eq, hxy0, ↓reduceIte]
        rw [Nat.gcd_comm x y, Nat.gcd_rec, hxy0, Nat.gcd_zero_left]
      · simp only [beq_iff_eq, hxy0, ↓reduceIte]
        have hlt : x % y < 2 ^ m := by
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          by_cases h2y : 2 * y ≤ x
          · have := Nat.mod_lt x (Nat.pos_of_ne_zero hy0)
            omega
          · have hsub : x % y = x - y := by
              rw [Nat.mod_eq_sub_mod hyx, Nat.mod_eq_of_lt (by omega)]
            omega
        have hle : y % (x % y) ≤ x % y := (Nat.mod_lt y (Nat.pos_of_ne_zero hxy0)).le
        rw [ih (x % y) (y % (x % y)) hle hlt]
        rw [Nat.gcd_comm (x % y) (y % (x % y)), ← Nat.gcd_rec (x % y) y,
          ← Nat.gcd_rec y x, Nat.gcd_comm]

private theorem isPrime313_iff {n : ℕ}
    (hlo : 313 < n) (hhi : n < 100489)
    (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) (h5 : n % 5 ≠ 0)
    (h7 : n % 7 ≠ 0) (h11 : n % 11 ≠ 0) :
    (gcdFuel 35 n (P313 % n) == 1) = true ↔ n.Prime := by
  have hn_pos : 0 < n := by omega
  have hmod_le : P313 % n ≤ n := (Nat.mod_lt P313 hn_pos).le
  have hlt17 : n < 2 ^ 17 := by omega
  have hgf : gcdFuel 35 n (P313 % n) = Nat.gcd P313 n := by
    have h1 := gcdFuel_eq_gcd 17 n (P313 % n) hmod_le hlt17
    rw [h1, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
  rw [beq_iff_eq, hgf]
  constructor
  · intro hgcd
    by_contra hnp
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hp_lt : p < 317 := by nlinarith
    have hp2 : p ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ hpd))
    have hp3 : p ≠ 3 := fun h => h3 (Nat.mod_eq_zero_of_dvd (h ▸ hpd))
    have hp5 : p ≠ 5 := fun h => h5 (Nat.mod_eq_zero_of_dvd (h ▸ hpd))
    have hp7 : p ≠ 7 := fun h => h7 (Nat.mod_eq_zero_of_dvd (h ▸ hpd))
    have hp11 : p ≠ 11 := fun h => h11 (Nat.mod_eq_zero_of_dvd (h ▸ hpd))
    have hp13 : 13 ≤ p := by
      have hp_ge := hp.two_le
      have hnot : p ≠ 4 ∧ p ≠ 6 ∧ p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 ∧ p ≠ 12 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hp; exact absurd hp (by decide))
      omega
    have hP : p ∣ P313 := P313_dvd_of_prime ⟨p, hp_lt⟩ hp hp13
    have hd1 : p ∣ 1 := hgcd ▸ Nat.dvd_gcd hP hpd
    exact absurd (Nat.le_of_dvd (by decide) hd1) (by have := hp.two_le; omega)
  · intro hp
    have hndvd : ¬ n ∣ P313 := by
      intro hd
      rw [P313_eq_prod] at hd
      obtain ⟨q, hq, hnq⟩ := prime_dvd_list_prod hp P313List hd
      obtain ⟨hq0, hq313⟩ := P313List_bounds q hq
      have := Nat.le_of_dvd hq0 hnq
      omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm

/-! ## Part 3: CPS wheel-30 harmonic checker from `330` to `100020` -/

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).all (fun p => decide (n < p * p) || (n % p != 0))

private theorem isPrimeSmall_iff :
    ∀ n : Fin 331, (isPrimeSmall n.1 = true) ↔ n.1.Prime := by
  decide +kernel

private def ndSmall : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | x + 1 =>
    let p := ndSmall x
    if isPrimeSmall (x + 1) then ((x + 1) * p.1 + p.2, (x + 1) * p.2) else p

private theorem ndSmall_eq : ∀ x : ℕ, x ≤ 330 → ndSmall x = ndUpTo x := by
  intro x
  induction x with
  | zero => intro _; rfl
  | succ x ih =>
    intro hx
    have hprev := ih (by omega)
    have hiff := isPrimeSmall_iff ⟨x + 1, by omega⟩
    dsimp only [ndSmall, ndUpTo]
    rw [hprev]
    by_cases hp : (x + 1).Prime
    · have ht : isPrimeSmall (x + 1) = true := hiff.mpr hp
      rw [if_pos ht, if_pos hp]
    · have hf : isPrimeSmall (x + 1) = false := by
        cases hc : isPrimeSmall (x + 1)
        · rfl
        · exact absurd (hiff.mp hc) hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hp]

private def stepOne (n nu de : ℕ) (cont : ℕ → ℕ → Bool) : Bool :=
  if n % 7 == 0 || n % 11 == 0 then
    cont nu de
  else if gcdFuel 35 n (P313 % n) == 1 then
    if Nat.beq de 0 then false
    else if decide (10000 < n) && decide (n ≤ 100000) && (nu % n == 0) then false
    else if Nat.beq nu 0 && decide (2 < n) then false
    else cont (n * nu + de) (n * de)
  else
    cont nu de

private theorem not_prime_of_mod_small {n p : ℕ} (hp : p.Prime) (hlt : p < n) (hm : n % p = 0) :
    ¬ n.Prime := by
  intro hnp
  rcases (Nat.dvd_prime hnp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h
  · have := hp.two_le; omega
  · omega

private theorem stepOne_sound {n nu de : ℕ} {cont : ℕ → ℕ → Bool}
    (hlo : 313 < n) (hhi : n < 100489)
    (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) (h5 : n % 5 ≠ 0)
    (h : stepOne n nu de cont = true) :
    (n.Prime → 10000 < n → n ≤ 100000 → ¬ n ∣ nu) ∧
    cont (if n.Prime then n * nu + de else nu) (if n.Prime then n * de else de) = true := by
  unfold stepOne at h
  by_cases h711 : n % 7 = 0 ∨ n % 11 = 0
  · have hcond : (n % 7 == 0 || n % 11 == 0) = true := by
      rcases h711 with h7 | h11
      · simp [h7]
      · simp [h11]
    rw [if_pos hcond] at h
    have hnp : ¬ n.Prime := by
      rcases h711 with h7 | h11
      · exact not_prime_of_mod_small (by decide) (by omega) h7
      · exact not_prime_of_mod_small (by decide) (by omega) h11
    rw [if_neg hnp, if_neg hnp]
    exact ⟨fun hp => absurd hp hnp, h⟩
  · have h7 : n % 7 ≠ 0 := fun x => h711 (Or.inl x)
    have h11 : n % 11 ≠ 0 := fun x => h711 (Or.inr x)
    have hcond : (n % 7 == 0 || n % 11 == 0) = false := by
      simp [h7, h11]
    rw [hcond] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hiff := isPrime313_iff hlo hhi h2 h3 h5 h7 h11
    by_cases hp : n.Prime
    · have hgf : (gcdFuel 35 n (P313 % n) == 1) = true := hiff.mpr hp
      rw [if_pos hgf] at h
      rw [if_pos hp, if_pos hp]
      by_cases hde : Nat.beq de 0 = true
      · rw [if_pos hde] at h; exact absurd h (by decide)
      · rw [if_neg hde] at h
        by_cases hbad : (decide (10000 < n) && decide (n ≤ 100000) && (nu % n == 0)) = true
        · rw [if_pos hbad] at h; exact absurd h (by decide)
        · rw [if_neg hbad] at h
          by_cases hnu : (Nat.beq nu 0 && decide (2 < n)) = true
          · rw [if_pos hnu] at h; exact absurd h (by decide)
          · rw [if_neg hnu] at h
            refine ⟨?_, h⟩
            intro _ hgt hle hdvd
            apply hbad
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            exact ⟨⟨hgt, hle⟩, Nat.mod_eq_zero_of_dvd hdvd⟩
    · have hgf : (gcdFuel 35 n (P313 % n) == 1) = false := by
        cases hc : (gcdFuel 35 n (P313 % n) == 1)
        · rfl
        · exact absurd (hiff.mp hc) hp
      rw [hgf] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [if_neg hp, if_neg hp]
      exact ⟨fun h1 => absurd h1 hp, h⟩

private def runHarmonic : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | cnt + 1, k, nu, de =>
    let b := 30 * k
    stepOne (b + 1) nu de fun nu de =>
    stepOne (b + 7) nu de fun nu de =>
    stepOne (b + 11) nu de fun nu de =>
    stepOne (b + 13) nu de fun nu de =>
    stepOne (b + 17) nu de fun nu de =>
    stepOne (b + 19) nu de fun nu de =>
    stepOne (b + 23) nu de fun nu de =>
    stepOne (b + 29) nu de fun nu de =>
    runHarmonic cnt (k + 1) nu de

private theorem ndUpTo_step {m n : ℕ} (h : m = n + 1) :
    ndUpTo m =
      (if m.Prime then m * (ndUpTo n).1 + (ndUpTo n).2 else (ndUpTo n).1,
       if m.Prime then m * (ndUpTo n).2 else (ndUpTo n).2) := by
  subst h
  dsimp only [ndUpTo]
  by_cases hp : (n + 1).Prime
  · simp [hp]
  · simp [hp]

private theorem ndUpTo_skip {m n : ℕ} (h : m = n + 1) (hm : 5 < m)
    (hd : m % 2 = 0 ∨ m % 3 = 0 ∨ m % 5 = 0) :
    ndUpTo m = ndUpTo n := by
  have hnp : ¬ m.Prime := by
    rcases hd with h2 | h3 | h5
    · exact not_prime_of_mod_small (by decide) (by omega) h2
    · exact not_prime_of_mod_small (by decide) (by omega) h3
    · exact not_prime_of_mod_small (by decide) (by omega) h5
  subst h
  dsimp only [ndUpTo]
  rw [if_neg hnp]

private theorem runHarmonic_sound :
    ∀ cnt k : ℕ, 11 ≤ k → k + cnt ≤ 3334 →
      runHarmonic cnt k (ndUpTo (30 * k)).1 (ndUpTo (30 * k)).2 = true →
      ∀ r : ℕ, r.Prime → 30 * k < r → r ≤ 30 * (k + cnt) →
        10000 < r → r ≤ 100000 → ¬ r ∣ (ndUpTo (r - 1)).1 := by
  intro cnt
  induction cnt with
  | zero =>
    intro k _ _ _ r _ h1 h2 _ _
    omega
  | succ c ih =>
    intro k hk1 hk2 hrun
    unfold runHarmonic at hrun
    dsimp only at hrun
    set b := 30 * k
    have s1 := stepOne_sound (by omega : 313 < b + 1) (by omega) (by omega) (by omega) (by omega) hrun
    have eq1_6 : ndUpTo (b + 6) = ndUpTo (b + 1) := by
      rw [ndUpTo_skip (n := b + 5) (by omega) (by omega) (Or.inl (by omega))]
      rw [ndUpTo_skip (n := b + 4) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
      rw [ndUpTo_skip (n := b + 3) (by omega) (by omega) (Or.inl (by omega))]
      rw [ndUpTo_skip (n := b + 2) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
      rw [ndUpTo_skip (n := b + 1) (by omega) (by omega) (Or.inl (by omega))]
    have e1a : (if (b + 1).Prime then (b + 1) * (ndUpTo b).1 + (ndUpTo b).2 else (ndUpTo b).1) = (ndUpTo (b + 6)).1 := by
      rw [eq1_6, ndUpTo_step (m := b + 1) (n := b) rfl]
    have e1b : (if (b + 1).Prime then (b + 1) * (ndUpTo b).2 else (ndUpTo b).2) = (ndUpTo (b + 6)).2 := by
      rw [eq1_6, ndUpTo_step (m := b + 1) (n := b) rfl]
    have h7_in := s1.2
    rw [e1a, e1b] at h7_in
    have s7 := stepOne_sound (by omega : 313 < b + 7) (by omega) (by omega) (by omega) (by omega) h7_in
    have eq7_10 : ndUpTo (b + 10) = ndUpTo (b + 7) := by
      rw [ndUpTo_skip (n := b + 9) (by omega) (by omega) (Or.inl (by omega))]
      rw [ndUpTo_skip (n := b + 8) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
      rw [ndUpTo_skip (n := b + 7) (by omega) (by omega) (Or.inl (by omega))]
    have e7a : (if (b + 7).Prime then (b + 7) * (ndUpTo (b + 6)).1 + (ndUpTo (b + 6)).2 else (ndUpTo (b + 6)).1) = (ndUpTo (b + 10)).1 := by
      rw [eq7_10, ndUpTo_step (m := b + 7) (n := b + 6) rfl]
    have e7b : (if (b + 7).Prime then (b + 7) * (ndUpTo (b + 6)).2 else (ndUpTo (b + 6)).2) = (ndUpTo (b + 10)).2 := by
      rw [eq7_10, ndUpTo_step (m := b + 7) (n := b + 6) rfl]
    have h11_in := s7.2
    rw [e7a, e7b] at h11_in
    have s11 := stepOne_sound (by omega : 313 < b + 11) (by omega) (by omega) (by omega) (by omega) h11_in
    have eq11_12 : ndUpTo (b + 12) = ndUpTo (b + 11) :=
      ndUpTo_skip (n := b + 11) (by omega) (by omega) (Or.inl (by omega))
    have e11a : (if (b + 11).Prime then (b + 11) * (ndUpTo (b + 10)).1 + (ndUpTo (b + 10)).2 else (ndUpTo (b + 10)).1) = (ndUpTo (b + 12)).1 := by
      rw [eq11_12, ndUpTo_step (m := b + 11) (n := b + 10) rfl]
    have e11b : (if (b + 11).Prime then (b + 11) * (ndUpTo (b + 10)).2 else (ndUpTo (b + 10)).2) = (ndUpTo (b + 12)).2 := by
      rw [eq11_12, ndUpTo_step (m := b + 11) (n := b + 10) rfl]
    have h13_in := s11.2
    rw [e11a, e11b] at h13_in
    have s13 := stepOne_sound (by omega : 313 < b + 13) (by omega) (by omega) (by omega) (by omega) h13_in
    have eq13_16 : ndUpTo (b + 16) = ndUpTo (b + 13) := by
      rw [ndUpTo_skip (n := b + 15) (by omega) (by omega) (Or.inl (by omega))]
      rw [ndUpTo_skip (n := b + 14) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
      rw [ndUpTo_skip (n := b + 13) (by omega) (by omega) (Or.inl (by omega))]
    have e13a : (if (b + 13).Prime then (b + 13) * (ndUpTo (b + 12)).1 + (ndUpTo (b + 12)).2 else (ndUpTo (b + 12)).1) = (ndUpTo (b + 16)).1 := by
      rw [eq13_16, ndUpTo_step (m := b + 13) (n := b + 12) rfl]
    have e13b : (if (b + 13).Prime then (b + 13) * (ndUpTo (b + 12)).2 else (ndUpTo (b + 12)).2) = (ndUpTo (b + 16)).2 := by
      rw [eq13_16, ndUpTo_step (m := b + 13) (n := b + 12) rfl]
    have h17_in := s13.2
    rw [e13a, e13b] at h17_in
    have s17 := stepOne_sound (by omega : 313 < b + 17) (by omega) (by omega) (by omega) (by omega) h17_in
    have eq17_18 : ndUpTo (b + 18) = ndUpTo (b + 17) :=
      ndUpTo_skip (n := b + 17) (by omega) (by omega) (Or.inl (by omega))
    have e17a : (if (b + 17).Prime then (b + 17) * (ndUpTo (b + 16)).1 + (ndUpTo (b + 16)).2 else (ndUpTo (b + 16)).1) = (ndUpTo (b + 18)).1 := by
      rw [eq17_18, ndUpTo_step (m := b + 17) (n := b + 16) rfl]
    have e17b : (if (b + 17).Prime then (b + 17) * (ndUpTo (b + 16)).2 else (ndUpTo (b + 16)).2) = (ndUpTo (b + 18)).2 := by
      rw [eq17_18, ndUpTo_step (m := b + 17) (n := b + 16) rfl]
    have h19_in := s17.2
    rw [e17a, e17b] at h19_in
    have s19 := stepOne_sound (by omega : 313 < b + 19) (by omega) (by omega) (by omega) (by omega) h19_in
    have eq19_22 : ndUpTo (b + 22) = ndUpTo (b + 19) := by
      rw [ndUpTo_skip (n := b + 21) (by omega) (by omega) (Or.inl (by omega))]
      rw [ndUpTo_skip (n := b + 20) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
      rw [ndUpTo_skip (n := b + 19) (by omega) (by omega) (Or.inl (by omega))]
    have e19a : (if (b + 19).Prime then (b + 19) * (ndUpTo (b + 18)).1 + (ndUpTo (b + 18)).2 else (ndUpTo (b + 18)).1) = (ndUpTo (b + 22)).1 := by
      rw [eq19_22, ndUpTo_step (m := b + 19) (n := b + 18) rfl]
    have e19b : (if (b + 19).Prime then (b + 19) * (ndUpTo (b + 18)).2 else (ndUpTo (b + 18)).2) = (ndUpTo (b + 22)).2 := by
      rw [eq19_22, ndUpTo_step (m := b + 19) (n := b + 18) rfl]
    have h23_in := s19.2
    rw [e19a, e19b] at h23_in
    have s23 := stepOne_sound (by omega : 313 < b + 23) (by omega) (by omega) (by omega) (by omega) h23_in
    have eq23_28 : ndUpTo (b + 28) = ndUpTo (b + 23) := by
      rw [ndUpTo_skip (n := b + 27) (by omega) (by omega) (Or.inl (by omega))]
      rw [ndUpTo_skip (n := b + 26) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
      rw [ndUpTo_skip (n := b + 25) (by omega) (by omega) (Or.inl (by omega))]
      rw [ndUpTo_skip (n := b + 24) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
      rw [ndUpTo_skip (n := b + 23) (by omega) (by omega) (Or.inl (by omega))]
    have e23a : (if (b + 23).Prime then (b + 23) * (ndUpTo (b + 22)).1 + (ndUpTo (b + 22)).2 else (ndUpTo (b + 22)).1) = (ndUpTo (b + 28)).1 := by
      rw [eq23_28, ndUpTo_step (m := b + 23) (n := b + 22) rfl]
    have e23b : (if (b + 23).Prime then (b + 23) * (ndUpTo (b + 22)).2 else (ndUpTo (b + 22)).2) = (ndUpTo (b + 28)).2 := by
      rw [eq23_28, ndUpTo_step (m := b + 23) (n := b + 22) rfl]
    have h29_in := s23.2
    rw [e23a, e23b] at h29_in
    have s29 := stepOne_sound (by omega : 313 < b + 29) (by omega) (by omega) (by omega) (by omega) h29_in
    have eq29_30 : ndUpTo (30 * (k + 1)) = ndUpTo (b + 29) :=
      ndUpTo_skip (n := b + 29) (by omega) (by omega) (Or.inl (by omega))
    have e29a : (if (b + 29).Prime then (b + 29) * (ndUpTo (b + 28)).1 + (ndUpTo (b + 28)).2 else (ndUpTo (b + 28)).1) = (ndUpTo (30 * (k + 1))).1 := by
      rw [eq29_30, ndUpTo_step (m := b + 29) (n := b + 28) rfl]
    have e29b : (if (b + 29).Prime then (b + 29) * (ndUpTo (b + 28)).2 else (ndUpTo (b + 28)).2) = (ndUpTo (30 * (k + 1))).2 := by
      rw [eq29_30, ndUpTo_step (m := b + 29) (n := b + 28) rfl]
    have hnext := s29.2
    rw [e29a, e29b] at hnext
    intro r hr hgt hle hr10k hr100k
    by_cases hbig : 30 * (k + 1) < r
    · exact ih (k + 1) (by omega) (by omega) hnext r hr hbig (by omega) hr10k hr100k
    · have h2r : r % 2 ≠ 0 := fun h => not_prime_of_mod_small (by decide) (by omega) h hr
      have h3r : r % 3 ≠ 0 := fun h => not_prime_of_mod_small (by decide) (by omega) h hr
      have h5r : r % 5 ≠ 0 := fun h => not_prime_of_mod_small (by decide) (by omega) h hr
      have hcases : r = b + 1 ∨ r = b + 7 ∨ r = b + 11 ∨ r = b + 13 ∨
          r = b + 17 ∨ r = b + 19 ∨ r = b + 23 ∨ r = b + 29 := by
        set d := r - b
        have hd1 : 1 ≤ d := by omega
        have hd30 : d ≤ 30 := by omega
        have hrb : r = 30 * k + d := by omega
        have hrb' : r = b + d := by omega
        interval_cases d <;> omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [Nat.add_sub_cancel] using s1.1 hr hr10k hr100k
      · simpa only [show b + 7 - 1 = b + 6 by omega] using s7.1 hr hr10k hr100k
      · simpa only [show b + 11 - 1 = b + 10 by omega] using s11.1 hr hr10k hr100k
      · simpa only [show b + 13 - 1 = b + 12 by omega] using s13.1 hr hr10k hr100k
      · simpa only [show b + 17 - 1 = b + 16 by omega] using s17.1 hr hr10k hr100k
      · simpa only [show b + 19 - 1 = b + 18 by omega] using s19.1 hr hr10k hr100k
      · simpa only [show b + 23 - 1 = b + 22 by omega] using s23.1 hr hr10k hr100k
      · simpa only [show b + 29 - 1 = b + 28 by omega] using s29.1 hr hr10k hr100k

private theorem harmonic_cert :
    runHarmonic 3323 11 (ndSmall 330).1 (ndSmall 330).2 = true := by
  decide +kernel

private theorem main_H2 : OMA.R_oeis_a024451_R1_H2_R1.H2 := by
  have hcert : runHarmonic 3323 11 (ndUpTo (30 * 11)).1 (ndUpTo (30 * 11)).2 = true := by
    rw [show 30 * 11 = 330 by decide, ← ndSmall_eq 330 le_rfl]
    exact harmonic_cert
  intro r hr hgt hle hdvd
  have hndvd := runHarmonic_sound 3323 11 (by decide) (by decide) hcert r hr (by omega)
    (by omega) hgt hle
  rw [← a_count_eq_ndUpTo (by omega : 1 ≤ r)] at hndvd
  exact absurd hdvd hndvd

end OMA.P_oeis_a024451_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a024451_R1_H2_R1.H2 :=
  OMA.P_oeis_a024451_R1_H2_R1_H2.main_H2
