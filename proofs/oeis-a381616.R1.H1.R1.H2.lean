import OMAReductions.R_oeis_a381616_R1_H1_R1

-- Step oeis-a381616.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a381616.R1.H1.R1
-- Credit: @bdolan02
-- Formal statement by @max-otc (OEIS A381616 / A381019, Gonzalo Martínez);
-- parent reduction oeis-a381616.R1 and structural invariants by @perturbedmuffin;
-- intermediate reduction oeis-a381616.R1.H1.R1 by @ddanila.

/-!
# Twelve-Run Certificate for `oeis-a381616.R1.H1.R1.H2`

Proves `OMA.R_oeis_a381616_R1_H1_R1.H2`: ignoring the `profile` hypothesis through 2000,
unconditionally exhibits maximal prime-run starts in OEIS A381019 for all twelve run lengths
`23, 27, 28, 29, 30, 35, 36, 37, 39, 40, 42, 43`.

1. Reproves the core divisor-closure, prime-order, and composite-bound (`A (k + 1) ≤ k`) invariants
   of `build` and `A` (following `@perturbedmuffin`).
2. Certifies the exact initial 35 terms (`build 35`, ending at the 29th prime `109`).
3. Compresses steps `36..12110` into the 270 composite release events in 27 chunks of 10 events
   (reusing `@bdolan02`'s checked event table with depth-12 `BitTree` balanced union).
4. Verifies all twelve boundary triples `(n, t1, t2)` (including `(43, 3104, 3148)` and
   `(39, 12070, 12110)`), checking both non-link endpoints (`¬ Link t1` and `¬ Link (t2 - 1)`).
-/

namespace OEISA381616H1R1H2

open OMA.S_oeis_a381616

/-! ### Part 0: Direct `Nat.*` bridge lemmas (zero typeclass overhead in kernel `rfl`) -/

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_beq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma nat_beq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]
    intro heq; subst heq
    have ht : Nat.beq a a = true := (nat_beq_true a a).mpr rfl
    rw [h] at ht; cases ht
  · simp [(nat_beq_true a b).mp h]

/-! ### Part 1: Core structural invariants (following @perturbedmuffin) -/

private lemma candidateNonempty (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ ∀ i < min m l.length, Nat.Coprime m (l.getD i 0)}.Nonempty := by
  obtain ⟨p, hpBound, hp⟩ := Nat.exists_infinite_primes (l.sum + 1)
  have hlt (a : ℕ) (ha : a ∈ l) : a < p := by
    have h := List.le_sum_of_mem ha
    omega
  refine ⟨p, hp.pos, fun hm => (Nat.lt_irrefl _) (hlt p hm), ?_⟩
  intro i hi
  have hi' := hi.trans_le (min_le_right p l.length)
  rw [List.getD_eq_getElem _ _ hi']
  have hm := List.getElem_mem hi'
  exact hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt (hlt _ hm)) (Nat.le_of_dvd (hl _ hm) hd))

private lemma buildInvariants (k : ℕ) :
    (∀ a ∈ build k, 0 < a) ∧ ∀ d a : ℕ, a ∈ build k → d ∣ a → d ∈ build k := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    let S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ build k ∧
      ∀ i < min m (build k).length, Nat.Coprime m ((build k).getD i 0)}
    let m := sInf S
    have hm : m ∈ S := Nat.sInf_mem (candidateNonempty _ ih.1)
    have hbuild : build (k + 1) = m :: build k := rfl
    rw [hbuild]
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hm.1
      · exact ih.1 a ha
    · intro d a ha hd
      rcases List.mem_cons.mp ha with rfl | ha
      · by_cases he : d = m
        · exact List.mem_cons.mpr (.inl he)
        by_cases hu : d ∈ build k
        · exact List.mem_cons.mpr (.inr hu)
        have hlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm.1 hd) he
        exfalso
        have hdS : d ∈ S := by
          refine ⟨Nat.pos_of_dvd_of_pos hd hm.1, hu, ?_⟩
          intro i hi
          exact (hm.2.2 i (hi.trans_le (min_le_min_right _ hlt.le))).of_dvd_left hd
        exact (not_le_of_gt hlt) (Nat.sInf_le hdS)
      · exact List.mem_cons.mpr (.inr (ih.2 d a ha hd))

private lemma unusedPrimeCandidate (k p : ℕ) (hp : p.Prime) (hpu : p ∉ build k) :
    p ∈ {m : ℕ | 0 < m ∧ m ∉ build k ∧
      ∀ i < min m (build k).length, Nat.Coprime m ((build k).getD i 0)} := by
  refine ⟨hp.pos, hpu, ?_⟩
  intro i hi
  have hi' := hi.trans_le (min_le_right p (build k).length)
  rw [List.getD_eq_getElem _ _ hi']
  exact hp.coprime_iff_not_dvd.mpr (fun hd => hpu ((buildInvariants k).2 p _ (List.getElem_mem hi') hd))

private lemma nextGreedyMem (k : ℕ) :
    A (k + 1) ∈ {m : ℕ | 0 < m ∧ m ∉ build k ∧
      ∀ i < min m (build k).length, Nat.Coprime m ((build k).getD i 0)} :=
  Nat.sInf_mem (candidateNonempty _ (buildInvariants k).1)

private lemma buildCons (k : ℕ) : build (k + 1) = A (k + 1) :: build k := rfl

private lemma buildLength (k : ℕ) : (build k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [buildCons, List.length_cons, ih]

private lemma buildNodup (k : ℕ) : (build k).Nodup := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    rw [buildCons, List.nodup_cons]
    exact ⟨(nextGreedyMem k).2.1, ih⟩

private lemma buildLtUnusedPrime (k p : ℕ) (hp : p.Prime) (hpu : p ∉ build k) :
    ∀ m ∈ build k, m < p := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    rw [buildCons] at hpu ⊢
    have hpu' : p ∉ build k := fun hh => hpu (List.mem_cons.mpr (.inr hh))
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have hle : A (k + 1) ≤ p := Nat.sInf_le (unusedPrimeCandidate k p hp hpu')
      exact lt_of_le_of_ne hle (fun h => hpu (List.mem_cons.mpr (.inl h.symm)))
    · exact ih hpu' m hm

private lemma prime_mem_build_of_le (k p : ℕ) (hp : p.Prime) (hpk : p ≤ k) : p ∈ build k := by
  by_contra hpu
  have hsub : (build k).toFinset ⊆ Finset.Ico 1 p := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_Ico.mpr ⟨(buildInvariants k).1 x hx, buildLtUnusedPrime k p hp hpu x hx⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (buildNodup k), buildLength, Nat.card_Ico] at hcard
  have hp_pos : 0 < p := hp.pos
  omega

private lemma linkIffPrimePair (k : ℕ) : Link (k + 1) ↔ (A (k + 1)).Prime ∧ (A (k + 2)).Prime := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
  rintro ⟨hp, hr⟩
  have hpu := (nextGreedyMem k).2.1
  have hru := (nextGreedyMem (k + 1)).2.1
  have hpmem : A (k + 1) ∈ build (k + 1) := by rw [buildCons]; simp
  refine ⟨hp, hr, buildLtUnusedPrime (k + 1) _ hr hru _ hpmem, ?_⟩
  intro q hpq hqr hq
  have hqu : q ∉ build (k + 1) := by
    rw [buildCons]
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact (lt_irrefl _) hpq
    · exact (not_lt_of_ge hpq.le) (buildLtUnusedPrime k _ hp hpu _ h)
  exact (not_le_of_gt hqr) (Nat.sInf_le (unusedPrimeCandidate (k + 1) q hq hqu))

private lemma compositeStepLe (k : ℕ) (ha : 1 < A (k + 1)) (hnp : ¬ (A (k + 1)).Prime) :
    A (k + 1) ≤ k := by
  by_contra! hk
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ha.ne'
  have hpne : p ≠ A (k + 1) := fun he => hnp (he ▸ hp)
  have hm : A (k + 1) ∈ build (k + 1) := by rw [buildCons]; simp
  have hpMem := (buildInvariants (k + 1)).2 p _ hm hpd
  rw [buildCons] at hpMem
  have hpOld := (List.mem_cons.mp hpMem).resolve_left hpne
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpOld
  have hik : i < min (A (k + 1)) (build k).length := lt_min
    (hi.trans_le (by rw [buildLength]; exact hk.le)) hi
  have hcop := (nextGreedyMem k).2.2 i hik
  rw [List.getD_eq_getElem _ _ hi, he] at hcop
  exact hp.coprime_iff_not_dvd.mp hcop.symm hpd

private lemma buildGetAt (k s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    (build k).getD (k - s) 0 = A s := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : s = k + 1
    · subst heq
      rw [Nat.sub_self, buildCons, List.getD_cons_zero]
    · have hle : s ≤ k := by omega
      rw [show k + 1 - s = (k - s) + 1 by omega, buildCons, List.getD_cons_succ]
      exact ih hle

private lemma one_mem_build (k : ℕ) (hk : 1 ≤ k) : 1 ∈ build k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hmin : A 1 ≤ 1 := Nat.sInf_le (show (1 : ℕ) ∈ {m : ℕ | 0 < m ∧ m ∉ build 0 ∧
        ∀ i < min m (build 0).length, Nat.Coprime m ((build 0).getD i 0)} by simp [build])
      have hp : 0 < A 1 := (nextGreedyMem 0).1
      have ha : A 1 = 1 := by omega
      rw [buildCons, ha]; simp
    | succ k =>
      rw [buildCons]
      exact List.mem_cons_of_mem _ (ih (by omega))

/-! ### Part 2: Binary-split range checker (O(log N) stack depth) -/

private def allRangeFuel : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, len, f => if Nat.beq len 0 then true else f lo
  | fuel + 1, lo, len, f =>
    if Nat.ble len 1 then (if Nat.beq len 0 then true else f lo)
    else
      let half := Nat.div len 2
      allRangeFuel fuel lo half f && allRangeFuel fuel (Nat.add lo half) (Nat.sub len half) f

private lemma allRangeFuel_spec :
    ∀ (fuel lo len : ℕ) (f : ℕ → Bool),
      len ≤ 2 ^ fuel →
      allRangeFuel fuel lo len f = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, f, hlen, h, x, hlo, hhi => by
    have h1 : len = 1 := by omega
    subst h1
    have hx : x = lo := by omega
    subst hx
    simpa [allRangeFuel] using h
  | fuel + 1, lo, len, f, hlen, h, x, hlo, hhi => by
    unfold allRangeFuel at h
    by_cases hle1 : len ≤ 1
    · simp only [Nat.ble_eq, hle1, ↓reduceIte] at h
      have h1 : len = 1 := by omega
      subst h1
      have hx : x = lo := by omega
      subst hx
      simpa using h
    · simp only [Nat.ble_eq, hle1, ↓reduceIte, Bool.and_eq_true, nat_div_eq, nat_add_eq, nat_sub_eq] at h
      have hhalf1 : len / 2 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hhalf2 : len - len / 2 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      by_cases hx : x < lo + len / 2
      · exact allRangeFuel_spec fuel lo (len / 2) f hhalf1 h.1 x hlo hx
      · exact allRangeFuel_spec fuel (lo + len / 2) (len - len / 2) f hhalf2 h.2 x (by omega) (by omega)

/-! ### Part 3: Exact prefix 1..35 certification -/

private def isCandBool (l : List ℕ) (m : ℕ) : Bool :=
  Nat.ble 1 m && !l.elem m && (l.take m).all (fun x => Nat.beq (Nat.gcd m x) 1)

private lemma isCandBool_iff (l : List ℕ) (m : ℕ) :
    isCandBool l m = true ↔
      0 < m ∧ m ∉ l ∧ ∀ i < min m l.length, Nat.Coprime m (l.getD i 0) := by
  simp only [isCandBool, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq,
    List.elem_eq_mem, decide_eq_false_iff_not, List.all_eq_true, nat_beq_true]
  constructor
  · rintro ⟨⟨hm1, hnot⟩, hall⟩
    refine ⟨by omega, hnot, ?_⟩
    intro i hi
    have hi_len : i < l.length := hi.trans_le (min_le_right _ _)
    have hi_take : i < (l.take m).length := by simp [hi]
    have hmem : (l.take m)[i] ∈ l.take m := List.getElem_mem hi_take
    have hcop := hall _ hmem
    rw [List.getElem_take] at hcop
    rw [List.getD_eq_getElem _ _ hi_len]
    exact hcop
  · rintro ⟨hm0, hnot, hall⟩
    refine ⟨⟨by omega, hnot⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hi
    rw [List.getElem_take]
    have hi_len : i < l.length := hi.trans_le (min_le_right _ _)
    have hcop := hall i hi
    rw [List.getD_eq_getElem _ _ hi_len] at hcop
    exact hcop

private def checkNext (l : List ℕ) (m : ℕ) : Bool :=
  Nat.ble m 128 && isCandBool l m && allRangeFuel 7 0 m (fun y => !isCandBool l y)

private def checkPrefix : List ℕ → Bool
  | [] => true
  | m :: rest => checkNext rest m && checkPrefix rest

private lemma build_eq_of_checkPrefix : ∀ l : List ℕ, checkPrefix l = true → build l.length = l
  | [], _ => rfl
  | m :: rest, h => by
    simp only [checkPrefix, checkNext, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hm128, hcand⟩, hnone⟩, hrest⟩
    have ih : build rest.length = rest := build_eq_of_checkPrefix rest hrest
    rw [List.length_cons, buildCons, ih]
    congr 1
    have hSm : m ∈ {x : ℕ | 0 < x ∧ x ∉ build rest.length ∧
        ∀ i < min x (build rest.length).length, Nat.Coprime x ((build rest.length).getD i 0)} := by
      rw [ih]; exact (isCandBool_iff rest m).mp hcand
    have hle : A (rest.length + 1) ≤ m := Nat.sInf_le hSm
    have hge : m ≤ A (rest.length + 1) := by
      by_contra! hlt
      have hmem := nextGreedyMem rest.length
      rw [ih] at hmem
      have htrue : isCandBool rest (A (rest.length + 1)) = true := (isCandBool_iff rest _).mpr hmem
      have hfalse := allRangeFuel_spec 7 0 m (fun y => !isCandBool rest y) (by norm_num; omega) hnone
        (A (rest.length + 1)) (Nat.zero_le _) (by omega)
      simp [htrue] at hfalse
    omega

private def prefix35 : List ℕ :=
  [109, 107, 103, 101, 97, 25, 89, 83, 79, 73, 71, 67, 6, 61, 59, 53, 47, 43, 41, 8, 37, 31, 9, 29, 23, 19, 17, 13, 4, 11, 7, 5, 3, 2, 1]

private lemma build_35 : build 35 = prefix35 :=
  build_eq_of_checkPrefix prefix35 rfl

private lemma A_of_le_35 {s : ℕ} (hs1 : 1 ≤ s) (hs35 : s ≤ 35) :
    A s = prefix35.getD (35 - s) 0 := by
  rw [← build_35, buildGetAt 35 s hs1 hs35]

/-! ### Part 4: Compressed 270-event prime-gap certificate up to step 12,110 -/

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private lemma prime_of_mem_smallPrimes {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma mem_smallPrimes_of_prime_le_109 {p : ℕ} (hp : p.Prime) (hle : p ≤ 109) :
    p ∈ smallPrimes := by
  have hcheck : allRangeFuel 7 0 110 (fun x =>
      !Nat.ble 2 x || Nat.beq (Nat.mod x 2) 0 || Nat.beq (Nat.mod x 3) 0 ||
      Nat.beq (Nat.mod x 5) 0 || Nat.beq (Nat.mod x 7) 0 || smallPrimes.elem x) = true := rfl
  by_cases hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7
  · rcases hsmall with rfl | rfl | rfl | rfl <;> decide
  · have h := allRangeFuel_spec 7 0 110 _ (by norm_num) hcheck p (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', nat_mod_eq, nat_beq_true,
      List.elem_eq_mem, decide_eq_true_eq] at h
    have hp2 : 2 ≤ p := hp.two_le
    have hnd2 : p % 2 ≠ 0 := fun hd => hsmall (.inl ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hd)))
    have hnd3 : p % 3 ≠ 0 := fun hd => hsmall (.inr (.inl ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hd))))
    have hnd5 : p % 5 ≠ 0 := fun hd => hsmall (.inr (.inr (.inl ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hd)))))
    have hnd7 : p % 7 ≠ 0 := fun hd => hsmall (.inr (.inr (.inr ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hd)))))
    rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · exact absurd (Nat.ble_eq.mpr hp2) (by simp [h1])
    · exact absurd h2 hnd2
    · exact absurd h3 hnd3
    · exact absurd h4 hnd5
    · exact absurd h5 hnd7
    · exact h6

private def stripPrime : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | fuel + 1, p, x =>
    if Nat.beq (Nat.mod x p) 0 then stripPrime fuel p (Nat.div x p) else x

private def stripPrimes : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => stripPrimes ps (stripPrime 14 p x)

private lemma dvd_stripPrime_of_ne {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) :
    ∀ (fuel x : ℕ), q ∣ x → q ∣ stripPrime fuel p x
  | 0, _, h => h
  | fuel + 1, x, h => by
    unfold stripPrime
    by_cases hmod : x % p = 0
    · simp only [nat_mod_eq, nat_div_eq, nat_beq_true, hmod, ↓reduceIte]
      have hdiv : p * (x / p) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hmul : q ∣ p * (x / p) := hdiv.symm ▸ h
      rcases hq.dvd_mul.mp hmul with hqp | hqx
      · exact absurd ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm hne
      · exact dvd_stripPrime_of_ne hq hp hne fuel (x / p) hqx
    · simp only [nat_mod_eq, nat_beq_true, hmod, ↓reduceIte]
      exact h

private lemma mem_of_stripPrimes_eq_one {q : ℕ} (hq : q.Prime) :
    ∀ (ps : List ℕ) (x : ℕ), (∀ p ∈ ps, p.Prime) → q ∣ x → stripPrimes ps x = 1 → q ∈ ps
  | [], x, _, hd, h1 => by subst h1; exact absurd hd hq.not_dvd_one
  | p :: ps, x, hps, hd, h1 => by
    by_cases hqp : q = p
    · exact hqp ▸ List.mem_cons_self ..
    · apply List.mem_cons_of_mem
      have hp : p.Prime := hps p (List.mem_cons_self ..)
      exact mem_of_stripPrimes_eq_one hq ps (stripPrime 14 p x)
        (fun r hr => hps r (List.mem_cons_of_mem _ hr))
        (dvd_stripPrime_of_ne hq hp hqp 14 x hd) h1

/-! #### Depth-12 BitTree with balanced union for O(1) composite membership -/

private inductive BitTree
  | leaf (b : Bool)
  | node (l r : BitTree)

private def BitTree.empty : ℕ → BitTree
  | 0 => .leaf false
  | d + 1 => let t := BitTree.empty d; .node t t

private def BitTree.get : ℕ → BitTree → ℕ → Bool
  | 0, .leaf b, _ => b
  | 0, .node _ _, _ => false
  | _ + 1, .leaf b, _ => b
  | d + 1, .node l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then BitTree.get d l (Nat.div idx 2)
    else BitTree.get d r (Nat.div idx 2)

private def BitTree.set : ℕ → BitTree → ℕ → BitTree
  | 0, _, _ => .leaf true
  | d + 1, .leaf b, idx =>
    let half := .leaf b
    if Nat.beq (Nat.mod idx 2) 0 then .node (BitTree.set d half (Nat.div idx 2)) half
    else .node half (BitTree.set d half (Nat.div idx 2))
  | d + 1, .node l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then .node (BitTree.set d l (Nat.div idx 2)) r
    else .node l (BitTree.set d r (Nat.div idx 2))

private def BitTree.union : BitTree → BitTree → BitTree
  | .leaf true, _ => .leaf true
  | _, .leaf true => .leaf true
  | .leaf false, t => t
  | t, .leaf false => t
  | .node l1 r1, .node l2 r2 => .node (BitTree.union l1 l2) (BitTree.union r1 r2)

private lemma BitTree.get_empty : ∀ (d x : ℕ), BitTree.get d (BitTree.empty d) x = false
  | 0, _ => rfl
  | d + 1, x => by
    unfold BitTree.empty BitTree.get
    split <;> exact BitTree.get_empty d (x / 2)

private lemma BitTree.get_leaf : ∀ (d : ℕ) (b : Bool) (x : ℕ), BitTree.get d (.leaf b) x = b
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

private lemma BitTree.get_union :
    ∀ (d : ℕ) (t1 t2 : BitTree) (x : ℕ),
      BitTree.get d (BitTree.union t1 t2) x = (BitTree.get d t1 x || BitTree.get d t2 x)
  | _, .leaf true, _, _ => by simp [BitTree.union, BitTree.get_leaf]
  | _, .leaf false, .leaf b, _ => by cases b <;> simp [BitTree.union, BitTree.get_leaf]
  | _, .leaf false, .node _ _, _ => by simp [BitTree.union, BitTree.get_leaf]
  | _, .node _ _, .leaf true, _ => by simp [BitTree.union, BitTree.get_leaf]
  | _, .node _ _, .leaf false, _ => by simp [BitTree.union, BitTree.get_leaf]
  | 0, .node _ _, .node _ _, _ => rfl
  | d + 1, .node l1 r1, .node l2 r2, x => by
    unfold BitTree.union BitTree.get
    split <;> exact BitTree.get_union d _ _ (Nat.div x 2)

private lemma BitTree.get_set :
    ∀ (d : ℕ) (t : BitTree) (idx x : ℕ),
      idx < 2 ^ d → x < 2 ^ d →
      BitTree.get d (BitTree.set d t idx) x = (decide (x = idx) || BitTree.get d t x)
  | 0, _, idx, x, hidx, hx => by
    have h1 : idx = 0 := by omega
    have h2 : x = 0 := by omega
    subst h1; subst h2; rfl
  | d + 1, .leaf b, idx, x, hidx, hx => by
    have hidx' : idx / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hx' : x / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    unfold BitTree.set
    by_cases hi : idx % 2 = 0 <;> by_cases hx2 : x % 2 = 0
    · simp only [nat_mod_eq, nat_div_eq, nat_beq_true, hi, ↓reduceIte, BitTree.get, hx2]
      rw [BitTree.get_set d (.leaf b) (idx / 2) (x / 2) hidx' hx', BitTree.get_leaf]
      have heq : (x / 2 = idx / 2) ↔ (x = idx) := by omega
      simp [heq]
    · simp only [nat_mod_eq, nat_beq_true, hi, ↓reduceIte, BitTree.get, hx2, BitTree.get_leaf]
      have hne : x ≠ idx := by omega
      simp [hne]
    · simp only [nat_mod_eq, nat_beq_true, hi, ↓reduceIte, BitTree.get, hx2, BitTree.get_leaf]
      have hne : x ≠ idx := by omega
      simp [hne]
    · simp only [nat_mod_eq, nat_div_eq, nat_beq_true, hi, ↓reduceIte, BitTree.get, hx2]
      rw [BitTree.get_set d (.leaf b) (idx / 2) (x / 2) hidx' hx', BitTree.get_leaf]
      have heq : (x / 2 = idx / 2) ↔ (x = idx) := by omega
      simp [heq]
  | d + 1, .node l r, idx, x, hidx, hx => by
    have hidx' : idx / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hx' : x / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    unfold BitTree.set
    by_cases hi : idx % 2 = 0 <;> by_cases hx2 : x % 2 = 0
    · simp only [nat_mod_eq, nat_div_eq, nat_beq_true, hi, ↓reduceIte, BitTree.get, hx2]
      rw [BitTree.get_set d l (idx / 2) (x / 2) hidx' hx']
      have heq : (x / 2 = idx / 2) ↔ (x = idx) := by omega
      simp [heq]
    · simp only [nat_mod_eq, nat_beq_true, hi, ↓reduceIte, BitTree.get, hx2]
      have hne : x ≠ idx := by omega
      simp [hne]
    · simp only [nat_mod_eq, nat_beq_true, hi, ↓reduceIte, BitTree.get, hx2]
      have hne : x ≠ idx := by omega
      simp [hne]
    · simp only [nat_mod_eq, nat_div_eq, nat_beq_true, hi, ↓reduceIte, BitTree.get, hx2]
      rw [BitTree.get_set d r (idx / 2) (x / 2) hidx' hx']
      have heq : (x / 2 = idx / 2) ↔ (x = idx) := by omega
      simp [heq]

private structure UsedSet where
  tree : BitTree
  big : List ℕ

private def UsedSet.empty : UsedSet := ⟨BitTree.empty 12, []⟩

private def UsedSet.mem (u : UsedSet) (m : ℕ) : Bool :=
  if Nat.ble 4096 m then u.big.elem m else BitTree.get 12 u.tree m

private def UsedSet.insert (u : UsedSet) (m : ℕ) : UsedSet :=
  if Nat.ble 4096 m then ⟨u.tree, m :: u.big⟩ else ⟨BitTree.set 12 u.tree m, u.big⟩

private def UsedSet.union (a b : UsedSet) : UsedSet :=
  ⟨BitTree.union a.tree b.tree, a.big ++ b.big⟩

private lemma UsedSet.mem_empty (m : ℕ) : UsedSet.empty.mem m = false := by
  unfold UsedSet.mem UsedSet.empty
  split
  · rfl
  · exact BitTree.get_empty 12 m

private lemma UsedSet.mem_union (a b : UsedSet) (m : ℕ) :
    (a.union b).mem m = (a.mem m || b.mem m) := by
  unfold UsedSet.union UsedSet.mem
  by_cases hm : 4096 ≤ m
  · simp [Nat.ble_eq, hm]
  · simp only [Nat.ble_eq, hm, ↓reduceIte]
    exact BitTree.get_union 12 a.tree b.tree m

private lemma UsedSet.mem_insert (u : UsedSet) (c m : ℕ) :
    (u.insert c).mem m = (decide (m = c) || u.mem m) := by
  unfold UsedSet.insert UsedSet.mem
  by_cases hc : 4096 ≤ c <;> by_cases hm : 4096 ≤ m
  · simp [Nat.ble_eq, hc, hm]
  · have hne : m ≠ c := by omega
    simp [Nat.ble_eq, hc, hm, hne]
  · have hne : m ≠ c := by omega
    simp [Nat.ble_eq, hc, hm, hne]
  · simp only [Nat.ble_eq, hc, hm, ↓reduceIte]
    exact BitTree.get_set 12 u.tree c m (by norm_num; omega) (by norm_num; omega)

private def UsedSet.insertList : UsedSet → List ℕ → UsedSet
  | u, [] => u
  | u, c :: cs => UsedSet.insertList (u.insert c) cs

private lemma UsedSet.mem_insertList :
    ∀ (cs : List ℕ) (u : UsedSet) (m : ℕ),
      (UsedSet.insertList u cs).mem m = (decide (m ∈ cs) || u.mem m)
  | [], u, m => by simp [UsedSet.insertList]
  | c :: cs, u, m => by
    simp only [UsedSet.insertList, UsedSet.mem_insertList, UsedSet.mem_insert, List.mem_cons]
    by_cases hmc : m = c <;> by_cases hmcs : m ∈ cs <;> simp [hmc, hmcs]

private def UsedSet.ofChunksBalanced : ℕ → List (List ℕ) → UsedSet
  | 0, [] => UsedSet.empty
  | 0, ch :: _ => UsedSet.insertList UsedSet.empty ch
  | fuel + 1, chs =>
    match chs with
    | [] => UsedSet.empty
    | [ch] => UsedSet.insertList UsedSet.empty ch
    | _ =>
      let half := Nat.div chs.length 2
      (UsedSet.ofChunksBalanced fuel (chs.take half)).union
        (UsedSet.ofChunksBalanced fuel (chs.drop half))

private lemma UsedSet.mem_ofChunksBalanced :
    ∀ (fuel : ℕ) (chs : List (List ℕ)) (_hlen : chs.length ≤ 2 ^ fuel) (m : ℕ),
      (UsedSet.ofChunksBalanced fuel chs).mem m = decide (m ∈ chs.flatten)
  | 0, [], _, m => by simp [UsedSet.ofChunksBalanced, UsedSet.mem_empty]
  | 0, [ch], _, m => by
    simp [UsedSet.ofChunksBalanced, UsedSet.mem_insertList, UsedSet.mem_empty]
  | 0, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, [], _, m => by simp [UsedSet.ofChunksBalanced, UsedSet.mem_empty]
  | fuel + 1, [ch], _, m => by
    simp [UsedSet.ofChunksBalanced, UsedSet.mem_insertList, UsedSet.mem_empty]
  | fuel + 1, c1 :: c2 :: rest, hlen, m => by
    unfold UsedSet.ofChunksBalanced
    simp only [UsedSet.mem_union, nat_div_eq]
    set chs := c1 :: c2 :: rest
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
    have ht : (chs.take (chs.length / 2)).length ≤ 2 ^ fuel := by
      rw [List.length_take]; omega
    have hd : (chs.drop (chs.length / 2)).length ≤ 2 ^ fuel := by
      rw [List.length_drop]; omega
    rw [UsedSet.mem_ofChunksBalanced fuel _ ht m, UsedSet.mem_ofChunksBalanced fuel _ hd m]
    have hsplit : chs.flatten = (chs.take (chs.length / 2)).flatten ++ (chs.drop (chs.length / 2)).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [hsplit]
    simp only [List.mem_append]
    by_cases h1 : m ∈ (chs.take (chs.length / 2)).flatten <;>
      by_cases h2 : m ∈ (chs.drop (chs.length / 2)).flatten <;> simp [h1, h2]

/-! #### Event verifier and state invariant -/

private def blockedAt (limit : ℕ) (last : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  last.any (fun qs => Nat.beq (Nat.mod m qs.1) 0 && Nat.ble (Nat.add limit 1) (Nat.add qs.2 m))

private def allBlockedBelow (limit : ℕ) (last : List (ℕ × ℕ)) (used : UsedSet) (upper : ℕ) : Bool :=
  last.all (fun pl =>
    let p := pl.1
    let lp := pl.2
    if Nat.ble lp limit then
      let gap := Nat.sub limit lp
      let hi := if Nat.ble gap upper then gap else upper
      let pp := Nat.mul p p
      if Nat.ble pp hi then
        let len := Nat.add (Nat.sub (Nat.div hi p) p) 1
        Nat.ble len 128 &&
        allRangeFuel 7 p len (fun d =>
          let m := Nat.mul p d
          used.mem m || blockedAt limit last m)
      else true
    else true)

private def checkStep (k : ℕ) (last : List (ℕ × ℕ)) (used : UsedSet) (ev : ℕ × ℕ) : Bool :=
  let t := ev.1
  let c := ev.2
  let k1 := Nat.sub t 1
  Nat.ble (Nat.add k 1) t &&
  Nat.ble t 12110 &&
  Nat.ble 2 c &&
  Nat.ble c k1 &&
  Nat.beq (stripPrimes smallPrimes c) 1 &&
  smallPrimes.any (fun p => Nat.ble (Nat.add p 1) c && Nat.beq (Nat.mod c p) 0) &&
  !used.mem c &&
  last.all (fun qs => !Nat.beq (Nat.mod c qs.1) 0 || Nat.ble (Nat.add qs.2 c) k1) &&
  (if Nat.ble (Nat.add k 1) k1 then allBlockedBelow (Nat.sub k1 1) last used (Nat.sub k1 1) else true) &&
  allBlockedBelow k1 last used (Nat.sub c 1)

private def updateLast (last : List (ℕ × ℕ)) (t c : ℕ) : List (ℕ × ℕ) :=
  last.map (fun qs => (qs.1, if Nat.beq (Nat.mod c qs.1) 0 then t else qs.2))

private def listPairEq : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | (a1, a2) :: xs, (b1, b2) :: ys => Nat.beq a1 b1 && Nat.beq a2 b2 && listPairEq xs ys
  | _, _ => false

private lemma listPairEq_eq_true : ∀ {l1 l2 : List (ℕ × ℕ)}, listPairEq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | (a1, a2) :: xs, (b1, b2) :: ys, h => by
    simp only [listPairEq, Bool.and_eq_true, nat_beq_true] at h
    rcases h with ⟨⟨rfl, rfl⟩, hrest⟩
    rw [listPairEq_eq_true hrest]
  | [], _ :: _, h => by simp [listPairEq] at h
  | _ :: _, [], h => by simp [listPairEq] at h

private def checkChunk : ℕ → List (ℕ × ℕ) → UsedSet → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → Bool
  | k, last, _, [], endK, endLast => Nat.beq k endK && listPairEq last endLast
  | k, last, used, ev :: rest, endK, endLast =>
    checkStep k last used ev &&
    checkChunk ev.1 (updateLast last ev.1 ev.2) (used.insert ev.2) rest endK endLast

private def Inv (k : ℕ) (last : List (ℕ × ℕ)) (used : UsedSet) : Prop :=
  1 ≤ k ∧
  (∀ p ∈ smallPrimes, p ∈ build k) ∧
  (last.map Prod.fst = smallPrimes) ∧
  (∀ p lp, (p, lp) ∈ last →
    1 ≤ lp ∧ lp ≤ k ∧ p ∣ A lp ∧ ∀ s, lp < s → s ≤ k → ¬ (p ∣ A s)) ∧
  (∀ m, 1 < m → ¬ m.Prime → (m ∈ build k ↔ used.mem m = true))

private lemma Inv.congr_used {k : ℕ} {last : List (ℕ × ℕ)} {u1 u2 : UsedSet}
    (h : Inv k last u1) (heq : ∀ m, u1.mem m = u2.mem m) : Inv k last u2 := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, fun m hm1 hmc => by rw [← heq m]; exact h5 m hm1 hmc⟩

private lemma allBlockedBelow_sound {s limit upper : ℕ} {last : List (ℕ × ℕ)} {used : UsedSet}
    (hInv : Inv s last used) (hs_le : s ≤ limit) (hlim_lt : limit < 12110)
    (hcheck : allBlockedBelow limit last used upper = true)
    {m : ℕ} (hm1 : 1 < m) (hm_comp : ¬ m.Prime) (hm_lim : m ≤ limit) (hm_up : m ≤ upper)
    (hm_not : m ∉ build s)
    (hcop : ∀ i < min m (build s).length, Nat.Coprime m ((build s).getD i 0)) : False := by
  rcases hInv with ⟨hs1, _, hkeys, hlast, hused⟩
  have hmem_false : used.mem m = false := by
    cases h : used.mem m
    · rfl
    · exact absurd ((hused m hm1 hm_comp).mpr h) hm_not
  have hno_block : ∀ q lq, (q, lq) ∈ last → q ∣ m → lq + m ≤ limit := by
    intro q lq hql hqm
    have hq_mem : q ∈ smallPrimes := hkeys ▸ List.mem_map.mpr ⟨(q, lq), hql, rfl⟩
    have hq_prime : q.Prime := prime_of_mem_smallPrimes hq_mem
    obtain ⟨hlq1, hlqs, hqA, _⟩ := hlast q lq hql
    by_contra! hgt
    have hi : s - lq < min m (build s).length := by
      rw [buildLength]; omega
    have hcp := hcop (s - lq) hi
    rw [buildGetAt s lq hlq1 hlqs] at hcp
    exact hq_prime.not_dvd_one (hcp ▸ Nat.dvd_gcd hqm hqA)
  set p := m.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hpp_le : p * p ≤ m := by
    have := Nat.minFac_sq_le_self (by omega) hm_comp
    simpa [sq] using this
  have hp_le109 : p ≤ 109 := by
    by_contra! hgt
    have hp113 : 113 ≤ p := by
      by_contra! hlt
      have : p = 110 ∨ p = 111 ∨ p = 112 := by omega
      rcases this with h | h | h <;> (rw [h] at hp_prime; norm_num at hp_prime)
    have : 113 * 113 ≤ p * p := Nat.mul_le_mul hp113 hp113
    omega
  have hp_sp : p ∈ smallPrimes := mem_smallPrimes_of_prime_le_109 hp_prime hp_le109
  rw [← hkeys] at hp_sp
  obtain ⟨⟨p', lp⟩, hpl_mem, hpeq⟩ := List.mem_map.mp hp_sp
  simp only at hpeq
  rw [hpeq] at hpl_mem
  have hlp_le : lp + m ≤ limit := hno_block p lp hpl_mem hp_dvd
  simp only [allBlockedBelow, List.all_eq_true, Nat.ble_eq, nat_sub_eq, nat_mul_eq,
    nat_div_eq, nat_add_eq] at hcheck
  have hrow := hcheck (p, lp) hpl_mem
  have hlp_le_lim : lp ≤ limit := by omega
  simp only [hlp_le_lim, ↓reduceIte] at hrow
  set gap := limit - lp
  set hi := if gap ≤ upper then gap else upper
  have hm_hi : m ≤ hi := by
    dsimp [hi]
    split_ifs <;> omega
  have hpp_hi : p * p ≤ hi := le_trans hpp_le hm_hi
  simp only [hpp_hi, ↓reduceIte, Bool.and_eq_true] at hrow
  rcases hrow with ⟨hlen128, hrange⟩
  set d := m / p
  have hmd : p * d = m := Nat.mul_div_cancel' hp_dvd
  have hd_ge : p ≤ d := by nlinarith
  have hd_le : d ≤ hi / p := by
    rw [Nat.le_div_iff_mul_le hp_prime.pos]
    linarith
  have hlen128' : hi / p - p + 1 ≤ 2 ^ 7 := by
    have hle := Nat.ble_eq.mp hlen128
    omega
  have hres := allRangeFuel_spec 7 p (hi / p - p + 1) _ hlen128' hrange d hd_ge (by omega)
  rw [hmd, hmem_false] at hres
  simp only [Bool.false_or, blockedAt, List.any_eq_true, Bool.and_eq_true, nat_mod_eq,
    nat_beq_true, Nat.ble_eq, nat_add_eq] at hres
  obtain ⟨⟨q, lq⟩, hql_mem, hqm_mod, hgt⟩ := hres
  have hle := hno_block q lq hql_mem (Nat.dvd_of_mod_eq_zero hqm_mod)
  omega

private lemma Inv.step_prime {s : ℕ} {last : List (ℕ × ℕ)} {used : UsedSet}
    (hInv : Inv s last used) (hp : (A (s + 1)).Prime) :
    Inv (s + 1) last used := by
  rcases hInv with ⟨hs1, hsp, hkeys, hlast, hused⟩
  refine ⟨by omega, ?_, hkeys, ?_, ?_⟩
  · intro p hpm
    rw [buildCons]
    exact List.mem_cons_of_mem _ (hsp p hpm)
  · intro p lp hpl
    obtain ⟨hlp1, hlps, hpA, hnone⟩ := hlast p lp hpl
    refine ⟨hlp1, by omega, hpA, ?_⟩
    intro r hr1 hr2
    by_cases heq : r = s + 1
    · subst heq
      intro hdvd
      have hp_sp : p ∈ smallPrimes := hkeys ▸ List.mem_map.mpr ⟨(p, lp), hpl, rfl⟩
      have hp_prime : p.Prime := prime_of_mem_smallPrimes hp_sp
      have hpeq : p = A (s + 1) := ((hp.dvd_iff_eq hp_prime.ne_one).mp hdvd).symm
      exact (nextGreedyMem s).2.1 (hpeq ▸ hsp p hp_sp)
    · exact hnone r hr1 (by omega)
  · intro m hm1 hmc
    rw [buildCons, List.mem_cons]
    have hne : m ≠ A (s + 1) := fun h => hmc (h ▸ hp)
    simp [hne, hused m hm1 hmc]

private lemma checkStep_sound {k : ℕ} {last : List (ℕ × ℕ)} {used : UsedSet} {ev : ℕ × ℕ}
    (hInv : Inv k last used) (hcheck : checkStep k last used ev = true) :
    k < ev.1 ∧
    (∀ s, k < s → s < ev.1 → (A s).Prime) ∧
    ¬ (A ev.1).Prime ∧
    Inv ev.1 (updateLast last ev.1 ev.2) (used.insert ev.2) := by
  rcases ev with ⟨t, c⟩
  simp only [checkStep, Bool.and_eq_true, Nat.ble_eq, nat_add_eq, nat_sub_eq, nat_mod_eq,
    nat_beq_true, List.any_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    nat_beq_false] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hkt, ht_le⟩, hc2⟩, hck1⟩, hsmooth⟩, hcomp_wit⟩, hc_not_used⟩, hc_free⟩, hpartA⟩, hpartB⟩
  set k1 := t - 1
  have ht_eq : k1 + 1 = t := by omega
  have hrun : ∀ r, r ≤ k1 - k →
      Inv (k + r) last used ∧ (∀ s, k < s → s ≤ k + r → (A s).Prime) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨by simpa using hInv, fun s h1 h2 => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨hInv_r, hprimes_r⟩ := ih (by omega)
      have hkk1 : k + 1 ≤ k1 := by omega
      simp only [hkk1, ↓reduceIte] at hpartA
      have hAp : (A (k + r + 1)).Prime := by
        by_contra hnp
        have hmem := nextGreedyMem (k + r)
        have h1mem : 1 ∈ build (k + r) := one_mem_build (k + r) (by have := hInv_r.1; omega)
        have hgt1 : 1 < A (k + r + 1) := by
          have hp0 := hmem.1
          have hne1 : A (k + r + 1) ≠ 1 := fun he => hmem.2.1 (by rwa [he])
          omega
        have hle_kr : A (k + r + 1) ≤ k + r := compositeStepLe (k + r) hgt1 hnp
        exact allBlockedBelow_sound hInv_r (by omega) (by omega) hpartA
          hgt1 hnp (by omega) (by omega) hmem.2.1 hmem.2.2
      refine ⟨?_, ?_⟩
      · simpa [Nat.add_assoc] using Inv.step_prime hInv_r hAp
      · intro s hs1 hs2
        by_cases heq : s = k + r + 1
        · exact heq ▸ hAp
        · exact hprimes_r s hs1 (by omega)
  obtain ⟨hInv_k1_raw, hprimes_k1⟩ := hrun (k1 - k) le_rfl
  have hInv_k1 : Inv k1 last used := by
    rwa [show k + (k1 - k) = k1 by omega] at hInv_k1_raw
  have hprimes_all : ∀ s, k < s → s < t → (A s).Prime := by
    intro s hs1 hs2
    exact hprimes_k1 s hs1 (by omega)
  have hc_comp : ¬ c.Prime := by
    obtain ⟨p, hp_sp, hpc, hpc_mod⟩ := hcomp_wit
    have hp_prime := prime_of_mem_smallPrimes hp_sp
    intro hc_prime
    have hpeq := (hc_prime.dvd_iff_eq hp_prime.ne_one).mp (Nat.dvd_of_mod_eq_zero hpc_mod)
    omega
  have hAt : A t = c := by
    rw [← ht_eq]
    rcases hInv_k1 with ⟨hk1_1, hsp, hkeys, hlast, hused⟩
    have hc_not_build : c ∉ build k1 := by
      intro hm
      have ht_used := (hused c (by omega) hc_comp).mp hm
      simp [hc_not_used] at ht_used
    have hc_mem_S : c ∈ {m : ℕ | 0 < m ∧ m ∉ build k1 ∧
        ∀ i < min m (build k1).length, Nat.Coprime m ((build k1).getD i 0)} := by
      refine ⟨by omega, hc_not_build, ?_⟩
      intro i hi
      rw [buildLength] at hi
      have hi_c : i < c := hi.trans_le (min_le_left _ _)
      have hi_k1 : i < k1 := hi.trans_le (min_le_right _ _)
      rw [show i = k1 - (k1 - i) by omega, buildGetAt k1 (k1 - i) (by omega) (by omega)]
      by_contra hncop
      have hgcd_ne1 : Nat.gcd c (A (k1 - i)) ≠ 1 := hncop
      obtain ⟨q, hq_prime, hq_dvd_gcd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
      have hqc : q ∣ c := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_left _ _)
      have hqA : q ∣ A (k1 - i) := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_right _ _)
      have hq_sp : q ∈ smallPrimes :=
        mem_of_stripPrimes_eq_one hq_prime smallPrimes c (fun p hp => prime_of_mem_smallPrimes hp) hqc hsmooth
      rw [← hkeys] at hq_sp
      obtain ⟨⟨q', lq⟩, hql_mem, hqeq⟩ := List.mem_map.mp hq_sp
      simp only at hqeq
      rw [hqeq] at hql_mem
      obtain ⟨_, _, _, hnone⟩ := hlast q lq hql_mem
      have hle_lq : k1 - i ≤ lq := by
        by_contra! hgt
        exact hnone (k1 - i) hgt (by omega) hqA
      have hfree := hc_free (q, lq) hql_mem
      rcases hfree with hmod_ne | hlq_c
      · exact hmod_ne (Nat.mod_eq_zero_of_dvd hqc)
      · omega
    have hle_c : A (k1 + 1) ≤ c := Nat.sInf_le hc_mem_S
    have hge_c : c ≤ A (k1 + 1) := by
      by_contra! hlt
      have hmem := nextGreedyMem k1
      have h1mem : 1 ∈ build k1 := one_mem_build k1 hk1_1
      have hgt1 : 1 < A (k1 + 1) := by
        have hp0 := hmem.1
        have hne1 : A (k1 + 1) ≠ 1 := fun he => hmem.2.1 (by rwa [he])
        omega
      have hnp : ¬ (A (k1 + 1)).Prime := fun hp =>
        hmem.2.1 (prime_mem_build_of_le k1 _ hp (by omega))
      exact allBlockedBelow_sound ⟨hk1_1, hsp, hkeys, hlast, hused⟩ le_rfl (by omega) hpartB
        hgt1 hnp (by omega) (by omega) hmem.2.1 hmem.2.2
    omega
  have hInv_t : Inv t (updateLast last t c) (used.insert c) := by
    rcases hInv_k1 with ⟨hk1_1, hsp, hkeys, hlast, hused⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro p hpm
      rw [← ht_eq, buildCons]
      exact List.mem_cons_of_mem _ (hsp p hpm)
    · rw [updateLast, List.map_map]
      exact (List.map_congr_left (fun _ _ => rfl)).trans hkeys
    · intro p lp hpl
      rw [updateLast, List.mem_map] at hpl
      obtain ⟨⟨p', lp'⟩, hmem_old, heq⟩ := hpl
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hp_eq, hlp_eq⟩
      subst hp_eq
      subst hlp_eq
      obtain ⟨hlp1, hlpk1, hpA, hnone⟩ := hlast p' lp' hmem_old
      by_cases hmod : c % p' = 0
      · simp only [nat_mod_eq, nat_beq_true, hmod, ↓reduceIte]
        refine ⟨by omega, le_rfl, ?_, fun s hs1 hs2 => by omega⟩
        rw [hAt]; exact Nat.dvd_of_mod_eq_zero hmod
      · simp only [nat_mod_eq, nat_beq_true, hmod, ↓reduceIte]
        refine ⟨hlp1, by omega, hpA, ?_⟩
        intro s hs1 hs2
        by_cases hst : s = t
        · subst hst; rw [hAt]; exact fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
        · exact hnone s hs1 (by omega)
    · intro m hm1 hmc
      rw [← ht_eq, buildCons, List.mem_cons, ht_eq, hAt, UsedSet.mem_insert, Bool.or_eq_true,
        decide_eq_true_eq, hused m hm1 hmc]
  exact ⟨by omega, hprimes_all, hAt ▸ hc_comp, hInv_t⟩

private lemma checkChunk_sound :
    ∀ (evs : List (ℕ × ℕ)) (k : ℕ) (last : List (ℕ × ℕ)) (used : UsedSet)
      (endK : ℕ) (endLast : List (ℕ × ℕ)),
      Inv k last used →
      checkChunk k last used evs endK endLast = true →
      k ≤ endK ∧
      Inv endK endLast (UsedSet.insertList used (evs.map Prod.snd)) ∧
      (∀ s, k < s → s ≤ endK →
        (s ∈ evs.map Prod.fst → ¬ (A s).Prime) ∧
        (s ∉ evs.map Prod.fst → (A s).Prime)) ∧
      (∀ x ∈ evs.map Prod.fst, k < x)
  | [], k, last, used, endK, endLast, hInv, hcheck => by
    simp only [checkChunk, Bool.and_eq_true, nat_beq_true] at hcheck
    rcases hcheck with ⟨rfl, hl⟩
    have hleq := listPairEq_eq_true hl
    subst hleq
    exact ⟨le_rfl, hInv, fun s h1 h2 => by omega, fun x hx => by simp at hx⟩
  | ev :: rest, k, last, used, endK, endLast, hInv, hcheck => by
    simp only [checkChunk, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hstep, hrest⟩
    obtain ⟨hkt, hprimes_gap, hcomp_t, hInv_t⟩ := checkStep_sound hInv hstep
    obtain ⟨ht_end, hInv_end, hclass_rest, hgt_rest⟩ :=
      checkChunk_sound rest ev.1 (updateLast last ev.1 ev.2) (used.insert ev.2) endK endLast hInv_t hrest
    refine ⟨by omega, ?_, ?_, ?_⟩
    · simpa [List.map_cons, UsedSet.insertList] using hInv_end
    · intro s hs1 hs2
      simp only [List.map_cons, List.mem_cons]
      by_cases hst : s < ev.1
      · refine ⟨?_, fun _ => hprimes_gap s hs1 hst⟩
        rintro (rfl | hmem)
        · omega
        · exact absurd (hgt_rest s hmem) (by omega)
      · by_cases heq : s = ev.1
        · subst heq
          exact ⟨fun _ => hcomp_t, fun h => absurd (.inl rfl) h⟩
        · have hs_gt : ev.1 < s := by omega
          obtain ⟨h1, h2⟩ := hclass_rest s hs_gt hs2
          exact ⟨fun h => h1 (h.resolve_left (by omega)), fun h => h2 (fun hm => h (.inr hm))⟩
    · intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hkt
      · exact lt_trans hkt (hgt_rest x hx)

/-! ### Part 5: Certificate data (initial state + 27 chunks of 10 events up to 12,110) -/

private def initComps : List ℕ := [4, 9, 8, 6, 25]
private def initCompTimes : List ℕ := [1, 7, 13, 16, 23, 30]

private def evChunk1 : List (ℕ × ℕ) :=
  [(36, 12), (47, 10), (55, 49), (63, 15), (64, 16), (79, 14), (91, 27), (100, 20), (113, 21), (123, 22)]

private def evChunk2 : List (ℕ × ℕ) :=
  [(142, 18), (149, 35), (167, 24), (178, 169), (196, 28), (201, 33), (223, 26), (235, 85), (256, 32), (259, 57)]

private def evChunk3 : List (ℕ × ℕ) :=
  [(279, 77), (290, 30), (325, 34), (330, 39), (346, 55), (364, 38), (382, 51), (405, 40), (422, 91), (442, 36)]

private def evChunk4 : List (ℕ × ℕ) :=
  [(468, 121), (485, 42), (488, 65), (530, 44), (534, 45), (541, 529), (583, 48), (605, 119), (630, 46), (631, 95)]

private def evChunk5 : List (ℕ × ℕ) :=
  [(665, 81), (674, 143), (682, 50), (729, 63), (735, 52), (790, 54), (798, 115), (847, 56), (854, 841), (862, 187)]

private def evChunk6 : List (ℕ × ℕ) :=
  [(868, 69), (910, 62), (924, 125), (956, 87), (975, 64), (981, 133), (1032, 75), (1034, 58), (1084, 221), (1095, 60)]

private def evChunk7 : List (ℕ × ℕ) :=
  [(1122, 253), (1164, 68), (1189, 93), (1235, 70), (1289, 99), (1310, 74), (1332, 247), (1377, 66), (1381, 145), (1397, 161)]

private def evChunk8 : List (ℕ × ℕ) :=
  [(1450, 72), (1454, 289), (1527, 76), (1537, 155), (1562, 111), (1601, 203), (1610, 82), (1680, 117), (1691, 80), (1737, 209)]

private def evChunk9 : List (ℕ × ℕ) :=
  [(1770, 78), (1819, 217), (1846, 391), (1857, 86), (1877, 185), (1894, 123), (1946, 88), (2000, 105), (2039, 92), (2099, 361)]

private def evChunk10 : List (ℕ × ℕ) :=
  [(2124, 84), (2148, 377), (2206, 205), (2219, 94), (2254, 129), (2288, 341), (2318, 98), (2390, 135), (2423, 104), (2424, 323)]

private def evChunk11 : List (ℕ × ℕ) :=
  [(2514, 90), (2578, 259), (2608, 319), (2611, 96), (2712, 100), (2723, 299), (2753, 141), (2819, 106), (2866, 287), (2907, 153)]

private def evChunk12 : List (ℕ × ℕ) :=
  [(2928, 215), (2936, 116), (3014, 589), (3016, 407), (3039, 102), (3104, 175), (3148, 108), (3259, 110), (3296, 147), (3365, 611)]

private def evChunk13 : List (ℕ × ℕ) :=
  [(3378, 118), (3452, 437), (3456, 159), (3491, 112), (3533, 493), (3535, 275), (3606, 114), (3727, 120), (3744, 3721), (3769, 403)]

private def evChunk14 : List (ℕ × ℕ) :=
  [(3793, 301), (3856, 128), (3893, 165), (3979, 122), (4065, 171), (4104, 124), (4123, 329), (4159, 265), (4163, 629), (4201, 667)]

private def evChunk15 : List (ℕ × ℕ) :=
  [(4237, 132), (4303, 533), (4364, 126), (4395, 235), (4499, 134), (4542, 177), (4630, 130), (4691, 527), (4708, 343), (4711, 473)]

private def evChunk16 : List (ℕ × ℕ) :=
  [(4726, 183), (4753, 551), (4773, 142), (4910, 136), (4916, 189), (4926, 295), (5053, 851), (5057, 146), (5118, 201), (5163, 451)]

private def evChunk17 : List (ℕ × ℕ) :=
  [(5172, 245), (5206, 148), (5271, 559), (5326, 207), (5347, 140), (5486, 138), (5631, 144), (5647, 893), (5653, 305), (5654, 899)]

private def evChunk18 : List (ℕ × ℕ) :=
  [(5719, 371), (5753, 481), (5790, 158), (5813, 649), (5845, 213), (5861, 697), (5943, 152), (5989, 335), (6065, 219), (6098, 154)]

private def evChunk19 : List (ℕ × ℕ) :=
  [(6249, 150), (6368, 713), (6406, 156), (6512, 413), (6567, 160), (6593, 731), (6616, 517), (6644, 237), (6647, 703), (6732, 164)]

private def evChunk20 : List (ℕ × ℕ) :=
  [(6840, 195), (6899, 166), (6940, 427), (7062, 162), (7166, 325), (7200, 583), (7231, 168), (7330, 961), (7402, 170), (7463, 231)]

private def evChunk21 : List (ℕ × ℕ) :=
  [(7465, 817), (7581, 178), (7676, 943), (7689, 225), (7721, 1073), (7754, 172), (7890, 689), (7929, 174), (7933, 469), (8045, 355)]

private def evChunk22 : List (ℕ × ℕ) :=
  [(8106, 176), (8173, 243), (8202, 799), (8289, 182), (8411, 365), (8423, 249), (8456, 779), (8474, 184), (8655, 180), (8778, 671)]

private def evChunk23 : List (ℕ × ℕ) :=
  [(8787, 497), (8842, 186), (9031, 188), (9051, 395), (9057, 767), (9091, 1369), (9104, 261), (9105, 901), (9226, 194), (9299, 511)]

private def evChunk24 : List (ℕ × ℕ) :=
  [(9361, 255), (9429, 202), (9464, 989), (9516, 737), (9620, 190), (9629, 267), (9817, 196), (9851, 793), (9909, 279), (10018, 200)]

private def evChunk25 : List (ℕ × ℕ) :=
  [(10138, 1681), (10183, 273), (10225, 206), (10298, 781), (10365, 1003), (10418, 192), (10434, 415), (10468, 1363), (10617, 198), (10628, 1007)]

private def evChunk26 : List (ℕ × ℕ) :=
  [(10737, 553), (10822, 204), (10880, 445), (11031, 208), (11056, 1591), (11058, 1541), (11114, 291), (11244, 212), (11266, 385), (11410, 1271)]

private def evChunk27 : List (ℕ × ℕ) :=
  [(11418, 303), (11459, 214), (11670, 210), (11750, 1121), (11860, 1037), (11887, 216), (11917, 11881), (11930, 871), (12070, 803), (12110, 222)]

private def cpT0 : ℕ := 35

private def cpLast0 : List (ℕ × ℕ) :=
  [(2, 23), (3, 23), (5, 30), (7, 5), (11, 6), (13, 8), (17, 9), (19, 10), (23, 11), (29, 12), (31, 14), (37, 15), (41, 17), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT1 : ℕ := 123

private def cpLast1 : List (ℕ × ℕ) :=
  [(2, 123), (3, 113), (5, 100), (7, 113), (11, 123), (13, 8), (17, 9), (19, 10), (23, 11), (29, 12), (31, 14), (37, 15), (41, 17), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT2 : ℕ := 259

private def cpLast2 : List (ℕ × ℕ) :=
  [(2, 256), (3, 259), (5, 235), (7, 196), (11, 201), (13, 223), (17, 235), (19, 259), (23, 11), (29, 12), (31, 14), (37, 15), (41, 17), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT3 : ℕ := 442

private def cpLast3 : List (ℕ × ℕ) :=
  [(2, 442), (3, 442), (5, 405), (7, 422), (11, 346), (13, 422), (17, 382), (19, 364), (23, 11), (29, 12), (31, 14), (37, 15), (41, 17), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT4 : ℕ := 631

private def cpLast4 : List (ℕ × ℕ) :=
  [(2, 630), (3, 583), (5, 631), (7, 605), (11, 530), (13, 488), (17, 605), (19, 631), (23, 630), (29, 12), (31, 14), (37, 15), (41, 17), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT5 : ℕ := 862

private def cpLast5 : List (ℕ × ℕ) :=
  [(2, 847), (3, 790), (5, 798), (7, 847), (11, 862), (13, 735), (17, 862), (19, 631), (23, 798), (29, 854), (31, 14), (37, 15), (41, 17), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT6 : ℕ := 1095

private def cpLast6 : List (ℕ × ℕ) :=
  [(2, 1095), (3, 1095), (5, 1095), (7, 981), (11, 862), (13, 1084), (17, 1084), (19, 981), (23, 868), (29, 1034), (31, 910), (37, 15), (41, 17), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT7 : ℕ := 1397

private def cpLast7 : List (ℕ × ℕ) :=
  [(2, 1377), (3, 1377), (5, 1381), (7, 1397), (11, 1377), (13, 1332), (17, 1164), (19, 1332), (23, 1397), (29, 1381), (31, 1189), (37, 1310), (41, 17), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT8 : ℕ := 1737

private def cpLast8 : List (ℕ × ℕ) :=
  [(2, 1691), (3, 1680), (5, 1691), (7, 1601), (11, 1737), (13, 1680), (17, 1454), (19, 1737), (23, 1397), (29, 1601), (31, 1537), (37, 1562), (41, 1610), (43, 18), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT9 : ℕ := 2099

private def cpLast9 : List (ℕ × ℕ) :=
  [(2, 2039), (3, 2000), (5, 2000), (7, 2000), (11, 1946), (13, 1770), (17, 1846), (19, 2099), (23, 2039), (29, 1601), (31, 1819), (37, 1877), (41, 1894), (43, 1857), (47, 19), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT10 : ℕ := 2424

private def cpLast10 : List (ℕ × ℕ) :=
  [(2, 2423), (3, 2390), (5, 2390), (7, 2318), (11, 2288), (13, 2423), (17, 2424), (19, 2424), (23, 2039), (29, 2148), (31, 2288), (37, 1877), (41, 2206), (43, 2254), (47, 2219), (53, 20), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT11 : ℕ := 2907

private def cpLast11 : List (ℕ × ℕ) :=
  [(2, 2819), (3, 2907), (5, 2712), (7, 2866), (11, 2608), (13, 2723), (17, 2907), (19, 2424), (23, 2723), (29, 2608), (31, 2288), (37, 2578), (41, 2866), (43, 2254), (47, 2753), (53, 2819), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT12 : ℕ := 3365

private def cpLast12 : List (ℕ × ℕ) :=
  [(2, 3259), (3, 3296), (5, 3259), (7, 3296), (11, 3259), (13, 3365), (17, 3039), (19, 3014), (23, 2723), (29, 2936), (31, 3014), (37, 3016), (41, 2866), (43, 2928), (47, 3365), (53, 2819), (59, 21), (61, 22), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT13 : ℕ := 3769

private def cpLast13 : List (ℕ × ℕ) :=
  [(2, 3727), (3, 3727), (5, 3727), (7, 3491), (11, 3535), (13, 3769), (17, 3533), (19, 3606), (23, 3452), (29, 3533), (31, 3769), (37, 3016), (41, 2866), (43, 2928), (47, 3365), (53, 3456), (59, 3378), (61, 3744), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT14 : ℕ := 4201

private def cpLast14 : List (ℕ × ℕ) :=
  [(2, 4104), (3, 4065), (5, 4159), (7, 4123), (11, 3893), (13, 3769), (17, 4163), (19, 4065), (23, 4201), (29, 4201), (31, 4104), (37, 4163), (41, 2866), (43, 3793), (47, 4123), (53, 4159), (59, 3378), (61, 3979), (67, 24), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT15 : ℕ := 4711

private def cpLast15 : List (ℕ × ℕ) :=
  [(2, 4630), (3, 4542), (5, 4630), (7, 4708), (11, 4711), (13, 4630), (17, 4691), (19, 4065), (23, 4201), (29, 4201), (31, 4691), (37, 4163), (41, 4303), (43, 4711), (47, 4395), (53, 4159), (59, 4542), (61, 3979), (67, 4499), (71, 25), (73, 26), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT16 : ℕ := 5163

private def cpLast16 : List (ℕ × ℕ) :=
  [(2, 5057), (3, 5118), (5, 4926), (7, 4916), (11, 5163), (13, 4630), (17, 4910), (19, 4753), (23, 5053), (29, 4753), (31, 4691), (37, 5053), (41, 5163), (43, 4711), (47, 4395), (53, 4159), (59, 4926), (61, 4726), (67, 5118), (71, 4773), (73, 5057), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT17 : ℕ := 5654

private def cpLast17 : List (ℕ × ℕ) :=
  [(2, 5631), (3, 5631), (5, 5653), (7, 5347), (11, 5163), (13, 5271), (17, 4910), (19, 5647), (23, 5486), (29, 5654), (31, 5654), (37, 5206), (41, 5163), (43, 5271), (47, 5647), (53, 4159), (59, 4926), (61, 5653), (67, 5118), (71, 4773), (73, 5057), (79, 27), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT18 : ℕ := 6098

private def cpLast18 : List (ℕ × ℕ) :=
  [(2, 6098), (3, 6065), (5, 5989), (7, 6098), (11, 6098), (13, 5753), (17, 5861), (19, 5943), (23, 5486), (29, 5654), (31, 5654), (37, 5753), (41, 5861), (43, 5271), (47, 5647), (53, 5719), (59, 5813), (61, 5653), (67, 5989), (71, 5845), (73, 6065), (79, 5790), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT19 : ℕ := 6732

private def cpLast19 : List (ℕ × ℕ) :=
  [(2, 6732), (3, 6644), (5, 6567), (7, 6512), (11, 6616), (13, 6406), (17, 6593), (19, 6647), (23, 6368), (29, 5654), (31, 6368), (37, 6647), (41, 6732), (43, 6593), (47, 6616), (53, 5719), (59, 6512), (61, 5653), (67, 5989), (71, 5845), (73, 6065), (79, 6644), (83, 28), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT20 : ℕ := 7463

private def cpLast20 : List (ℕ × ℕ) :=
  [(2, 7402), (3, 7463), (5, 7402), (7, 7463), (11, 7463), (13, 7166), (17, 7402), (19, 6647), (23, 6368), (29, 5654), (31, 7330), (37, 6647), (41, 6732), (43, 6593), (47, 6616), (53, 7200), (59, 6512), (61, 6940), (67, 5989), (71, 5845), (73, 6065), (79, 6644), (83, 6899), (89, 29), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT21 : ℕ := 8045

private def cpLast21 : List (ℕ × ℕ) :=
  [(2, 7929), (3, 7929), (5, 8045), (7, 7933), (11, 7463), (13, 7890), (17, 7402), (19, 7465), (23, 7676), (29, 7929), (31, 7330), (37, 7721), (41, 7676), (43, 7754), (47, 6616), (53, 7890), (59, 6512), (61, 6940), (67, 7933), (71, 8045), (73, 6065), (79, 6644), (83, 6899), (89, 7581), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT22 : ℕ := 8778

private def cpLast22 : List (ℕ × ℕ) :=
  [(2, 8655), (3, 8655), (5, 8655), (7, 8289), (11, 8778), (13, 8289), (17, 8202), (19, 8456), (23, 8474), (29, 7929), (31, 7330), (37, 7721), (41, 8456), (43, 7754), (47, 8202), (53, 7890), (59, 6512), (61, 8778), (67, 7933), (71, 8045), (73, 8411), (79, 6644), (83, 8423), (89, 7581), (97, 31), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT23 : ℕ := 9299

private def cpLast23 : List (ℕ × ℕ) :=
  [(2, 9226), (3, 9104), (5, 9051), (7, 9299), (11, 8778), (13, 9057), (17, 9105), (19, 8456), (23, 8474), (29, 9104), (31, 8842), (37, 9091), (41, 8456), (43, 7754), (47, 9031), (53, 9105), (59, 9057), (61, 8778), (67, 7933), (71, 8787), (73, 9299), (79, 9051), (83, 8423), (89, 7581), (97, 9226), (101, 32), (103, 33), (107, 34), (109, 35)]

private def cpT24 : ℕ := 10018

private def cpLast24 : List (ℕ × ℕ) :=
  [(2, 10018), (3, 9909), (5, 10018), (7, 9817), (11, 9516), (13, 9851), (17, 9361), (19, 9620), (23, 9464), (29, 9104), (31, 9909), (37, 9091), (41, 8456), (43, 9464), (47, 9031), (53, 9105), (59, 9057), (61, 9851), (67, 9516), (71, 8787), (73, 9299), (79, 9051), (83, 8423), (89, 9629), (97, 9226), (101, 9429), (103, 33), (107, 34), (109, 35)]

private def cpT25 : ℕ := 10628

private def cpLast25 : List (ℕ × ℕ) :=
  [(2, 10617), (3, 10617), (5, 10434), (7, 10183), (11, 10617), (13, 10183), (17, 10365), (19, 10628), (23, 9464), (29, 10468), (31, 9909), (37, 9091), (41, 10138), (43, 9464), (47, 10468), (53, 10628), (59, 10365), (61, 9851), (67, 9516), (71, 10298), (73, 9299), (79, 9051), (83, 10434), (89, 9629), (97, 9226), (101, 9429), (103, 10225), (107, 34), (109, 35)]

private def cpT26 : ℕ := 11410

private def cpLast26 : List (ℕ × ℕ) :=
  [(2, 11244), (3, 11114), (5, 11266), (7, 11266), (11, 11266), (13, 11031), (17, 10822), (19, 10628), (23, 11058), (29, 10468), (31, 11410), (37, 11056), (41, 11410), (43, 11056), (47, 10468), (53, 11244), (59, 10365), (61, 9851), (67, 11058), (71, 10298), (73, 9299), (79, 10737), (83, 10434), (89, 10880), (97, 11114), (101, 9429), (103, 10225), (107, 34), (109, 35)]

private def cpT27 : ℕ := 12110

private def cpLast27 : List (ℕ × ℕ) :=
  [(2, 12110), (3, 12110), (5, 11670), (7, 11670), (11, 12070), (13, 11930), (17, 11860), (19, 11750), (23, 11058), (29, 10468), (31, 11410), (37, 12110), (41, 11410), (43, 11056), (47, 10468), (53, 11244), (59, 11750), (61, 11860), (67, 11930), (71, 10298), (73, 12070), (79, 10737), (83, 10434), (89, 10880), (97, 11114), (101, 11418), (103, 10225), (107, 11459), (109, 11917)]

private def compLists0 : List (List ℕ) := [initComps]
private def compLists1 : List (List ℕ) := [initComps, evChunk1.map Prod.snd]
private def compLists2 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd]
private def compLists3 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd]
private def compLists4 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd]
private def compLists5 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd]
private def compLists6 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd]
private def compLists7 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd]
private def compLists8 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd]
private def compLists9 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd]
private def compLists10 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd]
private def compLists11 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd]
private def compLists12 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd]
private def compLists13 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd]
private def compLists14 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd]
private def compLists15 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd]
private def compLists16 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd]
private def compLists17 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd]
private def compLists18 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd]
private def compLists19 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd]
private def compLists20 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd, evChunk20.map Prod.snd]
private def compLists21 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd, evChunk20.map Prod.snd, evChunk21.map Prod.snd]
private def compLists22 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd, evChunk20.map Prod.snd, evChunk21.map Prod.snd, evChunk22.map Prod.snd]
private def compLists23 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd, evChunk20.map Prod.snd, evChunk21.map Prod.snd, evChunk22.map Prod.snd, evChunk23.map Prod.snd]
private def compLists24 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd, evChunk20.map Prod.snd, evChunk21.map Prod.snd, evChunk22.map Prod.snd, evChunk23.map Prod.snd, evChunk24.map Prod.snd]
private def compLists25 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd, evChunk20.map Prod.snd, evChunk21.map Prod.snd, evChunk22.map Prod.snd, evChunk23.map Prod.snd, evChunk24.map Prod.snd, evChunk25.map Prod.snd]
private def compLists26 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd, evChunk20.map Prod.snd, evChunk21.map Prod.snd, evChunk22.map Prod.snd, evChunk23.map Prod.snd, evChunk24.map Prod.snd, evChunk25.map Prod.snd, evChunk26.map Prod.snd]
private def compLists27 : List (List ℕ) := [initComps, evChunk1.map Prod.snd, evChunk2.map Prod.snd, evChunk3.map Prod.snd, evChunk4.map Prod.snd, evChunk5.map Prod.snd, evChunk6.map Prod.snd, evChunk7.map Prod.snd, evChunk8.map Prod.snd, evChunk9.map Prod.snd, evChunk10.map Prod.snd, evChunk11.map Prod.snd, evChunk12.map Prod.snd, evChunk13.map Prod.snd, evChunk14.map Prod.snd, evChunk15.map Prod.snd, evChunk16.map Prod.snd, evChunk17.map Prod.snd, evChunk18.map Prod.snd, evChunk19.map Prod.snd, evChunk20.map Prod.snd, evChunk21.map Prod.snd, evChunk22.map Prod.snd, evChunk23.map Prod.snd, evChunk24.map Prod.snd, evChunk25.map Prod.snd, evChunk26.map Prod.snd, evChunk27.map Prod.snd]

private lemma init_inv : Inv cpT0 cpLast0 (UsedSet.ofChunksBalanced 5 compLists0) := by
  change Inv 35 cpLast0 (UsedSet.ofChunksBalanced 5 compLists0)
  refine ⟨by decide, ?_, rfl, ?_, ?_⟩
  · intro p hp
    rw [build_35]
    have hc : smallPrimes.all (fun q => prefix35.elem q) = true := rfl
    simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hc
    exact hc p hp
  · intro p lp hpl
    have hc : cpLast0.all (fun pl =>
        Nat.ble 1 pl.2 && Nat.ble pl.2 35 &&
        Nat.beq (Nat.mod (prefix35.getD (35 - pl.2) 0) pl.1) 0 &&
        allRangeFuel 6 (pl.2 + 1) (35 - pl.2) (fun s =>
          !Nat.beq (Nat.mod (prefix35.getD (35 - s) 0) pl.1) 0)) = true := rfl
    simp only [List.all_eq_true, Bool.and_eq_true, Nat.ble_eq, nat_mod_eq, nat_beq_true] at hc
    obtain ⟨⟨⟨hlp1, hlp35⟩, hdvd⟩, hnone⟩ := hc (p, lp) hpl
    refine ⟨hlp1, hlp35, ?_, ?_⟩
    · rw [A_of_le_35 hlp1 hlp35]; exact Nat.dvd_of_mod_eq_zero hdvd
    · intro s hs1 hs35 hps
      have hres := allRangeFuel_spec 6 (lp + 1) (35 - lp) _ (by norm_num; omega) hnone s (by omega) (by omega)
      simp only [Bool.not_eq_true', nat_beq_false] at hres
      rw [A_of_le_35 (by omega) hs35] at hps
      exact hres (Nat.mod_eq_zero_of_dvd hps)
  · intro m hm1 hmc
    rw [build_35, UsedSet.mem_ofChunksBalanced 5 compLists0 (by decide)]
    simp only [compLists0, List.flatten_cons, List.flatten_nil, List.append_nil, decide_eq_true_eq]
    constructor
    · intro hm_pref
      have hc : prefix35.all (fun x => Nat.beq x 1 || smallPrimes.elem x || initComps.elem x) = true := rfl
      simp only [List.all_eq_true, Bool.or_eq_true, nat_beq_true, List.elem_eq_mem, decide_eq_true_eq] at hc
      rcases hc m hm_pref with (rfl | hsp) | hic
      · omega
      · exact absurd (prime_of_mem_smallPrimes hsp) hmc
      · exact hic
    · intro hic
      have hc : initComps.all (fun x => prefix35.elem x) = true := rfl
      simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hc
      exact hc m hic

private lemma prefix_classify (s : ℕ) (hs1 : 1 ≤ s) (hs35 : s ≤ 35) :
    (s ∈ initCompTimes → ¬ (A s).Prime) ∧ (s ∉ initCompTimes → (A s).Prime) := by
  constructor
  · intro hm
    simp only [initCompTimes, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [A_of_le_35 (by omega) (by omega)]; decide
  · intro hnm
    have hc : allRangeFuel 6 1 35 (fun r =>
        initCompTimes.elem r || smallPrimes.elem (prefix35.getD (35 - r) 0)) = true := rfl
    have h := allRangeFuel_spec 6 1 35 _ (by norm_num) hc s hs1 (by omega)
    simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
    rcases h with hm | hsp
    · exact absurd hm hnm
    · rw [A_of_le_35 hs1 hs35]
      exact prime_of_mem_smallPrimes hsp

private lemma mem_flatten_append_singleton (L : List (List ℕ)) (c : List ℕ) (m : ℕ) :
    (decide (m ∈ c) || decide (m ∈ L.flatten)) = decide (m ∈ (L ++ [c]).flatten) := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
  by_cases h1 : m ∈ c <;> by_cases h2 : m ∈ L.flatten <;> simp [h1, h2]

private lemma chunk_ok_1 :
    checkChunk cpT0 cpLast0 (UsedSet.ofChunksBalanced 5 compLists0) evChunk1 cpT1 cpLast1 = true := rfl

private lemma step_chunk_1 :
    Inv cpT1 cpLast1 (UsedSet.ofChunksBalanced 5 compLists1) ∧
    (∀ s, cpT0 < s → s ≤ cpT1 →
      (s ∈ evChunk1.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk1.map Prod.fst → (A s).Prime)) := by
  have h0 := init_inv
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk1 cpT0 cpLast0
    (UsedSet.ofChunksBalanced 5 compLists0) cpT1 cpLast1 h0 chunk_ok_1
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists0 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists1 (by decide)]
  exact mem_flatten_append_singleton compLists0 (evChunk1.map Prod.snd) m

private lemma chunk_ok_2 :
    checkChunk cpT1 cpLast1 (UsedSet.ofChunksBalanced 5 compLists1) evChunk2 cpT2 cpLast2 = true := rfl

private lemma step_chunk_2 :
    Inv cpT2 cpLast2 (UsedSet.ofChunksBalanced 5 compLists2) ∧
    (∀ s, cpT1 < s → s ≤ cpT2 →
      (s ∈ evChunk2.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk2.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_1.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk2 cpT1 cpLast1
    (UsedSet.ofChunksBalanced 5 compLists1) cpT2 cpLast2 h0 chunk_ok_2
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists1 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists2 (by decide)]
  exact mem_flatten_append_singleton compLists1 (evChunk2.map Prod.snd) m

private lemma chunk_ok_3 :
    checkChunk cpT2 cpLast2 (UsedSet.ofChunksBalanced 5 compLists2) evChunk3 cpT3 cpLast3 = true := rfl

private lemma step_chunk_3 :
    Inv cpT3 cpLast3 (UsedSet.ofChunksBalanced 5 compLists3) ∧
    (∀ s, cpT2 < s → s ≤ cpT3 →
      (s ∈ evChunk3.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk3.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_2.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk3 cpT2 cpLast2
    (UsedSet.ofChunksBalanced 5 compLists2) cpT3 cpLast3 h0 chunk_ok_3
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists2 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists3 (by decide)]
  exact mem_flatten_append_singleton compLists2 (evChunk3.map Prod.snd) m

private lemma chunk_ok_4 :
    checkChunk cpT3 cpLast3 (UsedSet.ofChunksBalanced 5 compLists3) evChunk4 cpT4 cpLast4 = true := rfl

private lemma step_chunk_4 :
    Inv cpT4 cpLast4 (UsedSet.ofChunksBalanced 5 compLists4) ∧
    (∀ s, cpT3 < s → s ≤ cpT4 →
      (s ∈ evChunk4.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk4.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_3.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk4 cpT3 cpLast3
    (UsedSet.ofChunksBalanced 5 compLists3) cpT4 cpLast4 h0 chunk_ok_4
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists3 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists4 (by decide)]
  exact mem_flatten_append_singleton compLists3 (evChunk4.map Prod.snd) m

private lemma chunk_ok_5 :
    checkChunk cpT4 cpLast4 (UsedSet.ofChunksBalanced 5 compLists4) evChunk5 cpT5 cpLast5 = true := rfl

private lemma step_chunk_5 :
    Inv cpT5 cpLast5 (UsedSet.ofChunksBalanced 5 compLists5) ∧
    (∀ s, cpT4 < s → s ≤ cpT5 →
      (s ∈ evChunk5.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk5.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_4.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk5 cpT4 cpLast4
    (UsedSet.ofChunksBalanced 5 compLists4) cpT5 cpLast5 h0 chunk_ok_5
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists4 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists5 (by decide)]
  exact mem_flatten_append_singleton compLists4 (evChunk5.map Prod.snd) m

private lemma chunk_ok_6 :
    checkChunk cpT5 cpLast5 (UsedSet.ofChunksBalanced 5 compLists5) evChunk6 cpT6 cpLast6 = true := rfl

private lemma step_chunk_6 :
    Inv cpT6 cpLast6 (UsedSet.ofChunksBalanced 5 compLists6) ∧
    (∀ s, cpT5 < s → s ≤ cpT6 →
      (s ∈ evChunk6.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk6.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_5.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk6 cpT5 cpLast5
    (UsedSet.ofChunksBalanced 5 compLists5) cpT6 cpLast6 h0 chunk_ok_6
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists5 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists6 (by decide)]
  exact mem_flatten_append_singleton compLists5 (evChunk6.map Prod.snd) m

private lemma chunk_ok_7 :
    checkChunk cpT6 cpLast6 (UsedSet.ofChunksBalanced 5 compLists6) evChunk7 cpT7 cpLast7 = true := rfl

private lemma step_chunk_7 :
    Inv cpT7 cpLast7 (UsedSet.ofChunksBalanced 5 compLists7) ∧
    (∀ s, cpT6 < s → s ≤ cpT7 →
      (s ∈ evChunk7.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk7.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_6.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk7 cpT6 cpLast6
    (UsedSet.ofChunksBalanced 5 compLists6) cpT7 cpLast7 h0 chunk_ok_7
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists6 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists7 (by decide)]
  exact mem_flatten_append_singleton compLists6 (evChunk7.map Prod.snd) m

private lemma chunk_ok_8 :
    checkChunk cpT7 cpLast7 (UsedSet.ofChunksBalanced 5 compLists7) evChunk8 cpT8 cpLast8 = true := rfl

private lemma step_chunk_8 :
    Inv cpT8 cpLast8 (UsedSet.ofChunksBalanced 5 compLists8) ∧
    (∀ s, cpT7 < s → s ≤ cpT8 →
      (s ∈ evChunk8.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk8.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_7.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk8 cpT7 cpLast7
    (UsedSet.ofChunksBalanced 5 compLists7) cpT8 cpLast8 h0 chunk_ok_8
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists7 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists8 (by decide)]
  exact mem_flatten_append_singleton compLists7 (evChunk8.map Prod.snd) m

private lemma chunk_ok_9 :
    checkChunk cpT8 cpLast8 (UsedSet.ofChunksBalanced 5 compLists8) evChunk9 cpT9 cpLast9 = true := rfl

private lemma step_chunk_9 :
    Inv cpT9 cpLast9 (UsedSet.ofChunksBalanced 5 compLists9) ∧
    (∀ s, cpT8 < s → s ≤ cpT9 →
      (s ∈ evChunk9.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk9.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_8.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk9 cpT8 cpLast8
    (UsedSet.ofChunksBalanced 5 compLists8) cpT9 cpLast9 h0 chunk_ok_9
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists8 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists9 (by decide)]
  exact mem_flatten_append_singleton compLists8 (evChunk9.map Prod.snd) m

private lemma chunk_ok_10 :
    checkChunk cpT9 cpLast9 (UsedSet.ofChunksBalanced 5 compLists9) evChunk10 cpT10 cpLast10 = true := rfl

private lemma step_chunk_10 :
    Inv cpT10 cpLast10 (UsedSet.ofChunksBalanced 5 compLists10) ∧
    (∀ s, cpT9 < s → s ≤ cpT10 →
      (s ∈ evChunk10.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk10.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_9.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk10 cpT9 cpLast9
    (UsedSet.ofChunksBalanced 5 compLists9) cpT10 cpLast10 h0 chunk_ok_10
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists9 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists10 (by decide)]
  exact mem_flatten_append_singleton compLists9 (evChunk10.map Prod.snd) m

private lemma chunk_ok_11 :
    checkChunk cpT10 cpLast10 (UsedSet.ofChunksBalanced 5 compLists10) evChunk11 cpT11 cpLast11 = true := rfl

private lemma step_chunk_11 :
    Inv cpT11 cpLast11 (UsedSet.ofChunksBalanced 5 compLists11) ∧
    (∀ s, cpT10 < s → s ≤ cpT11 →
      (s ∈ evChunk11.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk11.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_10.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk11 cpT10 cpLast10
    (UsedSet.ofChunksBalanced 5 compLists10) cpT11 cpLast11 h0 chunk_ok_11
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists10 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists11 (by decide)]
  exact mem_flatten_append_singleton compLists10 (evChunk11.map Prod.snd) m

private lemma chunk_ok_12 :
    checkChunk cpT11 cpLast11 (UsedSet.ofChunksBalanced 5 compLists11) evChunk12 cpT12 cpLast12 = true := rfl

private lemma step_chunk_12 :
    Inv cpT12 cpLast12 (UsedSet.ofChunksBalanced 5 compLists12) ∧
    (∀ s, cpT11 < s → s ≤ cpT12 →
      (s ∈ evChunk12.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk12.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_11.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk12 cpT11 cpLast11
    (UsedSet.ofChunksBalanced 5 compLists11) cpT12 cpLast12 h0 chunk_ok_12
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists11 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists12 (by decide)]
  exact mem_flatten_append_singleton compLists11 (evChunk12.map Prod.snd) m

private lemma chunk_ok_13 :
    checkChunk cpT12 cpLast12 (UsedSet.ofChunksBalanced 5 compLists12) evChunk13 cpT13 cpLast13 = true := rfl

private lemma step_chunk_13 :
    Inv cpT13 cpLast13 (UsedSet.ofChunksBalanced 5 compLists13) ∧
    (∀ s, cpT12 < s → s ≤ cpT13 →
      (s ∈ evChunk13.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk13.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_12.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk13 cpT12 cpLast12
    (UsedSet.ofChunksBalanced 5 compLists12) cpT13 cpLast13 h0 chunk_ok_13
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists12 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists13 (by decide)]
  exact mem_flatten_append_singleton compLists12 (evChunk13.map Prod.snd) m

private lemma chunk_ok_14 :
    checkChunk cpT13 cpLast13 (UsedSet.ofChunksBalanced 5 compLists13) evChunk14 cpT14 cpLast14 = true := rfl

private lemma step_chunk_14 :
    Inv cpT14 cpLast14 (UsedSet.ofChunksBalanced 5 compLists14) ∧
    (∀ s, cpT13 < s → s ≤ cpT14 →
      (s ∈ evChunk14.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk14.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_13.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk14 cpT13 cpLast13
    (UsedSet.ofChunksBalanced 5 compLists13) cpT14 cpLast14 h0 chunk_ok_14
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists13 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists14 (by decide)]
  exact mem_flatten_append_singleton compLists13 (evChunk14.map Prod.snd) m

private lemma chunk_ok_15 :
    checkChunk cpT14 cpLast14 (UsedSet.ofChunksBalanced 5 compLists14) evChunk15 cpT15 cpLast15 = true := rfl

private lemma step_chunk_15 :
    Inv cpT15 cpLast15 (UsedSet.ofChunksBalanced 5 compLists15) ∧
    (∀ s, cpT14 < s → s ≤ cpT15 →
      (s ∈ evChunk15.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk15.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_14.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk15 cpT14 cpLast14
    (UsedSet.ofChunksBalanced 5 compLists14) cpT15 cpLast15 h0 chunk_ok_15
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists14 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists15 (by decide)]
  exact mem_flatten_append_singleton compLists14 (evChunk15.map Prod.snd) m

private lemma chunk_ok_16 :
    checkChunk cpT15 cpLast15 (UsedSet.ofChunksBalanced 5 compLists15) evChunk16 cpT16 cpLast16 = true := rfl

private lemma step_chunk_16 :
    Inv cpT16 cpLast16 (UsedSet.ofChunksBalanced 5 compLists16) ∧
    (∀ s, cpT15 < s → s ≤ cpT16 →
      (s ∈ evChunk16.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk16.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_15.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk16 cpT15 cpLast15
    (UsedSet.ofChunksBalanced 5 compLists15) cpT16 cpLast16 h0 chunk_ok_16
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists15 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists16 (by decide)]
  exact mem_flatten_append_singleton compLists15 (evChunk16.map Prod.snd) m

private lemma chunk_ok_17 :
    checkChunk cpT16 cpLast16 (UsedSet.ofChunksBalanced 5 compLists16) evChunk17 cpT17 cpLast17 = true := rfl

private lemma step_chunk_17 :
    Inv cpT17 cpLast17 (UsedSet.ofChunksBalanced 5 compLists17) ∧
    (∀ s, cpT16 < s → s ≤ cpT17 →
      (s ∈ evChunk17.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk17.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_16.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk17 cpT16 cpLast16
    (UsedSet.ofChunksBalanced 5 compLists16) cpT17 cpLast17 h0 chunk_ok_17
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists16 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists17 (by decide)]
  exact mem_flatten_append_singleton compLists16 (evChunk17.map Prod.snd) m

private lemma chunk_ok_18 :
    checkChunk cpT17 cpLast17 (UsedSet.ofChunksBalanced 5 compLists17) evChunk18 cpT18 cpLast18 = true := rfl

private lemma step_chunk_18 :
    Inv cpT18 cpLast18 (UsedSet.ofChunksBalanced 5 compLists18) ∧
    (∀ s, cpT17 < s → s ≤ cpT18 →
      (s ∈ evChunk18.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk18.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_17.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk18 cpT17 cpLast17
    (UsedSet.ofChunksBalanced 5 compLists17) cpT18 cpLast18 h0 chunk_ok_18
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists17 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists18 (by decide)]
  exact mem_flatten_append_singleton compLists17 (evChunk18.map Prod.snd) m

private lemma chunk_ok_19 :
    checkChunk cpT18 cpLast18 (UsedSet.ofChunksBalanced 5 compLists18) evChunk19 cpT19 cpLast19 = true := rfl

private lemma step_chunk_19 :
    Inv cpT19 cpLast19 (UsedSet.ofChunksBalanced 5 compLists19) ∧
    (∀ s, cpT18 < s → s ≤ cpT19 →
      (s ∈ evChunk19.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk19.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_18.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk19 cpT18 cpLast18
    (UsedSet.ofChunksBalanced 5 compLists18) cpT19 cpLast19 h0 chunk_ok_19
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists18 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists19 (by decide)]
  exact mem_flatten_append_singleton compLists18 (evChunk19.map Prod.snd) m

private lemma chunk_ok_20 :
    checkChunk cpT19 cpLast19 (UsedSet.ofChunksBalanced 5 compLists19) evChunk20 cpT20 cpLast20 = true := rfl

private lemma step_chunk_20 :
    Inv cpT20 cpLast20 (UsedSet.ofChunksBalanced 5 compLists20) ∧
    (∀ s, cpT19 < s → s ≤ cpT20 →
      (s ∈ evChunk20.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk20.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_19.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk20 cpT19 cpLast19
    (UsedSet.ofChunksBalanced 5 compLists19) cpT20 cpLast20 h0 chunk_ok_20
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists19 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists20 (by decide)]
  exact mem_flatten_append_singleton compLists19 (evChunk20.map Prod.snd) m

private lemma chunk_ok_21 :
    checkChunk cpT20 cpLast20 (UsedSet.ofChunksBalanced 5 compLists20) evChunk21 cpT21 cpLast21 = true := rfl

private lemma step_chunk_21 :
    Inv cpT21 cpLast21 (UsedSet.ofChunksBalanced 5 compLists21) ∧
    (∀ s, cpT20 < s → s ≤ cpT21 →
      (s ∈ evChunk21.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk21.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_20.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk21 cpT20 cpLast20
    (UsedSet.ofChunksBalanced 5 compLists20) cpT21 cpLast21 h0 chunk_ok_21
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists20 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists21 (by decide)]
  exact mem_flatten_append_singleton compLists20 (evChunk21.map Prod.snd) m

private lemma chunk_ok_22 :
    checkChunk cpT21 cpLast21 (UsedSet.ofChunksBalanced 5 compLists21) evChunk22 cpT22 cpLast22 = true := rfl

private lemma step_chunk_22 :
    Inv cpT22 cpLast22 (UsedSet.ofChunksBalanced 5 compLists22) ∧
    (∀ s, cpT21 < s → s ≤ cpT22 →
      (s ∈ evChunk22.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk22.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_21.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk22 cpT21 cpLast21
    (UsedSet.ofChunksBalanced 5 compLists21) cpT22 cpLast22 h0 chunk_ok_22
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists21 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists22 (by decide)]
  exact mem_flatten_append_singleton compLists21 (evChunk22.map Prod.snd) m

private lemma chunk_ok_23 :
    checkChunk cpT22 cpLast22 (UsedSet.ofChunksBalanced 5 compLists22) evChunk23 cpT23 cpLast23 = true := rfl

private lemma step_chunk_23 :
    Inv cpT23 cpLast23 (UsedSet.ofChunksBalanced 5 compLists23) ∧
    (∀ s, cpT22 < s → s ≤ cpT23 →
      (s ∈ evChunk23.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk23.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_22.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk23 cpT22 cpLast22
    (UsedSet.ofChunksBalanced 5 compLists22) cpT23 cpLast23 h0 chunk_ok_23
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists22 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists23 (by decide)]
  exact mem_flatten_append_singleton compLists22 (evChunk23.map Prod.snd) m

private lemma chunk_ok_24 :
    checkChunk cpT23 cpLast23 (UsedSet.ofChunksBalanced 5 compLists23) evChunk24 cpT24 cpLast24 = true := rfl

private lemma step_chunk_24 :
    Inv cpT24 cpLast24 (UsedSet.ofChunksBalanced 5 compLists24) ∧
    (∀ s, cpT23 < s → s ≤ cpT24 →
      (s ∈ evChunk24.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk24.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_23.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk24 cpT23 cpLast23
    (UsedSet.ofChunksBalanced 5 compLists23) cpT24 cpLast24 h0 chunk_ok_24
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists23 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists24 (by decide)]
  exact mem_flatten_append_singleton compLists23 (evChunk24.map Prod.snd) m

private lemma chunk_ok_25 :
    checkChunk cpT24 cpLast24 (UsedSet.ofChunksBalanced 5 compLists24) evChunk25 cpT25 cpLast25 = true := rfl

private lemma step_chunk_25 :
    Inv cpT25 cpLast25 (UsedSet.ofChunksBalanced 5 compLists25) ∧
    (∀ s, cpT24 < s → s ≤ cpT25 →
      (s ∈ evChunk25.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk25.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_24.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk25 cpT24 cpLast24
    (UsedSet.ofChunksBalanced 5 compLists24) cpT25 cpLast25 h0 chunk_ok_25
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists24 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists25 (by decide)]
  exact mem_flatten_append_singleton compLists24 (evChunk25.map Prod.snd) m

private lemma chunk_ok_26 :
    checkChunk cpT25 cpLast25 (UsedSet.ofChunksBalanced 5 compLists25) evChunk26 cpT26 cpLast26 = true := rfl

private lemma step_chunk_26 :
    Inv cpT26 cpLast26 (UsedSet.ofChunksBalanced 5 compLists26) ∧
    (∀ s, cpT25 < s → s ≤ cpT26 →
      (s ∈ evChunk26.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk26.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_25.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk26 cpT25 cpLast25
    (UsedSet.ofChunksBalanced 5 compLists25) cpT26 cpLast26 h0 chunk_ok_26
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists25 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists26 (by decide)]
  exact mem_flatten_append_singleton compLists25 (evChunk26.map Prod.snd) m

private lemma chunk_ok_27 :
    checkChunk cpT26 cpLast26 (UsedSet.ofChunksBalanced 5 compLists26) evChunk27 cpT27 cpLast27 = true := rfl

private lemma step_chunk_27 :
    Inv cpT27 cpLast27 (UsedSet.ofChunksBalanced 5 compLists27) ∧
    (∀ s, cpT26 < s → s ≤ cpT27 →
      (s ∈ evChunk27.map Prod.fst → ¬ (A s).Prime) ∧
      (s ∉ evChunk27.map Prod.fst → (A s).Prime)) := by
  have h0 := step_chunk_26.1
  obtain ⟨_, hInv, hcls, _⟩ := checkChunk_sound evChunk27 cpT26 cpLast26
    (UsedSet.ofChunksBalanced 5 compLists26) cpT27 cpLast27 h0 chunk_ok_27
  refine ⟨Inv.congr_used hInv (fun m => ?_), hcls⟩
  rw [UsedSet.mem_insertList, UsedSet.mem_ofChunksBalanced 5 compLists26 (by decide),
    UsedSet.mem_ofChunksBalanced 5 compLists27 (by decide)]
  exact mem_flatten_append_singleton compLists26 (evChunk27.map Prod.snd) m

/-! ### Part 6: Unified classification on 1..12110 and all 43 run witnesses -/

private def timeBlocks : List (ℕ × ℕ × List ℕ) := [
  (0, cpT0, initCompTimes),
  (cpT0, cpT1, evChunk1.map Prod.fst),
  (cpT1, cpT2, evChunk2.map Prod.fst),
  (cpT2, cpT3, evChunk3.map Prod.fst),
  (cpT3, cpT4, evChunk4.map Prod.fst),
  (cpT4, cpT5, evChunk5.map Prod.fst),
  (cpT5, cpT6, evChunk6.map Prod.fst),
  (cpT6, cpT7, evChunk7.map Prod.fst),
  (cpT7, cpT8, evChunk8.map Prod.fst),
  (cpT8, cpT9, evChunk9.map Prod.fst),
  (cpT9, cpT10, evChunk10.map Prod.fst),
  (cpT10, cpT11, evChunk11.map Prod.fst),
  (cpT11, cpT12, evChunk12.map Prod.fst),
  (cpT12, cpT13, evChunk13.map Prod.fst),
  (cpT13, cpT14, evChunk14.map Prod.fst),
  (cpT14, cpT15, evChunk15.map Prod.fst),
  (cpT15, cpT16, evChunk16.map Prod.fst),
  (cpT16, cpT17, evChunk17.map Prod.fst),
  (cpT17, cpT18, evChunk18.map Prod.fst),
  (cpT18, cpT19, evChunk19.map Prod.fst),
  (cpT19, cpT20, evChunk20.map Prod.fst),
  (cpT20, cpT21, evChunk21.map Prod.fst),
  (cpT21, cpT22, evChunk22.map Prod.fst),
  (cpT22, cpT23, evChunk23.map Prod.fst),
  (cpT23, cpT24, evChunk24.map Prod.fst),
  (cpT24, cpT25, evChunk25.map Prod.fst),
  (cpT25, cpT26, evChunk26.map Prod.fst),
  (cpT26, cpT27, evChunk27.map Prod.fst)
]

private lemma timeBlocks_sound :
    ∀ blk ∈ timeBlocks, ∀ s, blk.1 < s → s ≤ blk.2.1 →
      (s ∈ blk.2.2 → ¬ (A s).Prime) ∧ (s ∉ blk.2.2 → (A s).Prime) := by
  intro blk hblk
  simp only [timeBlocks, List.mem_cons, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun s hs1 hs2 => prefix_classify s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_1.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_2.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_3.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_4.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_5.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_6.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_7.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_8.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_9.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_10.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_11.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_12.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_13.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_14.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_15.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_16.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_17.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_18.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_19.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_20.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_21.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_22.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_23.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_24.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_25.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_26.2 s hs1 hs2
  · exact fun s hs1 hs2 => step_chunk_27.2 s hs1 hs2

private lemma timeBlocks_in_range :
    timeBlocks.all (fun blk => blk.2.2.all (fun x => Nat.ble (Nat.add blk.1 1) x && Nat.ble x blk.2.1)) = true := rfl

private def checkChain : ℕ → List (ℕ × ℕ × List ℕ) → ℕ → Bool
  | lo, [], hi => Nat.beq lo hi
  | lo, blk :: rest, hi =>
    Nat.beq blk.1 lo && Nat.ble (Nat.add lo 1) blk.2.1 && checkChain blk.2.1 rest hi

private lemma checkChain_cover :
    ∀ (l : List (ℕ × ℕ × List ℕ)) (lo hi s : ℕ),
      checkChain lo l hi = true → lo < s → s ≤ hi →
      ∃ blk ∈ l, blk.1 < s ∧ s ≤ blk.2.1
  | [], lo, hi, s, hc, h1, h2 => by
    simp only [checkChain, nat_beq_true] at hc
    omega
  | blk :: rest, lo, hi, s, hc, h1, h2 => by
    simp only [checkChain, Bool.and_eq_true, nat_beq_true, Nat.ble_eq, nat_add_eq] at hc
    rcases hc with ⟨⟨rfl, _⟩, hrest⟩
    by_cases hs : s ≤ blk.2.1
    · exact ⟨blk, List.mem_cons_self .., h1, hs⟩
    · obtain ⟨b, hb, hlt, hle⟩ := checkChain_cover rest blk.2.1 hi s hrest (by omega) h2
      exact ⟨b, List.mem_cons_of_mem _ hb, hlt, hle⟩

private lemma timeBlocks_chain : checkChain 0 timeBlocks 12110 = true := rfl

private lemma not_prime_of_mem_timeBlocks {blk : ℕ × ℕ × List ℕ} (hblk : blk ∈ timeBlocks)
    {s : ℕ} (hs : s ∈ blk.2.2) : ¬ (A s).Prime := by
  have hr := List.all_eq_true.mp (List.all_eq_true.mp timeBlocks_in_range blk hblk) s hs
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hr
  exact (timeBlocks_sound blk hblk s (by omega) hr.2).1 hs

private lemma prime_of_not_mem_timeBlocks {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 12110)
    (hnone : ∀ blk ∈ timeBlocks, s ∉ blk.2.2) : (A s).Prime := by
  obtain ⟨blk, hblk, h1, h2⟩ := checkChain_cover timeBlocks 0 12110 s timeBlocks_chain (by omega) hs
  exact (timeBlocks_sound blk hblk s h1 h2).2 (hnone blk hblk)

private def runWitnesses : List (ℕ × ℕ × ℕ) :=
  [(23, 2124, 2148), (27, 6616, 6644), (28, 8173, 8202), (29, 2288, 2318),
   (30, 4364, 4395), (35, 4123, 4159), (36, 3259, 3296), (37, 4163, 4201),
   (39, 12070, 12110), (40, 2866, 2907), (42, 4499, 4542), (43, 3104, 3148)]

private def checkWitness (w : ℕ × ℕ × ℕ) : Bool :=
  let n := w.1
  let t1 := w.2.1
  let t2 := w.2.2
  Nat.ble 1 n &&
  Nat.ble 1 t1 &&
  Nat.ble t2 12110 &&
  Nat.beq (Nat.add (Nat.add t1 n) 1) t2 &&
  timeBlocks.any (fun blk => blk.2.2.elem t1) &&
  timeBlocks.any (fun blk => blk.2.2.elem t2) &&
  timeBlocks.all (fun blk => blk.2.2.all (fun x => !Nat.ble (Nat.add t1 1) x || !Nat.ble x (Nat.sub t2 1)))

private lemma witnesses_ok :
    runWitnesses.all checkWitness = true := rfl

private lemma run_of_mem_witnesses {n t1 t2 : ℕ}
    (hw_mem : (n, t1, t2) ∈ runWitnesses) :
    ∃ j : ℕ, 1 ≤ j ∧ IsRunStart n j := by
  have hw := List.all_eq_true.mp witnesses_ok (n, t1, t2) hw_mem
  simp only [checkWitness, Bool.and_eq_true, Nat.ble_eq, nat_add_eq, nat_sub_eq, nat_beq_true,
    List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨_, ht1_1⟩, ht2_le⟩, hsum⟩, ⟨b1, hb1, ht1_b1⟩⟩, ⟨b2, hb2, ht2_b2⟩⟩, hnone_between⟩
  have hnp1 : ¬ (A t1).Prime := not_prime_of_mem_timeBlocks hb1 ht1_b1
  have hnp2 : ¬ (A t2).Prime := not_prime_of_mem_timeBlocks hb2 ht2_b2
  have hprime_mid : ∀ s, t1 < s → s < t2 → (A s).Prime := by
    intro s hs1 hs2
    apply prime_of_not_mem_timeBlocks (by omega) (by omega)
    intro blk hblk hs_blk
    rcases hnone_between blk hblk s hs_blk with h1 | h2
    · exact absurd (Nat.ble_eq.mpr (by omega : t1 + 1 ≤ s)) (by simp [h1])
    · exact absurd (Nat.ble_eq.mpr (by omega : s ≤ t2 - 1)) (by simp [h2])
  refine ⟨t1 + 1, by omega, hprime_mid (t1 + 1) (by omega) (by omega), ?_, ?_, ?_⟩
  · intro _ hlink
    rw [show t1 + 1 - 1 = t1 by omega] at hlink
    exact hnp1 hlink.1
  · intro i hi
    rw [show t1 + 1 + i = (t1 + i) + 1 by omega, linkIffPrimePair]
    exact ⟨hprime_mid (t1 + i + 1) (by omega) (by omega),
      hprime_mid (t1 + i + 2) (by omega) (by omega)⟩
  · intro hlink
    have hp := hlink.2.1
    rw [show t1 + 1 + n - 1 + 1 = t2 by omega] at hp
    exact hnp2 hp

theorem twelve_runs_solution :
    ∀ n : ℕ,
      n = 23 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 35 ∨
      n = 36 ∨ n = 37 ∨ n = 39 ∨ n = 40 ∨ n = 42 ∨ n = 43 →
      ∃ j : ℕ, 1 ≤ j ∧ IsRunStart n j := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_of_mem_witnesses (t1 := 2124) (t2 := 2148) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 6616) (t2 := 6644) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 8173) (t2 := 8202) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 2288) (t2 := 2318) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 4364) (t2 := 4395) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 4123) (t2 := 4159) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 3259) (t2 := 3296) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 4163) (t2 := 4201) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 12070) (t2 := 12110) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 2866) (t2 := 2907) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 4499) (t2 := 4542) (by simp [runWitnesses])
  · exact run_of_mem_witnesses (t1 := 3104) (t2 := 3148) (by simp [runWitnesses])

end OEISA381616H1R1H2

theorem OMA.solution : OMA.R_oeis_a381616_R1_H1_R1.H2 := by
  intro _
  exact OEISA381616H1R1H2.twelve_runs_solution
