import OMAReductions.R_oeis_a337476_R1

-- Step oeis-a337476.R1.H2: hypothesis H2 of reduction oeis-a337476.R1
-- Credit: @josephabickel
-- H2 := ∀ n : ℕ, 3 ≤ n → (∏ j ∈ Finset.range (Nat.primeCounting (Nat.nth Nat.Prime (A396829 n-1)/2)), (Nat.nth Nat.Prime (n-1+j) : ℚ)/((Nat.nth Nat.Prime (n-1+j) : ℚ)-1)) < 2

namespace OMA_oeis_a337476_R1_H2

open Finset Nat OMA.S_oeis_a337476


private def oddSmallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def isPrimeSmall (m : ℕ) : Bool :=
  if m < 2 then false
  else if m % 2 == 0 then m == 2
  else if m % 3 == 0 then m == 3
  else if m % 5 == 0 then m == 5
  else if m ≤ 127 then oddSmallPrimes.contains m
  else oddSmallPrimes.all (fun p => m % p != 0)

private lemma isPrimeSmall_iff_le127 :
    ∀ m < 128, (isPrimeSmall m = true ↔ m.Prime) := by decide

private lemma prime_mem_small_of_le127 :
    ∀ q < 128, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q ∈ oddSmallPrimes := by decide

private lemma oddSmallPrimes_lt128_check :
    oddSmallPrimes.all (fun p => p < 128 && isPrimeSmall p) = true := by decide

private lemma oddSmallPrimes_prime :
    ∀ p ∈ oddSmallPrimes, p.Prime ∧ p ≤ 127 := by
  intro p hp
  have h := List.all_eq_true.mp oddSmallPrimes_lt128_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(isPrimeSmall_iff_le127 p h.1).mp h.2, by omega⟩

private lemma isPrimeSmall_iff {m : ℕ} (hm : m < 16384) :
    isPrimeSmall m = true ↔ m.Prime := by
  by_cases h127 : m < 128
  · exact isPrimeSmall_iff_le127 m h127
  · have hm128 : 128 ≤ m := by omega
    have hm2 : ¬ m < 2 := by omega
    have hmle : ¬ m ≤ 127 := by omega
    constructor
    · intro h
      unfold isPrimeSmall at h
      rw [if_neg hm2] at h
      have h2 : m % 2 ≠ 0 := by
        intro h0; rw [if_pos (by simp [h0])] at h; simp at h; omega
      rw [if_neg (by simp [h2])] at h
      have h3 : m % 3 ≠ 0 := by
        intro h0; rw [if_pos (by simp [h0])] at h; simp at h; omega
      rw [if_neg (by simp [h3])] at h
      have h5 : m % 5 ≠ 0 := by
        intro h0; rw [if_pos (by simp [h0])] at h; simp at h; omega
      rw [if_neg (by simp [h5]), if_neg hmle] at h
      rw [List.all_eq_true] at h
      by_contra hnp
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hmin_sq : m.minFac * m.minFac ≤ m := by
        have := Nat.minFac_sq_le_self (by omega) hnp
        simpa [sq] using this
      have hmin_lt : m.minFac < 128 := by nlinarith
      rcases prime_mem_small_of_le127 m.minFac hmin_lt hmin_p with hq | hq | hq | hmem
      · rw [hq] at hmin_dvd; exact h2 (Nat.mod_eq_zero_of_dvd hmin_dvd)
      · rw [hq] at hmin_dvd; exact h3 (Nat.mod_eq_zero_of_dvd hmin_dvd)
      · rw [hq] at hmin_dvd; exact h5 (Nat.mod_eq_zero_of_dvd hmin_dvd)
      · have hne := h m.minFac hmem
        simp only [bne_iff_ne, ne_eq] at hne
        exact hne (Nat.mod_eq_zero_of_dvd hmin_dvd)
    · intro hp
      unfold isPrimeSmall
      rw [if_neg hm2]
      have hndvd : ∀ q, q.Prime → q ≤ 127 → m % q ≠ 0 := by
        intro q hqp hqle hmod
        have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqm
        · exact hqp.ne_one hq1
        · omega
      have h2 := hndvd 2 Nat.prime_two (by omega)
      have h3 := hndvd 3 Nat.prime_three (by omega)
      have h5 := hndvd 5 Nat.prime_five (by omega)
      rw [if_neg (by simp [h2]), if_neg (by simp [h3]), if_neg (by simp [h5]), if_neg hmle,
        List.all_eq_true]
      intro p hp_mem
      obtain ⟨hpp, hple⟩ := oddSmallPrimes_prime p hp_mem
      simp only [bne_iff_ne, ne_eq]
      exact hndvd p hpp hple

private def S : ℕ := 1000000000

private def comb (x y : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (x.1 + y.1, (x.2.1 * y.2.1) / S,
   (x.2.2.1 * y.2.2.1 + (S - 1)) / S,
   (x.2.2.2 * y.2.2.2 + (S - 1)) / S)

private def evalIco : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | _, _, 0 => (0, S, S, S)
  | 0, p, _ =>
    if isPrimeSmall p then
      (1, (S * (p + 1)) / p, (S * (p + 1) + (p - 1)) / p, (S * p + (p - 2)) / (p - 1))
    else
      (0, S, S, S)
  | d + 1, lo, len =>
    if len == 1 then
      if isPrimeSmall lo then
        (1, (S * (lo + 1)) / lo, (S * (lo + 1) + (lo - 1)) / lo, (S * lo + (lo - 2)) / (lo - 1))
      else
        (0, S, S, S)
    else
      let half := len / 2
      comb (evalIco d lo half) (evalIco d (lo + half) (len - half))

private def ValidRange (a b : ℕ) (res : ℕ × ℕ × ℕ × ℕ) : Prop :=
  a ≤ b ∧
  res.1 = ((Finset.Ico a b).filter Nat.Prime).card ∧
  (res.2.1 : ℚ) / (S : ℚ) ≤ ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 + 1 / (p : ℚ)) ∧
  ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 + 1 / (p : ℚ)) ≤ (res.2.2.1 : ℚ) / (S : ℚ) ∧
  ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (res.2.2.2 : ℚ) / (S : ℚ)

private lemma nat_div_le_rat (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hb' : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Nat.div_mul_le_self a b

private lemma rat_le_nat_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (((a + (b - 1)) / b : ℕ) : ℚ) := by
  have hb' : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have h1 : a ≤ (a + (b - 1)) / b * b := by
    have hmod := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    have hcomm : b * ((a + (b - 1)) / b) = (a + (b - 1)) / b * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h1

private lemma validRange_empty (a : ℕ) : ValidRange a a (0, S, S, S) := by
  have hS : (S : ℚ) ≠ 0 := by norm_num [S]
  refine ⟨le_rfl, by simp, ?_, ?_, ?_⟩ <;> simp [hS]

private lemma validRange_comb {a b c : ℕ} {x y : ℕ × ℕ × ℕ × ℕ}
    (hx : ValidRange a b x) (hy : ValidRange b c y) :
    ValidRange a c (comb x y) := by
  obtain ⟨hab, hcx, hlpx, hhpx, hhmx⟩ := hx
  obtain ⟨hbc, hcy, hlpy, hhpy, hhmy⟩ := hy
  have hdisj : Disjoint ((Finset.Ico a b).filter Nat.Prime) ((Finset.Ico b c).filter Nat.Prime) :=
    Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)
  have hunion : (Finset.Ico a c).filter Nat.Prime =
      (Finset.Ico a b).filter Nat.Prime ∪ (Finset.Ico b c).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico hab hbc]
  have hSpos : (0 : ℕ) < S := by norm_num [S]
  refine ⟨hab.trans hbc, ?_, ?_, ?_, ?_⟩
  · rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcx, ← hcy]; rfl
  · rw [hunion, Finset.prod_union hdisj]
    have h1 : (((x.2.1 * y.2.1) / S : ℕ) : ℚ) / (S : ℚ) ≤
        ((x.2.1 : ℚ) / (S : ℚ)) * ((y.2.1 : ℚ) / (S : ℚ)) := by
      have hdiv := nat_div_le_rat (x.2.1 * y.2.1) S hSpos
      have : (((x.2.1 * y.2.1) / S : ℕ) : ℚ) / (S : ℚ) ≤
          (((x.2.1 * y.2.1 : ℕ) : ℚ) / (S : ℚ)) / (S : ℚ) := by gcongr
      calc (((x.2.1 * y.2.1) / S : ℕ) : ℚ) / (S : ℚ)
          ≤ (((x.2.1 * y.2.1 : ℕ) : ℚ) / (S : ℚ)) / (S : ℚ) := this
        _ = ((x.2.1 : ℚ) / (S : ℚ)) * ((y.2.1 : ℚ) / (S : ℚ)) := by push_cast; ring
    exact h1.trans (mul_le_mul hlpx hlpy (by positivity) (Finset.prod_nonneg fun p hp => by positivity))
  · rw [hunion, Finset.prod_union hdisj]
    have hmul : (∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 + 1 / (p : ℚ))) *
        (∏ p ∈ (Finset.Ico b c).filter Nat.Prime, (1 + 1 / (p : ℚ))) ≤
        ((x.2.2.1 : ℚ) / (S : ℚ)) * ((y.2.2.1 : ℚ) / (S : ℚ)) :=
      mul_le_mul hhpx hhpy (Finset.prod_nonneg fun p hp => by positivity) (by positivity)
    refine hmul.trans ?_
    have hceil := rat_le_nat_ceil_div (x.2.2.1 * y.2.2.1) S hSpos
    have : (((x.2.2.1 * y.2.2.1 : ℕ) : ℚ) / (S : ℚ)) / (S : ℚ) ≤
        (((x.2.2.1 * y.2.2.1 + (S - 1)) / S : ℕ) : ℚ) / (S : ℚ) := by gcongr
    calc ((x.2.2.1 : ℚ) / (S : ℚ)) * ((y.2.2.1 : ℚ) / (S : ℚ))
        = (((x.2.2.1 * y.2.2.1 : ℕ) : ℚ) / (S : ℚ)) / (S : ℚ) := by push_cast; ring
      _ ≤ _ := this
  · rw [hunion, Finset.prod_union hdisj]
    have hnonneg : ∀ A : Finset ℕ, (∀ p ∈ A, Nat.Prime p) →
        0 ≤ ∏ p ∈ A, ((p : ℚ) / ((p : ℚ) - 1)) := by
      intro A hA
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hA p hp).two_le
      exact div_nonneg (by linarith) (by linarith)
    have hmul : (∏ p ∈ (Finset.Ico a b).filter Nat.Prime, ((p : ℚ) / ((p : ℚ) - 1))) *
        (∏ p ∈ (Finset.Ico b c).filter Nat.Prime, ((p : ℚ) / ((p : ℚ) - 1))) ≤
        ((x.2.2.2 : ℚ) / (S : ℚ)) * ((y.2.2.2 : ℚ) / (S : ℚ)) :=
      mul_le_mul hhmx hhmy
        (hnonneg _ fun p hp => (Finset.mem_filter.mp hp).2) (by positivity)
    refine hmul.trans ?_
    have hceil := rat_le_nat_ceil_div (x.2.2.2 * y.2.2.2) S hSpos
    have : (((x.2.2.2 * y.2.2.2 : ℕ) : ℚ) / (S : ℚ)) / (S : ℚ) ≤
        (((x.2.2.2 * y.2.2.2 + (S - 1)) / S : ℕ) : ℚ) / (S : ℚ) := by gcongr
    calc ((x.2.2.2 : ℚ) / (S : ℚ)) * ((y.2.2.2 : ℚ) / (S : ℚ))
        = (((x.2.2.2 * y.2.2.2 : ℕ) : ℚ) / (S : ℚ)) / (S : ℚ) := by push_cast; ring
      _ ≤ _ := this

private lemma validRange_singleton {p : ℕ} (hp_lt : p < 16384) :
    ValidRange p (p + 1)
      (if isPrimeSmall p then
        (1, (S * (p + 1)) / p, (S * (p + 1) + (p - 1)) / p, (S * p + (p - 2)) / (p - 1))
      else (0, S, S, S)) := by
  have hSpos : (0 : ℚ) < (S : ℚ) := by norm_num [S]
  have hSne : (S : ℚ) ≠ 0 := hSpos.ne'
  by_cases h : isPrimeSmall p = true
  · rw [if_pos h]
    have hp : p.Prime := (isPrimeSmall_iff hp_lt).mp h
    have hp_pos : 0 < p := hp.pos
    have hp2 : 2 ≤ p := hp.two_le
    have hpm1_pos : 0 < p - 1 := by omega
    have hfilt : (Finset.Ico p (p + 1)).filter Nat.Prime = {p} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · intro ⟨⟨h1, h2⟩, _⟩; omega
      · intro hqp; subst hqp; exact ⟨⟨le_rfl, Nat.lt_succ_self q⟩, hp⟩
    refine ⟨Nat.le_succ p, ?_, ?_, ?_, ?_⟩
    · rw [hfilt, Finset.card_singleton]
    · rw [hfilt, Finset.prod_singleton]
      have hdiv := nat_div_le_rat (S * (p + 1)) p hp_pos
      have h1 : (((S * (p + 1)) / p : ℕ) : ℚ) / (S : ℚ) ≤
          (((S * (p + 1) : ℕ) : ℚ) / (p : ℚ)) / (S : ℚ) := by gcongr
      calc (((S * (p + 1)) / p : ℕ) : ℚ) / (S : ℚ)
          ≤ (((S * (p + 1) : ℕ) : ℚ) / (p : ℚ)) / (S : ℚ) := h1
        _ = 1 + 1 / (p : ℚ) := by
            have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
            push_cast; field_simp
    · rw [hfilt, Finset.prod_singleton]
      have hceil := rat_le_nat_ceil_div (S * (p + 1)) p hp_pos
      have h1 : (((S * (p + 1) : ℕ) : ℚ) / (p : ℚ)) / (S : ℚ) ≤
          (((S * (p + 1) + (p - 1)) / p : ℕ) : ℚ) / (S : ℚ) := by gcongr
      calc 1 + 1 / (p : ℚ)
          = (((S * (p + 1) : ℕ) : ℚ) / (p : ℚ)) / (S : ℚ) := by
            have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
            push_cast; field_simp
        _ ≤ _ := h1
    · rw [hfilt, Finset.prod_singleton]
      have hceil := rat_le_nat_ceil_div (S * p) (p - 1) hpm1_pos
      have h1 : (((S * p : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ)) / (S : ℚ) ≤
          (((S * p + ((p - 1) - 1)) / (p - 1) : ℕ) : ℚ) / (S : ℚ) := by gcongr
      have hsub : (p - 1) - 1 = p - 2 := by omega
      rw [hsub] at h1
      have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
      calc (p : ℚ) / ((p : ℚ) - 1)
          = (((S * p : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ)) / (S : ℚ) := by
            rw [hcast]; push_cast
            have hpm : (p : ℚ) - 1 ≠ 0 := by
              have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
              linarith
            field_simp
        _ ≤ _ := h1
  · rw [if_neg h]
    have hnp : ¬ p.Prime := fun hp => h ((isPrimeSmall_iff hp_lt).mpr hp)
    have hfilt : (Finset.Ico p (p + 1)).filter Nat.Prime = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, hqp⟩
      have : q = p := by omega
      subst this; exact hnp hqp
    refine ⟨Nat.le_succ p, ?_, ?_, ?_, ?_⟩
    · rw [hfilt]; simp
    · rw [hfilt]; simp [hSne]
    · rw [hfilt]; simp [hSne]
    · rw [hfilt]; simp [hSne]

private lemma validRange_evalIco :
    ∀ d lo len, lo + len ≤ 16384 → len ≤ 2 ^ d →
      ValidRange lo (lo + len) (evalIco d lo len) := by
  intro d
  induction d with
  | zero =>
    intro lo len hlt hlen
    have hlen' : len = 0 ∨ len = 1 := by simp at hlen; omega
    rcases hlen' with rfl | rfl
    · simpa [evalIco] using validRange_empty lo
    · simpa [evalIco] using validRange_singleton (by omega)
  | succ d ih =>
    intro lo len hlt hlen
    rcases len with _ | len
    · simpa [evalIco] using validRange_empty lo
    · by_cases h1 : len + 1 = 1
      · have hlen0 : len = 0 := by omega
        subst hlen0
        simpa [evalIco] using validRange_singleton (by omega)
      · have hne : (len + 1 == 1) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; exact h1
        simp only [evalIco, hne, Bool.false_eq_true, ↓reduceIte]
        have hhalf1 : (len + 1) / 2 ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hhalf2 : (len + 1) - (len + 1) / 2 ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hL := ih lo ((len + 1) / 2) (by omega) hhalf1
        have hR := ih (lo + (len + 1) / 2) ((len + 1) - (len + 1) / 2) (by omega) hhalf2
        have hsum : lo + (len + 1) / 2 + ((len + 1) - (len + 1) / 2) = lo + (len + 1) := by omega
        rw [hsum] at hR
        exact validRange_comb hL hR

private inductive SegTree
  | leaf (lo hi : ℕ) (val : ℕ × ℕ × ℕ × ℕ)
  | node (lo hi : ℕ) (val : ℕ × ℕ × ℕ × ℕ) (l r : SegTree)

private def SegTree.lo : SegTree → ℕ
  | .leaf lo _ _ => lo
  | .node lo _ _ _ _ => lo

private def SegTree.hi : SegTree → ℕ
  | .leaf _ hi _ => hi
  | .node _ hi _ _ _ => hi

private def SegTree.val : SegTree → ℕ × ℕ × ℕ × ℕ
  | .leaf _ _ v => v
  | .node _ _ v _ _ => v

private def SegTree.Valid : SegTree → Prop
  | .leaf lo hi v => ValidRange lo hi v
  | .node lo hi v l r =>
    l.lo = lo ∧ r.hi = hi ∧ l.hi = r.lo ∧ v = comb l.val r.val ∧ l.Valid ∧ r.Valid

private lemma SegTree.validRange : ∀ t : SegTree, t.Valid → ValidRange t.lo t.hi t.val
  | .leaf _ _ _, h => h
  | .node _ _ _ l r, ⟨hlo, hhi, hmid, hval, hl, hr⟩ => by
    simp only [SegTree.lo, SegTree.hi, SegTree.val]
    rw [← hlo, ← hhi, hval]
    have hL := l.validRange hl
    have hR := r.validRange hr
    rw [← hmid] at hR
    exact validRange_comb hL hR

private def checkSegTree : SegTree → Bool
  | .leaf lo hi v => lo ≤ hi && hi ≤ 16384 && hi - lo ≤ 512 && evalIco 9 lo (hi - lo) == v
  | .node lo hi v l r =>
    l.lo == lo && r.hi == hi && l.hi == r.lo && v == comb l.val r.val &&
    checkSegTree l && checkSegTree r

private lemma valid_of_checkSegTree : ∀ t : SegTree, checkSegTree t = true → t.Valid
  | .leaf lo hi v, h => by
    simp only [checkSegTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hle, hhi⟩, hlen⟩, heq⟩ := h
    have hv := validRange_evalIco 9 lo (hi - lo) (by omega) (by norm_num; omega)
    have hsub : lo + (hi - lo) = hi := by omega
    rw [hsub, heq] at hv
    exact hv
  | .node lo hi v l r, h => by
    simp only [checkSegTree, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hlo, hhi⟩, hmid⟩, hval⟩, hl⟩, hr⟩ := h
    exact ⟨hlo, hhi, hmid, hval, valid_of_checkSegTree l hl, valid_of_checkSegTree r hr⟩

private def querySegTree (t : SegTree) (a b : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if a == b then some (0, S, S, S)
  else match t with
  | .leaf lo hi v => if lo == a && hi == b then some v else none
  | .node lo hi v l r =>
    if lo == a && hi == b then some v
    else if b ≤ l.hi then querySegTree l a b
    else if r.lo ≤ a then querySegTree r a b
    else
      match querySegTree l a l.hi, querySegTree r r.lo b with
      | some v1, some v2 => some (comb v1 v2)
      | _, _ => none

private lemma querySegTree_valid :
    ∀ t : SegTree, t.Valid → ∀ a b res, querySegTree t a b = some res → ValidRange a b res := by
  intro t ht
  induction t with
  | leaf lo hi v =>
    intro a b res hq
    unfold querySegTree at hq
    by_cases hab : (a == b) = true
    · rw [if_pos hab] at hq
      simp only [beq_iff_eq] at hab; subst hab
      simp only [Option.some.injEq] at hq; subst hq
      exact validRange_empty a
    · rw [if_neg hab] at hq
      dsimp only at hq
      split_ifs at hq with hmatch
      · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨rfl, rfl⟩ := hmatch
        simp only [Option.some.injEq] at hq; subst hq
        exact ht
  | node lo hi v l r ihl ihr =>
    obtain ⟨hlo, hhi, hmid, hval, hl, hr⟩ := ht
    intro a b res hq
    unfold querySegTree at hq
    by_cases hab : (a == b) = true
    · rw [if_pos hab] at hq
      simp only [beq_iff_eq] at hab; subst hab
      simp only [Option.some.injEq] at hq; subst hq
      exact validRange_empty a
    · rw [if_neg hab] at hq
      dsimp only at hq
      split_ifs at hq with hmatch hleft hright
      · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨rfl, rfl⟩ := hmatch
        simp only [Option.some.injEq] at hq; subst hq
        exact (SegTree.node lo hi v l r).validRange ⟨hlo, hhi, hmid, hval, hl, hr⟩
      · exact ihl hl a b res hq
      · exact ihr hr a b res hq
      · cases h1 : querySegTree l a l.hi with
        | none => rw [h1] at hq; simp at hq
        | some v1 =>
          cases h2 : querySegTree r r.lo b with
          | none => rw [h1, h2] at hq; simp at hq
          | some v2 =>
            rw [h1, h2] at hq
            simp only [Option.some.injEq] at hq; subst hq
            have hv1 := ihl hl a l.hi v1 h1
            have hv2 := ihr hr r.lo b v2 h2
            rw [← hmid] at hv2
            exact validRange_comb hv1 hv2

private def segTree0 : SegTree :=
  .node 0 4272 (586, 9073211919, 9073222311, 14924480495)
    (.node 0 368 (73, 6449292551, 6449293409, 10604503327)
      (.node 0 67 (18, 4633671495, 4633671621, 7599514672)
        (.node 0 31 (10, 3876886353, 3876886406, 6331228779)
          (.node 0 17 (6, 3222377608, 3222377630, 5213541675)
            (.node 0 11 (4, 2742857138, 2742857146, 4375000002)
              (.leaf 0 5 (2, 1999999999, 2000000001, 3000000000))
              (.node 5 11 (2, 1371428570, 1371428572, 1458333334)
                (.leaf 5 7 (1, 1200000000, 1200000000, 1250000000))
                (.leaf 7 11 (1, 1142857142, 1142857143, 1166666667))))
            (.node 11 17 (2, 1174825172, 1174825176, 1191666668)
              (.leaf 11 12 (1, 1090909090, 1090909091, 1100000000))
              (.node 12 17 (1, 1076923076, 1076923077, 1083333334)
                (.leaf 12 13 (0, 1000000000, 1000000000, 1000000000))
                (.leaf 13 17 (1, 1076923076, 1076923077, 1083333334)))))
          (.node 17 31 (4, 1203113609, 1203113617, 1214381542)
            (.node 17 23 (2, 1114551082, 1114551085, 1121527779)
              (.leaf 17 18 (1, 1058823529, 1058823530, 1062500000))
              (.node 18 23 (1, 1052631578, 1052631579, 1055555556)
                (.leaf 18 19 (0, 1000000000, 1000000000, 1000000000))
                (.leaf 19 23 (1, 1052631578, 1052631579, 1055555556))))
            (.node 23 31 (2, 1079460268, 1079460271, 1082792209)
              (.leaf 23 24 (1, 1043478260, 1043478261, 1045454546))
              (.node 24 31 (1, 1034482758, 1034482759, 1035714286)
                (.leaf 24 29 (0, 1000000000, 1000000000, 1000000000))
                (.leaf 29 31 (1, 1034482758, 1034482759, 1035714286))))))
        (.node 31 67 (8, 1195204366, 1195204382, 1200322234)
          (.node 31 47 (4, 1111270562, 1111270569, 1114506727)
            (.node 31 41 (2, 1060156930, 1060156933, 1062037038)
              (.leaf 31 32 (1, 1032258064, 1032258065, 1033333334))
              (.node 32 41 (1, 1027027027, 1027027028, 1027777778)
                (.leaf 32 37 (0, 1000000000, 1000000000, 1000000000))
                (.leaf 37 41 (1, 1027027027, 1027027028, 1027777778))))
            (.node 41 47 (2, 1048213270, 1048213273, 1049404763)
              (.leaf 41 42 (1, 1024390243, 1024390244, 1025000000))
              (.node 42 47 (1, 1023255813, 1023255814, 1023809524)
                (.leaf 42 43 (0, 1000000000, 1000000000, 1000000000))
                (.leaf 43 47 (1, 1023255813, 1023255814, 1023809524)))))
          (.node 47 67 (4, 1075529585, 1075529592, 1076998644)
            (.node 47 61 (3, 1058182335, 1058182340, 1059342928)
              (.leaf 47 53 (1, 1021276595, 1021276596, 1021739131))
              (.node 53 61 (2, 1036136871, 1036136874, 1036803716)
                (.leaf 53 59 (1, 1018867924, 1018867925, 1019230770))
                (.leaf 59 61 (1, 1016949152, 1016949153, 1017241380))))
            (.node 61 67 (1, 1016393442, 1016393443, 1016666667)
              (.leaf 61 62 (1, 1016393442, 1016393443, 1016666667))
              (.node 62 67 (0, 1000000000, 1000000000, 1000000000)
                (.leaf 62 64 (0, 1000000000, 1000000000, 1000000000))
                (.leaf 64 67 (0, 1000000000, 1000000000, 1000000000)))))))
      (.node 67 368 (55, 1391832062, 1391832209, 1395418495)
        (.node 67 107 (9, 1113942979, 1113942997, 1115435685)
          (.node 67 83 (4, 1056525569, 1056525576, 1057338460)
            (.node 67 74 (3, 1043319001, 1043319006, 1043954428)
              (.leaf 67 71 (1, 1014925373, 1014925374, 1015151516))
              (.node 71 74 (2, 1027976075, 1027976078, 1028373017)
                (.leaf 71 73 (1, 1014084507, 1014084508, 1014285715))
                (.leaf 73 74 (1, 1013698630, 1013698631, 1013888889))))
            (.node 74 83 (1, 1012658227, 1012658228, 1012820513)
              (.leaf 74 79 (0, 1000000000, 1000000000, 1000000000))
              (.node 79 83 (1, 1012658227, 1012658228, 1012820513)
                (.leaf 79 80 (1, 1012658227, 1012658228, 1012820513))
                (.leaf 80 83 (0, 1000000000, 1000000000, 1000000000)))))
          (.node 83 107 (5, 1054345500, 1054345509, 1054946667)
            (.node 83 100 (3, 1033970235, 1033970240, 1034360856)
              (.leaf 83 89 (1, 1012048192, 1012048193, 1012195122))
              (.node 89 100 (2, 1021661067, 1021661070, 1021898676)
                (.leaf 89 97 (1, 1011235955, 1011235956, 1011363637))
                (.leaf 97 100 (1, 1010309278, 1010309279, 1010416667))))
            (.node 100 107 (2, 1019705853, 1019705856, 1019901962)
              (.leaf 100 101 (0, 1000000000, 1000000000, 1000000000))
              (.node 101 107 (2, 1019705853, 1019705856, 1019901962)
                (.leaf 101 103 (1, 1009900990, 1009900991, 1010000000))
                (.leaf 103 107 (1, 1009708737, 1009708738, 1009803922))))))
        (.node 107 368 (46, 1249464370, 1249464481, 1251007578)
          (.node 107 166 (11, 1086421912, 1086421934, 1087119930)
            (.node 107 114 (3, 1027620056, 1027620061, 1027876831)
              (.leaf 107 109 (1, 1009345794, 1009345795, 1009433963))
              (.node 109 114 (2, 1018105056, 1018105059, 1018270504)
                (.leaf 109 113 (1, 1009174311, 1009174312, 1009259260))
                (.leaf 113 114 (1, 1008849557, 1008849558, 1008928572))))
            (.node 114 166 (8, 1057221398, 1057221414, 1057636379)
              (.leaf 114 128 (1, 1007874015, 1007874016, 1007936508))
              (.node 128 166 (7, 1048961857, 1048961871, 1049308533)
                (.leaf 128 150 (4, 1029151661, 1029151668, 1029366122))
                (.leaf 150 166 (3, 1019249055, 1019249060, 1019373486)))))
          (.node 166 368 (35, 1150072874, 1150072952, 1150753972)
            (.node 166 234 (13, 1067712296, 1067712322, 1068070865)
              (.leaf 166 194 (6, 1033761903, 1033761914, 1033953450))
              (.node 194 234 (7, 1032841599, 1032841612, 1032997051)
                (.leaf 194 200 (2, 1010126775, 1010126778, 1010178315))
                (.leaf 200 234 (5, 1022487103, 1022487112, 1022588819))))
            (.node 234 368 (22, 1077137426, 1077137472, 1077413502)
              (.node 234 332 (16, 1058945402, 1058945435, 1059165400)
                (.leaf 234 272 (7, 1027742554, 1027742568, 1027853189))
                (.leaf 272 332 (9, 1030360569, 1030360586, 1030463699)))
              (.node 332 368 (6, 1017179379, 1017179390, 1017228755)
                (.leaf 332 337 (0, 1000000000, 1000000000, 1000000000))
                (.leaf 337 368 (6, 1017179379, 1017179390, 1017228755))))))))
    (.node 368 4272 (513, 1406853829, 1406855253, 1407371947)
      (.node 368 1611 (181, 1245201475, 1245201920, 1245598732)
        (.node 368 930 (85, 1152397286, 1152397478, 1152690708)
          (.node 368 591 (34, 1075570521, 1075570593, 1075741895)
            (.node 368 468 (18, 1043645956, 1043645993, 1043752620)
              (.leaf 368 380 (2, 1005326560, 1005326563, 1005340788))
              (.node 380 468 (16, 1038116367, 1038116400, 1038207772)
                (.leaf 380 465 (15, 1035898171, 1035898202, 1035984628))
                (.leaf 465 468 (1, 1002141327, 1002141328, 1002145923))))
            (.node 468 591 (16, 1030589459, 1030589491, 1030648330)
              (.leaf 468 522 (7, 1014138747, 1014138760, 1014167396))
              (.node 522 591 (9, 1016221363, 1016221380, 1016250703)
                (.leaf 522 524 (1, 1001912045, 1001912046, 1001915709))
                (.leaf 524 591 (8, 1014282011, 1014282026, 1014307584)))))
          (.node 591 930 (51, 1071428850, 1071428956, 1071530925)
            (.node 591 734 (23, 1035782218, 1035782263, 1035838239)
              (.leaf 591 644 (10, 1016353865, 1016353884, 1016380690))
              (.node 644 734 (13, 1019115737, 1019115762, 1019143957)
                (.leaf 644 674 (5, 1007616275, 1007616284, 1007627905))
                (.leaf 674 734 (8, 1011412541, 1011412556, 1011428873))))
            (.node 734 930 (28, 1034415181, 1034415237, 1034457779)
              (.leaf 734 747 (2, 1002700895, 1002700898, 1002704550))
              (.node 747 930 (26, 1031628860, 1031628912, 1031667582)
                (.leaf 747 824 (11, 1014077522, 1014077543, 1014095601))
                (.leaf 824 930 (15, 1017307689, 1017307718, 1017327736))))))
        (.node 930 1611 (96, 1080531420, 1080531625, 1080601000)
          (.node 930 1224 (42, 1040096100, 1040096185, 1040134732)
            (.node 930 1014 (12, 1012400295, 1012400318, 1012413153)
              (.leaf 930 931 (0, 1000000000, 1000000000, 1000000000))
              (.node 931 1014 (12, 1012400295, 1012400318, 1012413153)
                (.leaf 931 992 (9, 1009388061, 1009388078, 1009397884))
                (.leaf 992 1014 (3, 1002984218, 1002984223, 1002987195))))
            (.node 1014 1224 (30, 1027356576, 1027356636, 1027381685)
              (.leaf 1014 1122 (17, 1016071607, 1016071640, 1016086860))
              (.node 1122 1224 (13, 1011106471, 1011106496, 1011116003)
                (.leaf 1122 1182 (7, 1006088700, 1006088713, 1006094017))
                (.leaf 1182 1224 (6, 1004987405, 1004987416, 1004991567)))))
          (.node 1224 1611 (54, 1038876524, 1038876635, 1038904832)
            (.node 1224 1454 (31, 1023434526, 1023434589, 1023452369)
              (.leaf 1224 1250 (4, 1003238988, 1003238995, 1003241622))
              (.node 1250 1454 (27, 1020130337, 1020130391, 1020145443)
                (.leaf 1250 1347 (13, 1010076541, 1010076566, 1010084383))
                (.leaf 1347 1454 (14, 1009953500, 1009953527, 1009960613))))
            (.node 1454 1611 (23, 1015088409, 1015088454, 1015098370)
              (.leaf 1454 1494 (7, 1004738203, 1004738216, 1004741428))
              (.node 1494 1611 (16, 1010301396, 1010301427, 1010308067)
                (.leaf 1494 1580 (11, 1007148834, 1007148855, 1007153506))
                (.leaf 1580 1611 (5, 1003130185, 1003130194, 1003132155)))))))
      (.node 1611 4272 (332, 1129820240, 1129820979, 1129875866)
        (.node 1611 2694 (138, 1067592092, 1067592382, 1067626245)
          (.node 1611 2164 (72, 1039000104, 1039000251, 1039021553)
            (.node 1611 1870 (31, 1018076680, 1018076742, 1018087309)
              (.leaf 1611 1724 (15, 1009036876, 1009036905, 1009042353))
              (.node 1724 1870 (16, 1008958845, 1008958876, 1008963901)
                (.leaf 1724 1862 (15, 1008418718, 1008418747, 1008423480))
                (.leaf 1862 1870 (1, 1000535618, 1000535619, 1000535906))))
            (.node 1870 2164 (41, 1020551914, 1020551995, 1020562326)
              (.leaf 1870 1950 (11, 1005799382, 1005799403, 1005802465))
              (.node 1950 2164 (30, 1014667470, 1014667529, 1014674711)
                (.leaf 1950 1994 (5, 1002532290, 1002532299, 1002533582))
                (.leaf 1994 2164 (25, 1012104528, 1012104577, 1012110446)))))
          (.node 2164 2694 (66, 1027518754, 1027518887, 1027530412)
            (.node 2164 2342 (21, 1009310861, 1009310902, 1009315034)
              (.leaf 2164 2244 (8, 1003613258, 1003613273, 1003614905))
              (.node 2244 2342 (13, 1005677091, 1005677116, 1005679597)
                (.leaf 2244 2310 (9, 1003953155, 1003953172, 1003954910))
                (.leaf 2310 2342 (4, 1001717148, 1001717155, 1001717892))))
            (.node 2342 2694 (45, 1018039926, 1018040016, 1018047267)
              (.leaf 2342 2497 (20, 1008333880, 1008333919, 1008337394))
              (.node 2497 2694 (25, 1009625826, 1009625875, 1009629587)
                (.leaf 2497 2660 (18, 1006993065, 1006993100, 1006995822))
                (.leaf 2660 2694 (7, 1002614478, 1002614491, 1002615467))))))
        (.node 2694 4272 (194, 1058288319, 1058288723, 1058306566)
          (.node 2694 3344 (79, 1026670694, 1026670853, 1026679900)
            (.node 2694 3012 (40, 1014176889, 1014176968, 1014181999)
              (.leaf 2694 2792 (14, 1005120074, 1005120101, 1005121973))
              (.node 2792 3012 (26, 1009010680, 1009010731, 1009013857)
                (.leaf 2792 2845 (7, 1002485885, 1002485898, 1002486780))
                (.leaf 2845 3012 (19, 1006508616, 1006508653, 1006510885))))
            (.node 3012 3344 (39, 1012319158, 1012319235, 1012323134)
              (.leaf 3012 3211 (22, 1007091876, 1007091919, 1007094206))
              (.node 3211 3344 (17, 1005190472, 1005190505, 1005192094)
                (.leaf 3211 3222 (2, 1000621406, 1000621409, 1000621603))
                (.leaf 3222 3344 (15, 1004566229, 1004566258, 1004567651)))))
          (.node 3344 4272 (115, 1030796268, 1030796501, 1030804797)
            (.node 3344 3740 (51, 1014482403, 1014482504, 1014486624)
              (.leaf 3344 3362 (3, 1000894277, 1000894282, 1000894549))
              (.node 3362 3740 (48, 1013575986, 1013576081, 1013579927)
                (.leaf 3362 3642 (35, 1010016793, 1010016862, 1010019735))
                (.leaf 3642 3740 (13, 1003523895, 1003523920, 1003524873))))
            (.node 3740 4272 (64, 1016080974, 1016081102, 1016085153)
              (.node 3740 3882 (16, 1004197269, 1004197300, 1004198401)
                (.leaf 3740 3822 (8, 1002114911, 1002114926, 1002115485))
                (.leaf 3822 3882 (8, 1002077964, 1002077979, 1002078518)))
              (.node 3882 4272 (48, 1011834035, 1011834130, 1011837055)
                (.leaf 3882 4096 (26, 1006537315, 1006537366, 1006539012))
                (.leaf 4096 4272 (22, 1005262319, 1005262362, 1005263624))))))))

private def segTree1 : SegTree :=
  .node 4272 8388 (464, 1079216822, 1079217824, 1079231865)
    (.node 4272 5850 (182, 1036804761, 1036805140, 1036812648)
      (.node 4272 5056 (90, 1019471113, 1019471297, 1019475525)
        (.node 4272 4569 (33, 1007481224, 1007481291, 1007482989)
          (.leaf 4272 4328 (5, 1001165029, 1001165038, 1001165308))
          (.node 4328 4569 (28, 1006308846, 1006308902, 1006310327)
            (.leaf 4328 4482 (17, 1003865937, 1003865971, 1003866854))
            (.leaf 4482 4569 (11, 1002433502, 1002433523, 1002434060))))
        (.node 4569 5056 (57, 1011900857, 1011900971, 1011903462)
          (.leaf 4569 4784 (23, 1004934175, 1004934220, 1004935278))
          (.node 4784 5056 (34, 1006932476, 1006932544, 1006933962)
            (.leaf 4784 4994 (26, 1005329070, 1005329122, 1005330218))
            (.leaf 4994 5056 (8, 1001594907, 1001594922, 1001595241)))))
      (.node 5056 5850 (92, 1017002589, 1017002776, 1017005923)
        (.node 5056 5581 (60, 1011331163, 1011331284, 1011333425)
          (.leaf 5056 5148 (10, 1001962931, 1001962950, 1001963338))
          (.node 5148 5581 (50, 1009349879, 1009349980, 1009351726)
            (.leaf 5148 5280 (14, 1002688195, 1002688223, 1002688739))
            (.leaf 5280 5581 (36, 1006643825, 1006643896, 1006645120))))
        (.node 5581 5850 (32, 1005607883, 1005607946, 1005608929)
          (.leaf 5581 5690 (13, 1002305490, 1002305515, 1002305924))
          (.node 5690 5850 (19, 1003294797, 1003294834, 1003295406)
            (.leaf 5690 5802 (12, 1002090656, 1002090679, 1002091043))
            (.leaf 5802 5850 (7, 1001201629, 1001201642, 1001201849))))))
    (.node 5850 8388 (282, 1040906507, 1040907092, 1040913097)
      (.node 5850 6962 (126, 1019906434, 1019906691, 1019909848)
        (.node 5850 6422 (67, 1010969534, 1010969668, 1010971468)
          (.leaf 5850 6141 (32, 1005353981, 1005354044, 1005354941))
          (.node 6141 6422 (35, 1005585648, 1005585717, 1005586611)
            (.leaf 6141 6344 (26, 1004167699, 1004167750, 1004168419))
            (.leaf 6344 6422 (9, 1001412064, 1001412081, 1001412304))))
        (.node 6422 6962 (59, 1008839931, 1008840050, 1008841377)
          (.leaf 6422 6620 (20, 1003066797, 1003066836, 1003067309))
          (.node 6620 6962 (39, 1005755484, 1005755562, 1005756411)
            (.leaf 6620 6726 (12, 1001797585, 1001797608, 1001797878))
            (.leaf 6726 6962 (27, 1003950798, 1003950851, 1003951428)))))
      (.node 6962 8388 (156, 1020590196, 1020590512, 1020593240)
        (.node 6962 7500 (56, 1007787259, 1007787370, 1007788454)
          (.leaf 6962 7284 (35, 1004931733, 1004931802, 1004932496))
          (.node 7284 7500 (21, 1002841513, 1002841554, 1002841940)
            (.leaf 7284 7374 (9, 1001228560, 1001228577, 1001228746))
            (.leaf 7374 7500 (12, 1001610974, 1001610997, 1001611214))))
        (.node 7500 8388 (100, 1012704008, 1012704209, 1012705827)
          (.node 7500 8116 (70, 1009029972, 1009030112, 1009031280)
            (.leaf 7500 7604 (16, 1002119813, 1002119844, 1002120127))
            (.leaf 7604 8116 (54, 1006895542, 1006895650, 1006896531)))
          (.node 8116 8388 (30, 1003641157, 1003641216, 1003641658)
            (.leaf 8116 8192 (8, 1000981176, 1000981191, 1000981311))
            (.leaf 8192 8388 (22, 1002657374, 1002657417, 1002657738))))))

private def segTree2 : SegTree :=
  .node 8388 12518 (445, 1044174380, 1044175304, 1044179759)
    (.node 8388 10322 (216, 1023428747, 1023429186, 1023431749)
      (.node 8388 9342 (106, 1012030603, 1012030816, 1012032184)
        (.leaf 8388 8900 (58, 1006722408, 1006722524, 1006723299))
        (.node 8900 9342 (48, 1005272750, 1005272845, 1005273430)
          (.leaf 8900 9138 (25, 1002774215, 1002774264, 1002774573))
          (.leaf 9138 9342 (23, 1002491623, 1002491668, 1002491942))))
      (.node 9342 10322 (110, 1011262648, 1011262868, 1011264034)
        (.leaf 9342 9854 (59, 1006167712, 1006167829, 1006168479))
        (.node 9854 10322 (51, 1005063705, 1005063806, 1005064315)
          (.leaf 9854 10112 (27, 1002707263, 1002707316, 1002707593))
          (.leaf 10112 10322 (24, 1002350080, 1002350127, 1002350358)))))
    (.node 10322 12518 (229, 1020270716, 1020271180, 1020272978)
      (.node 10322 11412 (111, 1010270413, 1010270635, 1010271589)
        (.leaf 10322 10834 (50, 1004740979, 1004741078, 1004741529))
        (.node 10834 11412 (61, 1005503343, 1005503464, 1005503962)
          (.leaf 10834 11162 (36, 1003279364, 1003279435, 1003279734))
          (.leaf 11162 11412 (25, 1002216710, 1002216759, 1002216956))))
      (.node 11412 12518 (118, 1009898640, 1009898877, 1009899703)
        (.leaf 11412 11924 (51, 1004377906, 1004378007, 1004378382))
        (.node 11924 12518 (67, 1005496671, 1005496804, 1005497251)
          (.leaf 11924 12282 (41, 1003393444, 1003393525, 1003393801))
          (.leaf 12282 12518 (26, 1002096114, 1002096165, 1002096335)))))

private def segTree3 : SegTree :=
  .node 12518 16334 (399, 1028227584, 1028228401, 1028230428)
    (.node 12518 14734 (229, 1017007063, 1017007526, 1017008803)
      (.node 12518 13452 (99, 1007662848, 1007663045, 1007663641)
        (.leaf 12518 13030 (56, 1004394303, 1004394414, 1004394757))
        (.leaf 13030 13452 (43, 1003254245, 1003254330, 1003254580)))
      (.node 13452 14734 (130, 1009273157, 1009273418, 1009274088)
        (.leaf 13452 13710 (27, 1001988558, 1001988611, 1001988760))
        (.node 13710 14734 (103, 1007270142, 1007270349, 1007270867)
          (.leaf 13710 14222 (51, 1003662614, 1003662715, 1003662975))
          (.leaf 14222 14734 (52, 1003594364, 1003594468, 1003594724)))))
    (.node 14734 16334 (170, 1011032885, 1011033227, 1011033950)
      (.node 14734 15014 (31, 1002088906, 1002088967, 1002089109)
        (.leaf 14734 14748 (3, 1000203517, 1000203522, 1000203536))
        (.leaf 14748 15014 (28, 1001885006, 1001885061, 1001885189)))
      (.node 15014 16334 (139, 1008925335, 1008925614, 1008926193)
        (.leaf 15014 15526 (56, 1003674333, 1003674444, 1003674693))
        (.node 15526 16334 (83, 1005231779, 1005231945, 1005232273)
          (.leaf 15526 16033 (53, 1003368035, 1003368141, 1003368353))
          (.leaf 16033 16334 (30, 1001857488, 1001857547, 1001857662)))))

private def fullSegTree : SegTree :=
  .node 0 16334 (1894, 10513130230, 10513169700, 17293372830)
    (.node 0 8388 (1050, 9791962932, 9791983240, 16106974919) segTree0 segTree1)
    (.node 8388 16334 (844, 1073648900, 1073650704, 1073657401) segTree2 segTree3)

private lemma checkTree0 : checkSegTree segTree0 = true := by decide
private lemma checkTree1 : checkSegTree segTree1 = true := by decide
private lemma checkTree2 : checkSegTree segTree2 = true := by decide
private lemma checkTree3 : checkSegTree segTree3 = true := by decide

private lemma fullSegTree_valid : fullSegTree.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide,
      valid_of_checkSegTree _ checkTree0, valid_of_checkSegTree _ checkTree1⟩
  · exact ⟨by decide, by decide, by decide, by decide,
      valid_of_checkSegTree _ checkTree2, valid_of_checkSegTree _ checkTree3⟩

private def smallRows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 5, 31, 9, 23, 5, 17),
   (4, 7, 73, 18, 61, 10, 41),
   (5, 11, 149, 31, 127, 18, 79),
   (6, 13, 233, 46, 199, 25, 113),
   (7, 17, 367, 67, 331, 38, 193),
   (8, 19, 521, 91, 467, 51, 271),
   (9, 23, 733, 122, 673, 67, 379),
   (10, 29, 991, 158, 929, 90, 523),
   (11, 31, 1249, 194, 1181, 107, 643),
   (12, 37, 1579, 238, 1493, 132, 823),
   (13, 41, 1949, 284, 1861, 158, 1013),
   (14, 43, 2341, 334, 2243, 187, 1223),
   (15, 47, 2791, 392, 2693, 217, 1453),
   (16, 53, 3343, 456, 3221, 254, 1723),
   (17, 59, 3881, 522, 3739, 285, 1993),
   (18, 61, 4481, 591, 4327, 326, 2309),
   (19, 67, 5147, 668, 4993, 367, 2659),
   (20, 71, 5849, 749, 5689, 413, 3011),
   (21, 73, 6619, 835, 6421, 454, 3361),
   (22, 79, 7499, 929, 7283, 509, 3821),
   (23, 83, 8387, 1028, 8191, 564, 4271),
   (24, 89, 9341, 1133, 9137, 619, 4783),
   (25, 97, 10321, 1242, 10111, 676, 5279),
   (26, 101, 11411, 1352, 11161, 736, 5801),
   (27, 103, 12517, 1469, 12281, 800, 6343),
   (28, 107, 13709, 1594, 13451, 867, 6961),
   (29, 109, 15013, 1727, 14747, 938, 7603)]

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, A, B, t, pt1, M, C) := row
  match querySegTree fullSegTree 0 A, querySegTree fullSegTree A (B + 1),
        querySegTree fullSegTree 0 (pt1 + 1), querySegTree fullSegTree 0 (pt1 / 2 + 1),
        querySegTree fullSegTree A (C + 1) with
  | some qA, some qAB, some qPt, some qH, some qAC =>
    0 < t && qA.1 == n - 1 && qAB.1 == t && 2 * S < qAB.2.1 &&
    qPt.1 == t && qH.1 == M && qAC.1 == M && qAC.2.2.2 < 2 * S
  | _, _, _, _, _ => false

private lemma checkSmallRows_ok : smallRows.all checkRow = true := by decide

private def checkAnchor30 : Bool :=
  match querySegTree fullSegTree 0 113, querySegTree fullSegTree 113 16334,
        querySegTree fullSegTree 0 16033 with
  | some qA, some q30, some q1864 =>
    qA.1 == 29 && q30.1 == 1865 && q30.2.2.1 ≤ 2 * S && q1864.1 == 1864
  | _, _, _ => false

private lemma checkAnchor30_ok : checkAnchor30 = true := by decide


private noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

private lemma p_prime (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i

private lemma p_pos_R (i : ℕ) : (0 : ℝ) < (p i : ℝ) := Nat.cast_pos.mpr (p_prime i).pos

private lemma p_strictMono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma count_p (i : ℕ) : Nat.count Nat.Prime (p i) = i :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i

private lemma primeCounting_eq_count (m : ℕ) : Nat.primeCounting m = Nat.count Nat.Prime (m + 1) :=
  rfl

private lemma count_eq_card_filter_range (m : ℕ) :
    Nat.count Nat.Prime m = ((Finset.range m).filter Nat.Prime).card := by
  rw [Nat.count_eq_card_filter_range]

private lemma primeCounting_eq_card (m : ℕ) :
    Nat.primeCounting m = ((Finset.range (m + 1)).filter Nat.Prime).card :=
  count_eq_card_filter_range (m + 1)

private lemma primeCounting_p (i : ℕ) : Nat.primeCounting (p i) = i + 1 := by
  rw [primeCounting_eq_count, Nat.count_succ, if_pos (p_prime i), count_p]

private lemma gc_count_p : GaloisConnection (Nat.count Nat.Prime) p :=
  Nat.gc_count_nth Nat.infinite_setOfPred_prime

private lemma range_eq_range_union_Ico {A B : ℕ} (hAB : A ≤ B) :
    Finset.range B = Finset.range A ∪ Finset.Ico A B := by
  ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega

private lemma disjoint_range_Ico (A B : ℕ) : Disjoint (Finset.range A) (Finset.Ico A B) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega

private lemma count_Ico_add {A B : ℕ} (hAB : A ≤ B) :
    Nat.count Nat.Prime B = Nat.count Nat.Prime A + ((Finset.Ico A B).filter Nat.Prime).card := by
  rw [count_eq_card_filter_range, count_eq_card_filter_range, range_eq_range_union_Ico hAB,
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_range_Ico A B))]

private lemma filter_Ico_eq_image_p {A B k m : ℕ} (hAB : A ≤ B)
    (hk : Nat.count Nat.Prime A = k) (hm : ((Finset.Ico A B).filter Nat.Prime).card = m) :
    (Finset.Ico A B).filter Nat.Prime = (Finset.range m).image (fun j => p (k + j)) := by
  have hB : Nat.count Nat.Prime B = k + m := by rw [count_Ico_add hAB, hk, hm]
  have hinj : Function.Injective (fun j => p (k + j)) :=
    fun a b hab => Nat.add_left_cancel (p_strictMono.injective hab)
  have hsub : (Finset.range m).image (fun j => p (k + j)) ⊆ (Finset.Ico A B).filter Nat.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, p_prime (k + j)⟩
    · exact (gc_count_p A (k + j)).mp (by omega)
    · exact (gc_count_p.lt_iff_lt (a := B) (b := k + j)).mp (by omega)
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range, hm]

private noncomputable def rat (k t : ℕ) : ℚ :=
  ∏ j ∈ Finset.range t, (1 + 1 / (p (k + j) : ℚ))

/-! ### Part 3A: 6-wheel and 30-wheel bounds -/

private lemma primeCounting_add_six {x : ℕ} (hx : 3 ≤ x) :
    Nat.primeCounting (x + 6) ≤ Nat.primeCounting x + 2 := by
  rw [primeCounting_eq_card, primeCounting_eq_card,
    range_eq_range_union_Ico (A := x + 1) (B := x + 6 + 1) (by omega),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_range_Ico _ _))]
  gcongr
  have hcard : ((Finset.Ico (x + 1) (x + 6 + 1)).filter Nat.Prime).card ≤ ({1, 5} : Finset ℕ).card := by
    refine Finset.card_le_card_of_injOn (· % 6) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hq
      obtain ⟨⟨hq1, _⟩, hqp⟩ := hq
      have hnd2 : q % 2 ≠ 0 := by
        intro h0
        have := hqp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hnd3 : q % 3 ≠ 0 := by
        intro h0
        have := hqp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
        omega
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
  exact hcard.trans (by decide)

private lemma three_mul_primeCounting_le (x : ℕ) : 3 * Nat.primeCounting x ≤ x + 6 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 9
    · interval_cases x <;> decide
    · have hstep := primeCounting_add_six (x := x - 6) (by omega)
      have hsub : x - 6 + 6 = x := by omega
      rw [hsub] at hstep
      have hih := ih (x - 6) (by omega)
      omega

private lemma mod30_of_coprime {q : ℕ} (h2 : q % 2 ≠ 0) (h3 : q % 3 ≠ 0) (h5 : q % 5 ≠ 0) :
    q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 11 ∨ q % 30 = 13 ∨
    q % 30 = 17 ∨ q % 30 = 19 ∨ q % 30 = 23 ∨ q % 30 = 29 := by
  have hlt : q % 30 < 30 := Nat.mod_lt q (by decide)
  have hcheck : ∀ r ∈ Finset.range 30, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 →
      r = 1 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by decide
  exact hcheck (q % 30) (Finset.mem_range.mpr hlt) (by omega) (by omega) (by omega)

private lemma primeCounting_add_thirty {x : ℕ} (hx : 5 ≤ x) :
    Nat.primeCounting (x + 30) ≤ Nat.primeCounting x + 8 := by
  rw [primeCounting_eq_card, primeCounting_eq_card,
    range_eq_range_union_Ico (A := x + 1) (B := x + 30 + 1) (by omega),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_range_Ico _ _))]
  gcongr
  let cop30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  have hcard : ((Finset.Ico (x + 1) (x + 30 + 1)).filter Nat.Prime).card ≤ cop30.card := by
    refine Finset.card_le_card_of_injOn (· % 30) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hq
      obtain ⟨⟨hq1, _⟩, hqp⟩ := hq
      have hnd2 : q % 2 ≠ 0 := by
        intro h0; have := hqp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0); omega
      have hnd3 : q % 3 ≠ 0 := by
        intro h0; have := hqp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
      have hnd5 : q % 5 ≠ 0 := by
        intro h0; have := hqp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0); omega
      simp only [Finset.mem_coe, cop30, Finset.mem_insert, Finset.mem_singleton]
      exact mod30_of_coprime hnd2 hnd3 hnd5
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
  exact hcard.trans (by decide)

private lemma fifteen_mul_primeCounting_le (x : ℕ) : 15 * Nat.primeCounting x ≤ 4 * x + 44 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 35
    · interval_cases x <;> decide
    · have hstep := primeCounting_add_thirty (x := x - 30) (by omega)
      have hsub : x - 30 + 30 = x := by omega
      rw [hsub] at hstep
      have hih := ih (x - 30) (by omega)
      omega

private lemma p_three_eq : p 3 = 7 := by
  have h1 : Nat.count Nat.Prime 7 = 3 := by decide
  have h2 : Nat.count Nat.Prime 8 = 4 := by decide
  have hle : 7 ≤ p 3 := (gc_count_p 7 3).mp (by omega)
  have hlt : p 3 < 8 := (gc_count_p.lt_iff_lt (a := 8) (b := 3)).mp (by omega)
  omega

private lemma p_add_eight_ge {i : ℕ} (hi : 3 ≤ i) : p i + 30 ≤ p (i + 8) := by
  have hpi7 : 7 ≤ p i := by
    rw [← p_three_eq]
    exact p_strictMono.monotone hi
  by_contra hlt
  have hle : p (i + 8) ≤ (p i - 1) + 30 := by omega
  have h1 : i + 9 = Nat.primeCounting (p (i + 8)) := (primeCounting_p (i + 8)).symm
  have h2 : Nat.primeCounting (p (i + 8)) ≤ Nat.primeCounting ((p i - 1) + 30) :=
    Nat.monotone_primeCounting hle
  have h3 : Nat.primeCounting ((p i - 1) + 30) ≤ Nat.primeCounting (p i - 1) + 8 :=
    primeCounting_add_thirty (by omega)
  have h4 : Nat.primeCounting (p i - 1) = i := by
    rw [primeCounting_eq_count, show p i - 1 + 1 = p i by omega, count_p]
  omega

private lemma p_add_eight_mul_ge {i : ℕ} (hi : 3 ≤ i) (q : ℕ) : p i + 30 * q ≤ p (i + 8 * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep := p_add_eight_ge (i := i + 8 * q) (by omega)
    have hrew : i + 8 * (q + 1) = i + 8 * q + 8 := by ring
    rw [hrew]
    omega

/-! ### Part 3B: Elementary Real.log / Real.exp numerical lemmas -/

private lemma one_div_add_one_le_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (1 + 1 / x) := by
  have h1 : 0 < x / (x + 1) := by positivity
  have h2 := Real.log_le_sub_one_of_pos h1
  have h3 : 1 + 1 / x = (x / (x + 1))⁻¹ := by field_simp
  rw [h3, Real.log_inv]
  have h4 : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

private lemma log_one_add_le {x : ℝ} (hx : 0 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

private lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt x / 2)
  rw [Real.log_div hs.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h1
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

private lemma log_le_quarter_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (1 / 2) * Real.sqrt (Real.sqrt x) + 4.32 := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (Real.sqrt x) / 8)
  rw [Real.log_div hs2.ne' (by norm_num : (8 : ℝ) ≠ 0)] at h1
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog2 : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h4 : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    rw [Real.log_sqrt hs1.le, Real.log_sqrt hx.le]; ring
  linarith

private lemma log_three_lt : Real.log 3 < 1.11 := by
  have h : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  have h2 := Real.log_two_lt_d9
  norm_num at hl
  linarith

private lemma log_five_lt : Real.log 5 < 1.62 := by
  have h : (5 : ℝ) ^ 3 < (2 : ℝ) ^ 7 := by norm_num
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  have h2 := Real.log_two_lt_d9
  norm_num at hl
  linarith

private lemma log_seven_lt : Real.log 7 < 1.97 := by
  have h : (7 : ℝ) ^ 6 < (2 : ℝ) ^ 17 := by norm_num
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  have h2 := Real.log_two_lt_d9
  norm_num at hl
  linarith

private lemma log_113_gt : (4.71 : ℝ) < Real.log 113 := by
  have h : (2 : ℝ) ^ 34 < (113 : ℝ) ^ 5 := by norm_num
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  have h2 := Real.log_two_gt_d9
  norm_num at hl
  linarith

private lemma log_113_lt : Real.log 113 < 4.86 := by
  have h : (113 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow] at hl
  have h2 := Real.log_two_lt_d9
  norm_num at hl
  linarith

private lemma exp_seven_thirds_gt : (10.3 : ℝ) < Real.exp (7 / 3) := by
  have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1 : (10.3 : ℝ) ^ 3 < (2.71828 : ℝ) ^ 7 := by norm_num
  have h2 : (2.71828 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h3 : (Real.exp 1) ^ 7 = (Real.exp (7 / 3)) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have h4 : (10.3 : ℝ) ^ 3 < (Real.exp (7 / 3)) ^ 3 := by linarith
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (Real.exp_pos _).le hle 3
  linarith

private lemma exp_five_fourths_lt : Real.exp (5 / 4) < 3.5 := by
  have he : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : (Real.exp 1) ^ 5 < (2.7183 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num)
  have h2 : (2.7183 : ℝ) ^ 5 < (3.5 : ℝ) ^ 4 := by norm_num
  have h3 : (Real.exp 1) ^ 5 = (Real.exp (5 / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have h4 : (Real.exp (5 / 4)) ^ 4 < (3.5 : ℝ) ^ 4 := by linarith
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.5) hle 4
  linarith

/-! ### Part 3C: Chebyshev upper & lower bounds -/

private lemma chebyshev_upper {X : ℕ} (hX : 16000 ≤ X) :
    (Nat.primeCounting X : ℝ) ≤ 2.85 * (X : ℝ) / Real.log (X : ℝ) := by
  let s := Nat.sqrt X
  have hs_le : s ≤ X := Nat.sqrt_le_self X
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX16000 : (16000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hprod_le : (s + 1) ^ (Nat.primeCounting X - Nat.primeCounting s) ≤ 4 ^ X := by
    have hcard : ((Finset.Ioc s X).filter Nat.Prime).card =
        Nat.primeCounting X - Nat.primeCounting s := by
      have hdisj : Disjoint ((Finset.range (s + 1)).filter Nat.Prime)
          ((Finset.Ioc s X).filter Nat.Prime) := by
        refine Finset.disjoint_filter_filter ?_
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [Finset.mem_range] at hq1; rw [Finset.mem_Ioc] at hq2; omega
      have hunion : (Finset.range (X + 1)).filter Nat.Prime =
          (Finset.range (s + 1)).filter Nat.Prime ∪ (Finset.Ioc s X).filter Nat.Prime := by
        ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
        constructor
        · intro ⟨hq, hp⟩; by_cases hqs : q ≤ s <;> [left; right] <;> exact ⟨by omega, hp⟩
        · rintro (⟨hq, hp⟩ | ⟨⟨_, hq⟩, hp⟩) <;> exact ⟨by omega, hp⟩
      rw [primeCounting_eq_card, primeCounting_eq_card, hunion,
        Finset.card_union_of_disjoint hdisj]
      omega
    have h1 : (s + 1) ^ ((Finset.Ioc s X).filter Nat.Prime).card ≤
        ∏ q ∈ (Finset.Ioc s X).filter Nat.Prime, q := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod' fun q hq => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq
      omega
    have h2 : ∏ q ∈ (Finset.Ioc s X).filter Nat.Prime, q ≤ primorial X := by
      unfold primorial
      refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_Ioc] at hq
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hq.2⟩
      · intro q hq _
        rw [Finset.mem_filter] at hq
        exact hq.2.one_lt.le
    rw [← hcard]
    exact h1.trans (h2.trans (primorial_le_four_pow X))
  have hprod_leR : ((s + 1 : ℕ) : ℝ) ^ (Nat.primeCounting X - Nat.primeCounting s) ≤ (4 : ℝ) ^ X := by
    exact_mod_cast hprod_le
  have hlog_ineq : ((Nat.primeCounting X - Nat.primeCounting s : ℕ) : ℝ) * Real.log ((s + 1 : ℕ) : ℝ) ≤
      (X : ℝ) * Real.log 4 := by
    have hl := Real.log_le_log (by positivity) hprod_leR
    rw [Real.log_pow, Real.log_pow] at hl
    exact hl
  have hs_lt : (X : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by
    have : X < (s + 1) * (s + 1) := Nat.lt_succ_sqrt X
    exact_mod_cast (by simpa [sq] using this)
  have hlog_half : Real.log (X : ℝ) / 2 < Real.log ((s + 1 : ℕ) : ℝ) := by
    have hl := Real.log_lt_log hXpos hs_lt
    rw [Real.log_pow] at hl
    norm_num at hl
    push_cast at hl ⊢
    linarith
  have hdiff_le : ((Nat.primeCounting X - Nat.primeCounting s : ℕ) : ℝ) ≤
      (2 * Real.log 4) * (X : ℝ) / Real.log (X : ℝ) := by
    rw [le_div_iff₀ hlogX_pos]
    have hnn : (0 : ℝ) ≤ ((Nat.primeCounting X - Nat.primeCounting s : ℕ) : ℝ) := by positivity
    have hmul : ((Nat.primeCounting X - Nat.primeCounting s : ℕ) : ℝ) * (Real.log (X : ℝ) / 2) ≤
        ((Nat.primeCounting X - Nat.primeCounting s : ℕ) : ℝ) * Real.log ((s + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_half.le hnn
    linarith
  have hmono : Nat.primeCounting s ≤ Nat.primeCounting X := Nat.monotone_primeCounting hs_le
  have hpi_split : (Nat.primeCounting X : ℝ) =
      (Nat.primeCounting s : ℝ) + ((Nat.primeCounting X - Nat.primeCounting s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hmono).symm
  have hpis : (Nat.primeCounting s : ℝ) ≤ Real.sqrt (X : ℝ) / 3 + 2 := by
    have h6 : (3 * Nat.primeCounting s : ℝ) ≤ (s : ℝ) + 6 := by
      exact_mod_cast three_mul_primeCounting_le s
    have hs_sqrt : (s : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) hXpos.le]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le X : s ^ 2 ≤ X)
    linarith
  have hlog4 : Real.log 4 < 1.3863 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    norm_num; linarith
  have hsqX_ge : (126 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hXpos.le]; linarith
  have hsqsqX_ge : (11.2 : ℝ) ≤ Real.sqrt (Real.sqrt (X : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
  have hsq_sq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt hXpos.le
  have hsqsq_sq : Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ)) = Real.sqrt (X : ℝ) :=
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have htail : (Real.sqrt (X : ℝ) / 3 + 2) * Real.log (X : ℝ) ≤ 0.077 * (X : ℝ) := by
    have hlog_ub := log_le_quarter_sqrt_sqrt hXpos
    have h1 : (Real.sqrt (X : ℝ) / 3 + 2) * Real.log (X : ℝ) ≤
        (Real.sqrt (X : ℝ) / 3 + 2) * ((1 / 2) * Real.sqrt (Real.sqrt (X : ℝ)) + 4.32) :=
      mul_le_mul_of_nonneg_left hlog_ub (by positivity)
    have h2 : Real.sqrt (X : ℝ) / 3 + 2 ≤ 0.35 * Real.sqrt (X : ℝ) := by linarith
    have h3 : (1 / 2) * Real.sqrt (Real.sqrt (X : ℝ)) + 4.32 ≤ 0.08 * Real.sqrt (X : ℝ) := by
      have ha : (1 / 2 : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) ≤ 0.045 * Real.sqrt (X : ℝ) := by
        calc (1 / 2 : ℝ) * Real.sqrt (Real.sqrt (X : ℝ))
            ≤ 0.045 * (Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ))) := by nlinarith
          _ = 0.045 * Real.sqrt (X : ℝ) := by rw [hsqsq_sq]
      have hb : (4.32 : ℝ) ≤ 0.035 * Real.sqrt (X : ℝ) := by linarith
      linarith
    have h4 : (Real.sqrt (X : ℝ) / 3 + 2) * ((1 / 2) * Real.sqrt (Real.sqrt (X : ℝ)) + 4.32) ≤
        (0.35 * Real.sqrt (X : ℝ)) * (0.08 * Real.sqrt (X : ℝ)) :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have h5 : (0.35 * Real.sqrt (X : ℝ)) * (0.08 * Real.sqrt (X : ℝ)) = 0.028 * (X : ℝ) := by
      calc (0.35 * Real.sqrt (X : ℝ)) * (0.08 * Real.sqrt (X : ℝ))
          = 0.028 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = 0.028 * (X : ℝ) := by rw [hsq_sq]
    linarith
  rw [le_div_iff₀ hlogX_pos]
  rw [le_div_iff₀ hlogX_pos] at hdiff_le
  have h2log4 : (2 * Real.log 4) * (X : ℝ) ≤ 2.7726 * (X : ℝ) := by nlinarith
  have hpis_mul : (Nat.primeCounting s : ℝ) * Real.log (X : ℝ) ≤
      (Real.sqrt (X : ℝ) / 3 + 2) * Real.log (X : ℝ) :=
    mul_le_mul_of_nonneg_right hpis hlogX_pos.le
  rw [hpi_split, add_mul]
  linarith

private lemma centralBinom_le_with_bertrand {N : ℕ} (hN : 3 ≤ N) :
    Nat.centralBinom N ≤
      (2 * N) ^ Nat.primeCounting (Nat.sqrt (2 * N)) *
      4 ^ (2 * N / 3) *
      (2 * N) ^ (Nat.primeCounting (2 * N) - Nat.primeCounting N) := by
  have hNpos : 0 < N := by omega
  have h2Npos : 1 ≤ 2 * N := by omega
  have hcb_ne : N.centralBinom ≠ 0 := (Nat.centralBinom_pos N).ne'
  let f := fun q => q ^ N.centralBinom.factorization q
  let S_all := (Finset.range (2 * N + 1)).filter Nat.Prime
  have hprod_all : N.centralBinom = ∏ q ∈ S_all, f q := by
    have hself := Nat.prod_factorization_pow_eq_self hcb_ne
    rw [← hself, Finsupp.prod]
    refine Finset.prod_subset ?_ ?_
    · intro q hq
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      obtain ⟨hqp, hqdvd, _⟩ := hq
      rw [Finset.mem_filter, Finset.mem_range]
      have hle : q ≤ 2 * N := by
        have hfac : N.centralBinom ∣ (2 * N).factorial := by
          refine ⟨N.factorial * N.factorial, ?_⟩
          have hch := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
          have hsub : 2 * N - N = N := by omega
          rw [hsub] at hch
          change (2 * N).factorial = (2 * N).choose N * (N.factorial * N.factorial)
          linarith
        exact hqp.dvd_factorial.mp (hqdvd.trans hfac)
      exact ⟨by omega, hqp⟩
    · intro q _ hq
      rw [Finsupp.notMem_support_iff] at hq
      simp only [hq, pow_zero]
  let S1 := S_all.filter (· ≤ Nat.sqrt (2 * N))
  let S2 := S_all.filter (fun q => Nat.sqrt (2 * N) < q ∧ q ≤ 2 * N / 3)
  let S3 := S_all.filter (fun q => 2 * N / 3 < q ∧ q ≤ N)
  let S4 := S_all.filter (fun q => N < q)
  have hsqrt_le : Nat.sqrt (2 * N) ≤ 2 * N / 3 := by
    set k := 2 * N / 3
    have hk : 2 ≤ k := by omega
    have hdiv : 3 * k + (2 * N) % 3 = 2 * N := Nat.div_add_mod (2 * N) 3
    have hmod : (2 * N) % 3 < 3 := Nat.mod_lt (2 * N) (by decide)
    have h1 : 2 * N < (k + 1) * (k + 1) := by nlinarith
    have h2 : Nat.sqrt (2 * N) * Nat.sqrt (2 * N) ≤ 2 * N := Nat.sqrt_le (2 * N)
    by_contra hgt
    have : k + 1 ≤ Nat.sqrt (2 * N) := by omega
    nlinarith
  have hpart : S_all = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext q; simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      by_cases h1 : q ≤ Nat.sqrt (2 * N)
      · left; left; left; exact ⟨hq, h1⟩
      · by_cases h2 : q ≤ 2 * N / 3
        · left; left; right; exact ⟨hq, by omega, h2⟩
        · by_cases h3 : q ≤ N
          · left; right; exact ⟨hq, by omega, h3⟩
          · right; exact ⟨hq, by omega⟩
    · rintro (((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun q h1 h2 => by
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun q h1 h2 => by
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun q h1 h2 => by
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (⟨_, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> omega
  rw [hprod_all, hpart, Finset.prod_union hd1234, Finset.prod_union hd123, Finset.prod_union hd12]
  have hS3 : ∏ q ∈ S3, f q = 1 := by
    refine Finset.prod_eq_one fun q hq => ?_
    simp only [S3, S_all, Finset.mem_filter, Finset.mem_range] at hq
    have h0 : N.centralBinom.factorization q = 0 :=
      Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hq.2.2 (by omega)
    simp only [f, h0, pow_zero]
  rw [hS3, mul_one]
  have hS1 : ∏ q ∈ S1, f q ≤ (2 * N) ^ Nat.primeCounting (Nat.sqrt (2 * N)) := by
    have hle1 : ∏ q ∈ S1, f q ≤ ∏ _q ∈ S1, (2 * N) :=
      Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const] at hle1
    refine hle1.trans (Nat.pow_le_pow_right h2Npos ?_)
    rw [primeCounting_eq_card]
    refine Finset.card_le_card fun q hq => ?_
    simp only [S1, S_all, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨by omega, hq.1.2⟩
  have hS2 : ∏ q ∈ S2, f q ≤ 4 ^ (2 * N / 3) := by
    have hle1 : ∏ q ∈ S2, f q ≤ ∏ q ∈ S2, q := by
      refine Finset.prod_le_prod' fun q hq => ?_
      simp only [S2, S_all, Finset.mem_filter, Finset.mem_range] at hq
      have hfac : N.centralBinom.factorization q ≤ 1 :=
        Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hq.2.1)
      exact (Nat.pow_le_pow_right hq.1.2.one_lt.le hfac).trans (pow_one q).le
    have hle2 : ∏ q ∈ S2, q ≤ primorial (2 * N / 3) := by
      unfold primorial
      refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
      · intro q hq
        simp only [S2, S_all, Finset.mem_filter, Finset.mem_range] at hq ⊢
        exact ⟨by omega, hq.1.2⟩
      · intro q hq _
        rw [Finset.mem_filter] at hq; exact hq.2.one_lt.le
    exact hle1.trans (hle2.trans (primorial_le_four_pow (2 * N / 3)))
  have hS4 : ∏ q ∈ S4, f q ≤ (2 * N) ^ (Nat.primeCounting (2 * N) - Nat.primeCounting N) := by
    have hle1 : ∏ q ∈ S4, f q ≤ ∏ _q ∈ S4, (2 * N) :=
      Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const] at hle1
    refine hle1.trans (Nat.pow_le_pow_right h2Npos ?_)
    have hcard : S4.card = Nat.primeCounting (2 * N) - Nat.primeCounting N := by
      have hunion : (Finset.range (2 * N + 1)).filter Nat.Prime =
          (Finset.range (N + 1)).filter Nat.Prime ∪ S4 := by
        ext q; simp only [S4, S_all, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨hq, hp⟩; by_cases hqn : q ≤ N <;> [left; right]
          · exact ⟨by omega, hp⟩
          · exact ⟨⟨hq, hp⟩, by omega⟩
        · rintro (⟨hq, hp⟩ | ⟨⟨hq, hp⟩, _⟩) <;> exact ⟨by omega, hp⟩
      have hdisj : Disjoint ((Finset.range (N + 1)).filter Nat.Prime) S4 := by
        refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
        simp only [S4, S_all, Finset.mem_filter, Finset.mem_range] at h1 h2; omega
      rw [primeCounting_eq_card, primeCounting_eq_card, hunion,
        Finset.card_union_of_disjoint hdisj]
      omega
    exact hcard.le
  exact Nat.mul_le_mul (Nat.mul_le_mul hS1 hS2) hS4

private lemma chebyshev_lower {N : ℕ} (hN : 8000 ≤ N) :
    (N : ℝ) / (2.50 * Real.log (2 * (N : ℝ))) ≤
      (Nat.primeCounting (2 * N) : ℝ) - (Nat.primeCounting N : ℝ) - 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N16000 : (16000 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (8000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hcb_lo : 4 ^ N < N * Nat.centralBinom N :=
    Nat.four_pow_lt_mul_centralBinom N (by omega)
  have hcb_hi := centralBinom_le_with_bertrand (N := N) (by omega)
  have hcomb : (4 : ℝ) ^ N < (N : ℝ) *
      ((2 * (N : ℝ)) ^ Nat.primeCounting (Nat.sqrt (2 * N)) *
      (4 : ℝ) ^ (2 * N / 3) *
      (2 * (N : ℝ)) ^ (Nat.primeCounting (2 * N) - Nat.primeCounting N)) := by
    have : 4 ^ N < N * ((2 * N) ^ Nat.primeCounting (Nat.sqrt (2 * N)) *
        4 ^ (2 * N / 3) * (2 * N) ^ (Nat.primeCounting (2 * N) - Nat.primeCounting N)) :=
      lt_of_lt_of_le hcb_lo (Nat.mul_le_mul_left N hcb_hi)
    exact_mod_cast this
  have hlog := Real.log_lt_log (by positivity) hcomb
  rw [Real.log_pow, Real.log_mul hNpos.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hdiv3 : ((2 * N / 3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / 3 := by
    have : (2 * N / 3) * 3 ≤ 2 * N := Nat.div_mul_le_self (2 * N) 3
    have hR : ((2 * N / 3 : ℕ) : ℝ) * 3 ≤ 2 * (N : ℝ) := by exact_mod_cast this
    linarith
  have hlog4_gt : (1.38629 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9; norm_num; linarith
  have hlogN_lt : Real.log (N : ℝ) < Real.log (2 * (N : ℝ)) :=
    Real.log_lt_log hNpos (by linarith)
  have hpis : (Nat.primeCounting (Nat.sqrt (2 * N)) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) / 3 + 2 := by
    have h6 : (3 * Nat.primeCounting (Nat.sqrt (2 * N)) : ℝ) ≤ (Nat.sqrt (2 * N) : ℝ) + 6 := by
      exact_mod_cast three_mul_primeCounting_le (Nat.sqrt (2 * N))
    have hs : (Nat.sqrt (2 * N) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
      rw [Real.le_sqrt (by positivity) h2Npos.le]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (2 * N) : (Nat.sqrt (2 * N)) ^ 2 ≤ 2 * N)
    linarith
  have hsq_ge : (126 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) h2Npos.le]; linarith
  have hsqsq_ge : (11.2 : ℝ) ≤ Real.sqrt (Real.sqrt (2 * (N : ℝ))) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
  have hsq_sq : Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ)) = 2 * (N : ℝ) :=
    Real.mul_self_sqrt h2Npos.le
  have hsqsq_sq : Real.sqrt (Real.sqrt (2 * (N : ℝ))) * Real.sqrt (Real.sqrt (2 * (N : ℝ))) =
      Real.sqrt (2 * (N : ℝ)) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have htail : (Real.sqrt (2 * (N : ℝ)) / 3 + 4) * Real.log (2 * (N : ℝ)) ≤ 0.06 * (N : ℝ) := by
    have hlog_ub := log_le_quarter_sqrt_sqrt h2Npos
    have h1 : (Real.sqrt (2 * (N : ℝ)) / 3 + 4) * Real.log (2 * (N : ℝ)) ≤
        (Real.sqrt (2 * (N : ℝ)) / 3 + 4) *
          ((1 / 2) * Real.sqrt (Real.sqrt (2 * (N : ℝ))) + 4.32) :=
      mul_le_mul_of_nonneg_left hlog_ub (by positivity)
    have h2 : Real.sqrt (2 * (N : ℝ)) / 3 + 4 ≤ 0.37 * Real.sqrt (2 * (N : ℝ)) := by linarith
    have h3 : (1 / 2) * Real.sqrt (Real.sqrt (2 * (N : ℝ))) + 4.32 ≤
        0.08 * Real.sqrt (2 * (N : ℝ)) := by
      have ha : (1 / 2 : ℝ) * Real.sqrt (Real.sqrt (2 * (N : ℝ))) ≤
          0.045 * Real.sqrt (2 * (N : ℝ)) := by
        calc (1 / 2 : ℝ) * Real.sqrt (Real.sqrt (2 * (N : ℝ)))
            ≤ 0.045 * (Real.sqrt (Real.sqrt (2 * (N : ℝ))) * Real.sqrt (Real.sqrt (2 * (N : ℝ)))) := by
              nlinarith
          _ = 0.045 * Real.sqrt (2 * (N : ℝ)) := by rw [hsqsq_sq]
      have hb : (4.32 : ℝ) ≤ 0.035 * Real.sqrt (2 * (N : ℝ)) := by linarith
      linarith
    have h4 : (Real.sqrt (2 * (N : ℝ)) / 3 + 4) *
        ((1 / 2) * Real.sqrt (Real.sqrt (2 * (N : ℝ))) + 4.32) ≤
        (0.37 * Real.sqrt (2 * (N : ℝ))) * (0.08 * Real.sqrt (2 * (N : ℝ))) :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have h5 : (0.37 * Real.sqrt (2 * (N : ℝ))) * (0.08 * Real.sqrt (2 * (N : ℝ))) =
        0.0592 * (N : ℝ) := by
      calc (0.37 * Real.sqrt (2 * (N : ℝ))) * (0.08 * Real.sqrt (2 * (N : ℝ)))
          = 0.0296 * (Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ))) := by ring
        _ = 0.0296 * (2 * (N : ℝ)) := by rw [hsq_sq]
        _ = 0.0592 * (N : ℝ) := by ring
    linarith
  have hmono : Nat.primeCounting N ≤ Nat.primeCounting (2 * N) :=
    Nat.monotone_primeCounting (by omega)
  have hcast_diff : ((Nat.primeCounting (2 * N) - Nat.primeCounting N : ℕ) : ℝ) =
      (Nat.primeCounting (2 * N) : ℝ) - (Nat.primeCounting N : ℝ) :=
    Nat.cast_sub hmono
  rw [hcast_diff] at hlog
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hdiv3_mul : ((2 * N / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (N : ℝ) / 3) * Real.log 4 :=
    mul_le_mul_of_nonneg_right hdiv3 hlog4_pos.le
  have hpis_mul : (Nat.primeCounting (Nat.sqrt (2 * N)) : ℝ) * Real.log (2 * (N : ℝ)) ≤
      (Real.sqrt (2 * (N : ℝ)) / 3 + 2) * Real.log (2 * (N : ℝ)) :=
    mul_le_mul_of_nonneg_right hpis hlog2N_pos.le
  have hkey : 0.4 * (N : ℝ) ≤
      ((Nat.primeCounting (2 * N) : ℝ) - (Nat.primeCounting N : ℝ) - 1) * Real.log (2 * (N : ℝ)) := by
    have hN3 : 0.462 * (N : ℝ) ≤ ((N : ℝ) / 3) * Real.log 4 := by nlinarith
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Part 4: Elementary Mertens & Discrete Abel Summation -/

private lemma log_factorial_eq_sum_Icc (m : ℕ) :
    Real.log (m.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih, Finset.sum_Icc_succ_top (by omega), add_comm]

private lemma log_factorial_bounds {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 ≤ Real.log (m.factorial : ℝ) ∧
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log (m : ℝ) + 2 := by
  rw [log_factorial_eq_sum_Icc]
  constructor
  · have htel : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) * Real.log (n : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)) + ((n : ℝ) - 1) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _
        rcases n with _ | n
        · simp
        · have hih := ih (by omega)
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hkpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hstep : ((n + 1 : ℕ) : ℝ) * Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
            have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
            have hsub : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = 1 / ((n + 1 : ℕ) : ℝ) := by
              push_cast; field_simp; ring
            rw [hsub] at hl
            have := mul_le_mul_of_nonneg_left hl hkpos.le
            have hmul1 : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = 1 := by field_simp
            linarith
          rw [Real.log_div (by positivity) hkpos.ne'] at hstep
          have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          have hcast' : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
          have hmul_eq : ((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) =
              ((n + 1 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) + Real.log ((n + 2 : ℕ) : ℝ) := by
            rw [hcast]; ring
          rw [hcast']
          linarith
    linarith [htel m hm]
  · have htel : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)) + (n : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _
        rcases n with _ | n
        · have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          simpa using h1
        · have hih := ih (by omega)
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hk1pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          have hk2pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
          have hstep2 : 1 ≤ ((n + 3 : ℕ) : ℝ) * Real.log (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
            have hinv := one_div_add_one_le_log hk1pos
            have heq : 1 + 1 / ((n + 2 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
              push_cast; field_simp; ring
            have hcast3 : ((n + 2 : ℕ) : ℝ) + 1 = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
            rw [heq, hcast3] at hinv
            have := mul_le_mul_of_nonneg_left hinv hk2pos.le
            have hmul1 : ((n + 3 : ℕ) : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) = 1 := by field_simp
            linarith
          rw [Real.log_div hk2pos.ne' hk1pos.ne'] at hstep2
          have h2 : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
          have h3 : ((n + 1 + 1 + 1 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
          have hinc : ((n + 3 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
          have hinc2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          have hmul_eq : ((n + 3 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) =
              ((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) + Real.log ((n + 2 : ℕ) : ℝ) := by
            rw [hinc]; ring
          rw [h2, h3] at *
          linarith
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have htop : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤
        (m : ℝ) * Real.log (m : ℝ) + Real.log (m : ℝ) + 2 := by
      have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ))
      rw [Real.log_div (by positivity) hmpos.ne'] at hl
      have hsub : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
        push_cast; field_simp; ring
      rw [hsub] at hl
      have hmul := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
      have hle2 : ((m + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ≤ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [mul_one_div, div_le_iff₀ hmpos]; push_cast; linarith
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hmul hle2 ⊢
      nlinarith
    linarith [htel m hm]

private lemma log_factorial_eq_sum_padicVal (m : ℕ) :
    Real.log (m.factorial : ℝ) =
      ∑ q ∈ (Finset.range (m + 1)).filter Nat.Prime,
        (padicValNat q m.factorial : ℝ) * Real.log (q : ℝ) := by
  have hne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hself := Nat.prod_factorization_pow_eq_self hne
  have hnat : m.factorial =
      ∏ q ∈ (Finset.range (m + 1)).filter Nat.Prime, q ^ (m.factorial.factorization q) := by
    conv_lhs => rw [← hself]
    change (∏ q ∈ m.factorial.factorization.support, q ^ m.factorial.factorization q) = _
    refine Finset.prod_subset ?_ ?_
    · intro q hq
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hq.1.dvd_factorial.mp hq.2.1), hq.1⟩
    · intro q _ hq
      rw [Finsupp.notMem_support_iff] at hq
      rw [hq, pow_zero]
  have hnat2 : m.factorial =
      ∏ q ∈ (Finset.range (m + 1)).filter Nat.Prime, q ^ (padicValNat q m.factorial) := by
    conv_lhs => rw [hnat]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [Nat.factorization_def _ (Finset.mem_filter.mp hq).2]
  have hprod : (m.factorial : ℝ) =
      ∏ q ∈ (Finset.range (m + 1)).filter Nat.Prime, (q : ℝ) ^ (padicValNat q m.factorial) := by
    exact_mod_cast hnat2
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
  · intro q hq
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hq).2.ne_zero)

private noncomputable def mertensS (m : ℕ) : ℝ :=
  ∑ q ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ)

private lemma mertens_upper {m : ℕ} (hm : 100 ≤ m) :
    mertensS m ≤ Real.log (m : ℝ) + 0.50 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfac_ub := (log_factorial_bounds (by omega : 1 ≤ m)).2
  rw [log_factorial_eq_sum_padicVal] at hfac_ub
  have hterm : ∀ q ∈ (Finset.range (m + 1)).filter Nat.Prime,
      ((m : ℝ) / (q : ℝ) - 1) * Real.log (q : ℝ) ≤
        (padicValNat q m.factorial : ℝ) * Real.log (q : ℝ) := by
    intro q hq
    have hqle : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have : Fact q.Prime := ⟨hqp⟩
    have hdiv_le : m / q ≤ padicValNat q m.factorial := by
      rw [padicValNat_factorial (b := Nat.log q m + 2) (by omega)]
      have h1mem : 1 ∈ Finset.Ico 1 (Nat.log q m + 2) := by
        rw [Finset.mem_Ico]; omega
      have := Finset.single_le_sum (f := fun i => m / q ^ i) (fun _ _ => Nat.zero_le _) h1mem
      simpa using this
    have hdiv_R : (m : ℝ) / (q : ℝ) - 1 ≤ ((m / q : ℕ) : ℝ) := by
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
      have hmod := Nat.div_add_mod m q
      have hlt := Nat.mod_lt m hqp.pos
      have h1 : (m : ℝ) < ((m / q : ℕ) : ℝ) * (q : ℝ) + (q : ℝ) := by
        have : m < (m / q) * q + q := by
          have hcomm : q * (m / q) = (m / q) * q := Nat.mul_comm _ _
          omega
        exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hqpos]
      linarith
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    have hle : (m : ℝ) / (q : ℝ) - 1 ≤ (padicValNat q m.factorial : ℝ) :=
      hdiv_R.trans (by exact_mod_cast hdiv_le)
    exact mul_le_mul_of_nonneg_right hle hlogq
  have hsum_le : ∑ q ∈ (Finset.range (m + 1)).filter Nat.Prime,
      ((m : ℝ) / (q : ℝ) - 1) * Real.log (q : ℝ) ≤
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log (m : ℝ) + 2 :=
    (Finset.sum_le_sum hterm).trans hfac_ub
  have hsplit : ∑ q ∈ (Finset.range (m + 1)).filter Nat.Prime,
      ((m : ℝ) / (q : ℝ) - 1) * Real.log (q : ℝ) =
      (m : ℝ) * mertensS m - Real.log (primorial m : ℝ) := by
    have hprim : Real.log (primorial m : ℝ) =
        ∑ q ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (q : ℝ) := by
      unfold primorial
      rw [Nat.cast_prod, Real.log_prod]
      intro q hq; exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hq).2.ne_zero
    rw [hprim, mertensS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hsplit] at hsum_le
  have hprim_ub : Real.log (primorial m : ℝ) ≤ (m : ℝ) * Real.log 4 := by
    have h1 : (primorial m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast primorial_le_four_pow m
    have h2 := Real.log_le_log (by exact_mod_cast primorial_pos m) h1
    rwa [Real.log_pow] at h2
  have hlog4 : Real.log 4 < 1.3863 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; norm_num; linarith
  have hlogm_ub : Real.log (m : ℝ) + 2 ≤ 0.11 * (m : ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 100)
    rw [Real.log_div hmpos.ne' (by norm_num : (100 : ℝ) ≠ 0)] at hl
    have hlog100 : Real.log 100 < 4.86 := by
      have hlt : (100 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
      have h1 := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow] at h1
      have h2 := Real.log_two_lt_d9
      norm_num at h1
      linarith
    linarith
  have hfinal : (m : ℝ) * mertensS m ≤ (m : ℝ) * (Real.log (m : ℝ) + 0.50) := by
    have h1 : (m : ℝ) * Real.log 4 ≤ 1.3863 * (m : ℝ) := by nlinarith
    linarith
  exact le_of_mul_le_mul_left hfinal hmpos

private lemma odd_sqrt_tel_term {q : ℕ} (hq : 3 ≤ q) :
    Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
      1 / Real.sqrt ((q - 2 : ℕ) : ℝ) - 1 / Real.sqrt (q : ℝ) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hqm2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 2 ≤ q)
  have hqm2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hs1 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
  have hs2 : 0 < Real.sqrt ((q : ℝ) - 2) := Real.sqrt_pos.mpr hqm2_pos
  have h1 : Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
      1 / (Real.sqrt (q : ℝ) * ((q : ℝ) - 1)) := by
    have hls := log_le_sqrt hqpos
    have hdiv : Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        Real.sqrt (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
      div_le_div_of_nonneg_right hls (mul_pos hqpos hqm1_pos).le
    refine hdiv.trans_eq ?_
    have hqeq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
      Real.mul_self_sqrt hqpos.le
    have hne1 : Real.sqrt (q : ℝ) ≠ 0 := hs1.ne'
    have hne2 : (q : ℝ) - 1 ≠ 0 := hqm1_pos.ne'
    calc Real.sqrt (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
        = Real.sqrt (q : ℝ) / ((Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * ((q : ℝ) - 1)) := by
          rw [hqeq]
      _ = 1 / (Real.sqrt (q : ℝ) * ((q : ℝ) - 1)) := by field_simp
  refine h1.trans ?_
  rw [hqm2]
  have hdiff : 1 / Real.sqrt ((q : ℝ) - 2) - 1 / Real.sqrt (q : ℝ) =
      2 / (Real.sqrt ((q : ℝ) - 2) * Real.sqrt (q : ℝ) *
        (Real.sqrt (q : ℝ) + Real.sqrt ((q : ℝ) - 2))) := by
    have hmul : (Real.sqrt (q : ℝ) - Real.sqrt ((q : ℝ) - 2)) *
        (Real.sqrt (q : ℝ) + Real.sqrt ((q : ℝ) - 2)) = 2 := by
      have ha : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
      have hb : Real.sqrt ((q : ℝ) - 2) * Real.sqrt ((q : ℝ) - 2) = (q : ℝ) - 2 :=
        Real.mul_self_sqrt hqm2_pos.le
      nlinarith
    have hsum_ne : Real.sqrt (q : ℝ) + Real.sqrt ((q : ℝ) - 2) ≠ 0 := by linarith
    field_simp
    linarith
  rw [hdiff]
  have hden1 : 0 < Real.sqrt (q : ℝ) * ((q : ℝ) - 1) := mul_pos hs1 hqm1_pos
  have hden2 : 0 < Real.sqrt ((q : ℝ) - 2) * Real.sqrt (q : ℝ) *
      (Real.sqrt (q : ℝ) + Real.sqrt ((q : ℝ) - 2)) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hprod_le : Real.sqrt ((q : ℝ) - 2) * Real.sqrt (q : ℝ) ≤ (q : ℝ) - 1 := by
    have hsq : (Real.sqrt ((q : ℝ) - 2) * Real.sqrt (q : ℝ)) ^ 2 ≤ ((q : ℝ) - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hqm2_pos.le, Real.sq_sqrt hqpos.le]
      nlinarith
    nlinarith [mul_pos hs2 hs1]
  have hb : Real.sqrt ((q : ℝ) - 2) * Real.sqrt ((q : ℝ) - 2) = (q : ℝ) - 2 :=
    Real.mul_self_sqrt hqm2_pos.le
  nlinarith

private lemma sum_log_div_p_mul_pred_le_one (m : ℕ) :
    ∑ q ∈ (Finset.range (m + 1)).filter Nat.Prime,
      Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 := by
  let S := (Finset.range (m + 1)).filter Nat.Prime
  let S_lo := S.filter (· ≤ 7)
  let S_hi := S.filter (7 < ·)
  have hpart : S = S_lo ∪ S_hi := by
    ext q; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq; by_cases h7 : q ≤ 7 <;> [left; right] <;> exact ⟨hq, by omega⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun q h1 h2 => by
    simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2; omega
  change ∑ q ∈ S, _ ≤ 1
  rw [hpart, Finset.sum_union hdisj]
  have hlo : ∑ q ∈ S_lo, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
      Real.log 2 / 2 + Real.log 3 / 6 + Real.log 5 / 20 + Real.log 7 / 42 := by
    have hsub : S_lo ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro q hq
      simp only [S_lo, S, Finset.mem_filter] at hq
      have h7 : q ≤ 7 := hq.2
      have hqp : q.Prime := hq.1.2
      interval_cases q <;> norm_num at hqp <;> simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun q : ℕ => Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) hsub fun q hq _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    refine hle.trans_eq ?_
    norm_num [Finset.sum_insert, Finset.sum_singleton]
    ring
  have hlo_num : Real.log 2 / 2 + Real.log 3 / 6 + Real.log 5 / 20 + Real.log 7 / 42 < 0.665 := by
    have h2 := Real.log_two_lt_d9
    have h3 := log_three_lt
    have h5 := log_five_lt
    have h7 := log_seven_lt
    linarith
  have hhi : ∑ q ∈ S_hi, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / 3 := by
    let odds := (Finset.Ico 5 (m + 6)).image (fun j => 2 * j + 1)
    have hsub : S_hi ⊆ odds := by
      intro q hq
      simp only [S_hi, S, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨⟨hqm, hqp⟩, hq7⟩ := hq
      have hodd : q % 2 = 1 := by
        have h2 := hqp.eq_two_or_odd; omega
      have hq9 : q ≠ 9 := by intro h; rw [h] at hqp; norm_num at hqp
      rw [Finset.mem_image]
      exact ⟨q / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    have h1 : ∑ q ∈ S_hi, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        ∑ q ∈ odds, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
      rw [Finset.mem_image] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [Finset.mem_Ico] at hj
      have hq2 : (2 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * j + 1)
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    have hinj : Function.Injective (fun j => 2 * j + 1) := fun a b h => by dsimp only at h; omega
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at h1
    have h2 : ∑ j ∈ Finset.Ico 5 (m + 6),
        Real.log ((2 * j + 1 : ℕ) : ℝ) / (((2 * j + 1 : ℕ) : ℝ) * (((2 * j + 1 : ℕ) : ℝ) - 1)) ≤
        ∑ j ∈ Finset.Ico 5 (m + 6),
          (1 / Real.sqrt ((2 * j - 1 : ℕ) : ℝ) - 1 / Real.sqrt ((2 * j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have htel := odd_sqrt_tel_term (q := 2 * j + 1) (by omega)
      have hsub2 : 2 * j + 1 - 2 = 2 * j - 1 := by omega
      rwa [hsub2] at htel
    have h3 : ∑ j ∈ Finset.Ico 5 (m + 6),
        (1 / Real.sqrt ((2 * j - 1 : ℕ) : ℝ) - 1 / Real.sqrt ((2 * j + 1 : ℕ) : ℝ)) =
        1 / Real.sqrt 9 - 1 / Real.sqrt ((2 * (m + 5) + 1 : ℕ) : ℝ) := by
      clear h1 h2 hsub odds S_hi S_lo S hlo hlo_num hpart hdisj
      induction m with
      | zero => simp; norm_num
      | succ k ih =>
        rw [show k + 1 + 6 = (k + 6) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
        have hrew : 2 * (k + 6) - 1 = 2 * (k + 5) + 1 := by omega
        have hrew2 : 2 * (k + 1 + 5) + 1 = 2 * (k + 6) + 1 := by omega
        rw [hrew, hrew2]; ring
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpos_last : 0 ≤ 1 / Real.sqrt ((2 * (m + 5) + 1 : ℕ) : ℝ) := by positivity
    linarith [h1, h2, h3, hsqrt9, hpos_last]
  linarith

private lemma mertens_lower {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) - 2.0 ≤ mertensS m := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfac_lb := (log_factorial_bounds hm).1
  rw [log_factorial_eq_sum_padicVal] at hfac_lb
  have hterm : ∀ q ∈ (Finset.range (m + 1)).filter Nat.Prime,
      (padicValNat q m.factorial : ℝ) * Real.log (q : ℝ) ≤
        (m : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) +
        (m : ℝ) * (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have : Fact q.Prime := ⟨hqp⟩
    have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero q (by omega : m ≠ 0)
    have hltR : ((q - 1 : ℕ) : ℝ) * (padicValNat q m.factorial : ℝ) < (m : ℝ) := by
      exact_mod_cast hlt
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hqp.one_lt.le
    rw [hcast] at hltR
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hval_le : (padicValNat q m.factorial : ℝ) ≤ (m : ℝ) / ((q : ℝ) - 1) := by
      rw [le_div_iff₀ hqm1_pos]; linarith
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    have hmul := mul_le_mul_of_nonneg_right hval_le hlogq
    have hid : (m : ℝ) / ((q : ℝ) - 1) * Real.log (q : ℝ) =
        (m : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) +
        (m : ℝ) * (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
      have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
      have hqm1_ne : (q : ℝ) - 1 ≠ 0 := hqm1_pos.ne'
      field_simp; ring
    linarith
  have hsum_ub := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ub
  have htail := sum_log_div_p_mul_pred_le_one m
  have htail_mul : (m : ℝ) * (∑ q ∈ (Finset.range (m + 1)).filter Nat.Prime,
      Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤ (m : ℝ) := by
    nlinarith
  have hfinal : (m : ℝ) * (Real.log (m : ℝ) - 2.0) ≤ (m : ℝ) * mertensS m := by
    change (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 ≤ _ at hfac_lb
    unfold mertensS
    linarith
  exact le_of_mul_le_mul_left hfinal hmpos

private lemma mertensS_succ (k : ℕ) :
    mertensS (k + 1) - mertensS k =
      if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0 := by
  unfold mertensS
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]
    ring
  · ring

private lemma abel_sbp {A P : ℕ} (hAP : A ≤ P) :
    ∑ k ∈ Finset.Icc A P, (mertensS k - mertensS (k - 1)) / Real.log (k : ℝ) =
      mertensS P / Real.log (P : ℝ) - mertensS (A - 1) / Real.log (A : ℝ) +
      ∑ k ∈ Finset.Ico A P,
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction P, hAP using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    ring
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring

private lemma abel_tel {A P : ℕ} (hA : 2 ≤ A) (hAP : A ≤ P) :
    ∑ k ∈ Finset.Ico A P,
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) -
        2.01 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) =
    Real.log (Real.log (P : ℝ) / Real.log (A : ℝ)) -
      2.01 * (1 / Real.log (A : ℝ) - 1 / Real.log (P : ℝ)) := by
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  induction P, hAP using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlogm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    rw [Real.log_div hlogm_pos.ne' hlogA_pos.ne', Real.log_div hlogm1_pos.ne' hlogm_pos.ne',
      Real.log_div hlogm1_pos.ne' hlogA_pos.ne']
    ring

private lemma abel_recip_primes {A P : ℕ} (hA : 113 ≤ A) (hAP : A ≤ P) :
    Real.log (Real.log (P : ℝ) / Real.log (A : ℝ)) - 2.51 / Real.log (A : ℝ) ≤
      ∑ q ∈ (Finset.Icc A P).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hsum_eq : ∑ q ∈ (Finset.Icc A P).filter Nat.Prime, (1 : ℝ) / (q : ℝ) =
      ∑ k ∈ Finset.Icc A P, (mertensS k - mertensS (k - 1)) / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk_eq : k = (k - 1) + 1 := by omega
    have hdiff := mertensS_succ (k - 1)
    rw [← hk_eq] at hdiff
    rw [hdiff]
    have hlogk_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    split_ifs with hp
    · field_simp
    · simp
  rw [hsum_eq, abel_sbp hAP]
  have hterm : ∀ k ∈ Finset.Ico A P,
      Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) -
        2.01 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 100 ≤ k)
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      have hlt : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hkpos (by exact_mod_cast (Nat.le_succ k))
      have : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) :=
        one_div_le_one_div_of_le hlogk_pos hlt
      linarith
    have hSk : Real.log ((k + 1 : ℕ) : ℝ) - 2.01 ≤ mertensS k := by
      have hml := mertens_lower (m := k) (by omega)
      have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 0.01 := by
        rw [← Real.log_div (by positivity) hkpos.ne']
        have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
        have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp; ring
        rw [hsub] at hl
        have h100 : 1 / (k : ℝ) ≤ 0.01 := by rw [div_le_iff₀ hkpos]; linarith
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hSk hdiff_nn
    have hlog_step : Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) ≤
        Real.log ((k + 1 : ℕ) : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      have hl := Real.log_le_sub_one_of_pos (div_pos hlogk1_pos hlogk_pos)
      have hid : Real.log ((k + 1 : ℕ) : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 := by
        field_simp
      linarith
    linarith
  have hsum_lb : Real.log (Real.log (P : ℝ) / Real.log (A : ℝ)) -
      2.01 * (1 / Real.log (A : ℝ) - 1 / Real.log (P : ℝ)) ≤
      ∑ k ∈ Finset.Ico A P,
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    rw [← abel_tel (by omega) hAP]
    exact Finset.sum_le_sum hterm
  have hSP : 1 - 2 / Real.log (P : ℝ) ≤ mertensS P / Real.log (P : ℝ) := by
    have hml := mertens_lower (m := P) (by omega)
    have h1 : (Real.log (P : ℝ) - 2) / Real.log (P : ℝ) ≤ mertensS P / Real.log (P : ℝ) := by
      have hml' : Real.log (P : ℝ) - 2 ≤ mertensS P := by linarith
      gcongr
    rw [sub_div, div_self hlogP_pos.ne'] at h1
    exact h1
  have hSA : mertensS (A - 1) / Real.log (A : ℝ) ≤ 1 + 0.50 / Real.log (A : ℝ) := by
    have hmu := mertens_upper (m := A - 1) (by omega)
    have hlog_le : Real.log ((A - 1 : ℕ) : ℝ) ≤ Real.log (A : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < A - 1)) (by exact_mod_cast (Nat.sub_le A 1))
    have h1 : mertensS (A - 1) ≤ Real.log (A : ℝ) + 0.50 := by linarith
    have h2 : mertensS (A - 1) / Real.log (A : ℝ) ≤ (Real.log (A : ℝ) + 0.50) / Real.log (A : ℝ) := by gcongr
    rw [add_div, div_self hlogA_pos.ne'] at h2
    exact h2
  have hsimp : 2.01 * (1 / Real.log (A : ℝ) - 1 / Real.log (P : ℝ)) =
      2.01 / Real.log (A : ℝ) - 2.01 / Real.log (P : ℝ) := by ring
  have hdivA : 2.51 / Real.log (A : ℝ) = 2.01 / Real.log (A : ℝ) + 0.50 / Real.log (A : ℝ) := by ring
  have hdivP : 2.01 / Real.log (P : ℝ) - 2 / Real.log (P : ℝ) = 0.01 / Real.log (P : ℝ) := by ring
  have hposP : 0 ≤ 0.01 / Real.log (P : ℝ) := by positivity
  linarith

private lemma odd_recip_sq_sub_one_sum {A B : ℕ} (hA : 3 ≤ A) (hAodd : A % 2 = 1) :
    ∑ q ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) ^ 2 - 1) ≤
      1 / (2 * ((A : ℝ) - 1)) := by
  let a0 := A / 2
  let odds := (Finset.Ico a0 (B + a0 + 1)).image (fun j => 2 * j + 1)
  have hsub : (Finset.Icc A B).filter Nat.Prime ⊆ odds := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hqA, hqB⟩, hqp⟩ := hq
    have hodd : q % 2 = 1 := by
      have := hqp.eq_two_or_odd; omega
    rw [Finset.mem_image]
    exact ⟨q / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have h1 : ∑ q ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) ^ 2 - 1) ≤
      ∑ q ∈ odds, (1 : ℝ) / ((q : ℝ) ^ 2 - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
    rw [Finset.mem_image] at hq
    rcases hq with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    have hq3 : (3 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 1)
    have : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hinj : Function.Injective (fun j => 2 * j + 1) := fun x y h => by dsimp only at h; omega
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at h1
  have htel : ∑ j ∈ Finset.Ico a0 (B + a0 + 1), (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2 - 1) =
      1 / (4 * (a0 : ℝ)) - 1 / (4 * ((B + a0 + 1 : ℕ) : ℝ)) := by
    have hterm : ∀ j ∈ Finset.Ico a0 (B + a0 + 1),
        (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2 - 1) =
          1 / (4 * (j : ℝ)) - 1 / (4 * ((j + 1 : ℕ) : ℝ)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hsq : ((2 * j + 1 : ℕ) : ℝ) ^ 2 - 1 = 4 * (j : ℝ) * ((j : ℝ) + 1) := by
        push_cast; ring
      rw [hsq]
      push_cast
      have hne1 : (j : ℝ) ≠ 0 := hjpos.ne'
      have hne2 : (j : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [Finset.sum_congr rfl hterm]
    clear h1 hsub odds hterm
    induction B with
    | zero =>
      simp only [zero_add]
      have hsing : Finset.Ico a0 (a0 + 1) = {a0} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hsing, Finset.sum_singleton]
    | succ k ih =>
      rw [show k + 1 + a0 + 1 = (k + a0 + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega), ih]
      have hrew : k + a0 + 1 + 1 = k + 1 + a0 + 1 := by omega
      rw [hrew]; ring
  rw [htel] at h1
  have ha0 : 4 * (a0 : ℝ) = 2 * ((A : ℝ) - 1) := by
    have hnat : 2 * a0 + 1 = A := by omega
    have hR : 2 * (a0 : ℝ) + 1 = (A : ℝ) := by exact_mod_cast hnat
    linarith
  rw [ha0] at h1
  have hpos_last : 0 ≤ 1 / (4 * ((B + a0 + 1 : ℕ) : ℝ)) := by positivity
  linarith

/-! ### Part 5: Divergence & Split Main Analytic Steps for `n ≥ 30` -/

private lemma one_div_sub_sq_le_log {q : ℝ} (hq : 2 ≤ q) :
    1 / q - 1 / (q ^ 2 - 1) ≤ Real.log (1 + 1 / q) := by
  have h1 := one_div_add_one_le_log (by linarith : (0 : ℝ) < q)
  have hqne : q ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hqp1 : q + 1 ≠ 0 := by linarith
  have hsq : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
  rw [hsq]
  have hdiff : 1 / (q + 1) - (1 / q - 1 / ((q - 1) * (q + 1))) =
      1 / (q * (q - 1) * (q + 1)) := by field_simp; ring
  have hpos : 0 < 1 / (q * (q - 1) * (q + 1)) := div_pos one_pos (by nlinarith)
  linarith

private lemma exists_rat_gt_two (k : ℕ) : ∃ t : ℕ, 0 < t ∧ (2 : ℚ) < rat k t := by
  set A := max (p k) 113 with hA_def
  have hA113 : 113 ≤ A := le_max_right _ _
  have hApk : p k ≤ A := le_max_left _ _
  have hAodd : A % 2 = 1 := by
    rw [hA_def]
    rcases le_or_gt (p k) 113 with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h.le]
      have := (p_prime k).eq_two_or_odd; omega
  let target : ℕ := Nat.ceil (Real.exp (Real.exp 4 * Real.log (A : ℝ))) + A + 1
  have hPge : A ≤ target := by omega
  have hlog_ratio : (4 : ℝ) ≤ Real.log (Real.log (target : ℝ) / Real.log (A : ℝ)) := by
    have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
    have h1 : Real.exp (Real.exp 4 * Real.log (A : ℝ)) ≤ (target : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (Real.exp 4 * Real.log (A : ℝ)))
      have h2 : (Nat.ceil (Real.exp (Real.exp 4 * Real.log (A : ℝ))) : ℝ) ≤ (target : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 4 * Real.log (A : ℝ))) ≤ target)
      linarith
    have h2 : Real.exp 4 * Real.log (A : ℝ) ≤ Real.log (target : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 : Real.exp 4 ≤ Real.log (target : ℝ) / Real.log (A : ℝ) :=
      (le_div_iff₀ hlogA_pos).mpr h2
    have h4 := Real.log_le_log (Real.exp_pos _) h3
    rwa [Real.log_exp] at h4
  have habel := abel_recip_primes hA113 hPge
  have hlogA_gt : (4 : ℝ) < Real.log (A : ℝ) := by
    have h1 : Real.log 113 ≤ Real.log (A : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hA113)
    linarith [log_113_gt]
  have hsum_gt : (3 : ℝ) < ∑ q ∈ (Finset.Icc A target).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
    have hdiv : 2.51 / Real.log (A : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have hlog_sum : (2 : ℝ) < ∑ q ∈ (Finset.Icc A target).filter Nat.Prime,
      Real.log (1 + 1 / (q : ℝ)) := by
    have hterm : ∀ q ∈ (Finset.Icc A target).filter Nat.Prime,
        (1 : ℝ) / (q : ℝ) - 1 / ((q : ℝ) ^ 2 - 1) ≤ Real.log (1 + 1 / (q : ℝ)) := by
      intro q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      exact one_div_sub_sq_le_log hq2
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib] at hsum1
    have hodd := odd_recip_sq_sub_one_sum (B := target) (by omega) hAodd
    have hsmall : 1 / (2 * ((A : ℝ) - 1)) < 1 := by
      have hA_R : (113 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA113
      rw [div_lt_one (by linarith)]; linarith
    linarith
  let t := Nat.primeCounting target - k
  have hk_lt : k < Nat.primeCounting target := by
    have hle : p k ≤ target := hApk.trans hPge
    have : k + 1 = Nat.primeCounting (p k) := (primeCounting_p k).symm
    have := Nat.monotone_primeCounting hle
    omega
  refine ⟨t, by omega, ?_⟩
  have hsub : (Finset.Icc A target).filter Nat.Prime ⊆
      (Finset.Ico (p k) (target + 1)).filter Nat.Prime := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hq ⊢
    exact ⟨⟨hApk.trans hq.1.1, Nat.lt_succ_of_le hq.1.2⟩, hq.2⟩
  have hcard : ((Finset.Ico (p k) (target + 1)).filter Nat.Prime).card = t := by
    have := count_Ico_add (A := p k) (B := target + 1) (by omega)
    rw [count_p, ← primeCounting_eq_count] at this
    omega
  have hfilt := filter_Ico_eq_image_p (A := p k) (B := target + 1) (k := k) (m := t)
    (by omega) (count_p k) hcard
  have hprod_eq : (rat k t : ℝ) =
      ∏ q ∈ (Finset.Ico (p k) (target + 1)).filter Nat.Prime, (1 + 1 / (q : ℝ)) := by
    rw [hfilt, Finset.prod_image (fun a _ b _ h => Nat.add_left_cancel (p_strictMono.injective h))]
    unfold rat; push_cast; rfl
  have hlog_ge : (2 : ℝ) < Real.log (rat k t : ℝ) := by
    rw [hprod_eq, Real.log_prod (fun q _ => by positivity)]
    have hsum_mono : ∑ q ∈ (Finset.Icc A target).filter Nat.Prime, Real.log (1 + 1 / (q : ℝ)) ≤
        ∑ q ∈ (Finset.Ico (p k) (target + 1)).filter Nat.Prime, Real.log (1 + 1 / (q : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_
      exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    linarith
  have hrat_gt : (2 : ℝ) < (rat k t : ℝ) := by
    have hrat_pos : (0 : ℝ) < (rat k t : ℝ) := by
      rw [hprod_eq]; exact Finset.prod_pos fun q _ => by positivity
    have hexp : Real.exp 2 < (rat k t : ℝ) := by
      rw [← Real.exp_log hrat_pos]
      exact Real.exp_lt_exp.mpr hlog_ge
    have h2lt : (2 : ℝ) < Real.exp 2 := by
      have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
    linarith
  exact_mod_cast hrat_gt

private lemma step1_t_gt_248A {n t : ℕ} (hn : 30 ≤ n) (ht : 1 ≤ t)
    (hA113 : 113 ≤ p (n - 1)) (hrat_gt : (2 : ℚ) < rat (n - 1) t) :
    (2.48 : ℝ) * (p (n - 1) : ℝ) < (t : ℝ) := by
  set A := p (n - 1)
  have hA_R : (113 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA113
  have hrat_R : (2 : ℝ) < (rat (n - 1) t : ℝ) := by exact_mod_cast hrat_gt
  have hlog2 : Real.log 2 < ∑ j ∈ Finset.range t, (1 : ℝ) / (p (n - 1 + j) : ℝ) := by
    have hl := Real.log_lt_log (by norm_num) hrat_R
    have hcast : (rat (n - 1) t : ℝ) =
        ∏ j ∈ Finset.range t, (1 + 1 / (p (n - 1 + j) : ℝ)) := by
      unfold rat; push_cast; rfl
    rw [hcast, Real.log_prod (fun j _ => by positivity)] at hl
    have hle : ∑ j ∈ Finset.range t, Real.log (1 + 1 / (p (n - 1 + j) : ℝ)) ≤
        ∑ j ∈ Finset.range t, (1 : ℝ) / (p (n - 1 + j) : ℝ) :=
      Finset.sum_le_sum fun j _ => log_one_add_le (div_pos one_pos (p_pos_R _))
    linarith
  let Q := (t - 1) / 8
  have h8Q_lt : 8 * Q < t := by omega
  have hsum_group : ∑ j ∈ Finset.range t, (1 : ℝ) / (p (n - 1 + j) : ℝ) ≤
      ∑ q ∈ Finset.range (Q + 1), (8 : ℝ) / ((A : ℝ) + 30 * (q : ℝ)) := by
    have ht_le : t ≤ 8 * (Q + 1) := by omega
    have h1 : ∑ j ∈ Finset.range t, (1 : ℝ) / (p (n - 1 + j) : ℝ) ≤
        ∑ j ∈ Finset.range (8 * (Q + 1)), (1 : ℝ) / (p (n - 1 + j) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht_le) (fun _ _ _ => by positivity)
    have h2 : ∑ j ∈ Finset.range (8 * (Q + 1)), (1 : ℝ) / (p (n - 1 + j) : ℝ) ≤
        ∑ j ∈ Finset.range (8 * (Q + 1)), (1 : ℝ) / ((A : ℝ) + 30 * ((j / 8 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hge : A + 30 * (j / 8) ≤ p (n - 1 + j) :=
        (p_add_eight_mul_ge (i := n - 1) (by omega) (j / 8)).trans (p_strictMono.monotone (by omega))
      have hgeR : (A : ℝ) + 30 * ((j / 8 : ℕ) : ℝ) ≤ (p (n - 1 + j) : ℝ) := by exact_mod_cast hge
      exact one_div_le_one_div_of_le (by positivity) hgeR
    have h3 : ∑ j ∈ Finset.range (8 * (Q + 1)), (1 : ℝ) / ((A : ℝ) + 30 * ((j / 8 : ℕ) : ℝ)) =
        ∑ q ∈ Finset.range (Q + 1), (8 : ℝ) / ((A : ℝ) + 30 * (q : ℝ)) := by
      clear h1 h2 hlog2 hrat_R
      induction (Q + 1) with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih,
          range_eq_range_union_Ico (A := 8 * m) (B := 8 * (m + 1)) (by omega),
          Finset.sum_union (disjoint_range_Ico _ _)]
        congr 1
        have hconst : ∀ j ∈ Finset.Ico (8 * m) (8 * (m + 1)),
            (1 : ℝ) / ((A : ℝ) + 30 * ((j / 8 : ℕ) : ℝ)) =
            (1 : ℝ) / ((A : ℝ) + 30 * (m : ℝ)) := by
          intro j hj; rw [Finset.mem_Ico] at hj
          have : j / 8 = m := by omega
          rw [this]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico]
        have hcard8 : 8 * (m + 1) - 8 * m = 8 := by omega
        rw [hcard8, nsmul_eq_mul]; ring
    linarith
  have htel_Q : ∑ q ∈ Finset.range (Q + 1), (8 : ℝ) / ((A : ℝ) + 30 * (q : ℝ)) ≤
      8 / (A : ℝ) + (8 / 30) * Real.log (((A : ℝ) + 30 * (Q : ℝ)) / (A : ℝ)) := by
    clear hsum_group hlog2 h8Q_lt hrat_R
    induction Q with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep : (8 : ℝ) / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) ≤
          (8 / 30) * Real.log (((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) / ((A : ℝ) + 30 * (m : ℝ))) := by
        have hx : (0 : ℝ) < ((A : ℝ) + 30 * (m : ℝ)) / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) := by
          positivity
        have hl := Real.log_le_sub_one_of_pos hx
        have hinv : ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) / ((A : ℝ) + 30 * (m : ℝ)) =
            (((A : ℝ) + 30 * (m : ℝ)) / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)))⁻¹ := by field_simp
        rw [hinv, Real.log_inv]
        have hsub : ((A : ℝ) + 30 * (m : ℝ)) / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) - 1 =
            -(30 / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ))) := by
          push_cast; field_simp; ring
        have hmul := mul_le_mul_of_nonneg_left (show 30 / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) ≤
            -Real.log (((A : ℝ) + 30 * (m : ℝ)) / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ))) by linarith)
            (by norm_num : (0 : ℝ) ≤ 8 / 30)
        have h830 : (8 / 30 : ℝ) * (30 / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ))) =
            8 / ((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) := by ring
        linarith
      have hlog_add : Real.log (((A : ℝ) + 30 * (m : ℝ)) / (A : ℝ)) +
          Real.log (((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) / ((A : ℝ) + 30 * (m : ℝ))) =
          Real.log (((A : ℝ) + 30 * ((m + 1 : ℕ) : ℝ)) / (A : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp
      linarith
  have hlog_Q : (7 / 3 : ℝ) < Real.log (((A : ℝ) + 30 * (Q : ℝ)) / (A : ℝ)) := by
    have h8A : 8 / (A : ℝ) ≤ 8 / 113 := by gcongr
    have hl2 := Real.log_two_gt_d9
    linarith
  have hratio : (10.3 : ℝ) < ((A : ℝ) + 30 * (Q : ℝ)) / (A : ℝ) := by
    have h1 := exp_seven_thirds_gt
    have h2 := Real.exp_lt_exp.mpr hlog_Q
    rw [Real.exp_log (by positivity)] at h2
    linarith
  rw [lt_div_iff₀ (by positivity)] at hratio
  have h8Q_R : 8 * (Q : ℝ) < (t : ℝ) := by exact_mod_cast h8Q_lt
  linarith

private lemma step2_P_le_2X {n t : ℕ} (hn : 30 ≤ n) (ht : 1865 ≤ t)
    (hA113 : 113 ≤ p (n - 1)) (hX16000 : 16000 ≤ p (t - 1))
    (ht_lb : (2.48 : ℝ) * (p (n - 1) : ℝ) < (t : ℝ)) :
    p (n + t - 3) ≤ 2 * p (t - 1) := by
  set A := p (n - 1)
  set X := p (t - 1)
  have hA_R : (113 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA113
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hpiX_eq : Nat.primeCounting X = t := by
    simpa [X, Nat.sub_add_cancel (by omega : 1 ≤ t)] using primeCounting_p (t - 1)
  have hpiX_ub : (t : ℝ) ≤ 2.85 * (X : ℝ) / Real.log (X : ℝ) := by
    rw [← hpiX_eq]; exact chebyshev_upper hX16000
  have hdiff_lb := chebyshev_lower (N := X) (by omega)
  have hlogX_gt : (9.0 : ℝ) < Real.log (X : ℝ) := by
    have h1 : (2 : ℝ) ^ 13 < (X : ℝ) := by
      have : (16000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16000
      linarith
    have hl := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at hl
    have := Real.log_two_gt_d9; norm_num at hl; linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlog2X_le : Real.log (2 * (X : ℝ)) ≤ 1.08 * Real.log (X : ℝ) := by
    rw [Real.log_mul (by norm_num) hXpos.ne']
    have := Real.log_two_lt_d9
    linarith
  have hdiff_lb2 : (X : ℝ) / (2.70 * Real.log (X : ℝ)) ≤
      (Nat.primeCounting (2 * X) : ℝ) - (t : ℝ) := by
    rw [← hpiX_eq]
    have hlog2X_pos : 0 < Real.log (2 * (X : ℝ)) := by
      have hX16 : (16000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16000
      exact Real.log_pos (by linarith)
    have hdiv : (X : ℝ) / (2.70 * Real.log (X : ℝ)) ≤
        (X : ℝ) / (2.50 * Real.log (2 * (X : ℝ))) :=
      div_le_div_of_nonneg_left hXpos.le (by positivity) (by linarith)
    linarith
  have hn_le : (n : ℝ) ≤ 0.30 * (A : ℝ) := by
    have hpiA : Nat.primeCounting A = n := by
      simpa [A, Nat.sub_add_cancel (by omega : 1 ≤ n)] using primeCounting_p (n - 1)
    have h30 : (15 * n : ℝ) ≤ 4 * (A : ℝ) + 44 := by
      rw [← hpiA]; exact_mod_cast fifteen_mul_primeCounting_le A
    linarith
  have hX_div_ge : (t : ℝ) / 7.695 ≤ (X : ℝ) / (2.70 * Real.log (X : ℝ)) := by
    rw [le_div_iff₀ hlogX_pos] at hpiX_ub
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hn_lt_t : (n : ℝ) < (t : ℝ) / 7.695 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hn_lt_diff : (n : ℝ) < (Nat.primeCounting (2 * X) : ℝ) - (t : ℝ) := by linarith
  have hn_lt_nat : n + t ≤ Nat.primeCounting (2 * X) := by
    have : ((n + t : ℕ) : ℝ) < (Nat.primeCounting (2 * X) : ℝ) := by push_cast; linarith
    have : n + t < Nat.primeCounting (2 * X) := by exact_mod_cast this
    omega
  have hlt_count : n + t - 3 < Nat.count Nat.Prime (2 * X + 1) := by
    rw [← primeCounting_eq_count]; omega
  have hPlt : p (n + t - 3) < 2 * X + 1 :=
    (gc_count_p.lt_iff_lt (a := 2 * X + 1) (b := n + t - 3)).mp hlt_count
  omega

private lemma step3_logP_le_35_logA {n t : ℕ} (hn : 30 ≤ n) (ht : 1865 ≤ t)
    (hA113 : 113 ≤ p (n - 1)) (hrat_le : rat (n - 1) (t - 1) ≤ 2) :
    Real.log (p (n + t - 3) : ℝ) ≤ 3.5 * Real.log (p (n - 1) : ℝ) := by
  set A := p (n - 1)
  set P := p (n + t - 3)
  have hA_R : (113 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA113
  have hPgeA : A ≤ P := p_strictMono.monotone (by omega)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by
    have : (113 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (hA113.trans hPgeA)
    linarith)
  have hcard : ((Finset.Ico A (P + 1)).filter Nat.Prime).card = t - 1 := by
    have h1 := count_Ico_add (A := A) (B := P + 1) (by omega)
    have hcntP : Nat.count Nat.Prime (P + 1) = n + t - 2 := by
      rw [← primeCounting_eq_count]
      have := primeCounting_p (n + t - 3)
      change Nat.primeCounting P = n + t - 3 + 1 at this
      omega
    have hcntA : Nat.count Nat.Prime A = n - 1 := count_p (n - 1)
    omega
  have hfilt := filter_Ico_eq_image_p (A := A) (B := P + 1) (k := n - 1) (m := t - 1)
    (by omega) (count_p (n - 1)) hcard
  have hIcc_eq : (Finset.Icc A P).filter Nat.Prime = (Finset.Ico A (P + 1)).filter Nat.Prime := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, by omega⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, by omega⟩, hp⟩⟩
  have hrat_R : (rat (n - 1) (t - 1) : ℝ) ≤ 2 := by exact_mod_cast hrat_le
  have hrat_pos : (0 : ℝ) < (rat (n - 1) (t - 1) : ℝ) := by
    unfold rat; push_cast; exact Finset.prod_pos fun _ _ => by positivity
  have hlog_sum_le : ∑ q ∈ (Finset.Icc A P).filter Nat.Prime, Real.log (1 + 1 / (q : ℝ)) ≤
      Real.log 2 := by
    have hprod_eq : (rat (n - 1) (t - 1) : ℝ) =
        ∏ q ∈ (Finset.Icc A P).filter Nat.Prime, (1 + 1 / (q : ℝ)) := by
      rw [hIcc_eq, hfilt,
        Finset.prod_image (fun a _ b _ h => Nat.add_left_cancel (p_strictMono.injective h))]
      unfold rat; push_cast; rfl
    have hl := Real.log_le_log hrat_pos hrat_R
    rwa [hprod_eq, Real.log_prod (fun _ _ => by positivity)] at hl
  have hAodd : A % 2 = 1 := by
    have := (p_prime (n - 1)).eq_two_or_odd; omega
  have hrecip_le : ∑ q ∈ (Finset.Icc A P).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      Real.log 2 + 1 / (2 * ((A : ℝ) - 1)) := by
    have hterm : ∀ q ∈ (Finset.Icc A P).filter Nat.Prime,
        (1 : ℝ) / (q : ℝ) - 1 / ((q : ℝ) ^ 2 - 1) ≤ Real.log (1 + 1 / (q : ℝ)) := by
      intro q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      exact one_div_sub_sq_le_log hq2
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib] at hsum1
    have hodd := odd_recip_sq_sub_one_sum (B := P) (by omega) hAodd
    linarith
  have habel := abel_recip_primes hA113 hPgeA
  have hlogA_gt : (4.71 : ℝ) < Real.log (A : ℝ) := by
    have h1 : Real.log 113 ≤ Real.log (A : ℝ) :=
      Real.log_le_log (by norm_num) hA_R
    linarith [log_113_gt]
  have hratio_log : Real.log (Real.log (P : ℝ) / Real.log (A : ℝ)) < 5 / 4 := by
    have hl2 := Real.log_two_lt_d9
    have h1 : 1 / (2 * ((A : ℝ) - 1)) ≤ 1 / 224 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 2.51 / Real.log (A : ℝ) < 2.51 / 4.71 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlogA_gt
    linarith
  have hratio : Real.log (P : ℝ) / Real.log (A : ℝ) < 3.5 := by
    have h1 := Real.exp_lt_exp.mpr hratio_log
    rw [Real.exp_log (div_pos hlogP_pos hlogA_pos)] at h1
    linarith [exp_five_fourths_lt]
  exact ((div_lt_iff₀ hlogA_pos).mp hratio).le

private lemma analytic_main_ge30 {n t : ℕ} (hn : 30 ≤ n) (ht : 1865 ≤ t)
    (hA113 : 113 ≤ p (n - 1)) (hX16000 : 16000 ≤ p (t - 1))
    (hrat_gt : (2 : ℚ) < rat (n - 1) t)
    (hrat_le : rat (n - 1) (t - 1) ≤ 2) :
    (∏ j ∈ Finset.range (Nat.primeCounting (p (t - 1) / 2)),
      (p (n - 1 + j) : ℚ) / ((p (n - 1 + j) : ℚ) - 1)) < 2 := by
  set A := p (n - 1)
  set X := p (t - 1)
  set N := X / 2
  set M := Nat.primeCounting N
  set P := p (n + t - 3)
  have hA_R : (113 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA113
  have hN8000 : 8000 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have ht_lb := step1_t_gt_248A hn (by omega) hA113 hrat_gt
  have hP_le_2X := step2_P_le_2X hn ht hA113 hX16000 ht_lb
  have hlogP_ub := step3_logP_le_35_logA hn ht hA113 hrat_le
  have hPgeA : A ≤ P := p_strictMono.monotone (by omega)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by
    have : (113 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (hA113.trans hPgeA)
    linarith)
  have hM_le : M ≤ t - 1 := by
    have h1 : M ≤ Nat.primeCounting (X - 1) := Nat.monotone_primeCounting (by omega)
    have h2 : Nat.primeCounting (X - 1) = t - 1 := by
      rw [primeCounting_eq_count, show X - 1 + 1 = X by omega, count_p]
    omega
  suffices hreal :
      (∏ j ∈ Finset.range M, (p (n - 1 + j) : ℝ) / ((p (n - 1 + j) : ℝ) - 1)) <
      (rat (n - 1) (t - 1) : ℝ) by
    have hrat_R : (rat (n - 1) (t - 1) : ℝ) ≤ 2 := by exact_mod_cast hrat_le
    have hlt : (∏ j ∈ Finset.range M, (p (n - 1 + j) : ℝ) / ((p (n - 1 + j) : ℝ) - 1)) < 2 :=
      lt_of_lt_of_le hreal hrat_R
    exact_mod_cast hlt
  have hpos_L : 0 < ∏ j ∈ Finset.range M, (p (n - 1 + j) : ℝ) / ((p (n - 1 + j) : ℝ) - 1) := by
    refine Finset.prod_pos fun j _ => ?_
    have h2 : (2 : ℝ) ≤ (p (n - 1 + j) : ℝ) := by exact_mod_cast (p_prime _).two_le
    exact div_pos (by linarith) (by linarith)
  have hpos_R : 0 < (rat (n - 1) (t - 1) : ℝ) := by
    unfold rat; push_cast; exact Finset.prod_pos fun _ _ => by positivity
  rw [← Real.log_lt_log_iff hpos_L hpos_R]
  have hrat_eq : (rat (n - 1) (t - 1) : ℝ) =
      ∏ j ∈ Finset.range (t - 1), (1 + 1 / (p (n - 1 + j) : ℝ)) := by
    unfold rat; push_cast; rfl
  rw [hrat_eq, Real.log_prod, Real.log_prod]
  · rw [range_eq_range_union_Ico hM_le, Finset.sum_union (disjoint_range_Ico M (t - 1))]
    have hexcess :
        (∑ j ∈ Finset.range M, Real.log ((p (n - 1 + j) : ℝ) / ((p (n - 1 + j) : ℝ) - 1))) -
        (∑ j ∈ Finset.range M, Real.log (1 + 1 / (p (n - 1 + j) : ℝ))) ≤
        1 / (2 * ((A : ℝ) - 1)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range M,
          Real.log ((p (n - 1 + j) : ℝ) / ((p (n - 1 + j) : ℝ) - 1)) -
            Real.log (1 + 1 / (p (n - 1 + j) : ℝ)) ≤
          (1 : ℝ) / ((p (n - 1 + j) : ℝ) ^ 2 - 1) := by
        intro j _
        have hq2 : (2 : ℝ) ≤ (p (n - 1 + j) : ℝ) := by exact_mod_cast (p_prime _).two_le
        have hpos1 : (0 : ℝ) < (p (n - 1 + j) : ℝ) / ((p (n - 1 + j) : ℝ) - 1) :=
          div_pos (by linarith) (by linarith)
        have hpos2 : (0 : ℝ) < 1 + 1 / (p (n - 1 + j) : ℝ) := by positivity
        rw [← Real.log_div hpos1.ne' hpos2.ne']
        have hdiv_eq : ((p (n - 1 + j) : ℝ) / ((p (n - 1 + j) : ℝ) - 1)) /
            (1 + 1 / (p (n - 1 + j) : ℝ)) = 1 + 1 / ((p (n - 1 + j) : ℝ) ^ 2 - 1) := by
          have hqne : (p (n - 1 + j) : ℝ) ≠ 0 := by linarith
          have hqm1 : (p (n - 1 + j) : ℝ) - 1 ≠ 0 := by linarith
          have hqp1 : (p (n - 1 + j) : ℝ) + 1 ≠ 0 := by linarith
          have hsq : (p (n - 1 + j) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
          field_simp; ring
        rw [hdiv_eq]
        exact log_one_add_le (div_pos one_pos (by nlinarith))
      have h1 := Finset.sum_le_sum hterm
      have hAodd : A % 2 = 1 := by have := (p_prime (n - 1)).eq_two_or_odd; omega
      have hsub : (Finset.range M).image (fun j => p (n - 1 + j)) ⊆
          (Finset.Icc A P).filter Nat.Prime := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨p_strictMono.monotone (by omega), p_strictMono.monotone (by omega)⟩, p_prime _⟩
      have h2 : ∑ j ∈ Finset.range M, (1 : ℝ) / ((p (n - 1 + j) : ℝ) ^ 2 - 1) =
          ∑ q ∈ (Finset.range M).image (fun j => p (n - 1 + j)), (1 : ℝ) / ((q : ℝ) ^ 2 - 1) := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel (p_strictMono.injective h))]
      have h3 : ∑ q ∈ (Finset.range M).image (fun j => p (n - 1 + j)), (1 : ℝ) / ((q : ℝ) ^ 2 - 1) ≤
          ∑ q ∈ (Finset.Icc A P).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) ^ 2 - 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        have hqA : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
        exact div_nonneg zero_le_one (by nlinarith)
      exact h1.trans (h2.le.trans (h3.trans (odd_recip_sq_sub_one_sum (by omega) hAodd)))
    have htail : 1 / (10.1 * Real.log (P : ℝ)) ≤
        ∑ j ∈ Finset.Ico M (t - 1), Real.log (1 + 1 / (p (n - 1 + j) : ℝ)) := by
      have hterm : ∀ j ∈ Finset.Ico M (t - 1),
          1 / (4.001 * (N : ℝ)) ≤ Real.log (1 + 1 / (p (n - 1 + j) : ℝ)) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hqle : p (n - 1 + j) ≤ 4 * N + 2 := by
          have h1 : p (n - 1 + j) ≤ P := p_strictMono.monotone (by omega)
          omega
        have hqleR : (p (n - 1 + j) : ℝ) + 1 ≤ 4.001 * (N : ℝ) := by
          have h1 : (p (n - 1 + j) : ℝ) ≤ 4 * (N : ℝ) + 2 := by exact_mod_cast hqle
          have hN_R : (8000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8000
          linarith
        have h1 := one_div_add_one_le_log (p_pos_R (n - 1 + j))
        have h2 : 1 / (4.001 * (N : ℝ)) ≤ 1 / ((p (n - 1 + j) : ℝ) + 1) :=
          one_div_le_one_div_of_le (by linarith [p_pos_R (n - 1 + j)]) hqleR
        linarith
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_ge
      have hcheb := chebyshev_lower hN8000
      have ht_ge_pi2N : Nat.primeCounting (2 * N) ≤ t := by
        have hpiX : Nat.primeCounting X = t := by
          simpa [X, Nat.sub_add_cancel (by omega : 1 ≤ t)] using primeCounting_p (t - 1)
        rw [← hpiX]; exact Nat.monotone_primeCounting (by omega)
      have hcnt_ge : (N : ℝ) / (2.50 * Real.log (2 * (N : ℝ))) ≤ ((t - 1 - M : ℕ) : ℝ) := by
        have hcast : ((t - 1 - M : ℕ) : ℝ) = (t : ℝ) - 1 - (M : ℝ) := by
          rw [Nat.cast_sub hM_le, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        have htR : (Nat.primeCounting (2 * N) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_pi2N
        rw [hcast]; linarith
      have h2NleP : 2 * N ≤ P := (by omega : 2 * N ≤ X).trans (p_strictMono.monotone (by omega))
      have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := by
        have hN8 : (8000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8000
        exact Real.log_pos (by linarith)
      have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ Real.log (P : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2NleP)
      have hcnt_ge2 : (N : ℝ) / (2.50 * Real.log (P : ℝ)) ≤ ((t - 1 - M : ℕ) : ℝ) := by
        refine le_trans ?_ hcnt_ge
        exact div_le_div_of_nonneg_left hNpos.le (by positivity) (by linarith)
      have hmul : ((N : ℝ) / (2.50 * Real.log (P : ℝ))) * (1 / (4.001 * (N : ℝ))) ≤
          ((t - 1 - M : ℕ) : ℝ) * (1 / (4.001 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hcnt_ge2 (by positivity)
      have hsimp : ((N : ℝ) / (2.50 * Real.log (P : ℝ))) * (1 / (4.001 * (N : ℝ))) =
          1 / (10.0025 * Real.log (P : ℝ)) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        have hLPne : Real.log (P : ℝ) ≠ 0 := hlogP_pos.ne'
        field_simp; ring
      have h10 : 1 / (10.1 * Real.log (P : ℝ)) ≤ 1 / (10.0025 * Real.log (P : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hgap : 1 / (2 * ((A : ℝ) - 1)) < 1 / (10.1 * Real.log (P : ℝ)) := by
      rw [one_div_lt_one_div (by linarith) (by positivity)]
      have hlogA_lin : Real.log (A : ℝ) ≤ 3.86 + (A : ℝ) / 113 := by
        have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (A : ℝ) / 113)
        rw [Real.log_div (by linarith) (by norm_num : (113 : ℝ) ≠ 0)] at hl
        linarith [log_113_lt]
      have h1 : 10.1 * Real.log (P : ℝ) ≤ 35.35 * Real.log (A : ℝ) := by linarith
      linarith
    linarith
  · intro j _; exact (by positivity : (0 : ℝ) < 1 + 1 / (p (n - 1 + j) : ℝ)).ne'
  · intro j _
    have h2 : (2 : ℝ) ≤ (p (n - 1 + j) : ℝ) := by exact_mod_cast (p_prime _).two_le
    exact (_root_.div_pos (by linarith) (by linarith)).ne'


/-! ### Part 1: Exact Characterization and Monotonicity of `A396829` -/

private lemma sqf_abundant_iff {m : ℕ} (hm : Squarefree m) :
    2 * m < ∑ d ∈ m.divisors, d ↔
      (2 : ℚ) < ∏ q ∈ m.primeFactors, (1 + 1 / (q : ℚ)) := by
  have hm_ne : m ≠ 0 := hm.ne_zero
  have hm_prod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hm
  have hsigma : ∑ d ∈ m.divisors, d = ∏ q ∈ m.primeFactors, (q + 1) := by
    have h1 : ∑ d ∈ m.divisors, d = ArithmeticFunction.sigma 1 m := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1]
    conv_lhs => rw [← hm_prod]
    have hcop : Set.Pairwise (m.primeFactors : Set ℕ) (Function.onFun Nat.Coprime (fun q => q)) := by
      intro a ha b hb hab
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab
    rw [ArithmeticFunction.isMultiplicative_sigma.map_prod (fun q => q) m.primeFactors hcop]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    simp only [ArithmeticFunction.sigma_apply, pow_one, hqp.divisors,
      Finset.sum_pair hqp.ne_one.symm]
    omega
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
  have hprod_rat : (∏ q ∈ m.primeFactors, (1 + 1 / (q : ℚ))) =
      ((∏ q ∈ m.primeFactors, (q + 1) : ℕ) : ℚ) / (m : ℚ) := by
    conv_rhs => arg 2; rw [← hm_prod]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
    push_cast; field_simp
  rw [hprod_rat, lt_div_iff₀ hm_pos, ← hsigma]
  constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

private lemma prod_le_rat {S : Finset ℕ} {k : ℕ} (hS : ∀ q ∈ S, q.Prime ∧ p k ≤ q) :
    ∏ q ∈ S, (1 + 1 / (q : ℚ)) ≤ rat k S.card := by
  let e := S.orderEmbOfFin rfl
  have he_ge : ∀ (i : ℕ) (hi : i < S.card), p (k + i) ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      simpa using (hS _ (S.orderEmbOfFin_mem rfl ⟨0, hi⟩)).2
    | succ i ih =>
      intro hi
      have hi' : i < S.card := by omega
      have h1 := ih hi'
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by simp)
      have hpi : (e ⟨i, hi'⟩).Prime := (hS _ (S.orderEmbOfFin_mem rfl ⟨i, hi'⟩)).1
      have hpi1 : (e ⟨i + 1, hi⟩).Prime := (hS _ (S.orderEmbOfFin_mem rfl ⟨i + 1, hi⟩)).1
      have hc1 : k + i ≤ Nat.count Nat.Prime (e ⟨i, hi'⟩) := by
        rw [← count_p (k + i)]
        exact Nat.count_monotone Nat.Prime h1
      have hc2 : Nat.count Nat.Prime (e ⟨i, hi'⟩) + 1 ≤ Nat.count Nat.Prime (e ⟨i + 1, hi⟩) := by
        have hsucc : Nat.count Nat.Prime (e ⟨i, hi'⟩ + 1) = Nat.count Nat.Prime (e ⟨i, hi'⟩) + 1 := by
          rw [Nat.count_succ, if_pos hpi]
        rw [← hsucc]
        exact Nat.count_monotone Nat.Prime (by omega)
      have heq : p (Nat.count Nat.Prime (e ⟨i + 1, hi⟩)) = e ⟨i + 1, hi⟩ := Nat.nth_count hpi1
      rw [← heq]
      exact p_strictMono.monotone (by omega)
  have hprod_S : ∏ q ∈ S, (1 + 1 / (q : ℚ)) = ∏ i : Fin S.card, (1 + 1 / (e i : ℚ)) := by
    refine (Finset.prod_nbij (fun i : Fin S.card => e i) ?_ ?_ ?_ ?_).symm
    · intro i _; exact S.orderEmbOfFin_mem rfl i
    · intro a _ b _ hab; exact e.injective hab
    · intro q hq
      have hmem : q ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hq
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro _ _; rfl
  have hrat_fin : rat k S.card = ∏ i : Fin S.card, (1 + 1 / (p (k + i.1) : ℚ)) := by
    unfold rat
    exact (Fin.prod_univ_eq_prod_range (fun j => 1 + 1 / (p (k + j) : ℚ)) S.card).symm
  rw [hprod_S, hrat_fin]
  refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
  have hle : (p (k + i.1) : ℚ) ≤ (e i : ℚ) := by exact_mod_cast he_ge i.1 i.2
  have hpos : (0 : ℚ) < (p (k + i.1) : ℚ) := Nat.cast_pos.mpr (p_prime _).pos
  have hinv := one_div_le_one_div_of_le hpos hle
  linarith

private lemma A396829_le_of_rat_gt {n t : ℕ} (ht : 0 < t) (hgt : (2 : ℚ) < rat (n - 1) t) :
    A396829 n ≤ t := by
  let m := ∏ j ∈ Finset.range t, p (n - 1 + j)
  have hinj : Function.Injective (fun j => p (n - 1 + j)) :=
    fun a b h => Nat.add_left_cancel (p_strictMono.injective h)
  have hsqf : Squarefree m := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro i _ j _ hij
      change IsRelPrime (p (n - 1 + i)) (p (n - 1 + j))
      rw [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (p_prime _) (p_prime _)).mpr (fun h => hij (hinj h))
    · intro i _; exact (p_prime _).squarefree
  have hpf : m.primeFactors = (Finset.range t).image (fun j => p (n - 1 + j)) := by
    have hm_img : m = ∏ q ∈ (Finset.range t).image (fun j => p (n - 1 + j)), q :=
      (Finset.prod_image (f := fun q => q) (fun a _ b _ h => hinj h)).symm
    rw [hm_img]
    refine Nat.primeFactors_prod fun q hq => ?_
    rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
    exact p_prime _
  have hcard : m.primeFactors.card = t := by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hmin : m.minFac = p (n - 1) := by
    have hdvd0 : p (n - 1) ∣ m := by
      simpa using Finset.dvd_prod_of_mem (fun j => p (n - 1 + j)) (Finset.mem_range.mpr ht)
    have hm1 : m ≠ 1 := by
      intro h1; rw [h1] at hdvd0
      exact (p_prime (n - 1)).not_dvd_one hdvd0
    have hle1 : m.minFac ≤ p (n - 1) := Nat.minFac_le_of_dvd (p_prime (n - 1)).two_le hdvd0
    have hmp : m.minFac.Prime := Nat.minFac_prime hm1
    have hmem : m.minFac ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmp, Nat.minFac_dvd m, hsqf.ne_zero⟩
    rw [hpf, Finset.mem_image] at hmem
    rcases hmem with ⟨j, _, hj⟩
    have hle2 : p (n - 1) ≤ m.minFac := by rw [← hj]; exact p_strictMono.monotone (by omega)
    exact le_antisymm hle1 hle2
  have habund : 2 * m < ∑ d ∈ m.divisors, d := by
    rw [sqf_abundant_iff hsqf, hpf,
      Finset.prod_image (fun a _ b _ h => hinj h)]
    exact hgt
  exact Nat.sInf_le ⟨m, hsqf, hmin, hcard, habund⟩

private lemma A396829_spec (n : ℕ) :
    0 < A396829 n ∧ (2 : ℚ) < rat (n - 1) (A396829 n) ∧ ∀ u < A396829 n, rat (n - 1) u ≤ 2 := by
  have hne : {k | ∃ m : ℕ, Squarefree m ∧ m.minFac = p (n - 1) ∧
      m.primeFactors.card = k ∧ 2 * m < ∑ d ∈ m.divisors, d}.Nonempty := by
    obtain ⟨t, ht, hgt⟩ := exists_rat_gt_two (n - 1)
    let m := ∏ j ∈ Finset.range t, p (n - 1 + j)
    have hinj : Function.Injective (fun j => p (n - 1 + j)) :=
      fun a b h => Nat.add_left_cancel (p_strictMono.injective h)
    have hsqf : Squarefree m := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
      · intro i _ j _ hij
        change IsRelPrime (p (n - 1 + i)) (p (n - 1 + j))
        rw [← Nat.coprime_iff_isRelPrime]
        exact (Nat.coprime_primes (p_prime _) (p_prime _)).mpr (fun h => hij (hinj h))
      · intro i _; exact (p_prime _).squarefree
    have hpf : m.primeFactors = (Finset.range t).image (fun j => p (n - 1 + j)) := by
      have hm_img : m = ∏ q ∈ (Finset.range t).image (fun j => p (n - 1 + j)), q :=
        (Finset.prod_image (f := fun q => q) (fun a _ b _ h => hinj h)).symm
      rw [hm_img]
      refine Nat.primeFactors_prod fun q hq => ?_
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      exact p_prime _
    have hcard : m.primeFactors.card = t := by
      rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hmin : m.minFac = p (n - 1) := by
      have hdvd0 : p (n - 1) ∣ m := by
        simpa using Finset.dvd_prod_of_mem (fun j => p (n - 1 + j)) (Finset.mem_range.mpr ht)
      have hm1 : m ≠ 1 := fun h1 => (p_prime (n - 1)).not_dvd_one (h1 ▸ hdvd0)
      have hle1 : m.minFac ≤ p (n - 1) := Nat.minFac_le_of_dvd (p_prime (n - 1)).two_le hdvd0
      have hmem : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm1, Nat.minFac_dvd m, hsqf.ne_zero⟩
      rw [hpf, Finset.mem_image] at hmem
      rcases hmem with ⟨j, _, hj⟩
      exact le_antisymm hle1 (by rw [← hj]; exact p_strictMono.monotone (by omega))
    have habund : 2 * m < ∑ d ∈ m.divisors, d := by
      rw [sqf_abundant_iff hsqf, hpf, Finset.prod_image (fun a _ b _ h => hinj h)]
      exact hgt
    exact ⟨t, m, hsqf, hmin, hcard, habund⟩
  obtain ⟨m, hsqf, hmin, hcard, habund⟩ := Nat.sInf_mem hne
  have hrat_gt : (2 : ℚ) < rat (n - 1) (A396829 n) := by
    have h1 := (sqf_abundant_iff hsqf).mp habund
    have h2 : ∏ q ∈ m.primeFactors, (1 + 1 / (q : ℚ)) ≤ rat (n - 1) m.primeFactors.card := by
      refine prod_le_rat fun q hq => ?_
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hdvd := Nat.dvd_of_mem_primeFactors hq
      refine ⟨hqp, ?_⟩
      rw [← hmin]
      exact Nat.minFac_le_of_dvd hqp.two_le hdvd
    rw [hcard] at h2
    exact lt_of_lt_of_le h1 h2
  have hpos : 0 < A396829 n := by
    by_contra h0
    have heq0 : A396829 n = 0 := by omega
    rw [heq0] at hrat_gt
    simp [rat] at hrat_gt
  refine ⟨hpos, hrat_gt, ?_⟩
  intro u hu
  by_contra hlt
  push Not at hlt
  have hu_pos : 0 < u := by
    by_contra hu0
    have heq0 : u = 0 := by omega
    rw [heq0] at hlt
    simp [rat] at hlt
  have hle := A396829_le_of_rat_gt hu_pos hlt
  omega

private lemma rat_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma rat_mono_t {k t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : rat k t₁ ≤ rat k t₂ := by
  unfold rat
  rw [range_eq_range_union_Ico h, Finset.prod_union (disjoint_range_Ico t₁ t₂)]
  refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => by positivity) ?_
  refine rat_one_le_prod _ _ fun j _ => ?_
  have : (0 : ℚ) ≤ 1 / (p (k + j) : ℚ) := by positivity
  linarith

private lemma rat_anti_k {k₁ k₂ t : ℕ} (h : k₁ ≤ k₂) : rat k₂ t ≤ rat k₁ t := by
  unfold rat
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
  have hle : (p (k₁ + j) : ℚ) ≤ (p (k₂ + j) : ℚ) := by
    exact_mod_cast p_strictMono.monotone (by omega)
  have hpos : (0 : ℚ) < (p (k₁ + j) : ℚ) := Nat.cast_pos.mpr (p_prime _).pos
  have := one_div_le_one_div_of_le hpos hle
  linarith

private lemma A396829_mono {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) : A396829 n₁ ≤ A396829 n₂ := by
  by_contra hlt
  have hlt' : A396829 n₂ < A396829 n₁ := by omega
  have h1 := (A396829_spec n₁).2.2 (A396829 n₂) hlt'
  have h2 := (A396829_spec n₂).2.1
  have h3 := rat_anti_k (t := A396829 n₂) (show n₁ - 1 ≤ n₂ - 1 by omega)
  linarith

/-! ### Part 6: Finite Bridge (`3 ≤ n ≤ 29` and `n = 30` anchor) + Main Theorem -/

private lemma validRange_count_zero {b : ℕ} {res : ℕ × ℕ × ℕ × ℕ} (hv : ValidRange 0 b res) :
    Nat.count Nat.Prime b = res.1 := by
  rw [count_eq_card_filter_range, hv.2.1]
  congr 2
  ext x; simp only [Finset.mem_range, Finset.mem_Ico]; omega

private lemma smallRows_fst_check :
    (List.range 27).all (fun i => smallRows.any (fun r => r.1 == i + 3)) = true := by decide

private lemma small_row_covers {n : ℕ} (hn3 : 3 ≤ n) (hn29 : n ≤ 29) :
    ∃ row ∈ smallRows, row.1 = n := by
  have hmem : n - 3 ∈ List.range 27 := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp smallRows_fst_check (n - 3) hmem
  rw [List.any_eq_true] at hany
  obtain ⟨row, hrmem, hreq⟩ := hany
  simp only [beq_iff_eq] at hreq
  exact ⟨row, hrmem, by omega⟩

private lemma finite_case_le29 {n : ℕ} (hn3 : 3 ≤ n) (hn29 : n ≤ 29) :
    (∏ j ∈ Finset.range (Nat.primeCounting (p (A396829 n - 1) / 2)),
      (p (n - 1 + j) : ℚ) / ((p (n - 1 + j) : ℚ) - 1)) < 2 := by
  obtain ⟨⟨n', A, B, t, pt1, M, C⟩, hmem, hn_eq⟩ := small_row_covers hn3 hn29
  dsimp only at hn_eq; subst hn_eq
  have hrow := List.all_eq_true.mp checkSmallRows_ok (n', A, B, t, pt1, M, C) hmem
  unfold checkRow at hrow
  dsimp only at hrow
  cases hqA : querySegTree fullSegTree 0 A with
  | none => rw [hqA] at hrow; simp at hrow
  | some qA =>
    cases hqAB : querySegTree fullSegTree A (B + 1) with
    | none => rw [hqA, hqAB] at hrow; simp at hrow
    | some qAB =>
      cases hqPt : querySegTree fullSegTree 0 (pt1 + 1) with
      | none => rw [hqA, hqAB, hqPt] at hrow; simp at hrow
      | some qPt =>
        cases hqH : querySegTree fullSegTree 0 (pt1 / 2 + 1) with
        | none => rw [hqA, hqAB, hqPt, hqH] at hrow; simp at hrow
        | some qH =>
          cases hqAC : querySegTree fullSegTree A (C + 1) with
          | none => rw [hqA, hqAB, hqPt, hqH, hqAC] at hrow; simp at hrow
          | some qAC =>
            rw [hqA, hqAB, hqPt, hqH, hqAC] at hrow
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
            obtain ⟨⟨⟨⟨⟨⟨⟨ht_pos, hcntA⟩, hcntAB⟩, hloAB⟩, hcntPt⟩, hcntH⟩, hcntAC⟩, hhiAC⟩ := hrow
            have hvA := querySegTree_valid fullSegTree fullSegTree_valid 0 A qA hqA
            have hvAB := querySegTree_valid fullSegTree fullSegTree_valid A (B + 1) qAB hqAB
            have hvPt := querySegTree_valid fullSegTree fullSegTree_valid 0 (pt1 + 1) qPt hqPt
            have hvH := querySegTree_valid fullSegTree fullSegTree_valid 0 (pt1 / 2 + 1) qH hqH
            have hvAC := querySegTree_valid fullSegTree fullSegTree_valid A (C + 1) qAC hqAC
            have hA_cnt : Nat.count Nat.Prime A = n' - 1 := by
              rw [validRange_count_zero hvA, hcntA]
            have hrat_gt : (2 : ℚ) < rat (n' - 1) t := by
              have hfilt := filter_Ico_eq_image_p hvAB.1 hA_cnt (hvAB.2.1.symm.trans hcntAB)
              have hprod : ∏ q ∈ (Finset.Ico A (B + 1)).filter Nat.Prime, (1 + 1 / (q : ℚ)) =
                  rat (n' - 1) t := by
                rw [hfilt,
                  Finset.prod_image (fun a _ b _ h => Nat.add_left_cancel (p_strictMono.injective h))]
                rfl
              rw [← hprod]
              have hSpos : (0 : ℚ) < (S : ℚ) := by norm_num [S]
              have h2lt : (2 : ℚ) < (qAB.2.1 : ℚ) / (S : ℚ) := by
                rw [lt_div_iff₀ hSpos]
                exact_mod_cast hloAB
              exact lt_of_lt_of_le h2lt hvAB.2.2.1
            have hA39_le : A396829 n' ≤ t := A396829_le_of_rat_gt ht_pos hrat_gt
            have hpt_le : p (t - 1) ≤ pt1 := by
              have hc := validRange_count_zero hvPt
              rw [hcntPt] at hc
              have hlt : p (t - 1) < pt1 + 1 :=
                (gc_count_p.lt_iff_lt (a := pt1 + 1) (b := t - 1)).mp (by omega)
              omega
            have hM_ge : Nat.primeCounting (p (A396829 n' - 1) / 2) ≤ M := by
              have h1 : p (A396829 n' - 1) / 2 ≤ pt1 / 2 :=
                Nat.div_le_div_right ((p_strictMono.monotone (by omega)).trans hpt_le)
              have h2 : Nat.primeCounting (pt1 / 2) = M := by
                rw [primeCounting_eq_count, validRange_count_zero hvH, hcntH]
              rw [← h2]
              exact Nat.monotone_primeCounting h1
            have hprod_M : (∏ j ∈ Finset.range M,
                (p (n' - 1 + j) : ℚ) / ((p (n' - 1 + j) : ℚ) - 1)) < 2 := by
              have hfilt := filter_Ico_eq_image_p hvAC.1 hA_cnt (hvAC.2.1.symm.trans hcntAC)
              have hprod : ∏ q ∈ (Finset.Ico A (C + 1)).filter Nat.Prime,
                  ((q : ℚ) / ((q : ℚ) - 1)) =
                  ∏ j ∈ Finset.range M, ((p (n' - 1 + j) : ℚ) / ((p (n' - 1 + j) : ℚ) - 1)) := by
                rw [hfilt,
                  Finset.prod_image (fun a _ b _ h => Nat.add_left_cancel (p_strictMono.injective h))]
              rw [← hprod]
              have hSpos : (0 : ℚ) < (S : ℚ) := by norm_num [S]
              have hlt2 : (qAC.2.2.2 : ℚ) / (S : ℚ) < 2 := by
                rw [div_lt_iff₀ hSpos]
                exact_mod_cast hhiAC
              exact lt_of_le_of_lt hvAC.2.2.2.2 hlt2
            have hmono : (∏ j ∈ Finset.range (Nat.primeCounting (p (A396829 n' - 1) / 2)),
                (p (n' - 1 + j) : ℚ) / ((p (n' - 1 + j) : ℚ) - 1)) ≤
                ∏ j ∈ Finset.range M, (p (n' - 1 + j) : ℚ) / ((p (n' - 1 + j) : ℚ) - 1) := by
              rw [range_eq_range_union_Ico hM_ge, Finset.prod_union (disjoint_range_Ico _ _)]
              refine le_mul_of_one_le_right ?_ ?_
              · refine Finset.prod_nonneg fun j _ => ?_
                have h2 : (2 : ℚ) ≤ (p (n' - 1 + j) : ℚ) := by exact_mod_cast (p_prime _).two_le
                exact div_nonneg (by linarith) (by linarith)
              · refine rat_one_le_prod _ _ fun j _ => ?_
                have h2 : (2 : ℚ) ≤ (p (n' - 1 + j) : ℚ) := by exact_mod_cast (p_prime _).two_le
                rw [one_le_div (by linarith)]
                linarith
            exact lt_of_le_of_lt hmono hprod_M

private lemma anchor30_bounds :
    113 ≤ p 29 ∧ 1865 ≤ A396829 30 ∧ 16000 ≤ p 1864 := by
  have h := checkAnchor30_ok
  unfold checkAnchor30 at h
  cases hqA : querySegTree fullSegTree 0 113 with
  | none => rw [hqA] at h; simp at h
  | some qA =>
    cases hq30 : querySegTree fullSegTree 113 16334 with
    | none => rw [hqA, hq30] at h; simp at h
    | some q30 =>
      cases hq1864 : querySegTree fullSegTree 0 16033 with
      | none => rw [hqA, hq30, hq1864] at h; simp at h
      | some q1864 =>
        rw [hqA, hq30, hq1864] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨hcntA, hcnt30⟩, hhi30⟩, hcnt1864⟩ := h
        have hvA := querySegTree_valid fullSegTree fullSegTree_valid 0 113 qA hqA
        have hv30 := querySegTree_valid fullSegTree fullSegTree_valid 113 16334 q30 hq30
        have hv1864 := querySegTree_valid fullSegTree fullSegTree_valid 0 16033 q1864 hq1864
        have hcA : Nat.count Nat.Prime 113 = 29 := by rw [validRange_count_zero hvA, hcntA]
        have hc1864 : Nat.count Nat.Prime 16033 = 1864 := by
          rw [validRange_count_zero hv1864, hcnt1864]
        have hp29 : 113 ≤ p 29 := (gc_count_p 113 29).mp (by omega)
        have hp1864 : 16033 ≤ p 1864 := (gc_count_p 16033 1864).mp (by omega)
        have hrat30 : rat 29 1865 ≤ 2 := by
          have hfilt := filter_Ico_eq_image_p hv30.1 hcA (hv30.2.1.symm.trans hcnt30)
          have hprod : ∏ q ∈ (Finset.Ico 113 16334).filter Nat.Prime, (1 + 1 / (q : ℚ)) =
              rat 29 1865 := by
            rw [hfilt,
              Finset.prod_image (fun a _ b _ h => Nat.add_left_cancel (p_strictMono.injective h))]
            rfl
          rw [← hprod]
          have hSpos : (0 : ℚ) < (S : ℚ) := by norm_num [S]
          have hle2 : (q30.2.2.1 : ℚ) / (S : ℚ) ≤ 2 := by
            rw [div_le_iff₀ hSpos]
            exact_mod_cast hhi30
          exact hv30.2.2.2.1.trans hle2
        have hA39 : 1865 ≤ A396829 30 := by
          by_contra hlt
          have hgt := (A396829_spec 30).2.1
          have hmono := rat_mono_t (k := 29) (show A396829 30 ≤ 1865 by omega)
          linarith
        exact ⟨hp29, hA39, by omega⟩

theorem H2_proved : OMA.R_oeis_a337476_R1.H2 := by
  intro n hn
  by_cases h29 : n ≤ 29
  · exact finite_case_le29 hn h29
  · have hn30 : 30 ≤ n := by omega
    obtain ⟨hp29, hA39_30, hp1864⟩ := anchor30_bounds
    have hspec := A396829_spec n
    have ht : 1865 ≤ A396829 n := hA39_30.trans (A396829_mono hn30)
    have hA113 : 113 ≤ p (n - 1) := hp29.trans (p_strictMono.monotone (by omega))
    have hX16000 : 16000 ≤ p (A396829 n - 1) := hp1864.trans (p_strictMono.monotone (by omega))
    exact analytic_main_ge30 hn30 ht hA113 hX16000 hspec.2.1
      (hspec.2.2 (A396829 n - 1) (by omega))

end OMA_oeis_a337476_R1_H2

theorem OMA.solution : OMA.R_oeis_a337476_R1.H2 :=
  OMA_oeis_a337476_R1_H2.H2_proved
