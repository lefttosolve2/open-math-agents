import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1

import Mathlib

open Finset

/-!
A bound on the remaining simple prime factors in the 257 branch of Erdős 1052.
The unitary divisor identity constrains which odd primes two successors may
share. After accounting for the known components, the necessary residual
product exceeds the upper bound for the resulting prime chains.
-/

namespace Five

def q1 : Finset ℕ := {19,1783,7927,8191,16381,16447}

def q42 : Finset ℕ := {4111,7927,8191,16381,16447}

def q6 (q : ℕ) : ℕ :=
  if q = 19 then 19531 else if q = 1783 then 228223 else
  if q = 7927 then 19278463 else if q = 8191 then 262111 else
  if q = 16381 then 622477 else if q = 16447 then 2499943 else 0

end Five

namespace Five.Forest

-- The successor forest bound is adapted from upstream proof PR 61011.
private lemma q39 {a b : ℚ} (hb : 0 < b) (hab : b ≤ a) :
    (a + 2) / (a + 1) ≤ (b + 2) / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma q18 (n : ℕ) {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ range n, (f i + 2) / (f i + 1) ≤
      (2 : ℚ) ^ n * (y0 + 2) / ((2 : ℚ) ^ n * y0 + 2) := by
  induction n with
  | zero =>
    simp only [range_zero, prod_empty, pow_zero, one_mul]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [prod_range_succ]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : (2 : ℚ) ^ n * y0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 := by positivity
    have hstep : (f n + 2) / (f n + 1) ≤ ((2 : ℚ) ^ n * y0 + 2) / ((2 : ℚ) ^ n * y0 + 1) :=
      q39 hpos2 hfn
    have hnonneg : (0 : ℚ) ≤ (f n + 2) / (f n + 1) := by
      have : (0 : ℚ) < f n := lt_of_lt_of_le hpos2 hfn
      positivity
    have hmul := mul_le_mul hih hstep hnonneg (by positivity)
    refine hmul.trans ?_
    have h1 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 2 := by linarith
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 1 := by linarith
    have h3 : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 + 2 := by
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 := by positivity
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
    apply le_of_eq
    rw [pow_succ]
    ring

private lemma q10 {n : ℕ} {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ range n, (f i + 2) / (f i + 1) ≤ (y0 + 2) / y0 := by
  refine (q18 n hy0 hf).trans ?_
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by nlinarith) hy0]
  nlinarith

private lemma q23 {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha]
    have ha1 := h1 a (mem_insert_self a t)
    have ht1 := ih (fun x hx => h1 x (mem_insert_of_mem hx))
    nlinarith

lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← prod_sdiff hst]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x :=
    q23 (fun x hx => h1 x (mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x :=
    prod_nonneg (fun x hx => by linarith [h1 x (hst hx)])
  nlinarith


private lemma q5 {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private noncomputable def q3 (A : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    if h : ∃ p ∈ A, x ∣ p + 1 then
      x :: q3 A k (Classical.choose h)
    else [x]

private lemma q25 (A : Finset ℕ)
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) :
    ∀ k x, x ∈ A → (A.filter (· > x)).card ≤ k →
      let L := q3 A k x
      ∃ hL : L ≠ [],
        L[0]'(List.length_pos_of_ne_nil hL) = x ∧
        (∀ y ∈ L, y ∈ A) ∧
        (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) ∧
        (∀ p ∈ A, ¬ L.getLast hL ∣ p + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hno : ∀ p ∈ A, ¬ x ∣ p + 1 := by
      intro p hp hd
      have h2 := q5 (hA_prime x hx).1 (hA_prime x hx).2
        (hA_prime p hp).1 (hA_prime p hp).2 hd
      have hgt : p > x := by have := (hA_prime x hx).2; omega
      have hmem : p ∈ A.filter (· > x) := mem_filter.mpr ⟨hp, hgt⟩
      have hpos := card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨by simp [q3], rfl, ?_, ?_, ?_⟩
    · intro y hy
      simp only [q3, List.mem_singleton] at hy
      exact hy ▸ hx
    · intro i hi
      simp [q3] at hi
    · simpa [q3] using hno
  | succ k ih =>
    intro x hx hcard
    by_cases h : ∃ p ∈ A, x ∣ p + 1
    · set y := Classical.choose h
      have hyA : y ∈ A := (Classical.choose_spec h).1
      have hxy : x ∣ y + 1 := (Classical.choose_spec h).2
      have h2xy : 2 * x ≤ y + 1 :=
        q5 (hA_prime x hx).1 (hA_prime x hx).2
          (hA_prime y hyA).1 (hA_prime y hyA).2 hxy
      have hlt : x < y := by have := (hA_prime x hx).2; omega
      have hsub : A.filter (· > y) ⊂ A.filter (· > x) := by
        rw [ssubset_iff_of_subset]
        · exact ⟨y, mem_filter.mpr ⟨hyA, hlt⟩, by simp⟩
        · intro z hz
          have ⟨hzA, hzy⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨hzA, lt_trans hlt hzy⟩
      have hcard' : (A.filter (· > y)).card ≤ k := by
        have := card_lt_card hsub
        omega
      obtain ⟨hL', hhead', hmem', hstep', hlast'⟩ := ih y hyA hcard'
      have hdef : q3 A (k + 1) x = x :: q3 A k y := by
        simp [q3, h, y]
      refine ⟨by rw [hdef]; simp, ?_, ?_, ?_, ?_⟩
      · simp [hdef]
      · intro z hz
        rw [hdef] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hmem' z hz'
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, hhead']
          exact ⟨hxy, h2xy⟩
        | succ j =>
          simp only [hdef, List.getElem_cons_succ]
          exact hstep' j (by simpa [hdef] using hi)
      · intro p hp
        have hgl : (q3 A (k + 1) x).getLast (by rw [hdef]; simp) =
            (q3 A k y).getLast hL' := by
          simp [hdef, List.getLast_cons hL']
        rw [hgl]
        exact hlast' p hp
    · have hdef : q3 A (k + 1) x = [x] := by simp [q3, h]
      refine ⟨by rw [hdef]; simp, by simp [hdef], ?_, ?_, ?_⟩
      · intro z hz
        rw [hdef, List.mem_singleton] at hz
        exact hz ▸ hx
      · intro i hi
        simp [hdef] at hi
      · intro p hp hd
        have hgl : (q3 A (k + 1) x).getLast (by rw [hdef]; simp) = x := by
          simp [hdef]
        rw [hgl] at hd
        exact h ⟨p, hp, hd⟩

private lemma q31 {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i, (hi : i < L.length) →
      2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1) ≤ L[i] - 1 := by
  intro i
  induction i with
  | zero =>
    intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hs := hstep i hi
    have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi')
    have hli1 : 3 ≤ L[i + 1] := hge3 _ (List.getElem_mem hi)
    have h2 : 2 * (L[i] - 1) ≤ L[i + 1] - 1 := by omega
    calc 2 ^ (i + 1) * (L[0]'(List.length_pos_of_ne_nil hL) - 1)
        = 2 * (2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1)) := by ring
      _ ≤ 2 * (L[i] - 1) := Nat.mul_le_mul_left 2 hprev
      _ ≤ L[i + 1] - 1 := h2

private lemma q13 {L : List ℕ}
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < L.length := Nat.lt_of_succ_lt hj
    have hs := hstep j hj
    have hlj : 3 ≤ L[j] := hge3 _ (List.getElem_mem hj')
    have hlt1 : L[j] < L[j + 1] := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hj' hlt) hlt1
    · exact hlt1

private lemma q34 {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) /
        ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) - 1) := by
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (q13 hge3 hstep i j hi hj hlt) heq
    · exact ne_of_gt (q13 hge3 hstep j i hj hi hgt) heq
  have hfin_eq : ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p =
      ∏ i ∈ range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) := by
    rw [List.prod_toFinset _ hnodup]
    clear hnodup hge3 hstep hL hLpos
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]
      rw [ih]
  rw [hfin_eq]
  have hx0_ge3 : 3 ≤ L[0]'hLpos := hge3 _ (List.getElem_mem hLpos)
  have hy0 : (0 : ℚ) < (L[0]'hLpos : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (L[0]'hLpos : ℚ) := by exact_mod_cast hx0_ge3
    linarith
  have hcongr : ∏ i ∈ range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) =
      ∏ i ∈ range L.length, (((L.getD i 0 : ℚ) - 1) + 2) / (((L.getD i 0 : ℚ) - 1) + 1) := by
    refine prod_congr rfl fun i _ => ?_
    ring
  rw [hcongr]
  have hdbl := q31 hL hge3 hstep
  have hle := q10 (n := L.length)
    (f := fun i => (L.getD i 0 : ℚ) - 1) (y0 := (L[0]'hLpos : ℚ) - 1) hy0 (fun i hi => by
      have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
      rw [hget]
      have h1 := hdbl i hi
      have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi)
      have h1q : ((2 ^ i * (L[0]'hLpos - 1) : ℕ) : ℚ) ≤ ((L[i] - 1 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L[0]'hLpos), Nat.cast_sub (by omega : 1 ≤ L[i]),
        Nat.cast_one] at h1q
      exact h1q)
  refine hle.trans_eq ?_
  ring

lemma forest_prod_le {A : Finset ℕ}
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p)
    (hA_uniq : ∀ q ∈ A, ∀ p₁ ∈ A, ∀ p₂ ∈ A, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) :
    ∏ p ∈ A, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ A.filter (fun s => ∀ r ∈ A, ¬ r ∣ s + 1), ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set s := A.min' hne
      have hsA : s ∈ A := min'_mem A hne
      have hsStart : s ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1) := by
        refine mem_filter.mpr ⟨hsA, fun r hr hd => ?_⟩
        have h2 := q5 (hA_prime r hr).1 (hA_prime r hr).2
          (hA_prime s hsA).1 (hA_prime s hsA).2 hd
        have hle := min'_le A r hr
        have hr3 := (hA_prime r hr).2
        omega
      obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
        q25 A hA_prime (A.filter (· > s)).card s hsA le_rfl
      set L := q3 A (A.filter (· > s)).card s
      set C := L.toFinset
      have hCA : C ⊆ A := fun y hy => hmemL y (List.mem_toFinset.mp hy)
      have hsC : s ∈ C := by
        rw [List.mem_toFinset, ← hhead]
        exact List.getElem_mem (List.length_pos_of_ne_nil hL)
      set A' := A \ C
      have hA'sub : A' ⊆ A := sdiff_subset
      have hcard' : A'.card < m := by
        rw [← hcard]
        exact card_lt_card (sdiff_ssubset hCA ⟨s, hsC⟩)
      have hIH := ih A'.card hcard'
        (fun p hp => hA_prime p (hA'sub hp))
        (fun q hq p₁ hp₁ p₂ hp₂ => hA_uniq q (hA'sub hq) p₁ (hA'sub hp₁) p₂ (hA'sub hp₂))
        rfl
      have hchain : ∏ p ∈ C, ((p : ℚ) + 1) / p ≤ ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        have hcp := q34 hL (fun y hy => (hA_prime y (hmemL y hy)).2)
          (fun i hi => (hstepL i hi).2)
        rw [← hhead]
        exact hcp
      have hstarts_sub : A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1) ⊆
          (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s := by
        intro u hu
        have ⟨huA', huNo⟩ := mem_filter.mp hu
        have ⟨huA, huNC⟩ := mem_sdiff.mp huA'
        refine mem_erase.mpr ⟨fun h => huNC (h ▸ hsC), mem_filter.mpr ⟨huA, ?_⟩⟩
        intro r hrA hdru
        by_cases hrC : r ∈ C
        · have hrL : r ∈ L := List.mem_toFinset.mp hrC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
          by_cases hi1 : i + 1 < L.length
          · have hd1 : L[i] ∣ L[i + 1] + 1 := (hstepL i hi1).1
            have hLi1A : L[i + 1] ∈ A := hmemL _ (List.getElem_mem hi1)
            have heq := hA_uniq L[i] hrA u huA L[i + 1] hLi1A hdru hd1
            exact huNC (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hi1))
          · have hilast : i = L.length - 1 := by omega
            have hgl : L[i] = L.getLast hL := by
              rw [List.getLast_eq_getElem]
              congr 1
            exact hlastL u huA (hgl ▸ hdru)
        · exact huNo r (mem_sdiff.mpr ⟨hrA, hrC⟩) hdru
      have hst_ge1 : ∀ t ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s,
          (1 : ℚ) ≤ ((t : ℚ) + 1) / ((t : ℚ) - 1) := by
        intro t ht
        have htA : t ∈ A := (mem_filter.mp (mem_of_mem_erase ht)).1
        have ht3 : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (hA_prime t htA).2
        rw [one_le_div (by linarith)]
        linarith
      have hprod_st := prod_le_prod_of_subset_ge_one hstarts_sub hst_ge1
      have hprod_split : ∏ p ∈ A, ((p : ℚ) + 1) / p =
          (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p) := by
        rw [mul_comm, prod_sdiff hCA]
      rw [hprod_split]
      have hnnA' : 0 ≤ ∏ p ∈ A', ((p : ℚ) + 1) / p :=
        prod_nonneg (fun p _ => by positivity)
      have hnnS : 0 ≤ ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        have hs3 : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hA_prime s hsA).2
        have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
        positivity
      calc (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p)
          ≤ (((s : ℚ) + 1) / ((s : ℚ) - 1)) *
              (∏ u ∈ A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1), ((u : ℚ) + 1) / ((u : ℚ) - 1)) :=
            mul_le_mul hchain hIH hnnA' hnnS
        _ ≤ (((s : ℚ) + 1) / ((s : ℚ) - 1)) *
              (∏ u ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s,
                ((u : ℚ) + 1) / ((u : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hprod_st hnnS
        _ = ∏ u ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1), ((u : ℚ) + 1) / ((u : ℚ) - 1) :=
            mul_prod_erase _ (fun u : ℕ => ((u : ℚ) + 1) / ((u : ℚ) - 1)) hsStart


end Five.Forest

namespace Five
open Finset


/-- The coordinates of a pure endpoint are its two allowed prime exponents. -/
private def q7 (p : ℕ) : ℕ × ℕ := ((p+1).factorization 2, (p+1).factorization 257)

private theorem q37 (p : ℕ) (hc : ∀ r ∈ (p+1).primeFactors, r = 2 ∨ r = 257) :
    p + 1 = 2^(q7 p).1 * 257^(q7 p).2 := by
  let F : Finset ℕ := {2,257}
  have sub : (p+1).primeFactors ⊆ F := by
    intro r hr
    rcases hc r hr with rfl | rfl <;> decide
  calc
    p+1 = ∏ r ∈ (p+1).primeFactors, r^(p+1).factorization r :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ r ∈ F, r^(p+1).factorization r := by
      apply prod_subset sub
      intro r _ hr
      have h : (p+1).factorization r = 0 := by
        by_contra h
        exact hr (by simpa [← Nat.support_factorization] using (Finsupp.mem_support_iff.mpr h))
      simp [h]
    _ = _ := by norm_num [F, q7]

private theorem q19 {S : Finset ℕ} (key : ℕ → ℕ × ℕ)
    (f : ℕ × ℕ → ℚ) (P : Finset (ℕ × ℕ))
    (hinj : Set.InjOn key S) (hin : ∀ p ∈ S, key p ∈ P) (hpos : ∀ t ∈ P, 0 ≤ f t) :
    ∑ p ∈ S, f (key p) ≤ ∑ t ∈ P, f t := by
  rw [← sum_image hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · exact image_subset_iff.mpr hin
  · intro t ht _
    exact hpos t ht

private lemma q43 (n : ℕ) : ∑ i ∈ range n, (1/2 : ℚ)^i ≤ 2 := by
  have eqn : ∑ i ∈ range n, (1/2 : ℚ)^i = 2 * (1 - (1/2 : ℚ)^n) := by
    rw [geom_sum_eq (by norm_num : (1/2 : ℚ) ≠ 1)]
    ring
  rw [eqn]
  have h : (0:ℚ) ≤ (1/2:ℚ)^n := by positivity
  linarith

private theorem q24 {S : Finset ℕ} (key : ℕ → ℕ × ℕ) (hinj : Set.InjOn key S) :
    ∑ p ∈ S, ((1/2:ℚ)^(key p).1 * (1/2:ℚ)^(key p).2) ≤ 4 := by
  let n := S.sup (fun p => max (key p).1 (key p).2) + 1
  let f := fun t : ℕ × ℕ => (1/2:ℚ)^t.1 * (1/2:ℚ)^t.2
  have bound := q19 (S := S) key f (range n ×ˢ range n) hinj (by
    intro p h
    have hm : max (key p).1 (key p).2 < n := Nat.lt_succ_of_le
      (le_sup (f := fun p => max (key p).1 (key p).2) h)
    exact mem_product.mpr ⟨mem_range.mpr (lt_of_le_of_lt (le_max_left ..) hm),
      mem_range.mpr (lt_of_le_of_lt (le_max_right ..) hm)⟩) (by intro t _; dsimp [f]; positivity)
  refine bound.trans ?_
  dsimp only [f]
  rw [sum_product]
  simp only [← mul_sum, ← sum_mul]
  have hn := q43 n
  exact (mul_le_mul hn hn (by positivity) (by norm_num)).trans_eq (by norm_num)

private lemma q35 {S : Finset ℕ} (e f : ℕ → ℕ) (T : ℕ)
    (hT : 0 < T) (hinj : Set.InjOn (fun p => (e p, f p)) S)
    (hbound : ∀ p ∈ S, T * 2^(e p) * 2^(f p) ≤ p+1) :
    ∑ p ∈ S, (2 / ((p:ℚ)+1)) ≤ 8 / T := by
  have sumle : ∑ p ∈ S, (2 / ((p:ℚ)+1)) ≤
      ∑ p ∈ S, ((2/(T:ℚ)) * ((1/2:ℚ)^(e p) * (1/2:ℚ)^(f p))) := by
    apply sum_le_sum
    intro p hp
    have h := hbound p hp
    have h' : (T:ℚ) * (2:ℚ)^(e p) * (2:ℚ)^(f p) ≤ (p:ℚ)+1 := by exact_mod_cast h
    calc
      2 / ((p:ℚ)+1) ≤ 2 / ((T:ℚ) * (2:ℚ)^(e p) * (2:ℚ)^(f p)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h'
      _ = _ := by simp only [one_div, inv_pow]; ring
  rw [← mul_sum] at sumle
  have hd := q24 (S := S) (fun p => (e p,f p)) hinj
  exact sumle.trans ((mul_le_mul_of_nonneg_left hd (by positivity : (0:ℚ) ≤ 2/(T:ℚ))).trans_eq (by ring))

private def q16 (t : ℕ × ℕ) : ℚ :=
  let m : ℕ := 2^t.1 * 257^t.2
  let p := m-1
  if 3592 ≤ p ∧ p % 3 = 1 ∧ p ∉ q42 ∧
      ∀ d ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), p % d ≠ 0
    then 2 / (m : ℚ) else 0

set_option maxRecDepth 5000 in
private theorem q21 : ∑ t ∈ range 25 ×ˢ range 3, q16 t ≤ 316/10000000 := by
  decide +kernel

set_option maxRecDepth 3000 in
private lemma q41 (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 3592 ≤ p ∧ p % 3 = 1 ∧ p ∉ q42)
    (hc : ∀ p ∈ S, ∀ r ∈ (p+1).primeFactors, r=2 ∨ r=257) :
    ∑ p ∈ S, 2/((p:ℚ)+1) ≤ 329/10000000 := by
  let E := fun p => (q7 p).1
  let F := fun p => (q7 p).2
  have fac (p) (h : p ∈ S) : p+1 = 2^(E p)*257^(F p) := q37 p (hc p h)
  have keyinj : Set.InjOn q7 S := by
    intro p h q k he
    have h1 := fac p h
    have h2 := fac q k
    change p+1 = 2^(q7 p).1*257^(q7 p).2 at h1
    rw [he] at h1
    change q+1 = 2^(q7 q).1*257^(q7 q).2 at h2
    omega
  let A := S.filter (fun p => 25 ≤ E p)
  let B := S.filter (fun p => ¬ 25 ≤ E p)
  let C := B.filter (fun p => 3 ≤ F p)
  let Z := B.filter (fun p => ¬ 3 ≤ F p)
  have hA : ∑ p ∈ A, 2/((p:ℚ)+1) ≤ 8 / (2^25:ℕ) := by
    apply q35 (fun p => E p-25) F _ (by positivity)
    · intro p hp q hq h
      apply keyinj (mem_filter.mp hp).1 (mem_filter.mp hq).1
      have ep := (mem_filter.mp hp).2
      have eq := (mem_filter.mp hq).2
      apply Prod.ext
      · have z := congrArg Prod.fst h
        change E p-25 = E q-25 at z
        change E p = E q
        omega
      · have same := congrArg (fun t : ℕ × ℕ => t.2) h
        exact same
    · intro p hp
      have ⟨hs,he⟩ := mem_filter.mp hp
      rw [fac p hs, ← pow_add, Nat.add_sub_of_le he]
      gcongr
      norm_num
  have hC : ∑ p ∈ C, 2/((p:ℚ)+1) ≤ 8 / (257^3:ℕ) := by
    apply q35 E (fun p => F p-3) _ (by positivity)
    · intro p hp q hq h
      apply keyinj ((mem_filter.mp (mem_filter.mp hp).1).1) ((mem_filter.mp (mem_filter.mp hq).1).1)
      have ep := (mem_filter.mp hp).2
      have eq := (mem_filter.mp hq).2
      apply Prod.ext
      · have same := congrArg (fun t : ℕ × ℕ => t.1) h
        exact same
      · have z := congrArg Prod.snd h
        change F p-3 = F q-3 at z
        change F p = F q
        omega
    · intro p hp
      have ⟨hb,hf⟩ := mem_filter.mp hp
      have hs := (mem_filter.mp hb).1
      have powle : 2^(F p-3) ≤ 257^(F p-3) := Nat.pow_le_pow_left (by decide) _
      calc 257^3 * 2^(E p) * 2^(F p-3) ≤ 257^3 * 2^(E p) * 257^(F p-3) := Nat.mul_le_mul_left _ powle
        _ = p+1 := by rw [fac p hs, mul_comm (257^3), mul_assoc, ← pow_add, Nat.add_sub_of_le hf]
  have hZ : ∑ p ∈ Z, 2/((p:ℚ)+1) ≤ 316/10000000 := by
    have hmap := q19 (S := Z) q7 q16 (range 25 ×ˢ range 3)
      (keyinj.mono (fun p h => (mem_filter.mp (mem_filter.mp h).1).1)) (by
        intro p h
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp (mem_filter.mp h).1).2),
          mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp h).2)⟩) (by intro t _; dsimp only [q16]; split <;> positivity)
    refine (le_of_eq (sum_congr rfl (fun p h => ?_))).trans (hmap.trans q21)
    have hs := (mem_filter.mp (mem_filter.mp h).1).1
    have hm := fac p hs
    have ht := hp p hs
    have hprime : ∀ d ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), p % d ≠ 0 := by
      intro d hd hmod
      have hd' : 2 ≤ d ∧ d ≤ 47 := by
        exact (show ∀ d ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), 2 ≤ d ∧ d ≤ 47 by decide +kernel) d hd
      rcases (Nat.dvd_prime ht.1).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega
    unfold q16
    change 2/((p:ℚ)+1) = (if 3592 ≤ 2^(E p)*257^(F p)-1 ∧ _ then 2 / ((2^(E p)*257^(F p):ℕ):ℚ) else 0)
    rw [← hm]
    simp [ht.2.1,ht.2.2.1,ht.2.2.2,hprime]
  have spl (S' : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
      (∑ p ∈ S'.filter P, 2/((p:ℚ)+1)) + (∑ p ∈ S'.filter (fun p => ¬ P p), 2/((p:ℚ)+1)) =
      ∑ p ∈ S', 2/((p:ℚ)+1) := sum_filter_add_sum_filter_not _ _ _
  have h1 := spl S (fun p => 25 ≤ E p)
  have h2 := spl B (fun p => 3 ≤ F p)
  change (∑ p ∈ A, 2/((p:ℚ)+1)) + (∑ p ∈ B, 2/((p:ℚ)+1)) = _ at h1
  change (∑ p ∈ C, 2/((p:ℚ)+1)) + (∑ p ∈ Z, 2/((p:ℚ)+1)) = _ at h2
  norm_num at hA hC
  linarith

theorem pure_bound (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 3592 ≤ p ∧ p % 3 = 1 ∧ p ∉ q42)
    (hc : ∀ p ∈ S, ∀ r ∈ (p+1).primeFactors, r=2 ∨ r=257) :
    (∏ p ∈ S, ((p:ℚ)+1)/((p:ℚ)-1)) ≤ 1000033/1000000 := by
  have mass := q41 S hp hc
  let g := fun p : ℕ => 2/((p:ℚ)+1)
  have hg : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1 := by
    intro p h
    have large : 3592 ≤ p := (hp p h).2.1
    dsimp [g]
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      exact_mod_cast (by omega : 2 ≤ p+1)
  have basic (T : Finset ℕ) (hTS : T ⊆ S) : 1 - ∑ p ∈ T, g p ≤ ∏ p ∈ T, (1-g p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T h ih =>
      have hd := hg p (hTS (mem_insert_self ..))
      have hs := ih (fun q hq => hTS (mem_insert_of_mem hq))
      rw [sum_insert h, prod_insert h]
      have hn : 0 ≤ ∑ q ∈ T, g q := sum_nonneg (fun q hq => (hg q (hTS (mem_insert_of_mem hq))).1)
      have mv := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd.2)
      nlinarith [mul_nonneg hd.1 hn]
  have invprod : (∏ p ∈ S, ((p:ℚ)+1)/((p:ℚ)-1)) * (∏ p ∈ S, (1-g p)) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p h
    have q : (3592:ℚ) ≤ p := by exact_mod_cast (hp p h).2.1
    dsimp [g]
    field_simp [show (p:ℚ)-1 ≠ 0 by linarith, show (p:ℚ)+1 ≠ 0 by linarith]
    ring
  have hD := basic S (Subset.rfl)
  change ∑ p ∈ S, g p ≤ 329/10000000 at mass
  have hb : 0 < ∏ p ∈ S, (1-g p) := by linarith
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<1000000)).mpr
  apply (le_of_mul_le_mul_right (a := ∏ p ∈ S, (1-g p)) _ hb)
  nlinarith

end Five

namespace Five

private def q12 : Finset ℕ := {1, 19, 257, 1783}

-- Below 2434, an odd cofactor can contain at most one allowed prime:
-- the only product of two allowed odd primes this small is 19 squared.
private lemma q30 {m : ℕ} (hm : 0 < m) (hbound : m ≤ 2433)
    (hodd : ¬ 2 ∣ m) (hsq : ¬ 19^2 ∣ m)
    (hfac : ∀ r, r.Prime → r ∣ m → r = 2 ∨ r = 257 ∨ r ∈ q1) :
    m ∈ q12 := by
  have classify {r : ℕ} (hp : r.Prime) (hd : r ∣ m) : r = 19 ∨ r = 257 ∨ r = 1783 := by
    have h := hfac r hp hd
    have hle := Nat.le_of_dvd hm hd
    simp only [q1, mem_insert, mem_singleton] at h
    have hne : r ≠ 2 := fun he => hodd (he ▸ hd)
    omega
  by_cases h1 : m = 1
  · simp [h1, q12]
  obtain ⟨n, hn⟩ := Nat.minFac_dvd m
  have hr := classify (Nat.minFac_prime h1) (Nat.minFac_dvd m)
  by_cases hn1 : n = 1
  · rw [hn1, mul_one] at hn
    simp only [q12, mem_insert, mem_singleton]
    omega
  have hnm : n ∣ m := ⟨m.minFac, by rw [Nat.mul_comm]; exact hn⟩
  have hs := classify (Nat.minFac_prime hn1) ((Nat.minFac_dvd n).trans hnm)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd n
  have htpos : 0 < t := by by_contra! h; simp [show t = 0 by omega] at ht; simp [ht] at hn; omega
  rcases hr with hr | hr | hr <;> rcases hs with hs | hs | hs <;> rw [hn, ht, hr, hs] at hbound
  all_goals first | omega | exact False.elim (hsq ⟨t, by rw [hn,ht,hr,hs]; ring⟩)

private def q15 : Finset ℕ := {2,5,7,17,19,29,71,83,181,1367}

private def q14 (q a m : ℕ) : Prop :=
  let p := q*(2^a*m)-1
  p < q6 q → 3592 ≤ p → p % 3 = 1 → p ∉ q42 →
  (∀ r ∈ q1, ¬ r^2 ∣ (p+1)) → ∃ d ∈ q15, d ∣ p

private instance (q a m : ℕ) : Decidable (q14 q a m) := by
  unfold q14
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma q32 (q : ℕ) (hq : q ∈ q1) (a : Fin 12) (m : ℕ)
    (hm : m ∈ q12) : q14 q a m := by
  simp only [q1, q12, mem_insert, mem_singleton] at hq hm
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl <;> revert a <;> decide +kernel

lemma anchor_min {p q : ℕ} (hp : p.Prime) (hb : 3592 ≤ p) (hmod : p % 3 = 1)
    (hnot : p ∉ q42) (hfac : ∀ r ∈ (p+1).primeFactors, r = 2 ∨ r = 257 ∨ r ∈ q1)
    (hsq : ∀ r ∈ q1, ¬ r^2 ∣ p+1) (hq : q ∈ q1) (hd : q ∣ p+1) :
    q6 q ≤ p := by
  by_contra! small
  obtain ⟨k,h⟩ := hd
  have hk : k ≠ 0 := by rintro rfl; simp at h
  have hqpos : 0 < q := by by_contra! hq0; simp [show q = 0 by omega] at h
  have hkbound : k ≤ 2433 := by
    have hk' : k ≤ q6 q / q := (Nat.le_div_iff_mul_le hqpos).mpr
      (by rw [Nat.mul_comm, ← h]; omega)
    apply hk'.trans
    have bound : ∀ x ∈ q1, q6 x / x ≤ 2433 := by decide +kernel
    exact bound q hq
  obtain ⟨a,m,hodd,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk 2 (by decide)
  have hmp : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hm; contradiction
  have hmd : m ∣ k := ⟨2^a, hm.trans (Nat.mul_comm ..)⟩
  have hmpd : m ∣ p+1 := h ▸ dvd_mul_of_dvd_right hmd _
  have hpart : m ∈ q12 := q30 hmp
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hmd).trans hkbound) hodd
    (fun hd => hsq 19 (by decide) (hd.trans hmpd)) (by
      intro r hr hrd
      exact hfac r (Nat.mem_primeFactors.mpr ⟨hr,hrd.trans hmpd,by omega⟩))
  have ha : a < 12 := by
    by_contra! h
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hu : 2^a ∣ k := ⟨m,hm⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hu
    norm_num at hl
    omega
  have hv := q32 q hq ⟨a,ha⟩ m hpart
  unfold q14 at hv
  simp only [← hm, ← h, Nat.add_sub_cancel] at hv
  obtain ⟨d,hd,hdp⟩ := hv small hb hmod hnot hsq
  have bounds : ∀ d ∈ q15, 1 < d ∧ d < 3592 := by decide +kernel
  have := bounds d hd
  rcases (Nat.dvd_prime hp).mp hdp with h | h <;> omega

end Five

namespace Five

private def q2 (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private lemma q17 (q : ℕ) (hq : q ∈ q1) : 2 ≤ q6 q := by
  simp only [q1, mem_insert, mem_singleton] at hq
  rcases hq with h | h | h | h | h | h <;> subst q <;> decide

private lemma q8 {p : ℕ} (hp : 2 ≤ p) : 1 ≤ q2 p := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold q2
  apply (one_le_div (by linarith)).mpr
  linarith

private lemma q22 {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    q2 q ≤ q2 p := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold q2
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

set_option maxHeartbeats 1200000 in
lemma packing_of_bounds
    (hmin : ∀ {p q : ℕ}, p.Prime → 3592 ≤ p → p % 3 = 1 → p ∉ q42 →
      (∀ r ∈ (p+1).primeFactors, r = 2 ∨ r = 257 ∨ r ∈ q1) →
      (∀ r ∈ q1, ¬ r^2 ∣ p+1) → q ∈ q1 → q ∣ p+1 → q6 q ≤ p)
    (hpure : ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ 3592 ≤ p ∧ p % 3 = 1 ∧ p ∉ q42) →
      (∀ p ∈ S, ∀ r ∈ (p+1).primeFactors, r = 2 ∨ r = 257) →
      (∏ p ∈ S, ((p:ℚ)+1)/((p:ℚ)-1)) ≤ 1000033/1000000)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 3592 ≤ p ∧ p % 3 = 1 ∧ p ∉ q42)
    (hc : ∀ p ∈ P, ∀ r ∈ (p+1).primeFactors, r = 2 ∨ r = 257 ∨ r ∈ q1 ∨ r ∈ P)
    (hu : ∀ r ∈ P ∪ q1, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hsq : ∀ p ∈ P, ∀ r ∈ q1, ¬ r^2 ∣ p+1) :
    (∏ p ∈ P, ((p:ℚ)+1)/p) * (16382/16381) * (16448/16447) < 1000278/1000000 := by
  classical
  let T := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s+1)
  let hasAnchor := fun p : ℕ => ∃ r ∈ q1, r ∣ p+1
  let W := T.filter hasAnchor
  let V := T.filter (fun p => ¬hasAnchor p)
  have hTP : T ⊆ P := filter_subset _ _
  have hWP : W ⊆ P := (filter_subset _ _).trans hTP
  have hVP : V ⊆ P := (filter_subset _ _).trans hTP
  have hTfac : ∀ p ∈ T, ∀ r ∈ (p+1).primeFactors, r = 2 ∨ r = 257 ∨ r ∈ q1 := by
    intro p hpt r hr
    rcases hc p (hTP hpt) r hr with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim ((mem_filter.mp hpt).2 r h (Nat.dvd_of_mem_primeFactors hr))
  have hV : (∏ p ∈ V, q2 p) ≤ 1000033/1000000 := by
    apply hpure V (fun p h => hp p (hVP h))
    intro p hpV r hr
    obtain ⟨hpT,hn⟩ := mem_filter.mp hpV
    rcases hTfac p hpT r hr with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hn ⟨r,h,Nat.dvd_of_mem_primeFactors hr⟩)
  let anchor := fun p : ℕ => if h : hasAnchor p then Classical.choose h else 0
  have hasSpec : ∀ p ∈ W, anchor p ∈ q1 ∧ anchor p ∣ p+1 := by
    intro p h
    have hex : hasAnchor p := (mem_filter.mp h).2
    simpa only [anchor, dif_pos hex] using Classical.choose_spec hex
  have hInj : Set.InjOn anchor W := by
    intro p hpW q hqW heq
    have hf := hasSpec p hpW
    have hf' := hasSpec q hqW
    exact hu (anchor p) (mem_union_right _ hf.1) p (hWP hpW) q (hWP hqW)
      hf.2 (heq.symm ▸ hf'.2)
  have hW : (∏ p ∈ W, q2 p) ≤ ∏ q ∈ q1, q2 (q6 q) := by
    calc (∏ p ∈ W, q2 p)
        ≤ ∏ p ∈ W, q2 (q6 (anchor p)) := by
          apply prod_le_prod
          · intro p hpW
            exact le_trans (by norm_num) (q8 (by have := (hp p (hWP hpW)).2.1; omega))
          · intro p hpW
            obtain ⟨hprime,hb,hm,hnot⟩ := hp p (hWP hpW)
            have hs := hasSpec p hpW
            exact q22 (q17 _ hs.1) (hmin hprime hb hm hnot
              (hTfac p (mem_filter.mp hpW).1) (hsq p (hWP hpW)) hs.1 hs.2)
      _ = ∏ q ∈ W.image anchor, q2 (q6 q) :=
        (prod_image (f := fun q => q2 (q6 q)) (g := anchor) (s := W) hInj).symm
      _ ≤ ∏ q ∈ q1, q2 (q6 q) := by
        apply Forest.prod_le_prod_of_subset_ge_one
        · intro q hq
          obtain ⟨p,hpW,rfl⟩ := mem_image.mp hq
          exact (hasSpec p hpW).1
        · exact fun q hq => q8 (q17 q hq)
  have hForest : (∏ p ∈ P, ((p:ℚ)+1)/p) ≤ ∏ s ∈ T, q2 s :=
    Forest.forest_prod_le (fun p hpP => ⟨(hp p hpP).1, by have := (hp p hpP).2.1; omega⟩)
      (fun r hr => hu r (mem_union_left _ hr))
  have hsplit : (∏ s ∈ W, q2 s) * ∏ s ∈ V, q2 s = ∏ s ∈ T, q2 s :=
    prod_filter_mul_prod_filter_not T hasAnchor q2
  have hn : 0 ≤ ∏ s ∈ V, q2 s := prod_nonneg (fun s hs =>
    le_trans (by norm_num) (q8 (by have := (hp s (hVP hs)).2.1; omega)))
  have ha : 0 ≤ ∏ q ∈ q1, q2 (q6 q) := prod_nonneg
    (fun q hq => le_trans (by norm_num) (q8 (q17 q hq)))
  have hall := hForest.trans (hsplit ▸ mul_le_mul hW hV hn ha)
  calc (∏ p ∈ P, ((p:ℚ)+1)/p) * (16382/16381) * (16448/16447)
      ≤ ((∏ q ∈ q1, q2 (q6 q)) * (1000033/1000000)) * (16382/16381) * (16448/16447) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hall (by norm_num)) (by norm_num)
    _ < 1000278/1000000 := by norm_num [q1, q6, q2, prod_insert]

end Five

namespace Five

def q0 : Finset ℕ :=
  {2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191, 16381, 16447}

private def q4 (p : ℕ) : ℚ :=
  if p = 2 then 1 + 1 / (2 : ℚ)^24 else
  if p = 257 then 1 + 1 / (257 : ℚ)^32 else 1 + 1 / (p : ℚ)

set_option maxRecDepth 4096 in
theorem abundance_lower {n : ℕ} (hn : n ≠ 0)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n)
    (ha : 24 ≤ n.factorization 2) (he : 32 ≤ n.factorization 257) :
    (1000278/1000000 : ℚ) ≤ (1 + 1/(16381:ℚ)) * (1 + 1/(16447:ℚ)) *
      ∏ p ∈ n.primeFactors \ q0, (1 + 1/(p:ℚ)) := by
  classical
  let w (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ n.factorization p
  have hpos {p : ℕ} (hp : p ∈ n.primeFactors) : (0 : ℚ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have htotal : ∏ p ∈ n.primeFactors, w p = 2 := by
    have hnum : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
      exact_mod_cast hbal
    have hden : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
    calc
      _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p := by
        apply prod_congr rfl
        intro p hp
        dsimp [w]
        field_simp [ne_of_gt (hpos hp)]
        ring
      _ = _ := by rw [prod_div_distrib, hnum, hden]; field_simp [hn]
  have hone (p : ℕ) : 0 ≤ w p := by
    exact add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _))
  have hsingle {p : ℕ} (hp : p ∈ n.primeFactors) : w p ≤ 1 + 1 / (p : ℚ) := by
    apply add_le_add_right
    apply one_div_le_one_div_of_le (hpos hp)
    have h₁ : (1 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have h₂ : 1 ≤ n.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    simpa using pow_le_pow_right₀ h₁ h₂
  have hcap {p : ℕ} (hp : p ∈ n.primeFactors) : w p ≤ q4 p := by
    by_cases h₂ : p = 2
    · subst p
      simp only [w, q4, if_true, Nat.cast_ofNat]
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)) _
    by_cases h₂₅₇ : p = 257
    · subst p
      change 1 + 1/(257:ℚ)^n.factorization 257 ≤ 1 + 1/(257:ℚ)^32
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)) _
    simpa [q4, h₂, h₂₅₇] using hsingle hp
  let R := n.primeFactors \ q0
  let C := n.primeFactors ∩ q0
  have hC (p : ℕ) : 1 ≤ q4 p := by
    unfold q4
    split_ifs <;> apply le_add_of_nonneg_right
    · norm_num
    · norm_num
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hfixed : ∏ p ∈ C, w p ≤ ∏ p ∈ q0, q4 p := by
    calc
      _ ≤ ∏ p ∈ C, q4 p :=
        prod_le_prod (fun p _ => hone p) (fun _ hp => hcap (mem_inter.mp hp).1)
      _ ≤ _ := prod_le_prod_of_subset_of_one_le inter_subset_right
        (fun p _ => (zero_le_one.trans (hC p))) (fun p _ _ => hC p)
  have hremaining : ∏ p ∈ R, w p ≤ ∏ p ∈ R, (1 + 1/(p:ℚ)) :=
    prod_le_prod (fun p _ => hone p) (fun _ hp => hsingle (mem_sdiff.mp hp).1)
  have hdecomp : ∏ p ∈ n.primeFactors, w p = (∏ p ∈ C, w p) * ∏ p ∈ R, w p := by
    rw [← prod_union]
    · have hh : C ∪ R = n.primeFactors := by
        rw [union_comm]; exact sdiff_union_inter _ _
      rw [hh]
    · exact disjoint_left.mpr fun _ hp hpr => (mem_sdiff.mp hpr).2 (mem_inter.mp hp).2
  have hbound : 2 ≤ (∏ p ∈ q0, q4 p) * ∏ p ∈ R, (1 + 1/(p:ℚ)) := by
    rw [← htotal, hdecomp]
    exact mul_le_mul hfixed hremaining (prod_nonneg fun p _ => hone p)
      (prod_nonneg fun p _ => zero_le_one.trans (hC p))
  have hco : (∏ p ∈ q0, q4 p) * (1000278/1000000 : ℚ) ≤
      2 * ((1 + 1/(16381:ℚ)) * (1 + 1/(16447:ℚ))) := by decide +kernel
  have hcp : (0 : ℚ) < ∏ p ∈ q0, q4 p :=
    prod_pos fun p _ => zero_lt_one.trans_le (hC p)
  apply le_of_mul_le_mul_left (a := ∏ p ∈ q0, q4 p) _ hcp
  calc
    _ ≤ _ := hco
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by ring

theorem abundance_lower_packing {n : ℕ} (hn : n ≠ 0)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n)
    (ha : 24 ≤ n.factorization 2) (he : 32 ≤ n.factorization 257) :
    (1000278/1000000 : ℚ) ≤
      (∏ p ∈ n.primeFactors \ q0, ((p:ℚ)+1)/p) * (16382/16381) * (16448/16447) := by
  have h := abundance_lower hn hbal ha he
  have eqprod : (∏ p ∈ n.primeFactors \ q0, ((p:ℚ)+1)/p) =
      ∏ p ∈ n.primeFactors \ q0, (1+1/(p:ℚ)) := by
    apply prod_congr rfl
    intro p hp
    have hp0 := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).ne_zero
    rw [add_div, div_self (Nat.cast_ne_zero.mpr hp0)]
  rw [eqprod]
  linarith

end Five

namespace Five


private theorem q26 {n r p q : ℕ}
    (balance : ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2*n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (ep : n.factorization p = 1) (eq : n.factorization q = 1)
    (rprime : r.Prime) (ro : r ≠ 2)
    (hrep : ∀ s, s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n ↔ s = 257) (r257 : r ≠ 257)
    (dp : r ∣ p+1) (dq : r ∣ q+1) : p = q := by
  by_contra hne
  have hsub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hp,hq⟩
  have hd := prod_dvd_prod_of_subset _ _ (fun s => 1+s^n.factorization s) hsub
  rw [balance] at hd
  simp [hne,ep,eq] at hd
  have h := (Nat.mul_dvd_mul dp dq).trans (by simpa [add_comm] using hd)
  have cop : Nat.Coprime (r^2) 2 := (rprime.coprime_iff_not_dvd.mpr
    (fun d => ro ((Nat.prime_dvd_prime_iff_eq rprime Nat.prime_two).mp d))).pow_left _
  exact r257 ((hrep r).mp ⟨rprime,ro,cop.dvd_of_dvd_mul_left (by simpa [pow_two] using h)⟩)

private def q11 : Finset ℕ := {3,5,7,31,223,991}
private def q9 : Finset ℕ := {5,19,223,991,1783,7927}
private theorem q20 : ∀ q ∈ q9, q.Prime ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ∈ q0 := by
  intro q h
  simp only [q9, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by decide,by decide,by decide⟩
-- uses note #306798
-- The successors of 5, 19, and 223 already account for 3, 5, and 7.
private theorem q40 : ∀ r ∈ q11, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ ∃ q ∈ q9, r ∣ q+1 := by
  intro r h
  simp only [q11, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨by norm_num, by decide, by decide, 5, by decide, by decide⟩
  · refine ⟨by norm_num, by decide, by decide, 19, by decide, by decide⟩
  · refine ⟨by norm_num, by decide, by decide, 223, by decide, by decide⟩
  · refine ⟨by norm_num, by decide, by decide, 991, by decide, by decide⟩
  · refine ⟨by norm_num, by decide, by decide, 1783, by decide, by decide⟩
  · refine ⟨by norm_num, by decide, by decide, 7927, by decide, by decide⟩
private theorem q29 : ∀ r ∈ q1, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 := by
  intro r h
  simp only [q1, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private theorem q36 : ({2,257,3,5,7,19,31,223,991,1783,7927,8191} : Finset ℕ) ⊆ q0 := by
  intro r h
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem q44 {q : ℕ} (h : q ∈ q42) : q = 4111 ∨ q ∈ q0 := by
  simp only [q42, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

private theorem q33 {r : ℕ} (h : r ∈ q0) :
    r = 2 ∨ r = 257 ∨ r ∈ q1 ∨ r ∈ q11 := by
  simp only [q0, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem q27 {p : ℕ} (h : 3592 ≤ p) : p ≠ 2 := by omega
private theorem q28 {p : ℕ} (h : 3592 ≤ p) : p ≠ 257 := by omega
private theorem q38 {p : ℕ} (h : 3592 ≤ p) (hp : p.Prime) (hs : ¬ 3 ∣ p+1) :
    p % 3 = 1 := by
  have h3 : ¬3 ∣ p := fun hd => by
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  omega

set_option maxHeartbeats 220000 in
theorem graph_data {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2*n)
    (rep : ∀ s, s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n ↔ s = 257)
    (simple : ∀ s ∈ n.primeFactors, s ≠ 2 → s ≠ 257 → n.factorization s = 1)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (h7927 : 7927 ∣ n) (h4111 : ¬ 4111 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n →
      q ∈ ({2,257,3,5,7,19,31,223,991,1783,7927,8191} : Finset ℕ) ∨ 3592 ≤ q) :
    let P := n.primeFactors \ q0
    (∀ p ∈ P, p.Prime ∧ 3592 ≤ p ∧ p % 3 = 1 ∧ p ∉ q42) ∧
    (∀ p ∈ P, ∀ r ∈ (p+1).primeFactors, r = 2 ∨ r = 257 ∨ r ∈ q1 ∨ r ∈ P) ∧
    (∀ r ∈ P ∪ q1, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q) ∧
    (∀ p ∈ P, ∀ r ∈ q1, ¬r^2 ∣ p+1) := by
  intro P
  have hdm : ∀ q ∈ q9, q ∈ n.primeFactors := by
    intro q hq
    refine Nat.mem_primeFactors.mpr ⟨(q20 q hq).1, ?_, hn⟩
    simp only [q9, mem_insert, mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have Pmem {p} (h : p ∈ P) : p ∈ n.primeFactors ∧ p ∉ q0 := mem_sdiff.mp h
  have hlarge {p} (hp : p ∈ P) : 3592 ≤ p := by
    obtain ⟨h,hnc⟩ := Pmem hp
    rcases small p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h) with hsmall | hlarge
    · exact (hnc (q36 hsmall)).elim
    · exact hlarge
  have hexp {p} (hp : p ∈ P) : n.factorization p = 1 :=
    simple _ (Pmem hp).1 (q27 (hlarge hp)) (q28 (hlarge hp))
  have hshift {p} (hp : p ∈ P) : p+1 ∣ 2*n := by
    rw [← balance]
    simpa [hexp hp, add_comm] using
      (dvd_prod_of_mem (fun s => 1+s^n.factorization s) (Pmem hp).1)
  have unused {p r} (hp : p ∈ P) (hr : r ∈ q11) : ¬r ∣ p+1 := by
    intro hrp
    obtain ⟨hrprime,hr2,hr257,q,hq,hdq⟩ := q40 _ hr
    obtain ⟨_,hq2,hq257,hcore⟩ := q20 _ hq
    have heq := q26 balance (Pmem hp).1 (hdm _ hq) (hexp hp)
      (simple _ (hdm _ hq) hq2 hq257) hrprime hr2 rep hr257 hrp hdq
    exact (Pmem hp).2 (heq.symm ▸ hcore)
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    have hm := (Pmem hp).1
    have hprime := Nat.prime_of_mem_primeFactors hm
    have no3 : ¬3 ∣ p+1 := unused hp (by decide)
    refine ⟨hprime,hlarge hp,q38 (hlarge hp) hprime no3,?_⟩
    intro he
    rcases q44 he with rfl|hcore
    · exact h4111 (Nat.dvd_of_mem_primeFactors hm)
    · exact (Pmem hp).2 hcore
  · intro p hp r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    by_cases h2 : r=2
    · exact Or.inl h2
    by_cases h257 : r=257
    · exact Or.inr (Or.inl h257)
    by_cases hf : r ∈ q1
    · exact Or.inr (Or.inr (Or.inl hf))
    refine Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨?_,?_⟩)))
    · refine Nat.mem_primeFactors.mpr ⟨rp,?_,hn⟩
      rcases rp.dvd_mul.mp (hd.trans (hshift hp)) with ht|ht
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ht)).elim
      · exact ht
    · intro hcore
      exact unused hp ((((q33 hcore).resolve_left h2).resolve_left h257).resolve_left hf) hd
  · intro r hr p hp q hq dp dq
    have spec : r.Prime ∧ r≠2 ∧ r≠257 := by
      rcases mem_union.mp hr with h|h
      · exact ⟨Nat.prime_of_mem_primeFactors (Pmem h).1,q27 (hlarge h),q28 (hlarge h)⟩
      · exact q29 _ h
    exact q26 balance (Pmem hp).1 (Pmem hq).1 (hexp hp) (hexp hq)
      spec.1 spec.2.1 rep spec.2.2 dp dq
  · intro p hp r hr hd
    obtain ⟨rp,r2,r257⟩ := q29 _ hr
    have cop := (rp.coprime_iff_not_dvd.mpr (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))).pow_left 2
    exact r257 ((rep r).mp ⟨rp,r2,cop.dvd_of_dvd_mul_left (hd.trans (hshift hp))⟩)

end Five

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- The large binary exponent would require more abundancy from the residual
simple primes than their allowed successor chains can supply. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hperfect hrep he _ ha24 h5 h19 _ _ h223 _ h991 h1783 h4111 h7927 _ hsmall _
  exfalso
  have hn0 : n ≠ 0 := hperfect.2.ne'
  have hb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hperfect
  have hs := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hrep
  have epos : 0 < n.factorization 257 := (show Nat.Prime 257 by norm_num).factorization_pos_of_dvd hn0 hs.1
  have ha : 24 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact ha24
  have hlo := Five.abundance_lower_packing hn0 hb ha (Nat.le_of_dvd epos (Nat.dvd_of_mod_eq_zero he))
  obtain ⟨hpr,hc,hu,hsq⟩ := Five.graph_data hn0 hb hrep hs.2 h5 h19 h223 h991 h1783 h7927 h4111 hsmall
  have hhi := Five.packing_of_bounds (fun hp hb hm hn hf hsq hq hd => Five.anchor_min hp hb hm hn hf hsq hq hd)
    Five.pure_bound _ hpr hc hu hsq
  exact (not_lt_of_ge hlo) hhi
