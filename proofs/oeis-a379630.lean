import OMAStatements.S_oeis_a379630
import Mathlib

namespace OMA.S_oeis_a379630

private abbrev C (n k : ℕ) : Prop := k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2

private def F (n k : ℕ) : Option ℕ :=
  if C n k then some ((n - k * (k + 1) / 2) / k + 1) else none

private lemma C_iff (n k : ℕ) : C n k ↔ ∃ m, n = k * (k + 1) / 2 + k * m := by
  constructor
  · rintro ⟨h, m, hm⟩
    exact ⟨m, by omega⟩
  · rintro ⟨m, hm⟩
    exact ⟨by omega, m, by omega⟩

private lemma tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)

private lemma sum_consec (k s : ℕ) :
    2 * ∑ i ∈ Finset.range k, (s + i) + k = k * (2 * s + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (k + 1) * (2 * s + (k + 1)) = k * (2 * s + k) + (2 * s + 2 * k + 1) := by ring
    rw [Finset.sum_range_succ, e, ← ih]
    ring

private lemma div_eq (n k m : ℕ) (hk : 1 ≤ k) (hm : n = k * (k + 1) / 2 + k * m) :
    (n - k * (k + 1) / 2) / k = m := by
  rw [show n - k * (k + 1) / 2 = k * m by omega]
  exact Nat.mul_div_cancel_left m (by omega)

private lemma smallestPart_eq (n k : ℕ) (hk : 1 ≤ k) : smallestPart n k = F n k := by
  unfold F
  have htri := tri k
  by_cases hC : C n k
  · rw [if_pos hC]
    obtain ⟨m, hm⟩ := (C_iff n k).1 hC
    rw [div_eq n k m hk hm]
    have hn2 : 2 * n + k = k * (2 * (m + 1) + k) := by
      have : k * (2 * (m + 1) + k) = k * (k + 1) + 2 * (k * m) + k := by ring
      omega
    have hmk : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
    have htpos : 1 ≤ k * (k + 1) / 2 := by
      have : 2 ≤ k * (k + 1) := by nlinarith
      omega
    cases hf : smallestPart n k with
    | none =>
      exfalso
      unfold smallestPart at hf
      rw [List.find?_eq_none] at hf
      apply hf (m + 1) (by rw [List.mem_range'_1]; omega)
      simp only [decide_eq_true_eq]
      have := sum_consec k (m + 1)
      omega
    | some s =>
      unfold smallestPart at hf
      have hp := List.find?_some hf
      simp only [decide_eq_true_eq] at hp
      have h1 := sum_consec k s
      rw [hp] at h1
      have h2 : k * (2 * s + k) = k * (2 * (m + 1) + k) := by omega
      have h3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h2
      congr 1
      omega
  · rw [if_neg hC]
    unfold smallestPart
    rw [List.find?_eq_none]
    intro s hs hp
    simp only [decide_eq_true_eq] at hp
    rw [List.mem_range'_1] at hs
    apply hC
    rw [C_iff]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine ⟨s', ?_⟩
    have h1 := sum_consec k (s' + 1)
    rw [hp] at h1
    have e : k * (2 * (s' + 1) + k) = 2 * (k * s') + k * (k + 1) + k := by ring
    omega

private lemma parts_snd (n : ℕ) :
    (parts n).map Prod.snd = (List.range' 1 n).filterMap (F n) := by
  unfold parts
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro k hk
  rw [List.mem_range'_1] at hk
  rw [← smallestPart_eq n k hk.1]
  cases smallestPart n k <;> rfl

private lemma range_ext (n : ℕ) :
    (List.range' 1 n).filterMap (F n) = (List.range' 1 (A003056 n)).filterMap (F n) := by
  have hr : A003056 n ≤ n := Nat.findGreatest_le n
  have hsplit : List.range' 1 n =
      List.range' 1 (A003056 n) ++ List.range' (1 + A003056 n) (n - A003056 n) := by
    rw [List.range'_append_1]
    congr 1
    omega
  rw [hsplit, List.filterMap_append]
  have hnil : (List.range' (1 + A003056 n) (n - A003056 n)).filterMap (F n) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro k hk
    rw [List.mem_range'_1] at hk
    unfold F
    rw [if_neg]
    rintro ⟨h, -⟩
    exact Nat.findGreatest_is_greatest (show A003056 n < k by omega) (by omega) h
  rw [hnil, List.append_nil]

private lemma value (n k : ℕ) (hk : 1 ≤ k) (hC : C n k) :
    ((-1 : ℤ) ^ (k + 1) * A235791 n k).natAbs = (n - k * (k + 1) / 2) / k + 1 := by
  obtain ⟨m, hm⟩ := (C_iff n k).1 hC
  rw [div_eq n k m hk hm]
  have htri := tri k
  have hq : (2 : ℚ) * n = k * (k + 1) + 2 * (k * m) := by
    have : 2 * n = k * (k + 1) + 2 * (k * m) := by omega
    exact_mod_cast this
  have hk0 : (0 : ℚ) < k := by exact_mod_cast hk
  have hx : ((n : ℚ) + 1) / k - ((k : ℚ) + 1) / 2 = m + 1 / k := by
    field_simp
    linarith
  have hceil : A235791 n k = ((m + 1 : ℕ) : ℤ) := by
    unfold A235791
    rw [hx, Int.ceil_eq_iff]
    push_cast
    constructor
    · have : (0 : ℚ) < 1 / k := by positivity
      linarith
    · have : (1 : ℚ) / k ≤ 1 := by
        rw [div_le_one hk0]
        exact_mod_cast hk
      linarith
  rw [hceil, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  simp

private lemma rhs_eq (n : ℕ) (l : List ℕ) (hl : ∀ k ∈ l, 1 ≤ k) :
    ((l.filter (fun k => A237048 n k = 1)).map
      (fun k => (-1 : ℤ) ^ (k + 1) * A235791 n k)).map Int.natAbs = l.filterMap (F n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : 1 ≤ a := hl a (by simp)
    have ih' := ih (fun k hk => hl k (by simp [hk]))
    by_cases hC : C n a
    · have h1 : A237048 n a = 1 := by unfold A237048; rw [if_pos hC]
      have h2 : F n a = some ((n - a * (a + 1) / 2) / a + 1) := by unfold F; rw [if_pos hC]
      rw [List.filter_cons_of_pos (p := fun k => decide (A237048 n k = 1)) (a := a)
        (decide_eq_true h1), List.map_cons, List.map_cons,
        List.filterMap_cons_some h2, ih', value n a ha hC]
    · have h1 : ¬ A237048 n a = 1 := by unfold A237048; rw [if_neg hC]; norm_num
      have h2 : F n a = none := by unfold F; rw [if_neg hC]
      rw [List.filter_cons_of_neg (p := fun k => decide (A237048 n k = 1)) (a := a)
        (by simpa using h1), List.filterMap_cons_none h2, ih']

private lemma length_filterMap_F (n : ℕ) (l : List ℕ) :
    (l.filterMap (F n)).length = (l.filter (fun k => C n k)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hC : C n a
    · have h2 : F n a = some ((n - a * (a + 1) / 2) / a + 1) := by unfold F; rw [if_pos hC]
      rw [List.filterMap_cons_some h2, List.filter_cons_of_pos (p := fun k => decide (C n k)) (a := a)
        (decide_eq_true hC),
        List.length_cons, List.length_cons, ih]
    · have h2 : F n a = none := by unfold F; rw [if_neg hC]
      rw [List.filterMap_cons_none h2, List.filter_cons_of_neg (p := fun k => decide (C n k)) (a := a)
        (by simpa using hC), ih]

private lemma len_card (n : ℕ) :
    ((List.range' 1 n).filter (fun k => C n k)).length =
      ((Finset.Icc 1 n).filter (fun k => C n k)).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range')]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, Finset.mem_filter,
    Finset.mem_Icc, decide_eq_true_eq]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by omega⟩, h3⟩

private lemma K_cases (n k : ℕ) (hk : 1 ≤ k) (hC : C n k) :
    (∃ a m, k = 2 * a + 1 ∧ n = (2 * a + 1) * (a + 1 + m)) ∨
    (∃ a m, 1 ≤ a ∧ k = 2 * a ∧ n = a * (2 * a + 1 + 2 * m)) := by
  obtain ⟨m, hm⟩ := (C_iff n k).1 hC
  rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩
  · right
    refine ⟨a, m, by omega, rfl, ?_⟩
    have : 2 * a * (2 * a + 1) / 2 = a * (2 * a + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hm, this]
    ring
  · left
    refine ⟨a, m, rfl, ?_⟩
    have : (2 * a + 1) * (2 * a + 1 + 1) / 2 = (2 * a + 1) * (a + 1) := by
      rw [show (2 * a + 1) * (2 * a + 1 + 1) = 2 * ((2 * a + 1) * (a + 1)) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hm, this]
    ring

private lemma K_of_odd (a m : ℕ) : C ((2 * a + 1) * (a + 1 + m)) (2 * a + 1) := by
  rw [C_iff]
  refine ⟨m, ?_⟩
  have : (2 * a + 1) * (2 * a + 1 + 1) / 2 = (2 * a + 1) * (a + 1) := by
    rw [show (2 * a + 1) * (2 * a + 1 + 1) = 2 * ((2 * a + 1) * (a + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [this]
  ring

private lemma K_of_even (a m : ℕ) : C (a * (2 * a + 1 + 2 * m)) (2 * a) := by
  rw [C_iff]
  refine ⟨m, ?_⟩
  have : 2 * a * (2 * a + 1) / 2 = a * (2 * a + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [this]
  ring

private def ifun (n k : ℕ) : ℕ := if k % 2 = 1 then k else 2 * n / k

private def jfun (n d : ℕ) : ℕ := if d * d < 2 * n then d else 2 * n / d

private lemma ifun_odd (n a : ℕ) : ifun n (2 * a + 1) = 2 * a + 1 := by
  unfold ifun
  rw [if_pos (by omega)]

private lemma ifun_even (a q : ℕ) (ha : 1 ≤ a) : ifun (a * q) (2 * a) = q := by
  unfold ifun
  rw [if_neg (by omega), show 2 * (a * q) = 2 * a * q by ring]
  exact Nat.mul_div_cancel_left _ (by omega)

private lemma jfun_small (b e : ℕ) (h : 2 * b + 1 < 2 * e) :
    jfun ((2 * b + 1) * e) (2 * b + 1) = 2 * b + 1 := by
  unfold jfun
  rw [if_pos]
  rw [show 2 * ((2 * b + 1) * e) = (2 * b + 1) * (2 * e) by ring]
  exact Nat.mul_lt_mul_of_pos_left h (by omega)

private lemma jfun_large (b e : ℕ) (h : 2 * e ≤ 2 * b + 1) :
    jfun ((2 * b + 1) * e) (2 * b + 1) = 2 * e := by
  unfold jfun
  rw [if_neg, show 2 * ((2 * b + 1) * e) = (2 * b + 1) * (2 * e) by ring]
  · exact Nat.mul_div_cancel_left _ (by omega)
  · rw [show 2 * ((2 * b + 1) * e) = (2 * b + 1) * (2 * e) by ring]
    exact not_lt.2 (Nat.mul_le_mul_left _ h)

private lemma card_K (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => C n k)).card =
      (n.divisors.filter (fun d => Odd d)).card := by
  apply Finset.card_nbij' (ifun n) (jfun n)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    rcases K_cases n k hk.1.1 hk.2 with ⟨a, m, rfl, hn'⟩ | ⟨a, m, ha, rfl, hn'⟩
    · rw [ifun_odd]
      exact ⟨⟨⟨a + 1 + m, hn'⟩, by omega⟩, odd_two_mul_add_one a⟩
    · rw [hn', ifun_even a _ ha]
      exact ⟨⟨⟨a, by ring⟩, by rw [← hn']; omega⟩, ⟨a + m, by ring⟩⟩
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨e, he⟩, -⟩, ⟨b, rfl⟩⟩ := hd
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h] at he; omega
      · exact h
    rcases Nat.lt_or_ge (2 * b + 1) (2 * e) with h | h
    · rw [he, jfun_small b e h]
      obtain ⟨m, rfl⟩ : ∃ m, e = b + 1 + m := ⟨e - (b + 1), by omega⟩
      refine ⟨⟨by omega, ?_⟩, K_of_odd b m⟩
      exact Nat.le_mul_of_pos_right _ (by omega)
    · rw [he, jfun_large b e h]
      obtain ⟨m, rfl⟩ : ∃ m, b = e + m := ⟨b - e, by omega⟩
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · exact Nat.mul_le_mul_right e (show 2 ≤ 2 * (e + m) + 1 by omega)
      · rw [show (2 * (e + m) + 1) * e = e * (2 * e + 1 + 2 * m) by ring]
        exact K_of_even e m
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases K_cases n k hk.1.1 hk.2 with ⟨a, m, rfl, hn'⟩ | ⟨a, m, ha, rfl, hn'⟩
    · rw [ifun_odd, hn']
      exact jfun_small a (a + 1 + m) (by omega)
    · rw [hn', ifun_even a _ ha]
      have := jfun_large (a + m) a (by omega)
      rw [show (2 * (a + m) + 1) * a = a * (2 * a + 1 + 2 * m) by ring,
        show 2 * (a + m) + 1 = 2 * a + 1 + 2 * m by ring] at this
      exact this
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨e, he⟩, -⟩, ⟨b, rfl⟩⟩ := hd
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h] at he; omega
      · exact h
    rcases Nat.lt_or_ge (2 * b + 1) (2 * e) with h | h
    · rw [he, jfun_small b e h, ifun_odd]
    · rw [he, jfun_large b e h, Nat.mul_comm (2 * b + 1) e, ifun_even e _ he1]

end OMA.S_oeis_a379630

open OMA.S_oeis_a379630 in
theorem OMA.solution : type_of% @OMA.S_oeis_a379630.main := by
  intro n hn
  have h1 := parts_snd n
  have hlen : ((parts n).map Prod.snd).length = A001227 n := by
    rw [h1, length_filterMap_F, len_card, card_K n hn]
    rfl
  unfold row
  rw [List.take_left' hlen, h1, range_ext]
  unfold A341971row A341970row
  exact (rhs_eq n _ (fun k hk => (List.mem_range'_1.1 hk).1)).symm
