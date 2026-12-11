import OMAReductions.R_oeis_a398768_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

namespace TwoNines

private def bitsValue (digits : List ℕ) : ℕ :=
  Nat.ofDigits 10 (digits.map fun d => if d = 9 then 1 else 0)

private def repunit (n : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate n 1)

private theorem normalizeDigits (ds : List ℕ) (h : ∀ a ∈ ds, a = 3 ∨ a = 9) :
    ds.sum = 3 * (ds.length + 2 * ds.count 9) ∧
    ds.prod = 3 ^ (ds.length + ds.count 9) ∧
    Nat.ofDigits 10 ds = 3 * (repunit ds.length + 2 * bitsValue ds) := by
  induction ds with
  | nil => simp [repunit, bitsValue]
  | cons d l ih =>
    obtain ⟨hs, hp, hv⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rcases h d (by simp) with rfl | rfl
    · have hcount : (3 :: l).count 9 = l.count 9 := by simp
      simp only [List.sum_cons, List.prod_cons, List.length_cons, hs, hp, hcount]
      refine ⟨by ring, ?_, ?_⟩
      · rw [show l.length+1+l.count 9 = l.length+l.count 9+1 by omega, pow_succ']
      · simp only [repunit, bitsValue, List.replicate_succ, List.map_cons,
          Nat.ofDigits_cons, show ¬ (3 : ℕ) = 9 by decide, if_false] at hv ⊢
        rw [hv]
        ring
    · have hcount : (9 :: l).count 9 = l.count 9 + 1 := by simp
      simp only [List.sum_cons, List.prod_cons, List.length_cons, hs, hp, hcount]
      refine ⟨by ring, ?_, ?_⟩
      · rw [show l.length+1+(l.count 9+1) = l.length+l.count 9+2 by omega,
          pow_add (3 : ℕ) (l.length+l.count 9) 2]
        norm_num [mul_comm]
      · simp only [repunit, bitsValue, List.replicate_succ, List.map_cons,
          Nat.ofDigits_cons, if_true] at hv ⊢
        rw [hv]
        ring

private theorem onePosition (ds : List ℕ) (hcount : ds.count 9 = 1) :
    ∃ i < ds.length, bitsValue ds = 10 ^ i := by
  induction ds with
  | nil => simp at hcount
  | cons d l ih =>
    by_cases hd : d = 9
    · subst d
      have hl : l.count 9 = 0 := by simpa using hcount
      have hm : l.map (fun t => if t = 9 then 1 else 0) = List.replicate l.length 0 := by
        have aux : ∀ x ∈ l.map (fun t => if t = 9 then 1 else 0), x = 0 := by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          have ht' : t ≠ 9 := fun h => List.count_eq_zero.mp hl (h ▸ ht)
          simp [ht']
        simpa only [List.length_map] using List.eq_replicate_of_mem aux
      refine ⟨0, by simp, ?_⟩
      simp [bitsValue, Nat.ofDigits_cons, hm, Nat.ofDigits_replicate_zero]
    · have hl : l.count 9 = 1 := by simpa [List.count_cons, hd] using hcount
      obtain ⟨i, hi, he⟩ := ih hl
      refine ⟨i+1, by simp [hi], ?_⟩
      change Nat.ofDigits 10 ((if d = 9 then 1 else 0) :: _) = _
      rw [if_neg hd, Nat.ofDigits_cons, zero_add, show Nat.ofDigits 10 _ = bitsValue l from rfl, he, pow_succ']

private theorem twoPositions (ds : List ℕ) (hcount : ds.count 9 = 2) :
    ∃ i j : ℕ, i < j ∧ j < ds.length ∧ bitsValue ds = 10 ^ i + 10 ^ j := by
  induction ds with
  | nil => simp at hcount
  | cons d l ih =>
    by_cases hd : d = 9
    · subst d
      have hl : l.count 9 = 1 := by simpa using hcount
      obtain ⟨i, hi, he⟩ := onePosition l hl
      refine ⟨0, i+1, by omega, by simp [hi], ?_⟩
      change Nat.ofDigits 10 ((if (9 : ℕ) = 9 then 1 else 0) :: _) = _
      rw [if_pos rfl, Nat.ofDigits_cons, show Nat.ofDigits 10 _ = bitsValue l from rfl, he, pow_succ', pow_zero]
    · have hl : l.count 9 = 2 := by simpa [List.count_cons, hd] using hcount
      obtain ⟨i, j, hi, hj, he⟩ := ih hl
      refine ⟨i+1, j+1, by omega, by simp [hj], ?_⟩
      change Nat.ofDigits 10 ((if d = 9 then 1 else 0) :: _) = _
      rw [if_neg hd, Nat.ofDigits_cons, zero_add, show Nat.ofDigits 10 _ = bitsValue l from rfl,
        he, pow_succ', pow_succ', mul_add]

theorem necessaryCondition (ds : List ℕ) (h : ∀ a ∈ ds, a = 3 ∨ a = 9)
    (hcount : ds.count 9 = 2) (hdiv : ds.prod * ds.sum ∣ Nat.ofDigits 10 ds) :
    ∃ i j : ℕ, i < j ∧ j < ds.length ∧
      3 ^ (ds.length + 2) * (ds.length + 4) ∣ repunit ds.length + 2 * (10 ^ i + 10 ^ j) := by
  obtain ⟨hs,hp,hv⟩ := normalizeDigits ds h
  obtain ⟨i,j,hi,hj,he⟩ := twoPositions ds hcount
  have hdiv' := hdiv
  rw [hs, hp, hv, hcount, he] at hdiv'
  exact ⟨i, j, hi, hj, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (3 : ℕ)) (by simpa only [mul_left_comm] using hdiv')⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem positions23 (i j : Fin 23) (hij : i.val < j.val) :
    (repunit 23 + 2 * (10 ^ i.val + 10 ^ j.val)) % (3^10) ≠ 0 := by
  have repMod : repunit 23 % (3^10) = 33485 := by decide +kernel
  have check : ∀ a b : Fin 23, a.val < b.val →
      (33485 + 2 * (10 ^ a.val + 10 ^ b.val)) % (3^10) ≠ 0 := by decide +kernel
  rw [Nat.add_mod, repMod, Nat.add_mod_mod]
  exact check i j hij

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem positions41 (i j : Fin 41) (hij : i.val < j.val) :
    (repunit 41 + 2 * (10 ^ i.val + 10 ^ j.val)) % (3^10) ≠ 0 := by
  have repMod : repunit 41 % (3^10) = 25970 := by decide +kernel
  have check : ∀ a b : Fin 41, a.val < b.val →
      (25970 + 2 * (10 ^ a.val + 10 ^ b.val)) % (3^10) ≠ 0 := by decide +kernel
  rw [Nat.add_mod, repMod, Nat.add_mod_mod]
  exact check i j hij

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem positions59 (i j : Fin 59) (hij : i.val < j.val) :
    (repunit 59 + 2 * (10 ^ i.val + 10 ^ j.val)) % (3^10) ≠ 0 := by
  have repMod : repunit 59 % (3^10) = 47615 := by decide +kernel
  have check : ∀ a b : Fin 59, a.val < b.val →
      (47615 + 2 * (10 ^ a.val + 10 ^ b.val)) % (3^10) ≠ 0 := by decide +kernel
  rw [Nat.add_mod, repMod, Nat.add_mod_mod]
  exact check i j hij

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem positions77 (i j : Fin 77) (hij : i.val < j.val) :
    (repunit 77 + 2 * (10 ^ i.val + 10 ^ j.val)) % (3^10) ≠ 0 := by
  have repMod : repunit 77 % (3^10) = 39371 := by decide +kernel
  have check : ∀ a b : Fin 77, a.val < b.val →
      (39371 + 2 * (10 ^ a.val + 10 ^ b.val)) % (3^10) ≠ 0 := by decide +kernel
  rw [Nat.add_mod, repMod, Nat.add_mod_mod]
  exact check i j hij

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem positions95 (i j : Fin 95) (hij : i.val < j.val) :
    (repunit 95 + 2 * (10 ^ i.val + 10 ^ j.val)) % (3^10) ≠ 0 := by
  have repMod : repunit 95 % (3^10) = 1238 := by decide +kernel
  have check : ∀ a b : Fin 95, a.val < b.val →
      (1238 + 2 * (10 ^ a.val + 10 ^ b.val)) % (3^10) ≠ 0 := by decide +kernel
  rw [Nat.add_mod, repMod, Nat.add_mod_mod]
  exact check i j hij

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem positions113 (i j : Fin 113) (hij : i.val < j.val) :
    (repunit 113 + 2 * (10 ^ i.val + 10 ^ j.val)) % (3^10) ≠ 0 := by
  have repMod : repunit 113 % (3^10) = 51314 := by decide +kernel
  have check : ∀ a b : Fin 113, a.val < b.val →
      (51314 + 2 * (10 ^ a.val + 10 ^ b.val)) % (3^10) ≠ 0 := by decide +kernel
  rw [Nat.add_mod, repMod, Nat.add_mod_mod]
  exact check i j hij

private theorem boundedPositions (n i j : ℕ) (hlo : 17 ≤ n) (hhi : n < 131)
    (hres : n % 18 = 5) (hij : i < j) (hj : j < n) :
    (repunit n + 2 * (10 ^ i + 10 ^ j)) % (3^10) ≠ 0 := by
  have hi : i < n := by omega
  have hcases : n = 23 ∨ n = 41 ∨ n = 59 ∨ n = 77 ∨ n = 95 ∨ n = 113 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact positions23 ⟨i, hi⟩ ⟨j, hj⟩ hij
  · exact positions41 ⟨i, hi⟩ ⟨j, hj⟩ hij
  · exact positions59 ⟨i, hi⟩ ⟨j, hj⟩ hij
  · exact positions77 ⟨i, hi⟩ ⟨j, hj⟩ hij
  · exact positions95 ⟨i, hi⟩ ⟨j, hj⟩ hij
  · exact positions113 ⟨i, hi⟩ ⟨j, hj⟩ hij

theorem ruledOutTwoNines (ds : List ℕ) (h : ∀ a ∈ ds, a = 3 ∨ a = 9)
    (hcount : ds.count 9 = 2) (hlo : 17 ≤ ds.length) (hhi : ds.length < 131)
    (hodd : Odd ds.length) (hs : 27 ∣ ds.sum) :
    ¬ ds.prod * ds.sum ∣ Nat.ofDigits 10 ds := by
  intro hdiv
  have hsum := (normalizeDigits ds h).1
  rw [hcount] at hsum
  have hres : ds.length % 18 = 5 := by
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := hodd
    omega
  obtain ⟨i,j,hij,hj,hd⟩ := necessaryCondition ds h hcount hdiv
  have hpower : 3^10 ∣ 3^(ds.length+2) := pow_dvd_pow _ (by omega)
  have hfinal := (dvd_mul_of_dvd_left hpower (ds.length+4)).trans hd
  exact boundedPositions _ _ _ hlo hhi hres hij hj (Nat.mod_eq_zero_of_dvd hfinal)

end TwoNines


namespace OMA.R_oeis_a398768_R1_H2_R1_H2_R1_H1_R1

private lemma mod27_of_ternary_digits (l : List ℕ) (h : ∀ d ∈ l, 3 ∣ d) :
    Nat.ofDigits 10 l ≡ l.sum [MOD 27] := by
  induction l with
  | nil => exact Nat.ModEq.refl 0
  | cons x l ih =>
    have hl : ∀ d ∈ l, 3 ∣ d := fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hsum : 3 ∣ l.sum := List.dvd_sum hl
    obtain ⟨q, hq⟩ := hsum
    have hmul : 10 * l.sum ≡ l.sum [MOD 27] := by
      rw [hq]
      change (10 * (3 * q)) % 27 = (3 * q) % 27
      omega
    simp only [Nat.ofDigits_cons, List.sum_cons]
    exact (Nat.ModEq.refl x).add (((ih hl).mul_left 10).trans hmul)

private lemma power_three_dvd_digit_prod (l : List ℕ) (h : ∀ d ∈ l, 3 ∣ d) :
    3 ^ l.length ∣ l.prod := by
  induction l with
  | nil => simp
  | cons d t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact mul_dvd_mul (h d (by simp)) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

private lemma digits_sum_dvd27 (k : ℕ) (h : ∀ d ∈ Nat.digits 10 k, 3 ∣ d)
    (hlen : 3 ≤ (Nat.digits 10 k).length) (hdiv : (Nat.digits 10 k).prod ∣ k) :
    27 ∣ (Nat.digits 10 k).sum := by
  have hpow : 27 ∣ 3 ^ (Nat.digits 10 k).length := by
    change 3 ^ (3 : ℕ) ∣ 3 ^ (Nat.digits 10 k).length
    exact pow_dvd_pow _ hlen
  have hk : 27 ∣ k := hpow.trans ((power_three_dvd_digit_prod _ h).trans hdiv)
  have heq := mod27_of_ternary_digits _ h
  rw [Nat.ofDigits_digits] at heq
  exact (heq.dvd_iff (dvd_refl 27)).mp hk

private lemma positional_mod81 (l : List ℕ) (j : ℕ) :
    (1 + 9 * j) * Nat.ofDigits 10 l ≡
      (l.zipIdx j |>.map (fun p => (1 + 9 * p.2) * p.1)).sum [MOD 81] := by
  induction l generalizing j with
  | nil => simp only [Nat.ofDigits_nil, Nat.mul_zero]; exact Nat.ModEq.refl 0
  | cons d t ih =>
    simp only [Nat.ofDigits_cons, List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    apply (Nat.ModEq.refl _).add
    have h : (1 + 9 * j) * 10 ≡ 1 + 9 * (j + 1) [MOD 81] := by
      change ((1 + 9 * j) * 10) % 81 = (1 + 9 * (j + 1)) % 81
      omega
    rw [← Nat.mul_assoc]
    exact (h.mul_right (Nat.ofDigits 10 t)).trans (ih (j + 1))

private lemma positional_dvd81 (k : ℕ) (hk : 81 ∣ k) :
    81 ∣ (((Nat.digits 10 k).zipIdx).map (fun p => (1 + 9 * p.2) * p.1)).sum := by
  have heq := positional_mod81 (Nat.digits 10 k) 0
  rw [Nat.ofDigits_digits, Nat.mul_zero, Nat.add_zero, Nat.one_mul] at heq
  exact (heq.dvd_iff (dvd_refl 81)).mp hk

set_option maxHeartbeats 0 in
private lemma noShortCounterexample (k : ℕ)
    (h : ∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 9) (hodd : Odd (Nat.digits 10 k).length)
    (hmin : 3 ≤ (Nat.digits 10 k).length) (hmax : (Nat.digits 10 k).length ≤ 15)
    (hs : 27 ∣ (Nat.digits 10 k).sum) :
    ¬ (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k := by
  let words (n : ℕ) : List (List ℕ) :=
    Nat.rec [[]] (fun _ prev => prev.map (3 :: ·) ++ prev.map (9 :: ·)) n
  have mem_words (l : List ℕ) (hl : ∀ d ∈ l, d = 3 ∨ d = 9) : l ∈ words l.length := by
    induction l with
    | nil => simp [words]
    | cons d t ih =>
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      change d :: t ∈ (words t.length).map (3 :: ·) ++ (words t.length).map (9 :: ·)
      rcases hl d (by simp) with rfl | rfl
      · exact List.mem_append_left _ (List.mem_map_of_mem ht)
      · exact List.mem_append_right _ (List.mem_map_of_mem ht)
  let good (l : List ℕ) : Bool :=
    decide (27 ∣ l.sum → ¬ l.prod * l.sum ∣ Nat.ofDigits 10 l)
  have all_good (n : ℕ) (ho : Odd n) (hm : 3 ≤ n) (h15 : n ≤ 15) : (words n).all good = true := by
    obtain ⟨j, hj⟩ := ho
    have hn : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hg := List.all_eq_true.mp (all_good _ hodd hmin hmax) _ (mem_words _ h)
  have hg' := of_decide_eq_true hg
  rw [Nat.ofDigits_digits] at hg'
  exact hg' hs

private lemma sumCountThree (l : List ℕ) (h : ∀ d ∈ l, d = 3 ∨ d = 9) :
    l.sum + 6 * l.count 3 = 9 * l.length := by
  induction l with
  | nil => simp
  | cons d t ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rcases h d (by simp) with rfl | rfl
    · have hc : (3 :: t).count 3 = t.count 3 + 1 := by simp
      rw [List.sum_cons, List.length_cons, hc]
      omega
    · have hc : (9 :: t).count 3 = t.count 3 := by simp
      rw [List.sum_cons, List.length_cons, hc]
      omega

private lemma countThreeLower (l : List ℕ) (h : ∀ d ∈ l, d = 3 ∨ d = 9)
    (h3 : 3 ∈ l) (hs : 27 ∣ l.sum) : 3 ≤ l.count 3 := by
  have hcnt := sumCountThree l h
  have hpos := List.count_pos_iff.mpr h3
  obtain ⟨j, hj⟩ := hs
  omega

private lemma repeatedDigitsFormula (d m : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate m d) + d = d * 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
      nlinarith only [ih]

/-- A positive decimal numeral repeating one positive multiple of three fails
the digit-product times digit-sum divisibility condition. -/
private lemma repeatedDigitNotDvd (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hd3 : 3 ∣ d)
    (hdigits : ∀ a ∈ Nat.digits 10 n, a = d) :
    ¬ ((Nat.digits 10 n).prod * (Nat.digits 10 n).sum) ∣ n := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let m := (Nat.digits 10 n).length
  have hm : 0 < m := by
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  have hrep : Nat.digits 10 n = List.replicate m d :=
    List.eq_replicate_iff.mpr ⟨rfl, hdigits⟩
  have hnform := repeatedDigitsFormula d m
  rw [← hrep, Nat.ofDigits_digits] at hnform
  have hdecomp : 9 * n = d * (10 ^ m - 1) := by
    rw [Nat.mul_sub, mul_one]
    omega
  have hp : 1 < 10 ^ m := one_lt_pow₀ (by decide : 1 < (10 : ℕ)) hm.ne'
  have hlte : padicValNat 3 (10 ^ m - 1) = 2 + padicValNat 3 m := by
    have H := padicValNat.pow_sub_pow (p := 3) (x := 10) (y := 1)
      (by decide : Odd (3 : ℕ)) (by decide) (by decide) (by decide) hm.ne'
    have h9 : padicValNat 3 9 = 2 := padicValNat.prime_pow (p := 3) 2
    simpa only [one_pow, show (10 : ℕ) - 1 = 9 by decide, h9] using H
  have h9 : padicValNat 3 9 = 2 := padicValNat.prime_pow (p := 3) 2
  have hv := congrArg (padicValNat 3) hdecomp
  rw [padicValNat.mul (by decide : (9 : ℕ) ≠ 0) hn.ne', h9,
    padicValNat.mul hd.ne' (Nat.sub_ne_zero_of_lt hp), hlte] at hv
  intro hdiv
  rw [hrep, List.prod_replicate, List.sum_replicate] at hdiv
  obtain ⟨q, hq⟩ := hdiv
  change n = d ^ m * (m * d) * q at hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp [hn.ne'] at hq
  have hd0 : d ^ m * (m * d) ≠ 0 := by positivity
  have hvq := congrArg (padicValNat 3) hq
  rw [padicValNat.mul hd0 hq0, padicValNat.mul (pow_ne_zero _ hd.ne') (mul_ne_zero hm.ne' hd.ne'),
    padicValNat.pow, padicValNat.mul hm.ne' hd.ne'] at hvq
  have hvd : 1 ≤ padicValNat 3 d := one_le_padicValNat_of_dvd hd.ne' hd3
  have hvpos : 0 < m * padicValNat 3 d := Nat.mul_pos hm hvd
  omega

private lemma allThreesValue (m : ℕ) :
    Nat.ofDigits 10 (List.replicate m 3) =
      3 * Nat.ofDigits 10 (List.replicate m 1) := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.replicate_succ, Nat.ofDigits_cons, ih]; omega

/-- Least-significant-first decimal digits with one nine and otherwise threes. -/
private lemma oneNineFormula (ds : List ℕ) (hdigits : ∀ a ∈ ds, a = 3 ∨ a = 9)
    (hone : ds.count 9 = 1) :
    ∃ j < ds.length,
      Nat.ofDigits 10 ds = 3 * (Nat.ofDigits 10 (List.replicate ds.length 1) + 2 * 10^j) ∧
      ds.sum = 3 * (ds.length + 2) ∧ ds.prod = 3 ^ (ds.length + 1) := by
  induction ds with
  | nil => simp at hone
  | cons a t ih =>
      have ht : ∀ v ∈ t, v = 3 ∨ v = 9 := fun v hv =>
        hdigits v (List.mem_cons_of_mem _ hv)
      rcases hdigits a List.mem_cons_self with rfl | rfl
      · have hc : t.count 9 = 1 := by simpa using hone
        obtain ⟨j, hj, hjnum, hsum, hprod⟩ := ih ht hc
        refine ⟨j + 1, by simpa, ?_, ?_, ?_⟩
        · simp only [Nat.ofDigits_cons, List.length_cons, List.replicate_succ, hjnum, pow_succ]
          ring
        · simp only [List.sum_cons, List.length_cons, hsum]
          omega
        · simp only [List.prod_cons, List.length_cons, hprod, pow_succ]
          ring
      · have hnot : 9 ∉ t := List.count_eq_zero.mp (by simpa using hone)
        have hrept : t = List.replicate t.length 3 := by
          refine List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
          intro v hv
          rcases ht v hv with h | rfl
          · exact h
          · exact False.elim (hnot hv)
        have hv : Nat.ofDigits 10 t = 3 * Nat.ofDigits 10 (List.replicate t.length 1) :=
          (congrArg (Nat.ofDigits 10) hrept).trans (allThreesValue t.length)
        have hs : t.sum = t.length * 3 := by
          have h := congrArg List.sum hrept
          simpa using h
        have hp : t.prod = 3 ^ t.length := by simpa using congrArg List.prod hrept
        refine ⟨0, by simp, ?_, ?_, ?_⟩
        · simp only [Nat.ofDigits_cons, List.length_cons, List.replicate_succ, hv, pow_zero]
          ring
        · simp only [List.sum_cons, List.length_cons, hs]
          omega
        · simp only [List.prod_cons, List.length_cons, hp, pow_succ]
          ring

private lemma oneNineObstruction (ds : List ℕ) (hdigits : ∀ a ∈ ds, a = 3 ∨ a = 9)
    (hone : ds.count 9 = 1) (hodd : Odd ds.length) (h27 : 27 ∣ ds.sum)
    (hdiv : ds.prod * ds.sum ∣ Nat.ofDigits 10 ds) :
    ∃ j < ds.length, ds.length % 18 = 7 ∧ 3 ^ (ds.length + 1) * (ds.length + 2) ∣
      Nat.ofDigits 10 (List.replicate ds.length 1) + 2 * 10 ^ j := by
  obtain ⟨j, hj, hval, hsum, hprod⟩ := oneNineFormula ds hdigits hone
  have hResidue : ds.length % 18 = 7 := by
    rw [hsum] at h27
    obtain ⟨a, ha⟩ := h27
    obtain ⟨b, hb⟩ := hodd
    omega
  refine ⟨j, hj, hResidue, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (3 : ℕ)) ?_⟩
  rw [hval, hsum, hprod, ← mul_left_comm] at hdiv
  exact hdiv

private lemma one_add_le_three_pow (n : ℕ) : n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ]
      omega

/-- Once all but one nine in a word of threes and nines are fixed, the
3-adic divisibility condition allows at most one position for the last nine. -/
theorem ninePositionUnique (m A i j : ℕ) (hm : 1 ≤ m) (hi : i < m) (hj : j < m)
    (hdi : 3 ^ (m + 1) ∣ A + 2 * 10 ^ i) (hdj : 3 ^ (m + 1) ∣ A + 2 * 10 ^ j) :
    i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi hdj hdi (by omega)).symm
  by_contra hne
  have hdpos : 0 < j - i := by omega
  have hpow : 10 ^ j = (10 : ℕ) ^ i * 10 ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij]
  have hdiff : (A + 2 * 10 ^ j) - (A + 2 * 10 ^ i) =
      2 * 10 ^ i * (10 ^ (j - i) - 1) := by
    rw [Nat.add_sub_add_left, Nat.mul_sub, mul_one, hpow, mul_assoc]
  have hdiv := Nat.dvd_sub hdj hdi
  rw [hdiff] at hdiv
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hz : 10 ^ (j - i) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1 < (10 : ℕ)) hdpos.ne')
  have hprod : 2 * 10 ^ i * (10 ^ (j - i) - 1) ≠ 0 := by positivity
  have hv := (padicValNat_dvd_iff_le hprod).mp hdiv
  have h2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have h10 : padicValNat 3 10 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have h9 : padicValNat 3 9 = 2 := padicValNat.prime_pow (p := 3) 2
  have hlte : padicValNat 3 (10 ^ (j - i) - 1) = 2 + padicValNat 3 (j - i) := by
    have H := padicValNat.pow_sub_pow (p := 3) (x := 10) (y := 1)
      (by decide : Odd (3 : ℕ)) (by decide) (by decide) (by decide) hdpos.ne'
    simpa only [one_pow, show (10 : ℕ) - 1 = 9 by decide, h9] using H
  rw [padicValNat.mul (by positivity : 2 * 10 ^ i ≠ 0) hz,
    padicValNat.mul (by decide : (2 : ℕ) ≠ 0) (by positivity : (10 : ℕ)^i ≠ 0),
    padicValNat.pow, h2, h10, mul_zero, zero_add, hlte] at hv
  have hle : m - 1 ≤ padicValNat 3 (j - i) := by omega
  have hdvd := (padicValNat_dvd_iff_le hdpos.ne').mpr hle
  have hmle : m ≤ 3 ^ (m - 1) := by
    have := one_add_le_three_pow (m - 1)
    omega
  have := hmle.trans (Nat.le_of_dvd hdpos hdvd)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Fixed modulus excludes every one-nine length from 17 through 999. -/
private lemma oneNineLongBounded (n j : ℕ) (hn : 17 ≤ n) (hnmax : n < 1000)
    (hnmod : n % 18 = 7) (hj : j < n) :
    ¬ 3^13 ∣ Nat.ofDigits 10 (List.replicate n 1) + 2*10^j := by
  let rep : ℕ → ℕ := Nat.rec 0 (fun _ x => (1 + 10*x) % (3^13))
  let p10 : ℕ → ℕ := Nat.rec 1 (fun _ x => (10*x) % (3^13))
  have rep_eq (l : ℕ) : rep l = Nat.ofDigits 10 (List.replicate l 1) % (3^13) := by
    induction l with
    | zero => rfl
    | succ l ih =>
        change (1 + 10*rep l) % (3^13) = _
        rw [ih, List.replicate_succ, Nat.ofDigits_cons, Nat.add_mod 1, Nat.mul_mod_mod,
          ← Nat.add_mod]
  have p10_eq (l : ℕ) : p10 l = 10 ^ l % (3^13) := by
    induction l with
    | zero => rfl
    | succ l ih =>
        change (10*p10 l) % (3^13) = _
        rw [ih, Nat.mul_mod_mod, pow_succ' (10 : ℕ) l]
  have bounded :
      ∀ a : Fin 56, 1 ≤ a.val → ∀ b : Fin 1000, b.val < 18*a.val+7 →
      (rep (18*a.val+7) + 2*p10 b.val) % (3^13) ≠ 0 := by
    dsimp only [rep, p10]
    decide +kernel
  have hnform : n = 18 * (n / 18) + 7 := by omega
  have ha0 : 1 ≤ n / 18 := by omega
  have ha1 : n / 18 < 56 := by omega
  have hb : j < 1000 := by omega
  have hj' : j < 18 * (n / 18) + 7 := by omega
  have h := bounded ⟨n / 18, ha1⟩ ha0 ⟨j, hb⟩ hj'
  change (rep (18*(n/18)+7) + 2*p10 j) % (3^13) ≠ 0 at h
  rw [← hnform, rep_eq, p10_eq, Nat.add_mod, Nat.mod_mod, Nat.mul_mod_mod, ← Nat.add_mod] at h
  exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

/-- The arithmetic obstruction for words with just one nine. The length residue
and the position bounds follow from the digit conditions. -/
def H1 : Prop := ∀ n j : ℕ,
  1000 ≤ n → n % 18 = 7 → j < n →
  ¬ (3 ^ (n + 1) * (n + 2)) ∣ Nat.ofDigits 10 (List.replicate n 1) + 2 * 10 ^ j

/-- The remaining mixed family, with two or more nines and at least three threes. -/
def H2 : Prop := ∀ k : ℕ,
  (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 9) →
  Odd (Nat.digits 10 k).length → 17 ≤ (Nat.digits 10 k).length →
  3 ≤ (Nat.digits 10 k).count 3 → 2 ≤ (Nat.digits 10 k).count 9 →
  (131 ≤ (Nat.digits 10 k).length ∨ 3 ≤ (Nat.digits 10 k).count 9) →
  27 ∣ (Nat.digits 10 k).sum →
  81 ∣ (((Nat.digits 10 k).zipIdx).map (fun p => (1 + 9 * p.2) * p.1)).sum →
  ¬ (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k

theorem main : H1 → H2 → OMA.R_oeis_a398768_R1_H2_R1_H2_R1.H1 := by
  intro hOne hMany k hd hOdd hMin _ hCounter
  let ds := Nat.digits 10 k
  have hProd : ds.prod ∣ k := (dvd_mul_right _ _).trans hCounter
  have hThree : ∀ d ∈ ds, 3 ∣ d := by
    intro d h
    rcases hd d h with rfl | rfl <;> decide
  have hSum := digits_sum_dvd27 k hThree hMin hProd
  change 27 ∣ ds.sum at hSum
  have hLen : 17 ≤ ds.length := by
    by_contra! hShort
    have h15 : ds.length ≤ 15 := by
      obtain ⟨j, hj⟩ := hOdd
      change ds.length = 2 * j + 1 at hj
      omega
    exact noShortCounterexample k hd hOdd hMin h15 hSum hCounter
  have hPos : 0 < k := by
    by_contra! h
    have hk : k = 0 := by omega
    subst k
    simp at hMin
  by_cases h3 : 3 ∈ ds
  · by_cases h9 : 9 ∈ ds
    · have hCount3 := countThreeLower ds hd h3 hSum
      have hCount9 := List.count_pos_iff.mpr h9
      by_cases hOneNine : ds.count 9 = 1
      · have hkDigits : Nat.ofDigits 10 ds = k := Nat.ofDigits_digits _ _
        obtain ⟨j, hj, hResidue, hDiv⟩ :=
          oneNineObstruction ds hd hOneNine hOdd hSum (hkDigits.symm ▸ hCounter)
        have hLong : 1000 ≤ ds.length := by
          by_contra! hShort
          have hPow : 3 ^ 13 ∣ 3 ^ (ds.length + 1) := pow_dvd_pow _ (by omega)
          have hMod := hPow.trans ((dvd_mul_right _ _).trans hDiv)
          exact oneNineLongBounded ds.length j hLen hShort hResidue hj hMod
        exact hOne ds.length j hLong hResidue hj hDiv
      · have hk81 : 81 ∣ k := by
          have hp : 3 ^ 4 ∣ 3 ^ ds.length := pow_dvd_pow _ (by omega)
          exact hp.trans ((power_three_dvd_digit_prod ds hThree).trans hProd)
        have hCountTwo : 2 ≤ ds.count 9 := by omega
        have hremain : 131 ≤ ds.length ∨ 3 ≤ ds.count 9 := by
          by_cases hLong : 131 ≤ ds.length
          · exact Or.inl hLong
          right
          by_contra! hCountSmall
          have hTwo : ds.count 9 = 2 := by omega
          have hkDigits : Nat.ofDigits 10 ds = k := Nat.ofDigits_digits _ _
          exact TwoNines.ruledOutTwoNines ds hd hTwo hLen (lt_of_not_ge hLong) hOdd hSum
            (hkDigits.symm ▸ hCounter)
        exact hMany k hd hOdd hLen hCount3 hCountTwo hremain hSum (positional_dvd81 k hk81) hCounter
    · apply repeatedDigitNotDvd k 3 hPos (by decide) (by decide) _ hCounter
      intro d h
      exact (hd d h).resolve_right (fun he => h9 (he ▸ h))
  · apply repeatedDigitNotDvd k 9 hPos (by decide) (by decide) _ hCounter
    intro d h
    exact (hd d h).resolve_left (fun he => h3 (he ▸ h))

end OMA.R_oeis_a398768_R1_H2_R1_H2_R1_H1_R1
