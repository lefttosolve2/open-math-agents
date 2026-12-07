import OMAReductions.R_oeis_a060035_R1_H2_R1_H2_R1
import Mathlib.RingTheory.ZMod.UnitsCyclic

namespace A060035Ternary

open Finset

private theorem four_mod (m : ℕ) : 4^m % 3 = 1 := by
  rw [Nat.pow_mod]
  norm_num

private theorem odd_exponent (n : ℕ) (hn : Odd n) : 2 ∈ Nat.digits 3 (2^n) := by
  obtain ⟨m, hm⟩ := hn
  have hpow : 2^n = 4^m*2 := by rw [hm, pow_succ, pow_mul]; norm_num
  have hmod : 2^n % 3 = 2 := by rw [hpow, Nat.mul_mod, four_mod]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) (pow_ne_zero _ (by decide)), hmod]
  exact List.mem_cons_self

private def binaryDigits : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => (binaryDigits k).image (fun i => 3*i) ∪
      (binaryDigits k).image (fun i => 1+3*i)

private theorem zero_mem_binaryDigits (k : ℕ) : 0 ∈ binaryDigits k := by
  induction k with
  | zero => simp [binaryDigits]
  | succ k ih =>
      exact mem_union_left _ (mem_image.mpr ⟨0, ih, by decide⟩)

private theorem binary_card (k : ℕ) : (binaryDigits k).card ≤ 2^k := by
  induction k with
  | zero => simp [binaryDigits]
  | succ k ih =>
      rw [binaryDigits, pow_succ]
      have hzero : ((binaryDigits k).image (fun i => 3*i)).card ≤ 2^k :=
        card_image_le.trans ih
      have hone : ((binaryDigits k).image (fun i => 1+3*i)).card ≤ 2^k :=
        card_image_le.trans ih
      exact (card_union_le _ _).trans
        (by have h := add_le_add hzero hone
            exact h.trans (by omega))

private theorem binary_code (k : ℕ) (digits : List ℕ) (hk : digits.length ≤ k)
    (hd : ∀ d ∈ digits, d ≤ 1) : Nat.ofDigits 3 digits ∈ binaryDigits k := by
  induction k generalizing digits with
  | zero =>
      have h : digits = [] := List.length_eq_zero_iff.mp (by omega)
      simp [h, binaryDigits]
  | succ k ih =>
      cases digits with
      | nil => exact zero_mem_binaryDigits (k+1)
      | cons d tl =>
          have htl := ih tl (by simpa using hk) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
          have hbit := hd d List.mem_cons_self
          rw [binaryDigits, Nat.ofDigits_cons]
          rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
          · exact mem_union_left _ (mem_image.mpr ⟨_, htl, by omega⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨_, htl, rfl⟩)

private theorem suffix_code (k m : ℕ)
    (h : 2 ∉ (Nat.digits 3 (4^m)).take (k+1)) :
    4^m % 3^(k+1) ∈ (binaryDigits k).image (fun i => 1+3*i) := by
  have hdigits := Nat.digits_eq_cons_digits_div (by decide : 1 < 3)
    (pow_ne_zero m (by decide : (4 : ℕ) ≠ 0))
  rw [four_mod] at hdigits
  rw [hdigits, List.take_succ_cons] at h
  let tl := (Nat.digits 3 (4^m / 3)).take k
  have hbits : ∀ d ∈ tl, d ≤ 1 := by
    intro d hd
    have hlt : d < 3 := Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd)
    have hne : d ≠ 2 := by
      rintro rfl
      exact h (List.mem_cons_of_mem _ hd)
    omega
  have ht := binary_code k tl (List.length_take_le _ _) hbits
  rw [Nat.self_mod_pow_eq_ofDigits_take (k+1) (4^m) (by decide), hdigits,
    List.take_succ_cons, Nat.ofDigits_cons]
  exact mem_image.mpr ⟨_, ht, rfl⟩

private theorem power_order (k : ℕ) :
    orderOf (4 : ZMod (3^(k+1))) = 3^k := by
  have hs : (1 : ZMod (3^(k+1))) + ((3 : ℕ) : ZMod (3^(k+1))) = 4 := by
    norm_num
  rw [← hs]
  exact ZMod.orderOf_one_add_prime (p := 3) Nat.prime_three (by decide) k

private theorem suffix_injective (k B : ℕ) :
    Set.InjOn (fun i : ℕ => 4^(B+i) % 3^(k+1)) (range (3^k) : Set ℕ) := by
  intro i hi j hj he
  have hil : i < 3^k := mem_range.mp hi
  have hjl : j < 3^k := mem_range.mp hj
  have hz : (4 : ZMod (3^(k+1)))^(B+i) = (4 : ZMod (3^(k+1)))^(B+j) := by
    have hc := (ZMod.natCast_eq_natCast_iff' (4^(B+i)) (4^(B+j)) (3^(k+1))).mpr he
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc
  have horder := power_order k
  have hf : IsOfFinOrder (4 : ZMod (3^(k+1))) := by
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨3^k, by positivity, by rw [← horder, pow_orderOf_eq_one]⟩
  have h := hf.pow_eq_pow_iff_modEq.mp hz
  rw [horder] at h
  have h' := Nat.ModEq.add_left_cancel' B h
  change i % 3^k = j % 3^k at h'
  rwa [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] at h'

private theorem suffix_count (k B : ℕ) :
    ((range (3^k)).filter
      (fun i => 2 ∉ (Nat.digits 3 (4^(B+i))).take (k+1))).card ≤ 2^k := by
  let s := (range (3^k)).filter
    (fun i => 2 ∉ (Nat.digits 3 (4^(B+i))).take (k+1))
  let target := (binaryDigits k).image (fun i => 1+3*i)
  let f (i : ℕ) := 4^(B+i) % 3^(k+1)
  have hs : s.card ≤ target.card := card_le_card_of_injOn f
    (fun i hi => suffix_code k (B+i) (mem_filter.mp hi).2)
    (fun i hi j hj he => suffix_injective k B (mem_filter.mp hi).1 (mem_filter.mp hj).1 he)
  exact hs.trans (card_image_le.trans (binary_card k))

end A060035Ternary

theorem OMA.solution : OMA.R_oeis_a060035_R1_H2_R1_H2_R1.H1 :=
  ⟨A060035Ternary.odd_exponent, A060035Ternary.suffix_count⟩
