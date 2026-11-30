import OMAStatements.S_mo_145887
import Mathlib

/-!
# mo-145887: divisibility of the binary integer stopped at the first occurrence of a word

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/145887

Proof sketch.  Write `m = h + 1` (odd), and start the residue accumulator at an arbitrary
`a : Fin m`, so that a word `x` has residue `res a x = 2 ^ |x| * a + value x`.  For each length
`n` let `mA n r` (resp. `mF n r`) be the fair-coin mass of the words of length `n` that avoid the
pattern `w` at every prefix (resp. that end at the first occurrence of `w`) and have residue `r`.

* One step (`mass_A`): appending a digit to an avoiding word gives an avoiding word or a
  first-hit word, so `mA (n+1) r + mF (n+1) r = (mA n (r/2) + mA n ((r-1)/2)) / 2`.
* Border decomposition (`mass_B`, the Guibas--Odlyzko correlation identity): for an avoiding
  word `x`, the word `x ++ w` has its first hit at `x ++ w.take b` for exactly one border `b`,
  so `mA n t = ∑ b ∈ borders w, 2 ^ b * mF (n+b) (2 ^ b * t + value (w.take b))`.
* `core`: the total avoiding mass is nonincreasing, so the first-hit masses are summable; summing
  the two identities over `n` and eliminating the avoiding masses gives, for every start `a`,
  `∑ r, T a r * borderMatrix r j = [a = j]`, where `T a r = ∑' n, mF n r`.
* Hence `T * borderMatrix = 1`: the determinant is nonzero and `T 0 0` is the `(0,0)` entry of
  the inverse, i.e. the cofactor quotient `oddProbability`.
* The factor `2 ^ v` only sees the last `v` digits, which are digits of `w` when `v ≤ |w|`;
  when `v > |w|` the only terminal word with value divisible by `2 ^ v` is `w` itself, and only
  if `w` is all zeros.
-/

namespace OMA.P145887
open OMA.S_mo_145887
open Fin.CommRing Fin.NatCast
open Classical

lemma foldl_gen (y : List Bool) (a : ℕ) :
    y.foldl (fun a b => 2*a + if b then 1 else 0) a
      = 2^y.length * a + y.foldl (fun a b => 2*a + if b then 1 else 0) 0 := by
  induction y generalizing a with
  | nil => simp
  | cons c ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (2*a + _), ih (2*0 + _)]
    ring

lemma val_append (x y : List Bool) :
    binaryValue (x ++ y) = 2^y.length * binaryValue x + binaryValue y := by
  unfold binaryValue
  rw [List.foldl_append, foldl_gen]

lemma val_single (c : Bool) : binaryValue [c] = if c then 1 else 0 := by
  simp [binaryValue]

lemma val_nil : binaryValue [] = 0 := rfl

lemma val_cons (c : Bool) (ys : List Bool) :
    binaryValue (c :: ys) = 2^ys.length * (if c then 1 else 0) + binaryValue ys := by
  have := val_append [c] ys
  rw [val_single] at this
  simpa using this

lemma val_lt (x : List Bool) : binaryValue x < 2^x.length := by
  induction x with
  | nil => simp [val_nil]
  | cons c ys ih =>
    rw [val_cons, List.length_cons, pow_succ]
    split_ifs <;> omega

lemma val_zero (x : List Bool) (hx : binaryValue x = 0) : x = List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons c ys ih =>
    rw [val_cons] at hx
    have h1 : binaryValue ys = 0 := by omega
    have h2 : (2^ys.length * (if c then 1 else 0) : ℕ) = 0 := by omega
    have hc : c = false := by
      cases c
      · rfl
      · simp at h2
    rw [List.length_cons, List.replicate_succ, ← ih h1, hc]

lemma endsWith_iff (xs w : List Bool) : endsWith xs w = true ↔ w <:+ xs := by
  unfold endsWith
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨_, hd⟩
    refine ⟨xs.take (xs.length - w.length), ?_⟩
    have := List.take_append_drop (xs.length - w.length) xs
    rw [hd] at this
    exact this
  · rintro ⟨t, rfl⟩
    refine ⟨by simp, ?_⟩
    simp

def Av (w x : List Bool) : Prop := ∀ j ≤ x.length, ¬ w <:+ x.take j
def FH (w x : List Bool) : Prop := w <:+ x ∧ ∀ j < x.length, ¬ w <:+ x.take j

lemma firstHit_iff (w xs : List Bool) : firstHit w xs = true ↔ FH w xs := by
  unfold firstHit FH
  rw [Bool.and_eq_true, List.all_eq_true, endsWith_iff]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [List.mem_range]
  refine imp_congr Iff.rfl ?_
  rw [← endsWith_iff]
  cases endsWith (List.take j xs) w <;> simp

lemma Av_nil {w : List Bool} (hw : w ≠ []) : Av w [] := by
  intro j _ hs
  rw [List.take_nil, List.suffix_nil] at hs
  exact hw hs

lemma FH_len {w x : List Bool} (hx : FH w x) : w.length ≤ x.length := hx.1.length_le

lemma Av_not_FH {w x : List Bool} (h1 : Av w x) (h2 : FH w x) : False := by
  apply h1 x.length le_rfl
  rw [List.take_length]
  exact h2.1

lemma step_iff (w x : List Bool) (c : Bool) :
    (Av w (x ++ [c]) ∨ FH w (x ++ [c])) ↔ Av w x := by
  constructor
  · intro hor j hj hs
    have ht : (x ++ [c]).take j = x.take j := List.take_append_of_le_length hj
    rcases hor with h1 | h1
    · exact h1 j (by simp; omega) (ht ▸ hs)
    · exact h1.2 j (by simp; omega) (ht ▸ hs)
  · intro hA
    by_cases hs : w <:+ x ++ [c]
    · right
      refine ⟨hs, fun j hj hs' => ?_⟩
      have hj' : j ≤ x.length := by simp at hj; omega
      rw [List.take_append_of_le_length hj'] at hs'
      exact hA j hj' hs'
    · left
      intro j hj hs'
      by_cases hj' : j ≤ x.length
      · rw [List.take_append_of_le_length hj'] at hs'
        exact hA j hj' hs'
      · rw [List.take_of_length_le (by simp; omega)] at hs'
        exact hs hs'

def S (n : ℕ) : Finset (List Bool) := (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

lemma mem_S {n : ℕ} {x : List Bool} : x ∈ S n ↔ x.length = n := by
  unfold S
  constructor
  · intro hx
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hx
    simp
  · rintro rfl
    exact Finset.mem_image.2 ⟨x.get, Finset.mem_univ _, List.ofFn_get x⟩

lemma card_transfer (n : ℕ) (P : List Bool → Prop) :
    (Finset.univ.filter (fun f : Fin n → Bool => P (List.ofFn f))).card = ((S n).filter P).card := by
  unfold S
  rw [Finset.filter_image, Finset.card_image_of_injective _ List.ofFn_injective]

lemma S_zero : S 0 = {[]} := by
  ext x
  rw [mem_S, Finset.mem_singleton, List.length_eq_zero_iff]

lemma sum_S_succ (n : ℕ) (g : List Bool → ℝ) :
    ∑ y ∈ S (n+1), g y = ∑ x ∈ S n, (g (x ++ [false]) + g (x ++ [true])) := by
  have hS : S (n+1) = (S n).image (· ++ [false]) ∪ (S n).image (· ++ [true]) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_image, mem_S]
    constructor
    · intro hy
      rcases List.eq_nil_or_concat y with rfl | ⟨l, c, rfl⟩
      · simp at hy
      · have hl : l.length = n := by simpa using hy
        cases c
        · exact Or.inl ⟨l, hl, by simp⟩
        · exact Or.inr ⟨l, hl, by simp⟩
    · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp [hl]
  have hd : Disjoint ((S n).image (· ++ [false])) ((S n).image (· ++ [true])) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨l', -, h'⟩ := Finset.mem_image.1 h2
    have := List.append_inj' h' rfl
    simp at this
  rw [hS, Finset.sum_union hd, Finset.sum_add_distrib,
    Finset.sum_image (fun a _ b _ hab => List.append_cancel_right hab),
    Finset.sum_image (fun a _ b _ hab => List.append_cancel_right hab)]

variable {h : ℕ}

def res (a : Fin (h+1)) (x : List Bool) : Fin (h+1) := 2^x.length * a + (binaryValue x : ℕ)

lemma res_append (a : Fin (h+1)) (x y : List Bool) :
    res a (x ++ y) = 2^y.length * res a x + (binaryValue y : ℕ) := by
  unfold res
  rw [val_append, List.length_append]
  push_cast
  ring

noncomputable def mA (w : List Bool) (a : Fin (h+1)) (n : ℕ) (r : Fin (h+1)) : ℝ :=
  (∑ x ∈ S n, if Av w x ∧ res a x = r then (1:ℝ) else 0) / 2^n
noncomputable def mF (w : List Bool) (a : Fin (h+1)) (n : ℕ) (r : Fin (h+1)) : ℝ :=
  (∑ x ∈ S n, if FH w x ∧ res a x = r then (1:ℝ) else 0) / 2^n

lemma mA_nonneg (w : List Bool) (a : Fin (h+1)) (n : ℕ) (r : Fin (h+1)) : 0 ≤ mA w a n r := by
  unfold mA
  exact div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num) (by positivity)
lemma mF_nonneg (w : List Bool) (a : Fin (h+1)) (n : ℕ) (r : Fin (h+1)) : 0 ≤ mF w a n r := by
  unfold mF
  exact div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num) (by positivity)

lemma mA_zero {w : List Bool} (hw : w ≠ []) (a r : Fin (h+1)) :
    mA w a 0 r = if r = a then 1 else 0 := by
  unfold mA
  rw [S_zero, Finset.sum_singleton]
  have : res a [] = a := by simp [res, val_nil]
  rw [this]
  by_cases hr : r = a
  · rw [if_pos hr, if_pos ⟨Av_nil hw, hr.symm⟩]; simp
  · rw [if_neg hr, if_neg (fun hh => hr hh.2.symm)]; simp

lemma mF_small {w : List Bool} (a : Fin (h+1)) (k : ℕ) (hk : k < w.length) (r : Fin (h+1)) :
    mF w a k r = 0 := by
  unfold mF
  rw [Finset.sum_eq_zero, zero_div]
  intro x hx
  rw [if_neg]
  intro hh
  have := FH_len hh.1
  rw [mem_S.1 hx] at this
  omega

lemma res_snoc_iff {i2 : Fin (h+1)} (hi2 : 2 * i2 = 1) (a : Fin (h+1)) (x : List Bool) (c : Bool)
    (r : Fin (h+1)) :
    res a (x ++ [c]) = r ↔ res a x = i2 * (r - ((if c then 1 else 0 : ℕ) : Fin (h+1))) := by
  rw [res_append, val_single]
  simp only [List.length_singleton, pow_one]
  constructor
  · intro hEq
    linear_combination i2 * hEq - res a x * hi2
  · intro hρ
    linear_combination 2 * hρ + (r - ((if c then 1 else 0 : ℕ) : Fin (h+1))) * hi2

lemma point_A {i2 : Fin (h+1)} (hi2 : 2 * i2 = 1) (w : List Bool) (a : Fin (h+1)) (x : List Bool)
    (c : Bool) (r : Fin (h+1)) :
    (if Av w (x ++ [c]) ∧ res a (x ++ [c]) = r then (1:ℝ) else 0)
      + (if FH w (x ++ [c]) ∧ res a (x ++ [c]) = r then (1:ℝ) else 0)
      = if Av w x ∧ res a x = i2 * (r - ((if c then 1 else 0 : ℕ) : Fin (h+1))) then 1 else 0 := by
  have hres := res_snoc_iff hi2 a x c r
  by_cases hr : res a (x ++ [c]) = r
  · by_cases hA : Av w x
    · rcases (step_iff w x c).2 hA with h1 | h1
      · rw [if_pos ⟨h1, hr⟩, if_neg (fun hh => Av_not_FH h1 hh.1), if_pos ⟨hA, hres.1 hr⟩]; norm_num
      · rw [if_neg (fun hh => Av_not_FH hh.1 h1), if_pos ⟨h1, hr⟩, if_pos ⟨hA, hres.1 hr⟩]; norm_num
    · rw [if_neg (fun hh => hA ((step_iff w x c).1 (Or.inl hh.1))),
        if_neg (fun hh => hA ((step_iff w x c).1 (Or.inr hh.1))), if_neg (fun hh => hA hh.1)]
      norm_num
  · rw [if_neg (fun hh => hr hh.2), if_neg (fun hh => hr hh.2), if_neg (fun hh => hr (hres.2 hh.2))]
    norm_num

lemma mass_A {i2 : Fin (h+1)} (hi2 : 2 * i2 = 1) (w : List Bool) (a : Fin (h+1)) (n : ℕ)
    (r : Fin (h+1)) :
    mA w a (n+1) r + mF w a (n+1) r = (mA w a n (i2 * r) + mA w a n (i2 * (r - 1))) / 2 := by
  unfold mA mF
  rw [← add_div, ← Finset.sum_add_distrib, sum_S_succ, ← add_div, ← Finset.sum_add_distrib,
    div_div, ← pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [point_A hi2, point_A hi2]
  simp

/-! ### The border decomposition -/

lemma FH_append_Av {w x u : List Bool} (hu : u ≠ []) (hF : FH w (x ++ u)) : Av w x := by
  intro j hj hs
  have hl : 0 < u.length := List.length_pos_iff.2 hu
  refine hF.2 j (by rw [List.length_append]; omega) ?_
  rw [List.take_append_of_le_length hj]
  exact hs

lemma take_app (x w : List Bool) (b j : ℕ) (_hb : b ≤ w.length) (hj : j ≤ b) :
    (x ++ w.take b).take (x.length + j) = x ++ w.take j := by
  rw [List.take_append, List.take_of_length_le (by omega), List.take_take]
  congr 2
  omega

lemma FH_unique_lt {w x : List Bool} {b b' : ℕ} (hb' : b' ≤ w.length) (hlt : b < b')
    (h1 : FH w (x ++ w.take b)) (h2 : FH w (x ++ w.take b')) : False := by
  refine h2.2 (x.length + b) (by rw [List.length_append, List.length_take]; omega) ?_
  rw [take_app x w b' b hb' hlt.le]
  exact h1.1

lemma FH_unique {w x : List Bool} {b b' : ℕ} (hb : b ≤ w.length) (hb' : b' ≤ w.length)
    (h1 : FH w (x ++ w.take b)) (h2 : FH w (x ++ w.take b')) : b = b' := by
  rcases Nat.lt_trichotomy b b' with hlt | heq | hgt
  · exact (FH_unique_lt hb' hlt h1 h2).elim
  · exact heq
  · exact (FH_unique_lt hb hgt h2 h1).elim

lemma mem_borders {w : List Bool} {b : ℕ} :
    b ∈ borders w ↔ (1 ≤ b ∧ b ≤ w.length) ∧ w.take b = w.drop (w.length - b) := by
  unfold borders
  rw [Finset.mem_filter, Finset.mem_Icc]

lemma Av_exists {w x : List Bool} (hA : Av w x) : ∃ b ∈ borders w, FH w (x ++ w.take b) := by
  have hex : ∃ b, w <:+ x ++ w.take b := ⟨w.length, by rw [List.take_length]; exact List.suffix_append _ _⟩
  have hb0 : w <:+ x ++ w.take (Nat.find hex) := Nat.find_spec hex
  have hle : Nat.find hex ≤ w.length :=
    Nat.find_min' hex (by rw [List.take_length]; exact List.suffix_append _ _)
  have hmin : ∀ j < Nat.find hex, ¬ w <:+ x ++ w.take j := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = b0 at hb0 hle hmin
  have hpos : 1 ≤ b0 := by
    by_contra hc
    have h0 : b0 = 0 := by omega
    subst h0
    apply hA x.length le_rfl
    rw [List.take_length]
    simpa using hb0
  refine ⟨b0, mem_borders.2 ⟨⟨hpos, hle⟩, ?_⟩, hb0, ?_⟩
  · have hsuf : w.take b0 <:+ w :=
      List.suffix_of_suffix_length_le (List.suffix_append _ _) hb0 (by rw [List.length_take]; omega)
    obtain ⟨s, hs⟩ := hsuf
    have hl : s.length = w.length - b0 := by
      have := congrArg List.length hs
      rw [List.length_append, List.length_take] at this
      omega
    rw [← hl]
    conv_rhs => rw [← hs]
    rw [List.drop_left]
  · intro j hj hs
    rw [List.length_append, List.length_take] at hj
    by_cases hjx : j ≤ x.length
    · rw [List.take_append_of_le_length hjx] at hs
      exact hA j hjx hs
    · have hj2 : j = x.length + (j - x.length) := by omega
      rw [hj2, take_app x w b0 (j - x.length) hle (by omega)] at hs
      exact hmin (j - x.length) (by omega) hs

lemma point_B (w : List Bool) (a : Fin (h+1)) (x : List Bool) (t : Fin (h+1)) :
    (∑ b ∈ borders w, if FH w (x ++ w.take b) ∧ res a x = t then (1:ℝ) else 0)
      = if Av w x ∧ res a x = t then 1 else 0 := by
  by_cases hA : Av w x ∧ res a x = t
  · obtain ⟨b0, hb0, hF0⟩ := Av_exists hA.1
    rw [if_pos hA, Finset.sum_eq_single_of_mem b0 hb0, if_pos ⟨hF0, hA.2⟩]
    intro b hb hne
    rw [if_neg]
    intro hh
    exact hne (FH_unique (mem_borders.1 hb).1.2 (mem_borders.1 hb0).1.2 hh.1 hF0)
  · rw [if_neg hA]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro hh
    refine hA ⟨FH_append_Av ?_ hh.1, hh.2⟩
    intro hnil
    have hl := congrArg List.length hnil
    have hb' := (mem_borders.1 hb).1
    rw [List.length_take, List.length_nil] at hl
    omega

lemma FH_split {w y : List Bool} {n b : ℕ} (hb : b ∈ borders w) (hy : y.length = n + b)
    (hF : FH w y) : y = y.take n ++ w.take b := by
  obtain ⟨⟨hb1, hb2⟩, hbd⟩ := mem_borders.1 hb
  obtain ⟨s, rfl⟩ := hF.1
  rw [List.length_append] at hy
  conv_lhs => rw [← List.take_append_drop n (s ++ w)]
  congr 1
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show n - s.length = w.length - b by omega, ← hbd]

lemma sum_B {i2 : Fin (h+1)} (hi2 : 2 * i2 = 1) (w : List Bool) (a : Fin (h+1)) (n b : ℕ)
    (hb : b ∈ borders w) (t : Fin (h+1)) :
    (∑ y ∈ S (n+b), if FH w y ∧ res a y = 2^b * t + (binaryValue (w.take b) : ℕ) then (1:ℝ) else 0)
      = ∑ x ∈ S n, if FH w (x ++ w.take b) ∧ res a x = t then (1:ℝ) else 0 := by
  obtain ⟨⟨hb1, hb2⟩, hbd⟩ := mem_borders.1 hb
  have hlen : (w.take b).length = b := by rw [List.length_take]; omega
  have hsub : (S n).image (· ++ w.take b) ⊆ S (n+b) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [mem_S, List.length_append, hlen, mem_S.1 hx]
  rw [← Finset.sum_subset hsub, Finset.sum_image (fun x _ x' _ hxx => List.append_cancel_right hxx)]
  · apply Finset.sum_congr rfl
    intro x _
    have hb2' : (i2 ^ b) * (2:Fin (h+1)) ^ b = 1 := by rw [← mul_pow, mul_comm, hi2, one_pow]
    have hiff : res a (x ++ w.take b) = 2^b * t + (binaryValue (w.take b) : ℕ) ↔ res a x = t := by
      rw [res_append, hlen]
      constructor
      · intro hEq
        linear_combination (i2 ^ b) * hEq - (res a x - t) * hb2'
      · intro hEq
        rw [hEq]
    simp only [hiff]
  · intro y hy hny
    rw [if_neg]
    intro hh
    apply hny
    refine Finset.mem_image.2 ⟨y.take n, ?_, (FH_split hb (mem_S.1 hy) hh.1).symm⟩
    rw [mem_S, List.length_take, mem_S.1 hy]
    omega

lemma mass_B {i2 : Fin (h+1)} (hi2 : 2 * i2 = 1) (w : List Bool) (a : Fin (h+1)) (n : ℕ)
    (t : Fin (h+1)) :
    mA w a n t = ∑ b ∈ borders w, (2:ℝ)^b * mF w a (n+b) (2^b * t + (binaryValue (w.take b) : ℕ)) := by
  unfold mA mF
  have h1 : ∀ b ∈ borders w, (2:ℝ)^b * ((∑ y ∈ S (n+b),
      if FH w y ∧ res a y = 2^b * t + (binaryValue (w.take b) : ℕ) then (1:ℝ) else 0) / 2^(n+b))
      = (∑ x ∈ S n, if FH w (x ++ w.take b) ∧ res a x = t then (1:ℝ) else 0) / 2^n := by
    intro b hb
    rw [sum_B hi2 w a n b hb t, pow_add]
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [point_B]

/-! ### The analytic core -/

theorem core (i2 a0 : Fin (h+1)) (hi2 : 2 * i2 = 1) (A F : ℕ → Fin (h+1) → ℝ) (bs : Finset ℕ)
    (nxt : ℕ → Fin (h+1) → Fin (h+1))
    (hAnn : ∀ n r, 0 ≤ A n r) (hFnn : ∀ n r, 0 ≤ F n r)
    (hA : ∀ n r, A (n+1) r + F (n+1) r = (A n (i2 * r) + A n (i2 * (r - 1))) / 2)
    (hB : ∀ n t, A n t = ∑ b ∈ bs, (2:ℝ)^b * F (n+b) (nxt b t))
    (hA0 : ∀ r, A 0 r = if r = a0 then 1 else 0)
    (hF0 : ∀ b ∈ bs, ∀ k < b, ∀ r, F k r = 0) (hF00 : ∀ r, F 0 r = 0) :
    (∀ r, Summable fun n => F n r) ∧
    ∀ j, (∑' n, F n j) + (∑ b ∈ bs, (2:ℝ)^b * ∑' n, F n (nxt b j))
        - (∑ b ∈ bs, (2:ℝ)^b * ∑' n, F n (nxt b (i2 * j))) / 2
        - (∑ b ∈ bs, (2:ℝ)^b * ∑' n, F n (nxt b (i2 * (j - 1)))) / 2 = if j = a0 then 1 else 0 := by
  have inj1 : Function.Injective (fun r : Fin (h+1) => i2 * r) := by
    intro r r' hr
    simp only at hr
    linear_combination 2 * hr - (r - r') * hi2
  have inj2 : Function.Injective (fun r : Fin (h+1) => i2 * (r - 1)) := by
    intro r r' hr
    simp only at hr
    linear_combination 2 * hr - (r - r') * hi2
  have hS : ∀ n, ∑ r, (A (n+1) r + F (n+1) r) = ∑ r, A n r := by
    intro n
    rw [Finset.sum_congr rfl (fun r _ => hA n r), ← Finset.sum_div, Finset.sum_add_distrib]
    have e1 : ∑ r, A n (i2 * r) = ∑ r, A n r :=
      Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 inj1) _ _ (fun _ => rfl)
    have e2 : ∑ r, A n (i2 * (r - 1)) = ∑ r, A n r :=
      Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 inj2) _ _ (fun _ => rfl)
    rw [e1, e2]
    ring
  have hpart : ∀ N, ∑ k ∈ Finset.range N, ∑ r, F (k+1) r = ∑ r, A 0 r - ∑ r, A N r := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have := hS N
      rw [Finset.sum_add_distrib] at this
      linarith
  have hA0sum : ∑ r, A 0 r = 1 := by
    rw [Finset.sum_congr rfl (fun r _ => hA0 r)]
    simp
  have hsumF1 : ∀ r, Summable fun k => F (k+1) r := by
    intro r
    apply summable_of_sum_range_le (c := 1) (fun k => hFnn _ _)
    intro N
    calc ∑ k ∈ Finset.range N, F (k+1) r ≤ ∑ k ∈ Finset.range N, ∑ r, F (k+1) r :=
          Finset.sum_le_sum (fun k _ =>
            Finset.single_le_sum (f := fun r => F (k+1) r) (fun r _ => hFnn _ r) (Finset.mem_univ r))
      _ = ∑ r, A 0 r - ∑ r, A N r := hpart N
      _ ≤ 1 := by
          rw [hA0sum]
          linarith [Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => hAnn N r)]
  have hsumF : ∀ r, Summable fun k => F k r := fun r => (summable_nat_add_iff 1).1 (hsumF1 r)
  have hshift : ∀ b ∈ bs, ∀ r, ∑' n, F (n+b) r = ∑' n, F n r := by
    intro b hb r
    have := Summable.sum_add_tsum_nat_add b (hsumF r)
    rw [Finset.sum_eq_zero (fun k hk => hF0 b hb k (Finset.mem_range.1 hk) r), zero_add] at this
    exact this
  have hAeq : ∀ t, (fun n => A n t) = fun n => ∑ b ∈ bs, (2:ℝ)^b * F (n+b) (nxt b t) :=
    fun t => funext fun n => hB n t
  have hsumA : ∀ t, Summable fun n => A n t := by
    intro t
    rw [hAeq]
    exact summable_sum (fun b _ => ((summable_nat_add_iff b).2 (hsumF _)).mul_left _)
  have hN : ∀ t, ∑' n, A n t = ∑ b ∈ bs, (2:ℝ)^b * ∑' n, F n (nxt b t) := by
    intro t
    rw [hAeq, Summable.tsum_finsetSum
      (fun b _ => ((summable_nat_add_iff b).2 (hsumF _)).mul_left _)]
    apply Finset.sum_congr rfl
    intro b hb
    rw [tsum_mul_left, hshift b hb]
  have hmain : ∀ r, ∑' n, A n r + ∑' n, F n r
      = A 0 r + (∑' n, A n (i2 * r) + ∑' n, A n (i2 * (r - 1))) / 2 := by
    intro r
    have h1 : ∑' n, (A (n+1) r + F (n+1) r)
        = (∑' n, A n (i2 * r) + ∑' n, A n (i2 * (r - 1))) / 2 := by
      rw [tsum_congr (fun n => hA n r), tsum_div_const, Summable.tsum_add (hsumA _) (hsumA _)]
    rw [(hsumA r).tsum_eq_zero_add, (hsumF r).tsum_eq_zero_add, hF00 r, ← h1,
      Summable.tsum_add ((summable_nat_add_iff 1).2 (hsumA r)) (hsumF1 r)]
    ring
  refine ⟨hsumF, fun j => ?_⟩
  have := hmain j
  rw [hN, hN, hN, hA0] at this
  linarith

/-! ### The linear system -/

lemma half_spec (hodd : Odd (h+1)) : (2 : Fin (h+1)) * (((h+2)/2 : ℕ) : Fin (h+1)) = 1 := by
  obtain ⟨k, hk⟩ := hodd
  have : (h+2)/2 = k + 1 := by omega
  rw [this]
  have h2 : ((2 * (k+1) : ℕ) : Fin (h+1)) = ((h + 1 : ℕ) : Fin (h+1)) + 1 := by
    rw [show 2 * (k+1) = (h+1) + 1 by omega]; push_cast; ring
  rw [Fin.natCast_self] at h2
  push_cast at h2
  simpa using h2

lemma prevdef (w : List Bool) (b : ℕ) (r : Fin (h+1)) :
    previousResidue h w b r
      = (((h+2)/2 : ℕ) : Fin (h+1))^b * (r - (binaryValue (w.take b) : ℕ)) := by
  unfold previousResidue
  have e : ∀ k : ℕ, Fin.ofNat (h+1) k = (k : Fin (h+1)) := fun _ => rfl
  rw [e, e]
  push_cast
  rfl

lemma bm (w : List Bool) (r j : Fin (h+1)) :
    borderMatrix h w r j = (if r = j then 1 else 0) + ∑ b ∈ borders w,
      ((if j = previousResidue h w b r then (2:ℤ)^b else 0) -
      (if j = previousResidue h w b r + previousResidue h w b r then (2:ℤ)^(b-1) else 0) -
      (if j = previousResidue h w b r + previousResidue h w b r + 1 then (2:ℤ)^(b-1) else 0)) := by
  unfold borderMatrix
  simp only [two_mul]

lemma E1 {i2 : Fin (h+1)} (hi2 : 2 * i2 = 1) (b : ℕ) (j r v : Fin (h+1)) :
    j = i2^b * (r - v) ↔ r = 2^b * j + v := by
  have hb2 : (i2 ^ b) * (2:Fin (h+1)) ^ b = 1 := by rw [← mul_pow, mul_comm, hi2, one_pow]
  constructor
  · intro hj
    linear_combination (-(2:Fin (h+1))^b) * hj - (r - v) * hb2
  · intro hr
    linear_combination (-(i2^b)) * hr - j * hb2

lemma E2 {i2 : Fin (h+1)} (hi2 : 2 * i2 = 1) (j p c : Fin (h+1)) :
    j = p + p + c ↔ i2 * (j - c) = p := by
  constructor
  · intro hj
    linear_combination i2 * hj + p * hi2
  · intro hp
    linear_combination 2 * hp - (j - c) * hi2

lemma bm_real {i2 : Fin (h+1)} (hi2 : 2 * i2 = 1) (hi : i2 = (((h+2)/2 : ℕ) : Fin (h+1)))
    (w : List Bool) (r j : Fin (h+1)) :
    ((borderMatrix h w r j : ℤ) : ℝ) = (if r = j then 1 else 0) + ∑ b ∈ borders w,
      ((if r = 2^b * j + (binaryValue (w.take b) : ℕ) then (2:ℝ)^b else 0) -
      (if r = 2^b * (i2 * j) + (binaryValue (w.take b) : ℕ) then (2:ℝ)^b / 2 else 0) -
      (if r = 2^b * (i2 * (j - 1)) + (binaryValue (w.take b) : ℕ) then (2:ℝ)^b / 2 else 0)) := by
  rw [bm]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨⟨hb1, -⟩, -⟩ := mem_borders.1 hb
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [prevdef, ← hi]
  have e1 := E1 hi2 (c+1) j r (binaryValue (w.take (c+1)) : ℕ)
  have e2 : j = i2^(c+1) * (r - (binaryValue (w.take (c+1)) : ℕ))
      + i2^(c+1) * (r - (binaryValue (w.take (c+1)) : ℕ))
      ↔ r = 2^(c+1) * (i2 * j) + (binaryValue (w.take (c+1)) : ℕ) := by
    have := E2 hi2 j (i2^(c+1) * (r - (binaryValue (w.take (c+1)) : ℕ))) 0
    rw [add_zero, sub_zero] at this
    rw [this, ← E1 hi2]
  have e3 : j = i2^(c+1) * (r - (binaryValue (w.take (c+1)) : ℕ))
      + i2^(c+1) * (r - (binaryValue (w.take (c+1)) : ℕ)) + 1
      ↔ r = 2^(c+1) * (i2 * (j - 1)) + (binaryValue (w.take (c+1)) : ℕ) := by
    rw [E2 hi2, ← E1 hi2]
  have hp : (2:ℝ)^(c+1-1) = 2^(c+1) / 2 := by
    rw [Nat.add_sub_cancel, pow_succ]; simp
  simp only [e1, e2, e3, hp]

theorem system {w : List Bool} (hw : w ≠ []) (hodd : Odd (h+1)) (a0 : Fin (h+1)) :
    (∀ r, Summable fun n => mF w a0 n r) ∧
    ∀ j, ∑ r, (∑' n, mF w a0 n r) * ((borderMatrix h w r j : ℤ) : ℝ) = if a0 = j then 1 else 0 := by
  have hi2 := half_spec hodd
  obtain ⟨hs, hc⟩ := core (((h+2)/2 : ℕ) : Fin (h+1)) a0 hi2 (mA w a0) (mF w a0) (borders w)
    (fun b t => 2^b * t + (binaryValue (w.take b) : ℕ)) (mA_nonneg w a0) (mF_nonneg w a0)
    (mass_A hi2 w a0) (mass_B hi2 w a0) (mA_zero hw a0)
    (fun b hb k hk r => mF_small a0 k (lt_of_lt_of_le hk (mem_borders.1 hb).1.2) r)
    (fun r => mF_small a0 0 (List.length_pos_iff.2 hw) r)
  refine ⟨hs, fun j => ?_⟩
  have := hc j
  have key : ∀ r, (∑' n, mF w a0 n r) * ((borderMatrix h w r j : ℤ) : ℝ)
      = (∑' n, mF w a0 n r) * (if r = j then 1 else 0) + ∑ b ∈ borders w,
        ((∑' n, mF w a0 n r) * (if r = 2^b * j + (binaryValue (w.take b) : ℕ) then (2:ℝ)^b else 0) -
        (∑' n, mF w a0 n r) * (if r = 2^b * ((((h+2)/2 : ℕ) : Fin (h+1)) * j)
            + (binaryValue (w.take b) : ℕ) then (2:ℝ)^b / 2 else 0) -
        (∑' n, mF w a0 n r) * (if r = 2^b * ((((h+2)/2 : ℕ) : Fin (h+1)) * (j - 1))
            + (binaryValue (w.take b) : ℕ) then (2:ℝ)^b / 2 else 0)) := by
    intro r
    rw [bm_real hi2 rfl, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_sub, mul_sub]
  rw [Finset.sum_congr rfl (fun r _ => key r), Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have hcomm : (if a0 = j then (1:ℝ) else 0) = if j = a0 then 1 else 0 := by
    by_cases hh : a0 = j
    · subst hh; simp
    · rw [if_neg hh, if_neg (Ne.symm hh)]
  have e : ∀ (f : ℕ → ℝ), ∑ b ∈ borders w, f b * ((2:ℝ)^b / 2) = (∑ b ∈ borders w, (2:ℝ)^b * f b) / 2 := by
    intro f
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  have e' : ∀ (f : ℕ → ℝ), ∑ b ∈ borders w, f b * (2:ℝ)^b = ∑ b ∈ borders w, (2:ℝ)^b * f b :=
    fun f => Finset.sum_congr rfl (fun b _ => by ring)
  have e1 := e (fun b => ∑' n, mF w a0 n (2^b * ((((h+2)/2 : ℕ) : Fin (h+1)) * j)
            + (binaryValue (w.take b) : ℕ)))
  have e2 := e (fun b => ∑' n, mF w a0 n (2^b * ((((h+2)/2 : ℕ) : Fin (h+1)) * (j - 1))
            + (binaryValue (w.take b) : ℕ)))
  have e3 := e' (fun b => ∑' n, mF w a0 n (2^b * j + (binaryValue (w.take b) : ℕ)))
  beta_reduce at e1 e2 e3
  rw [hcomm]
  linarith

theorem solve_odd {w : List Bool} (hw : w ≠ []) (hodd : Odd (h+1)) :
    (borderMatrix h w).det ≠ 0 ∧
    HasSum (fun n => mF w (0 : Fin (h+1)) n 0) ((oddProbability h w : ℚ) : ℝ) := by
  let Tm : Matrix (Fin (h+1)) (Fin (h+1)) ℝ := fun a0 r => ∑' n, mF w a0 n r
  let Dr : Matrix (Fin (h+1)) (Fin (h+1)) ℝ := (borderMatrix h w).map (fun x : ℤ => (x:ℝ))
  have hmul : Tm * Dr = 1 := by
    ext a0 j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (system hw hodd a0).2 j
  have hdetR : Dr.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hmul
  have hcast : Dr.det = (((borderMatrix h w).det : ℤ) : ℝ) := (Int.cast_det _).symm
  have hdet : (borderMatrix h w).det ≠ 0 := fun h0 => hdetR (by rw [hcast, h0, Int.cast_zero])
  have hinv : Dr⁻¹ = Tm := Matrix.inv_eq_left_inv hmul
  have hsub : (Dr.submatrix Fin.succ Fin.succ).det
      = ((((borderMatrix h w).submatrix Fin.succ Fin.succ).det : ℤ) : ℝ) := by
    rw [Int.cast_det]; rfl
  have hT : Tm 0 0 = ((oddProbability h w : ℚ) : ℝ) := by
    rw [← hinv, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv',
      Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, hsub, hcast]
    unfold oddProbability
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    simp [div_eq_inv_mul]
  refine ⟨hdet, ?_⟩
  rw [← hT]
  exact ((system hw hodd 0).1 0).hasSum

/-! ### Back to the statement -/

lemma fhm_eq (w : List Bool) (k n : ℕ) :
    firstHitMass w k n = (∑ x ∈ S n, if FH w x ∧ k ∣ binaryValue x then (1:ℝ) else 0) / 2^n := by
  unfold firstHitMass
  rw [Finset.sum_boole]
  congr 1
  refine congrArg _ ?_
  convert card_transfer n (fun x => FH w x ∧ k ∣ binaryValue x) using 2 <;>
    (ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, firstHit_iff])

lemma FH_val {w x : List Bool} (hF : FH w x) :
    ∃ s, x = s ++ w ∧ binaryValue x = 2^w.length * binaryValue s + binaryValue w := by
  obtain ⟨s, rfl⟩ := hF.1
  exact ⟨s, rfl, val_append s w⟩

lemma res_zero_iff (x : List Bool) : res (0 : Fin (h+1)) x = 0 ↔ (h+1) ∣ binaryValue x := by
  unfold res
  rw [mul_zero, zero_add]
  exact Fin.natCast_eq_zero

lemma rep_comm (L : ℕ) : [false] ++ List.replicate L false = List.replicate L false ++ [false] :=
  calc [false] ++ List.replicate L false = List.replicate (L+1) false := rfl
    _ = List.replicate L false ++ [false] := List.replicate_succ'

lemma FH_self (w : List Bool) : FH w w := by
  refine ⟨List.suffix_refl _, fun j hj hs => ?_⟩
  have := hs.length_le
  rw [List.length_take] at this
  omega

lemma only_w {w x : List Bool} (hval : binaryValue w = 0) (hF : FH w x)
    (hd : 2^(w.length+1) ∣ binaryValue x) : x = w := by
  obtain ⟨s, rfl, hv⟩ := FH_val hF
  rcases List.eq_nil_or_concat s with rfl | ⟨s', c, rfl⟩
  · rfl
  · exfalso
    rw [hval, add_zero] at hv
    rw [hv, pow_succ] at hd
    have h2 : 2 ∣ binaryValue (s'.concat c) := (Nat.mul_dvd_mul_iff_left (by positivity)).1 hd
    rw [List.concat_eq_append, val_append, val_single] at h2
    have hc : c = false := by
      cases c
      · rfl
      · simp at h2
    subst hc
    have hw0 := val_zero w hval
    have hx : s'.concat false ++ w = (s' ++ w) ++ [false] := by
      rw [List.concat_eq_append, List.append_assoc, List.append_assoc, hw0, rep_comm]
    refine hF.2 (s' ++ w).length ?_ ?_
    · rw [hx]; simp
    · rw [hx, List.take_left]
      exact List.suffix_append _ _

lemma glue {w : List Bool} (hodd : Odd (h+1)) (v : ℕ)
    (hsum : HasSum (fun n => mF w (0 : Fin (h+1)) n 0) ((oddProbability h w : ℚ) : ℝ)) :
    HasSum (firstHitMass w (2^v*(h+1))) ((probabilityRule v h w : ℚ) : ℝ) := by
  have hcop : Nat.Coprime (2^v) (h+1) :=
    Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (fun hd => by obtain ⟨k, hk⟩ := hodd; omega))
  have hzero : (∀ x, FH w x → ¬ 2^v * (h+1) ∣ binaryValue x) →
      HasSum (firstHitMass w (2^v*(h+1))) 0 := by
    intro hno
    have : firstHitMass w (2^v*(h+1)) = fun _ => 0 := by
      funext n
      rw [fhm_eq, Finset.sum_eq_zero, zero_div]
      intro x _
      rw [if_neg]
      exact fun hh => hno x hh.1 hh.2
    rw [this]
    exact hasSum_zero
  unfold probabilityRule
  by_cases hv : v ≤ w.length
  · rw [if_pos hv]
    by_cases h2v : 2^v ∣ binaryValue w
    · rw [if_pos h2v]
      have : firstHitMass w (2^v*(h+1)) = fun n => mF w (0 : Fin (h+1)) n 0 := by
        funext n
        rw [fhm_eq]
        unfold mF
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        refine if_congr (and_congr_right fun hF => ?_) rfl rfl
        rw [res_zero_iff]
        obtain ⟨s, -, hval⟩ := FH_val hF
        constructor
        · exact fun hk => dvd_trans (dvd_mul_left _ _) hk
        · intro h1
          refine hcop.mul_dvd_of_dvd_of_dvd ?_ h1
          rw [hval]
          exact dvd_add (Dvd.dvd.mul_right (pow_dvd_pow 2 hv) _) h2v
      rw [this]
      exact hsum
    · rw [if_neg h2v]
      rw [Rat.cast_zero]
      apply hzero
      intro x hF hk
      obtain ⟨s, -, hval⟩ := FH_val hF
      have h1 : 2^v ∣ binaryValue x := dvd_trans (dvd_mul_right _ _) hk
      rw [hval] at h1
      exact h2v ((Nat.dvd_add_right (Dvd.dvd.mul_right (pow_dvd_pow 2 hv) _)).1 h1)
  · rw [if_neg hv]
    have hv' : w.length + 1 ≤ v := by omega
    by_cases hval : binaryValue w = 0
    · rw [if_pos hval]
      have : firstHitMass w (2^v*(h+1)) = fun n => if n = w.length then 1 / (2:ℝ)^w.length else 0 := by
        funext n
        rw [fhm_eq]
        have hiff : ∀ x, (FH w x ∧ 2^v*(h+1) ∣ binaryValue x) ↔ x = w := by
          intro x
          constructor
          · rintro ⟨hF, hk⟩
            exact only_w hval hF (dvd_trans (pow_dvd_pow 2 hv') (dvd_trans (dvd_mul_right _ _) hk))
          · rintro rfl
            exact ⟨FH_self _, by rw [hval]; exact dvd_zero _⟩
        simp only [hiff]
        rw [Finset.sum_ite_eq']
        simp only [mem_S]
        by_cases hn : n = w.length
        · subst hn; simp
        · rw [if_neg (Ne.symm hn), if_neg hn, zero_div]
      rw [this]
      push_cast
      exact hasSum_ite_eq _ _
    · rw [if_neg hval, Rat.cast_zero]
      apply hzero
      intro x hF hk
      obtain ⟨s, -, hvx⟩ := FH_val hF
      have h1 : 2^w.length ∣ binaryValue x :=
        dvd_trans (pow_dvd_pow 2 (by omega)) (dvd_trans (dvd_mul_right _ _) hk)
      rw [hvx] at h1
      have h2 : 2^w.length ∣ binaryValue w := (Nat.dvd_add_right (dvd_mul_right _ _)).1 h1
      exact hval (Nat.eq_zero_of_dvd_of_lt h2 (val_lt w))

end OMA.P145887

theorem OMA.solution : type_of% @OMA.S_mo_145887.main := by
  intro w v h hw hodd
  obtain ⟨hdet, hsum⟩ := OMA.P145887.solve_odd hw hodd
  exact ⟨hdet, OMA.P145887.glue hodd v hsum⟩
