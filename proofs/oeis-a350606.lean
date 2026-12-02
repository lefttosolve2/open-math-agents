import OMAStatements.S_oeis_a350606
import Mathlib.Analysis.SpecificLimits.Basic

namespace OMA.P_oeis_a350606

open OMA.S_oeis_a350606 Filter Finset

private def letter (b : Bool) : ℕ := if b then 3 else 2

/-- The slope and intercept of the word obtained by appending inner maps to the outer map 2x+1. -/
private def coeff : (n : ℕ) → (Fin n → Bool) → ℕ × ℕ
  | 0, _ => (2, 1)
  | n + 1, w =>
    let v := coeff n (fun j => w j.succ)
    (v.1 * letter (w 0), v.1 + v.2)

private def threes : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w => threes n (fun j => w j.succ) + if w 0 then 1 else 0

private theorem slope_pos (n : ℕ) (w : Fin n → Bool) : 0 < (coeff n w).1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    change 0 < (coeff n (fun j => w j.succ)).1 * letter (w 0)
    exact Nat.mul_pos (ih _) (by cases w 0 <;> decide)

private theorem slope_formula (n : ℕ) (w : Fin n → Bool) :
    (coeff n w).1 * 2 ^ threes n w = 2 ^ (n + 1) * 3 ^ threes n w := by
  induction n with
  | zero => norm_num [coeff, threes]
  | succ n ih =>
    let t := fun j : Fin n => w j.succ
    have h := ih t
    cases he : w 0 with
    | false =>
      change (coeff n t).1 * letter (w 0) *
        2 ^ (threes n t + if w 0 then 1 else 0) =
          2 ^ (n + 1 + 1) * 3 ^ (threes n t + if w 0 then 1 else 0)
      simp only [he, letter, Bool.false_eq_true, if_false, Nat.add_zero]
      rw [pow_succ' 2 (n + 1)]
      calc
        _ = 2 * ((coeff n t).1 * 2 ^ threes n t) := by ac_rfl
        _ = _ := by rw [h]; ac_rfl
    | true =>
      change (coeff n t).1 * letter (w 0) *
        2 ^ (threes n t + if w 0 then 1 else 0) =
          2 ^ (n + 1 + 1) * 3 ^ (threes n t + if w 0 then 1 else 0)
      simp only [he, letter, if_true]
      rw [pow_succ' 2 (n + 1), pow_succ' 2 (threes n t), pow_succ' 3 (threes n t)]
      calc
        _ = 6 * ((coeff n t).1 * 2 ^ threes n t) := by ring
        _ = _ := by rw [h]; ring

private noncomputable def ratio (n : ℕ) (w : Fin n → Bool) : ℝ :=
  ((coeff n w).2 : ℝ) / (coeff n w).1

private theorem ratio_succ (n : ℕ) (w : Fin (n + 1) → Bool) :
    ratio (n + 1) w = (1 + ratio n (fun j => w j.succ)) / (letter (w 0) : ℝ) := by
  have ha : ((coeff n (fun j => w j.succ)).1 : ℝ) ≠ 0 :=
    by exact_mod_cast (slope_pos n (fun j => w j.succ)).ne'
  have hb : (letter (w 0) : ℝ) ≠ 0 := by cases w 0 <;> norm_num [letter]
  simp only [ratio, coeff, Nat.cast_add, Nat.cast_mul]
  field_simp

private theorem ratio_range (n : ℕ) (w : Fin n → Bool) :
    (1 / 2 : ℝ) ≤ ratio n w ∧ ratio n w ≤ 1 := by
  induction n with
  | zero => norm_num [ratio, coeff]
  | succ n ih =>
    have h := ih (fun j => w j.succ)
    rw [ratio_succ]
    cases w 0 <;> simp only [letter, Bool.false_eq_true, if_false, if_true,
      Nat.cast_ofNat] <;> constructor <;> linarith [h.1, h.2]

/-- The two possible last contractions send the invariant interval to disjoint intervals. -/
private theorem ratio_injective (n : ℕ) : Function.Injective (ratio n) := by
  induction n with
  | zero =>
    intro u v _
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    intro u v he
    rw [ratio_succ, ratio_succ] at he
    have hu := ratio_range n (fun j => u j.succ)
    have hv := ratio_range n (fun j => v j.succ)
    have hzero : u 0 = v 0 := by
      cases eu : u 0 <;> cases ev : v 0 <;> try rfl
      all_goals
        simp only [eu, ev, letter, Bool.false_eq_true, if_false, if_true,
          Nat.cast_ofNat] at he
        linarith [hu.1, hu.2, hv.1, hv.2]
    have hs : (fun j : Fin n => u j.succ) = (fun j : Fin n => v j.succ) := by
      apply ih
      rw [hzero] at he
      cases ev : v 0 <;> simp only [ev, letter, Bool.false_eq_true, if_false, if_true,
        Nat.cast_ofNat] at he <;> linarith
    funext i
    exact Fin.cases hzero (fun j => congrFun hs j) i

/-- At a fixed word length, replacing at least one factor 2 by 3 multiplies the slope by at least 3/2. -/
private theorem slope_gap {n : ℕ} {u v : Fin n → Bool} (h : threes n u < threes n v) :
    3 * (coeff n u).1 ≤ 2 * (coeff n v).1 := by
  obtain ⟨d, hd⟩ : ∃ d, threes n v = threes n u + (d + 1) := by
    exact ⟨threes n v - threes n u - 1, by omega⟩
  have hu := slope_formula n u
  have hv := slope_formula n v
  rw [hd, pow_add 2 (threes n u) (d + 1), pow_add 3 (threes n u) (d + 1)] at hv
  have hs : (coeff n v).1 * 2 ^ (d + 1) = (coeff n u).1 * 3 ^ (d + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ threes n u by positivity)
    calc
      _ = (coeff n v).1 * (2 ^ threes n u * 2 ^ (d + 1)) := by ac_rfl
      _ = 2 ^ (n + 1) * (3 ^ threes n u * 3 ^ (d + 1)) := hv
      _ = ((coeff n u).1 * 3 ^ (d + 1)) * 2 ^ threes n u := by calc
        _ = (2 ^ (n + 1) * 3 ^ threes n u) * 3 ^ (d + 1) := by ac_rfl
        _ = _ := by rw [← hu]; ac_rfl
  have ple : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
  have hp : 0 < (2 : ℕ) ^ d := by positivity
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ d) _ hp
  calc
    (3 * (coeff n u).1) * 2 ^ d ≤ (3 * (coeff n u).1) * 3 ^ d :=
      Nat.mul_le_mul_left _ ple
    _ = (2 * (coeff n v).1) * 2 ^ d := by
      rw [pow_succ' 2 d, pow_succ' 3 d] at hs
      calc
        _ = (coeff n u).1 * (3 * 3 ^ d) := by ac_rfl
        _ = (coeff n v).1 * (2 * 2 ^ d) := hs.symm
        _ = _ := by ac_rfl

private def value (n : ℕ) (w : Fin n → Bool) : ℕ :=
  (coeff n w).1 + (coeff n w).2

private theorem value_bounds (n : ℕ) (w : Fin n → Bool) :
    3 * (coeff n w).1 ≤ 2 * value n w ∧ value n w ≤ 2 * (coeff n w).1 := by
  have ha : (0 : ℝ) < (coeff n w).1 := by exact_mod_cast slope_pos n w
  obtain ⟨hl, hr⟩ := ratio_range n w
  change (1 / 2 : ℝ) ≤ ((coeff n w).2 : ℝ) / (coeff n w).1 at hl
  change ((coeff n w).2 : ℝ) / (coeff n w).1 ≤ 1 at hr
  have h1 := (le_div_iff₀ ha).mp hl
  have h2 := (div_le_iff₀ ha).mp hr
  constructor
  · have hh : (3 : ℝ) * (coeff n w).1 ≤
      2 * ((coeff n w).1 + (coeff n w).2 : ℝ) := by linarith
    exact_mod_cast hh
  · have hh : ((coeff n w).1 + (coeff n w).2 : ℝ) ≤
      2 * (coeff n w).1 := by linarith
    exact_mod_cast hh

private theorem value_injective (n : ℕ) : Function.Injective (value n) := by
  intro u v hev
  have hnot (x y : Fin n → Bool) (e : value n x = value n y) :
      ¬ threes n x < threes n y := by
    intro h
    have h1 := (value_bounds n x).2
    have h2 := (value_bounds n y).1
    have hs := slope_gap h
    have hp := slope_pos n x
    omega
  have hc : threes n u = threes n v := by
    have h1 := hnot u v hev
    have h2 := hnot v u hev.symm
    omega
  have hass : (coeff n u).1 = (coeff n v).1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ threes n v by positivity)
    rw [← hc, slope_formula, hc, ← slope_formula]
  have hb : (coeff n u).2 = (coeff n v).2 := by
    unfold value at hev
    omega
  exact ratio_injective n (by simp only [ratio, hass, hb])

private theorem next_mem {k x : ℕ} (hx : x ∈ row k) (b : Bool) :
    letter b * x + 1 ∈ row (k + 1) := by
  cases b
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)

private theorem eval_mem (n : ℕ) (w : Fin n → Bool) (k x : ℕ) (hx : x ∈ row k) :
    (coeff n w).1 * x + (coeff n w).2 ∈ row (k + n + 1) := by
  induction n generalizing k x with
  | zero => exact next_mem hx false
  | succ n ih =>
    have h := ih (fun j => w j.succ) (k + 1) _ (next_mem hx (w 0))
    have idx : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    rw [idx] at h
    convert h using 1
    simp only [coeff]
    ring

private theorem card_lower (n : ℕ) : 2 ^ n ≤ a n := by
  let f : (Fin n → Bool) ↪ ℕ := ⟨value n, value_injective n⟩
  have hs : (univ.map f) ⊆ row (n + 1) := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
    simpa [f, value] using eval_mem n w 0 1 (by simp [row])
  have hc := Finset.card_le_card hs
  simpa [a] using hc

/-- An old value other than 1 has already been produced by one of the two affine maps. -/
private theorem row_cover (n : ℕ) :
    row (n + 1) = insert 1 (((row n).image (fun x => 2 * x + 1)) ∪
                             ((row n).image (fun x => 3 * x + 1))) := by
  have nesting (m : ℕ) : row m ⊆ row (m + 1) := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  induction n with
  | zero => decide
  | succ n ih =>
    ext x
    change x ∈ (((row (n + 1)).image id ∪
      (row (n + 1)).image (fun t => 2 * t + 1)) ∪
      (row (n + 1)).image (fun t => 3 * t + 1)) ↔ _
    simp only [Finset.image_id, Finset.mem_union, Finset.mem_insert, or_assoc]
    constructor
    · intro h
      rcases h with h | h | h
      · rw [ih] at h
        rcases Finset.mem_insert.mp h with h | h
        · exact Or.inl h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inr (Or.inl (Finset.image_subset_image (nesting n) h))
          · exact Or.inr (Or.inr (Finset.image_subset_image (nesting n) h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro h
      rcases h with rfl | h | h
      · exact Or.inl (by rw [ih]; exact Finset.mem_insert_self _ _)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

private theorem card_upper_step (n : ℕ) : a (n + 1) ≤ 2 * a n + 1 := by
  unfold a
  rw [row_cover (n + 1)]
  have h1 := Finset.card_insert_le 1
    (((row (n + 1)).image fun x => 2 * x + 1) ∪ ((row (n + 1)).image fun x => 3 * x + 1))
  have h2 := Finset.card_union_le
    ((row (n + 1)).image fun x => 2 * x + 1) ((row (n + 1)).image fun x => 3 * x + 1)
  have h3 := Finset.card_image_le (s := row (n + 1)) (f := fun x => 2 * x + 1)
  have h4 := Finset.card_image_le (s := row (n + 1)) (f := fun x => 3 * x + 1)
  omega

private noncomputable def normalized (n : ℕ) : ℝ := ((a n : ℝ) + 1) / (2 : ℝ) ^ n

private theorem normalized_decreasing : Antitone normalized := by
  apply antitone_nat_of_succ_le
  intro n
  have h : (a (n + 1) : ℝ) ≤ 2 * (a n : ℝ) + 1 := by exact_mod_cast card_upper_step n
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  unfold normalized
  rw [pow_succ, div_mul_eq_div_div_swap]
  apply (div_le_div_iff_of_pos_right hp).mpr
  linarith

private theorem normalized_lower (n : ℕ) : 1 ≤ normalized n := by
  have h : (2 : ℝ) ^ n ≤ (a n : ℝ) := by exact_mod_cast card_lower n
  unfold normalized
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem solution : type_of% @OMA.S_oeis_a350606.main := by
  have hb : BddBelow (Set.range normalized) := ⟨1, by rintro _ ⟨n, rfl⟩; exact normalized_lower n⟩
  let k := sInf (Set.range normalized)
  have hk : 1 ≤ k := le_csInf (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact normalized_lower n)
  have ht : Tendsto normalized atTop (nhds k) :=
    tendsto_atTop_ciInf normalized_decreasing hb
  have hsmall : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
    simp only [one_div, ← inv_pow]
    apply tendsto_pow_atTop_nhds_zero_of_lt_one <;> norm_num
  refine ⟨k, by linarith, ?_⟩
  have heq (n : ℕ) : (a n : ℝ) / (k * 2 ^ n) =
      (normalized n - (1 : ℝ) / 2 ^ n) / k := by
    unfold normalized
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hk' : k ≠ 0 := by linarith
    field_simp
    ring
  simp only [heq]
  have hlim := (ht.sub hsmall).div_const k
  have hk' : k ≠ 0 := by linarith
  simpa only [sub_zero, div_self hk'] using hlim

end OMA.P_oeis_a350606

theorem OMA.solution : type_of% @OMA.S_oeis_a350606.main := OMA.P_oeis_a350606.solution
