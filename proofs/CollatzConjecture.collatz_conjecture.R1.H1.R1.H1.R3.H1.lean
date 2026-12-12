import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R3
import Mathlib

-- Credit: @HrBDev
-- Count the small multipliers via visits to small states. The accumulated
-- additive errors are bounded by the reciprocal sum along the entire orbit.
open Finset
namespace MultiplierCount

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => odds k x + T^[k] x % 2

lemma cap (k x : ℕ) : odds k x ≤ k := by
  induction k with
  | zero => simp [odds]
  | succ k ih => rw [odds]; omega

lemma lift (k x a : ℕ) :
    T^[k] (x + 2^k*a) = T^[k] x + 3^(odds k x)*a ∧
    odds k (x + 2^k*a) = odds k x := by
  induction k generalizing a with
  | zero => simp [odds]
  | succ k ih =>
    rw [pow_succ, mul_assoc, odds, odds, Function.iterate_succ_apply',
      Function.iterate_succ_apply', (ih (2*a)).1, (ih (2*a)).2]
    have he : (T^[k] x + 3^odds k x * (2*a)) % 2 = T^[k] x % 2 := by
      rw [← mul_assoc, mul_right_comm]; omega
    rw [he, pow_add]
    refine ⟨?_, rfl⟩
    generalize T^[k] x = y at *
    rw [T, T, he]
    split <;> rename_i h
    · rw [h, pow_zero, mul_one]
      ring_nf
      omega
    · rw [show y % 2 = 1 by omega]
      ring_nf
      omega

def wt (a b k x : ℕ) := a ^ odds k x * b ^ (k - odds k x)

lemma wt_step (a b k x : ℕ) : wt a b (k+1) x =
    wt a b k x * (if T^[k] x % 2 = 0 then b else a) := by
  unfold wt
  rw [odds]
  split <;> rename_i h
  · have := cap k x
    rw [h, add_zero, show k+1-odds k x = k-odds k x+1 by omega, pow_succ, mul_assoc]
  · rw [show T^[k] x % 2 = 1 by omega, pow_succ, Nat.add_sub_add_right]
    ring

lemma moment (a b k : ℕ) :
    ∑ x ∈ range (2^k), wt a b k x = (a+b)^k := by
  induction k with
  | zero => simp [wt, odds]
  | succ k ih =>
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, pow_succ, ← ih, sum_mul]
    apply sum_congr rfl
    intro x _
    have h := lift k x 1
    simp only [mul_one] at h
    rw [wt_step, wt_step, add_comm (2^k) x, h.1, wt, wt, h.2]
    have ho : 3 ^ odds k x % 2 = 1 := by
      exact Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
    split_ifs <;> first | omega | ring

lemma height (k x : ℕ) :
    2^k * T^[k] x + 1 ≤ 3^odds k x * (x + 2^k) := by
  induction k with
  | zero => simp [odds]
  | succ k ih =>
    have hp : 1 ≤ 3 ^ odds k x := Nat.one_le_pow _ _ (by decide)
    rw [Function.iterate_succ_apply', odds, pow_succ]
    generalize T^[k] x = y at *
    rw [T]
    split <;> rename_i h
    · rw [h, add_zero]
      rw [mul_assoc, show 2 * (y / 2) = y by omega]
      exact ih.trans (by gcongr; omega)
    · rw [show y % 2 = 1 by omega, pow_succ, mul_assoc, show 2 * ((3*y+1)/2) = 3*y+1 by omega]
      have hex : 2^k ≤ 2^k * 3^odds k x := Nat.le_mul_of_pos_right _ hp
      linarith [show 0 ≤ 2^k * 3^odds k x by positivity]

lemma small (k x : ℕ) (hx : x < 2^k) : T^[k] x < 2 * 3^odds k x := by
  apply (mul_lt_mul_iff_right₀ (show 0 < 2^k by positivity)).mp
  calc
    _ < 3^odds k x * (x + 2^k) := height k x
    _ ≤ 3^odds k x * (2^k + 2^k) := by gcongr
    _ = _ := by ring

lemma tail_bound (a b k j : ℕ) (h : b ≤ a) :
    ((range (2^k)).filter (fun x => j ≤ odds k x)).card * (a^j * b^(k-j)) ≤ (a+b)^k := by
  rw [← moment]
  let S := (range (2^k)).filter (fun x => j ≤ odds k x)
  calc
    _ = ∑ _x ∈ S, a^j * b^(k-j) := by simp [S]
    _ ≤ ∑ x ∈ S, wt a b k x := by
      apply sum_le_sum
      intro x hx
      have le := (mem_filter.mp hx).2
      have c := cap k x
      unfold wt
      calc
        _ = a^j * b^(odds k x - j) * b^(k - odds k x) := by
          rw [mul_assoc, ← pow_add, show odds k x - j + (k - odds k x) = k-j by omega]
        _ ≤ a^j * a^(odds k x - j) * b^(k - odds k x) := by gcongr
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le le]
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

lemma visits (x N m : ℕ) (hinj : Function.Injective (fun i : ℕ => T^[i] x)) :
    ((range N).filter (fun i => T^[i] x < 32^m)).card ≤ 3 * 29^m := by
  let I := (range N).filter (fun i => T^[i] x < 32^m)
  let P := fun i : ℕ => 3*m ≤ odds (5*m) (T^[i] x)
  let A := (range (2^(5*m))).filter (fun y => 3*m ≤ odds (5*m) y)
  have tail : A.card ≤ 29^m := by
    have h := tail_bound 3 2 (5*m) (3*m) (by decide)
    change A.card * _ ≤ _ at h
    rw [show 5*m-3*m = 2*m by omega, pow_mul, pow_mul, ← mul_pow, pow_mul] at h
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < ((3:ℕ)^3 * 2^2)^m)).mp
    rw [← mul_pow]
    exact h.trans (Nat.pow_le_pow_left (by decide) m)
  have high : (I.filter P).card ≤ A.card := by
    apply card_le_card_of_injOn (fun i => T^[i] x) _ hinj.injOn
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [pow_mul]; exact (mem_filter.mp hi).2), hp⟩
  have low : (I.filter (fun i => ¬ P i)).card ≤ (range (2*29^m)).card := by
    apply card_le_card_of_injOn (fun i => T^[5*m+i] x)
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      have h := small (5*m) (T^[i] x) (by rw [pow_mul]; exact (mem_filter.mp hi).2)
      change T^[5*m+i] x ∈ range (2*29^m)
      rw [Function.iterate_add_apply, mem_range]
      apply h.trans_le
      apply Nat.mul_le_mul_left
      have hle : odds (5*m) (T^[i] x) ≤ 3*m := Nat.le_of_lt (Nat.lt_of_not_ge hp)
      exact (Nat.pow_le_pow_right (by decide : 0 < 3) hle).trans
        (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
    · intro i _ j _ he
      exact Nat.add_left_cancel (hinj he)
  rw [card_range] at low
  have h := card_filter_add_card_filter_not (s := I) P
  change I.card ≤ _
  omega

lemma reciprocal (x N m : ℕ) (hinj : Function.Injective (fun i : ℕ => T^[i] x))
    (hmin : ∀ i < N, 32^m ≤ T^[i] x) :
    ∑ i ∈ range N, 1 / (T^[i] x : ℝ) ≤ 928 * (29/32 : ℝ)^m := by
  let I := fun j : ℕ => (range N).filter (fun i => T^[i] x < 32^j)
  let f := fun i : ℕ => 1 / (T^[i] x : ℝ)
  have aux (j : ℕ) (hj : m ≤ j) :
      ∑ i ∈ I j, f i + 928 * (29/32 : ℝ)^j ≤ 928 * (29/32 : ℝ)^m := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hem : I m = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,lt⟩ := mem_filter.mp hi
        exact lt.not_ge (hmin i (mem_range.mp hi))
      simp [hem]
    | succ j _ ih =>
      have sub : I j ⊆ I (j+1) := fun i hi => by
        obtain ⟨hi,lt⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi, lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
      have shell : ∑ i ∈ I (j+1) \ I j, f i ≤ 87 * (29/32 : ℝ)^j := by
        calc
          _ ≤ ∑ _i ∈ I (j+1) \ I j, 1 / (32:ℝ)^j := by
            apply sum_le_sum
            intro i hi
            obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
            have le : 32^j ≤ T^[i] x := le_of_not_gt fun h =>
              hn (mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩)
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)
          _ = ((I (j+1) \ I j).card : ℝ) * (1 / 32^j) := by simp
          _ ≤ (3 * (29:ℝ)^(j+1)) * (1 / 32^j) := by
            gcongr
            exact_mod_cast (card_le_card sdiff_subset).trans (visits x N (j+1) hinj)
          _ = _ := by rw [div_pow, pow_succ]; ring
      rw [← sum_sdiff sub, pow_succ]
      linarith
  let z := (range N).sup (fun i => T^[i] x)
  let j := Nat.log 32 z + 1
  have hj : z < 32^j := Nat.lt_pow_succ_log_self (by decide) z
  have he : I (m+j) = range N := by
    apply filter_true_of_mem
    intro i hi
    exact (le_sup (f := fun i => T^[i] x) hi).trans_lt
      (hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have h := aux (m+j) (by omega)
  rw [he] at h
  exact (le_add_of_nonneg_right (by positivity)).trans h
noncomputable def invSlope (x k : ℕ) : ℝ := 2^k / 3^odds k x

lemma posIter (x k : ℕ) (hx : 0 < x) : 0 < T^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', T]
    split <;> omega

lemma slopeStep (x k : ℕ) :
    invSlope x (k+1) * T^[k+1] x =
      invSlope x k * T^[k] x + invSlope x k * ((T^[k] x % 2 : ℕ) : ℝ) / 3 := by
  unfold invSlope
  rw [odds, Function.iterate_succ_apply', pow_succ]
  generalize T^[k] x = y
  rw [T]
  split <;> rename_i h
  · rw [h, add_zero, Nat.cast_zero]
    have e : 2 * ((y / 2 : ℕ) : ℝ) = y := by exact_mod_cast (show 2*(y/2) = y by omega)
    field_simp
    nlinarith
  · rw [show y % 2 = 1 by omega, Nat.cast_one, pow_succ]
    have e : 2 * (((3*y+1)/2 : ℕ) : ℝ) = 3*y+1 := by
      exact_mod_cast (show 2*((3*y+1)/2) = 3*y+1 by omega)
    field_simp
    nlinarith

lemma slopeBounds (x k : ℕ) (hx : 0 < x) :
    x ≤ invSlope x k * T^[k] x ∧
    invSlope x k * T^[k] x ≤
      x * Real.exp ((∑ i ∈ range k, 1 / (T^[i] x : ℝ)) / 3) := by
  induction k with
  | zero => simp [invSlope, odds]
  | succ k ih =>
    rw [slopeStep, sum_range_succ, add_div, Real.exp_add, ← mul_assoc]
    have hy : 0 < (T^[k] x : ℝ) := by exact_mod_cast posIter x k hx
    have hw : 0 < invSlope x k := by unfold invSlope; positivity
    have hp : ((T^[k] x % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (show T^[k] x % 2 ≤ 1 by omega)
    refine ⟨ih.1.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right ih.2 (Real.exp_pos _).le)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_pos hw hy).le)
    field_simp
    nlinarith

lemma countOdds (x k : ℕ) :
    ((range k).filter (fun i => T^[i] x % 2 = 1)).card = odds k x := by
  induction k with
  | zero => simp [odds]
  | succ k ih =>
    rw [odds, range_add_one, filter_insert]
    split <;> rename_i h
    · rw [card_insert_of_notMem (by simp), ih, h]
    · rw [ih, show T^[k] x % 2 = 0 by omega, add_zero]

end MultiplierCount

open MultiplierCount

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R3.H1 := by
  intro x hx hinj
  change Function.Injective (fun i : ℕ => T^[i] x) at hinj
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt ((x : ℝ) * Real.exp (928 / 3))
    (show (1 : ℝ) < 32 by norm_num)
  refine ⟨3 * 29^d, ?_⟩
  intro m N
  change ((range N).filter (fun k =>
    3^((range k).filter (fun i => T^[i] x % 2 = 1)).card < 32^m * 2^k)).card ≤ _
  rw [mul_assoc, ← pow_add]
  apply le_trans _ (visits x N (d+m) hinj)
  apply card_le_card
  intro k hk
  obtain ⟨hk, hm⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk, ?_⟩
  rw [countOdds] at hm
  have hs := reciprocal x k 0 hinj (fun i _ => by rw [pow_zero]; exact posIter x i hx)
  rw [pow_zero, mul_one] at hs
  have hu : invSlope x k * T^[k] x < (32:ℝ)^d := by
    apply lt_of_le_of_lt _ hd
    apply (slopeBounds x k hx).2.trans
    gcongr
  have hl : 1 < (32:ℝ)^m * invSlope x k := by
    unfold invSlope
    rw [← mul_div_assoc, one_lt_div (by positivity)]
    exact_mod_cast hm
  have hy : 0 < (T^[k] x : ℝ) := by exact_mod_cast posIter x k hx
  suffices (T^[k] x : ℝ) < 32^(d+m) by exact_mod_cast this
  calc
    _ = 1 * (T^[k] x : ℝ) := by rw [one_mul]
    _ < 32^m * invSlope x k * (T^[k] x : ℝ) := mul_lt_mul_of_pos_right hl hy
    _ = (invSlope x k * T^[k] x) * 32^m := by ring
    _ < 32^d * 32^m := mul_lt_mul_of_pos_right hu (by positivity)
    _ = _ := (pow_add _ _ _).symm
