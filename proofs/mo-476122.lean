import OMAStatements.S_mo_476122
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_476122.Pf

open OMA.S_mo_476122

lemma vecMin_pos : ∀ (n : Nat) (w : Fin (n + 1) → Nat), (∀ i, 1 ≤ w i) → 1 ≤ vecMinNat n w
  | 0, w, h => by simp only [vecMinNat]; exact h _
  | n + 1, w, h => by
      simp only [vecMinNat]
      exact le_min (h _) (vecMin_pos n _ (fun i => h _))

lemma vecSum_ge : ∀ (n : Nat) (w : Fin (n + 1) → Nat),
    (n + 1) * vecMinNat n w ≤ vecSumNat (n + 1) w
  | 0, w => by simp [vecMinNat, vecSumNat]
  | n + 1, w => by
      have ih := vecSum_ge n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [vecMinNat, vecSumNat]
      have h1 := min_le_left (w ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      have h2 := min_le_right (w ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      have h3 := Nat.mul_le_mul_left (n + 1) h2
      nlinarith

lemma vecSumNat_one : ∀ n : Nat, vecSumNat n (fun _ => 1) = n
  | 0 => rfl
  | n + 1 => by rw [vecSumNat, vecSumNat_one n]; omega

lemma vecMinNat_one : ∀ n : Nat, vecMinNat n (fun _ => 1) = 1
  | 0 => rfl
  | n + 1 => by rw [vecMinNat, vecMinNat_one n]; rfl

lemma vecSumInt_zero : ∀ (n : Nat) (v : Fin n → Int), (∀ i, v i = 0) → vecSumInt n v = 0
  | 0, _, _ => rfl
  | n + 1, v, h => by rw [vecSumInt, h, vecSumInt_zero n _ (fun i => h _)]; rfl

lemma vecSumInt_nonneg : ∀ (n : Nat) (v : Fin n → Int), (∀ i, 0 ≤ v i) → 0 ≤ vecSumInt n v
  | 0, _, _ => le_refl _
  | n + 1, v, h => by
      rw [vecSumInt]
      exact add_nonneg (h _) (vecSumInt_nonneg n _ (fun i => h _))

lemma vecSumInt_mul : ∀ (n : Nat) (c : Int) (v : Fin n → Int),
    vecSumInt n (fun i => c * v i) = c * vecSumInt n v
  | 0, _, _ => by simp [vecSumInt]
  | n + 1, c, v => by
      rw [vecSumInt, vecSumInt, vecSumInt_mul n c]; ring

lemma pow3_eq_zero {a : Int} (h : 4 * pow3 a = 0) : a = 0 := by
  unfold pow3 at h
  have : a ^ 3 = 0 := by nlinarith
  exact pow_eq_zero_iff (by norm_num) |>.mp this

lemma disc (n : Nat) (w0 : Nat) (w : Fin (n + 1) → Nat) :
    weightedDiscrepancy n w0 w =
      (w0 + vecSumNat (n + 1) w : Int) - 1 - (min (2 * w0) (4 * vecMinNat n w) : Nat) := rfl

theorem part1a (w0 : Nat) (w : Fin 3 → Nat) (h0 : 1 ≤ w0) (hw : ∀ i : Fin 3, 1 ≤ w i) :
    0 ≤ weightedDiscrepancy 2 w0 w := by
  rw [disc]
  have hm := vecMin_pos 2 w hw
  have hs : 3 * vecMinNat 2 w ≤ vecSumNat 3 w := vecSum_ge 2 w
  rcases le_total (2 * w0) (4 * vecMinNat 2 w) with h | h
  · rw [min_eq_left h]; push_cast; omega
  · rw [min_eq_right h]; push_cast; omega

theorem part1c (n : Nat) (hn : 3 ≤ n) (w0 : Nat) (w : Fin (n + 1) → Nat) (h0 : 1 ≤ w0)
    (hw : ∀ i : Fin (n + 1), 1 ≤ w i) : 1 ≤ weightedDiscrepancy n w0 w := by
  rw [disc]
  have hm := vecMin_pos n w hw
  have hs := vecSum_ge n w
  have h4 : 4 * vecMinNat n w ≤ (n + 1) * vecMinNat n w := Nat.mul_le_mul_right _ (by omega)
  rcases le_total (2 * w0) (4 * vecMinNat n w) with h | h
  · rw [min_eq_left h]; push_cast; omega
  · rw [min_eq_right h]; push_cast; omega

theorem part1d (n : Nat) : weightedDiscrepancy n 2 (fun _ => 1) = (n : Int) - 2 := by
  rw [disc, vecSumNat_one, vecMinNat_one]; push_cast; simp; ring

theorem part2a (n : Nat) (x0 : Int) (x : Fin n → Int) :
    (fEval n x0 x = 0 ∧ df0 x0 = 0 ∧ ∀ i : Fin n, dfi x i = 0) ↔
      (x0 = 0 ∧ ∀ i : Fin n, x i = 0) := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine ⟨by unfold df0 at h0; omega, fun i => pow3_eq_zero (hi i)⟩
  · rintro ⟨h0, hi⟩
    refine ⟨?_, by simp [df0, h0], fun i => by simp [dfi, pow3, hi i]⟩
    unfold fEval
    rw [vecSumInt_zero n _ (fun i => by simp [pow4, hi i]), h0]; rfl

theorem part2b (m : Nat) (y0 y1 : Int) (yRest : Fin m → Int) :
    fEval (m + 1) (y0 * y1) (blowupXRest y1 yRest) = y1 * y1 * gEval m y0 y1 yRest := by
  unfold fEval gEval
  rw [vecSumInt]
  have : (fun i : Fin m => pow4 (blowupXRest y1 yRest ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      = fun i => (y1 * y1 * y1 * y1) * pow4 (yRest i) := by
    funext i
    simp only [blowupXRest, consVec, pow4]
    simp only [Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
    ring
  rw [this, vecSumInt_mul]
  simp only [blowupXRest, consVec, pow4, dite_true]
  ring

def zs : Series2 := fun _ _ => 0

theorem part3 (c : Int) (q r : Series2) :
    Series2.y0 ≠
      Series2.add (Series2.mul Series2.y1 q) (Series2.mul (Series2.blowupEq c) r) := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [Series2.add, Series2.mul, Series2.y0, Series2.y1, Series2.blowupEq,
    Series2.const, sumFin] at this

theorem part4c (m : Nat) (t : Int) (yRest : Fin m → Int) :
    ¬ (gNormEval m t yRest = 0 ∧ dgNormT t = 0 ∧ ∀ j : Fin m, dgNormRest yRest j = 0) := by
  rintro ⟨h, -, -⟩
  unfold gNormEval at h
  have := vecSumInt_nonneg m (fun j => pow4 (yRest j))
    (fun j => by unfold pow4; nlinarith [mul_self_nonneg (yRest j * yRest j)])
  nlinarith [mul_self_nonneg t]

end OMA.S_mo_476122.Pf

open OMA.S_mo_476122 OMA.S_mo_476122.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_476122.main := by
  refine ⟨part1a, by rfl, part1c, part1d, part2a, part2b, ?_, part3, ?_, ?_, part4c⟩
  · intro m yRest
    refine ⟨by simp [gEval], by simp [dg0], by simp [dg1], fun j => by simp [dgRest]⟩
  · intro m t y1 yRest
    simp only [gEval, gNormEval]; ring
  · intro m t y1 yRest
    refine ⟨⟨t * y1, rfl⟩, fun i => ?_⟩
    by_cases hi : i.val = 0
    · exact ⟨1, by simp [blowupXRest, consVec, hi]⟩
    · exact ⟨yRest ⟨i.val - 1, by omega⟩, by simp [blowupXRest, consVec, hi]⟩
