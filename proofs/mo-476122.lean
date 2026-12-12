import OMAStatements.S_mo_476122
import Mathlib

/-!
Part 1: the sum of the weights is at least `(n + 1)` times their minimum and the
weighted multiplicity is at most `2 w0` and at most `4 min`; linear arithmetic
finishes.  Part 2: the partial derivatives force all coordinates to vanish, and
the blow-up identity follows from pulling the factor `y1^4` out of the sum.
Part 3: compare the coefficients of `y0` (index `(1, 0)`): the left side is `1`
and the right side is `0`.  Part 4: direct computations.
-/

open OMA.S_mo_476122 in
theorem OMA.solution : type_of% @OMA.S_mo_476122.main := by
  have Ssum : ∀ (n : Nat) (w : Fin n → Nat) (c : Nat), (∀ i, c ≤ w i) →
      n * c ≤ vecSumNat n w := by
    intro n
    induction n with
    | zero =>
      intro w c _
      rw [Nat.zero_mul]
      exact Nat.zero_le _
    | succ n ih =>
      intro w c h
      have h1 := ih (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) c (fun i => h _)
      have h0 := h ⟨0, Nat.zero_lt_succ n⟩
      have e2 : vecSumNat (n + 1) w = w ⟨0, Nat.zero_lt_succ n⟩ +
          vecSumNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
      have e : (n + 1) * c = n * c + c := by ring
      rw [e2, e]
      omega
  have Smin_le : ∀ (n : Nat) (w : Fin (n + 1) → Nat) (i : Fin (n + 1)),
      vecMinNat n w ≤ w i := by
    intro n
    induction n with
    | zero =>
      intro w i
      have e : vecMinNat 0 w = w ⟨0, Nat.zero_lt_succ 0⟩ := rfl
      rcases i with ⟨_ | j, hj⟩
      · rw [e]
      · exfalso
        omega
    | succ n ih =>
      intro w i
      have e : vecMinNat (n + 1) w = min (w ⟨0, Nat.zero_lt_succ (n + 1)⟩)
          (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := rfl
      rw [e]
      rcases i with ⟨_ | j, hj⟩
      · exact Nat.min_le_left _ _
      · exact le_trans (Nat.min_le_right _ _)
          (ih (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
  have Smin_ge : ∀ (n : Nat) (w : Fin (n + 1) → Nat) (c : Nat), (∀ i, c ≤ w i) →
      c ≤ vecMinNat n w := by
    intro n
    induction n with
    | zero =>
      intro w c h
      have e : vecMinNat 0 w = w ⟨0, Nat.zero_lt_succ 0⟩ := rfl
      rw [e]
      exact h _
    | succ n ih =>
      intro w c h
      have e : vecMinNat (n + 1) w = min (w ⟨0, Nat.zero_lt_succ (n + 1)⟩)
          (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := rfl
      rw [e]
      exact le_min (h _) (ih _ c (fun i => h _))
  have Sone : ∀ n : Nat, vecSumNat n (fun _ => 1) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show 1 + vecSumNat n (fun _ => 1) = n + 1
      rw [ih]
      omega
  have Mone : ∀ n : Nat, vecMinNat n (fun _ => 1) = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show min 1 (vecMinNat n (fun _ => 1)) = 1
      rw [ih, Nat.min_self]
  have disc_gen : ∀ (n w0 : Nat) (w : Fin (n + 1) → Nat), 1 ≤ w0 → (∀ i, 1 ≤ w i) → 2 ≤ n →
      (0 ≤ weightedDiscrepancy n w0 w ∧ (3 ≤ n → 1 ≤ weightedDiscrepancy n w0 w)) := by
    intro n w0 w h0 hw hn
    have hmn := Smin_ge n w 1 hw
    have hS := Ssum (n + 1) w (vecMinNat n w) (fun i => Smin_le n w i)
    have hm1 := Nat.min_le_left (2 * w0) (4 * vecMinNat n w)
    have hm2 := Nat.min_le_right (2 * w0) (4 * vecMinNat n w)
    have h3 : 3 * vecMinNat n w ≤ (n + 1) * vecMinNat n w :=
      Nat.mul_le_mul_right _ (by omega)
    unfold weightedDiscrepancy hypersurfaceWeightMult
    refine ⟨by omega, fun hn3 => ?_⟩
    have h4 : 4 * vecMinNat n w ≤ (n + 1) * vecMinNat n w :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have D : ∀ n : Nat, weightedDiscrepancy n 2 (fun _ => 1) = (n : Int) - 2 := by
    intro n
    unfold weightedDiscrepancy hypersurfaceWeightMult
    rw [Sone, Mone]
    have e : min (2 * 2) (4 * 1) = 4 := by decide
    rw [e]
    omega
  have Szero : ∀ (n : Nat) (v : Fin n → Int), (∀ i, v i = 0) → vecSumInt n v = 0 := by
    intro n
    induction n with
    | zero =>
      intro v _
      rfl
    | succ n ih =>
      intro v h
      have e : vecSumInt (n + 1) v = v ⟨0, Nat.zero_lt_succ n⟩ +
          vecSumInt n (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
      rw [e, h ⟨0, Nat.zero_lt_succ n⟩, ih _ (fun i => h _), add_zero]
  have Sscale : ∀ (n : Nat) (v : Fin n → Int) (c : Int),
      vecSumInt n (fun i => c * v i) = c * vecSumInt n v := by
    intro n
    induction n with
    | zero =>
      intro v c
      show (0 : Int) = c * 0
      rw [mul_zero]
    | succ n ih =>
      intro v c
      show c * v ⟨0, Nat.zero_lt_succ n⟩ +
          vecSumInt n (fun i => c * v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        c * (v ⟨0, Nat.zero_lt_succ n⟩ +
          vecSumInt n (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      rw [ih (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
      ring
  have cube : ∀ a : Int, 4 * pow3 a = 0 → a = 0 := by
    intro a h
    unfold pow3 at h
    have h1 : a * a * a = 0 := by omega
    rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3 <;> exact h3
    · exact h2
  refine ⟨fun w0 w h0 hw => (disc_gen 2 w0 w h0 hw (le_refl 2)).1, ?_,
    fun n hn w0 w h0 hw => (disc_gen n w0 w h0 hw (by omega)).2 hn, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [D 2]
    norm_num
  · intro n x0 x
    constructor
    · rintro ⟨_, h2, h3⟩
      refine ⟨?_, fun i => cube (x i) (h3 i)⟩
      unfold df0 at h2
      omega
    · rintro ⟨h0, hx⟩
      refine ⟨?_, ?_, ?_⟩
      · have e : fEval n x0 x = x0 * x0 + vecSumInt n (fun i => pow4 (x i)) := rfl
        have hs := Szero n (fun i => pow4 (x i)) (fun i => by
          show x i * x i * x i * x i = 0
          rw [hx i, mul_zero])
        rw [e, hs, h0, mul_zero, add_zero]
      · show 2 * x0 = 0
        rw [h0, mul_zero]
      · intro i
        show 4 * (x i * x i * x i) = 0
        rw [hx i, mul_zero, mul_zero]
  · intro m y0 y1 yRest
    have e : fEval (m + 1) (y0 * y1) (blowupXRest y1 yRest) =
        (y0 * y1) * (y0 * y1) +
          (pow4 (blowupXRest y1 yRest ⟨0, Nat.zero_lt_succ m⟩) +
            vecSumInt m (fun i =>
              pow4 (blowupXRest y1 yRest ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) := rfl
    have hx0 : pow4 (blowupXRest y1 yRest ⟨0, Nat.zero_lt_succ m⟩) = y1 * y1 * y1 * y1 := rfl
    have hrest : (fun i : Fin m =>
        pow4 (blowupXRest y1 yRest ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
        fun i => (y1 * y1 * y1 * y1) * pow4 (yRest i) := by
      funext i
      show pow4 (yRest i * y1) = (y1 * y1 * y1 * y1) * pow4 (yRest i)
      unfold pow4
      ring
    rw [e, hrest, Sscale, hx0]
    unfold gEval
    ring
  · intro m yRest
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold gEval
      ring
    · unfold dg0
      ring
    · unfold dg1
      ring
    · intro j
      unfold dgRest
      ring
  · intro c q r h
    have h10 := congrFun (congrFun h 1) 0
    simp [Series2.y0, Series2.y1, Series2.add, Series2.mul, Series2.blowupEq, Series2.const,
      sumFin] at h10
  · intro m t y1 yRest
    unfold gEval gNormEval
    ring
  · intro m t y1 yRest
    refine ⟨⟨t * y1, rfl⟩, fun i => ?_⟩
    have hi := i.isLt
    by_cases h : i.val = 0
    · exact ⟨1, by simp [blowupXRest, consVec, h]⟩
    · exact ⟨yRest ⟨i.val - 1, by omega⟩, by simp [blowupXRest, consVec, h]⟩
  · rintro m t yRest ⟨h1, h2, h3⟩
    have ht : t = 0 := by
      unfold dgNormT at h2
      omega
    have hs := Szero m (fun j => pow4 (yRest j)) (fun j => by
      show yRest j * yRest j * yRest j * yRest j = 0
      rw [cube _ (h3 j), mul_zero])
    unfold gNormEval at h1
    rw [hs, ht] at h1
    omega
