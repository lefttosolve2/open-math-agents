import OMAStatements.S_mo_476122

namespace OMA.P_mo_476122

open OMA.S_mo_476122

/-! ### Part 1: Universal weighted-blowup discrepancy bounds -/

private theorem vecMinNat_ge :
    ∀ (n : Nat) (w : Fin (n + 1) → Nat) (m : Nat),
      (∀ i : Fin (n + 1), m ≤ w i) → m ≤ vecMinNat n w
  | 0, w, m, h => h 0
  | n + 1, w, m, h => by
    dsimp [vecMinNat]
    have h0 : m ≤ w 0 := h 0
    have htail : m ≤ vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      vecMinNat_ge n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) m
        (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    omega

private theorem vecSumNat_ge_mul_min :
    ∀ (n : Nat) (w : Fin (n + 1) → Nat),
      (n + 1) * vecMinNat n w ≤ vecSumNat (n + 1) w
  | 0, w => by
    dsimp [vecMinNat, vecSumNat]
    omega
  | n + 1, w => by
    change (n + 1 + 1) * min (w 0) (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) ≤
      w 0 + vecSumNat (n + 1) (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have ih := vecSumNat_ge_mul_min n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hma : min (w 0) (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) ≤ w 0 :=
      Nat.min_le_left _ _
    have hmb : min (w 0) (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) ≤
        vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      Nat.min_le_right _ _
    have hmul : (n + 1) * min (w 0) (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) ≤
        (n + 1) * vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      Nat.mul_le_mul_left (n + 1) hmb
    have hstep : (n + 1 + 1) * min (w 0) (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
        min (w 0) (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) +
          (n + 1) * min (w 0) (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

private theorem vecMinNat_const_one :
    ∀ n : Nat, vecMinNat n (fun _ => 1) = 1
  | 0 => rfl
  | n + 1 => by
    dsimp [vecMinNat]
    rw [vecMinNat_const_one n]
    rfl

private theorem vecSumNat_const_one :
    ∀ n : Nat, vecSumNat n (fun _ => 1) = n
  | 0 => rfl
  | n + 1 => by
    dsimp [vecSumNat]
    rw [vecSumNat_const_one n]
    omega

private theorem weightedDiscrepancy_n2 (w0 : Nat) (w : Fin 3 → Nat)
    (hw0 : 1 ≤ w0) (hw : ∀ i : Fin 3, 1 ≤ w i) :
    0 ≤ weightedDiscrepancy 2 w0 w := by
  have hm : 1 ≤ vecMinNat 2 w := vecMinNat_ge 2 w 1 hw
  have hsum : (2 + 1) * vecMinNat 2 w ≤ vecSumNat (2 + 1) w := vecSumNat_ge_mul_min 2 w
  unfold weightedDiscrepancy hypersurfaceWeightMult
  omega

private theorem weightedDiscrepancy_ge_three (n : Nat) (hn : 3 ≤ n) (w0 : Nat)
    (w : Fin (n + 1) → Nat) (_hw0 : 1 ≤ w0) (hw : ∀ i : Fin (n + 1), 1 ≤ w i) :
    1 ≤ weightedDiscrepancy n w0 w := by
  have hm : 1 ≤ vecMinNat n w := vecMinNat_ge n w 1 hw
  have hsum : (n + 1) * vecMinNat n w ≤ vecSumNat (n + 1) w := vecSumNat_ge_mul_min n w
  have h4m : 4 * vecMinNat n w ≤ (n + 1) * vecMinNat n w :=
    Nat.mul_le_mul_right (vecMinNat n w) (by omega)
  unfold weightedDiscrepancy hypersurfaceWeightMult
  omega

private theorem weightedDiscrepancy_const_one (n : Nat) :
    weightedDiscrepancy n 2 (fun _ => 1) = (n : Int) - 2 := by
  unfold weightedDiscrepancy hypersurfaceWeightMult
  rw [vecMinNat_const_one n, vecSumNat_const_one (n + 1)]
  omega

/-! ### Part 2: Isolated singularity at 0 and point blowup strict transform -/

private theorem pow3_eq_zero {a : Int} (h : pow3 a = 0) : a = 0 := by
  unfold pow3 at h
  cases Int.mul_eq_zero.mp h with
  | inl h2 =>
    cases Int.mul_eq_zero.mp h2 with
    | inl ha => exact ha
    | inr ha => exact ha
  | inr ha => exact ha

private theorem vecSumInt_zero :
    ∀ (n : Nat) (v : Fin n → Int), (∀ i : Fin n, v i = 0) → vecSumInt n v = 0
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    dsimp [vecSumInt]
    rw [hv 0,
      vecSumInt_zero n (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hv ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    rfl

private theorem fEval_sing_iff (n : Nat) (x0 : Int) (x : Fin n → Int) :
    (fEval n x0 x = 0 ∧ df0 x0 = 0 ∧ ∀ i : Fin n, dfi x i = 0) ↔
    (x0 = 0 ∧ ∀ i : Fin n, x i = 0) := by
  constructor
  · rintro ⟨_, h0, hi⟩
    refine ⟨by unfold df0 at h0; omega, fun i => ?_⟩
    have h4 : 4 * pow3 (x i) = 0 := hi i
    have hp3 : pow3 (x i) = 0 := by omega
    exact pow3_eq_zero hp3
  · rintro ⟨hx0, hx⟩
    subst hx0
    refine ⟨?_, rfl, fun i => ?_⟩
    · unfold fEval
      rw [vecSumInt_zero n (fun i => pow4 (x i)) (fun i => by rw [hx i]; rfl)]
      rfl
    · unfold dfi
      rw [hx i]
      rfl

private theorem vecSumInt_mul_left :
    ∀ (m : Nat) (c : Int) (v : Fin m → Int),
      vecSumInt m (fun i => c * v i) = c * vecSumInt m v
  | 0, c, _ => (Int.mul_zero c).symm
  | m + 1, c, v => by
    dsimp [vecSumInt]
    rw [vecSumInt_mul_left m c (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.mul_add]

private theorem pow4_mul (a b : Int) :
    pow4 (a * b) = pow4 b * pow4 a := by
  unfold pow4
  calc
    a * b * (a * b) * (a * b) * (a * b)
        = (a * b) * (a * b) * ((a * b) * (a * b)) := by rw [Int.mul_assoc]
    _ = (b * b * (a * a)) * (b * b * (a * a)) := by
          have hab : (a * b) * (a * b) = b * b * (a * a) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b a b, Int.mul_comm b a, Int.mul_assoc a b b,
              ← Int.mul_assoc a a (b * b), Int.mul_comm (a * a) (b * b)]
          rw [hab]
    _ = b * b * b * b * (a * a * a * a) := by
          rw [Int.mul_assoc (b * b), ← Int.mul_assoc (a * a) (b * b) (a * a),
            Int.mul_comm (a * a) (b * b), Int.mul_assoc (b * b) (a * a) (a * a),
            ← Int.mul_assoc (b * b) (b * b) ((a * a) * (a * a)),
            ← Int.mul_assoc (b * b) b b, ← Int.mul_assoc (a * a) a a]

private theorem fEval_blowup (m : Nat) (y0 y1 : Int) (yRest : Fin m → Int) :
    fEval (m + 1) (y0 * y1) (blowupXRest y1 yRest) =
      y1 * y1 * gEval m y0 y1 yRest := by
  unfold fEval gEval blowupXRest
  dsimp [vecSumInt, consVec]
  have htail :
      vecSumInt m (fun i => pow4 (yRest i * y1)) =
        pow4 y1 * vecSumInt m (fun i => pow4 (yRest i)) := by
    have hfun : (fun i => pow4 (yRest i * y1)) = (fun i => pow4 y1 * pow4 (yRest i)) :=
      funext (fun i => pow4_mul (yRest i) y1)
    rw [hfun, vecSumInt_mul_left]
  rw [htail]
  have hy0 : (y0 * y1) * (y0 * y1) = (y1 * y1) * (y0 * y0) := by
    rw [Int.mul_assoc, ← Int.mul_assoc y1 y0 y1, Int.mul_comm y1 y0, Int.mul_assoc y0 y1 y1,
      ← Int.mul_assoc y0 y0 (y1 * y1), Int.mul_comm (y0 * y0) (y1 * y1)]
  have hp4 : pow4 y1 = (y1 * y1) * (y1 * y1) := by
    unfold pow4
    rw [Int.mul_assoc]
  rw [hy0, hp4]
  simp only [Int.mul_add, Int.mul_one, Int.mul_assoc]

private theorem gEval_codim1_sing (m : Nat) (yRest : Fin m → Int) :
    gEval m 0 0 yRest = 0 ∧
    dg0 0 = 0 ∧
    dg1 m 0 yRest = 0 ∧
    ∀ j : Fin m, dgRest 0 yRest j = 0 := by
  refine ⟨?_, rfl, ?_, fun j => ?_⟩
  · unfold gEval; simp only [Int.zero_mul, Int.add_zero]
  · unfold dg1; simp only [Int.mul_zero, Int.zero_mul]
  · unfold dgRest; simp only [Int.zero_mul, Int.mul_zero]

/-! ### Part 3: Explicit non-normality of `Bl_0(X_n)` in `ℤ[[y_0, y_1]]` -/

private theorem blowup_non_normal (c : Int) (q r : Series2) :
    Series2.y0 ≠
      Series2.add (Series2.mul Series2.y1 q) (Series2.mul (Series2.blowupEq c) r) := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  dsimp [Series2.y0, Series2.add, Series2.mul, sumFin, Series2.y1,
    Series2.blowupEq, Series2.const] at h10
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero] at h10
  omega

/-! ### Part 4: Explicit smooth normalization chart -/

private theorem gEval_norm (m : Nat) (t y1 : Int) (yRest : Fin m → Int) :
    gEval m (t * y1) y1 yRest = y1 * y1 * gNormEval m t yRest := by
  unfold gEval gNormEval
  have ht : (t * y1) * (t * y1) = (y1 * y1) * (t * t) := by
    rw [Int.mul_assoc, ← Int.mul_assoc y1 t y1, Int.mul_comm y1 t, Int.mul_assoc t y1 y1,
      ← Int.mul_assoc t t (y1 * y1), Int.mul_comm (t * t) (y1 * y1)]
  rw [ht]
  simp only [Int.mul_add, Int.add_assoc]

private theorem pullback_max_ideal (m : Nat) (t y1 : Int) (yRest : Fin m → Int) :
    (∃ a0 : Int, (t * y1) * y1 = a0 * y1) ∧
    ∀ i : Fin (m + 1), ∃ ai : Int, blowupXRest y1 yRest i = ai * y1 := by
  refine ⟨⟨t * y1, rfl⟩, fun i => ?_⟩
  unfold blowupXRest consVec
  refine Decidable.byCases (p := i.val = 0) (fun h0 => ?_) (fun h0 => ?_)
  · rw [dif_pos h0]
    exact ⟨1, (Int.one_mul y1).symm⟩
  · rw [dif_neg h0]
    exact ⟨yRest ⟨i.val - 1, by omega⟩, rfl⟩

private theorem gNormEval_smooth (m : Nat) (t : Int) (yRest : Fin m → Int) :
    ¬ (gNormEval m t yRest = 0 ∧ dgNormT t = 0 ∧ ∀ j : Fin m, dgNormRest yRest j = 0) := by
  rintro ⟨hg, ht, hj⟩
  have ht0 : t = 0 := by unfold dgNormT at ht; omega
  have hj0 : ∀ j : Fin m, yRest j = 0 := fun j => by
    have h4 : 4 * pow3 (yRest j) = 0 := hj j
    exact pow3_eq_zero (by omega)
  unfold gNormEval at hg
  rw [ht0, vecSumInt_zero m (fun j => pow4 (yRest j)) (fun j => by rw [hj0 j]; rfl)] at hg
  omega

end OMA.P_mo_476122

open OMA.S_mo_476122 OMA.P_mo_476122 in
theorem OMA.solution : type_of% @OMA.S_mo_476122.main :=
  ⟨weightedDiscrepancy_n2,
   by rw [weightedDiscrepancy_const_one 2]; rfl,
   weightedDiscrepancy_ge_three,
   weightedDiscrepancy_const_one,
   fEval_sing_iff,
   fEval_blowup,
   gEval_codim1_sing,
   blowup_non_normal,
   gEval_norm,
   pullback_max_ideal,
   gNormEval_smooth⟩
