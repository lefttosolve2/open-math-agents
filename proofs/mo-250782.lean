import OMAStatements.S_mo_250782

/-!
# Proof of Segre Classes of Reducible Projective Varieties (mo-250782)

Constructive, zero-`Classical.choice` proof of `OMA.S_mo_250782.main` using only
`import OMAStatements.S_mo_250782`.
-/

namespace OMA.P_mo_250782

open OMA.S_mo_250782

-- ============================================================================
-- Section 1: Finite Integer Sum Combinators (finSumInt)
-- ============================================================================

private theorem foldl_add_shift {α : Type} (l : List α) (g : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + g x) a = a + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (a + g x), ih (0 + g x), Int.zero_add, Int.add_assoc]

private theorem finSumInt_zero (f : Fin 0 → Int) : finSumInt f = 0 := rfl

private theorem finSumInt_succ_front {m : Nat} (f : Fin (m + 1) → Int) :
    finSumInt f = f ⟨0, Nat.zero_lt_succ m⟩ + finSumInt (fun i : Fin m => f i.succ) := by
  unfold finSumInt
  rw [List.finRange_succ]
  simp only [List.foldl, Int.zero_add, List.foldl_map]
  exact foldl_add_shift (List.finRange m) (fun i => f i.succ) (f ⟨0, Nat.zero_lt_succ m⟩)

private theorem finSumInt_succ_last {m : Nat} (f : Fin (m + 1) → Int) :
    finSumInt f = finSumInt (fun i : Fin m => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨m, Nat.lt_succ_self m⟩ := by
  induction m with
  | zero =>
    rw [finSumInt_succ_front, finSumInt_zero, finSumInt_zero, Int.add_zero, Int.zero_add]
  | succ m ih =>
    rw [finSumInt_succ_front]
    have h1 := ih (fun i : Fin (m + 1) => f i.succ)
    rw [h1, ← Int.add_assoc]
    congr 1
    rw [finSumInt_succ_front]
    rfl

private theorem finSumInt_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem finSumInt_const_zero (m : Nat) :
    finSumInt (m := m) (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [finSumInt_succ_front, ih, Int.add_zero]

private theorem finSumInt_add {m : Nat} (f g : Fin m → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [finSumInt_succ_front, finSumInt_succ_front, finSumInt_succ_front, ih]
    omega

private theorem finSumInt_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction m with
  | zero => simp [finSumInt_zero]
  | succ m ih =>
    rw [finSumInt_succ_front, finSumInt_succ_front, ih, Int.mul_add]

private theorem finSumInt_mul_right {m : Nat} (f : Fin m → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction m with
  | zero => simp [finSumInt_zero]
  | succ m ih =>
    rw [finSumInt_succ_front, finSumInt_succ_front, ih, Int.add_mul]

private theorem finSumInt_single {m : Nat} (c : Nat) (v : Int) :
    finSumInt (m := m) (fun i => if i.1 = c then v else 0) = if c < m then v else 0 := by
  induction m with
  | zero =>
    rw [finSumInt_zero]
    simp
  | succ m ih =>
    rw [finSumInt_succ_last, ih]
    by_cases hcm : c < m
    · have hne : m ≠ c := by omega
      have hlt : c < m + 1 := Nat.lt_succ_of_lt hcm
      simp [hcm, hne, hlt]
    · by_cases heq : m = c
      · subst heq
        have hlt : m < m + 1 := Nat.lt_succ_self m
        simp [hcm, hlt]
      · have hnot : ¬ c < m + 1 := by omega
        simp [hcm, heq, hnot]

private theorem finSumInt_single_fn {m : Nat} (c : Nat) (f : Fin m → Int) (hc : c < m) :
    finSumInt (m := m) (fun i => if i.1 = c then f i else 0) = f ⟨c, hc⟩ := by
  have h : (fun i : Fin m => if i.1 = c then f i else 0) =
      (fun i : Fin m => if i.1 = c then f ⟨c, hc⟩ else 0) := by
    funext i
    by_cases hi : i.1 = c
    · have hieq : i = ⟨c, hc⟩ := Fin.ext hi
      rw [if_pos hi, if_pos hi, hieq]
    · rw [if_neg hi, if_neg hi]
  rw [h, finSumInt_single, if_pos hc]

private theorem finSumInt_swap {a b : Nat} (f : Fin a → Fin b → Int) :
    finSumInt (fun i => finSumInt (fun j => f i j)) =
    finSumInt (fun j => finSumInt (fun i => f i j)) := by
  induction a with
  | zero =>
    rw [finSumInt_zero]
    symm
    exact finSumInt_congr (fun _ => finSumInt_zero _) |>.trans (finSumInt_const_zero b)
  | succ a ih =>
    rw [finSumInt_succ_front, ih]
    rw [← finSumInt_add]
    exact finSumInt_congr (fun j => (finSumInt_succ_front (fun i => f i j)).symm)

private theorem finSumInt_reverse {k : Nat} (f : Fin (k + 1) → Int) :
    finSumInt (fun j : Fin (k + 1) => f ⟨k - j.1, Nat.lt_succ_of_le (Nat.sub_le k j.1)⟩) =
    finSumInt f := by
  induction k with
  | zero =>
    rw [finSumInt_succ_front, finSumInt_succ_front, finSumInt_zero, finSumInt_zero]
    rfl
  | succ k ih =>
    rw [finSumInt_succ_front]
    rw [finSumInt_succ_last (f := f)]
    have hfirst : (⟨k + 1 - 0, Nat.lt_succ_of_le (Nat.sub_le (k + 1) 0)⟩ : Fin (k + 2)) =
        ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (Nat.sub_zero (k + 1))
    rw [hfirst, Int.add_comm]
    congr 1
    have hstep := ih (fun j : Fin (k + 1) => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    rw [← hstep]
    exact finSumInt_congr (fun j => by
      congr 1
      apply Fin.ext
      dsimp only [Fin.val_succ]
      omega)

private theorem finSumInt_triangle_swap {k : Nat} (f : Nat → Nat → Nat → Int) :
    finSumInt (m := k + 1) (fun j =>
      finSumInt (m := j.1 + 1) (fun i => f i.1 (j.1 - i.1) (k - j.1))) =
    finSumInt (m := k + 1) (fun i =>
      finSumInt (m := k - i.1 + 1) (fun t => f i.1 t.1 (k - i.1 - t.1))) := by
  induction k generalizing f with
  | zero =>
    simp [finSumInt_succ_front, finSumInt_zero]
  | succ k ih =>
    rw [finSumInt_succ_last (m := k + 1)]
    have hih := ih (fun a b c => f a b (c + 1))
    have hleft_eq :
        finSumInt (m := k + 1) (fun j =>
          finSumInt (m := j.1 + 1) (fun i => f i.1 (j.1 - i.1) (k + 1 - j.1))) =
        finSumInt (m := k + 1) (fun i =>
          finSumInt (m := k - i.1 + 1) (fun t => f i.1 t.1 (k - i.1 - t.1 + 1))) := by
      rw [← hih]
      exact finSumInt_congr (fun j => finSumInt_congr (fun i => by
        have hj : j.1 ≤ k := Nat.le_of_lt_succ j.2
        have : k + 1 - j.1 = k - j.1 + 1 := by omega
        rw [this]))
    rw [hleft_eq]
    rw [finSumInt_succ_last (m := k + 1) (f := fun i =>
      finSumInt (m := k + 1 - i.1 + 1) (fun t => f i.1 t.1 (k + 1 - i.1 - t.1)))]
    have hzero_term :
        finSumInt (m := k + 1 + 1) (fun i => f i.1 ((⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)).1 - i.1)
          (k + 1 - (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)).1)) =
        finSumInt (m := k + 1) (fun i => f i.1 (k + 1 - i.1) 0) + f (k + 1) 0 0 := by
      dsimp only
      rw [Nat.sub_self, finSumInt_succ_last (m := k + 1) (f := fun i => f i.1 (k + 1 - i.1) 0), Nat.sub_self]
    rw [hzero_term]
    have hlast :
        finSumInt (m := k + 1 - (k + 1) + 1) (fun t => f (k + 1) t.1 (k + 1 - (k + 1) - t.1)) =
        f (k + 1) 0 0 := by
      have h0 : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
      have hsum : ∀ (z : Nat), z = 0 →
          finSumInt (m := z + 1) (fun t => f (k + 1) t.1 (z - t.1)) = f (k + 1) 0 0 := by
        intro z hz; subst hz; simp [finSumInt_succ_front, finSumInt_zero]
      exact hsum _ h0
    rw [hlast, ← Int.add_assoc]
    congr 1
    rw [← finSumInt_add]
    exact finSumInt_congr (fun i => by
      have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
      have hsub : k + 1 - i.1 = (k - i.1) + 1 := by omega
      have hbody : ∀ (m p : Nat), p = m + 1 →
          finSumInt (m := m + 1) (fun t => f i.1 t.1 (m - t.1 + 1)) + f i.1 p 0 =
          finSumInt (m := p + 1) (fun t => f i.1 t.1 (p - t.1)) := by
        intro m p hp; subst hp
        rw [finSumInt_succ_last (m := m + 1)]
        congr 1
        · exact finSumInt_congr (fun t => by
            have ht : t.1 ≤ m := Nat.le_of_lt_succ t.2
            have : m + 1 - t.1 = m - t.1 + 1 := by omega
            rw [this])
        · rw [Nat.sub_self]
      exact hbody (k - i.1) (k + 1 - i.1) hsub)

private theorem finSumInt_extend_zero {a b : Nat} (hab : a ≤ b) (f : Nat → Int)
    (hzero : ∀ j, a ≤ j → j < b → f j = 0) :
    finSumInt (m := a) (fun i => f i.1) = finSumInt (m := b) (fun i => f i.1) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b ih =>
    by_cases hle : a ≤ b
    · rw [finSumInt_succ_last, hzero b hle (Nat.lt_succ_self b), Int.add_zero]
      exact ih hle (fun j h1 h2 => hzero j h1 (Nat.lt_succ_of_lt h2))
    · have ha : a = b + 1 := by omega
      subst ha; rfl

-- ============================================================================
-- Section 2: Chow Ring A_*(P^n) Laws & Linear Inversion
-- ============================================================================

private theorem chowAdd_comm {n : Nat} (α β : ChowClass n) :
    chowAdd α β = chowAdd β α := by
  funext k; exact Int.add_comm _ _

private theorem chowAdd_assoc {n : Nat} (α β γ : ChowClass n) :
    chowAdd (chowAdd α β) γ = chowAdd α (chowAdd β γ) := by
  funext k; exact Int.add_assoc _ _ _

private theorem chowAdd_zero {n : Nat} (α : ChowClass n) :
    chowAdd α (chowZero n) = α := by
  funext k; exact Int.add_zero _

private theorem chowZero_add {n : Nat} (α : ChowClass n) :
    chowAdd (chowZero n) α = α := by
  funext k; exact Int.zero_add _

private theorem chowMul_comm {n : Nat} (α β : ChowClass n) :
    chowMul α β = chowMul β α := by
  funext k
  unfold chowMul
  rw [← finSumInt_reverse]
  exact finSumInt_congr (fun j => by
    have hj : j.1 ≤ k.1 := Nat.le_of_lt_succ j.2
    have hsub : k.1 - (k.1 - j.1) = j.1 := by omega
    have heq1 : (⟨k.1 - (k.1 - j.1), Nat.lt_of_le_of_lt (Nat.sub_le k.1 (k.1 - j.1)) k.2⟩ : Fin (n + 1)) =
        ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ := Fin.ext hsub
    rw [heq1, Int.mul_comm])

private theorem chowMul_assoc {n : Nat} (α β γ : ChowClass n) :
    chowMul (chowMul α β) γ = chowMul α (chowMul β γ) := by
  funext k
  unfold chowMul
  have hL :
      finSumInt (m := k.1 + 1) (fun j =>
        finSumInt (m := j.1 + 1) (fun i =>
          α ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.lt_of_lt_of_le j.2 k.2)⟩ *
          β ⟨j.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 i.1) (Nat.lt_of_lt_of_le j.2 k.2)⟩) *
        γ ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩) =
      finSumInt (m := k.1 + 1) (fun j =>
        finSumInt (m := j.1 + 1) (fun i =>
          (if h1 : i.1 < n + 1 then α ⟨i.1, h1⟩ else 0) *
          (if h2 : j.1 - i.1 < n + 1 then β ⟨j.1 - i.1, h2⟩ else 0) *
          (if h3 : k.1 - j.1 < n + 1 then γ ⟨k.1 - j.1, h3⟩ else 0))) := by
    refine finSumInt_congr (fun j => ?_)
    rw [← finSumInt_mul_right]
    refine finSumInt_congr (fun i => ?_)
    have h1 : i.1 < n + 1 := Nat.lt_of_lt_of_le i.2 (Nat.lt_of_lt_of_le j.2 k.2)
    have h2 : j.1 - i.1 < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le j.1 i.1) (Nat.lt_of_lt_of_le j.2 k.2)
    have h3 : k.1 - j.1 < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2
    rw [dif_pos h1, dif_pos h2, dif_pos h3]
  have hR :
      finSumInt (m := k.1 + 1) (fun i =>
        α ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ *
        finSumInt (m := k.1 - i.1 + 1) (fun t =>
          β ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.lt_of_le_of_lt (Nat.sub_le k.1 i.1) k.2)⟩ *
          γ ⟨k.1 - i.1 - t.1, Nat.lt_of_le_of_lt (Nat.sub_le (k.1 - i.1) t.1)
            (Nat.lt_of_le_of_lt (Nat.sub_le k.1 i.1) k.2)⟩)) =
      finSumInt (m := k.1 + 1) (fun i =>
        finSumInt (m := k.1 - i.1 + 1) (fun t =>
          (if h1 : i.1 < n + 1 then α ⟨i.1, h1⟩ else 0) *
          (if h2 : t.1 < n + 1 then β ⟨t.1, h2⟩ else 0) *
          (if h3 : k.1 - i.1 - t.1 < n + 1 then γ ⟨k.1 - i.1 - t.1, h3⟩ else 0))) := by
    refine finSumInt_congr (fun i => ?_)
    rw [← finSumInt_mul_left]
    refine finSumInt_congr (fun t => ?_)
    have h1 : i.1 < n + 1 := Nat.lt_of_lt_of_le i.2 k.2
    have h2 : t.1 < n + 1 := Nat.lt_of_lt_of_le t.2 (Nat.lt_of_le_of_lt (Nat.sub_le k.1 i.1) k.2)
    have h3 : k.1 - i.1 - t.1 < n + 1 :=
      Nat.lt_of_le_of_lt (Nat.sub_le (k.1 - i.1) t.1) (Nat.lt_of_le_of_lt (Nat.sub_le k.1 i.1) k.2)
    rw [dif_pos h1, dif_pos h2, dif_pos h3, Int.mul_assoc]
  rw [hL, hR]
  exact finSumInt_triangle_swap (fun a b c =>
    (if h1 : a < n + 1 then α ⟨a, h1⟩ else 0) *
    (if h2 : b < n + 1 then β ⟨b, h2⟩ else 0) *
    (if h3 : c < n + 1 then γ ⟨c, h3⟩ else 0))

private theorem chowMul_one_left {n : Nat} (α : ChowClass n) :
    chowMul (chowOne n) α = α := by
  funext k
  unfold chowMul chowOne
  have h : finSumInt (m := k.1 + 1) (fun j =>
      (if j.1 = 0 then (1 : Int) else 0) *
      α ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩) =
      finSumInt (m := k.1 + 1) (fun j =>
        if j.1 = 0 then α ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩ else 0) :=
    finSumInt_congr (fun j => by
      by_cases hj : j.1 = 0
      · rw [if_pos hj, if_pos hj, Int.one_mul]
      · rw [if_neg hj, if_neg hj, Int.zero_mul])
  rw [h, finSumInt_single_fn 0 _ (Nat.zero_lt_succ k.1)]
  exact congrArg α (Fin.ext (Nat.sub_zero k.1))

private theorem chowMul_one_right {n : Nat} (α : ChowClass n) :
    chowMul α (chowOne n) = α := by
  rw [chowMul_comm, chowMul_one_left]

private theorem chowMul_zero_left {n : Nat} (α : ChowClass n) :
    chowMul (chowZero n) α = chowZero n := by
  funext k
  unfold chowMul chowZero
  have h := finSumInt_congr (m := k.1 + 1) (f := fun j =>
    (0 : Int) * α ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩)
    (g := fun _ => 0) (fun _ => Int.zero_mul _)
  rw [h, finSumInt_const_zero]

private theorem chowMul_zero_right {n : Nat} (α : ChowClass n) :
    chowMul α (chowZero n) = chowZero n := by
  rw [chowMul_comm, chowMul_zero_left]

private theorem chowMul_add_left {n : Nat} (α β γ : ChowClass n) :
    chowMul (chowAdd α β) γ = chowAdd (chowMul α γ) (chowMul β γ) := by
  funext k
  unfold chowMul chowAdd
  rw [← finSumInt_add]
  exact finSumInt_congr (fun _ => Int.add_mul _ _ _)

private theorem chowMul_add_right {n : Nat} (α β γ : ChowClass n) :
    chowMul α (chowAdd β γ) = chowAdd (chowMul α β) (chowMul α γ) := by
  rw [chowMul_comm, chowMul_add_left, chowMul_comm β α, chowMul_comm γ α]

private theorem chowMul_smul_left {n : Nat} (c : Int) (α β : ChowClass n) :
    chowMul (chowSmul c α) β = chowSmul c (chowMul α β) := by
  funext k
  unfold chowMul chowSmul
  rw [← finSumInt_mul_left]
  exact finSumInt_congr (fun _ => Int.mul_assoc _ _ _)

private theorem chowMul_smul_right {n : Nat} (c : Int) (α β : ChowClass n) :
    chowMul α (chowSmul c β) = chowSmul c (chowMul α β) := by
  rw [chowMul_comm, chowMul_smul_left, chowMul_comm]

private theorem chowPow_add {n : Nat} (α : ChowClass n) (a b : Nat) :
    chowPow α (a + b) = chowMul (chowPow α a) (chowPow α b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]; dsimp only [chowPow]; rw [chowMul_one_left]
  | succ a ih =>
    rw [Nat.succ_add]; dsimp only [chowPow]; rw [ih, chowMul_assoc]

private theorem chowPow_smul {n : Nat} (c : Int) (α : ChowClass n) (m : Nat) :
    chowPow (chowSmul c α) m = chowSmul (c ^ m) (chowPow α m) := by
  induction m with
  | zero =>
    funext k; dsimp only [chowPow, chowSmul]; simp
  | succ m ih =>
    dsimp only [chowPow]
    rw [ih, chowMul_smul_left, chowMul_smul_right]
    funext k; dsimp only [chowSmul]
    rw [← Int.mul_assoc, Int.pow_succ, Int.mul_comm (c ^ m) c]

private theorem chowMul_H_left {n : Nat} (α : ChowClass n) (k : Fin (n + 1)) :
    chowMul (chowH n) α k =
      if k.1 = 0 then 0 else α ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ := by
  unfold chowMul chowH
  by_cases h0 : k.1 = 0
  · rw [if_pos h0]
    have hz : finSumInt (m := k.1 + 1) (fun j =>
        (if j.1 = 1 then (1 : Int) else 0) *
        α ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩) =
        finSumInt (m := k.1 + 1) (fun _ => 0) :=
      finSumInt_congr (fun j => by
        have hne : j.1 ≠ 1 := by omega
        rw [if_neg hne, Int.zero_mul])
    rw [hz, finSumInt_const_zero]
  · rw [if_neg h0]
    have h1lt : 1 < k.1 + 1 := by omega
    have h : finSumInt (m := k.1 + 1) (fun j =>
        (if j.1 = 1 then (1 : Int) else 0) *
        α ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩) =
        finSumInt (m := k.1 + 1) (fun j =>
          if j.1 = 1 then α ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩ else 0) :=
      finSumInt_congr (fun j => by
        by_cases hj : j.1 = 1
        · rw [if_pos hj, if_pos hj, Int.one_mul]
        · rw [if_neg hj, if_neg hj, Int.zero_mul])
    rw [h, finSumInt_single_fn 1 _ h1lt]

private theorem chowPow_H {n : Nat} (m : Nat) (k : Fin (n + 1)) :
    chowPow (chowH n) m k = if k.1 = m then 1 else 0 := by
  induction m generalizing k with
  | zero =>
    dsimp only [chowPow, chowOne]
  | succ m ih =>
    dsimp only [chowPow]
    rw [chowMul_H_left]
    by_cases h0 : k.1 = 0
    · rw [if_pos h0, if_neg (by omega)]
    · rw [if_neg h0, ih]
      dsimp only
      by_cases heq : k.1 = m + 1
      · rw [if_pos heq, if_pos (by omega)]
      · rw [if_neg heq, if_neg (by omega)]

private theorem chowLinearInv_coeff (n : Nat) (d : Int) (k : Fin (n + 1)) :
    chowLinearInv n d k = (-d) ^ k.1 := by
  unfold chowLinearInv chowUnitInv
  have hnegR : chowSub (chowOne n) (chowAdd (chowOne n) (chowSmul d (chowH n))) =
      chowSmul (-d) (chowH n) := by
    funext i
    dsimp only [chowSub, chowOne, chowAdd, chowSmul, chowH]
    by_cases h0 : i.1 = 0
    · simp [h0]
    · by_cases h1 : i.1 = 1
      · simp [h1]
      · simp [h0, h1]
  change finSumInt (m := n + 1) (fun j => chowPow (chowSub (chowOne n) (chowAdd (chowOne n) (chowSmul d (chowH n)))) j.1 k) = (-d) ^ k.1
  rw [hnegR]
  have hterm : finSumInt (m := n + 1) (fun j => chowPow (chowSmul (-d) (chowH n)) j.1 k) =
      finSumInt (m := n + 1) (fun j => if j.1 = k.1 then (-d) ^ k.1 else 0) :=
    finSumInt_congr (fun j => by
      rw [chowPow_smul]
      dsimp only [chowSmul]
      rw [chowPow_H]
      by_cases hj : j.1 = k.1
      · rw [if_pos hj, if_pos hj.symm, Int.mul_one, hj]
      · rw [if_neg hj, if_neg (fun e => hj e.symm), Int.mul_zero])
  rw [hterm, finSumInt_single, if_pos k.2]

private theorem chowMul_linear_inv (n : Nat) (d : Int) :
    chowMul (chowAdd (chowOne n) (chowSmul d (chowH n))) (chowLinearInv n d) = chowOne n := by
  rw [chowMul_add_left, chowMul_one_left, chowMul_smul_left]
  funext k
  dsimp only [chowAdd, chowSmul, chowOne]
  rw [chowLinearInv_coeff, chowMul_H_left]
  by_cases h0 : k.1 = 0
  · rw [if_pos h0, if_pos h0, h0]
    simp
  · rw [if_neg h0, if_neg h0, chowLinearInv_coeff]
    dsimp only
    have hpow : (-d) ^ k.1 = (-d) ^ (k.1 - 1) * (-d) := by
      conv_lhs => rw [show k.1 = (k.1 - 1) + 1 by omega]
      exact Int.pow_succ (-d) (k.1 - 1)
    rw [hpow, Int.mul_neg, Int.mul_comm ((-d) ^ (k.1 - 1)) d]
    omega

private theorem chowUnit_cancel_left {n : Nat} {a b x y : ChowClass n}
    (hab : chowMul a b = chowOne n) (hxy : chowMul a x = chowMul a y) : x = y := by
  have h1 := congrArg (chowMul b) hxy
  rw [← chowMul_assoc, ← chowMul_assoc, chowMul_comm b a, hab, chowMul_one_left, chowMul_one_left] at h1
  exact h1

private theorem segreHypersurface_coeff (n : Nat) (d : Int) (k : Fin (n + 1)) :
    segreHypersurface n d k = if k.1 = 0 then 0 else d * (-d) ^ (k.1 - 1) := by
  unfold segreHypersurface
  rw [chowMul_smul_left]
  dsimp only [chowSmul]
  rw [chowMul_H_left]
  by_cases h0 : k.1 = 0
  · rw [if_pos h0, if_pos h0, Int.mul_zero]
  · rw [if_neg h0, if_neg h0, chowLinearInv_coeff]

-- ============================================================================
-- Section 3: Polynomial Evaluation, Aluffi Twist Functoriality & Residual Formula
-- ============================================================================

private def chowEval {n : Nat} (u : ChowClass n) (α : ChowClass n) : ChowClass n :=
  fun k => finSumInt (m := n + 1) (fun j => α j * chowPow u j.1 k)

private theorem chowPow_vanish_of_const_zero {n : Nat} {u : ChowClass n}
    (hu0 : u ⟨0, Nat.zero_lt_succ n⟩ = 0) :
    ∀ (m : Nat) (k : Fin (n + 1)), k.1 < m → chowPow u m k = 0 := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    dsimp only [chowPow]
    unfold chowMul
    have hz : finSumInt (m := k.1 + 1) (fun j =>
        u ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ *
        chowPow u m ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩) =
        finSumInt (m := k.1 + 1) (fun _ => 0) :=
      finSumInt_congr (fun j => by
        by_cases hj : j.1 = 0
        · have heq : (⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ :=
            Fin.ext hj
          rw [heq, hu0, Int.zero_mul]
        · have hlt : k.1 - j.1 < m := by omega
          rw [ih _ hlt, Int.mul_zero])
    rw [hz, finSumInt_const_zero]

private theorem chowEval_add {n : Nat} (u α β : ChowClass n) :
    chowEval u (chowAdd α β) = chowAdd (chowEval u α) (chowEval u β) := by
  funext k
  unfold chowEval chowAdd
  rw [← finSumInt_add]
  exact finSumInt_congr (fun _ => Int.add_mul _ _ _)

private theorem chowEval_smul {n : Nat} (u : ChowClass n) (c : Int) (α : ChowClass n) :
    chowEval u (chowSmul c α) = chowSmul c (chowEval u α) := by
  funext k
  unfold chowEval chowSmul
  rw [← finSumInt_mul_left]
  exact finSumInt_congr (fun _ => Int.mul_assoc _ _ _)

private theorem chowEval_one {n : Nat} (u : ChowClass n) :
    chowEval u (chowOne n) = chowOne n := by
  funext k
  unfold chowEval chowOne
  have h : finSumInt (m := n + 1) (fun j => (if j.1 = 0 then (1 : Int) else 0) * chowPow u j.1 k) =
      finSumInt (m := n + 1) (fun j => if j.1 = 0 then chowPow u j.1 k else 0) :=
    finSumInt_congr (fun j => by
      by_cases hj : j.1 = 0
      · rw [if_pos hj, if_pos hj, Int.one_mul]
      · rw [if_neg hj, if_neg hj, Int.zero_mul])
  rw [h, finSumInt_single_fn 0 _ (Nat.zero_lt_succ n)]
  rfl

private theorem chowEval_H {n : Nat} {u : ChowClass n} (hu0 : u ⟨0, Nat.zero_lt_succ n⟩ = 0) :
    chowEval u (chowH n) = u := by
  funext k
  unfold chowEval chowH
  by_cases hn : 1 < n + 1
  · have h : finSumInt (m := n + 1) (fun j => (if j.1 = 1 then (1 : Int) else 0) * chowPow u j.1 k) =
        finSumInt (m := n + 1) (fun j => if j.1 = 1 then chowPow u j.1 k else 0) :=
      finSumInt_congr (fun j => by
        by_cases hj : j.1 = 1
        · rw [if_pos hj, if_pos hj, Int.one_mul]
        · rw [if_neg hj, if_neg hj, Int.zero_mul])
    rw [h, finSumInt_single_fn 1 _ hn]
    dsimp only [chowPow]
    rw [chowMul_one_right]
  · have hk0 : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by omega)
    rw [hk0, hu0]
    have hz : finSumInt (m := n + 1) (fun j => (if j.1 = 1 then (1 : Int) else 0) * chowPow u j.1 ⟨0, Nat.zero_lt_succ n⟩) =
        finSumInt (m := n + 1) (fun _ => 0) :=
      finSumInt_congr (fun j => by
        have hne : j.1 ≠ 1 := by omega
        rw [if_neg hne, Int.zero_mul])
    rw [hz, finSumInt_const_zero]

private theorem chowEval_mul {n : Nat} {u : ChowClass n} (hu0 : u ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (α β : ChowClass n) :
    chowEval u (chowMul α β) = chowMul (chowEval u α) (chowEval u β) := by
  funext k
  -- RHS = ∑_{r=0}^k (∑_{i=0}^n α_i (u^i)_r) * (∑_{j=0}^n β_j (u^j)_{k-r})
  --     = ∑_{i=0}^n ∑_{j=0}^n α_i β_j (u^{i+j})_k
  have hR : chowMul (chowEval u α) (chowEval u β) k =
      finSumInt (m := n + 1) (fun i =>
        finSumInt (m := n + 1) (fun j => α i * β j * chowPow u (i.1 + j.1) k)) := by
    unfold chowMul chowEval
    have h1 :
        finSumInt (m := k.1 + 1) (fun r =>
          finSumInt (m := n + 1) (fun i => α i * chowPow u i.1 ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩) *
          finSumInt (m := n + 1) (fun j => β j * chowPow u j.1 ⟨k.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 r.1) k.2⟩)) =
        finSumInt (m := k.1 + 1) (fun r =>
          finSumInt (m := n + 1) (fun i =>
            finSumInt (m := n + 1) (fun j =>
              (α i * β j) *
              (chowPow u i.1 ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩ *
               chowPow u j.1 ⟨k.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 r.1) k.2⟩)))) := by
      refine finSumInt_congr (fun r => ?_)
      rw [← finSumInt_mul_right]
      refine finSumInt_congr (fun i => ?_)
      rw [← finSumInt_mul_left]
      refine finSumInt_congr (fun j => ?_)
      rw [Int.mul_assoc (α i), Int.mul_left_comm (chowPow u i.1 _) (β j), ← Int.mul_assoc (α i)]
    rw [h1, finSumInt_swap]
    refine finSumInt_congr (fun i => ?_)
    rw [finSumInt_swap]
    refine finSumInt_congr (fun j => ?_)
    rw [finSumInt_mul_left, chowPow_add]
    rfl
  -- Restrict LHS sum to m ≤ k, and RHS sum to i + j ≤ k, then apply triangle swap!
  rw [hR]
  have hL : chowEval u (chowMul α β) k =
      finSumInt (m := k.1 + 1) (fun m =>
        finSumInt (m := m.1 + 1) (fun i =>
          α ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.lt_of_lt_of_le m.2 k.2)⟩ *
          β ⟨m.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le m.1 i.1) (Nat.lt_of_lt_of_le m.2 k.2)⟩ *
          chowPow u m.1 k)) := by
    unfold chowEval
    have hcast : finSumInt (m := n + 1) (fun j => chowMul α β j * chowPow u j.1 k) =
        finSumInt (m := n + 1) (fun j =>
          if hm : j.1 < n + 1 then chowMul α β ⟨j.1, hm⟩ * chowPow u j.1 k else 0) :=
      finSumInt_congr (fun j => by rw [dif_pos j.2])
    rw [hcast, ← finSumInt_extend_zero (a := k.1 + 1) (b := n + 1) k.2
      (fun m => if hm : m < n + 1 then chowMul α β ⟨m, hm⟩ * chowPow u m k else 0)
      (fun m h1 h2 => by
        rw [dif_pos h2, chowPow_vanish_of_const_zero hu0 m k (by omega), Int.mul_zero])]
    refine finSumInt_congr (fun m => ?_)
    rw [dif_pos (Nat.lt_of_lt_of_le m.2 k.2)]
    unfold chowMul
    rw [← finSumInt_mul_right]
  rw [hL]
  have hR2 :
      finSumInt (m := n + 1) (fun i =>
        finSumInt (m := n + 1) (fun j => α i * β j * chowPow u (i.1 + j.1) k)) =
      finSumInt (m := k.1 + 1) (fun i =>
        finSumInt (m := k.1 - i.1 + 1) (fun j =>
          α ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ *
          β ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_of_le_of_lt (Nat.sub_le k.1 i.1) k.2)⟩ *
          chowPow u (i.1 + j.1) k)) := by
    have hcast1 :
        finSumInt (m := n + 1) (fun i => finSumInt (m := n + 1) (fun j => α i * β j * chowPow u (i.1 + j.1) k)) =
        finSumInt (m := n + 1) (fun i => if hi : i.1 < n + 1 then
          finSumInt (m := n + 1) (fun j => α ⟨i.1, hi⟩ * β j * chowPow u (i.1 + j.1) k) else 0) :=
      finSumInt_congr (fun i => by rw [dif_pos i.2])
    rw [hcast1, ← finSumInt_extend_zero (a := k.1 + 1) (b := n + 1) k.2
      (fun i => if hi : i < n + 1 then
        finSumInt (m := n + 1) (fun j => α ⟨i, hi⟩ * β j * chowPow u (i + j.1) k) else 0)
      (fun i h1 h2 => by
        rw [dif_pos h2]
        have hz : finSumInt (m := n + 1) (fun j => α ⟨i, h2⟩ * β j * chowPow u (i + j.1) k) =
            finSumInt (m := n + 1) (fun _ => 0) :=
          finSumInt_congr (fun j => by
            rw [chowPow_vanish_of_const_zero hu0 (i + j.1) k (by omega), Int.mul_zero])
        rw [hz, finSumInt_const_zero])]
    refine finSumInt_congr (fun i => ?_)
    rw [dif_pos (Nat.lt_of_lt_of_le i.2 k.2)]
    have hle : k.1 - i.1 + 1 ≤ n + 1 := by omega
    have hcast2 :
        finSumInt (m := n + 1) (fun j => α ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ * β j * chowPow u (i.1 + j.1) k) =
        finSumInt (m := n + 1) (fun j => if hj : j.1 < n + 1 then
          α ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ * β ⟨j.1, hj⟩ * chowPow u (i.1 + j.1) k else 0) :=
      finSumInt_congr (fun j => by rw [dif_pos j.2])
    rw [hcast2, ← finSumInt_extend_zero (a := k.1 - i.1 + 1) (b := n + 1) hle
      (fun j => if hj : j < n + 1 then α ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ * β ⟨j, hj⟩ * chowPow u (i.1 + j) k else 0)
      (fun j h1 h2 => by
        rw [dif_pos h2, chowPow_vanish_of_const_zero hu0 (i.1 + j) k (by omega), Int.mul_zero])]
    refine finSumInt_congr (fun j => ?_)
    rw [dif_pos (Nat.lt_of_lt_of_le j.2 (Nat.lt_of_le_of_lt (Nat.sub_le k.1 i.1) k.2))]
  rw [hR2]
  have htri := finSumInt_triangle_swap (k := k.1) (fun a b _ =>
    (if ha : a < n + 1 then α ⟨a, ha⟩ else 0) *
    (if hb : b < n + 1 then β ⟨b, hb⟩ else 0) *
    chowPow u (a + b) k)
  have hL_eq :
      finSumInt (m := k.1 + 1) (fun m =>
        finSumInt (m := m.1 + 1) (fun i =>
          α ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.lt_of_lt_of_le m.2 k.2)⟩ *
          β ⟨m.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le m.1 i.1) (Nat.lt_of_lt_of_le m.2 k.2)⟩ *
          chowPow u m.1 k)) =
      finSumInt (m := k.1 + 1) (fun m =>
        finSumInt (m := m.1 + 1) (fun i =>
          (if ha : i.1 < n + 1 then α ⟨i.1, ha⟩ else 0) *
          (if hb : m.1 - i.1 < n + 1 then β ⟨m.1 - i.1, hb⟩ else 0) *
          chowPow u (i.1 + (m.1 - i.1)) k)) :=
    finSumInt_congr (fun m => finSumInt_congr (fun i => by
      have ha : i.1 < n + 1 := Nat.lt_of_lt_of_le i.2 (Nat.lt_of_lt_of_le m.2 k.2)
      have hb : m.1 - i.1 < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le m.1 i.1) (Nat.lt_of_lt_of_le m.2 k.2)
      have hadd : i.1 + (m.1 - i.1) = m.1 := by omega
      rw [dif_pos ha, dif_pos hb, hadd]))
  have hR_eq :
      finSumInt (m := k.1 + 1) (fun i =>
        finSumInt (m := k.1 - i.1 + 1) (fun j =>
          α ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ *
          β ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_of_le_of_lt (Nat.sub_le k.1 i.1) k.2)⟩ *
          chowPow u (i.1 + j.1) k)) =
      finSumInt (m := k.1 + 1) (fun i =>
        finSumInt (m := k.1 - i.1 + 1) (fun j =>
          (if ha : i.1 < n + 1 then α ⟨i.1, ha⟩ else 0) *
          (if hb : j.1 < n + 1 then β ⟨j.1, hb⟩ else 0) *
          chowPow u (i.1 + j.1) k)) :=
    finSumInt_congr (fun i => finSumInt_congr (fun j => by
      have ha : i.1 < n + 1 := Nat.lt_of_lt_of_le i.2 k.2
      have hb : j.1 < n + 1 := Nat.lt_of_lt_of_le j.2 (Nat.lt_of_le_of_lt (Nat.sub_le k.1 i.1) k.2)
      rw [dif_pos ha, dif_pos hb]))
  rw [hL_eq, hR_eq]
  exact htri

private theorem chowEval_pow {n : Nat} {u : ChowClass n} (hu0 : u ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (α : ChowClass n) (m : Nat) :
    chowEval u (chowPow α m) = chowPow (chowEval u α) m := by
  induction m with
  | zero => exact chowEval_one u
  | succ m ih =>
    dsimp only [chowPow]
    rw [chowEval_mul hu0, ih]

private theorem chowEval_comp {n : Nat} {u v : ChowClass n}
    (hv0 : v ⟨0, Nat.zero_lt_succ n⟩ = 0) (α : ChowClass n) :
    chowEval v (chowEval u α) = chowEval (chowEval v u) α := by
  funext k
  unfold chowEval
  have h1 :
      finSumInt (m := n + 1) (fun j =>
        finSumInt (m := n + 1) (fun i => α i * chowPow u i.1 j) * chowPow v j.1 k) =
      finSumInt (m := n + 1) (fun j =>
        finSumInt (m := n + 1) (fun i => α i * (chowPow u i.1 j * chowPow v j.1 k))) := by
    refine finSumInt_congr (fun j => ?_)
    rw [← finSumInt_mul_right]
    exact finSumInt_congr (fun _ => Int.mul_assoc _ _ _)
  rw [h1, finSumInt_swap]
  refine finSumInt_congr (fun i => ?_)
  rw [finSumInt_mul_left]
  have hpow := chowEval_pow hv0 u i.1
  have hk := congrFun hpow k
  dsimp only [chowEval] at hk
  rw [hk]; rfl

private theorem chowEval_H_id {n : Nat} (α : ChowClass n) :
    chowEval (chowH n) α = α := by
  funext k
  unfold chowEval
  have h : finSumInt (m := n + 1) (fun j => α j * chowPow (chowH n) j.1 k) =
      finSumInt (m := n + 1) (fun j => if j.1 = k.1 then α j else 0) :=
    finSumInt_congr (fun j => by
      rw [chowPow_H]
      by_cases hj : j.1 = k.1
      · rw [if_pos hj, if_pos hj.symm, Int.mul_one]
      · rw [if_neg hj, if_neg (fun e => hj e.symm), Int.mul_zero])
  rw [h, finSumInt_single_fn k.1 α k.2]

private theorem u_const_zero (n : Nat) (d : Int) :
    chowMul (chowH n) (chowLinearInv n d) ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
  rw [chowMul_H_left]; simp

private theorem chowTwist_zero (n : Nat) (α : ChowClass n) :
    chowTwist n 0 α = α := by
  unfold chowTwist
  have hlin0 : chowLinearInv n 0 = chowOne n := by
    funext k
    rw [chowLinearInv_coeff]
    dsimp only [chowOne]
    cases hk : k.1 with
    | zero => simp
    | succ m => simp [Int.pow_succ]
  dsimp only
  rw [hlin0, chowMul_one_right]
  exact chowEval_H_id α

private theorem chowTwist_mul (n : Nat) (d : Int) (α β : ChowClass n) :
    chowTwist n d (chowMul α β) = chowMul (chowTwist n d α) (chowTwist n d β) :=
  chowEval_mul (u_const_zero n d) α β

private theorem chowTwist_u (n : Nat) (d1 d2 : Int) :
    chowTwist n d2 (chowMul (chowH n) (chowLinearInv n d1)) =
    chowMul (chowH n) (chowLinearInv n (d1 + d2)) := by
  let u1 := chowMul (chowH n) (chowLinearInv n d1)
  let u2 := chowMul (chowH n) (chowLinearInv n d2)
  have hu2_0 : u2 ⟨0, Nat.zero_lt_succ n⟩ = 0 := u_const_zero n d2
  -- Show (1 + (d1 + d2) H) * (chowTwist n d2 u1) = H
  have hlin1 : chowMul (chowAdd (chowOne n) (chowSmul d1 (chowH n))) (chowLinearInv n d1) = chowOne n :=
    chowMul_linear_inv n d1
  have hlin2 : chowMul (chowAdd (chowOne n) (chowSmul d2 (chowH n))) (chowLinearInv n d2) = chowOne n :=
    chowMul_linear_inv n d2
  have htw_lin1 := congrArg (chowEval u2) hlin1
  rw [chowEval_mul hu2_0, chowEval_add, chowEval_one, chowEval_smul, chowEval_H hu2_0] at htw_lin1
  have hprod : chowMul (chowAdd (chowOne n) (chowSmul d2 (chowH n))) (chowAdd (chowOne n) (chowSmul d1 u2)) =
      chowAdd (chowOne n) (chowSmul (d1 + d2) (chowH n)) := by
    rw [chowMul_add_right, chowMul_one_right, chowMul_smul_right]
    have hmul_u2 : chowMul (chowAdd (chowOne n) (chowSmul d2 (chowH n))) u2 = chowH n := by
      dsimp only [u2]
      rw [chowMul_comm (chowH n), ← chowMul_assoc, hlin2, chowMul_one_left]
    rw [hmul_u2]
    funext k
    dsimp only [chowAdd, chowSmul, chowOne, chowH]
    rw [Int.add_assoc, ← Int.add_mul, Int.add_comm d2 d1]
  have hkey : chowMul (chowAdd (chowOne n) (chowSmul (d1 + d2) (chowH n))) (chowEval u2 u1) = chowH n := by
    dsimp only [u1]
    rw [chowEval_mul hu2_0, chowEval_H hu2_0, ← hprod, chowMul_assoc,
      chowMul_comm u2 (chowEval u2 (chowLinearInv n d1)), ← chowMul_assoc (chowAdd (chowOne n) (chowSmul d1 u2)),
      htw_lin1, chowMul_one_left]
    dsimp only [u2]
    rw [chowMul_comm (chowH n), ← chowMul_assoc, hlin2, chowMul_one_left]
  have htarget : chowMul (chowAdd (chowOne n) (chowSmul (d1 + d2) (chowH n)))
      (chowMul (chowH n) (chowLinearInv n (d1 + d2))) = chowH n := by
    rw [chowMul_comm (chowH n), ← chowMul_assoc, chowMul_linear_inv n (d1 + d2), chowMul_one_left]
  exact chowUnit_cancel_left (chowMul_linear_inv n (d1 + d2)) (hkey.trans htarget.symm)

private theorem chowTwist_comp (n : Nat) (d1 d2 : Int) (α : ChowClass n) :
    chowTwist n d2 (chowTwist n d1 α) = chowTwist n (d1 + d2) α := by
  have h1 := chowEval_comp (u := chowMul (chowH n) (chowLinearInv n d1))
    (v := chowMul (chowH n) (chowLinearInv n d2)) (u_const_zero n d2) α
  have h2 := chowTwist_u n d1 d2
  change chowEval (chowMul (chowH n) (chowLinearInv n d2))
    (chowEval (chowMul (chowH n) (chowLinearInv n d1)) α) =
    chowEval (chowMul (chowH n) (chowLinearInv n (d1 + d2))) α
  rw [h1]
  exact congrArg (fun w => chowEval w α) h2

private theorem aluffi_residual_hypersurface (n : Nat) (d1 d2 : Int) :
    segreHypersurface n (d1 + d2) = aluffiResidual n d1 (segreHypersurface n d2) := by
  unfold aluffiResidual segreHypersurface
  simp only [chowMul_smul_left]
  have htw : chowTwist n d1 (chowSmul d2 (chowMul (chowH n) (chowLinearInv n d2))) =
      chowSmul d2 (chowMul (chowH n) (chowLinearInv n (d2 + d1))) := by
    change chowEval (chowMul (chowH n) (chowLinearInv n d1))
      (chowSmul d2 (chowMul (chowH n) (chowLinearInv n d2))) = _
    rw [chowEval_smul]
    exact congrArg (chowSmul d2) (chowTwist_u n d2 d1)
  rw [htw, Int.add_comm d2 d1]
  -- Cancel both (1 + d1 H) and (1 + (d1 + d2) H)
  apply chowUnit_cancel_left (chowMul_linear_inv n d1)
  apply chowUnit_cancel_left (chowMul_linear_inv n (d1 + d2))
  -- LHS: (1 + (d1 + d2) H) * ((1 + d1 H) * ((d1 + d2) * (H * (1 + (d1 + d2) H)⁻¹)))
  have hL :
      chowMul (chowAdd (chowOne n) (chowSmul (d1 + d2) (chowH n)))
        (chowMul (chowAdd (chowOne n) (chowSmul d1 (chowH n)))
          (chowSmul (d1 + d2) (chowMul (chowH n) (chowLinearInv n (d1 + d2))))) =
      chowMul (chowAdd (chowOne n) (chowSmul d1 (chowH n))) (chowSmul (d1 + d2) (chowH n)) := by
    rw [chowMul_comm (chowAdd (chowOne n) (chowSmul d1 (chowH n))),
      ← chowMul_assoc, chowMul_smul_right, chowMul_comm (chowH n),
      ← chowMul_assoc, chowMul_linear_inv n (d1 + d2), chowMul_one_left, chowMul_comm]
  -- RHS: (1 + (d1 + d2) H) * ((1 + d1 H) * (d1 H (1 + d1 H)⁻¹ + (1 + d1 H)⁻¹ * d2 H (1 + (d1 + d2) H)⁻¹))
  have hR1 :
      chowMul (chowAdd (chowOne n) (chowSmul d1 (chowH n)))
        (chowAdd (chowSmul d1 (chowMul (chowH n) (chowLinearInv n d1)))
          (chowMul (chowLinearInv n d1) (chowSmul d2 (chowMul (chowH n) (chowLinearInv n (d1 + d2)))))) =
      chowAdd (chowSmul d1 (chowH n))
        (chowSmul d2 (chowMul (chowH n) (chowLinearInv n (d1 + d2)))) := by
    rw [chowMul_add_right, chowMul_smul_right, chowMul_comm (chowH n),
      ← chowMul_assoc, chowMul_linear_inv n d1, chowMul_one_left,
      ← chowMul_assoc, chowMul_linear_inv n d1, chowMul_one_left]
  rw [hL, hR1, chowMul_add_right,
    chowMul_smul_right (d1 + d2), chowMul_smul_right d1, chowMul_smul_right d2,
    chowMul_comm (chowH n) (chowLinearInv n (d1 + d2)),
    ← chowMul_assoc, chowMul_linear_inv n (d1 + d2), chowMul_one_left]
  rw [chowMul_add_left, chowMul_one_left, chowMul_smul_left,
    chowMul_add_left, chowMul_one_left, chowMul_smul_left]
  funext k
  dsimp only [chowAdd, chowSmul]
  have h1 : (d1 + d2) * (chowH n k + d1 * chowMul (chowH n) (chowH n) k) =
      d1 * (chowH n k + (d1 + d2) * chowMul (chowH n) (chowH n) k) + d2 * chowH n k := by
    rw [Int.mul_add, Int.mul_add, Int.add_mul d1 d2, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (d1 + d2) d1]
    omega
  exact h1

-- ============================================================================
-- Section 4: Universal Hypersurface Failure & Splayed Multiplicativity
-- ============================================================================

private theorem hypersurface_ie_discrepancy (n : Nat) (hn : 2 ≤ n) (d1 d2 : Int)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    segreHypersurface n (d1 + d2) ⟨2, Nat.lt_succ_of_le hn⟩ -
    naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])
      ⟨2, Nat.lt_succ_of_le hn⟩ = -(d1 * d2) ∧
    segreHypersurface n (d1 + d2) ≠
    naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2]) := by
  have hs : ∀ d : Int, segreHypersurface n d ⟨2, Nat.lt_succ_of_le hn⟩ = -(d * d) := fun d => by
    rw [segreHypersurface_coeff]
    dsimp only
    rw [if_neg (by decide), Int.pow_one, Int.mul_neg]
  have hci : segreCompleteInt n [d1, d2] ⟨2, Nat.lt_succ_of_le hn⟩ = d1 * d2 := by
    dsimp only [segreCompleteInt]
    rw [chowMul_one_right]
    unfold chowMul
    rw [finSumInt_succ_front, finSumInt_succ_front, finSumInt_succ_front, finSumInt_zero]
    simp only [segreHypersurface_coeff, Fin.val_succ, Nat.zero_add, Nat.sub_zero,
      Nat.sub_self, show (2 : Nat) - 1 = 1 from rfl, ite_true,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, ite_false,
      Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.pow_zero, Int.mul_one]
  have hdiff : segreHypersurface n (d1 + d2) ⟨2, Nat.lt_succ_of_le hn⟩ -
      naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])
        ⟨2, Nat.lt_succ_of_le hn⟩ = -(d1 * d2) := by
    unfold naiveIE chowSub chowAdd
    rw [hs (d1 + d2), hs d1, hs d2, hci]
    have hexp : (d1 + d2) * (d1 + d2) = d1 * d1 + d1 * d2 + d1 * d2 + d2 * d2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d2 d1]
      omega
    rw [hexp]
    omega
  refine ⟨hdiff, fun heq => ?_⟩
  have h2 := congrFun heq ⟨2, Nat.lt_succ_of_le hn⟩
  rw [h2, Int.sub_self] at hdiff
  have hmul : d1 * d2 = 0 := by omega
  rcases Int.mul_eq_zero.mp hmul with h1 | h2'
  · exact hd1 h1
  · exact hd2 h2'

private theorem splayed_completeInt (n : Nat) (ds1 ds2 : List Int) :
    segreCompleteInt n (ds1 ++ ds2) = chowMul (segreCompleteInt n ds1) (segreCompleteInt n ds2) ∧
    chowMul (fultonClass (segreCompleteInt n ds1)) (fultonClass (segreCompleteInt n ds2)) =
      chowMul (chowTangent n) (fultonClass (segreCompleteInt n (ds1 ++ ds2))) := by
  have hseg : segreCompleteInt n (ds1 ++ ds2) = chowMul (segreCompleteInt n ds1) (segreCompleteInt n ds2) := by
    induction ds1 with
    | nil =>
      simp only [List.nil_append, segreCompleteInt]
      rw [chowMul_one_left]
    | cons d ds ih =>
      simp only [List.cons_append, segreCompleteInt]
      rw [ih, chowMul_assoc]
  refine ⟨hseg, ?_⟩
  unfold fultonClass
  rw [hseg]
  calc chowMul (chowMul (chowTangent n) (segreCompleteInt n ds1))
               (chowMul (chowTangent n) (segreCompleteInt n ds2))
      = chowMul (chowTangent n) (chowMul (segreCompleteInt n ds1)
          (chowMul (chowTangent n) (segreCompleteInt n ds2))) := chowMul_assoc _ _ _
    _ = chowMul (chowTangent n) (chowMul (chowTangent n)
          (chowMul (segreCompleteInt n ds1) (segreCompleteInt n ds2))) := by
        congr 1
        rw [← chowMul_assoc, chowMul_comm (segreCompleteInt n ds1) (chowTangent n), chowMul_assoc]

-- ============================================================================
-- Section 5: Birational Invariance on Bl_p P^n
-- ============================================================================

private theorem blMul_zero_right {n : Nat} (α : BlChowClass n) :
    blMul α (blZero n) = blZero n := by
  cases α with | mk h e =>
  dsimp only [blMul, blZero]
  congr 1
  · exact chowMul_zero_right h
  · funext j
    have hz : finSumInt (m := j.1) (fun i =>
        e ⟨i.1, Nat.lt_trans i.2 j.2⟩ * (0 : Int)) = finSumInt (m := j.1) (fun _ => 0) :=
      finSumInt_congr (fun _ => Int.mul_zero _)
    rw [hz, finSumInt_const_zero]
    dsimp only [chowZero]
    simp

private theorem blAdd_zero {n : Nat} (α : BlChowClass n) :
    blAdd α (blZero n) = α := by
  cases α with | mk h e =>
  dsimp only [blAdd, blZero]
  congr 1
  · exact chowAdd_zero h
  · funext j; exact Int.add_zero _

private theorem blTwistE_zero (n : Nat) (m : Int) :
    blTwistE n m (blZero n) = blZero n := by
  dsimp only [blTwistE, blZero]
  congr 1
  · funext i
    dsimp only [chowZero, blSmul, chowSmul]
    have h1 : finSumInt (m := n + 1) (fun k =>
        (0 : Int) * (blMul { hPart := fun i => if i.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
          (blPow (blLinearEInv n m) k.1)).hPart i) = finSumInt (m := n + 1) (fun _ => 0) :=
      finSumInt_congr (fun _ => Int.zero_mul _)
    have h2 : finSumInt (m := n) (fun j =>
        (0 : Int) * (blMul { hPart := chowZero n, ePart := fun i => if i.1 = j.1 then 1 else 0 }
          (blPow (blLinearEInv n m) (j.1 + 1))).hPart i) = finSumInt (m := n) (fun _ => 0) :=
      finSumInt_congr (fun _ => Int.zero_mul _)
    rw [h1, h2, finSumInt_const_zero, finSumInt_const_zero, Int.add_zero]
  · funext i
    dsimp only [chowZero, blSmul, chowSmul]
    have h1 : finSumInt (m := n + 1) (fun k =>
        (0 : Int) * (blMul { hPart := fun i => if i.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
          (blPow (blLinearEInv n m) k.1)).ePart i) = finSumInt (m := n + 1) (fun _ => 0) :=
      finSumInt_congr (fun _ => Int.zero_mul _)
    have h2 : finSumInt (m := n) (fun j =>
        (0 : Int) * (blMul { hPart := chowZero n, ePart := fun i => if i.1 = j.1 then 1 else 0 }
          (blPow (blLinearEInv n m) (j.1 + 1))).ePart i) = finSumInt (m := n) (fun _ => 0) :=
      finSumInt_congr (fun _ => Int.zero_mul _)
    rw [h1, h2, finSumInt_const_zero, finSumInt_const_zero, Int.add_zero]

private theorem blPow_smul_E {n : Nat} (c : Int) (k : Nat) :
    blPow (blSmul c (blE n)) k =
      if k = 0 then blOne n
      else { hPart := chowZero n, ePart := fun j => if j.1 + 1 = k then c ^ k else 0 } := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [blPow]
    rw [ih]
    cases k with
    | zero =>
      simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
      dsimp only [blMul, blSmul, blE, blOne]
      congr 1
      · rw [show chowSmul c (chowZero n) = chowZero n from funext (fun _ => Int.mul_zero c)]
        exact chowMul_zero_left _
      · funext j
        dsimp only [chowSmul, chowZero, chowOne]
        have hz : finSumInt (m := j.1) (fun i =>
            (c * if i.1 = 0 then 1 else 0) * (0 : Int)) = finSumInt (m := j.1) (fun _ => 0) :=
          finSumInt_congr (fun _ => Int.mul_zero _)
        rw [hz, finSumInt_const_zero]
        by_cases hj : j.1 = 0
        · simp [hj, Int.pow_one]
        · simp [hj]
    | succ k' =>
      simp only [show k' + 1 ≠ 0 by omega, show k' + 1 + 1 ≠ 0 by omega, ite_false]
      dsimp only [blMul, blSmul, blE]
      congr 1
      · rw [show chowSmul c (chowZero n) = chowZero n from funext (fun _ => Int.mul_zero c)]
        exact chowMul_zero_left _
      · funext j
        dsimp only [chowSmul, chowZero]
        simp only [Int.mul_zero, Int.zero_mul, Int.zero_add]
        by_cases hj0 : j.1 = 0
        · have hne : j.1 + 1 ≠ k' + 1 + 1 := by omega
          rw [if_neg hne]
          have hsum : ∀ (z : Nat), z = 0 →
              finSumInt (m := z) (fun i =>
                (c * if i.1 = 0 then 1 else 0) *
                (if z - 1 - i.1 + 1 = k' + 1 then c ^ (k' + 1) else 0)) = 0 := by
            intro z hz; subst hz; exact finSumInt_zero _
          exact hsum j.1 hj0
        · have h0lt : 0 < j.1 := by omega
          have h : finSumInt (m := j.1) (fun i =>
              (c * if i.1 = 0 then (1 : Int) else 0) *
              (if j.1 - 1 - i.1 + 1 = k' + 1 then c ^ (k' + 1) else 0)) =
              finSumInt (m := j.1) (fun i =>
                if i.1 = 0 then c * (if j.1 - 1 - i.1 + 1 = k' + 1 then c ^ (k' + 1) else 0) else 0) :=
            finSumInt_congr (fun i => by
              by_cases hi : i.1 = 0
              · rw [if_pos hi, if_pos hi, Int.mul_one]
              · rw [if_neg hi, if_neg hi, Int.mul_zero, Int.zero_mul])
          rw [h, finSumInt_single_fn 0 _ h0lt]
          dsimp only
          have hsub : j.1 - 1 - 0 + 1 = j.1 := by omega
          rw [hsub]
          by_cases heq : j.1 = k' + 1
          · rw [if_pos heq, if_pos (show j.1 + 1 = k' + 1 + 1 by omega), Int.pow_succ c (k' + 1), Int.mul_comm]
          · rw [if_neg heq, if_neg (show j.1 + 1 ≠ k' + 1 + 1 by omega), Int.mul_zero]

private theorem blLinearEInv_eq (n : Nat) (m : Int) :
    blLinearEInv n m =
      { hPart := chowOne n, ePart := fun j => (-m) ^ (j.1 + 1) } := by
  unfold blLinearEInv blUnitInv
  have hnegR : blSub (blOne n) (blAdd (blOne n) (blSmul m (blE n))) = blSmul (-m) (blE n) := by
    dsimp only [blSub, blAdd, blOne, blSmul, blE]
    congr 1
    · funext k; dsimp only [chowSub, chowAdd, chowSmul, chowOne, chowZero]; simp
    · funext j; simp only [Int.zero_sub, Int.zero_add]; exact (Int.neg_mul _ _).symm
  dsimp only
  rw [hnegR]
  congr 1
  · funext k
    have h : finSumInt (m := n + 1) (fun j => (blPow (blSmul (-m) (blE n)) j.1).hPart k) =
        finSumInt (m := n + 1) (fun j => if j.1 = 0 then chowOne n k else 0) :=
      finSumInt_congr (fun j => by
        rw [blPow_smul_E]
        by_cases hj : j.1 = 0
        · rw [if_pos hj, if_pos hj]; rfl
        · rw [if_neg hj, if_neg hj]; rfl)
    rw [h, finSumInt_single, if_pos (Nat.zero_lt_succ n)]
  · funext k
    have h : finSumInt (m := n + 1) (fun j => (blPow (blSmul (-m) (blE n)) j.1).ePart k) =
        finSumInt (m := n + 1) (fun j => if j.1 = k.1 + 1 then (-m) ^ (k.1 + 1) else 0) :=
      finSumInt_congr (fun j => by
        rw [blPow_smul_E]
        by_cases hj0 : j.1 = 0
        · rw [if_pos hj0, if_neg (by omega)]; rfl
        · rw [if_neg hj0]
          dsimp only
          by_cases hjk : j.1 = k.1 + 1
          · rw [if_pos hjk, if_pos hjk.symm, hjk]
          · rw [if_neg hjk, if_neg (fun e => hjk e.symm)])
    rw [h, finSumInt_single, if_pos (Nat.succ_lt_succ k.2)]

private theorem bl_birational_point (n : Nat) (hn : 1 ≤ n) :
    blResidualSegre n 1 (blZero n) = segreCompleteInt n (List.replicate n 1) := by
  -- Step 1: Compute LHS = blResidualSegre n 1 (blZero n)
  have hLHS : blResidualSegre n 1 (blZero n) = chowPow (chowH n) n := by
    unfold blResidualSegre
    dsimp only
    rw [blTwistE_zero, blMul_zero_right, blAdd_zero, blLinearEInv_eq]
    have hsE : blMul (blSmul 1 (blE n)) { hPart := chowOne n, ePart := fun j => (-1 : Int) ^ (j.1 + 1) } =
        { hPart := chowZero n, ePart := fun j => (-1 : Int) ^ j.1 } := by
      dsimp only [blMul, blSmul, blE]
      congr 1
      · rw [show chowSmul 1 (chowZero n) = chowZero n from funext (fun _ => Int.mul_zero 1)]
        exact chowMul_zero_left _
      · funext j
        dsimp only [chowSmul, chowZero, chowOne]
        simp only [ite_true, Int.mul_zero, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
        by_cases hj0 : j.1 = 0
        · rw [if_pos hj0]
          have hsum : ∀ (z : Nat), z = 0 →
              finSumInt (m := z) (fun i =>
                (if i.1 = 0 then (1 : Int) else 0) * (-1 : Int) ^ (z - 1 - i.1 + 1)) = 0 := by
            intro z hz; subst hz; exact finSumInt_zero _
          rw [hsum j.1 hj0, hj0]; rfl
        · rw [if_neg hj0, Int.zero_add]
          have h0lt : 0 < j.1 := by omega
          have h : finSumInt (m := j.1) (fun i =>
              (if i.1 = 0 then (1 : Int) else 0) * (-1 : Int) ^ (j.1 - 1 - i.1 + 1)) =
              finSumInt (m := j.1) (fun i =>
                if i.1 = 0 then (-1 : Int) ^ (j.1 - 1 - i.1 + 1) else 0) :=
            finSumInt_congr (fun i => by
              by_cases hi : i.1 = 0
              · rw [if_pos hi, if_pos hi, Int.one_mul]
              · rw [if_neg hi, if_neg hi, Int.zero_mul])
          rw [h, finSumInt_single_fn 0 _ h0lt]
          dsimp only
          have hsub : j.1 - 1 - 0 + 1 = j.1 := by omega
          rw [hsub]
    rw [hsE]
    cases n with
    | zero => omega
    | succ m =>
      funext k
      dsimp only [blPushforward, chowZero]
      rw [chowPow_H]
      by_cases hk : k.1 = m + 1
      · rw [if_pos hk, if_pos hk, Int.zero_add]
        have hsq : (-1 : Int) ^ m * (-1 : Int) ^ m = 1 := by
          clear hk k hn hsE
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Int.pow_succ]
            have : (-1 : Int) ^ m * -1 * ((-1 : Int) ^ m * -1) = ((-1 : Int) ^ m * (-1 : Int) ^ m) * ((-1) * (-1)) := by
              rw [Int.mul_assoc, Int.mul_left_comm (-1 : Int) ((-1 : Int) ^ m), ← Int.mul_assoc]
            rw [this, ih]; rfl
        exact hsq
      · rw [if_neg hk, if_neg hk]
  -- Step 2: Compute RHS = segreCompleteInt n (List.replicate n 1) = chowPow (chowH n) n
  have hRHS : segreCompleteInt n (List.replicate n 1) = chowPow (chowH n) n := by
    have hgen : ∀ m : Nat, segreCompleteInt n (List.replicate m 1) =
        chowMul (chowPow (chowH n) m) (chowPow (chowLinearInv n 1) m) := by
      intro m
      induction m with
      | zero =>
        simp only [List.replicate, segreCompleteInt, chowPow]
        rw [chowMul_one_left]
      | succ m ih =>
        simp only [List.replicate, segreCompleteInt, chowPow]
        rw [ih]
        unfold segreHypersurface
        rw [chowMul_smul_left]
        have hsmul1 : chowSmul (1 : Int) (chowMul (chowH n) (chowLinearInv n 1)) =
            chowMul (chowH n) (chowLinearInv n 1) := by
          funext k; exact Int.one_mul _
        rw [hsmul1, chowMul_assoc, ← chowMul_assoc (chowLinearInv n 1),
          chowMul_comm (chowLinearInv n 1) (chowPow (chowH n) m),
          chowMul_assoc, ← chowMul_assoc (chowH n)]
    rw [hgen n]
    funext k
    unfold chowMul
    have hterm : finSumInt (m := k.1 + 1) (fun j =>
        chowPow (chowH n) n ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ *
        chowPow (chowLinearInv n 1) n ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩) =
        finSumInt (m := k.1 + 1) (fun j =>
          if j.1 = n then chowPow (chowLinearInv n 1) n ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩ else 0) :=
      finSumInt_congr (fun j => by
        rw [chowPow_H]
        by_cases hj : j.1 = n
        · rw [if_pos hj, if_pos hj, Int.one_mul]
        · rw [if_neg hj, if_neg hj, Int.zero_mul])
    rw [hterm, chowPow_H]
    by_cases hkn : k.1 = n
    · rw [if_pos hkn]
      have hnlt : n < k.1 + 1 := by omega
      rw [finSumInt_single_fn n _ hnlt]
      have h0 : (⟨k.1 - n, Nat.lt_of_le_of_lt (Nat.sub_le k.1 n) k.2⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h0]
      have hpow0 : ∀ m : Nat, chowPow (chowLinearInv n 1) m ⟨0, Nat.zero_lt_succ n⟩ = 1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          dsimp only [chowPow]
          unfold chowMul
          rw [finSumInt_succ_front, finSumInt_zero, Int.add_zero]
          have h0eq : (⟨0 - 0, Nat.lt_of_le_of_lt (Nat.sub_le 0 0) (Nat.zero_lt_succ n)⟩ : Fin (n + 1)) =
              ⟨0, Nat.zero_lt_succ n⟩ := rfl
          rw [h0eq, ihm, chowLinearInv_coeff]; rfl
      exact hpow0 n
    · rw [if_neg hkn]
      have hz : finSumInt (m := k.1 + 1) (fun j =>
          if j.1 = n then chowPow (chowLinearInv n 1) n ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩ else 0) =
          finSumInt (m := k.1 + 1) (fun _ => 0) :=
        finSumInt_congr (fun j => by
          have hne : j.1 ≠ n := by omega
          rw [if_neg hne])
      rw [hz, finSumInt_const_zero]
  rw [hLHS, hRHS]

-- ============================================================================
-- Section 6: Concrete Counterexamples & CSM / Milnor-Class Verification
-- ============================================================================

private theorem segreCompleteInt_two_coeff (n : Nat) (d1 d2 : Int) (k : Fin (n + 1)) :
    segreCompleteInt n [d1, d2] k =
      finSumInt (m := k.1 + 1) (fun j =>
        (if j.1 = 0 then 0 else d1 * (-d1) ^ (j.1 - 1)) *
        (if k.1 - j.1 = 0 then 0 else d2 * (-d2) ^ (k.1 - j.1 - 1))) := by
  dsimp only [segreCompleteInt]
  rw [chowMul_one_right]
  unfold chowMul
  exact finSumInt_congr (fun j => by rw [segreHypersurface_coeff, segreHypersurface_coeff])

private theorem part2_two_lines_P3 :
    let sL := segreCompleteInt 3 [1, 1]
    let sSkew := chowAdd sL sL
    let sInt := segreCompleteInt 3 [1, 2]
    sSkew ≠ sInt ∧
    ¬ ∃ F : ChowClass 3 → ChowClass 3 → ChowClass 3, F sL sL = sSkew ∧ F sL sL = sInt := by
  dsimp only
  have hL : chowAdd (segreCompleteInt 3 [1, 1]) (segreCompleteInt 3 [1, 1]) ⟨3, by decide⟩ = -4 := by
    dsimp only [chowAdd]
    rw [segreCompleteInt_two_coeff]
    simp only [finSumInt_succ_front, finSumInt_zero]
    rfl
  have hR : segreCompleteInt 3 [1, 2] ⟨3, by decide⟩ = -6 := by
    rw [segreCompleteInt_two_coeff]
    simp only [finSumInt_succ_front, finSumInt_zero]
    rfl
  have hne : chowAdd (segreCompleteInt 3 [1, 1]) (segreCompleteInt 3 [1, 1]) ≠ segreCompleteInt 3 [1, 2] := by
    intro h
    have h3 := congrFun h ⟨3, by decide⟩
    rw [hL, hR] at h3
    exact absurd h3 (by decide)
  exact ⟨hne, fun ⟨F, h1, h2⟩ => hne (h1.symm.trans h2)⟩

private theorem blResidualSegre_fast (n : Nat) (m : Int) (sTil : BlChowClass n) :
    blResidualSegre n m sTil =
      let invE : BlChowClass n := { hPart := chowOne n, ePart := fun j => (-m) ^ (j.1 + 1) }
      let sE := blMul (blSmul m (blE n)) invE
      let tw : BlChowClass n :=
        { hPart := fun i =>
            finSumInt (m := n + 1) (fun k =>
              sTil.hPart k * (blMul { hPart := fun r => if r.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
                (blPow invE k.1)).hPart i) +
            finSumInt (m := n) (fun j =>
              sTil.ePart j * (blMul { hPart := chowZero n, ePart := fun r => if r.1 = j.1 then 1 else 0 }
                (blPow invE (j.1 + 1))).hPart i),
          ePart := fun i =>
            finSumInt (m := n + 1) (fun k =>
              sTil.hPart k * (blMul { hPart := fun r => if r.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
                (blPow invE k.1)).ePart i) +
            finSumInt (m := n) (fun j =>
              sTil.ePart j * (blMul { hPart := chowZero n, ePart := fun r => if r.1 = j.1 then 1 else 0 }
                (blPow invE (j.1 + 1))).ePart i) }
      blPushforward (blAdd sE (blMul invE tw)) := by
  unfold blResidualSegre blTwistE
  rw [blLinearEInv_eq]
  rfl

private theorem blResidualSegre_strictLine (n : Nat) (hn : 2 ≤ n) (m c : Int) :
    blResidualSegre n m (blSmul c (strictLineSegre n)) =
      let invE : BlChowClass n := { hPart := chowOne n, ePart := fun j => (-m) ^ (j.1 + 1) }
      let sE := blMul (blSmul m (blE n)) invE
      let hOnly := blSmul c (blMul { hPart := fun r => if r.1 = n - 1 then 1 else 0, ePart := fun _ => 0 }
        (blPow invE (n - 1)))
      let eOnly := blSmul (c * (-1 : Int) ^ (n - 1))
        (blMul { hPart := chowZero n, ePart := fun r => if r.1 = n - 2 then 1 else 0 }
          (blPow invE (n - 1)))
      blPushforward (blAdd sE (blMul invE (blAdd hOnly eOnly))) := by
  rw [blResidualSegre_fast]
  dsimp only
  congr 1
  congr 1
  congr 1
  cases n with
  | zero => omega
  | succ n' =>
    cases n' with
    | zero => omega
    | succ p =>
      dsimp only [blAdd, blSmul, strictLineSegre, chowSmul, chowAdd]
      congr 1
      · funext i
        have hh : finSumInt (m := p + 2 + 1) (fun k =>
            (c * if k.1 + 1 = p + 2 then (1 : Int) else 0) *
            (blMul { hPart := fun r => if r.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
              (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } k.1)).hPart i) =
            c * (blMul { hPart := fun r => if r.1 = p + 1 then 1 else 0, ePart := fun _ => 0 }
              (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (p + 1))).hPart i := by
          have h1 : finSumInt (m := p + 2 + 1) (fun k =>
              (c * if k.1 + 1 = p + 2 then (1 : Int) else 0) *
              (blMul { hPart := fun r => if r.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
                (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } k.1)).hPart i) =
              finSumInt (m := p + 2 + 1) (fun k =>
                if k.1 = p + 1 then c * (blMul { hPart := fun r => if r.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
                  (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } k.1)).hPart i else 0) :=
            finSumInt_congr (fun k => by
              by_cases hk : k.1 = p + 1
              · rw [if_pos hk, if_pos (by omega), Int.mul_one]
              · rw [if_neg hk, if_neg (by omega), Int.mul_zero, Int.zero_mul])
          rw [h1, finSumInt_single_fn (p + 1) _ (by omega)]
        have he : finSumInt (m := p + 2) (fun j =>
            (c * if j.1 + 2 = p + 2 then (-1 : Int) ^ (p + 2 - 1) else 0) *
            (blMul { hPart := chowZero (p + 2), ePart := fun r => if r.1 = j.1 then 1 else 0 }
              (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (j.1 + 1))).hPart i) =
            (c * (-1 : Int) ^ (p + 1)) *
            (blMul { hPart := chowZero (p + 2), ePart := fun r => if r.1 = p then 1 else 0 }
              (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (p + 1))).hPart i := by
          have h1 : finSumInt (m := p + 2) (fun j =>
              (c * if j.1 + 2 = p + 2 then (-1 : Int) ^ (p + 2 - 1) else 0) *
              (blMul { hPart := chowZero (p + 2), ePart := fun r => if r.1 = j.1 then 1 else 0 }
                (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (j.1 + 1))).hPart i) =
              finSumInt (m := p + 2) (fun j =>
                if j.1 = p then (c * (-1 : Int) ^ (p + 1)) *
                  (blMul { hPart := chowZero (p + 2), ePart := fun r => if r.1 = j.1 then 1 else 0 }
                    (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (j.1 + 1))).hPart i else 0) :=
            finSumInt_congr (fun j => by
              by_cases hj : j.1 = p
              · rw [if_pos hj, if_pos (by omega)]; rfl
              · rw [if_neg hj, if_neg (by omega), Int.mul_zero, Int.zero_mul])
          rw [h1, finSumInt_single_fn p _ (by omega)]
        rw [hh, he]; rfl
      · funext i
        have hh : finSumInt (m := p + 2 + 1) (fun k =>
            (c * if k.1 + 1 = p + 2 then (1 : Int) else 0) *
            (blMul { hPart := fun r => if r.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
              (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } k.1)).ePart i) =
            c * (blMul { hPart := fun r => if r.1 = p + 1 then 1 else 0, ePart := fun _ => 0 }
              (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (p + 1))).ePart i := by
          have h1 : finSumInt (m := p + 2 + 1) (fun k =>
              (c * if k.1 + 1 = p + 2 then (1 : Int) else 0) *
              (blMul { hPart := fun r => if r.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
                (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } k.1)).ePart i) =
              finSumInt (m := p + 2 + 1) (fun k =>
                if k.1 = p + 1 then c * (blMul { hPart := fun r => if r.1 = k.1 then 1 else 0, ePart := fun _ => 0 }
                  (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } k.1)).ePart i else 0) :=
            finSumInt_congr (fun k => by
              by_cases hk : k.1 = p + 1
              · rw [if_pos hk, if_pos (by omega), Int.mul_one]
              · rw [if_neg hk, if_neg (by omega), Int.mul_zero, Int.zero_mul])
          rw [h1, finSumInt_single_fn (p + 1) _ (by omega)]
        have he : finSumInt (m := p + 2) (fun j =>
            (c * if j.1 + 2 = p + 2 then (-1 : Int) ^ (p + 2 - 1) else 0) *
            (blMul { hPart := chowZero (p + 2), ePart := fun r => if r.1 = j.1 then 1 else 0 }
              (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (j.1 + 1))).ePart i) =
            (c * (-1 : Int) ^ (p + 1)) *
            (blMul { hPart := chowZero (p + 2), ePart := fun r => if r.1 = p then 1 else 0 }
              (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (p + 1))).ePart i := by
          have h1 : finSumInt (m := p + 2) (fun j =>
              (c * if j.1 + 2 = p + 2 then (-1 : Int) ^ (p + 2 - 1) else 0) *
              (blMul { hPart := chowZero (p + 2), ePart := fun r => if r.1 = j.1 then 1 else 0 }
                (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (j.1 + 1))).ePart i) =
              finSumInt (m := p + 2) (fun j =>
                if j.1 = p then (c * (-1 : Int) ^ (p + 1)) *
                  (blMul { hPart := chowZero (p + 2), ePart := fun r => if r.1 = j.1 then 1 else 0 }
                    (blPow { hPart := chowOne (p + 2), ePart := fun j => (-m) ^ (j.1 + 1) } (j.1 + 1))).ePart i else 0) :=
            finSumInt_congr (fun j => by
              by_cases hj : j.1 = p
              · rw [if_pos hj, if_pos (by omega)]; rfl
              · rw [if_neg hj, if_neg (by omega), Int.mul_zero, Int.zero_mul])
          rw [h1, finSumInt_single_fn p _ (by omega)]
        rw [hh, he]; rfl

private theorem part3a_leobeth_P2 :
    let sL1 := segreHypersurface 2 1
    let sPt := segreCompleteInt 2 [1, 1]
    let sUnion := segreHypersurface 2 2
    sUnion ≠ naiveIE sL1 sL1 sPt ∧
    sUnion ⟨2, by decide⟩ = -4 ∧
    naiveIE sL1 sL1 sPt ⟨2, by decide⟩ = -3 ∧
    blResidualSegre 2 2 (blSmul 2 (strictLineSegre 2)) = sUnion := by
  dsimp only
  have hu2 : segreHypersurface 2 2 ⟨2, by decide⟩ = -4 := by
    rw [segreHypersurface_coeff]; rfl
  have hie2 : naiveIE (segreHypersurface 2 1) (segreHypersurface 2 1) (segreCompleteInt 2 [1, 1])
      ⟨2, by decide⟩ = -3 := by
    dsimp only [naiveIE, chowSub, chowAdd]
    rw [segreHypersurface_coeff, segreCompleteInt_two_coeff]
    simp only [finSumInt_succ_front, finSumInt_zero]
    rfl
  have hne : segreHypersurface 2 2 ≠
      naiveIE (segreHypersurface 2 1) (segreHypersurface 2 1) (segreCompleteInt 2 [1, 1]) := by
    intro h
    have h2 := congrFun h ⟨2, by decide⟩
    rw [hu2, hie2] at h2
    exact absurd h2 (by decide)
  have hbl : blResidualSegre 2 2 (blSmul 2 (strictLineSegre 2)) = segreHypersurface 2 2 := by
    rw [blResidualSegre_strictLine 2 (by omega) 2 2]
    funext ⟨k, hk⟩
    rw [segreHypersurface_coeff]
    match k, hk with
    | 0, _ =>
      simp only [blPushforward, blAdd, blMul, blSmul, blE, blOne, blPow,
        chowAdd, chowMul, chowOne, chowZero, chowSmul, finSumInt_succ_front, finSumInt_zero]
      rfl
    | 1, _ =>
      simp only [blPushforward, blAdd, blMul, blSmul, blE, blOne, blPow,
        chowAdd, chowMul, chowOne, chowZero, chowSmul, finSumInt_succ_front, finSumInt_zero]
      rfl
    | 2, _ =>
      simp only [blPushforward, blAdd, blMul, blSmul, blE, blOne, blPow,
        chowAdd, chowMul, chowOne, chowZero, chowSmul, finSumInt_succ_front, finSumInt_zero]
      rfl
  exact ⟨hne, hu2, hie2, hbl⟩

private theorem bl3_val :
    blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) =
      fun k => if k.1 = 2 then 3 else if k.1 = 3 then -10 else 0 := by
  rw [blResidualSegre_strictLine 3 (by omega) 2 3]
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    simp only [blPushforward, blAdd, blMul, blSmul, blE, blOne, blPow,
      chowAdd, chowMul, chowOne, chowZero, chowSmul, finSumInt_succ_front, finSumInt_zero]
    rfl
  | 1, _ =>
    simp only [blPushforward, blAdd, blMul, blSmul, blE, blOne, blPow,
      chowAdd, chowMul, chowOne, chowZero, chowSmul, finSumInt_succ_front, finSumInt_zero]
    rfl
  | 2, _ =>
    simp only [blPushforward, blAdd, blMul, blSmul, blE, blOne, blPow,
      chowAdd, chowMul, chowOne, chowZero, chowSmul, finSumInt_succ_front, finSumInt_zero]
    rfl
  | 3, _ =>
    simp only [blPushforward, blAdd, blMul, blSmul, blE, blOne, blPow,
      chowAdd, chowMul, chowOne, chowZero, chowSmul, finSumInt_succ_front, finSumInt_zero]
    rfl

private theorem part4_three_lines_P3 :
    let sCoplanar := segreCompleteInt 3 [1, 3]
    let sNonCoplanar := blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3))
    sCoplanar ≠ sNonCoplanar ∧
    sCoplanar ⟨2, by decide⟩ = 3 ∧ sCoplanar ⟨3, by decide⟩ = -12 ∧
    sNonCoplanar ⟨2, by decide⟩ = 3 ∧ sNonCoplanar ⟨3, by decide⟩ = -10 ∧
    virtualEuler sCoplanar = 0 ∧ virtualEuler sNonCoplanar = 2 := by
  dsimp only
  have hc2 : segreCompleteInt 3 [1, 3] ⟨2, by decide⟩ = 3 := by
    rw [segreCompleteInt_two_coeff]; simp only [finSumInt_succ_front, finSumInt_zero]; rfl
  have hc3 : segreCompleteInt 3 [1, 3] ⟨3, by decide⟩ = -12 := by
    rw [segreCompleteInt_two_coeff]; simp only [finSumInt_succ_front, finSumInt_zero]; rfl
  have hn2 : blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) ⟨2, by decide⟩ = 3 := by
    rw [bl3_val]; rfl
  have hn3 : blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) ⟨3, by decide⟩ = -10 := by
    rw [bl3_val]; rfl
  have hvc : virtualEuler (segreCompleteInt 3 [1, 3]) = 0 := by
    dsimp only [virtualEuler, fultonClass, chowTangent, chowPow, chowMul, chowAdd, chowOne, chowH]
    simp only [segreCompleteInt_two_coeff, finSumInt_succ_front, finSumInt_zero]
    rfl
  have hvn : virtualEuler (blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3))) = 2 := by
    rw [bl3_val]
    dsimp only [virtualEuler, fultonClass, chowTangent, chowPow, chowMul, chowAdd, chowOne, chowH]
    simp only [finSumInt_succ_front, finSumInt_zero]
    rfl
  have hne : segreCompleteInt 3 [1, 3] ≠ blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) := by
    intro h
    have h3 := congrFun h ⟨3, by decide⟩
    rw [hc3, hn3] at h3
    exact absurd h3 (by decide)
  exact ⟨hne, hc2, hc3, hn2, hn3, hvc, hvn⟩

private theorem part8_csm_milnor_P2 :
    let sL2 := segreHypersurface 2 1
    let sPt2 := segreCompleteInt 2 [1, 1]
    let csm2 := naiveIE (fultonClass sL2) (fultonClass sL2) (fultonClass sPt2)
    let cF2 := fultonClass (segreHypersurface 2 2)
    csm2 ⟨2, by decide⟩ = 3 ∧
    cF2 ⟨2, by decide⟩ = 2 ∧
    chowSub csm2 cF2 = sPt2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [naiveIE, chowSub, chowAdd, fultonClass, chowTangent, chowPow, chowMul, chowOne, chowH]
    simp only [segreHypersurface_coeff, segreCompleteInt_two_coeff, finSumInt_succ_front, finSumInt_zero]
    rfl
  · dsimp only [fultonClass, chowTangent, chowPow, chowMul, chowAdd, chowOne, chowH]
    simp only [segreHypersurface_coeff, finSumInt_succ_front, finSumInt_zero]
    rfl
  · funext ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      dsimp only [naiveIE, chowSub, chowAdd, fultonClass, chowTangent, chowPow, chowMul, chowOne, chowH]
      simp only [segreHypersurface_coeff, segreCompleteInt_two_coeff, finSumInt_succ_front, finSumInt_zero]
      rfl
    | 1, _ =>
      dsimp only [naiveIE, chowSub, chowAdd, fultonClass, chowTangent, chowPow, chowMul, chowOne, chowH]
      simp only [segreHypersurface_coeff, segreCompleteInt_two_coeff, finSumInt_succ_front, finSumInt_zero]
      rfl
    | 2, _ =>
      dsimp only [naiveIE, chowSub, chowAdd, fultonClass, chowTangent, chowPow, chowMul, chowOne, chowH]
      simp only [segreHypersurface_coeff, segreCompleteInt_two_coeff, finSumInt_succ_front, finSumInt_zero]
      rfl

end OMA.P_mo_250782

-- ============================================================================
-- Section 7: Final Assembly
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_250782.main :=
  ⟨fun n α β γ d d1 d2 =>
     ⟨OMA.P_mo_250782.chowMul_comm α β,
      OMA.P_mo_250782.chowMul_assoc α β γ,
      OMA.P_mo_250782.chowMul_one_left α,
      OMA.P_mo_250782.chowMul_linear_inv n d,
      OMA.P_mo_250782.chowTwist_zero n α,
      OMA.P_mo_250782.chowTwist_comp n d1 d2 α,
      OMA.P_mo_250782.chowTwist_mul n d α β⟩,
   OMA.P_mo_250782.part2_two_lines_P3,
   OMA.P_mo_250782.part3a_leobeth_P2,
   OMA.P_mo_250782.hypersurface_ie_discrepancy,
   OMA.P_mo_250782.part4_three_lines_P3,
   OMA.P_mo_250782.aluffi_residual_hypersurface,
   OMA.P_mo_250782.splayed_completeInt,
   OMA.P_mo_250782.bl_birational_point,
   OMA.P_mo_250782.part8_csm_milnor_P2⟩
