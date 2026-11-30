import OMAStatements.S_oeis_a400701

open OMA.S_oeis_a400701
open Finset

private def polygon (l n x y : ℤ) : Prop :=
  -n ≤ y ∧ y ≤ n ∧ y - n ≤ x ∧ -2*y-n ≤ x ∧ x ≤ l-1-2*y+n ∧ x ≤ l-1+y+n ∧
  1-n ≤ 2*x+y ∧ 2*x+y ≤ 2*(l-1)+n-1

set_option maxHeartbeats 0 in
private theorem polygon_step (l n x y : ℤ) (hl : 2 ≤ l) (hn : 1 ≤ n) :
    polygon l (n+1) x y ↔ polygon l n x y ∨ twoNeighbors (polygon l n) x y := by
  constructor
  · intro h
    by_cases hp : polygon l n x y
    · exact Or.inl hp
    right
    unfold twoNeighbors
    have hb : y < -n ∨ n < y ∨ x < y-n ∨ x < -2*y-n ∨
        l-1-2*y+n < x ∨ l-1+y+n < x ∨ 2*x+y < 1-n ∨
        2*(l-1)+n-1 < 2*x+y := by
      unfold polygon at hp
      omega
    rcases hb with h₀ | h₁ | h₂ | h₃ | h₄ | h₅ | h₆ | h₇
    · have hs : polygon l n x (y+1) ∧ polygon l n (x-1) (y+1) := by
        unfold polygon at h ⊢
        omega
      obtain ⟨hd, he⟩ := hs
      exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hd, Or.inl (he)⟩))))
    · have hs : polygon l n x (y-1) ∧ polygon l n (x+1) (y-1) := by
        unfold polygon at h ⊢
        omega
      obtain ⟨hc, hf⟩ := hs
      exact Or.inr (Or.inr (Or.inl (⟨hc, Or.inr (Or.inr (hf))⟩)))
    · have hs : polygon l n (x+1) (y-1) ∧ (polygon l n (x+1) y ∨ polygon l n x (y-1)) := by
        unfold polygon at h ⊢
        omega
      rcases hs with ⟨hf, hb | hc⟩
      · exact Or.inr (Or.inl (⟨hb, Or.inr (Or.inr (Or.inr (hf)))⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨hc, Or.inr (Or.inr (hf))⟩)))
    · have hs : polygon l n x (y+1) ∧ (polygon l n (x+1) y ∨ polygon l n (x-1) (y+1)) := by
        unfold polygon at h ⊢
        omega
      rcases hs with ⟨hd, hb | he⟩
      · exact Or.inr (Or.inl (⟨hb, Or.inr (Or.inl (hd))⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hd, Or.inl (he)⟩))))
    · have hs : polygon l n x (y-1) ∧ (polygon l n (x-1) y ∨ polygon l n (x+1) (y-1)) := by
        unfold polygon at h ⊢
        omega
      rcases hs with ⟨hc, ha | hf⟩
      · exact Or.inl (⟨ha, Or.inr (Or.inl (hc))⟩)
      · exact Or.inr (Or.inr (Or.inl (⟨hc, Or.inr (Or.inr (hf))⟩)))
    · have hs : polygon l n (x-1) (y+1) ∧ (polygon l n (x-1) y ∨ polygon l n x (y+1)) := by
        unfold polygon at h ⊢
        omega
      rcases hs with ⟨he, ha | hd⟩
      · exact Or.inl (⟨ha, Or.inr (Or.inr (Or.inr (Or.inl (he))))⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hd, Or.inl (he)⟩))))
    · have hs : polygon l n (x+1) y ∧ (polygon l n x (y+1) ∨ polygon l n (x+1) (y-1)) := by
        unfold polygon at h ⊢
        omega
      rcases hs with ⟨hb, hd | hf⟩
      · exact Or.inr (Or.inl (⟨hb, Or.inr (Or.inl (hd))⟩))
      · exact Or.inr (Or.inl (⟨hb, Or.inr (Or.inr (Or.inr (hf)))⟩))
    · have hs : polygon l n (x-1) y ∧ (polygon l n x (y-1) ∨ polygon l n (x-1) (y+1)) := by
        unfold polygon at h ⊢
        omega
      rcases hs with ⟨ha, hc | he⟩
      · exact Or.inl (⟨ha, Or.inr (Or.inl (hc))⟩)
      · exact Or.inl (⟨ha, Or.inr (Or.inr (Or.inr (Or.inl (he))))⟩)
  · rintro (h | h)
    · unfold polygon at *
      omega
    · unfold twoNeighbors at h
      rcases h with ⟨ha, hb | hc | hd | he | hf⟩ | ⟨hb, hc | hd | he | hf⟩ |
        ⟨hc, hd | he | hf⟩ | ⟨hd, he | hf⟩ | ⟨he, hf⟩ <;>
        unfold polygon at * <;> omega

set_option maxHeartbeats 0 in
private theorem polygon_one (l : ℕ) (hl : 2 ≤ l) (x y : ℤ) :
    occupied l 1 x y ↔ polygon l 1 x y := by
  simp only [occupied, twoNeighbors, polygon]
  omega

private theorem occupied_iff (l n : ℕ) (hl : 2 ≤ l) (hn : 0 < n) (x y : ℤ) :
    occupied l n x y ↔ polygon l n x y := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact polygon_one l hl x y
    · have he : occupied l n = polygon l n := by
        funext x y
        exact propext (ih (by omega) x y)
      rw [occupied, he, Nat.cast_succ]
      exact (polygon_step l n x y (by omega) (by omega)).symm

private def lower (n y : ℤ) : ℤ := max (y-n) ((2-n-y)/2)

private theorem polygon_row (l n x y : ℤ) (hy : 0 ≤ y) (hy2 : y ≤ n) :
    polygon l n x y ↔ lower n y ≤ x ∧ x ≤ l-1-y-lower n y := by
  unfold polygon lower
  omega

private theorem polygon_reflect (l n x y : ℤ) :
    polygon l n x (-y) ↔ polygon l n (x-y) y := by
  unfold polygon
  omega

private noncomputable def rowCount (l n : ℕ) (y : ℤ) : ℕ := by
  classical
  exact ((Icc (-(n : ℤ)) (l+n : ℤ)).filter fun x => occupied l n x y).card

private theorem row_formula (l n y : ℕ) (hl : 2 ≤ l) (hn : 0 < n) (hy : y ≤ n) :
    rowCount l n y = ((l : ℤ) - y - 2*lower n y).toNat := by
  classical
  unfold rowCount
  have he : (Icc (-(n : ℤ)) (l+n : ℤ)).filter (fun x => occupied l n x (y : ℤ)) =
      Icc (lower n y) ((l : ℤ)-1-y-lower n y) := by
    ext x
    simp only [mem_filter, mem_Icc, occupied_iff l n hl hn, polygon_row _ _ _ _ (by omega : 0 ≤ (y : ℤ)) (by omega : (y : ℤ) ≤ n)]
    unfold lower
    omega
  rw [he, Int.card_Icc]
  congr 1
  ring

private theorem row_symm (l n y : ℕ) (hl : 2 ≤ l) (hn : 0 < n) (hy : y ≤ n) :
    rowCount l n (-(y : ℤ)) = rowCount l n y := by
  classical
  unfold rowCount
  have he : (Icc (-(n : ℤ)) (l+n : ℤ)).filter (fun x => occupied l n x (-(y : ℤ))) =
      Icc (lower n y + y) ((l : ℤ)-1-lower n y) := by
    ext x
    simp only [mem_filter, mem_Icc, occupied_iff l n hl hn, polygon_reflect,
      polygon_row _ _ _ _ (by omega : 0 ≤ (y : ℤ)) (by omega : (y : ℤ) ≤ n)]
    unfold lower
    omega
  rw [he, Int.card_Icc]
  rw [show (Icc (-(n : ℤ)) (l+n : ℤ)).filter (fun x => occupied l n x (y : ℤ)) =
      Icc (lower n y) ((l : ℤ)-1-y-lower n y) by
    ext x
    simp only [mem_filter, mem_Icc, occupied_iff l n hl hn, polygon_row _ _ _ _ (by omega : 0 ≤ (y : ℤ)) (by omega : (y : ℤ) ≤ n)]
    unfold lower
    omega, Int.card_Icc]
  congr 1
  ring

private theorem sum_rows (l n : ℕ) :
    pointCount l n = ∑ y ∈ Icc (-(n : ℤ)) (n : ℤ), rowCount l n y := by
  classical
  simp only [pointCount, rowCount, card_filter]
  exact sum_product_right _ _ _

private def extra (n : ℕ) (y : ℤ) : ℕ :=
  if y.natAbs ≤ (2*n+1)/3 then 3
  else if y.natAbs = (2*n+1)/3 + 1 then (2*n+1)%3 + 1 else 0

private theorem difference_pos (n y : ℕ) (hn : 1 < n) (hy : y ≤ n) :
    rowCount 5 n y = rowCount 2 n y + extra n (y : ℤ) := by
  rw [row_formula _ _ _ (by decide) (by omega) hy, row_formula _ _ _ (by decide) (by omega) hy]
  simp only [extra, Int.natAbs_natCast]
  unfold lower
  have hc : ((2*n+1)/3 : ℕ) * 3 + (2*n+1)%3 = 2*n+1 := by omega
  rcases le_total ((y : ℤ)-n) ((2-(n : ℤ)-y)/2) with h | h
  · rw [max_eq_right h]
    have hy' : y ≤ (2*n+1)/3 := by omega
    simp only [if_pos hy']
    omega
  · rw [max_eq_left h]
    by_cases h₁ : y ≤ (2*n+1)/3
    · simp only [if_pos h₁]
      omega
    · by_cases h₂ : y = (2*n+1)/3 + 1
      · simp only [if_neg h₁, if_pos h₂]
        omega
      · simp only [if_neg h₁, if_neg h₂]
        omega

private theorem difference (n : ℕ) (y : ℤ) (hn : 1 < n)
    (hy : y ∈ Icc (-(n : ℤ)) (n : ℤ)) :
    rowCount 5 n y = rowCount 2 n y + extra n y := by
  simp only [mem_Icc] at hy
  cases y with
  | ofNat y =>
    change -(n : ℤ) ≤ (y : ℤ) ∧ (y : ℤ) ≤ (n : ℤ) at hy
    exact difference_pos n y hn (by omega)
  | negSucc y =>
    change rowCount 5 n (-((y+1 : ℕ) : ℤ)) =
      rowCount 2 n (-((y+1 : ℕ) : ℤ)) + extra n (-((y+1 : ℕ) : ℤ))
    rw [row_symm _ _ _ (by decide) (by omega) (by omega),
      row_symm _ _ _ (by decide) (by omega) (by omega)]
    simpa only [extra, Int.natAbs_neg] using difference_pos n (y+1) hn (by omega)

private theorem sum_extra (n : ℕ) (hn : 1 < n) :
    ∑ y ∈ Icc (-(n : ℤ)) (n : ℤ), extra n y = 4*n+7 := by
  let h : ℕ := (2*n+1)/3
  let r : ℕ := (2*n+1)%3
  have hh : 3*h+r = 2*n+1 := by dsimp [h,r]; omega
  have hh' : h+1 ≤ n := by dsimp [h]; omega
  have hr : r < 3 := by dsimp [r]; omega
  have hsplit : ∀ y : ℤ,
      extra n y = (if y.natAbs ≤ h then 3 else 0) + (if y.natAbs = h+1 then r+1 else 0) := by
    intro y
    unfold extra
    change (if y.natAbs ≤ h then 3 else if y.natAbs = h+1 then r+1 else 0) = _
    split <;> split <;> simp_all <;> omega
  simp_rw [hsplit, sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hcenter : (Icc (-(n : ℤ)) (n : ℤ)).filter (fun y => y.natAbs ≤ h) =
      Icc (-(h : ℤ)) (h : ℤ) := by
    ext y
    simp only [mem_filter, mem_Icc]
    cases y <;> omega
  have hedge : (Icc (-(n : ℤ)) (n : ℤ)).filter (fun y => y.natAbs = h+1) =
      {-(h : ℤ)-1, (h : ℤ)+1} := by
    ext y
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    cases y <;> omega
  rw [hcenter, hedge, Int.card_Icc, card_insert_of_notMem (by simp; omega), card_singleton]
  have hcard : ((h : ℤ)+1 - -(h : ℤ)).toNat = 2*h+1 := by
    have he : (h : ℤ)+1 - -(h : ℤ) = ((2*h+1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, Int.toNat_natCast]
  rw [hcard]
  change (2*h+1)*3 + 2*(r+1) = 4*n+7
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a400701.main := by
  intro n hn
  rw [sum_rows, sum_rows]
  calc
    _ = ∑ y ∈ Icc (-(n : ℤ)) (n : ℤ), (rowCount 2 n y + extra n y) :=
      sum_congr rfl (fun y hy => difference n y hn hy)
    _ = _ := by rw [sum_add_distrib, sum_extra n hn]; omega
