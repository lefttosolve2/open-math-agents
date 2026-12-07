import OMAStatements.S_mo_272454
import Mathlib

open OMA.S_mo_272454
open scoped BigOperators

private def shiftLin (a b : ℤ) (x y : ℕ) : ℤ :=
  -(b : ℤ) * (x : ℤ) + (a + b) * (y : ℤ)

private def shiftGrid (n : ℕ) (a b : ℤ) (h : Grid) : Grid :=
  fun x y => if x ≤ y ∧ y ≤ n then h x y + shiftLin a b x y else 0

private lemma shiftGrid_inside {n : ℕ} (a b : ℤ) (h : Grid) {x y : ℕ}
    (hxy : x ≤ y ∧ y ≤ n) :
    shiftGrid n a b h x y = h x y + shiftLin a b x y := by
  simp [shiftGrid, hxy]

private lemma shiftGrid_outside {n : ℕ} (a b : ℤ) (h : Grid) {x y : ℕ}
    (hxy : ¬ (x ≤ y ∧ y ≤ n)) :
    shiftGrid n a b h x y = 0 := by
  simp [shiftGrid, hxy]

private lemma shiftGrid_isHive {n : ℕ} {α β γ : Weight n} {h : Grid}
    (hh : IsHive α β γ h) (a b : ℤ) :
    IsHive (addWeight α a) (addWeight β b) (addWeight γ (a + b))
      (shiftGrid n a b h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- origin
    simp [shiftGrid, shiftLin, hh.origin]
  · -- outside
    intro x y hxy
    simp [shiftGrid, hxy]
  · -- first
    intro x y hxy hy
    have h_in1 : x + 1 ≤ y ∧ y ≤ n := ⟨hxy, by omega⟩
    have h_in2 : x ≤ y + 1 ∧ y + 1 ≤ n := ⟨by omega, hy⟩
    have h_in3 : x ≤ y ∧ y ≤ n := ⟨by omega, by omega⟩
    have h_in4 : x + 1 ≤ y + 1 ∧ y + 1 ≤ n := ⟨by omega, hy⟩
    rw [shiftGrid_inside a b h h_in1, shiftGrid_inside a b h h_in2,
        shiftGrid_inside a b h h_in3, shiftGrid_inside a b h h_in4]
    have hL : shiftLin a b (x + 1) y + shiftLin a b x (y + 1) =
              shiftLin a b x y + shiftLin a b (x + 1) (y + 1) := by
      simp only [shiftLin]
      push_cast
      ring
    have hh' := hh.first x y hxy hy
    linarith
  · -- second
    intro x y hxy hy
    have h_in1 : x ≤ y ∧ y ≤ n := ⟨by omega, by omega⟩
    have h_in2 : x + 2 ≤ y + 1 ∧ y + 1 ≤ n := ⟨by omega, hy⟩
    have h_in3 : x + 1 ≤ y ∧ y ≤ n := ⟨hxy, by omega⟩
    have h_in4 : x + 1 ≤ y + 1 ∧ y + 1 ≤ n := ⟨by omega, hy⟩
    rw [shiftGrid_inside a b h h_in1, shiftGrid_inside a b h h_in2,
        shiftGrid_inside a b h h_in3, shiftGrid_inside a b h h_in4]
    have hL : shiftLin a b x y + shiftLin a b (x + 2) (y + 1) =
              shiftLin a b (x + 1) y + shiftLin a b (x + 1) (y + 1) := by
      simp only [shiftLin]
      push_cast
      ring
    have hh' := hh.second x y hxy hy
    linarith
  · -- third
    intro x y hxy hy
    have h_in1 : x ≤ y ∧ y ≤ n := ⟨hxy, by omega⟩
    have h_in2 : x + 1 ≤ y + 2 ∧ y + 2 ≤ n := ⟨by omega, hy⟩
    have h_in3 : x ≤ y + 1 ∧ y + 1 ≤ n := ⟨by omega, by omega⟩
    have h_in4 : x + 1 ≤ y + 1 ∧ y + 1 ≤ n := ⟨by omega, by omega⟩
    rw [shiftGrid_inside a b h h_in1, shiftGrid_inside a b h h_in2,
        shiftGrid_inside a b h h_in3, shiftGrid_inside a b h h_in4]
    have hL : shiftLin a b x y + shiftLin a b (x + 1) (y + 2) =
              shiftLin a b x (y + 1) + shiftLin a b (x + 1) (y + 1) := by
      simp only [shiftLin]
      push_cast
      ring
    have hh' := hh.third x y hxy hy
    linarith
  · -- edgeA
    intro i
    have h_in1 : i.val + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n := by
      constructor
      · omega
      · exact Nat.succ_le_of_lt i.isLt
    have h_in2 : i.val ≤ i.val ∧ i.val ≤ n := by
      constructor
      · omega
      · exact Nat.le_of_lt i.isLt
    rw [shiftGrid_inside a b h h_in1, shiftGrid_inside a b h h_in2]
    have hL : shiftLin a b (i.val + 1) (i.val + 1) -
              shiftLin a b i.val i.val = a := by
      simp only [shiftLin]
      push_cast
      ring
    have hh' := hh.edgeA i
    dsimp [addWeight]
    linarith
  · -- edgeB
    intro i
    have hi : i.val < n := i.isLt
    have h_in1 : n - (i.val + 1) ≤ n ∧ n ≤ n := by
      constructor
      · exact Nat.sub_le _ _
      · omega
    have h_in2 : n - i.val ≤ n ∧ n ≤ n := by
      constructor
      · exact Nat.sub_le _ _
      · omega
    rw [shiftGrid_inside a b h h_in1, shiftGrid_inside a b h h_in2]
    have hL : shiftLin a b (n - (i.val + 1)) n -
              shiftLin a b (n - i.val) n = b := by
      simp only [shiftLin]
      have hx : (n - (i.val + 1) : ℕ) + 1 = n - i.val := by omega
      rw [← hx]
      push_cast
      ring
    have hh' := hh.edgeB i
    dsimp [addWeight]
    linarith
  · -- edgeC
    intro i
    have h_in1 : 0 ≤ i.val + 1 ∧ i.val + 1 ≤ n := by
      constructor
      · omega
      · exact Nat.succ_le_of_lt i.isLt
    have h_in2 : 0 ≤ i.val ∧ i.val ≤ n := by
      constructor
      · omega
      · exact Nat.le_of_lt i.isLt
    rw [shiftGrid_inside a b h h_in1, shiftGrid_inside a b h h_in2]
    have hL : shiftLin a b 0 (i.val + 1) - shiftLin a b 0 i.val = a + b := by
      simp only [shiftLin]
      push_cast
      ring
    have hh' := hh.edgeC i
    dsimp [addWeight]
    linarith

private lemma shiftGrid_shiftGrid_cancel {n : ℕ} {α β γ : Weight n} {h : Grid}
    (hh : IsHive α β γ h) (a b : ℤ) :
    shiftGrid n (-a) (-b) (shiftGrid n a b h) = h := by
  funext x y
  by_cases hxy : x ≤ y ∧ y ≤ n
  · rw [shiftGrid_inside (-a) (-b) (shiftGrid n a b h) hxy]
    rw [shiftGrid_inside a b h hxy]
    have hL : shiftLin (-a) (-b) x y = - shiftLin a b x y := by
      simp only [shiftLin]
      ring
    rw [hL]
    ring
  · rw [shiftGrid_outside (-a) (-b) (shiftGrid n a b h) hxy]
    rw [hh.outside x y hxy]

private def hiveShiftEquiv {n : ℕ} (α β γ : Weight n) (a b : ℤ) :
    Hive α β γ ≃ Hive (addWeight α a) (addWeight β b) (addWeight γ (a + b)) where
  toFun h := ⟨shiftGrid n a b h.1, shiftGrid_isHive h.2 a b⟩
  invFun h := ⟨shiftGrid n (-a) (-b) h.1, by
    have hh := shiftGrid_isHive h.2 (-a) (-b)
    have hα : addWeight (addWeight α a) (-a) = α := by
      ext i
      simp only [addWeight]
      ring
    have hβ : addWeight (addWeight β b) (-b) = β := by
      ext i
      simp only [addWeight]
      ring
    have hγ : addWeight (addWeight γ (a + b)) ((-a) + (-b)) = γ := by
      ext i
      simp only [addWeight]
      ring
    simpa [hα, hβ, hγ] using hh⟩
  left_inv h := by
    apply Subtype.ext
    exact shiftGrid_shiftGrid_cancel h.2 a b
  right_inv h := by
    apply Subtype.ext
    simpa using shiftGrid_shiftGrid_cancel h.2 (-a) (-b)

theorem OMA.solution : type_of% @OMA.S_mo_272454.main := by
  constructor
  · intro n α β γ a b
    exact ⟨hiveShiftEquiv α β γ a b⟩
  · intro n k hk H α β γ hdomα hdomβ hdomγ
    let a : ℤ := ∑ i : Fin n, max 0 (- α i)
    let b : ℤ := ∑ i : Fin n, max 0 (max (- β i) (- γ i - a))
    let A : Weight n := addWeight α a
    let B : Weight n := addWeight β b
    let C : Weight n := addWeight γ (a + b)

    have ha_ge : ∀ i : Fin n, - α i ≤ a := by
      intro i
      have h_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ max 0 (- α j) := by
        intro j hj
        exact le_max_left 0 (- α j)
      have h_le_sum : max 0 (- α i) ≤ a := by
        change max 0 (- α i) ≤ ∑ j : Fin n, max 0 (- α j)
        exact Finset.single_le_sum h_nonneg (Finset.mem_univ i)
      exact (le_max_right 0 (- α i)).trans h_le_sum

    have hb_term_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ max 0 (max (- β j) (- γ j - a)) := by
      intro j hj
      exact le_max_left 0 _

    have hb_ge_beta : ∀ i : Fin n, - β i ≤ b := by
      intro i
      have h_le_sum : max 0 (max (- β i) (- γ i - a)) ≤ b := by
        change max 0 (max (- β i) (- γ i - a)) ≤
          ∑ j : Fin n, max 0 (max (- β j) (- γ j - a))
        exact Finset.single_le_sum hb_term_nonneg (Finset.mem_univ i)
      have h1 : - β i ≤ max 0 (max (- β i) (- γ i - a)) := by
        exact (le_max_left (- β i) (- γ i - a)).trans
          (le_max_right 0 (max (- β i) (- γ i - a)))
      exact h1.trans h_le_sum

    have hb_ge_gamma : ∀ i : Fin n, - γ i - a ≤ b := by
      intro i
      have h_le_sum : max 0 (max (- β i) (- γ i - a)) ≤ b := by
        change max 0 (max (- β i) (- γ i - a)) ≤
          ∑ j : Fin n, max 0 (max (- β j) (- γ j - a))
        exact Finset.single_le_sum hb_term_nonneg (Finset.mem_univ i)
      have h1 : - γ i - a ≤ max 0 (max (- β i) (- γ i - a)) := by
        exact (le_max_right (- β i) (- γ i - a)).trans
          (le_max_right 0 (max (- β i) (- γ i - a)))
      exact h1.trans h_le_sum

    have hA_dom : dominant A := by
      intro i j hij
      dsimp [A, addWeight]
      have := hdomα i j hij
      linarith
    have hB_dom : dominant B := by
      intro i j hij
      dsimp [B, addWeight]
      have := hdomβ i j hij
      linarith
    have hC_dom : dominant C := by
      intro i j hij
      dsimp [C, addWeight]
      have := hdomγ i j hij
      linarith

    have hA_nonneg : ∀ i, 0 ≤ A i := by
      intro i
      dsimp [A, addWeight]
      have := ha_ge i
      linarith
    have hB_nonneg : ∀ i, 0 ≤ B i := by
      intro i
      dsimp [B, addWeight]
      have := hb_ge_beta i
      linarith
    have hC_nonneg : ∀ i, 0 ≤ C i := by
      intro i
      dsimp [C, addWeight]
      have := hb_ge_gamma i
      linarith

    have hsat : Saturates A B C k :=
      H A B C hA_dom hB_dom hC_dom hA_nonneg hB_nonneg hC_nonneg
    have hsat' : Nonempty (Hive A B C) ↔
        Nonempty (Hive (scaleWeight A k) (scaleWeight B k) (scaleWeight C k)) := hsat

    have e1 : Nonempty (Hive α β γ) ↔ Nonempty (Hive A B C) := by
      constructor
      · rintro ⟨h⟩
        exact ⟨by simpa [A, B, C] using (hiveShiftEquiv α β γ a b) h⟩
      · rintro ⟨h⟩
        have h' : Hive (addWeight α a) (addWeight β b) (addWeight γ (a + b)) := by
          simpa [A, B, C] using h
        exact ⟨(hiveShiftEquiv α β γ a b).symm h'⟩

    have hA : scaleWeight A k = addWeight (scaleWeight α k) ((k : ℤ) * a) := by
      ext i
      simp only [A, scaleWeight, addWeight]
      ring
    have hB : scaleWeight B k = addWeight (scaleWeight β k) ((k : ℤ) * b) := by
      ext i
      simp only [B, scaleWeight, addWeight]
      ring
    have hC : scaleWeight C k =
        addWeight (scaleWeight γ k) (((k : ℤ) * a) + ((k : ℤ) * b)) := by
      ext i
      simp only [C, scaleWeight, addWeight]
      ring

    have e2 : Nonempty (Hive (scaleWeight α k) (scaleWeight β k) (scaleWeight γ k)) ↔
              Nonempty (Hive (scaleWeight A k) (scaleWeight B k) (scaleWeight C k)) := by
      constructor
      · rintro ⟨h⟩
        exact ⟨by
          simpa [hA, hB, hC] using
            (hiveShiftEquiv (scaleWeight α k) (scaleWeight β k) (scaleWeight γ k)
              ((k : ℤ) * a) ((k : ℤ) * b)) h⟩
      · rintro ⟨h⟩
        have h' : Hive (addWeight (scaleWeight α k) ((k : ℤ) * a))
            (addWeight (scaleWeight β k) ((k : ℤ) * b))
            (addWeight (scaleWeight γ k) (((k : ℤ) * a) + ((k : ℤ) * b))) := by
          simpa [hA, hB, hC] using h
        exact ⟨(hiveShiftEquiv (scaleWeight α k) (scaleWeight β k) (scaleWeight γ k)
          ((k : ℤ) * a) ((k : ℤ) * b)).symm h'⟩

    exact e1.trans (hsat'.trans e2.symm)
