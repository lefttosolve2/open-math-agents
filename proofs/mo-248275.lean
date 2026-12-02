import OMAStatements.S_mo_248275
import Mathlib

open OMA.S_mo_248275

/-- Upper triangular `2 × 2` matrices. -/
def OMA.U248275 (K : Type) [Field K] : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a * b) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
    ring
  one_mem' := by
    show (1 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    simp
  add_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a + b) 1 0 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  zero_mem' := by
    show (0 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    simp
  algebraMap_mem' := by
    intro r
    show (algebraMap K (Matrix (Fin 2) (Fin 2) K) r) 1 0 = 0
    simp [Matrix.algebraMap_matrix_apply]

/-- Elements with vanishing entry `(i, i)`. -/
def OMA.S248275 (K : Type) [Field K] (i : Fin 2) : Submodule K (OMA.U248275 K) where
  carrier := {x | x.1 i i = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : a.1 i i = 0 := ha
    have hb' : b.1 i i = 0 := hb
    show (a + b).1 i i = 0
    simp [ha', hb']
  zero_mem' := by
    show (0 : OMA.U248275 K).1 i i = 0
    simp
  smul_mem' := by
    intro c x hx
    have hx' : x.1 i i = 0 := hx
    show (c • x).1 i i = 0
    simp [hx']

theorem OMA.low248275 (K : Type) [Field K] (x : OMA.U248275 K) : x.1 1 0 = 0 := x.2

theorem OMA.mul00248275 (K : Type) [Field K] (x y : OMA.U248275 K) :
    (x * y).1 0 0 = x.1 0 0 * y.1 0 0 := by
  show (x.1 * y.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, OMA.low248275 K y, mul_zero, add_zero]

theorem OMA.mul11248275 (K : Type) [Field K] (x y : OMA.U248275 K) :
    (x * y).1 1 1 = x.1 1 1 * y.1 1 1 := by
  show (x.1 * y.1) 1 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, OMA.low248275 K x, zero_mul, zero_add]

theorem OMA.mul01248275 (K : Type) [Field K] (x y : OMA.U248275 K) :
    (x * y).1 0 1 = x.1 0 0 * y.1 0 1 + x.1 0 1 * y.1 1 1 := by
  show (x.1 * y.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.ext248275 (K : Type) [Field K] (x y : OMA.U248275 K) (h00 : x.1 0 0 = y.1 0 0)
    (h01 : x.1 0 1 = y.1 0 1) (h11 : x.1 1 1 = y.1 1 1) : x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · show x.1 1 0 = y.1 1 0
    rw [OMA.low248275 K x, OMA.low248275 K y]
  · exact h11

theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  obtain ⟨e11, h11a, h11b, h11c⟩ : ∃ e : OMA.U248275 K, e.1 0 0 = 1 ∧ e.1 0 1 = 0 ∧ e.1 1 1 = 0 :=
    ⟨⟨!![1, 0; 0, 0], by show (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K) 1 0 = 0; simp⟩,
      by simp, by simp, by simp⟩
  obtain ⟨e22, h22a, h22b, h22c⟩ : ∃ e : OMA.U248275 K, e.1 0 0 = 0 ∧ e.1 0 1 = 0 ∧ e.1 1 1 = 1 :=
    ⟨⟨!![0, 0; 0, 1], by show (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) 1 0 = 0; simp⟩,
      by simp, by simp, by simp⟩
  obtain ⟨nn, hna, hnb, hnc⟩ : ∃ e : OMA.U248275 K, e.1 0 0 = 0 ∧ e.1 0 1 = 1 ∧ e.1 1 1 = 0 :=
    ⟨⟨!![0, 1; 0, 0], by show (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) 1 0 = 0; simp⟩,
      by simp, by simp, by simp⟩
  have hI : ∀ x : OMA.U248275 K, x ∈ OMA.S248275 K 0 ↔ x.1 0 0 = 0 := fun x => Iff.rfl
  have hJ : ∀ x : OMA.U248275 K, x ∈ OMA.S248275 K 1 ↔ x.1 1 1 = 0 := fun x => Iff.rfl
  have hz : ∀ x : OMA.U248275 K, x = 0 ↔ (x.1 0 0 = 0 ∧ x.1 0 1 = 0 ∧ x.1 1 1 = 0) := by
    intro x
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      exact OMA.ext248275 K x 0 h1 h2 h3
  refine ⟨OMA.U248275 K, inferInstance, inferInstance, OMA.S248275 K 0, OMA.S248275 K 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    rw [hI] at hx ⊢
    constructor
    · rw [OMA.mul00248275, hx, mul_zero]
    · show (x * a).1 0 0 = 0
      rw [OMA.mul00248275, hx, zero_mul]
  · intro a x hx
    rw [hJ] at hx ⊢
    constructor
    · rw [OMA.mul11248275, hx, mul_zero]
    · show (x * a).1 1 1 = 0
      rw [OMA.mul11248275, hx, zero_mul]
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      rw [hI] at hx hy ⊢
      rw [OMA.mul00248275, hx, zero_mul]
    · intro x hx
      have hx' := (hI x).1 hx
      have e : x = x * e22 := by
        apply OMA.ext248275
        · rw [OMA.mul00248275, hx', zero_mul]
        · rw [OMA.mul01248275, h22b, h22c, mul_zero, zero_add, mul_one]
        · rw [OMA.mul11248275, h22c, mul_one]
      rw [e]
      exact Submodule.mul_mem_mul hx ((hI e22).2 h22a)
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      rw [hJ] at hx hy ⊢
      rw [OMA.mul11248275, hx, zero_mul]
    · intro x hx
      have hx' := (hJ x).1 hx
      have e : x = e11 * x := by
        apply OMA.ext248275
        · rw [OMA.mul00248275, h11a, one_mul]
        · rw [OMA.mul01248275, h11a, h11b, one_mul, zero_mul, add_zero]
        · rw [OMA.mul11248275, hx', mul_zero]
      rw [e]
      exact Submodule.mul_mem_mul ((hJ e11).2 h11c) hx
  · rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    rw [hI] at hx
    rw [hJ] at hy
    rw [Submodule.mem_bot, hz]
    refine ⟨?_, ?_, ?_⟩
    · rw [OMA.mul00248275, hx, zero_mul]
    · rw [OMA.mul01248275, hx, hy, zero_mul, mul_zero, add_zero]
    · rw [OMA.mul11248275, hy, mul_zero]
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      rw [hJ] at hx
      rw [hI] at hy
      refine ⟨(hI _).2 ?_, (hJ _).2 ?_⟩
      · rw [OMA.mul00248275, hy, mul_zero]
      · rw [OMA.mul11248275, hx, zero_mul]
    · rintro z ⟨hz0, hz1⟩
      have hz0' := (hI z).1 hz0
      have hz1' := (hJ z).1 hz1
      have e : z = e11 * z := by
        apply OMA.ext248275
        · rw [OMA.mul00248275, h11a, one_mul]
        · rw [OMA.mul01248275, h11a, h11b, one_mul, zero_mul, add_zero]
        · rw [OMA.mul11248275, hz1', mul_zero]
      rw [e]
      exact Submodule.mul_mem_mul ((hJ e11).2 h11c) hz0
  · intro hbot
    have hn : nn ∈ OMA.S248275 K 0 ⊓ OMA.S248275 K 1 := ⟨(hI nn).2 hna, (hJ nn).2 hnc⟩
    rw [hbot, Submodule.mem_bot, hz] at hn
    rw [hnb] at hn
    exact one_ne_zero hn.2.1
  · rw [eq_bot_iff, Submodule.mul_le]
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩
    have hx0' := (hI x).1 hx0
    have hy1' := (hJ y).1 hy1
    have hy0' := (hI y).1 hy0
    rw [Submodule.mem_bot, hz]
    refine ⟨?_, ?_, ?_⟩
    · rw [OMA.mul00248275, hx0', zero_mul]
    · rw [OMA.mul01248275, hx0', hy1', zero_mul, mul_zero, add_zero]
    · rw [OMA.mul11248275, hy1', mul_zero]
