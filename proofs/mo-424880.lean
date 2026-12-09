import OMAStatements.S_mo_424880

open OMA.S_mo_424880
open Matrix

namespace mo424880

variable {k : Type} [Field k]

theorem mem_sl3 (X : Matrix (Fin 3) (Fin 3) k) : X ∈ sl3 k ↔ X.trace = 0 := by
  simp [sl3]

theorem sl_mul_inv (g : SpecialLinearGroup (Fin 3) k) :
    (g : Matrix (Fin 3) (Fin 3) k) *
      ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel g)

theorem sl_inv_mul (g : SpecialLinearGroup (Fin 3) k) :
    ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) *
      (g : Matrix (Fin 3) (Fin 3) k) = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel g)

/-- A transvection, as an element of `SL_3(k)`. -/
def tv (i j : Fin 3) (h : i ≠ j) (c : k) : SpecialLinearGroup (Fin 3) k :=
  ⟨transvection i j c, det_transvection_of_ne i j h c⟩

theorem conj_tv (i j : Fin 3) (h : i ≠ j) (c : k) (X : Matrix (Fin 3) (Fin 3) k) :
    ((tv i j h c : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) * X *
      (((tv i j h c)⁻¹ : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) =
    X + c • (single i j 1 * X - X * single i j 1) - (c ^ 2 * X j i) • single i j (1 : k) := by
  have hinv : (tv i j h c)⁻¹ = tv i j h (-c) := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    show transvection i j c * transvection i j (-c) = 1
    rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero]
  rw [hinv]
  show transvection i j c * X * transvection i j (-c) = _
  have h1 : single i j c = c • single i j (1 : k) := by
    rw [smul_single, smul_eq_mul, mul_one]
  have h2 : single i j (-c) = (-c) • single i j (1 : k) := by
    rw [smul_single, smul_eq_mul, mul_one]
  have h3 : single i j (1 : k) * X * single i j 1 = X j i • single i j (1 : k) := by
    rw [single_mul_mul_single, one_mul, mul_one, smul_single, smul_eq_mul, mul_one]
  have h4 : (1 + c • single i j (1 : k)) * X * (1 + (-c) • single i j (1 : k)) =
      X + c • (single i j 1 * X) + (-c) • (X * single i j 1) +
        (c * -c) • (single i j (1 : k) * X * single i j 1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm]
    module
  simp only [transvection]
  rw [h1, h2, h4, h3]
  module

theorem key_mem (W : Submodule k (Matrix (Fin 3) (Fin 3) k)) [Infinite k] (hW : Stable k W)
    {X : Matrix (Fin 3) (Fin 3) k} (hX : X ∈ W) {i j : Fin 3} (h : i ≠ j) :
    single i j 1 * X - X * single i j 1 ∈ W ∧ X j i • single i j (1 : k) ∈ W := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have ha0 : a ≠ 0 := fun h0 => ha (by simp [h0])
  have ha1 : a ≠ 1 := fun h1 => ha (by simp [h1])
  have hm1 := hW (tv i j h 1) X hX
  have hma := hW (tv i j h a) X hX
  rw [conj_tv] at hm1 hma
  have hB : X j i • single i j (1 : k) ∈ W := by
    have h3 : (a ^ 2 - a) • (X j i • single i j (1 : k)) =
        a • (X + (1 : k) • (single i j 1 * X - X * single i j 1) -
          ((1 : k) ^ 2 * X j i) • single i j (1 : k) - X) -
        (X + a • (single i j 1 * X - X * single i j 1) -
          (a ^ 2 * X j i) • single i j (1 : k) - X) := by
      module
    have h4 : (a ^ 2 - a) • (X j i • single i j (1 : k)) ∈ W := by
      rw [h3]
      exact W.sub_mem (W.smul_mem a (W.sub_mem hm1 hX)) (W.sub_mem hma hX)
    have hne : a ^ 2 - a ≠ 0 := by
      have : a ^ 2 - a = a * (a - 1) := by ring
      rw [this]
      exact mul_ne_zero ha0 (sub_ne_zero.mpr ha1)
    have := W.smul_mem (a ^ 2 - a)⁻¹ h4
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  refine ⟨?_, hB⟩
  have e : single i j 1 * X - X * single i j 1 =
      (X + (1 : k) • (single i j 1 * X - X * single i j 1) -
        ((1 : k) ^ 2 * X j i) • single i j (1 : k) - X) + X j i • single i j (1 : k) := by
    module
  rw [e]
  exact W.add_mem (W.sub_mem hm1 hX) hB

theorem single_of_entry (W : Submodule k (Matrix (Fin 3) (Fin 3) k)) [Infinite k]
    (hW : Stable k W) {X : Matrix (Fin 3) (Fin 3) k} (hX : X ∈ W) {i j : Fin 3} (h : i ≠ j)
    (hne : X j i ≠ 0) : single i j (1 : k) ∈ W := by
  have := W.smul_mem (X j i)⁻¹ (key_mem W hW hX h).2
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

theorem rule (W : Submodule k (Matrix (Fin 3) (Fin 3) k)) [Infinite k] (hW : Stable k W)
    {a b c : Fin 3} (hca : c ≠ a) (hcb : c ≠ b) (hE : single a b (1 : k) ∈ W) :
    single c b (1 : k) ∈ W ∧ single a c (1 : k) ∈ W := by
  constructor
  · have := (key_mem W hW hE hca).1
    have e1 : single c a (1 : k) * single a b 1 = single c b 1 := by
      rw [single_mul_single_same, one_mul]
    have e2 : single a b (1 : k) * single c a 1 = 0 := by simp [Ne.symm hcb]
    rwa [e1, e2, sub_zero] at this
  · have := (key_mem W hW hE (Ne.symm hcb)).1
    have e1 : single b c (1 : k) * single a b 1 = 0 := by simp [hca]
    have e2 : single a b (1 : k) * single b c 1 = single a c 1 := by
      rw [single_mul_single_same, one_mul]
    rw [e1, e2, zero_sub] at this
    exact neg_mem_iff.mp this

theorem all_singles (W : Submodule k (Matrix (Fin 3) (Fin 3) k)) [Infinite k] (hW : Stable k W)
    {a b : Fin 3} (hab : a ≠ b) (hE : single a b (1 : k) ∈ W) :
    ∀ x y : Fin 3, x ≠ y → single x y (1 : k) ∈ W := by
  have hc : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := hc a b hab
  have hcover : ∀ a b c x : Fin 3, a ≠ b → c ≠ a → c ≠ b → x = a ∨ x = b ∨ x = c := by decide
  obtain ⟨hcb', hac⟩ := rule W hW hca hcb hE
  obtain ⟨-, hca'⟩ := rule W hW (Ne.symm hca) hab hcb'
  obtain ⟨hbc, -⟩ := rule W hW (Ne.symm hab) (Ne.symm hcb) hac
  obtain ⟨hba, -⟩ := rule W hW (Ne.symm hcb) (Ne.symm hab) hca'
  intro x y hxy
  have hx := hcover a b c x hab hca hcb
  have hy := hcover a b c y hab hca hcb
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption

theorem diag_mem (W : Submodule k (Matrix (Fin 3) (Fin 3) k)) [Infinite k] (hW : Stable k W)
    {a b : Fin 3} (hab : a ≠ b) (hE : single b a (1 : k) ∈ W) :
    single a a (1 : k) - single b b 1 ∈ W := by
  have := (key_mem W hW hE hab).1
  rwa [single_mul_single_same, single_mul_single_same, one_mul] at this

theorem sl3_le (W : Submodule k (Matrix (Fin 3) (Fin 3) k)) [Infinite k] (hW : Stable k W)
    {a b : Fin 3} (hab : a ≠ b) (hE : single a b (1 : k) ∈ W) : sl3 k ≤ W := by
  have hs := all_singles W hW hab hE
  intro X hX
  rw [mem_sl3, Matrix.trace_fin_three] at hX
  have h22 : X 2 2 = -X 0 0 - X 1 1 := by linear_combination hX
  have decomp : X = X 0 1 • single 0 1 (1 : k) + X 0 2 • single 0 2 (1 : k) +
      X 1 0 • single 1 0 (1 : k) + X 1 2 • single 1 2 (1 : k) + X 2 0 • single 2 0 (1 : k) +
      X 2 1 • single 2 1 (1 : k) + X 0 0 • (single 0 0 (1 : k) - single 2 2 1) +
      X 1 1 • (single 1 1 (1 : k) - single 2 2 1) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h22]
    ring
  rw [decomp]
  have d0 := diag_mem W hW (a := 0) (b := 2) (by decide) (hs 2 0 (by decide))
  have d1 := diag_mem W hW (a := 1) (b := 2) (by decide) (hs 2 1 (by decide))
  refine W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem ?_ ?_) ?_)
    ?_) ?_) ?_) ?_) ?_
  · exact W.smul_mem _ (hs 0 1 (by decide))
  · exact W.smul_mem _ (hs 0 2 (by decide))
  · exact W.smul_mem _ (hs 1 0 (by decide))
  · exact W.smul_mem _ (hs 1 2 (by decide))
  · exact W.smul_mem _ (hs 2 0 (by decide))
  · exact W.smul_mem _ (hs 2 1 (by decide))
  · exact W.smul_mem _ d0
  · exact W.smul_mem _ d1

/-- Any element of a stable subspace that is not a scalar matrix generates `sl_3`. -/
theorem gen (W : Submodule k (Matrix (Fin 3) (Fin 3) k)) [Infinite k] (hW : Stable k W)
    {X : Matrix (Fin 3) (Fin 3) k} (hX : X ∈ W)
    (hns : ¬ (X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 0 = 0 ∧ X 1 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0 ∧
      X 0 0 = X 1 1 ∧ X 1 1 = X 2 2)) : sl3 k ≤ W := by
  by_cases h01 : X 0 1 = 0
  swap
  · exact sl3_le W hW (a := 1) (b := 0) (by decide)
      (single_of_entry W hW hX (i := 1) (j := 0) (by decide) h01)
  by_cases h02 : X 0 2 = 0
  swap
  · exact sl3_le W hW (a := 2) (b := 0) (by decide)
      (single_of_entry W hW hX (i := 2) (j := 0) (by decide) h02)
  by_cases h10 : X 1 0 = 0
  swap
  · exact sl3_le W hW (a := 0) (b := 1) (by decide)
      (single_of_entry W hW hX (i := 0) (j := 1) (by decide) h10)
  by_cases h12 : X 1 2 = 0
  swap
  · exact sl3_le W hW (a := 2) (b := 1) (by decide)
      (single_of_entry W hW hX (i := 2) (j := 1) (by decide) h12)
  by_cases h20 : X 2 0 = 0
  swap
  · exact sl3_le W hW (a := 0) (b := 2) (by decide)
      (single_of_entry W hW hX (i := 0) (j := 2) (by decide) h20)
  by_cases h21 : X 2 1 = 0
  swap
  · exact sl3_le W hW (a := 1) (b := 2) (by decide)
      (single_of_entry W hW hX (i := 1) (j := 2) (by decide) h21)
  by_cases e1 : X 0 0 = X 1 1
  · have e2 : X 1 1 ≠ X 2 2 := fun e2 => hns ⟨h01, h02, h10, h12, h20, h21, e1, e2⟩
    have hb := (key_mem W hW hX (i := 1) (j := 2) (by decide)).1
    have e : single 1 2 (1 : k) * X - X * single 1 2 1 = (X 2 2 - X 1 1) • single 1 2 (1 : k) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, single_apply, h01, h20, h21]
    rw [e] at hb
    have hne : X 2 2 - X 1 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm e2)
    have := W.smul_mem (X 2 2 - X 1 1)⁻¹ hb
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    exact sl3_le W hW (a := 1) (b := 2) (by decide) this
  · have hb := (key_mem W hW hX (i := 0) (j := 1) (by decide)).1
    have e : single 0 1 (1 : k) * X - X * single 0 1 1 = (X 1 1 - X 0 0) • single 0 1 (1 : k) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, single_apply, h10, h12, h20]
    rw [e] at hb
    have hne : X 1 1 - X 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm e1)
    have := W.smul_mem (X 1 1 - X 0 0)⁻¹ hb
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    exact sl3_le W hW (a := 0) (b := 1) (by decide) this

theorem scalar_of (X : Matrix (Fin 3) (Fin 3) k)
    (h : X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 0 = 0 ∧ X 1 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0 ∧
      X 0 0 = X 1 1 ∧ X 1 1 = X 2 2) : X = X 0 0 • (1 : Matrix (Fin 3) (Fin 3) k) := by
  obtain ⟨h01, h02, h10, h12, h20, h21, e1, e2⟩ := h
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h01, h02, h10, h12, h20, h21, e1, e2]

end mo424880

open mo424880 in
theorem OMA.solution : type_of% @OMA.S_mo_424880.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g X hX
    rw [mem_sl3] at hX ⊢
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul]
    exact hX
  · intro g hlow hdiag
    have l10 := hlow 1 0 (by decide)
    have l20 := hlow 2 0 (by decide)
    have l21 := hlow 2 1 (by decide)
    have d0 := hdiag 0
    have d2 := hdiag 2
    have h1 : (g : Matrix (Fin 3) (Fin 3) k) * single 0 2 1 = single 0 2 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, single_apply,
        l10, l20, d0]
    have h2 : single 0 2 1 * (g : Matrix (Fin 3) (Fin 3) k) = single 0 2 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, single_apply,
        l20, l21, d2]
    rw [h1, ← h2, Matrix.mul_assoc, sl_mul_inv, Matrix.mul_one, h2]
  · intro g hoff
    have o01 := hoff 0 1 (by decide)
    have o02 := hoff 0 2 (by decide)
    have o10 := hoff 1 0 (by decide)
    have o12 := hoff 1 2 (by decide)
    have o20 := hoff 2 0 (by decide)
    have o21 := hoff 2 1 (by decide)
    have hdet : (g : Matrix (Fin 3) (Fin 3) k).det = 1 := g.2
    rw [Matrix.det_fin_three, o01, o02, o10, o12, o20, o21] at hdet
    have h22 : (g : Matrix (Fin 3) (Fin 3) k) 2 2 ≠ 0 := by
      intro h
      rw [h] at hdet
      simp at hdet
    have h1 : (g : Matrix (Fin 3) (Fin 3) k) * single 0 2 1 =
        (g : Matrix (Fin 3) (Fin 3) k) 0 0 • single 0 2 (1 : k) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, single_apply,
        o10, o20]
    have h2 : single 0 2 1 * (g : Matrix (Fin 3) (Fin 3) k) =
        (g : Matrix (Fin 3) (Fin 3) k) 2 2 • single 0 2 (1 : k) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, single_apply,
        o20, o21]
    have hE : single 0 2 (1 : k) = (g : Matrix (Fin 3) (Fin 3) k) 2 2 •
        (single 0 2 1 * ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k)) := by
      calc single 0 2 (1 : k) = single 0 2 1 * (g : Matrix (Fin 3) (Fin 3) k) *
            ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) := by
            rw [Matrix.mul_assoc, sl_mul_inv, Matrix.mul_one]
        _ = _ := by rw [h2, smul_mul_assoc]
    have h3 : single 0 2 1 * ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) =
        ((g : Matrix (Fin 3) (Fin 3) k) 2 2)⁻¹ • single 0 2 (1 : k) := by
      rw [hE, smul_smul, inv_mul_cancel₀ h22, one_smul, ← hE]
    rw [h1, smul_mul_assoc, h3, smul_smul]
  · intro h3 W hWsl hWst
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    apply le_antisymm hWsl
    obtain ⟨X, hXW, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    apply gen W hWst hXW
    intro hsc
    have hX := hWsl hXW
    rw [mem_sl3, Matrix.trace_fin_three] at hX
    obtain ⟨-, -, -, -, -, -, e1, e2⟩ := id hsc
    have h00 : X 0 0 = 0 := by
      have : (3 : k) * X 0 0 = 0 := by rw [← hX, ← e2, ← e1]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h3
      · exact h
    apply hX0
    rw [scalar_of X hsc, h00, zero_smul]
  · intro h3
    have h1mem : (1 : Matrix (Fin 3) (Fin 3) k) ∈ sl3 k := by
      rw [mem_sl3, Matrix.trace_one]
      simp [h3]
    refine ⟨h1mem, ?_, ?_⟩
    · intro g X hX
      rw [Submodule.mem_span_singleton] at hX ⊢
      obtain ⟨c, rfl⟩ := hX
      exact ⟨c, by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, sl_mul_inv]⟩
    · intro W hspan hWsl hWst
      by_cases hle : W ≤ Submodule.span k {1}
      · exact Or.inl (le_antisymm hle hspan)
      right
      apply le_antisymm hWsl
      rw [SetLike.not_le_iff_exists] at hle
      obtain ⟨X, hXW, hXn⟩ := hle
      apply gen W hWst hXW
      intro hsc
      apply hXn
      rw [Submodule.mem_span_singleton]
      exact ⟨X 0 0, (scalar_of X hsc).symm⟩
