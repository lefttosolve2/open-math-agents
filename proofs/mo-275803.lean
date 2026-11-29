import OMAStatements.S_mo_275803
import Mathlib

namespace BL

/-- The plane with the sup norm and the order whose positive cone is `{(a, b) | |b| ≤ a}`. -/
def F : Type := ℝ × ℝ

noncomputable instance : NormedAddCommGroup F := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
noncomputable instance : NormedSpace ℝ F := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
instance : CompleteSpace F := inferInstanceAs (CompleteSpace (ℝ × ℝ))

noncomputable instance : Lattice F where
  le x y := x.1 + x.2 ≤ y.1 + y.2 ∧ x.1 - x.2 ≤ y.1 - y.2
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans x y z h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm x y h1 h2 := by
    apply Prod.ext <;> linarith [h1.1, h1.2, h2.1, h2.2]
  sup x y := ((max (x.1 + x.2) (y.1 + y.2) + max (x.1 - x.2) (y.1 - y.2)) / 2,
    (max (x.1 + x.2) (y.1 + y.2) - max (x.1 - x.2) (y.1 - y.2)) / 2)
  le_sup_left x y := by
    constructor
    · show x.1 + x.2 ≤ _ + _
      linarith [le_max_left (x.1 + x.2) (y.1 + y.2)]
    · show x.1 - x.2 ≤ _ - _
      linarith [le_max_left (x.1 - x.2) (y.1 - y.2)]
  le_sup_right x y := by
    constructor
    · show y.1 + y.2 ≤ _ + _
      linarith [le_max_right (x.1 + x.2) (y.1 + y.2)]
    · show y.1 - y.2 ≤ _ - _
      linarith [le_max_right (x.1 - x.2) (y.1 - y.2)]
  sup_le x y z h1 h2 := by
    constructor
    · show _ + _ ≤ z.1 + z.2
      linarith [max_le h1.1 h2.1]
    · show _ - _ ≤ z.1 - z.2
      linarith [max_le h1.2 h2.2]
  inf x y := ((min (x.1 + x.2) (y.1 + y.2) + min (x.1 - x.2) (y.1 - y.2)) / 2,
    (min (x.1 + x.2) (y.1 + y.2) - min (x.1 - x.2) (y.1 - y.2)) / 2)
  inf_le_left x y := by
    constructor
    · show _ + _ ≤ x.1 + x.2
      linarith [min_le_left (x.1 + x.2) (y.1 + y.2)]
    · show _ - _ ≤ x.1 - x.2
      linarith [min_le_left (x.1 - x.2) (y.1 - y.2)]
  inf_le_right x y := by
    constructor
    · show _ + _ ≤ y.1 + y.2
      linarith [min_le_right (x.1 + x.2) (y.1 + y.2)]
    · show _ - _ ≤ y.1 - y.2
      linarith [min_le_right (x.1 - x.2) (y.1 - y.2)]
  le_inf x y z h1 h2 := by
    constructor
    · show x.1 + x.2 ≤ _ + _
      linarith [le_min h1.1 h2.1]
    · show x.1 - x.2 ≤ _ - _
      linarith [le_min h1.2 h2.2]

theorem le_def (x y : F) : x ≤ y ↔ x.1 + x.2 ≤ y.1 + y.2 ∧ x.1 - x.2 ≤ y.1 - y.2 := Iff.rfl

theorem add_fst (x y : F) : (x + y).1 = x.1 + y.1 := rfl
theorem add_snd (x y : F) : (x + y).2 = x.2 + y.2 := rfl
theorem smul_fst (a : ℝ) (x : F) : (a • x).1 = a * x.1 := rfl
theorem smul_snd (a : ℝ) (x : F) : (a • x).2 = a * x.2 := rfl
theorem zero_fst : (0 : F).1 = 0 := rfl
theorem zero_snd : (0 : F).2 = 0 := rfl
theorem neg_fst (x : F) : (-x).1 = -x.1 := rfl
theorem neg_snd (x : F) : (-x).2 = -x.2 := rfl
theorem norm_def (x : F) : ‖x‖ = max |x.1| |x.2| := rfl
theorem sup_fst (x y : F) : (x ⊔ y).1 =
    (max (x.1 + x.2) (y.1 + y.2) + max (x.1 - x.2) (y.1 - y.2)) / 2 := rfl
theorem sup_snd (x y : F) : (x ⊔ y).2 =
    (max (x.1 + x.2) (y.1 + y.2) - max (x.1 - x.2) (y.1 - y.2)) / 2 := rfl

theorem max_abs (a b : ℝ) : max |a| |b| = (|a + b| + |a - b|) / 2 := by
  rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rcases abs_cases (a + b) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
  rcases abs_cases (a - b) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
  rcases max_cases |a| |b| with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;> linarith

theorem abs_sum (x : F) : |x|.1 + |x|.2 = |x.1 + x.2| := by
  show (x ⊔ -x).1 + (x ⊔ -x).2 = _
  rw [sup_fst, sup_snd, neg_fst, neg_snd, abs_eq_max_neg]
  have : -x.1 + -x.2 = -(x.1 + x.2) := by ring
  rw [this]; ring

theorem abs_diff (x : F) : |x|.1 - |x|.2 = |x.1 - x.2| := by
  show (x ⊔ -x).1 - (x ⊔ -x).2 = _
  rw [sup_fst, sup_snd, neg_fst, neg_snd, abs_eq_max_neg]
  have : -x.1 - -x.2 = -(x.1 - x.2) := by ring
  rw [this]; ring

instance : HasSolidNorm F where
  solid x y h := by
    rw [le_def, abs_sum, abs_sum, abs_diff, abs_diff] at h
    rw [norm_def, norm_def, max_abs, max_abs]
    linarith [h.1, h.2]

theorem norm_of_nonneg (p : F) (h : 0 ≤ p) : ‖p‖ = p.1 := by
  rw [le_def, zero_fst, zero_snd] at h
  rw [norm_def, max_eq_left, abs_of_nonneg] <;> [linarith [h.1, h.2]; skip]
  rw [abs_of_nonneg (by linarith [h.1, h.2] : (0:ℝ) ≤ p.1), abs_le]
  constructor <;> linarith [h.1, h.2]

theorem solidE : HasSolidNorm (ℝ × ℝ) where
  solid x y h := by
    have h1 : |x.1| ≤ |y.1| := h.1
    have h2 : |x.2| ≤ |y.2| := h.2
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact max_le_max h1 h2

instance : IsOrderedAddMonoid F where
  add_le_add_left x y h z := by
    rw [le_def] at h ⊢
    simp only [add_fst, add_snd]
    constructor <;> linarith [h.1, h.2]

instance : PosSMulMono ℝ F where
  smul_le_smul_of_nonneg_left a ha x y h := by
    rw [le_def] at h ⊢
    simp only [smul_fst, smul_snd]
    constructor <;> nlinarith [h.1, h.2]

end BL

theorem OMA.solution : type_of% @OMA.S_mo_275803.main := by
  refine ⟨ℝ × ℝ, BL.F, inferInstance, inferInstance, inferInstance, BL.solidE, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨LinearIsometryEquiv.refl ℝ (ℝ × ℝ)⟩, ?_⟩
  rintro ⟨e, he⟩
  have pos : ∀ w : ℝ × ℝ, w ⊔ 0 = w → (0 : BL.F) ≤ e w := by
    intro w hw
    have h := he w 0
    rw [hw, map_zero] at h
    rw [h]
    exact le_sup_right
  have hu : (0 : BL.F) ≤ e (1, 0) := pos _ (by ext <;> simp)
  have hv : (0 : BL.F) ≤ e (0, 1) := pos _ (by ext <;> simp)
  have n1 : ‖e (1, 0)‖ = 1 := by rw [e.norm_map]; simp [Prod.norm_def]
  have n2 : ‖e (0, 1)‖ = 1 := by rw [e.norm_map]; simp [Prod.norm_def]
  have n3 : ‖e (1, 0) + e (0, 1)‖ = 1 := by
    rw [← map_add, e.norm_map]; simp [Prod.norm_def]
  rw [BL.norm_of_nonneg _ hu] at n1
  rw [BL.norm_of_nonneg _ hv] at n2
  rw [BL.norm_of_nonneg _ (add_nonneg hu hv), BL.add_fst] at n3
  linarith
