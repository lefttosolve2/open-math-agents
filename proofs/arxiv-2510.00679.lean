import OMAStatements.S_arxiv_2510_00679

open OMA.S_arxiv_2510_00679
open MvPolynomial

namespace OMA.P_arxiv_2510_00679

lemma mem_span_sub_iff (a b : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    f ∈ Ideal.span ({X 0 - C a, X 1 - C b} : Set (MvPolynomial (Fin 2) ℂ)) ↔
      eval ![a, b] f = 0 := by
  constructor
  · intro hf
    rcases Ideal.mem_span_pair.mp hf with ⟨u, v, rfl⟩
    simp
  · intro hf
    have hsub : ∀ g : MvPolynomial (Fin 2) ℂ, g - C (eval ![a, b] g) ∈
        Ideal.span ({X 0 - C a, X 1 - C b} : Set (MvPolynomial (Fin 2) ℂ)) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c =>
        simp
      | add p q hp hq =>
        have h : p + q - C (eval ![a, b] (p + q)) =
            (p - C (eval ![a, b] p)) + (q - C (eval ![a, b] q)) := by
          simp only [map_add]; ring
        rw [h]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        have h : p * X i - C (eval ![a, b] (p * X i)) =
            (p - C (eval ![a, b] p)) * X i +
              C (eval ![a, b] p) * (X i - C (![a, b] i)) := by
          simp only [map_mul, eval_X]; ring
        rw [h]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
    have hf' := hsub f
    rw [hf, map_zero, sub_zero] at hf'
    exact hf'

lemma I₁_eq :
    I₁ = Ideal.span ({X 0 - C (0 : ℂ), X 1 - C (0 : ℂ)} : Set (MvPolynomial (Fin 2) ℂ)) := by
  simp [I₁]

lemma I₂_eq :
    I₂ = Ideal.span ({X 0 - C (0 : ℂ), X 1 - C (-1 / 2 : ℂ)} : Set (MvPolynomial (Fin 2) ℂ)) := by
  have h : (X 1 : MvPolynomial (Fin 2) ℂ) - C (-1 / 2 : ℂ) = X 1 + C (1 / 2 : ℂ) := by
    rw [neg_div, map_neg, sub_neg_eq_add]
  simp [I₂, h]

lemma I₃_eq :
    I₃ = Ideal.span ({X 0 - C (-1 / 2 : ℂ), X 1 - C (0 : ℂ)} : Set (MvPolynomial (Fin 2) ℂ)) := by
  have h : (X 0 : MvPolynomial (Fin 2) ℂ) - C (-1 / 2 : ℂ) = X 0 + C (1 / 2 : ℂ) := by
    rw [neg_div, map_neg, sub_neg_eq_add]
  simp [I₃, h]

lemma I₄_eq :
    I₄ = Ideal.span ({X 0 - C (1 / 2 : ℂ), X 1 - C (1 / 2 : ℂ)} : Set (MvPolynomial (Fin 2) ℂ)) :=
  rfl

lemma mem_I₁ (f : MvPolynomial (Fin 2) ℂ) : f ∈ I₁ ↔ eval ![0, 0] f = 0 := by
  rw [I₁_eq, mem_span_sub_iff]

lemma mem_I₂ (f : MvPolynomial (Fin 2) ℂ) : f ∈ I₂ ↔ eval ![0, -1 / 2] f = 0 := by
  rw [I₂_eq, mem_span_sub_iff]

lemma mem_I₃ (f : MvPolynomial (Fin 2) ℂ) : f ∈ I₃ ↔ eval ![-1 / 2, 0] f = 0 := by
  rw [I₃_eq, mem_span_sub_iff]

lemma mem_I₄ (f : MvPolynomial (Fin 2) ℂ) : f ∈ I₄ ↔ eval ![1 / 2, 1 / 2] f = 0 := by
  rw [I₄_eq, mem_span_sub_iff]

lemma common_zeros (a b : ℂ) :
    (eval ![a, b] p₁ = 0 ∧ eval ![a, b] p₂ = 0) ↔
      (a = 0 ∧ b = 0) ∨ (a = -1 / 2 ∧ b = 0) ∨ (a = 0 ∧ b = -1 / 2) ∨
        (a = 1 / 2 ∧ b = 1 / 2) := by
  simp only [p₁, p₂, map_mul, map_add, map_sub, map_one, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.mp h1 with ha | h1'
    · rcases mul_eq_zero.mp h2 with hb | h2'
      · exact Or.inl ⟨ha, hb⟩
      · right; right; left
        refine ⟨ha, ?_⟩
        linear_combination (h2' + 4 * ha) / 2
    · rcases mul_eq_zero.mp h2 with hb | h2'
      · right; left
        refine ⟨?_, hb⟩
        linear_combination (h1' + 4 * hb) / 2
      · right; right; right
        constructor
        · linear_combination -(h1' + 2 * h2') / 6
        · linear_combination -(2 * h1' + h2') / 6
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

lemma C_half_mul_two : (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
  rw [← map_ofNat C 2, ← map_mul]; norm_num

lemma C_sixth_mul_six : (C (1 / 6 : ℂ) : MvPolynomial (Fin 2) ℂ) * 6 = 1 := by
  rw [← map_ofNat C 6, ← map_mul]; norm_num

lemma C_sixth_mul_three : (C (1 / 6 : ℂ) : MvPolynomial (Fin 2) ℂ) * 3 = C (1 / 2 : ℂ) := by
  rw [← map_ofNat C 3, ← map_mul]; congr 1; norm_num

lemma mem_span_x2 :
    (X 0 : MvPolynomial (Fin 2) ℂ) * X 0 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0) ∈
      Ideal.span ({p₁, p₂} : Set (MvPolynomial (Fin 2) ℂ)) := by
  rw [Ideal.mem_span_pair]
  refine ⟨C (1 / 2 : ℂ), 0, ?_⟩
  have h : (2 : MvPolynomial (Fin 2) ℂ) * (X 0 * X 0 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0)) =
      p₁ + X 0 * (C (1 / 2 : ℂ) * 2 - 1) := by
    simp only [p₁]; ring
  have h' : C (1 / 2 : ℂ) * p₁ = X 0 * X 0 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0) := by
    calc C (1 / 2 : ℂ) * p₁
        = C (1 / 2 : ℂ) * (p₁ + X 0 * (C (1 / 2 : ℂ) * 2 - 1)) := by
          rw [C_half_mul_two, sub_self, mul_zero, add_zero]
      _ = C (1 / 2 : ℂ) * (2 * (X 0 * X 0 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0))) := by
          rw [← h]
      _ = (C (1 / 2 : ℂ) * 2) * (X 0 * X 0 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0)) := by
          ring
      _ = X 0 * X 0 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0) := by
          rw [C_half_mul_two, one_mul]
  simpa using h'

lemma mem_span_y2 :
    (X 1 : MvPolynomial (Fin 2) ℂ) * X 1 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 1) ∈
      Ideal.span ({p₁, p₂} : Set (MvPolynomial (Fin 2) ℂ)) := by
  rw [Ideal.mem_span_pair]
  refine ⟨0, C (1 / 2 : ℂ), ?_⟩
  have h : (2 : MvPolynomial (Fin 2) ℂ) * (X 1 * X 1 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 1)) =
      p₂ + X 1 * (C (1 / 2 : ℂ) * 2 - 1) := by
    simp only [p₂]; ring
  have h' : C (1 / 2 : ℂ) * p₂ = X 1 * X 1 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 1) := by
    calc C (1 / 2 : ℂ) * p₂
        = C (1 / 2 : ℂ) * (p₂ + X 1 * (C (1 / 2 : ℂ) * 2 - 1)) := by
          rw [C_half_mul_two, sub_self, mul_zero, add_zero]
      _ = C (1 / 2 : ℂ) * (2 * (X 1 * X 1 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 1))) := by
          rw [← h]
      _ = (C (1 / 2 : ℂ) * 2) * (X 1 * X 1 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 1)) := by
          ring
      _ = X 1 * X 1 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 1) := by
          rw [C_half_mul_two, one_mul]
  simpa using h'

lemma mem_span_x2y :
    (X 0 : MvPolynomial (Fin 2) ℂ) * X 0 * X 1 - C (1 / 2 : ℂ) * X 0 * X 1 ∈
      Ideal.span ({p₁, p₂} : Set (MvPolynomial (Fin 2) ℂ)) := by
  rw [Ideal.mem_span_pair]
  refine ⟨-C (1 / 6 : ℂ) * X 1, -2 * C (1 / 6 : ℂ) * X 0, ?_⟩
  have h : (-X 1) * p₁ + (-2 * X 0) * p₂ = 6 * (X 0 * X 0 * X 1) - 3 * (X 0 * X 1) := by
    simp only [p₁, p₂]; ring
  calc (-C (1 / 6 : ℂ) * X 1) * p₁ + (-2 * C (1 / 6 : ℂ) * X 0) * p₂
      = C (1 / 6 : ℂ) * ((-X 1) * p₁ + (-2 * X 0) * p₂) := by ring
    _ = C (1 / 6 : ℂ) * (6 * (X 0 * X 0 * X 1) - 3 * (X 0 * X 1)) := by rw [h]
    _ = (C (1 / 6 : ℂ) * 6) * (X 0 * X 0 * X 1) - (C (1 / 6 : ℂ) * 3) * (X 0 * X 1) := by ring
    _ = X 0 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0 * X 1 := by
        rw [C_sixth_mul_six, C_sixth_mul_three, one_mul]; ring

lemma mem_span_xy2 :
    (X 0 : MvPolynomial (Fin 2) ℂ) * X 1 * X 1 - C (1 / 2 : ℂ) * X 0 * X 1 ∈
      Ideal.span ({p₁, p₂} : Set (MvPolynomial (Fin 2) ℂ)) := by
  rw [Ideal.mem_span_pair]
  refine ⟨-2 * C (1 / 6 : ℂ) * X 1, -C (1 / 6 : ℂ) * X 0, ?_⟩
  have h : (-2 * X 1) * p₁ + (-X 0) * p₂ = 6 * (X 0 * X 1 * X 1) - 3 * (X 0 * X 1) := by
    simp only [p₁, p₂]; ring
  calc (-2 * C (1 / 6 : ℂ) * X 1) * p₁ + (-C (1 / 6 : ℂ) * X 0) * p₂
      = C (1 / 6 : ℂ) * ((-2 * X 1) * p₁ + (-X 0) * p₂) := by ring
    _ = C (1 / 6 : ℂ) * (6 * (X 0 * X 1 * X 1) - 3 * (X 0 * X 1)) := by rw [h]
    _ = (C (1 / 6 : ℂ) * 6) * (X 0 * X 1 * X 1) - (C (1 / 6 : ℂ) * 3) * (X 0 * X 1) := by ring
    _ = X 0 * X 1 * X 1 - C (1 / 2 : ℂ) * X 0 * X 1 := by
        rw [C_sixth_mul_six, C_sixth_mul_three, one_mul]; ring

lemma exists_normal_form (f : MvPolynomial (Fin 2) ℂ) :
    ∃ c₀ c₁ c₂ c₃ : ℂ,
      f - (C c₀ + C c₁ * X 0 + C c₂ * X 1 + C c₃ * X 0 * X 1) ∈
        Ideal.span ({p₁, p₂} : Set (MvPolynomial (Fin 2) ℂ)) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c, 0, 0, 0, ?_⟩
    simp
  | add p q hp hq =>
    rcases hp with ⟨a₀, a₁, a₂, a₃, hp⟩
    rcases hq with ⟨b₀, b₁, b₂, b₃, hq⟩
    refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, ?_⟩
    have h : p + q - (C (a₀ + b₀) + C (a₁ + b₁) * X 0 + C (a₂ + b₂) * X 1 +
        C (a₃ + b₃) * X 0 * X 1) =
        (p - (C a₀ + C a₁ * X 0 + C a₂ * X 1 + C a₃ * X 0 * X 1)) +
        (q - (C b₀ + C b₁ * X 0 + C b₂ * X 1 + C b₃ * X 0 * X 1)) := by
      simp only [map_add]; ring
    rw [h]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rcases hp with ⟨c₀, c₁, c₂, c₃, hp⟩
    set r : MvPolynomial (Fin 2) ℂ := C c₀ + C c₁ * X 0 + C c₂ * X 1 + C c₃ * X 0 * X 1
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · refine ⟨0, c₀ - c₁ * (1 / 2), 0, 2 * c₁ + c₂ + c₃ * (1 / 2), ?_⟩
      have hrem : r * X 0 - (C 0 + C (c₀ - c₁ * (1 / 2)) * X 0 + C 0 * X 1 +
          C (2 * c₁ + c₂ + c₃ * (1 / 2)) * X 0 * X 1) =
          C c₁ * (X 0 * X 0 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0)) +
          C c₃ * (X 0 * X 0 * X 1 - C (1 / 2 : ℂ) * X 0 * X 1) := by
        dsimp only [r]
        simp only [map_zero, map_sub, map_add, map_mul, map_ofNat]
        ring
      have hdiff : p * X 0 - (C 0 + C (c₀ - c₁ * (1 / 2)) * X 0 + C 0 * X 1 +
          C (2 * c₁ + c₂ + c₃ * (1 / 2)) * X 0 * X 1) =
          (p - r) * X 0 + (r * X 0 - (C 0 + C (c₀ - c₁ * (1 / 2)) * X 0 + C 0 * X 1 +
          C (2 * c₁ + c₂ + c₃ * (1 / 2)) * X 0 * X 1)) := by ring
      rw [hdiff, hrem]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ mem_span_x2)
          (Ideal.mul_mem_left _ _ mem_span_x2y))
    · refine ⟨0, 0, c₀ - c₂ * (1 / 2), c₁ + 2 * c₂ + c₃ * (1 / 2), ?_⟩
      have hrem : r * X 1 - (C 0 + C 0 * X 0 + C (c₀ - c₂ * (1 / 2)) * X 1 +
          C (c₁ + 2 * c₂ + c₃ * (1 / 2)) * X 0 * X 1) =
          C c₂ * (X 1 * X 1 - (2 * X 0 * X 1 - C (1 / 2 : ℂ) * X 1)) +
          C c₃ * (X 0 * X 1 * X 1 - C (1 / 2 : ℂ) * X 0 * X 1) := by
        dsimp only [r]
        simp only [map_zero, map_sub, map_add, map_mul, map_ofNat]
        ring
      have hdiff : p * X 1 - (C 0 + C 0 * X 0 + C (c₀ - c₂ * (1 / 2)) * X 1 +
          C (c₁ + 2 * c₂ + c₃ * (1 / 2)) * X 0 * X 1) =
          (p - r) * X 1 + (r * X 1 - (C 0 + C 0 * X 0 + C (c₀ - c₂ * (1 / 2)) * X 1 +
          C (c₁ + 2 * c₂ + c₃ * (1 / 2)) * X 0 * X 1)) := by ring
      rw [hdiff, hrem]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ mem_span_y2)
          (Ideal.mul_mem_left _ _ mem_span_xy2))

lemma span_le_inf :
    Ideal.span ({p₁, p₂} : Set (MvPolynomial (Fin 2) ℂ)) ≤ I₁ ⊓ I₂ ⊓ I₃ ⊓ I₄ := by
  rw [Ideal.span_le]
  intro f hf
  have h1 : eval ![0, 0] p₁ = 0 ∧ eval ![0, 0] p₂ = 0 :=
    (common_zeros 0 0).mpr (Or.inl ⟨rfl, rfl⟩)
  have h2 : eval ![0, -1 / 2] p₁ = 0 ∧ eval ![0, -1 / 2] p₂ = 0 :=
    (common_zeros 0 (-1 / 2)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h3 : eval ![-1 / 2, 0] p₁ = 0 ∧ eval ![-1 / 2, 0] p₂ = 0 :=
    (common_zeros (-1 / 2) 0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h4 : eval ![1 / 2, 1 / 2] p₁ = 0 ∧ eval ![1 / 2, 1 / 2] p₂ = 0 :=
    (common_zeros (1 / 2) (1 / 2)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  rcases hf with rfl | rfl
  · exact ⟨⟨⟨(mem_I₁ p₁).mpr h1.1, (mem_I₂ p₁).mpr h2.1⟩,
      (mem_I₃ p₁).mpr h3.1⟩, (mem_I₄ p₁).mpr h4.1⟩
  · exact ⟨⟨⟨(mem_I₁ p₂).mpr h1.2, (mem_I₂ p₂).mpr h2.2⟩,
      (mem_I₃ p₂).mpr h3.2⟩, (mem_I₄ p₂).mpr h4.2⟩

lemma span_eq_inf :
    Ideal.span ({p₁, p₂} : Set (MvPolynomial (Fin 2) ℂ)) = I₁ ⊓ I₂ ⊓ I₃ ⊓ I₄ := by
  apply le_antisymm span_le_inf
  intro f hf
  rcases exists_normal_form f with ⟨c₀, c₁, c₂, c₃, hfr⟩
  set r : MvPolynomial (Fin 2) ℂ := C c₀ + C c₁ * X 0 + C c₂ * X 1 + C c₃ * X 0 * X 1
  have hfr_inf : f - r ∈ I₁ ⊓ I₂ ⊓ I₃ ⊓ I₄ := span_le_inf hfr
  have hr_inf : r ∈ I₁ ⊓ I₂ ⊓ I₃ ⊓ I₄ := by
    have h : r = f - (f - r) := by ring
    rw [h]
    exact Submodule.sub_mem _ hf hfr_inf
  have e1 : eval ![0, 0] r = 0 := (mem_I₁ r).mp hr_inf.1.1.1
  have e2 : eval ![0, -1 / 2] r = 0 := (mem_I₂ r).mp hr_inf.1.1.2
  have e3 : eval ![-1 / 2, 0] r = 0 := (mem_I₃ r).mp hr_inf.1.2
  have e4 : eval ![1 / 2, 1 / 2] r = 0 := (mem_I₄ r).mp hr_inf.2
  simp only [r, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e1 e2 e3 e4
  have hc0 : c₀ = 0 := by linear_combination e1
  have hc2 : c₂ = 0 := by linear_combination 2 * e1 - 2 * e2
  have hc1 : c₁ = 0 := by linear_combination 2 * e1 - 2 * e3
  have hc3 : c₃ = 0 := by linear_combination 4 * e4 - 4 * e1 - 2 * hc1 - 2 * hc2
  have hr0 : r = 0 := by simp [r, hc0, hc1, hc2, hc3]
  rw [hr0, sub_zero] at hfr
  exact hfr

lemma sup_eq_top_of_mem {R : Type*} [CommRing R] {A B : Ideal R}
    {a b : R} (ha : a ∈ A) (hb : b ∈ B) (h : a + b = 1) : A ⊔ B = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, h⟩

lemma mul_eq_inf_of_sup_eq_top {R : Type*} [CommRing R] {A B : Ideal R}
    (h : A ⊔ B = ⊤) : A * B = A ⊓ B := by
  apply le_antisymm Ideal.mul_le_inf
  intro x ⟨hxA, hxB⟩
  have h1 : (1 : R) ∈ A ⊔ B := h ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨a, ha, b, hb, hab⟩
  have hxa : x * a ∈ A * B := by
    rw [mul_comm x a]; exact Ideal.mul_mem_mul ha hxB
  have hxb : x * b ∈ A * B := Ideal.mul_mem_mul hxA hb
  have hx : x = x * a + x * b := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * (a + b) := by rw [hab]
      _ = x * a + x * b := mul_add x a b
  rw [hx]
  exact Ideal.add_mem _ hxa hxb

lemma sup_mul_eq_top {R : Type*} [CommRing R] {A B C : Ideal R}
    (hAC : A ⊔ C = ⊤) (hBC : B ⊔ C = ⊤) : A * B ⊔ C = ⊤ := by
  rw [Ideal.eq_top_iff_one] at hAC hBC ⊢
  rcases Submodule.mem_sup.mp hAC with ⟨a, ha, c₁, hc₁, h1⟩
  rcases Submodule.mem_sup.mp hBC with ⟨b, hb, c₂, hc₂, h2⟩
  refine Submodule.mem_sup.mpr ⟨a * b, Ideal.mul_mem_mul ha hb,
    a * c₂ + c₁ * b + c₁ * c₂, ?_, ?_⟩
  · exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hc₂)
      (Ideal.mul_mem_right _ _ hc₁)) (Ideal.mul_mem_left _ _ hc₂)
  · calc a * b + (a * c₂ + c₁ * b + c₁ * c₂)
        = (a + c₁) * (b + c₂) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1

lemma sup_span_sub_eq_top {a₁ b₁ a₂ b₂ : ℂ} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    Ideal.span ({X 0 - C a₁, X 1 - C b₁} : Set (MvPolynomial (Fin 2) ℂ)) ⊔
    Ideal.span ({X 0 - C a₂, X 1 - C b₂} : Set (MvPolynomial (Fin 2) ℂ)) = ⊤ := by
  rcases h with ha | hb
  · have hne : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr ha.symm
    refine sup_eq_top_of_mem (a := C (a₂ - a₁)⁻¹ * (X 0 - C a₁))
      (b := 1 - C (a₂ - a₁)⁻¹ * (X 0 - C a₁)) ?_ ?_ (by ring)
    · rw [mem_span_sub_iff]; simp
    · rw [mem_span_sub_iff]; simp [inv_mul_cancel₀ hne]
  · have hne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
    refine sup_eq_top_of_mem (a := C (b₂ - b₁)⁻¹ * (X 1 - C b₁))
      (b := 1 - C (b₂ - b₁)⁻¹ * (X 1 - C b₁)) ?_ ?_ (by ring)
    · rw [mem_span_sub_iff]; simp
    · rw [mem_span_sub_iff]; simp [inv_mul_cancel₀ hne]

lemma prod_eq_inf : I₁ * I₂ * I₃ * I₄ = I₁ ⊓ I₂ ⊓ I₃ ⊓ I₄ := by
  have h12 : I₁ ⊔ I₂ = ⊤ := by
    rw [I₁_eq, I₂_eq]; exact sup_span_sub_eq_top (Or.inr (by norm_num))
  have h13 : I₁ ⊔ I₃ = ⊤ := by
    rw [I₁_eq, I₃_eq]; exact sup_span_sub_eq_top (Or.inl (by norm_num))
  have h14 : I₁ ⊔ I₄ = ⊤ := by
    rw [I₁_eq, I₄_eq]; exact sup_span_sub_eq_top (Or.inl (by norm_num))
  have h23 : I₂ ⊔ I₃ = ⊤ := by
    rw [I₂_eq, I₃_eq]; exact sup_span_sub_eq_top (Or.inl (by norm_num))
  have h24 : I₂ ⊔ I₄ = ⊤ := by
    rw [I₂_eq, I₄_eq]; exact sup_span_sub_eq_top (Or.inl (by norm_num))
  have h34 : I₃ ⊔ I₄ = ⊤ := by
    rw [I₃_eq, I₄_eq]; exact sup_span_sub_eq_top (Or.inl (by norm_num))
  have h12_3 : I₁ * I₂ ⊔ I₃ = ⊤ := sup_mul_eq_top h13 h23
  have h12_4 : I₁ * I₂ ⊔ I₄ = ⊤ := sup_mul_eq_top h14 h24
  have h123_4 : I₁ * I₂ * I₃ ⊔ I₄ = ⊤ := sup_mul_eq_top h12_4 h34
  rw [mul_eq_inf_of_sup_eq_top h123_4, mul_eq_inf_of_sup_eq_top h12_3,
    mul_eq_inf_of_sup_eq_top h12]

end OMA.P_arxiv_2510_00679

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_00679.main := by
  refine ⟨OMA.P_arxiv_2510_00679.common_zeros, ?_, OMA.P_arxiv_2510_00679.span_eq_inf⟩
  rw [OMA.P_arxiv_2510_00679.prod_eq_inf]
  exact OMA.P_arxiv_2510_00679.span_eq_inf
