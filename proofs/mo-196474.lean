import OMAStatements.S_mo_196474

namespace OMA.P_mo_196474

open OMA.S_mo_196474

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

@[simp] private lemma coe_three : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by
  change algebraMap ℤ_[3] ℚ_[3] (3 : ℤ_[3]) = 3
  exact map_ofNat (algebraMap ℤ_[3] ℚ_[3]) 3

private lemma coe_eq_of_eq {x y : ℤ_[3]} (h : x = y) : (x : ℚ_[3]) = (y : ℚ_[3]) :=
  congrArg Subtype.val h

/-- `L₁ = { x ∈ ℤ₃³ : x₀ ≡ x₁ ≡ x₂ (mod 3) }`. -/
private def L1 : Lattice 3 3 where
  carrier := {x : Fin 3 → ℚ_[3] |
    ∃ (a b₀ b₁ b₂ : ℤ_[3]),
      x 0 = (a : ℚ_[3]) + 3 * (b₀ : ℚ_[3]) ∧
      x 1 = (a : ℚ_[3]) + 3 * (b₁ : ℚ_[3]) ∧
      x 2 = (a : ℚ_[3]) + 3 * (b₂ : ℚ_[3])}
  add_mem' := by
    rintro x y ⟨a, b₀, b₁, b₂, hx0, hx1, hx2⟩ ⟨a', b₀', b₁', b₂', hy0, hy1, hy2⟩
    refine ⟨a + a', b₀ + b₀', b₁ + b₁', b₂ + b₂', ?_, ?_, ?_⟩ <;>
      simp [hx0, hx1, hx2, hy0, hy1, hy2] <;> ring
  zero_mem' := ⟨0, 0, 0, 0, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨a, b₀, b₁, b₂, hx0, hx1, hx2⟩
    refine ⟨c * a, c * b₀, c * b₁, c * b₂, ?_, ?_, ?_⟩ <;>
      simp [Pi.smul_apply, Algebra.smul_def, hx0, hx1, hx2] <;> ring

/-- `L₂ = { x ∈ ℤ₃³ : x₀ + x₁ + x₂ ≡ 0 (mod 3) }`. -/
private def L2 : Lattice 3 3 where
  carrier := {x : Fin 3 → ℚ_[3] |
    ∃ (c₀ c₁ c₂ d : ℤ_[3]),
      x 0 = (c₀ : ℚ_[3]) ∧ x 1 = (c₁ : ℚ_[3]) ∧ x 2 = (c₂ : ℚ_[3]) ∧
      c₀ + c₁ + c₂ = 3 * d}
  add_mem' := by
    rintro x y ⟨c₀, c₁, c₂, d, hx0, hx1, hx2, hsum⟩ ⟨c₀', c₁', c₂', d', hy0, hy1, hy2, hsum'⟩
    refine ⟨c₀ + c₀', c₁ + c₁', c₂ + c₂', d + d', ?_, ?_, ?_, ?_⟩
    · simp [hx0, hy0]
    · simp [hx1, hy1]
    · simp [hx2, hy2]
    · calc (c₀ + c₀') + (c₁ + c₁') + (c₂ + c₂')
          = (c₀ + c₁ + c₂) + (c₀' + c₁' + c₂') := by ring
        _ = 3 * d + 3 * d' := by rw [hsum, hsum']
        _ = 3 * (d + d') := by ring
  zero_mem' := ⟨0, 0, 0, 0, by simp, by simp, by simp, by ring⟩
  smul_mem' := by
    rintro r x ⟨c₀, c₁, c₂, d, hx0, hx1, hx2, hsum⟩
    refine ⟨r * c₀, r * c₁, r * c₂, r * d, ?_, ?_, ?_, ?_⟩
    · simp [Pi.smul_apply, Algebra.smul_def, hx0]
    · simp [Pi.smul_apply, Algebra.smul_def, hx1]
    · simp [Pi.smul_apply, Algebra.smul_def, hx2]
    · calc r * c₀ + r * c₁ + r * c₂ = r * (c₀ + c₁ + c₂) := by ring
        _ = r * (3 * d) := by rw [hsum]
        _ = 3 * (r * d) := by ring

private lemma three_ne_zero : (3 : ℚ_[3]) ≠ 0 := by norm_num

private lemma mul_three_eq_coe_three {x : ℚ_[3]} {z : ℤ_[3]}
    (h : 3 * x = 3 * (z : ℚ_[3])) : x = (z : ℚ_[3]) :=
  mul_left_cancel₀ three_ne_zero h

private lemma basis_mem_L1 :
    (![3, 0, 0] : Fin 3 → ℚ_[3]) ∈ L1 ∧
    (![0, 3, 0] : Fin 3 → ℚ_[3]) ∈ L1 ∧
    (![0, 0, 3] : Fin 3 → ℚ_[3]) ∈ L1 := by
  refine ⟨⟨0, 1, 0, 0, by simp, by simp, by simp⟩,
          ⟨0, 0, 1, 0, by simp, by simp, by simp⟩,
          ⟨0, 0, 0, 1, by simp, by simp, by simp⟩⟩

private lemma basis_mem_L2 :
    (![3, 0, 0] : Fin 3 → ℚ_[3]) ∈ L2 ∧
    (![0, 3, 0] : Fin 3 → ℚ_[3]) ∈ L2 ∧
    (![0, 0, 3] : Fin 3 → ℚ_[3]) ∈ L2 := by
  refine ⟨⟨3, 0, 0, 1, by simp, by simp, by simp, by ring⟩,
          ⟨0, 3, 0, 1, by simp, by simp, by simp, by ring⟩,
          ⟨0, 0, 3, 1, by simp, by simp, by simp, by ring⟩⟩

private lemma span_Q_eq_top_of_basis {L : Lattice 3 3}
    (h0 : (![3, 0, 0] : Fin 3 → ℚ_[3]) ∈ L)
    (h1 : (![0, 3, 0] : Fin 3 → ℚ_[3]) ∈ L)
    (h2 : (![0, 0, 3] : Fin 3 → ℚ_[3]) ∈ L) :
    Submodule.span ℚ_[3] (L : Set (Fin 3 → ℚ_[3])) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (x 0 / 3) • (![3, 0, 0] : Fin 3 → ℚ_[3]) +
      (x 1 / 3) • (![0, 3, 0] : Fin 3 → ℚ_[3]) +
      (x 2 / 3) • (![0, 0, 3] : Fin 3 → ℚ_[3]) := by
    ext i
    fin_cases i <;> simp [div_mul_cancel₀ _ three_ne_zero]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span h0))
    (Submodule.smul_mem _ _ (Submodule.subset_span h1)))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

private lemma full_L1 : Full L1 := by
  refine ⟨?_, span_Q_eq_top_of_basis basis_mem_L1.1 basis_mem_L1.2.1 basis_mem_L1.2.2⟩
  have hspan : L1 = Submodule.span ℤ_[3]
      ({ ![1, 1, 1], ![3, 0, 0], ![0, 3, 0], ![0, 0, 3] } : Set (Fin 3 → ℚ_[3])) := by
    apply le_antisymm
    · rintro x ⟨a, b₀, b₁, b₂, hx0, hx1, hx2⟩
      have hx : x = a • (![1, 1, 1] : Fin 3 → ℚ_[3]) +
          b₀ • (![3, 0, 0] : Fin 3 → ℚ_[3]) +
          b₁ • (![0, 3, 0] : Fin 3 → ℚ_[3]) +
          b₂ • (![0, 0, 3] : Fin 3 → ℚ_[3]) := by
        ext i
        fin_cases i <;> simp [Pi.smul_apply, Algebra.smul_def, hx0, hx1, hx2, mul_comm]
      rw [hx]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by simp, by simp, by simp⟩
      · exact basis_mem_L1.1
      · exact basis_mem_L1.2.1
      · exact basis_mem_L1.2.2
  rw [hspan]
  exact Module.Finite.span_of_finite ℤ_[3] (Set.toFinite _)

private lemma full_L2 : Full L2 := by
  refine ⟨?_, span_Q_eq_top_of_basis basis_mem_L2.1 basis_mem_L2.2.1 basis_mem_L2.2.2⟩
  have hspan : L2 = Submodule.span ℤ_[3]
      ({ ![1, -1, 0], ![1, 0, -1], ![3, 0, 0] } : Set (Fin 3 → ℚ_[3])) := by
    apply le_antisymm
    · rintro x ⟨c₀, c₁, c₂, d, hx0, hx1, hx2, hsum⟩
      have hc0 : (c₀ : ℚ_[3]) = -(c₁ : ℚ_[3]) - (c₂ : ℚ_[3]) + 3 * (d : ℚ_[3]) := by
        have hsum' : (c₀ : ℚ_[3]) + (c₁ : ℚ_[3]) + (c₂ : ℚ_[3]) = 3 * (d : ℚ_[3]) := by
          have := coe_eq_of_eq hsum
          simpa using this
        linear_combination hsum'
      have hx : x = (-c₁) • (![1, -1, 0] : Fin 3 → ℚ_[3]) +
          (-c₂) • (![1, 0, -1] : Fin 3 → ℚ_[3]) +
          d • (![3, 0, 0] : Fin 3 → ℚ_[3]) := by
        ext i
        fin_cases i
        · simp [Pi.smul_apply, Algebra.smul_def, hx0, hc0]; ring
        · simp [Pi.smul_apply, Algebra.smul_def, hx1]
        · simp [Pi.smul_apply, Algebra.smul_def, hx2]
      rw [hx]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact ⟨1, -1, 0, 0, by simp, by simp, by simp, by ring⟩
      · exact ⟨1, 0, -1, 0, by simp, by simp, by simp, by ring⟩
      · exact basis_mem_L2.1
  rw [hspan]
  exact Module.Finite.span_of_finite ℤ_[3] (Set.toFinite _)

/-- Common stabilizer condition for both `L1` and `L2`: every coordinate `u i` is a `3`-adic
unit, and all three coordinates are congruent modulo `3`. -/
private def GoodStab (u : Fin 3 → ℚ_[3]ˣ) : Prop :=
  (∀ i : Fin 3, ∃ v : ℤ_[3], (u i : ℚ_[3]) = (v : ℚ_[3])) ∧
  (∀ i : Fin 3, ∃ w : ℤ_[3], ((u i)⁻¹ : ℚ_[3]) = (w : ℚ_[3])) ∧
  (∃ d₁ d₂ : ℤ_[3],
    (u 1 : ℚ_[3]) - (u 0 : ℚ_[3]) = 3 * (d₁ : ℚ_[3]) ∧
    (u 2 : ℚ_[3]) - (u 0 : ℚ_[3]) = 3 * (d₂ : ℚ_[3]))

private lemma mem_L1_single_imp {y : ℚ_[3]} {j : Fin 3}
    (h : (fun i : Fin 3 => if i = j then 3 * y else 0) ∈ L1) :
    ∃ z : ℤ_[3], y = (z : ℚ_[3]) := by
  rcases h with ⟨a, b₀, b₁, b₂, h0, h1, h2⟩
  fin_cases j
  · simp at h0 h1 h2
    have ha : (a : ℚ_[3]) = -(3 * (b₁ : ℚ_[3])) := by linear_combination h1.symm
    refine ⟨b₀ - b₁, mul_three_eq_coe_three ?_⟩
    rw [h0, ha]; push_cast; ring
  · simp at h0 h1 h2
    have ha : (a : ℚ_[3]) = -(3 * (b₀ : ℚ_[3])) := by linear_combination h0.symm
    refine ⟨b₁ - b₀, mul_three_eq_coe_three ?_⟩
    rw [h1, ha]; push_cast; ring
  · simp at h0 h1 h2
    have ha : (a : ℚ_[3]) = -(3 * (b₀ : ℚ_[3])) := by linear_combination h0.symm
    refine ⟨b₂ - b₀, mul_three_eq_coe_three ?_⟩
    rw [h2, ha]; push_cast; ring

private lemma mem_L2_single_imp {y : ℚ_[3]} {j : Fin 3}
    (h : (fun i : Fin 3 => if i = j then 3 * y else 0) ∈ L2) :
    ∃ z : ℤ_[3], y = (z : ℚ_[3]) := by
  rcases h with ⟨c₀, c₁, c₂, d, h0, h1, h2, hsum⟩
  have hsum' : (c₀ : ℚ_[3]) + (c₁ : ℚ_[3]) + (c₂ : ℚ_[3]) = 3 * (d : ℚ_[3]) := by
    have := coe_eq_of_eq hsum
    simpa using this
  fin_cases j <;> simp at h0 h1 h2
  · refine ⟨d, mul_three_eq_coe_three ?_⟩
    linear_combination h0 + h1 + h2 + hsum'
  · refine ⟨d, mul_three_eq_coe_three ?_⟩
    linear_combination h0 + h1 + h2 + hsum'
  · refine ⟨d, mul_three_eq_coe_three ?_⟩
    linear_combination h0 + h1 + h2 + hsum'

private lemma goodStab_inv {u : Fin 3 → ℚ_[3]ˣ} (hu : GoodStab u) :
    GoodStab (fun i => (u i)⁻¹) := by
  rcases hu with ⟨hv, hw, d₁, d₂, hd₁, hd₂⟩
  rcases hw 0 with ⟨w₀, hw₀⟩
  rcases hw 1 with ⟨w₁, hw₁⟩
  rcases hw 2 with ⟨w₂, hw₂⟩
  refine ⟨fun i => by simpa only [Units.val_inv_eq_inv_val] using hw i, ?_,
    -w₀ * w₁ * d₁, -w₀ * w₂ * d₂, ?_, ?_⟩
  · intro i; simpa using hv i
  · have h1 : ((u 1 : ℚ_[3])⁻¹) * (u 1 : ℚ_[3]) = 1 := by
      simpa only [Units.val_inv_eq_inv_val] using Units.inv_mul (u 1)
    have h0 : ((u 0 : ℚ_[3])⁻¹) * (u 0 : ℚ_[3]) = 1 := by
      simpa only [Units.val_inv_eq_inv_val] using Units.inv_mul (u 0)
    have hdiff : ((u 1 : ℚ_[3])⁻¹) - ((u 0 : ℚ_[3])⁻¹) =
        -((u 0 : ℚ_[3])⁻¹) * ((u 1 : ℚ_[3])⁻¹) * ((u 1 : ℚ_[3]) - (u 0 : ℚ_[3])) := by
      linear_combination ((u 0 : ℚ_[3])⁻¹) * h1 - ((u 1 : ℚ_[3])⁻¹) * h0
    simp only [Units.val_inv_eq_inv_val]
    rw [hdiff, hd₁, hw₀, hw₁]; push_cast; ring
  · have h2 : ((u 2 : ℚ_[3])⁻¹) * (u 2 : ℚ_[3]) = 1 := by
      simpa only [Units.val_inv_eq_inv_val] using Units.inv_mul (u 2)
    have h0 : ((u 0 : ℚ_[3])⁻¹) * (u 0 : ℚ_[3]) = 1 := by
      simpa only [Units.val_inv_eq_inv_val] using Units.inv_mul (u 0)
    have hdiff : ((u 2 : ℚ_[3])⁻¹) - ((u 0 : ℚ_[3])⁻¹) =
        -((u 0 : ℚ_[3])⁻¹) * ((u 2 : ℚ_[3])⁻¹) * ((u 2 : ℚ_[3]) - (u 0 : ℚ_[3])) := by
      linear_combination ((u 0 : ℚ_[3])⁻¹) * h2 - ((u 2 : ℚ_[3])⁻¹) * h0
    simp only [Units.val_inv_eq_inv_val]
    rw [hdiff, hd₂, hw₀, hw₂]; push_cast; ring

private lemma goodStab_preserves_L1 {u : Fin 3 → ℚ_[3]ˣ} (hu : GoodStab u)
    {x : Fin 3 → ℚ_[3]} (hx : x ∈ L1) : (fun i => (u i : ℚ_[3]) * x i) ∈ L1 := by
  rcases hu with ⟨hv, _, d₁, d₂, hd₁, hd₂⟩
  rcases hv 0 with ⟨v₀, hv₀⟩
  rcases hv 1 with ⟨v₁, hv₁⟩
  rcases hv 2 with ⟨v₂, hv₂⟩
  rcases hx with ⟨a, b₀, b₁, b₂, hx0, hx1, hx2⟩
  refine ⟨v₀ * a, v₀ * b₀, v₁ * b₁ + d₁ * a, v₂ * b₂ + d₂ * a, ?_, ?_, ?_⟩
  · simp [hv₀, hx0]; ring
  · have hv1' : (v₁ : ℚ_[3]) = (v₀ : ℚ_[3]) + 3 * (d₁ : ℚ_[3]) := by
      linear_combination hd₁ + hv₀ - hv₁
    simp only [hx1, hv₁]; push_cast; linear_combination (a : ℚ_[3]) * hv1'
  · have hv2' : (v₂ : ℚ_[3]) = (v₀ : ℚ_[3]) + 3 * (d₂ : ℚ_[3]) := by
      linear_combination hd₂ + hv₀ - hv₂
    simp only [hx2, hv₂]; push_cast; linear_combination (a : ℚ_[3]) * hv2'

private lemma goodStab_preserves_L2 {u : Fin 3 → ℚ_[3]ˣ} (hu : GoodStab u)
    {x : Fin 3 → ℚ_[3]} (hx : x ∈ L2) : (fun i => (u i : ℚ_[3]) * x i) ∈ L2 := by
  rcases hu with ⟨hv, _, d₁, d₂, hd₁, hd₂⟩
  rcases hv 0 with ⟨v₀, hv₀⟩
  rcases hv 1 with ⟨v₁, hv₁⟩
  rcases hv 2 with ⟨v₂, hv₂⟩
  rcases hx with ⟨c₀, c₁, c₂, d, hx0, hx1, hx2, hsum⟩
  have hv1' : v₁ = v₀ + 3 * d₁ := by
    apply Subtype.coe_injective
    simp only [PadicInt.coe_add, PadicInt.coe_mul, coe_three]
    linear_combination hd₁ + hv₀ - hv₁
  have hv2' : v₂ = v₀ + 3 * d₂ := by
    apply Subtype.coe_injective
    simp only [PadicInt.coe_add, PadicInt.coe_mul, coe_three]
    linear_combination hd₂ + hv₀ - hv₂
  refine ⟨v₀ * c₀, v₁ * c₁, v₂ * c₂, v₀ * d + d₁ * c₁ + d₂ * c₂, ?_, ?_, ?_, ?_⟩
  · simp [hv₀, hx0]
  · simp [hv₁, hx1]
  · simp [hv₂, hx2]
  · rw [hv1', hv2']
    calc v₀ * c₀ + (v₀ + 3 * d₁) * c₁ + (v₀ + 3 * d₂) * c₂
        = v₀ * (c₀ + c₁ + c₂) + 3 * (d₁ * c₁ + d₂ * c₂) := by ring
      _ = v₀ * (3 * d) + 3 * (d₁ * c₁ + d₂ * c₂) := by rw [hsum]
      _ = 3 * (v₀ * d + d₁ * c₁ + d₂ * c₂) := by ring

private lemma related_L1_iff (u : Fin 3 → ℚ_[3]ˣ) : Related u L1 L1 ↔ GoodStab u := by
  constructor
  · intro h
    have hsingle_mem : ∀ j : Fin 3, (fun i : Fin 3 => if i = j then (3 : ℚ_[3]) else 0) ∈ L1 := by
      intro j; fin_cases j
      · convert basis_mem_L1.1 using 1; ext i; fin_cases i <;> simp
      · convert basis_mem_L1.2.1 using 1; ext i; fin_cases i <;> simp
      · convert basis_mem_L1.2.2 using 1; ext i; fin_cases i <;> simp
    have hv : ∀ j : Fin 3, ∃ v : ℤ_[3], (u j : ℚ_[3]) = (v : ℚ_[3]) := by
      intro j
      have hm := (h (fun i => if i = j then (3 : ℚ_[3]) else 0)).mp (hsingle_mem j)
      refine mem_L1_single_imp (j := j) ?_
      convert hm using 1
      ext i; by_cases hij : i = j <;> simp [hij, mul_comm]
    have hw : ∀ j : Fin 3, ∃ w : ℤ_[3], ((u j)⁻¹ : ℚ_[3]) = (w : ℚ_[3]) := by
      intro j
      have hm := (h (fun i => if i = j then 3 * ((u j)⁻¹ : ℚ_[3]) else 0)).mpr ?_
      · exact mem_L1_single_imp (j := j) hm
      · convert hsingle_mem j using 1
        ext i; by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Units.val_inv_eq_inv_val]
          rw [mul_left_comm, mul_inv_cancel₀ (u i).ne_zero, mul_one]
        · simp [hij]
    have h111 : (![1, 1, 1] : Fin 3 → ℚ_[3]) ∈ L1 :=
      ⟨1, 0, 0, 0, by simp, by simp, by simp⟩
    rcases (h ![1, 1, 1]).mp h111 with ⟨a, b₀, b₁, b₂, h0, h1, h2⟩
    simp at h0 h1 h2
    refine ⟨hv, hw, b₁ - b₀, b₂ - b₀, ?_, ?_⟩
    · rw [h1, h0]; push_cast; ring
    · rw [h2, h0]; push_cast; ring
  · intro hu x
    refine ⟨goodStab_preserves_L1 hu, fun hx => ?_⟩
    have hinv := goodStab_preserves_L1 (goodStab_inv hu) hx
    convert hinv using 1
    ext i; simp [← mul_assoc]

private lemma related_L2_iff (u : Fin 3 → ℚ_[3]ˣ) : Related u L2 L2 ↔ GoodStab u := by
  constructor
  · intro h
    have hsingle_mem : ∀ j : Fin 3, (fun i : Fin 3 => if i = j then (3 : ℚ_[3]) else 0) ∈ L2 := by
      intro j; fin_cases j
      · convert basis_mem_L2.1 using 1; ext i; fin_cases i <;> simp
      · convert basis_mem_L2.2.1 using 1; ext i; fin_cases i <;> simp
      · convert basis_mem_L2.2.2 using 1; ext i; fin_cases i <;> simp
    have hv : ∀ j : Fin 3, ∃ v : ℤ_[3], (u j : ℚ_[3]) = (v : ℚ_[3]) := by
      intro j
      have hm := (h (fun i => if i = j then (3 : ℚ_[3]) else 0)).mp (hsingle_mem j)
      refine mem_L2_single_imp (j := j) ?_
      convert hm using 1
      ext i; by_cases hij : i = j <;> simp [hij, mul_comm]
    have hw : ∀ j : Fin 3, ∃ w : ℤ_[3], ((u j)⁻¹ : ℚ_[3]) = (w : ℚ_[3]) := by
      intro j
      have hm := (h (fun i => if i = j then 3 * ((u j)⁻¹ : ℚ_[3]) else 0)).mpr ?_
      · exact mem_L2_single_imp (j := j) hm
      · convert hsingle_mem j using 1
        ext i; by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Units.val_inv_eq_inv_val]
          rw [mul_left_comm, mul_inv_cancel₀ (u i).ne_zero, mul_one]
        · simp [hij]
    have h12 : (![1, -1, 0] : Fin 3 → ℚ_[3]) ∈ L2 :=
      ⟨1, -1, 0, 0, by simp, by simp, by simp, by ring⟩
    have h13 : (![1, 0, -1] : Fin 3 → ℚ_[3]) ∈ L2 :=
      ⟨1, 0, -1, 0, by simp, by simp, by simp, by ring⟩
    rcases (h ![1, -1, 0]).mp h12 with ⟨c₀, c₁, c₂, d₁, hc0, hc1, hc2, hsum1⟩
    rcases (h ![1, 0, -1]).mp h13 with ⟨e₀, e₁, e₂, d₂, he0, he1, he2, hsum2⟩
    simp at hc0 hc1 hc2 he0 he1 he2
    have hs1 : (c₀ : ℚ_[3]) + (c₁ : ℚ_[3]) + (c₂ : ℚ_[3]) = 3 * (d₁ : ℚ_[3]) := by
      have := coe_eq_of_eq hsum1; simpa using this
    have hs2 : (e₀ : ℚ_[3]) + (e₁ : ℚ_[3]) + (e₂ : ℚ_[3]) = 3 * (d₂ : ℚ_[3]) := by
      have := coe_eq_of_eq hsum2; simpa using this
    refine ⟨hv, hw, -d₁, -d₂, ?_, ?_⟩
    · push_cast; linear_combination -(hc0 + hc1 + hc2) - hs1
    · push_cast; linear_combination -(he0 + he1 + he2) - hs2
  · intro hu x
    refine ⟨goodStab_preserves_L2 hu, fun hx => ?_⟩
    have hinv := goodStab_preserves_L2 (goodStab_inv hu) hx
    convert hinv using 1
    ext i; simp [← mul_assoc]

private lemma not_related_L1_L2 (u : Fin 3 → ℚ_[3]ˣ) : ¬ Related u L1 L2 := by
  intro h
  -- First, `u 0 ∈ ℤ_[3]`: apply `→` to `![3, 0, 0] ∈ L1`.
  have hm1 := (h ![3, 0, 0]).mp basis_mem_L1.1
  have hu0 : ∃ v₀ : ℤ_[3], (u 0 : ℚ_[3]) = (v₀ : ℚ_[3]) := by
    refine mem_L2_single_imp (j := 0) ?_
    convert hm1 using 1
    ext i; fin_cases i <;> simp [mul_comm]
  rcases hu0 with ⟨v₀, hv₀⟩
  -- Next, apply `←` to `![(u 0)⁻¹, -(u 1)⁻¹, 0]`, whose image is `![1, -1, 0] ∈ L2`.
  have h12 : (![1, -1, 0] : Fin 3 → ℚ_[3]) ∈ L2 :=
    ⟨1, -1, 0, 0, by simp, by simp, by simp, by ring⟩
  have hm2 : (![((u 0)⁻¹ : ℚ_[3]), -((u 1)⁻¹ : ℚ_[3]), 0] : Fin 3 → ℚ_[3]) ∈ L1 := by
    apply (h _).mpr
    convert h12 using 1
    ext i; fin_cases i <;> simp
  rcases hm2 with ⟨a, b₀, b₁, b₂, h0, _, h2⟩
  simp at h0 h2
  have ha : (a : ℚ_[3]) = -(3 * (b₂ : ℚ_[3])) := by linear_combination h2.symm
  have hinv0 : ((u 0)⁻¹ : ℚ_[3]) = 3 * ((b₀ - b₂ : ℤ_[3]) : ℚ_[3]) := by
    rw [h0, ha]; push_cast; ring
  have h1eq : (1 : ℤ_[3]) = 3 * (v₀ * (b₀ - b₂)) := by
    apply Subtype.coe_injective
    have hu_mul : (u 0 : ℚ_[3]) * ((u 0 : ℚ_[3]))⁻¹ = 1 := mul_inv_cancel₀ (u 0).ne_zero
    have hinv0' : (u 0 : ℚ_[3])⁻¹ = 3 * ((b₀ - b₂ : ℤ_[3]) : ℚ_[3]) := by
      simpa [Units.val_inv_eq_inv_val] using hinv0
    calc ((1 : ℤ_[3]) : ℚ_[3]) = 1 := by simp
      _ = (u 0 : ℚ_[3]) * (u 0 : ℚ_[3])⁻¹ := hu_mul.symm
      _ = (v₀ : ℚ_[3]) * (3 * ((b₀ - b₂ : ℤ_[3]) : ℚ_[3])) := by rw [hinv0', hv₀]
      _ = ((3 * (v₀ * (b₀ - b₂)) : ℤ_[3]) : ℚ_[3]) := by
          have h3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by
            change algebraMap ℤ_[3] ℚ_[3] (3 : ℤ_[3]) = 3
            exact map_ofNat (algebraMap ℤ_[3] ℚ_[3]) 3
          push_cast
          rw [h3]
          ring
  have hnorm : ‖(1 : ℤ_[3])‖ = ‖(3 : ℤ_[3]) * (v₀ * (b₀ - b₂))‖ := congrArg norm h1eq
  have hp3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 3))
  rw [norm_one, norm_mul, hp3] at hnorm
  have hle : ‖v₀ * (b₀ - b₂)‖ ≤ 1 := PadicInt.norm_le_one _
  have hlt : (3 : ℝ)⁻¹ * ‖v₀ * (b₀ - b₂)‖ < 1 := by
    calc (3 : ℝ)⁻¹ * ‖v₀ * (b₀ - b₂)‖ ≤ (3 : ℝ)⁻¹ * 1 := by nlinarith
      _ < 1 := by norm_num
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  intro h
  have hstab : ∀ u : Fin 3 → ℚ_[3]ˣ, Related u L1 L1 ↔ Related u L2 L2 := fun u => by
    rw [related_L1_iff, related_L2_iff]
  obtain ⟨u, hu⟩ := h 3 (by norm_num) 3 L1 L2 full_L1 full_L2 hstab
  exact not_related_L1_L2 u hu

end OMA.P_mo_196474

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) :=
  OMA.P_mo_196474.disproof
