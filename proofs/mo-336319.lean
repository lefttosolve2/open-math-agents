import OMAStatements.S_mo_336319

open Finset Matrix OMA.S_mo_336319

namespace OMA.X_mo_336319

lemma e_ne_zero : e ≠ 0 := by
  intro h
  have he := congrArg (fun x : L => x.val 0 1) h
  simpa [e, Matrix.single_apply] using he

lemma centralizer_component (y : L) : ⁅e, y⁆ = 0 ↔ ∃ a : ℂ, y = a • e := by
  constructor
  · intro h
    have hb : (⁅e, y⁆ : L).val = 0 := congrArg Subtype.val h
    rw [LieAlgebra.SpecialLinear.sl_bracket] at hb
    have h₁ := congrArg (fun x : Matrix (Fin 2) (Fin 2) ℂ => x 0 0) hb
    have h₂ := congrArg (fun x : Matrix (Fin 2) (Fin 2) ℂ => x 0 1) hb
    norm_num [e, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single_apply] at h₁ h₂
    have ht : y.val 0 0 + y.val 1 1 = 0 := by
      have hy : Matrix.trace y.val = 0 := y.property
      simpa [Matrix.trace, Fin.sum_univ_two] using hy
    have h₃ : y.val 0 0 = 0 := by linear_combination (ht - h₂) / 2
    have h₄ : y.val 1 1 = 0 := by linear_combination ht - h₃
    refine ⟨y.val 0 1, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, Matrix.single_apply, h₁, h₃, h₄]
  · rintro ⟨a, rfl⟩
    simp [lie_smul]

noncomputable def diagonalElement : L :=
  LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1

lemma bracket_diagonal : ⁅diagonalElement, e⁆ = (2 : ℂ) • e := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalElement, e, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

lemma homogeneous_polynomial {E : Type*} [Ring E] [Algebra ℂ E]
    (D : E →ₗ[ℂ] E) (X Y : E) (hx : ∀ k : ℕ, D (X ^ k) = (k : ℂ) • X ^ k)
    (hy : D Y = Y)
    (h : Y ∈ Algebra.adjoin ℂ {X}) : ∃ c : ℂ, Y = c • X := by
  have H (n : ℕ) : ∀ c : ℕ → ℂ, Y = ∑ k ∈ range n, c k • X ^ k →
      ∃ c : ℂ, Y = c • X := by
    induction n with
    | zero =>
      intro c hh
      exact ⟨0, by simpa using hh⟩
    | succ n ih =>
      intro c hh
      rw [sum_range_succ] at hh
      by_cases hn : n = 1
      · subst n
        refine ⟨c 1, ?_⟩
        simp only [sum_range_one, pow_zero, pow_one] at hh
        calc
          Y = D Y := hy.symm
          _ = c 1 • X := by
            rw [hh, map_add, map_smul, map_smul, ← pow_zero X, hx 0]
            simp only [Nat.cast_zero, zero_smul, smul_zero, zero_add]
            rw [← pow_one X, hx 1]
            simp
      · let d := (1 : ℂ) - n
        have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hn))
        let F := D - (n : ℂ) • LinearMap.id
        have hY : F Y = d • Y := by simp [F, d, hy, sub_smul]
        have hX (k : ℕ) : F (c k • X ^ k) =
            (((k : ℂ) - n) * c k) • X ^ k := by
          change D (c k • X ^ k) - (n : ℂ) • (c k • X ^ k) = _
          rw [map_smul, hx, smul_smul, smul_smul, ← sub_smul]
          congr 1
          ring
        have hs := congrArg F hh
        rw [hY, map_add, map_sum] at hs
        simp_rw [hX] at hs
        simp only [sub_self, zero_mul, zero_smul, add_zero] at hs
        apply ih (fun k => d⁻¹ * (((k : ℂ) - n) * c k))
        calc
          Y = d⁻¹ • (d • Y) := (inv_smul_smul₀ hd Y).symm
          _ = _ := by rw [hs, smul_sum]; simp_rw [smul_smul]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p, hp⟩ := h
  change Polynomial.aeval X p = Y at hp
  rw [Polynomial.aeval_eq_sum_range] at hp
  exact H _ _ hp.symm

end OMA.X_mo_336319

open OMA.X_mo_336319

theorem OMA.solution : type_of% @OMA.S_mo_336319.main := by
  constructor
  · rintro ⟨u, v⟩
    change (⁅e, u⁆, ⁅e, v⁆) = (0, 0) ↔ ∃ a b : ℂ, (u, v) = (a • e, b • e)
    rw [Prod.mk.injEq, centralizer_component, centralizer_component]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨a, b, Prod.ext ha hb⟩
    · rintro ⟨a, b, h⟩
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩
  · intro V _ _ _ _ hfaithful hmem
    letI : LieRing (Module.End ℂ V) := LieRing.ofAssociativeRing
    let ρ := (LieModule.toEnd ℂ (L × L) V).toLinearMap
    let X := ρ (e, e)
    let Y := ρ (e, 0)
    let Z := ρ (diagonalElement, diagonalElement)
    let D : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V :=
      (1 / 2 : ℂ) • (LinearMap.mul ℂ _ Z - (LinearMap.mul ℂ _).flip Z)
    have hD (T : Module.End ℂ V) : D T = (1 / 2 : ℂ) • (Z * T - T * Z) := rfl
    have hderiv (T S : Module.End ℂ V) : D (T * S) = D T * S + T * D S := by
      simp only [hD, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
      congr 1
      noncomm_ring
    have hcomm (x y : L × L) : ρ x * ρ y - ρ y * ρ x = ρ ⁅x, y⁆ := by
      ext v
      change ⁅x, ⁅y, v⁆⁆ - ⁅y, ⁅x, v⁆⁆ = ⁅⁅x, y⁆, v⁆
      exact (lie_lie x y v).symm
    have hDX : D X = X := by
      rw [hD]
      rw [show Z * X - X * Z = ρ ⁅(diagonalElement, diagonalElement), (e, e)⁆ from
        hcomm _ _]
      change (1 / 2 : ℂ) • ρ (⁅diagonalElement, e⁆, ⁅diagonalElement, e⁆) = _
      rw [bracket_diagonal]
      change (1 / 2 : ℂ) • ρ ((2 : ℂ) • ((e, e) : L × L)) = _
      rw [map_smul, smul_smul]
      norm_num [X]
    have hDY : D Y = Y := by
      rw [hD]
      rw [show Z * Y - Y * Z = ρ ⁅(diagonalElement, diagonalElement), (e, 0)⁆ from
        hcomm _ _]
      change (1 / 2 : ℂ) • ρ (⁅diagonalElement, e⁆, ⁅diagonalElement, 0⁆) = _
      rw [bracket_diagonal, lie_zero]
      rw [show ((2 : ℂ) • e, (0 : L)) = (2 : ℂ) • ((e, 0) : L × L) by simp]
      rw [map_smul, smul_smul]
      norm_num [Y]
    have hpows (k : ℕ) : D (X ^ k) = (k : ℂ) • X ^ k := by
      induction k with
      | zero => simp [hD]
      | succ k ih =>
        rw [pow_succ, hderiv, ih, hDX, Algebra.smul_mul_assoc, ← pow_succ,
          Nat.cast_succ, add_smul, one_smul]
    obtain ⟨c, he⟩ := homogeneous_polynomial D X Y hpows hDY hmem
    have he' : ((e, 0) : L × L) = c • (e, e) := by
      apply hfaithful
      change ρ (e, 0) = ρ (c • (e, e))
      rw [map_smul]
      exact he
    exact e_ne_zero ((congrArg Prod.fst he').trans (congrArg Prod.snd he').symm)
