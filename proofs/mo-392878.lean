import OMAStatements.S_mo_392878

/-!
# Proof of MO 392878: Hurwitz–Radon problem for `ℚ⁶`

We prove `IsGreatest OMA.S_mo_392878.HRSet 1`:
1. `1 ∈ HRSet` is witnessed by the block-diagonal `6 × 6` symplectic orthogonal matrix
   `diag(J₂, J₂, J₂)` with `J₂ = [[0, -1], [1, 0]]`.
2. If `m ≥ 2` and `A, B : Matrix (Fin 6) (Fin 6) ℚ` satisfy `A² = -I`, `B² = -I`, `AB + BA = 0`,
   then `1, A, B, AB` generate a representation of the rational quaternion division algebra `ℍ_ℚ`
   on `ℚ⁶`. Every nonzero `v ∈ ℚ⁶` generates a `4`-dimensional `ℍ_ℚ`-invariant subspace `W(v)`.
   Picking `v₁ ≠ 0` and `v₂ ∉ W(v₁)` gives `W(v₁) ∩ W(v₂) = {0}` and `dim(W(v₁) ⊔ W(v₂)) = 8 ≤ 6`,
   a contradiction.
-/

namespace OMA.P_mo_392878

open Matrix

private def J6 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![ 0, -1,  0,  0,  0,  0;
      1,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  0,  0;
      0,  0,  1,  0,  0,  0;
      0,  0,  0,  0,  0, -1;
      0,  0,  0,  0,  1,  0]

private lemma one_mem_HRSet : 1 ∈ OMA.S_mo_392878.HRSet := by
  refine ⟨fun _ => J6, ?_, ?_, ?_⟩
  · intro _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J6, Matrix.mul_apply, Fin.sum_univ_six]
  · intro _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J6, Matrix.mul_apply, Fin.sum_univ_six]
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

section Quat

variable (A B : Matrix (Fin 6) (Fin 6) ℚ)

private def Q (x : Fin 4 → ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  x 0 • (1 : Matrix (Fin 6) (Fin 6) ℚ) + x 1 • A + x 2 • B + x 3 • (A * B)

private def conj4 (x : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![x 0, -x 1, -x 2, -x 3]

private def normSq (x : Fin 4 → ℚ) : ℚ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private lemma normSq_eq_zero_iff (x : Fin 4 → ℚ) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · rintro rfl
    simp [normSq]

private lemma Q_conj_mul (hA : A * A = -1) (hB : B * B = -1) (hAB : A * B + B * A = 0)
    (x : Fin 4 → ℚ) :
    Q A B (conj4 x) * Q A B x = normSq x • (1 : Matrix (Fin 6) (Fin 6) ℚ) := by
  have hBA : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAB
  have hAC : A * (A * B) = -B := by rw [← Matrix.mul_assoc, hA]; simp
  have hCA : (A * B) * A = B := by rw [Matrix.mul_assoc, hBA, Matrix.mul_neg, ← Matrix.mul_assoc, hA]; simp
  have hBC : B * (A * B) = A := by rw [← Matrix.mul_assoc, hBA, Matrix.neg_mul, Matrix.mul_assoc, hB]; simp
  have hCB : (A * B) * B = -A := by rw [Matrix.mul_assoc, hB]; simp
  have hCC : (A * B) * (A * B) = -1 := by rw [← Matrix.mul_assoc, hCA, hB]
  simp only [Q, conj4, normSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, hA, hB, hBA, hAC, hCA, hBC, hCB, hCC]
  module

private lemma A_mul_Q (hA : A * A = -1) (x : Fin 4 → ℚ) :
    A * Q A B x = Q A B ![-x 1, x 0, -x 3, x 2] := by
  have hAC : A * (A * B) = -B := by rw [← Matrix.mul_assoc, hA]; simp
  simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_add, mul_smul_comm, Matrix.mul_one, hA, hAC]
  module

private lemma B_mul_Q (hB : B * B = -1) (hAB : A * B + B * A = 0) (x : Fin 4 → ℚ) :
    B * Q A B x = Q A B ![-x 2, x 3, x 0, -x 1] := by
  have hBA : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAB
  have hBC : B * (A * B) = A := by rw [← Matrix.mul_assoc, hBA, Matrix.neg_mul, Matrix.mul_assoc, hB]; simp
  simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_add, mul_smul_comm, Matrix.mul_one, hB, hBA, hBC]
  module

private def phi (v : Fin 6 → ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) where
  toFun x := Q A B x *ᵥ v
  map_add' x y := by
    have hadd : Q A B (x + y) = Q A B x + Q A B y := by
      simp only [Q, Pi.add_apply, add_smul]
      abel
    rw [hadd, Matrix.add_mulVec]
  map_smul' c x := by
    have hsmul : Q A B (c • x) = c • Q A B x := by
      simp only [Q, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
    rw [hsmul, Matrix.smul_mulVec, RingHom.id_apply]

private lemma phi_injective (hA : A * A = -1) (hB : B * B = -1) (hAB : A * B + B * A = 0)
    {v : Fin 6 → ℚ} (hv : v ≠ 0) : Function.Injective (phi A B v) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change Q A B x *ᵥ v = 0 at hx
  have h1 : Q A B (conj4 x) *ᵥ (Q A B x *ᵥ v) = 0 := by rw [hx, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Q_conj_mul A B hA hB hAB x, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  rcases smul_eq_zero.mp h1 with hns | hv0
  · exact (normSq_eq_zero_iff x).mp hns
  · exact absurd hv0 hv

private lemma range_phi_closed_Q (hA : A * A = -1) (hB : B * B = -1) (hAB : A * B + B * A = 0)
    (v : Fin 6 → ℚ) {w : Fin 6 → ℚ} (hw : w ∈ LinearMap.range (phi A B v)) (y : Fin 4 → ℚ) :
    Q A B y *ᵥ w ∈ LinearMap.range (phi A B v) := by
  rcases hw with ⟨x, rfl⟩
  let u : Fin 6 → ℚ := Q A B x *ᵥ v
  have hAw : A *ᵥ u ∈ LinearMap.range (phi A B v) := by
    refine ⟨![-x 1, x 0, -x 3, x 2], ?_⟩
    change Q A B ![-x 1, x 0, -x 3, x 2] *ᵥ v = A *ᵥ (Q A B x *ᵥ v)
    rw [Matrix.mulVec_mulVec, A_mul_Q A B hA x]
  have hBw : B *ᵥ u ∈ LinearMap.range (phi A B v) := by
    refine ⟨![-x 2, x 3, x 0, -x 1], ?_⟩
    change Q A B ![-x 2, x 3, x 0, -x 1] *ᵥ v = B *ᵥ (Q A B x *ᵥ v)
    rw [Matrix.mulVec_mulVec, B_mul_Q A B hB hAB x]
  have hABw : (A * B) *ᵥ u ∈ LinearMap.range (phi A B v) := by
    change (A * B) *ᵥ (Q A B x *ᵥ v) ∈ LinearMap.range (phi A B v)
    rw [← Matrix.mulVec_mulVec]
    rcases hBw with ⟨z, hz⟩
    change Q A B z *ᵥ v = B *ᵥ (Q A B x *ᵥ v) at hz
    rw [← hz]
    refine ⟨![-z 1, z 0, -z 3, z 2], ?_⟩
    change Q A B ![-z 1, z 0, -z 3, z 2] *ᵥ v = A *ᵥ (Q A B z *ᵥ v)
    rw [Matrix.mulVec_mulVec, A_mul_Q A B hA z]
  have h1w : (1 : Matrix (Fin 6) (Fin 6) ℚ) *ᵥ u ∈ LinearMap.range (phi A B v) := by
    rw [Matrix.one_mulVec]
    exact ⟨x, rfl⟩
  change Q A B y *ᵥ u ∈ LinearMap.range (phi A B v)
  simp only [Q, Matrix.add_mulVec, Matrix.smul_mulVec]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ h1w) (Submodule.smul_mem _ _ hAw))
    (Submodule.smul_mem _ _ hBw)) (Submodule.smul_mem _ _ hABw)

private lemma not_two_mem (hA : A * A = -1) (hB : B * B = -1) (hAB : A * B + B * A = 0) : False := by
  let v₁ : Fin 6 → ℚ := Pi.single 0 1
  have hv₁ : v₁ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [v₁] at this
  let W₁ := LinearMap.range (phi A B v₁)
  have hdim₁ : Module.finrank ℚ W₁ = 4 := by
    rw [LinearMap.finrank_range_of_inj (phi_injective A B hA hB hAB hv₁)]
    simp
  have hne_top : W₁ ≠ ⊤ := by
    intro htop
    have h6 : Module.finrank ℚ W₁ = 6 := by
      rw [htop, finrank_top]
      simp
    omega
  have hv₂_ex : ∃ v₂ : Fin 6 → ℚ, v₂ ∉ W₁ := by
    by_contra hall
    push_neg at hall
    exact hne_top (Submodule.eq_top_iff'.mpr hall)
  rcases hv₂_ex with ⟨v₂, hv₂_not⟩
  have hv₂ : v₂ ≠ 0 := fun h => hv₂_not (h ▸ W₁.zero_mem)
  let W₂ := LinearMap.range (phi A B v₂)
  have hdim₂ : Module.finrank ℚ W₂ = 4 := by
    rw [LinearMap.finrank_range_of_inj (phi_injective A B hA hB hAB hv₂)]
    simp
  have hdisj : Disjoint W₁ W₂ := by
    rw [Submodule.disjoint_def]
    intro w hw₁ hw₂
    rcases hw₂ with ⟨x, rfl⟩
    by_cases hx : x = 0
    · subst hx
      simp [phi, Q]
    · have hns : normSq x ≠ 0 := fun h => hx ((normSq_eq_zero_iff x).mp h)
      have hmem : Q A B (conj4 x) *ᵥ (phi A B v₂ x) ∈ W₁ :=
        range_phi_closed_Q A B hA hB hAB v₁ hw₁ (conj4 x)
      change Q A B (conj4 x) *ᵥ (Q A B x *ᵥ v₂) ∈ W₁ at hmem
      rw [Matrix.mulVec_mulVec, Q_conj_mul A B hA hB hAB x, Matrix.smul_mulVec, Matrix.one_mulVec] at hmem
      have hv₂_mem : v₂ ∈ W₁ := by
        have := W₁.smul_mem (normSq x)⁻¹ hmem
        rwa [inv_smul_smul₀ hns] at this
      exact absurd hv₂_mem hv₂_not
  have hinf : W₁ ⊓ W₂ = ⊥ := disjoint_iff.mp hdisj
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hdim₁, hdim₂, hinf, finrank_bot, add_zero] at hsum
  have hle : Module.finrank ℚ (W₁ ⊔ W₂ : Submodule ℚ (Fin 6 → ℚ)) ≤ Module.finrank ℚ (Fin 6 → ℚ) :=
    Submodule.finrank_le _
  have h6 : Module.finrank ℚ (Fin 6 → ℚ) = 6 := by simp
  omega

end Quat

end OMA.P_mo_392878

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  refine ⟨OMA.P_mo_392878.one_mem_HRSet, ?_⟩
  intro m hm
  by_contra hgt
  push_neg at hgt
  rcases hm with ⟨F, _, hsq, hanti⟩
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  exact OMA.P_mo_392878.not_two_mem (F i0) (F i1) (hsq i0) (hsq i1) (hanti i0 i1 hne)
