import OMAStatements.S_mo_401597
import Mathlib.Tactic

namespace OMA.P_mo_401597

open Matrix OMA.S_mo_401597

private lemma rank_le_of_row_support {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℂ) (S : Finset m) (hS : ∀ r ∉ S, ∀ c, M r c = 0) :
    M.rank ≤ S.card := by
  classical
  have hle : LinearMap.range M.mulVecLin ≤
      Submodule.span ℂ (S.image (fun r => Pi.single r (1 : ℂ)) : Set (m → ℂ)) := by
    rintro _ ⟨v, rfl⟩
    have hsum : M.mulVecLin v = ∑ r ∈ S, (M.mulVecLin v r) • Pi.single r (1 : ℂ) := by
      ext r₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      by_cases hr₀ : r₀ ∈ S
      · rw [Finset.sum_eq_single r₀]
        · simp
        · intro x _ hxr; simp [Ne.symm hxr]
        · intro h; exact absurd hr₀ h
      · rw [Finset.sum_eq_zero]
        · change ∑ c, M r₀ c * v c = 0
          exact Finset.sum_eq_zero fun c _ => by rw [hS r₀ hr₀ c, zero_mul]
        · intro x hx
          have : r₀ ≠ x := fun h => hr₀ (h ▸ hx)
          simp [this]
    rw [hsum]
    refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
  calc M.rank
      = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℂ
          (Submodule.span ℂ (S.image (fun r => Pi.single r (1 : ℂ)) : Set (m → ℂ))) :=
        Submodule.finrank_mono hle
    _ ≤ (S.image (fun r => Pi.single r (1 : ℂ))).card := by
        simpa using finrank_span_le_card (R := ℂ)
          (s := (S.image (fun r => Pi.single r (1 : ℂ)) : Set (m → ℂ)))
    _ ≤ S.card := Finset.card_image_le

private lemma card_support_le_three (mask : Fin 4 → Bool) (b : Bool)
    (hcard : (({0, 1, 2} : Finset (Fin 4)).filter (fun i => mask i = b)).card ≤ 1) :
    (Finset.univ.filter (fun row : {i : Fin 4 // mask i = b} → Fin 3 =>
      ∀ h3 : mask 3 = b, row ⟨3, h3⟩ = 0)).card ≤ 3 := by
  classical
  let T : Finset (Fin 4) := ({0, 1, 2} : Finset (Fin 4)).filter (fun i => mask i = b)
  let S := Finset.univ.filter (fun row : {i : Fin 4 // mask i = b} → Fin 3 =>
    ∀ h3 : mask 3 = b, row ⟨3, h3⟩ = 0)
  let proj : S → (T → Fin 3) := fun row i =>
    row.1 ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
  have hinj : Function.Injective proj := by
    intro r₁ r₂ h
    apply Subtype.ext
    ext ⟨i, hi⟩
    by_cases hi3 : i = 3
    · subst hi3
      rw [(Finset.mem_filter.mp r₁.2).2 hi, (Finset.mem_filter.mp r₂.2).2 hi]
    · have hiT : i ∈ T := by
        rw [Finset.mem_filter]
        refine ⟨?_, hi⟩
        fin_cases i <;> simp_all
      exact congrArg Fin.val (congrFun h ⟨i, hiT⟩)
  have h1 : S.card ≤ Fintype.card (T → Fin 3) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective proj hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h1
  exact h1.trans (Nat.pow_le_pow_right (by omega) hcard)

private lemma flatten_rank_le_three (mask : Fin 4 → Bool) :
    (flatten exampleTensor mask).rank ≤ 3 := by
  classical
  let Ttrue := ({0, 1, 2} : Finset (Fin 4)).filter (fun i => mask i = true)
  let Tfalse := ({0, 1, 2} : Finset (Fin 4)).filter (fun i => mask i = false)
  have hpart : Ttrue.card + Tfalse.card = 3 := by
    have hdisj : Disjoint Ttrue Tfalse := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hunion : Ttrue ∪ Tfalse = {0, 1, 2} := by
      ext i
      simp only [Ttrue, Tfalse, Finset.mem_union, Finset.mem_filter]
      cases mask i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  by_cases hle : Ttrue.card ≤ 1
  · let S := Finset.univ.filter (fun row : {i : Fin 4 // mask i = true} → Fin 3 =>
      ∀ h3 : mask 3 = true, row ⟨3, h3⟩ = 0)
    have hS : ∀ r ∉ S, ∀ c, flatten exampleTensor mask r c = 0 := by
      intro r hr c
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hr
      rcases hr with ⟨h3, hr3⟩
      simp [flatten, exampleTensor, h3, hr3]
    exact (rank_le_of_row_support _ S hS).trans (card_support_le_three mask true hle)
  · have hle' : Tfalse.card ≤ 1 := by omega
    rw [← Matrix.rank_transpose]
    let S := Finset.univ.filter (fun col : {i : Fin 4 // mask i = false} → Fin 3 =>
      ∀ h3 : mask 3 = false, col ⟨3, h3⟩ = 0)
    have hS : ∀ c ∉ S, ∀ r, (flatten exampleTensor mask)ᵀ c r = 0 := by
      intro c hc r
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hc
      rcases hc with ⟨h3, hc3⟩
      have h3' : ¬ mask 3 = true := by simp [h3]
      simp [flatten, exampleTensor, h3', hc3]
    exact (rank_le_of_row_support _ S hS).trans (card_support_le_three mask false hle')

private def slice (A : Tensor4) (r : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => A ![r, i, j, 0]

private def strassen (A : Tensor4) : Matrix (Fin 3) (Fin 3) ℂ :=
  slice A 1 * (slice A 0).adjugate * slice A 2 -
    slice A 2 * (slice A 0).adjugate * slice A 1

private lemma adjugate_diagonal_off {d : Fin 3 → ℂ} {i j : Fin 3} (hij : i ≠ j) :
    (Matrix.diagonal d).adjugate i j = 0 := by
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  all_goals simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
    Matrix.diagonal]

private lemma diagonal_mul_adjugate_comm (d₀ d₁ d₂ : Fin 3 → ℂ) :
    Matrix.diagonal d₁ * (Matrix.diagonal d₀).adjugate * Matrix.diagonal d₂ =
      Matrix.diagonal d₂ * (Matrix.diagonal d₀).adjugate * Matrix.diagonal d₁ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; ring
  · rw [adjugate_diagonal_off hij]; ring

private lemma slice_pureSum (u : Fin 3 → Fin 4 → Fin 3 → ℂ) (r : Fin 3) :
    slice (pureSum u) r =
      (Matrix.of fun i k => u k 1 i) *
      (Matrix.diagonal fun k => u k 0 r * u k 3 0) *
      (Matrix.of fun k j => u k 2 j) := by
  ext i j
  simp only [slice, pureSum, Matrix.of_apply, Matrix.mul_apply, Fin.prod_univ_four]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma strassen_pureSum (u : Fin 3 → Fin 4 → Fin 3 → ℂ) :
    strassen (pureSum u) = 0 := by
  unfold strassen
  set U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k => u k 1 i
  set V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun k j => u k 2 j
  set d : Fin 3 → Fin 3 → ℂ := fun r k => u k 0 r * u k 3 0
  have hs : ∀ r, slice (pureSum u) r = U * Matrix.diagonal (d r) * V := fun r => slice_pureSum u r
  rw [hs 0, hs 1, hs 2]
  have hadj : (U * Matrix.diagonal (d 0) * V).adjugate =
      V.adjugate * (Matrix.diagonal (d 0)).adjugate * U.adjugate := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
  rw [hadj]
  have hterm : ∀ r₁ r₂ : Fin 3,
      U * Matrix.diagonal (d r₁) * V *
        (V.adjugate * (Matrix.diagonal (d 0)).adjugate * U.adjugate) *
        (U * Matrix.diagonal (d r₂) * V) =
      (V.det * U.det) •
        (U * (Matrix.diagonal (d r₁) * (Matrix.diagonal (d 0)).adjugate * Matrix.diagonal (d r₂)) * V) := by
    intro r₁ r₂
    calc U * Matrix.diagonal (d r₁) * V *
          (V.adjugate * (Matrix.diagonal (d 0)).adjugate * U.adjugate) *
          (U * Matrix.diagonal (d r₂) * V)
        = U * Matrix.diagonal (d r₁) * (V * V.adjugate) * (Matrix.diagonal (d 0)).adjugate *
          (U.adjugate * U) * Matrix.diagonal (d r₂) * V := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (d r₁) * (V.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (Matrix.diagonal (d 0)).adjugate * (U.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          Matrix.diagonal (d r₂) * V := by
            rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
      _ = (V.det * U.det) •
          (U * (Matrix.diagonal (d r₁) * (Matrix.diagonal (d 0)).adjugate * Matrix.diagonal (d r₂)) * V) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, Matrix.mul_assoc,
              mul_comm U.det V.det]
  rw [hterm 1 2, hterm 2 1, diagonal_mul_adjugate_comm (d 0) (d 1) (d 2), sub_self]

private lemma continuous_slice (r : Fin 3) : Continuous (fun A : Tensor4 => slice A r) :=
  continuous_pi fun i => continuous_pi fun j => continuous_apply ![r, i, j, 0]

private lemma continuous_adjugate_fin3 :
    Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.adjugate) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; fun_prop)

private lemma continuous_strassen : Continuous strassen := by
  unfold strassen
  have hmul : ∀ {f g : Tensor4 → Matrix (Fin 3) (Fin 3) ℂ},
      Continuous f → Continuous g → Continuous (fun A => f A * g A) := by
    intro f g hf hg
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hg))
  have h0 : Continuous (fun A => (slice A 0).adjugate) :=
    continuous_adjugate_fin3.comp (continuous_slice 0)
  exact (hmul (hmul (continuous_slice 1) h0) (continuous_slice 2)).sub
    (hmul (hmul (continuous_slice 2) h0) (continuous_slice 1))

private lemma strassen_exampleTensor_ne_zero : strassen exampleTensor ≠ 0 := by
  intro h
  have h00 : strassen exampleTensor 0 0 = 0 := by rw [h]; rfl
  have hs0 : slice exampleTensor 0 = 1 := by
    ext i j; simp [slice, exampleTensor, threeSlices]
  have hs1 : slice exampleTensor 1 = Matrix.single 0 1 1 := by
    ext i j; simp [slice, exampleTensor, threeSlices]
  have hs2 : slice exampleTensor 2 = Matrix.single 1 0 1 := by
    ext i j; simp [slice, exampleTensor, threeSlices]
  unfold strassen at h00
  rw [hs0, hs1, hs2, Matrix.adjugate_one, Matrix.mul_one, Matrix.mul_one] at h00
  simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.single] at h00

private lemma not_mem_closure_pureSum :
    exampleTensor ∉ closure (Set.range pureSum) := by
  have hsub : Set.range pureSum ⊆ strassen ⁻¹' {0} := by
    rintro _ ⟨u, rfl⟩
    exact strassen_pureSum u
  have hcl : closure (Set.range pureSum) ⊆ strassen ⁻¹' {0} :=
    closure_minimal hsub (isClosed_singleton.preimage continuous_strassen)
  intro hmem
  exact strassen_exampleTensor_ne_zero (hcl hmem)

end OMA.P_mo_401597

theorem OMA.solution : type_of% @OMA.S_mo_401597.main :=
  ⟨OMA.P_mo_401597.flatten_rank_le_three, OMA.P_mo_401597.not_mem_closure_pureSum⟩
