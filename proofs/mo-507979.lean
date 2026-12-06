import OMAStatements.S_mo_507979

namespace OMA.S_mo_507979

open Matrix Matrix.SpecialLinearGroup

private def liftB {R : Type} [CommRing R] {n : ℕ}
    (B : SpecialLinearGroup (Fin n) (ZMod 2)) :
    SpecialLinearGroup (Fin n) (R × ZMod 2) :=
  ⟨fun r c => (if r = c then 1 else 0, B r c), by
    let M0 : Matrix (Fin n) (Fin n) (R × ZMod 2) := fun r c => (if r = c then 1 else 0, B r c)
    have h1 : (RingHom.fst R (ZMod 2)).mapMatrix M0 = 1 := by
      ext r c
      change (M0 r c).1 = (1 : Matrix (Fin n) (Fin n) R) r c
      by_cases h : r = c <;> simp [M0, Matrix.one_apply, h]
    have h2 : (RingHom.snd R (ZMod 2)).mapMatrix M0 = (B : Matrix (Fin n) (Fin n) (ZMod 2)) := by
      ext r c; rfl
    have hd1 : M0.det.1 = 1 := by
      have := RingHom.map_det (RingHom.fst R (ZMod 2)) M0
      rw [h1, Matrix.det_one] at this
      simpa using this
    have hd2 : M0.det.2 = 1 := by
      have := RingHom.map_det (RingHom.snd R (ZMod 2)) M0
      rw [h2, B.prop] at this
      simpa using this
    exact Prod.ext hd1 hd2⟩

private def liftBHom (R : Type) [CommRing R] (n : ℕ) :
    SpecialLinearGroup (Fin n) (ZMod 2) →* SpecialLinearGroup (Fin n) (R × ZMod 2) where
  toFun := liftB
  map_one' := by
    ext r c
    · simp [liftB, Matrix.one_apply]; split_ifs <;> rfl
    · simp [liftB, Matrix.one_apply]; split_ifs <;> rfl
  map_mul' A B := by
    ext r c
    · change (if r = c then (1 : R) else 0) =
        ((((liftB A : SpecialLinearGroup (Fin n) (R × ZMod 2)) :
            Matrix (Fin n) (Fin n) (R × ZMod 2)) *
          ((liftB B : SpecialLinearGroup (Fin n) (R × ZMod 2)) :
            Matrix (Fin n) (Fin n) (R × ZMod 2))) r c).1
      rw [Matrix.mul_apply]
      simp only [liftB, Prod.fst_sum, Prod.fst_mul]
      rw [Finset.sum_eq_single c]
      · by_cases h : r = c <;> simp [h]
      · intro k _ hk; simp [hk]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · change ((A : Matrix (Fin n) (Fin n) (ZMod 2)) *
          (B : Matrix (Fin n) (Fin n) (ZMod 2))) r c =
        ((((liftB A : SpecialLinearGroup (Fin n) (R × ZMod 2)) :
            Matrix (Fin n) (Fin n) (R × ZMod 2)) *
          ((liftB B : SpecialLinearGroup (Fin n) (R × ZMod 2)) :
            Matrix (Fin n) (Fin n) (R × ZMod 2))) r c).2
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp [liftB, Prod.snd_sum]

private lemma liftBHom_transvection {R : Type} [CommRing R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (x : ZMod 2) :
    liftBHom R n (transvection hij x) = transvection hij (0, x) := by
  ext r c
  · simp [liftBHom, liftB, SpecialLinearGroup.transvection_coe,
      Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    split_ifs <;> simp_all
  · simp [liftBHom, liftB, SpecialLinearGroup.transvection_coe,
      Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    split_ifs <;> rfl

private def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun r c => if r = σ c then 1 else 0

private lemma permMat_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMat σ * permMat τ = permMat (σ * τ) := by
  ext r c
  simp only [permMat, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ c)]
  · by_cases h : r = σ (τ c) <;> simp [h]
  · intro k _ hk; simp [hk]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma permMat_one {n : ℕ} : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext r c
  by_cases h : r = c <;> simp [permMat, Matrix.one_apply, h]

private def permSL {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SpecialLinearGroup (Fin n) (ZMod 2) :=
  ⟨permMat σ, by
    have hmul : (permMat σ).det * (permMat σ⁻¹).det = 1 := by
      rw [← Matrix.det_mul, permMat_mul, mul_inv_cancel, permMat_one, Matrix.det_one]
    have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    apply h1
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul⟩

private lemma permSL_conj_transvection {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    permSL σ * transvection hij 1 * (permSL σ)⁻¹ =
      transvection (σ.injective.ne hij) (1 : ZMod 2) := by
  have hinv : (permSL σ)⁻¹ = permSL σ⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    ext r c
    change (permMat σ * permMat σ⁻¹) r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c
    rw [permMat_mul, mul_inv_cancel, permMat_one]
  rw [hinv]
  ext r c
  change (permMat σ * Matrix.transvection i j (1 : ZMod 2) * permMat σ⁻¹) r c =
    Matrix.transvection (σ i) (σ j) (1 : ZMod 2) r c
  simp only [Matrix.transvection, Matrix.mul_apply, permMat]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hr : ∀ k, (r = σ k) ↔ (k = σ⁻¹ r) := fun k => by
    constructor <;> intro h <;> simp [h]
  simp only [ite_mul, one_mul, zero_mul, hr, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h1 : ∀ a b : Fin n, (a = (Equiv.symm σ) b) ↔ (σ a = b) := fun a b =>
    Equiv.eq_symm_apply σ
  have h2 : ∀ a b : Fin n, ((Equiv.symm σ) a = b) ↔ (a = σ b) := fun a b =>
    Equiv.symm_apply_eq σ
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Equiv.Perm.inv_def, h1]
  try (by_cases hrc : r = c <;> by_cases hri : σ i = r <;> by_cases hcj : σ j = c <;>
    simp [hrc, hri, hcj])

private lemma exists_perm_pair {n : ℕ} (i j a b : Fin n) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin n), σ i = a ∧ σ j = b := by
  let σ₁ := Equiv.swap i a
  let σ₂ := Equiv.swap (σ₁ j) b
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · have hne1 : σ₁ i ≠ σ₁ j := σ₁.injective.ne hij
    have h1 : σ₁ i = a := Equiv.swap_apply_left i a
    have h2 : a ≠ σ₁ j := h1 ▸ hne1
    simp [σ₂, h1, Equiv.swap_apply_of_ne_of_ne h2 hab]
  · simp [σ₂, Equiv.swap_apply_left]

end OMA.S_mo_507979

theorem OMA.solution : type_of% @OMA.S_mo_507979.main := by
  intro R _ n hn i j t
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply le_antisymm
  · intro M hM
    rw [MonoidHom.mem_ker] at hM
    let B : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) :=
      Matrix.SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) M
    have hMB : M = OMA.S_mo_507979.liftBHom R n B := by
      ext r c
      · have h1 := congrFun (congrFun (congrArg Subtype.val hM) r) c
        change (M r c).1 = (1 : Matrix (Fin n) (Fin n) R) r c at h1
        by_cases h : r = c <;>
          simpa [OMA.S_mo_507979.liftBHom, OMA.S_mo_507979.liftB, Matrix.one_apply, h] using h1
      · rfl
    rw [hMB]
    refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
      (fun X => OMA.S_mo_507979.liftBHom R n X ∈ Subgroup.normalClosure {t}) B ?_ ?_ ?_
    · intro a b hab c hc
      have hc1 : c = 1 := by
        fin_cases c
        · exact absurd rfl hc
        · rfl
      subst hc1
      have hdiag : Matrix.SpecialLinearGroup.diag2n hab (1 : ZMod 2) hc = 1 := by
        ext r c
        change (Matrix.SpecialLinearGroup.diag2n hab (1 : ZMod 2) hc :
          Matrix (Fin n) (Fin n) (ZMod 2)) r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c
        simp only [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.diagonal_apply, Matrix.one_apply,
          inv_one]
        by_cases hr : r = c <;> by_cases ha : r = a <;> by_cases hb : r = b <;>
          simp [hr, ha, hb]
      rw [hdiag, map_one]
      exact Subgroup.one_mem _
    · intro a b hab x
      rcases (show x = 0 ∨ x = 1 by fin_cases x <;> [left; right] <;> rfl) with rfl | rfl
      · have h0 : Matrix.SpecialLinearGroup.transvection hab (0 : ZMod 2) = 1 := by
          ext r c
          change (Matrix.SpecialLinearGroup.transvection hab (0 : ZMod 2) :
            Matrix (Fin n) (Fin n) (ZMod 2)) r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c
          simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection,
            Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
          by_cases h : r = c <;> simp [h]
        rw [h0, map_one]
        exact Subgroup.one_mem _
      · obtain ⟨σ, hσ1, hσ2⟩ := OMA.S_mo_507979.exists_perm_pair i j a b
          (show i ≠ j by intro h; have := congrArg Fin.val h; simp [i, j] at this) hab
        have hconj := OMA.S_mo_507979.permSL_conj_transvection σ (show i ≠ j by
          intro h; have := congrArg Fin.val h; simp [i, j] at this)
        have heq : Matrix.SpecialLinearGroup.transvection hab (1 : ZMod 2) =
            OMA.S_mo_507979.permSL σ *
              Matrix.SpecialLinearGroup.transvection (show i ≠ j by
                intro h; have := congrArg Fin.val h; simp [i, j] at this) 1 *
              (OMA.S_mo_507979.permSL σ)⁻¹ := by
          rw [hconj]
          ext r c
          simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection,
            Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, hσ1, hσ2]
        rw [heq, map_mul, map_mul, map_inv, OMA.S_mo_507979.liftBHom_transvection]
        exact (Subgroup.normalClosure_normal (s := {t})).conj_mem _
          (Subgroup.subset_normalClosure (Set.mem_singleton t)) _
    · intro A1 A2 hA1 hA2
      rw [map_mul]
      exact Subgroup.mul_mem _ hA1 hA2
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    ext r c
    change (RingHom.fst R (ZMod 2)) (t r c) = (1 : Matrix (Fin n) (Fin n) R) r c
    simp only [t, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
    by_cases hrc : r = c <;> by_cases hri : i = r <;> by_cases hcj : j = c <;>
      simp [hrc, hri, hcj]
    all_goals split_ifs <;> simp_all
