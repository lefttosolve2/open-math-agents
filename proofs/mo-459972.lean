import OMAStatements.S_mo_459972
import Mathlib

namespace OMA.W246B

open Matrix

abbrev I2 := ℤ_[2]

noncomputable def Sm (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) I2 := fun q r =>
  if r.1.val = q.1.val + 1 ∧ r.2 = q.2 ∧ r.1.val + r.2.val < m then 1 else 0

noncomputable def Ym (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) I2 := fun q r =>
  if r.1 = q.1 ∧ r.2.val = q.2.val + 1 ∧ r.1.val + r.2.val < m then 1 else 0

noncomputable def Xm (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) I2 := (2 : I2) • (1 : Matrix _ _ I2) + Sm m

theorem col_eq {m : ℕ} (M : Matrix (Fin m × Fin m) (Fin m × Fin m) I2) (j i : Fin m × Fin m) :
    (M *ᵥ Pi.single j 1) i = M i j := by
  simp

theorem SY (m : ℕ) : Sm m * Ym m = Ym m * Sm m := by
  ext q r
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single (r.1, q.2), Finset.sum_eq_single (q.1, r.2)]
  · simp only [Sm, Ym]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> first | rfl | (simp; done) | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff, true_and] at *; omega)
  · intro k _ hk
    simp only [Sm, Ym]
    split_ifs with h1 h2
    · exfalso; apply hk; simp only [Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢; omega
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp only [Sm, Ym]
    split_ifs with h1 h2
    · exfalso; apply hk; simp only [Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢; omega
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem comm (m : ℕ) : Commute (Xm m) (Ym m) := by
  unfold Commute SemiconjBy
  simp only [Xm, add_mul, mul_add, SY, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

noncomputable def Phi (m : ℕ) : ((Fin m × Fin m → I2) × (Fin m × Fin m → I2)) →ₗ[I2] (Fin m × Fin m → I2) :=
  LinearMap.coprod (Matrix.mulVecLin (Xm m)) (Matrix.mulVecLin (Ym m))

theorem Phi_apply (m : ℕ) (a b : Fin m × Fin m → I2) : Phi m (a, b) = Xm m *ᵥ a + Ym m *ᵥ b := by
  simp [Phi]

theorem basis_mem (m : ℕ) (q : Fin m × Fin m) :
    (2 : I2) • (Pi.single q 1 : Fin m × Fin m → I2) ∈ LinearMap.range (Phi m) := by
  by_cases h3 : q.1.val + q.2.val + 2 ≤ m
  · -- low degree: use Y
    refine ⟨(0, (2 : I2) • Pi.single (q.1, ⟨q.2.val + 1, by omega⟩) 1), ?_⟩
    rw [Phi_apply]
    funext r
    simp only [Matrix.mulVec_zero, zero_add, Matrix.mulVec_smul, Pi.smul_apply, col_eq]
    simp only [Ym, Pi.single_apply, smul_eq_mul]
    congr 1
    by_cases hr : r = q
    · subst hr; simp; omega
    · rw [if_neg hr, if_neg]
      rintro ⟨ha, hb, _⟩
      exact hr (Prod.ext ha.symm (Fin.ext (by omega)))
  by_cases h1 : q.1.val = 0 ∨ m ≤ q.1.val + q.2.val
  · refine ⟨(Pi.single q 1, 0), ?_⟩
    rw [Phi_apply]
    funext r
    have hS : Sm m r q = 0 := by
      simp only [Sm]; rw [if_neg]; rintro ⟨ha, _, hc⟩; omega
    simp only [Matrix.mulVec_zero, add_zero, col_eq, Xm, Matrix.add_apply, Matrix.smul_apply,
      hS, Matrix.one_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    all_goals (by_cases hr : r = q <;> simp [hr])
  · push Not at h1
    obtain ⟨h1a, h1b⟩ := h1
    refine ⟨(Pi.single q 1, -Pi.single (⟨q.1.val - 1, by omega⟩, ⟨q.2.val + 1, by omega⟩) 1), ?_⟩
    rw [Phi_apply]
    funext r
    simp only [Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply, col_eq, Xm, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.single_apply, Sm, Ym, smul_eq_mul]
    have key : (q.1.val = r.1.val + 1 ∧ q.2 = r.2 ∧ q.1.val + q.2.val < m) ↔
        ((⟨q.1.val - 1, by omega⟩ : Fin m) = r.1 ∧ q.2.val + 1 = r.2.val + 1 ∧
          q.1.val - 1 + (q.2.val + 1) < m) := by
      constructor
      · rintro ⟨ha, hb, hc⟩
        refine ⟨Fin.ext (by simp; omega), by rw [hb], by omega⟩
      · rintro ⟨ha, hb, hc⟩
        have := congrArg Fin.val ha
        simp at this
        refine ⟨by omega, Fin.ext (by omega), by omega⟩
    by_cases hk : (q.1.val = r.1.val + 1 ∧ q.2 = r.2 ∧ q.1.val + q.2.val < m)
    · rw [if_pos hk, if_pos (key.mp hk)]
      have hr : r ≠ q := by rintro rfl; omega
      simp [hr]
    · rw [if_neg hk, if_neg (fun h => hk (key.mpr h))]
      by_cases hr : r = q
      · subst hr; simp
      · simp [hr]

theorem hyp (m : ℕ) (v : Fin m × Fin m → I2) :
    ∃ a b : Fin m × Fin m → I2, (2 : I2) ^ 1 • v = Xm m *ᵥ a + Ym m *ᵥ b := by
  have hmem : (2 : I2) ^ 1 • v ∈ LinearMap.range (Phi m) := by
    have hv : v = ∑ q : Fin m × Fin m, v q • (Pi.single q 1 : Fin m × Fin m → I2) := by
      funext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, Finset.smul_sum]
    apply Submodule.sum_mem
    intro q _
    rw [smul_comm, pow_one]
    exact Submodule.smul_mem _ _ (basis_mem m q)
  obtain ⟨⟨a, b⟩, hab⟩ := hmem
  exact ⟨a, b, by rw [← hab, Phi_apply]⟩

noncomputable def u (m : ℕ) : Fin m × Fin m → I2 := fun q => if q.2.val = 0 then (-2 : I2) ^ q.1.val else 0

theorem Yu (m : ℕ) : Ym m *ᵥ u m = 0 := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro r _
  simp only [Ym, u]
  split_ifs with h1 h2 <;> first | (simp; done) | (exfalso; obtain ⟨_, hb, _⟩ := h1; omega)

theorem Xu (m : ℕ) (q : Fin m × Fin m) : (2 : I2) ^ m ∣ (Xm m *ᵥ u m) q := by
  have hsum : (Xm m *ᵥ u m) q = 2 * u m q + ∑ r, Sm m q r * u m r := by
    simp only [Xm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hsum]
  by_cases hq2 : q.2.val = 0
  · by_cases hq1 : q.1.val + 1 < m
    · rw [Finset.sum_eq_single (⟨q.1.val + 1, hq1⟩, q.2)]
      · have hS : Sm m q (⟨q.1.val + 1, hq1⟩, q.2) = 1 := by
          unfold Sm; rw [if_pos]; refine ⟨rfl, rfl, ?_⟩; show q.1.val + 1 + q.2.val < m; omega
        rw [hS]
        have : (2 : I2) * u m q + 1 * u m (⟨q.1.val + 1, hq1⟩, q.2) = 0 := by
          simp only [u, hq2, if_true]; ring
        rw [this]; exact dvd_zero _
      · intro r _ hr
        simp only [Sm]
        rw [if_neg, zero_mul]
        rintro ⟨ha, hb, _⟩
        exact hr (Prod.ext (Fin.ext ha) hb)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp only [u, hq2, if_true, add_zero]
        have hm : m = q.1.val + 1 := by omega
        have h2m : (2 : I2) ^ m = 2 ^ (q.1.val + 1) := congrArg (fun k => (2 : I2) ^ k) hm
        rw [h2m]
        refine ⟨(-1) ^ q.1.val, ?_⟩
        rw [show (-2 : I2) = (-1) * 2 by norm_num, mul_pow]; ring
      · intro r _
        simp only [Sm]
        rw [if_neg, zero_mul]
        rintro ⟨ha, _, _⟩
        have := r.1.isLt
        omega
  · rw [Finset.sum_eq_zero]
    · simp [u, hq2]
    · intro r _
      simp only [Sm, u]
      split_ifs with h1 h2 <;> first | (simp; done) | skip
      exfalso; rcases h1 with ⟨_, hb, _⟩; exact hq2 (hb ▸ h2)

end OMA.W246B

open Matrix OMA.W246B in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro h
  obtain ⟨f, hf⟩ := h I2 2 (by simpa using PadicInt.irreducible_p (p := 2))
  set m := f 1 + 1 with hm
  have hc := hf 1 (Fin m × Fin m) (Xm m) (Ym m) (comm m) (hyp m)
  obtain ⟨a, b, hab⟩ := hc (Pi.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1)
  have e1 := congrArg (fun w => u m ⬝ᵥ w) hab
  simp only [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Yu,
    zero_dotProduct, add_zero, dotProduct_smul, dotProduct_single, smul_eq_mul] at e1
  have hu0 : u m (⟨0, by omega⟩, ⟨0, by omega⟩) = 1 := by simp [u]
  simp only [hu0, mul_one] at e1
  have hd : (2 : I2) ^ m ∣ (2 : I2) ^ f 1 := by
    rw [e1]
    apply Finset.dvd_sum
    intro q _
    exact Dvd.dvd.mul_right (Xu m q) _
  have h2 : ¬ IsUnit (2 : I2) := by simpa using (PadicInt.irreducible_p (p := 2)).not_isUnit
  rw [pow_dvd_pow_iff (by norm_num) h2] at hd
  omega
