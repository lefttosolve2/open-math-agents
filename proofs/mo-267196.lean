import OMAStatements.S_mo_267196
import Mathlib

-- Problem: mo-267196
-- Upstream: https://mathoverflow.net/questions/267196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux267196
open OMA.S_mo_267196 Polynomial

theorem fc_apply (c : ℚ) (a : A) :
    fc c a = TrivSqZeroExt.inl (a.fst.eval 0) + TrivSqZeroExt.inr (c * a.snd.eval 0) := rfl

theorem dA_apply (a : A) : dA a = TrivSqZeroExt.inl (a.snd * X ^ 2) := rfl

theorem dR_apply (r : PF) : dR r = C sE * derivative r := rfl

noncomputable def hmap (c c' : ℚ) : A →ₗ[ℚ] B where
  toFun a := TrivSqZeroExt.inr ((c - c') * a.fst.coeff 2)
  map_add' a b := by ext <;> simp [mul_add]
  map_smul' r a := by ext <;> simp; ring

def LA : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]
def LB : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0]

theorem LA2 : LA * LA = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LA, Matrix.mul_apply, Fin.sum_univ_four]
theorem LB2 : LB * LB = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LB, Matrix.mul_apply, Fin.sum_univ_four]
theorem LAB : LA * LB + LB * LA = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LA, LB, Matrix.mul_apply, Fin.sum_univ_four]
theorem LBA : LB * LA ≠ 0 := by
  intro h
  have := congrFun (congrFun h 3) 0
  simp [LA, LB, Matrix.mul_apply, Fin.sum_univ_four] at this

noncomputable def fL : (Fin 2 → ℚ) →ₗ[ℚ] Matrix (Fin 4) (Fin 4) ℚ where
  toFun m := m 0 • LA + m 1 • LB
  map_add' a b := by simp [add_smul]; abel
  map_smul' r a := by simp [smul_add, smul_smul]

noncomputable def rep : E →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ :=
  ExteriorAlgebra.lift ℚ ⟨fL, by
    intro m
    have e : fL m * fL m = (m 0 * m 0) • (LA * LA) + (m 0 * m 1) • (LA * LB + LB * LA) +
        (m 1 * m 1) • (LB * LB) := by
      simp only [fL, LinearMap.coe_mk, AddHom.coe_mk, add_mul, mul_add, smul_mul_smul_comm,
        smul_add]
      module
    rw [e, LA2, LB2, LAB]; simp⟩

theorem sy_ne : sE * yE ≠ 0 := by
  intro h
  have := congrArg rep h
  rw [map_mul, map_zero] at this
  simp only [rep, sE, yE, ExteriorAlgebra.lift_ι_apply, fL, LinearMap.coe_mk,
    AddHom.coe_mk] at this
  simp at this
  exact LBA this

theorem coeff_prop : ∀ r ∈ gR 3, ∀ k, ∃ q : ℚ, r.coeff k = q • yE := by
  intro r hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, h | h | h | h⟩ := hx
    · norm_num at h
    · norm_num at h
    · intro j
      rw [h.2, X_pow_mul, coeff_C_mul_X_pow]
      refine ⟨if j = k then 1 else 0, ?_⟩
      split_ifs <;> simp
    · norm_num at h
  | zero => intro k; exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro k
    obtain ⟨q1, h1⟩ := hx k
    obtain ⟨q2, h2⟩ := hy k
    exact ⟨q1 + q2, by rw [coeff_add, h1, h2, add_smul]⟩
  | smul a x _ hx =>
    intro k
    obtain ⟨q, hq⟩ := hx k
    exact ⟨a * q, by rw [coeff_smul, hq, smul_smul]⟩

end OMA.Aux267196

open OMA.Aux267196 OMA.S_mo_267196 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_267196.main := by
  intro c c'
  refine ⟨⟨?_, ?_⟩, ⟨hmap c c', ?_, ?_⟩, ?_⟩
  · intro n a ha
    have hle : gA n ≤ (gB n).comap (fc c).toLinearMap := by
      unfold gA
      rw [Submodule.span_le]
      rintro x ⟨i, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩
      · simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap,
          AlgHom.toLinearMap_apply]
        by_cases hi : i = 0
        · subst hi
          have e : fc c (TrivSqZeroExt.inl (X ^ 0)) = 1 := by ext <;> simp [fc_apply]
          rw [e]; exact Submodule.subset_span (Or.inl ⟨by simpa using hn, rfl⟩)
        · have e : fc c (TrivSqZeroExt.inl (X ^ i)) = 0 := by ext <;> simp [fc_apply, hi]
          rw [e]; exact zero_mem _
      · simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap,
          AlgHom.toLinearMap_apply]
        by_cases hi : i = 0
        · subst hi
          have e : fc c (TrivSqZeroExt.inr (X ^ 0)) = c • TrivSqZeroExt.inr 1 := by
            ext <;> simp [fc_apply]
          rw [e]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨by simpa using hn, rfl⟩))
        · have e : fc c (TrivSqZeroExt.inr (X ^ i)) = 0 := by ext <;> simp [fc_apply, hi]
          rw [e]; exact zero_mem _
    exact hle ha
  · intro a
    ext <;> simp [fc_apply, dA_apply]
  · intro n a ha
    have hle : gA n ≤ (gB (n - 1)).comap (hmap c c') := by
      unfold gA
      rw [Submodule.span_le]
      rintro x ⟨i, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩
      · simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap]
        by_cases hi : i = 2
        · subst hi
          have e : hmap c c' (TrivSqZeroExt.inl (X ^ 2)) = (c - c') • TrivSqZeroExt.inr 1 := by
            ext <;> simp [hmap]
          rw [e]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span (Or.inr ⟨by push_cast at hn; omega, rfl⟩))
        · have e : hmap c c' (TrivSqZeroExt.inl (X ^ i)) = 0 := by
            ext <;> simp [hmap, coeff_X_pow, Ne.symm hi]
          rw [e]; exact zero_mem _
      · simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap]
        have e : hmap c c' (TrivSqZeroExt.inr (X ^ i)) = 0 := by ext <;> simp [hmap]
        rw [e]; exact zero_mem _
    exact hle ha
  · intro a
    ext
    · simp [hmap, dA_apply, fc_apply]
    · have e2 := coeff_mul_X_pow (TrivSqZeroExt.snd a) 2 0
      simp only [zero_add] at e2
      simp [hmap, dA_apply, fc_apply, e2, ← coeff_zero_eq_eval_zero]
      ring
  · rintro ⟨H, hdeg, hd, h0, h1⟩
    set v : A := TrivSqZeroExt.inr 1 with hvdef
    set u : A := TrivSqZeroExt.inl X with hudef
    have hu : H u = 0 := by
      have hm := hdeg 2 u (Submodule.subset_span ⟨1, Or.inl ⟨by norm_num, by simp [hudef]⟩⟩)
      have hb : gR 2 = ⊥ := by
        unfold gR
        rw [Submodule.span_eq_bot]
        rintro r ⟨k, h | h | h | h⟩ <;> norm_num at h
      rw [hb, Submodule.mem_bot] at hm
      exact hm
    have hdv : dA v = u * u := by
      rw [dA_apply]; ext <;> simp [hvdef, hudef, sq]
    have hz : dR (H v) = 0 := by
      rw [← hd, hdv, map_mul, hu, zero_mul]
    have hr := coeff_prop (H v) (hdeg 3 v (Submodule.subset_span
      ⟨0, Or.inr ⟨by norm_num, by simp [hvdef]⟩⟩))
    have hcoef : ∀ k, (H v).coeff (k + 1) = 0 := by
      intro k
      obtain ⟨q, hq⟩ := hr (k + 1)
      have := congrArg (fun p : PF => p.coeff k) hz
      simp only [dR_apply, coeff_C_mul, coeff_derivative, coeff_zero, hq] at this
      have e : sE * (q • yE * ((k : E) + 1)) = (((k : ℚ) + 1) * q) • (sE * yE) := by
        have : ((k : E) + 1) = (((k : ℚ) + 1) • (1 : E)) := by
          rw [add_smul, one_smul]; norm_cast; simp
        rw [this, mul_smul_comm, mul_one, mul_smul_comm, mul_smul_comm, smul_smul]
      rw [e, smul_eq_zero] at this
      rcases this with h | h
      · have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
        rw [hq, (mul_eq_zero.1 h).resolve_left hk, zero_smul]
      · exact absurd h sy_ne
    have hC : H v = C ((H v).coeff 0) := by
      ext n
      cases n with
      | zero => simp
      | succ k => rw [hcoef k, coeff_C]; simp
    have e0 := h0 v
    have e1 := h1 v
    rw [hC] at e0 e1
    unfold evR at e0 e1
    rw [eval₂_C] at e0 e1
    have := congrArg TrivSqZeroExt.snd (e0.symm.trans e1)
    simpa [fc_apply, hvdef] using this
