import OMAStatements.S_mo_376523
import Mathlib

namespace OMA.S_mo_376523

lemma rel_mem {n : ℕ} {K : Type} [Field K] {x : Words n K} (h : Relation n K x) :
    x ∈ relations n K := AddSubgroup.subset_closure h

/-- If `ι * ι = -1` and two slots of `v` are `-1`, the symbol `v` is a relation. -/
lemma key_mem {n : ℕ} {K : Type} [Field K] (ι : Kˣ) (hι : ι * ι = -1) (v : Fin n → Kˣ)
    (i j : Fin n) (hij : j ≠ i) (hi : v i = -1) (hj : v j = -1) :
    FreeAbelianGroup.of v ∈ relations n K := by
  have h1 := rel_mem (Relation.multilinear v i ι ι)
  have h2 := rel_mem (Relation.multilinear (Function.update v i ι) j (-1) (-1))
  have h3 := rel_mem (Relation.multilinear (Function.update v i ι) j 1 1)
  have e1 : Function.update v i (ι * ι) = v := by
    rw [hι, ← hi]; exact Function.update_eq_self i v
  have e2 : Function.update (Function.update v i ι) j (-1) = Function.update v i ι := by
    apply Function.update_eq_self_iff.mpr
    rw [Function.update_of_ne hij]; exact hj.symm
  rw [e1] at h1
  rw [show (-1 : Kˣ) * (-1) = 1 by simp, e2] at h2
  rw [mul_one] at h3
  have := (relations n K).sub_mem ((relations n K).sub_mem h1 h2) h3
  convert this using 1
  abel

noncomputable def g (x : ℝˣ) : ZMod 2 := if (x : ℝ) < 0 then 1 else 0

lemma g_mul (a b : ℝˣ) : g (a * b) = g a + g b := by
  unfold g
  have hab : ((a * b : ℝˣ) : ℝ) = (a : ℝ) * (b : ℝ) := Units.val_mul a b
  rw [hab]
  rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;> rcases lt_or_gt_of_ne b.ne_zero with hb | hb
  · rw [if_neg (not_lt.mpr (mul_pos_of_neg_of_neg ha hb).le), if_pos ha, if_pos hb]; decide
  · rw [if_pos (mul_neg_of_neg_of_pos ha hb), if_pos ha, if_neg (not_lt.mpr hb.le)]; decide
  · rw [if_pos (mul_neg_of_pos_of_neg ha hb), if_neg (not_lt.mpr ha.le), if_pos hb]; decide
  · rw [if_neg (not_lt.mpr (mul_pos ha hb).le), if_neg (not_lt.mpr ha.le),
      if_neg (not_lt.mpr hb.le)]; decide

noncomputable def sgn (n : ℕ) : Words n ℝ →+ ZMod 2 :=
  FreeAbelianGroup.lift (fun v : Fin n → ℝˣ => ∏ i, g (v i))

lemma sgn_of (n : ℕ) (v : Fin n → ℝˣ) : sgn n (FreeAbelianGroup.of v) = ∏ i, g (v i) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma sgn_update (n : ℕ) (v : Fin n → ℝˣ) (i : Fin n) (x : ℝˣ) :
    sgn n (FreeAbelianGroup.of (Function.update v i x)) =
      g x * ∏ j ∈ Finset.univ.erase i, g (v j) := by
  rw [sgn_of, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma rel_le (n : ℕ) : relations n ℝ ≤ (sgn n).ker := by
  unfold relations
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  change Relation n ℝ x at hx
  cases hx with
  | multilinear v i a b =>
    rw [map_sub, map_sub, sgn_update, sgn_update, sgn_update, g_mul]; ring
  | steinberg v i j h hs =>
    rw [sgn_of]
    by_cases hi : ((v i : ℝˣ) : ℝ) < 0
    · apply Finset.prod_eq_zero (Finset.mem_univ j)
      unfold g; rw [if_neg]; linarith
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      unfold g; rw [if_neg hi]

end OMA.S_mo_376523

open OMA.S_mo_376523 in
theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn h
  obtain ⟨A, _, _, e, he⟩ := h ℝ
  let f : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  let v : Fin n → ℝˣ := fun _ => -1
  have h1 := he ℝ ℂ f (FreeAbelianGroup.of v)
  have h0 := he ℝ ℂ f 0
  have hmem : FreeAbelianGroup.of (fun i => Units.map f.toMonoidHom (v i)) ∈ relations n ℂ := by
    apply key_mem (Units.mk0 Complex.I Complex.I_ne_zero) ?_ _ ⟨0, by omega⟩ ⟨1, by omega⟩ ?_ ?_ ?_
    · ext; simp
    · simp [Fin.ext_iff]
    · ext; simp [v]
    · ext; simp [v]
  have hz : classOf (FreeAbelianGroup.map (fun (v : Fin n → ℝˣ) i => Units.map f.toMonoidHom (v i))
      (FreeAbelianGroup.of v)) = (0 : Milnor n ℂ) := by
    rw [FreeAbelianGroup.map_of_apply]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hmem
  have hz0 : classOf (FreeAbelianGroup.map (fun (v : Fin n → ℝˣ) i => Units.map f.toMonoidHom (v i))
      (0 : Words n ℝ)) = (0 : Milnor n ℂ) := by
    rw [map_zero, map_zero]
  have h2 : f.comp (e ℝ (classOf (FreeAbelianGroup.of v))) = f.comp (e ℝ (classOf 0)) :=
    h1.symm.trans ((congrArg (e ℂ) (hz.trans hz0.symm)).trans h0)
  have h3 : e ℝ (classOf (FreeAbelianGroup.of v)) = e ℝ (classOf 0) := by
    apply AlgHom.ext
    intro a
    have := DFunLike.congr_fun h2 a
    exact f.toRingHom.injective this
  have h4 := (e ℝ).injective h3
  rw [map_zero] at h4
  have h5 : FreeAbelianGroup.of v ∈ relations n ℝ := (QuotientAddGroup.eq_zero_iff _).mp h4
  have h6 := rel_le n h5
  rw [AddMonoidHom.mem_ker] at h6
  have hg : g (-1) = 1 := by
    unfold g; rw [if_pos]; simp
  have h7 : sgn n (FreeAbelianGroup.of v) = 1 := by
    rw [sgn_of]; exact Finset.prod_eq_one (fun i _ => hg)
  rw [h7] at h6
  exact absurd h6 (by decide)
