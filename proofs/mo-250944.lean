import OMAStatements.S_mo_250944

open scoped RealInnerProductSpace

private theorem projection_iff
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Submodule ℝ X) :
    (∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ↔
      ∃ (F : Submodule ℝ X) (hEF : E ≤ F), F ≠ E ∧
        ∃ P : F →ₗ[ℝ] E, (∀ y : E, P (Submodule.inclusion hEF y) = y) ∧
          ∀ z : F, ‖P z‖ ≤ ‖z‖ := by
  constructor
  · rintro ⟨x, hx, hn⟩
    let T : E × ℝ →ₗ[ℝ] X :=
      E.subtype.comp (LinearMap.fst ℝ E ℝ) +
        ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight x).comp (LinearMap.snd ℝ E ℝ)
    have hT (z : E × ℝ) : T z = (z.1 : X) + z.2 • x := rfl
    have hTin : Function.Injective T := by
      apply (injective_iff_map_eq_zero T).mpr
      intro z hz
      rw [hT] at hz
      have hz2 : z.2 = 0 := by
        by_contra h
        have hx' : z.2 • x ∈ E := by
          have he : z.2 • x = -(z.1 : X) := by
            exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hz)
          rw [he]
          exact E.neg_mem z.1.property
        apply hx
        simpa [smul_smul, inv_mul_cancel₀ h] using E.smul_mem z.2⁻¹ hx'
      have hz1 : z.1 = 0 := Subtype.ext (by simpa [hz2] using hz)
      exact Prod.ext hz1 hz2
    let F := T.range
    let e : (E × ℝ) ≃ₗ[ℝ] F := LinearEquiv.ofInjective T hTin
    have heval (v : E × ℝ) : (e v : X) = (v.1 : X) + v.2 • x := hT v
    have hEF : E ≤ F := fun y hy => ⟨(⟨y, hy⟩, 0), by simp [hT]⟩
    have hxF : x ∈ F := ⟨(0, 1), by simp [hT]⟩
    refine ⟨F, hEF, fun he => hx (he ▸ hxF),
      (LinearMap.fst ℝ E ℝ).comp e.symm.toLinearMap, ?_, ?_⟩
    · intro y
      have he : e (y, 0) = Submodule.inclusion hEF y := by
        apply Subtype.ext
        change (e (y, 0) : X) = (y : X)
        rw [heval]
        simp
      rw [← he]
      simp
    · intro z
      obtain ⟨v, rfl⟩ := e.surjective z
      change ‖(e.symm (e v)).1‖ ≤ ‖(e v : X)‖
      rw [e.symm_apply_apply, heval]
      exact hn (v.1 : X) v.1.property v.2
  · rintro ⟨F, hEF, hFE, P, hP, hnorm⟩
    obtain ⟨v, hv⟩ : ∃ v : F, (v : X) ∉ E := by
      by_contra! h
      exact hFE (le_antisymm (fun x hx => h ⟨x, hx⟩) hEF)
    let w := v - Submodule.inclusion hEF (P v)
    have hw : P w = 0 := by simp [w, hP]
    have hnot : (w : X) ∉ E := fun hm => hv (by
      have he := E.add_mem hm (P v).property
      simpa [w] using he)
    refine ⟨w, hnot, ?_⟩
    intro y hy a
    simpa [map_add, map_smul, hP, hw] using hnorm
      (Submodule.inclusion hEF ⟨y, hy⟩ + a • w)

theorem OMA.solution : type_of% @OMA.S_mo_250944.main := by
  refine ⟨projection_iff, ?_, ?_⟩
  · intro X _ _ E _ hE
    have hne : Eᗮ ≠ ⊥ := fun hz => hE (Submodule.orthogonal_eq_bot_iff.mp hz)
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Eᗮ, x ≠ (0 : X) := by
      by_contra! h
      exact hne (le_antisymm (fun y hy => by simpa using h y hy) bot_le)
    refine ⟨x, fun hmem => hx0 ?_, ?_⟩
    · have hzero := (Submodule.mem_orthogonal E x).mp hx x hmem
      simpa using hzero
    · intro y hy a
      have hz : ⟪y, a • x⟫ = 0 :=
        (Submodule.mem_orthogonal E (a • x)).mp (Eᗮ.smul_mem a hx) y hy
      have he := norm_add_sq_eq_norm_sq_add_norm_sq_real hz
      nlinarith [norm_nonneg y, norm_nonneg (y + a • x), sq_nonneg ‖a • x‖]
  · rintro ⟨x, hx, hp⟩
    let s : ℝ := ∑ i, x i
    have hs : s ≠ 0 := by
      intro hz
      have h := hp x hz (-1)
      simp only [neg_smul, one_smul, add_neg_cancel, norm_zero, norm_le_zero_iff] at h
      exact hx h
    let a : Fin 3 → ℝ := fun i => x i / s
    have ha : ∑ i, a i = 1 := by simp [a, ← Finset.sum_div, s, hs]
    have test (z : Fin 3 → ℝ) (hz : ‖z‖ ≤ 1) (i : Fin 3) :
        |z i - (∑ j, z j) * a i| ≤ 1 := by
      let b := ∑ j, z j
      let y : Fin 3 → ℝ := fun j => z j - b * a j
      have hy : ∑ j, y j = 0 := by
        simp [y, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, b]
      have he : y + (b / s) • x = z := by
        funext j
        change z j - b * (x j / s) + b / s * x j = z j
        ring
      have h := hp y hy (b / s)
      rw [he] at h
      have hi := (pi_norm_le_iff_of_nonneg zero_le_one).mp (h.trans hz) i
      simpa [y, b, Real.norm_eq_abs] using hi
    have hzero (i : Fin 3) : a i = 0 := by
      have hc : ‖(fun _ : Fin 3 => (1 : ℝ))‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        simp
      have hpos := (abs_le.mp (test _ hc i)).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at hpos
      norm_num at hpos
      let z : Fin 3 → ℝ := fun j => if i = j then -1 else 1
      have hz : ‖z‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        by_cases hij : i = j <;> simp [z, hij]
      have hsum : ∑ j, z j = 1 := by
        have hi : i ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ i
        rw [← Finset.sum_erase_add _ _ hi]
        have he : ∑ j ∈ Finset.univ.erase i, z j = (2 : ℝ) := by
          calc
            _ = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [z, Ne.symm (Finset.mem_erase.mp hj).1]
            _ = _ := by simp
        norm_num [he, z]
      have hneg := (abs_le.mp (test z hz i)).1
      simp [hsum, z] at hneg
      linarith
    simp [hzero] at ha
