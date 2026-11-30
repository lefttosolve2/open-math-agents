import OMAStatements.S_mo_129030

namespace OMA.P_mo_129030

open OMA.S_mo_129030

private noncomputable def p0 : E 1 := 0
private noncomputable def p1 : E 1 := WithLp.toLp 2 ![1]

private noncomputable def phi : E 1 → E 1 :=
  fun x => WithLp.toLp 2 ![1 + 2 * x 0 - 3 * (x 0) ^ 2]

private lemma phi_p0 : phi p0 = p1 := by
  ext i; fin_cases i; simp [phi, p0, p1]

private lemma phi_p1 : phi p1 = p0 := by
  ext i; fin_cases i; simp [phi, p0, p1]; norm_num

private lemma p0_ne_p1 : p0 ≠ p1 := by
  intro h
  have h0 := congrArg (fun v : E 1 => v 0) h
  simp [p0, p1] at h0

private lemma phi_contDiff : ContDiff ℝ 1 phi := by
  let e : (Fin 1 → ℝ) ≃L[ℝ] E 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hphi : phi = fun x => e ![1 + 2 * x 0 - 3 * (x 0) ^ 2] := by
    funext x; ext i; fin_cases i; rfl
  rw [hphi]
  refine e.contDiff.comp ?_
  rw [contDiff_pi]
  intro i; fin_cases i
  have h0 : ContDiff ℝ 1 (fun x : E 1 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact (contDiff_const.add (contDiff_const.mul h0)).sub (contDiff_const.mul (h0.pow 2))

private lemma phi_hasFDerivAt (x : E 1) :
    HasFDerivAt phi ((2 - 6 * x 0) • ContinuousLinearMap.id ℝ (E 1)) x := by
  let e : (Fin 1 → ℝ) ≃L[ℝ] E 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hphi : phi = fun y => e ![1 + 2 * y 0 - 3 * (y 0) ^ 2] := by
    funext y; ext i; fin_cases i; rfl
  rw [hphi]
  have hcoord : HasFDerivAt (fun y : E 1 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hf0 : HasFDerivAt (fun y : E 1 => 1 + 2 * y 0 - 3 * (y 0) ^ 2)
      ((2 - 6 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) x).add (hcoord.const_mul 2)).sub
      ((hcoord.pow 2).const_mul 3)
    have hL : ((0 : E 1 →L[ℝ] ℝ) + (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) -
        (3 : ℝ) • ((2 : ℕ) • x 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) =
        (2 - 6 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      ext v; simp; ring
    exact hL ▸ h1
  have hpi : HasFDerivAt (fun y : E 1 => (![1 + 2 * y 0 - 3 * (y 0) ^ 2] : Fin 1 → ℝ))
      (ContinuousLinearMap.pi fun (_ : Fin 1) =>
        (2 - 6 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    rw [hasFDerivAt_pi']
    intro i; fin_cases i; exact hf0
  have hcomp := e.hasFDerivAt.comp x hpi
  have hLeq : e.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun (_ : Fin 1) =>
        (2 - 6 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) =
      (2 - 6 * x 0) • ContinuousLinearMap.id ℝ (E 1) := by
    ext v i; fin_cases i; simp [e]
  rwa [hLeq] at hcomp

end OMA.P_mo_129030

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129030.main) := by
  intro hmain
  let J : Set (OMA.S_mo_129030.E 1) := {OMA.P_mo_129030.p0, OMA.P_mo_129030.p1}
  let U : Fin 1 → Set (OMA.S_mo_129030.E 1) := fun _ => J
  have hcomp : IsCompact J := (Set.finite_singleton _ |>.insert _).isCompact
  have himg : OMA.P_mo_129030.phi '' J = J := by
    ext y
    simp only [J, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inr OMA.P_mo_129030.phi_p0
      · exact Or.inl OMA.P_mo_129030.phi_p1
    · rintro (rfl | rfl)
      · exact ⟨OMA.P_mo_129030.p1, Or.inr rfl, OMA.P_mo_129030.phi_p1⟩
      · exact ⟨OMA.P_mo_129030.p0, Or.inl rfl, OMA.P_mo_129030.phi_p0⟩
  have hexp : OMA.S_mo_129030.Expanding OMA.P_mo_129030.phi J := by
    refine ⟨1, fun x hx v hv => ?_⟩
    simp only [Function.iterate_one]
    rw [(OMA.P_mo_129030.phi_hasFDerivAt x).fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rcases hx with rfl | rfl
    · have hc : |2 - 6 * OMA.P_mo_129030.p0 0| = 2 := by simp [OMA.P_mo_129030.p0]
      rw [hc]; linarith
    · have hc : |2 - 6 * OMA.P_mo_129030.p1 0| = 4 := by simp [OMA.P_mo_129030.p1]; norm_num
      rw [hc]; linarith
  have hpart : OMA.S_mo_129030.IsTopPartition J U := by
    refine ⟨fun _ => ⟨Set.univ, isOpen_univ, by simp [U]⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, subset_closure hx⟩
  have hmarkov : ∀ i j, OMA.P_mo_129030.phi '' U i ∩ U j = ∅ ∨ U j ⊆ OMA.P_mo_129030.phi '' U i :=
    fun _ _ => Or.inr (by simp [U, himg])
  have hcl : closure J = J := hcomp.isClosed.closure_eq
  have hinj : ∀ i, Set.InjOn OMA.P_mo_129030.phi (closure (U i)) := by
    intro _ x hx y hy hxy
    simp only [U, hcl, J, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · rw [OMA.P_mo_129030.phi_p0, OMA.P_mo_129030.phi_p1] at hxy
      exact absurd hxy.symm OMA.P_mo_129030.p0_ne_p1
    · rw [OMA.P_mo_129030.phi_p0, OMA.P_mo_129030.phi_p1] at hxy
      exact absurd hxy OMA.P_mo_129030.p0_ne_p1
    · rfl
  have hsub := hmain 1 OMA.P_mo_129030.phi J 1 U OMA.P_mo_129030.phi_contDiff hcomp himg hexp hpart
    hmarkov hinj (fun _ => 0)
  have hiter : ∀ n : ℕ, ∀ x ∈ J, OMA.P_mo_129030.phi^[n] x ∈ J := by
    intro n
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      rw [← himg]
      exact ⟨_, ih x hx, rfl⟩
  have h0mem : OMA.P_mo_129030.p0 ∈ ⋂ n : ℕ, OMA.P_mo_129030.phi^[n] ⁻¹' closure (U 0) := by
    simp only [Set.mem_iInter, Set.mem_preimage, U, hcl]
    intro n; exact hiter n _ (Or.inl rfl)
  have h1mem : OMA.P_mo_129030.p1 ∈ ⋂ n : ℕ, OMA.P_mo_129030.phi^[n] ⁻¹' closure (U 0) := by
    simp only [Set.mem_iInter, Set.mem_preimage, U, hcl]
    intro n; exact hiter n _ (Or.inr rfl)
  exact OMA.P_mo_129030.p0_ne_p1 (hsub h0mem h1mem)
