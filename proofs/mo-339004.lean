import OMAStatements.S_mo_339004
import Mathlib

theorem Y_split {K : Type*} [Field K] (M : ℕ → Type*) [∀ n, AddCommGroup (M n)]
    [∀ n, Module K (M n)] (d : ∀ n, M (n + 1) →ₗ[K] M n) (hsurj : Function.Surjective (d 0))
    (hex : ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)) :
    ∃ δ : ∀ n, M n →ₗ[K] M (n + 1),
      d 0 ∘ₗ δ 0 = LinearMap.id ∧ ∀ n, d (n + 1) ∘ₗ δ (n + 1) + δ n ∘ₗ d n = LinearMap.id := by
  choose W hW using fun n => Submodule.exists_isCompl (LinearMap.ker (d n))
  let g : ∀ n, LinearMap.range (d n) →ₗ[K] M (n + 1) := fun n =>
    (W n).subtype ∘ₗ (Submodule.quotientEquivOfIsCompl _ _ (hW n)).toLinearMap ∘ₗ
      (d n).quotKerEquivRange.symm.toLinearMap
  have hg1 : ∀ n (y : LinearMap.range (d n)), d n (g n y) = y := by
    intro n y
    set z := (d n).quotKerEquivRange.symm y with hz
    have hy : y = (d n).quotKerEquivRange z := by rw [hz, LinearEquiv.apply_symm_apply]
    show d n ((Submodule.quotientEquivOfIsCompl _ _ (hW n) z : W n) : M (n + 1)) = y
    rw [hy]
    set w := Submodule.quotientEquivOfIsCompl _ _ (hW n) z
    have hw : Submodule.Quotient.mk (p := LinearMap.ker (d n)) (w : M (n + 1)) = z := by
      rw [← Submodule.quotientEquivOfIsCompl_symm_apply _ _ (hW n)]
      exact LinearEquiv.symm_apply_apply _ _
    rw [← hw, LinearMap.quotKerEquivRange_apply_mk]
  have hg2 : ∀ n (w : W n) (h : d n w ∈ LinearMap.range (d n)), g n ⟨d n w, h⟩ = w := by
    intro n w h
    have e1 : (d n).quotKerEquivRange.symm ⟨d n w, h⟩ = Submodule.Quotient.mk (w : M (n + 1)) := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      simp
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, e1, Submodule.coe_subtype,
      Submodule.quotientEquivOfIsCompl_apply_mk_right]
  let P : ∀ n, M (n + 1) →ₗ[K] LinearMap.ker (d n) := fun n =>
    Submodule.projectionOnto _ _ (hW n)
  let Q : ∀ n, M (n + 1) →ₗ[K] W n := fun n =>
    Submodule.projectionOnto _ _ (hW n).symm
  have hPQ : ∀ n x, ((P n x : LinearMap.ker (d n)) : M (n + 1)) + (Q n x : M (n + 1)) = x :=
    fun n x => Submodule.projection_add_projection_eq_self (hW n) x
  let δ : ∀ n, M n →ₗ[K] M (n + 1) := fun n =>
    match n with
    | 0 => g 0 ∘ₗ (LinearEquiv.ofTop (LinearMap.range (d 0))
        (LinearMap.range_eq_top.2 hsurj)).symm.toLinearMap
    | m + 1 => g (m + 1) ∘ₗ Submodule.inclusion (hex m).ge ∘ₗ P m
  have hδd : ∀ n x, δ n (d n x) = g n ⟨d n x, LinearMap.mem_range_self _ _⟩ := by
    intro n x
    cases n with
    | zero =>
      simp only [δ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      congr 1
    | succ m =>
      simp only [δ, LinearMap.comp_apply]
      congr 1
      apply Subtype.ext
      have hk : d (m + 1) x ∈ LinearMap.ker (d m) := by
        rw [← hex m]; exact LinearMap.mem_range_self _ _
      simp only [Submodule.coe_inclusion, P]
      rw [Submodule.projectionOnto_apply_of_mem_left (hW m) hk]
  refine ⟨δ, ?_, fun n => ?_⟩
  · ext c
    simp only [δ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [hg1]
    rfl
  · ext x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [hδd]
    have e2 : d (n + 1) (δ (n + 1) x) = ((P n x : LinearMap.ker (d n)) : M (n + 1)) := by
      simp only [δ, LinearMap.comp_apply]
      rw [hg1]
      rfl
    have e3 : (⟨d n x, LinearMap.mem_range_self _ _⟩ : LinearMap.range (d n)) =
        ⟨d n (Q n x), LinearMap.mem_range_self _ _⟩ := by
      apply Subtype.ext
      simp only
      conv_lhs => rw [← hPQ n x]
      rw [map_add, (P n x).2, zero_add]
    rw [e2, e3, hg2]
    exact hPQ n x

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  intro K G _ _ _ _ d ε _ h0 _ _ hex
  apply Y_split _ d _ hex
  intro c
  refine ⟨exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K] algebraMap K _ c, ?_⟩
  rw [h0]
  exact ε.commutes c
