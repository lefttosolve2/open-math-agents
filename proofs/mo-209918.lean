import OMAStatements.S_mo_209918
import Mathlib

namespace OMA.H209918

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma minor_eq_zero {n : ℕ} (T : H →L[ℂ] H)
    [FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H))]
    (hT : Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) ≤ n) (x y : Fin (n + 1) → H) :
    (Matrix.of fun i j => inner ℂ (y i) (T (x j))).det = 0 := by
  let v : Fin (n + 1) → LinearMap.range (T : H →ₗ[ℂ] H) := fun j => ⟨T (x j), ⟨x j, rfl⟩⟩
  have hv : ¬ LinearIndependent ℂ v := fun h => by
    have h1 := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg, k, hk⟩ := Fintype.not_linearIndependent_iff.1 hv
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨g, fun h => hk (by rw [h]; rfl), ?_⟩
  have h2 : ∑ j, g j • T (x j) = 0 := by
    have h3 := congrArg Subtype.val hg
    simpa [v] using h3
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have h4 : inner ℂ (y i) (∑ j, g j • T (x j)) = 0 := by rw [h2, inner_zero_right]
  rw [inner_sum] at h4
  rw [← h4]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]

lemma finrank_le_of_minors {n : ℕ} (T : H →L[ℂ] H)
    [FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H))]
    (h : ∀ x y : Fin (n + 1) → H, (Matrix.of fun i j => inner ℂ (y i) (T (x j))).det = 0) :
    Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) ≤ n := by
  by_contra hlt
  have h' : n + 1 ≤ Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) := by omega
  let b := Module.finBasis ℂ (LinearMap.range (T : H →ₗ[ℂ] H))
  have hli : LinearIndependent ℂ (b ∘ Fin.castLE h') :=
    b.linearIndependent.comp _ (Fin.castLE_injective h')
  choose x hx using fun j => LinearMap.mem_range.1 (b (Fin.castLE h' j)).2
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (h x (fun i => T (x i)))
  have hi : ∀ i, inner ℂ (T (x i)) (∑ j, c j • T (x j)) = 0 := by
    intro i
    have h1 := congrFun hMc i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [inner_sum, ← h1]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]
  have hw : ∑ j, c j • T (x j) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hi i, mul_zero]
  have hsum : ∑ j, c j • (b ∘ Fin.castLE h') j = 0 := by
    apply Subtype.ext
    simp only [Function.comp_apply, Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
    rw [← hw]
    exact Finset.sum_congr rfl fun j _ => by rw [← hx j]; rfl
  exact hc (funext (Fintype.linearIndependent_iff.1 hli c hsum))

end OMA.H209918

theorem OMA.solution : type_of% @OMA.S_mo_209918.main := by
  intro H _ _ _ U W hUo hUc hW hfin
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun z hz => absurd hz (Set.notMem_empty z)⟩
  let g : (n : ℕ) → (Fin (n + 1) → H) → (Fin (n + 1) → H) → ℂ → ℂ := fun n x y z =>
    (Matrix.of fun i j => inner ℂ (y i) (W z (x j))).det
  have hg : ∀ n x y, AnalyticOnNhd ℂ (g n x y) U := by
    intro n x y
    have hent : ∀ i j, AnalyticOnNhd ℂ (fun z => inner ℂ (y i) (W z (x j))) U := fun i j =>
      ((innerSL ℂ (y i)).comp (ContinuousLinearMap.apply ℂ H (x j))).comp_analyticOnNhd hW
    have hfun : g n x y = ∑ σ : Equiv.Perm (Fin (n + 1)), fun z =>
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, inner ℂ (y (σ i)) (W z (x i)) := by
      funext z
      simp [g, Matrix.det_apply']
    rw [hfun]
    exact Finset.analyticOnNhd_sum _ fun σ _ =>
      analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ => hent (σ i) i)
  let F : ℕ → Set ℂ := fun n => Uᶜ ∪ {z | ∀ x y, g n x y z = 0}
  have hFc : ∀ n, IsClosed (F n) := by
    intro n
    rw [← isOpen_compl_iff]
    have hc : (F n)ᶜ = ⋃ x, ⋃ y, U ∩ (g n x y) ⁻¹' {0}ᶜ := by
      ext z
      simp only [F, Set.compl_union, compl_compl, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_setOf_eq, not_forall, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
        exists_and_left]
    rw [hc]
    exact isOpen_iUnion fun x => isOpen_iUnion fun y =>
      (hg n x y).continuousOn.isOpen_inter_preimage hUo isOpen_compl_singleton
  have hFu : ⋃ n, F n = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hz : z ∈ U
    · have := hfin z hz
      exact ⟨_, Or.inr fun x y => OMA.H209918.minor_eq_zero (W z) le_rfl x y⟩
    · exact ⟨0, Or.inl hz⟩
  obtain ⟨z₀, hz₀U, hz₀⟩ := (dense_iUnion_interior_of_closed hFc hFu).inter_open_nonempty U hUo hne
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz₀
  refine ⟨n, fun z hz => ?_⟩
  have := hfin z hz
  apply OMA.H209918.finrank_le_of_minors
  intro x y
  have hev : g n x y =ᶠ[nhds z₀] 0 := by
    filter_upwards [hUo.mem_nhds hz₀U, isOpen_interior.mem_nhds hn] with w hwU hwF
    rcases interior_subset hwF with h | h
    · exact absurd hwU h
    · exact h x y
  exact (hg n x y).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀U hev hz
