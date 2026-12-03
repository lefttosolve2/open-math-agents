import OMAStatements.S_mo_209918
import Mathlib

open Topology in
theorem OMA.minor_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (n : ℕ)
    (hfd : FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H)))
    (hr : Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) ≤ n) (y x : Fin (n + 1) → H) :
    (Matrix.of fun i j => inner ℂ (y i) (T (x j))).det = 0 := by
  classical
  let v : Fin (n + 1) → LinearMap.range (T : H →ₗ[ℂ] H) := fun j => ⟨T (x j), ⟨x j, rfl⟩⟩
  have hv : ¬ LinearIndependent ℂ v := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hv
  obtain ⟨g, hg, i0, hi0⟩ := hv
  have hg' : ∑ j, g j • T (x j) = 0 := by
    have := congrArg Subtype.val hg
    simpa [v] using this
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨g, fun h => hi0 (by rw [h]; rfl), ?_⟩
  funext i
  have h0 : inner ℂ (y i) (∑ j, g j • T (x j)) = 0 := by rw [hg']; simp
  rw [inner_sum] at h0
  simpa [Matrix.mulVec, dotProduct, inner_smul_right, mul_comm] using h0

open scoped ComplexOrder in
theorem OMA.minor_exists {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (n : ℕ)
    (hr : n + 1 ≤ Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H))) :
    ∃ x : Fin (n + 1) → H, (Matrix.of fun i j => inner ℂ (T (x i)) (T (x j))).det ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hr
  have hx : ∀ i, ∃ x, T x = (f i : H) := fun i => by
    obtain ⟨x, hx⟩ := (f i).2
    exact ⟨x, hx⟩
  choose x hx using hx
  refine ⟨x, ?_⟩
  have hli : LinearIndependent ℂ (fun i => T (x i)) := by
    have := hf.map' (LinearMap.range (T : H →ₗ[ℂ] H)).subtype (Submodule.ker_subtype _)
    have e : (fun i => T (x i)) = ((LinearMap.range (T : H →ₗ[ℂ] H)).subtype ∘ f) := by
      funext i
      simp [hx]
    rw [e]
    exact this
  have hpd := Matrix.posDef_gram_of_linearIndependent hli
  exact hpd.det_pos.ne'

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_209918.main := by
  intro H _ _ _ U W hUo hUc hW hfin
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∃ z ∈ U, ∃ x : Fin (n + 1) → H,
      (Matrix.of fun i j => inner ℂ (W z (x i)) (W z (x j))).det ≠ 0 := by
    intro n
    obtain ⟨z, hz, hlt⟩ := hcon n
    obtain ⟨x, hx⟩ := OMA.minor_exists (W z) n hlt
    exact ⟨z, hz, x, hx⟩
  choose z hzU x hx using key
  let d : ℕ → ℂ → ℂ := fun n w =>
    (Matrix.of fun i j => inner ℂ (W (z n) (x n i)) (W w (x n j))).det
  have hd : ∀ n, AnalyticOnNhd ℂ (d n) U := by
    intro n
    have hent : ∀ i j,
        AnalyticOnNhd ℂ (fun w => inner ℂ (W (z n) (x n i)) (W w (x n j))) U := by
      intro i j
      exact ((innerSL ℂ (W (z n) (x n i))).comp
        (ContinuousLinearMap.apply ℂ H (x n j))).comp_analyticOnNhd hW
    have hrw : d n = ∑ σ : Equiv.Perm (Fin (n + 1)), fun w =>
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i, inner ℂ (W (z n) (x n (σ i))) (W w (x n i)) := by
      funext w
      simp [d, Matrix.det_apply']
    rw [hrw]
    refine Finset.analyticOnNhd_sum _ (fun σ _ => analyticOnNhd_const.mul ?_)
    have := Finset.analyticOnNhd_prod (𝕜 := ℂ) Finset.univ (fun i _ => hent (σ i) i)
    convert this using 1
    funext w
    simp
  have hcount : ∀ n, {w | w ∈ U ∧ d n w = 0}.Countable := by
    intro n
    apply (HereditarilyLindelofSpace.isLindelof _).countable
    rw [discreteTopology_subtype_iff]
    rintro w ⟨hwU, -⟩
    rw [Filter.inf_principal_eq_bot]
    by_contra hne
    have hfreq : ∃ᶠ u in 𝓝[≠] w, u ∈ U ∧ d n u = 0 := hne
    have h0 := (hd n).eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hwU
      (hfreq.mono (fun _ h => h.2))
    exact hx n (by simpa [d] using h0 (hzU n))
  have hcover : U ⊆ ⋃ n, {w | w ∈ U ∧ d n w = 0} := by
    intro w hw
    refine Set.mem_iUnion.2 ⟨Module.finrank ℂ (LinearMap.range (W w : H →ₗ[ℂ] H)), hw, ?_⟩
    exact OMA.minor_zero (W w) _ (hfin w hw) le_rfl _ _
  have hUcount : U.Countable := (Set.countable_iUnion hcount).mono hcover
  obtain ⟨z0, hz0, -⟩ := hcon 0
  have hdense := hUcount.dense_compl ℂ
  obtain ⟨w, hw1, hw2⟩ := hdense.inter_open_nonempty U hUo ⟨z0, hz0⟩
  exact hw2 hw1
