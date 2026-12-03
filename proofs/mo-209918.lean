import OMAStatements.S_mo_209918

open scoped InnerProductSpace

universe u

namespace OMA.X_mo_209918

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def g (W : ℂ → (H →L[ℂ] H)) {m : ℕ} (x y : Fin m → H) (z : ℂ) : ℂ :=
  (Matrix.of fun i j => ⟪y i, W z (x j)⟫_ℂ).det

lemma g_an (W : ℂ → (H →L[ℂ] H)) (U : Set ℂ) (hW : AnalyticOnNhd ℂ W U) {m : ℕ}
    (x y : Fin m → H) : AnalyticOnNhd ℂ (g W x y) U := by
  have he : ∀ i j, AnalyticOnNhd ℂ (fun z => ⟪y i, W z (x j)⟫_ℂ) U := by
    intro i j
    have := ((innerSL ℂ (y i)).comp (ContinuousLinearMap.apply ℂ H (x j))).comp_analyticOnNhd hW
    convert this using 1
    funext z
    simp
  have hg : g W x y = fun z => ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, ⟪y (σ i), W z (x i)⟫_ℂ := by
    funext z
    unfold g
    rw [Matrix.det_apply']
    rfl
  rw [hg]
  apply Finset.analyticOnNhd_fun_sum
  intro σ _
  exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ (fun i _ => he _ _))

lemma rank_of_g {W : ℂ → (H →L[ℂ] H)} {m : ℕ} {x y : Fin m → H} {z : ℂ}
    (hfd : FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))) (h : g W x y z ≠ 0) :
    m ≤ Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) := by
  set M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => ⟪y i, W z (x j)⟫_ℂ with hM
  have hli : LinearIndependent ℂ (fun j => W z (x j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmv : M.mulVec c = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      have := congrArg (fun v => ⟪y i, v⟫_ℂ) hc
      simp only [inner_sum, inner_smul_right, inner_zero_right] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro j _
      ring
    intro i
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hmv) i
  let w : Fin m → LinearMap.range (W z : H →ₗ[ℂ] H) := fun j => ⟨W z (x j), x j, rfl⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp (LinearMap.range (W z : H →ₗ[ℂ] H)).subtype hli
  simpa using hw.fintype_card_le_finrank

lemma g_of_rank {W : ℂ → (H →L[ℂ] H)} {z : ℂ} {m : ℕ}
    (hfd : FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)))
    (hm : m ≤ Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))) :
    ∃ x y : Fin m → H, g W x y z ≠ 0 := by
  set R := LinearMap.range (W z : H →ₗ[ℂ] H)
  let b := Module.finBasis ℂ R
  have hmem : ∀ j : Fin m, ∃ v, (W z : H →ₗ[ℂ] H) v = (b (Fin.castLE hm j) : H) :=
    fun j => (b (Fin.castLE hm j)).2
  choose x hx using hmem
  refine ⟨x, fun j => W z (x j), ?_⟩
  have hli : LinearIndependent ℂ (fun j => W z (x j)) := by
    have h1 := (b.linearIndependent.comp _ (Fin.castLE_injective hm)).map' R.subtype
      (Submodule.ker_subtype R)
    have he : (fun j => W z (x j)) = R.subtype ∘ b ∘ Fin.castLE hm := by
      funext j
      have := hx j
      simp only [ContinuousLinearMap.coe_coe] at this
      simp [this]
    rw [he]
    exact h1
  exact (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)).2 hli

theorem X_main : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Set ℂ) (W : ℂ → (H →L[ℂ] H)),
    IsOpen U → IsPreconnected U → AnalyticOnNhd ℂ W U →
    (∀ z ∈ U, FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))) →
    ∃ N : ℕ, ∀ z ∈ U, Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) ≤ N := by
  intro H _ _ _ U W hU hpc hW hfd
  by_contra hcon
  push Not at hcon
  rcases U.eq_empty_or_nonempty with hUe | ⟨z₀, hz₀⟩
  · obtain ⟨z, hz, -⟩ := hcon 0
    simp [hUe] at hz
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : Nonempty U := ⟨⟨z₀, hz₀⟩⟩
  let rk : ℂ → ℕ := fun z => Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))
  let f : ℕ → Set U := fun n => {p | rk p.1 ≤ n}
  have hc : ∀ n, IsClosed (f n) := by
    intro n
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    simp only [f, rk, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
    obtain ⟨x, y, hxy⟩ := g_of_rank (hfd p.1 p.2) (Nat.succ_le_of_lt hp)
    have hcont : ContinuousAt (fun q : U => g W x y q.1) p :=
      ((g_an W U hW x y p.1 p.2).continuousAt).comp continuous_subtype_val.continuousAt
    filter_upwards [hcont.eventually_ne hxy] with q hq
    simp only [f, rk, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact Nat.lt_of_succ_le (rank_of_g (hfd q.1 q.2) hq)
  have hun : ⋃ n, f n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact Set.mem_iUnion.2 ⟨rk p.1, show rk p.1 ≤ rk p.1 from le_rfl⟩
  obtain ⟨n, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hc hun
  obtain ⟨z₁, hz₁U, hz₁⟩ := hcon n
  obtain ⟨x, y, hxy⟩ := g_of_rank (hfd z₁ hz₁U) (Nat.succ_le_of_lt hz₁)
  have hV : IsOpen (Subtype.val '' interior (f n)) :=
    hU.isOpenMap_subtype_val _ isOpen_interior
  have hev : g W x y =ᶠ[nhds p.1] 0 := by
    filter_upwards [hV.mem_nhds ⟨p, hp, rfl⟩] with z hz
    obtain ⟨q, hq, rfl⟩ := hz
    show g W x y q.1 = 0
    by_contra hne
    have h1 := rank_of_g (hfd q.1 q.2) hne
    have h2 : q ∈ f n := interior_subset hq
    simp only [f, Set.mem_ofPred_eq] at h2
    simp only [rk] at h2
    omega
  exact hxy ((g_an W U hW x y).eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc p.2 hev hz₁U)

end OMA.X_mo_209918

theorem OMA.solution : type_of% @OMA.S_mo_209918.main := OMA.X_mo_209918.X_main
