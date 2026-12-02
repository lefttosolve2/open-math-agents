import OMAStatements.S_mo_470722

-- Problem: MathOverflow 470722 — Larger possible chain of closed subspaces in the dual of a Banach space
-- Upstream: statements/mo-470722.lean (declaration OMA.S_mo_470722.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

namespace MO470722Proof

open OMA.S_mo_470722

/-- Weak*-closed annihilator of a subset `A ⊆ X` inside `WeakDual 𝕜 X`. -/
def ann {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : Set X) : Submodule 𝕜 (WeakDual 𝕜 X) where
  carrier := {φ | ∀ x ∈ A, φ x = 0}
  add_mem' {φ ψ} hφ hψ x hx := by
    change φ x + ψ x = 0
    rw [hφ x hx, hψ x hx, add_zero]
  zero_mem' x _ := rfl
  smul_mem' c {φ} hφ x hx := by
    change c * φ x = 0
    rw [hφ x hx, mul_zero]

lemma isClosed_ann {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : Set X) : IsClosed (ann (𝕜 := 𝕜) A : Set (WeakDual 𝕜 X)) := by
  have heq : (ann (𝕜 := 𝕜) A : Set (WeakDual 𝕜 X)) =
      ⋂ x ∈ A, (fun φ : WeakDual 𝕜 X => φ x) ⁻¹' {0} := by
    ext φ
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  rw [heq]
  exact isClosed_biInter fun x _ => isClosed_singleton.preimage (WeakDual.eval_continuous x)

lemma exists_ann_ne_zero {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (M : Submodule 𝕜 X) (hM : IsClosed (M : Set X)) {x : X} (hx : x ∉ M) :
    ∃ φ : WeakDual 𝕜 X, (∀ a ∈ M, φ a = 0) ∧ φ x ≠ 0 := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hconv : Convex ℝ (M : Set X) := (M.restrictScalars ℝ).convex
  obtain ⟨f, u, hlt, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv hM hx
  have hu_pos : 0 < u := by
    have h0 := hlt 0 M.zero_mem
    simpa using h0
  refine ⟨StrongDual.toWeakDual f, ?_, ?_⟩
  · intro a ha
    by_contra hfa
    let c : 𝕜 := ((u + 1 : ℝ) : 𝕜) * (f a)⁻¹
    have hca : c • a ∈ M := M.smul_mem c ha
    have hfa' : f a ≠ 0 := hfa
    have hval : f (c • a) = ((u + 1 : ℝ) : 𝕜) := by
      rw [map_smul, smul_eq_mul]
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hfa', mul_one]
    have hre := hlt (c • a) hca
    rw [hval, RCLike.ofReal_re] at hre
    linarith
  · intro hfx
    have h0 : RCLike.re (f x) = 0 := by
      change f x = 0 at hfx
      rw [hfx, map_zero]
    linarith

lemma dense_of_countable_dense_span {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {A : Set X} (hA : Dense (Submodule.span 𝕜 A : Set X)) (hAinf : Cardinal.aleph0 ≤ Cardinal.mk A) :
    ∃ T : Set X, Dense T ∧ Cardinal.mk T ≤ Cardinal.mk A := by
  obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense 𝕜
  let eval : (Σ n : ℕ, (Fin n → D) × (Fin n → A)) → X :=
    fun p => ∑ i : Fin p.1, (p.2.1 i : 𝕜) • (p.2.2 i : X)
  refine ⟨Set.range eval, ?_, ?_⟩
  · rw [dense_iff_closure_eq]
    have hsub : (Submodule.span 𝕜 A : Set X) ⊆ closure (Set.range eval) := by
      intro y hy
      change y ∈ Submodule.span 𝕜 A at hy
      rw [Submodule.mem_span_set] at hy
      obtain ⟨c, hc_supp, rfl⟩ := hy
      let s := c.support
      let n := s.card
      let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      have hsum_eq : c.sum (fun a r => r • a) =
          ∑ i : Fin n, c (e i).1 • (e i).1 := by
        rw [Finsupp.sum, ← Finset.sum_coe_sort s]
        exact (Equiv.sum_comp e (fun a : s => c a.1 • a.1)).symm
      rw [hsum_eq, Metric.mem_closure_iff]
      intro ε hε
      let M : ℝ := 1 + ∑ i : Fin n, ‖(e i).1‖
      have hM_pos : 0 < M := by
        have : 0 ≤ ∑ i : Fin n, ‖(e i).1‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      have hδ : 0 < ε / ((n : ℝ) + 1) / M := by positivity
      have hchoose : ∀ i : Fin n, ∃ d : D, dist (c (e i).1) (d : 𝕜) < ε / ((n : ℝ) + 1) / M := by
        intro i
        have hcl : c (e i).1 ∈ closure D := hDdense _
        rw [Metric.mem_closure_iff] at hcl
        obtain ⟨d, hdD, hdist⟩ := hcl _ hδ
        exact ⟨⟨d, hdD⟩, hdist⟩
      choose d hd using hchoose
      let v : Fin n → A := fun i => ⟨(e i).1, hc_supp (e i).2⟩
      refine ⟨eval ⟨n, d, v⟩, ⟨⟨n, d, v⟩, rfl⟩, ?_⟩
      dsimp only [eval, v]
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin n, (c (e i).1 • (e i).1 - (d i : 𝕜) • (e i).1)‖
          ≤ ∑ i : Fin n, ‖c (e i).1 • (e i).1 - (d i : 𝕜) • (e i).1‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, ‖c (e i).1 - (d i : 𝕜)‖ * ‖(e i).1‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← sub_smul, norm_smul]
        _ ≤ ∑ i : Fin n, (ε / ((n : ℝ) + 1) / M) * ‖(e i).1‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hdi : ‖c (e i).1 - (d i : 𝕜)‖ ≤ ε / ((n : ℝ) + 1) / M := by
                rw [← dist_eq_norm]; exact le_of_lt (hd i)
              exact mul_le_mul_of_nonneg_right hdi (norm_nonneg _)
        _ = (ε / ((n : ℝ) + 1) / M) * ∑ i : Fin n, ‖(e i).1‖ := by rw [← Finset.mul_sum]
        _ < (ε / ((n : ℝ) + 1) / M) * M := by
              refine mul_lt_mul_of_pos_left ?_ hδ
              dsimp only [M]; linarith
        _ = ε / ((n : ℝ) + 1) := by field_simp [ne_of_gt hM_pos]
        _ ≤ ε := by
              rw [div_le_iff₀ (by positivity)]
              have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
              nlinarith
    exact Set.eq_univ_of_subset (closure_minimal hsub isClosed_closure) hA.closure_eq
  · exact le_trans Cardinal.mk_range_le (by
      rw [Cardinal.mk_sigma]
      have hDle : Cardinal.mk D ≤ Cardinal.mk A :=
        le_trans (Cardinal.le_aleph0_iff_set_countable.mpr hDcnt) hAinf
      have hterm : ∀ n : ℕ, Cardinal.mk ((Fin n → D) × (Fin n → A)) ≤ Cardinal.mk A := by
        intro n
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_pi, Cardinal.mk_pi]
        simp only [Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin]
        have h1 : (Cardinal.mk D) ^ (n : Cardinal) ≤ (Cardinal.mk A) ^ (n : Cardinal) :=
          Cardinal.power_le_power_right hDle
        have h2 : (Cardinal.mk A) ^ (n : Cardinal) ≤ Cardinal.mk A := by
          cases n with
          | zero =>
            rw [Nat.cast_zero, Cardinal.power_zero]
            exact le_trans (le_of_lt Cardinal.one_lt_aleph0) hAinf
          | succ n =>
            exact le_of_eq (Cardinal.power_nat_eq hAinf (Nat.succ_pos n))
        have h3 : (Cardinal.mk D) ^ (n : Cardinal) * (Cardinal.mk A) ^ (n : Cardinal) ≤
            Cardinal.mk A * Cardinal.mk A := mul_le_mul' (le_trans h1 h2) h2
        rwa [Cardinal.mul_eq_self hAinf] at h3
      calc Cardinal.sum (fun n : ℕ => Cardinal.mk ((Fin n → D) × (Fin n → A)))
          ≤ Cardinal.sum (fun _ : ℕ => Cardinal.mk A) := Cardinal.sum_le_sum _ _ hterm
        _ = Cardinal.mk ℕ * Cardinal.mk A := by simp [Cardinal.sum_const]
        _ = Cardinal.aleph0 * Cardinal.mk A := by rw [Cardinal.mk_nat]
        _ = Cardinal.mk A := Cardinal.mul_eq_right hAinf hAinf (ne_of_gt Cardinal.aleph0_pos))

end MO470722Proof

theorem OMA.solution : type_of% @OMA.S_mo_470722.main := by
  intro 𝕜 _ X _ _ _ hnotfin
  classical
  -- Step 1: Pick a dense set S of cardinality dens X
  let κset : Set Cardinal := {κ | ∃ S : Set X, Dense S ∧ Cardinal.mk S = κ}
  have hne : κset.Nonempty := ⟨Cardinal.mk (Set.univ : Set X), Set.univ, dense_univ, rfl⟩
  have hmem : OMA.S_mo_470722.dens X ∈ κset := csInf_mem hne
  obtain ⟨S, hSdense, hScard⟩ := hmem
  -- Step 2: Well-order S with initial ordinal of |S|
  obtain ⟨r, hr_wo, _⟩ := Cardinal.ord_eq S
  let below : S → Set X := fun x => Subtype.val '' {y : S | r y x}
  let J : Set S := {x : S | (x : X) ∉ (Submodule.span 𝕜 (below x)).topologicalClosure}
  let W : S → Submodule 𝕜 (WeakDual 𝕜 X) := fun x => MO470722Proof.ann (below x)
  let L : Set (Submodule 𝕜 (WeakDual 𝕜 X)) := W '' J
  refine ⟨L, ?_, ?_, ?_⟩
  · -- IsChain (· ≤ ·) L
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne'
    rcases trichotomous_of r x y with hxy | rfl | hyx
    · right
      intro φ hφ z hz
      apply hφ z
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, trans_of r hw hxy, rfl⟩
    · exact absurd rfl hne'
    · left
      intro φ hφ z hz
      apply hφ z
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, trans_of r hw hyx, rfl⟩
  · -- Every subspace in L is weak*-closed
    rintro _ ⟨x, _, rfl⟩
    exact MO470722Proof.isClosed_ann (below x)
  · -- Cardinal.mk L = dens X
    have hWinj : Set.InjOn W J := by
      intro x hx y hy hWxy
      by_contra hne'
      rcases trichotomous_of r x y with hxy | hxy | hyx
      · obtain ⟨φ, hφ0, hφx⟩ := MO470722Proof.exists_ann_ne_zero
          (Submodule.span 𝕜 (below x)).topologicalClosure
          (Submodule.isClosed_topologicalClosure _) hx
        have hφWx : φ ∈ W x := fun z hz =>
          hφ0 z (Submodule.le_topologicalClosure _ (Submodule.subset_span hz))
        have hφWy : φ ∈ W y := hWxy ▸ hφWx
        exact hφx (hφWy x ⟨x, hxy, rfl⟩)
      · exact hne' hxy
      · obtain ⟨φ, hφ0, hφy⟩ := MO470722Proof.exists_ann_ne_zero
          (Submodule.span 𝕜 (below y)).topologicalClosure
          (Submodule.isClosed_topologicalClosure _) hy
        have hφWy : φ ∈ W y := fun z hz =>
          hφ0 z (Submodule.le_topologicalClosure _ (Submodule.subset_span hz))
        have hφWx : φ ∈ W x := hWxy.symm ▸ hφWy
        exact hφy (hφWx y ⟨y, hyx, rfl⟩)
    have hLcard : Cardinal.mk L = Cardinal.mk J := Cardinal.mk_image_eq_of_injOn _ _ hWinj
    rw [hLcard]
    apply le_antisymm
    · rw [← hScard]
      exact Cardinal.mk_subtype_le J
    · -- Prove S ⊆ closure (span 𝕜 (Subtype.val '' J)) by well-founded induction on r
      let M : Submodule 𝕜 X := (Submodule.span 𝕜 (Subtype.val '' J)).topologicalClosure
      have hMclosed : IsClosed (M : Set X) := Submodule.isClosed_topologicalClosure _
      have hSinM : ∀ x : S, (x : X) ∈ M := by
        intro x
        refine hr_wo.wf.induction (C := fun x : S => (x : X) ∈ M) x fun x ih => ?_
        by_cases hxJ : x ∈ J
        · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hxJ, rfl⟩)
        · have hxcl : (x : X) ∈ (Submodule.span 𝕜 (below x)).topologicalClosure := by
            simpa [J] using hxJ
          have hsub : below x ⊆ (M : Set X) := by
            rintro _ ⟨y, hyx, rfl⟩
            exact ih y hyx
          have hspan : Submodule.span 𝕜 (below x) ≤ M := Submodule.span_le.mpr hsub
          have hcl : (Submodule.span 𝕜 (below x)).topologicalClosure ≤ M :=
            Submodule.topologicalClosure_minimal _ hspan hMclosed
          exact hcl hxcl
      have hdenseJ : Dense (Submodule.span 𝕜 (Subtype.val '' J) : Set X) := by
        rw [dense_iff_closure_eq]
        have hSsub : S ⊆ closure (Submodule.span 𝕜 (Subtype.val '' J) : Set X) := by
          intro x hx
          exact hSinM ⟨x, hx⟩
        exact Set.eq_univ_of_subset (closure_minimal hSsub isClosed_closure) hSdense.closure_eq
      have hJinf : Cardinal.aleph0 ≤ Cardinal.mk J := by
        by_contra hlt
        rw [not_le] at hlt
        have hJfin : J.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hlt
        have himgfin : (Subtype.val '' J).Finite := hJfin.image _
        haveI : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Subtype.val '' J)) :=
          FiniteDimensional.span_of_finite 𝕜 himgfin
        have hcl : IsClosed (Submodule.span 𝕜 (Subtype.val '' J) : Set X) :=
          Submodule.closed_of_finiteDimensional _
        have htop : (Submodule.span 𝕜 (Subtype.val '' J) : Set X) = Set.univ := by
          rw [← hcl.closure_eq, hdenseJ.closure_eq]
        have htopSub : Submodule.span 𝕜 (Subtype.val '' J) = ⊤ :=
          SetLike.ext' htop
        haveI : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 X) := htopSub ▸ inferInstance
        exact hnotfin (Module.Finite.equiv Submodule.topEquiv)
      have himg_eq : Cardinal.mk (Subtype.val '' J : Set X) = Cardinal.mk J :=
        Cardinal.mk_image_eq Subtype.val_injective
      obtain ⟨T, hTdense, hTcard⟩ := MO470722Proof.dense_of_countable_dense_span
        hdenseJ (himg_eq ▸ hJinf)
      rw [himg_eq] at hTcard
      exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨T, hTdense, rfl⟩) hTcard
