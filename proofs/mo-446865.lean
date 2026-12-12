import OMAStatements.S_mo_446865
open Set Filter Topology Function
open scoped symmDiff

namespace OMA.S_mo_446865

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem strongSum (P : ℕ → H →L[ℂ] H)
    (hs : ∀ i, star (P i) = P i)
    (hm : ∀ i j, P i * P j = if i = j then P i else 0) :
    ∃ Q : H →L[ℂ] H, ∀ v, HasSum (fun i => P i v) (Q v) := by
  have moveP (i : ℕ) (v w : H) : inner ℂ (P i v) w = inner ℂ v (P i w) := by
    have h := ContinuousLinearMap.adjoint_inner_left (P i) w v
    rwa [← ContinuousLinearMap.star_eq_adjoint, hs] at h
  have act (i j : ℕ) (v : H) : P i (P j v) = if i = j then P i v else 0 := by
    rw [← mul_apply_eq_comp, hm]
    split <;> rfl
  let G (i : ℕ) := LinearMap.range (P i).toLinearMap
  have orth : OrthogonalFamily ℂ (fun i => ↥(G i)) (fun i => (G i).subtypeₗᵢ) := by
    intro i j hij v w
    obtain ⟨a, ha⟩ := v.property
    obtain ⟨b, hb⟩ := w.property
    change inner ℂ (v : H) (w : H) = 0
    change P i a = (v : H) at ha
    change P j b = (w : H) at hb
    rw [← ha, ← hb, moveP, act, if_neg hij, inner_zero_right]
  have bound (v : H) (s : Finset ℕ) : ‖∑ i ∈ s, P i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    let y := ∑ i ∈ s, P i v
    have h : inner ℂ y (v - y) = 0 := by
      unfold y
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [moveP, map_sub, map_sum, Finset.sum_eq_single_of_mem i hi]
      · rw [act, if_pos rfl, sub_self, inner_zero_right]
      · intro j _ hji
        rw [act, if_neg (Ne.symm hji)]
    have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
    rw [add_sub_cancel] at e
    change ‖y‖ ^ 2 ≤ _
    nlinarith [sq_nonneg ‖v - y‖]
  have sums (v : H) : Summable (fun i => P i v) := by
    let f : ∀ i, G i := fun i => ⟨P i v, v, rfl⟩
    apply (orth.summable_iff_norm_sq_summable f).mpr
    refine summable_of_sum_le (fun i => sq_nonneg _) (c := ‖v‖ ^ 2) fun s => ?_
    rw [← orth.norm_sum f s]
    exact bound v s
  let L : H →ₗ[ℂ] H :=
    { toFun := fun v => ∑' i, P i v
      map_add' := by
        intro v w
        simp only [map_add]
        exact (sums v).tsum_add (sums w)
      map_smul' := by
        intro c v
        simp only [map_smul, RingHom.id_apply]
        exact ((sums v).hasSum.const_smul c).tsum_eq }
  have b (v : H) : ‖L v‖ ≤ 1 * ‖v‖ := by
    have t : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, P i v) atTop (𝓝 (L v)) :=
      (sums v).hasSum
    have e := le_of_tendsto (t.norm.pow 2) (Eventually.of_forall (bound v))
    nlinarith [norm_nonneg v]
  exact ⟨L.mkContinuous 1 b, fun v => (sums v).hasSum⟩


private theorem agree {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {f g : C(X, ℂ)} (h : ∀ᶠ x in residual X, f x = g x) : f = g := by
  have d : Dense {x | f x = g x} := dense_of_mem_residual h
  have e : Set.EqOn f g {x | f x = g x} := fun _ hx => hx
  exact ContinuousMap.ext fun x => e.closure f.continuous g.continuous (d x)

end OMA.S_mo_446865

open OMA.S_mo_446865

/-- Use the strong limit route suggested in the MO comments. No character
is applied termwise to an infinite sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_446865.main := by
  classical
  intro H X _ _ _ _ _ _ A Γ T μ faithful closed clopens M borel disj
  have rep (B : Set ℂ) (hb : MeasurableSet B) : ∀ᶠ x in residual X,
      Γ (μ B) x = B.indicator (fun _ => (1 : ℂ)) (Γ T x) := by
    obtain ⟨K, _, hK, hΓ⟩ := clopens B hb
    change ∀ᶠ x in residual X, x ∉ ((Γ T ⁻¹' B) ∆ K) at hK
    filter_upwards [hK] with x hx
    rw [hΓ]
    by_cases h : Γ T x ∈ B
    · have hk : x ∈ K := by
        by_contra hn
        exact hx (Or.inl ⟨h, hn⟩)
      simp [hk, h]
    · have hk : x ∉ K := fun hm => hx (Or.inr ⟨hm, h⟩)
      simp [hk, h]
  let p := fun i => μ (M i)
  let u := μ (⋃ n, M n)
  let P := fun i => A.subtype (p i)
  have hu := rep (⋃ n, M n) (MeasurableSet.iUnion borel)
  have hp : ∀ᶠ x in residual X, ∀ i,
      Γ (p i) x = (M i).indicator (fun _ => (1 : ℂ)) (Γ T x) :=
    eventually_countable_forall.mpr fun i => rep _ (borel i)
  have hs (i : ℕ) : star (P i) = P i := by
    have e : star (p i) = p i := by
      apply faithful
      apply agree
      filter_upwards [hp] with x hx
      simp only [map_star, ContinuousMap.star_apply, hx]
      by_cases h : Γ T x ∈ M i <;> simp [h]
    exact (map_star A.subtype (p i)).symm.trans (congrArg A.subtype e)
  have hm (i j : ℕ) : P i * P j = if i = j then P i else 0 := by
    have e : p i * p j = if i = j then p i else 0 := by
      apply faithful
      apply agree
      filter_upwards [hp] with x hx
      by_cases hij : i = j
      · subst j
        by_cases h : Γ T x ∈ M i <;> simp [hx, h]
      · by_cases h : Γ T x ∈ M i
        · have hn : Γ T x ∉ M j := fun hj => Set.disjoint_left.mp (disj hij) h hj
          simp [hij, hx, hn]
        · simp [hij, hx, h]
    unfold P
    rw [← map_mul, e]
    split <;> simp
  have sub (i : ℕ) : u * p i = p i := by
    apply faithful
    apply agree
    filter_upwards [hu, hp] with x h hx
    change Γ u x = _ at h
    by_cases hi : Γ T x ∈ M i
    · have hall : Γ T x ∈ ⋃ n, M n := mem_iUnion.mpr ⟨i, hi⟩
      simp [h, hall]
    · simp [hx, hi]
  obtain ⟨Q, hQ⟩ := strongSum P hs hm
  have hmem : Q ∈ A := by
    apply closed (fun k => ∑ i ∈ Finset.range k, p i)
    intro v
    simp only [map_sum, sum_apply]
    exact (hQ v).tendsto_sum_nat
  let q : A := ⟨Q, hmem⟩
  have upper (i : ℕ) : q * p i = p i := by
    apply Subtype.ext
    change Q * P i = P i
    ext v
    change Q (P i v) = P i v
    apply (hQ (P i v)).unique
    have e : (fun j => P j (P i v)) = fun j => if j = i then P i v else 0 := by
      funext j
      rw [← mul_apply_eq_comp, hm]
      split
      · subst j
        rfl
      · rfl
    rw [e]
    exact hasSum_ite_eq i (P i v)
  have lower : u * q = q := by
    apply Subtype.ext
    change A.subtype u * Q = Q
    ext v
    apply ((hQ v).map (A.subtype u) (A.subtype u).continuous).unique
    have e : (A.subtype u) ∘ (fun i => P i v) = fun i => P i v := by
      funext i
      simp only [comp_apply, P, ← mul_apply_eq_comp, ← map_mul, sub]
    rw [e]
    exact hQ v
  have eq : q = u := by
    apply faithful
    apply agree
    filter_upwards [hu, hp] with x h hx
    change Γ u x = _ at h
    rw [h]
    by_cases hi : Γ T x ∈ ⋃ n, M n
    · rw [indicator_of_mem hi]
      obtain ⟨i, hi'⟩ := mem_iUnion.mp hi
      have e := congrArg (fun a : A => Γ a x) (upper i)
      simpa [hx, hi'] using e
    · have e := congrArg (fun a : A => Γ a x) lower.symm
      simpa [h, hi] using e
  have qe : Q = A.subtype u := congrArg A.subtype eq
  rw [qe] at hQ
  refine ⟨hQ, ?_, ?_⟩
  · intro R hR
    ext v
    exact tendsto_nhds_unique (hR v) (hQ v).tendsto_sum_nat
  · intro R hR
    have er : R = u := by
      apply Subtype.ext
      change A.subtype R = A.subtype u
      ext v
      exact tendsto_nhds_unique (hR v) (hQ v).tendsto_sum_nat
    rw [er]
    exact clopens _ (MeasurableSet.iUnion borel)
