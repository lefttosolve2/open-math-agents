import OMAStatements.S_mo_447546
import Mathlib

open Set Topology Metric OMA.S_mo_447546
open scoped Topology.Homotopy unitInterval

private theorem weak_countable {X Y : TopCat} (h : sameWeakType X Y) :
    Countable (ZerothHomotopy X) ↔ Countable (ZerothHomotopy Y) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨f, hf, _⟩ := h
    exact (Equiv.ofBijective (pathMap f) hf).countable_iff
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem convex_weak {s : Set ℝ} (hs : Convex ℝ s) (x : s) :
    sameWeakType (TopCat.of s) (TopCat.of Unit) := by
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp (hs.isPathConnected ⟨x, x.property⟩)
  let f : C(s, Unit) := ContinuousMap.const _ ()
  apply Relation.EqvGen.rel
  refine ⟨f, ⟨fun a b _ => Subsingleton.elim a b, ?_⟩, ?_⟩
  · intro y
    exact ⟨ZerothHomotopy.mk x, Subsingleton.elim _ _⟩
  · intro n _ a
    have hnull (p : Ω^ (Fin n) s a) : GenLoop.Homotopic p GenLoop.const := by
      let g (t : unitInterval × (Fin n → unitInterval)) : ℝ :=
        (1 - t.1.val) * (p t.2).val + t.1.val * a.val
      have hg (t) : g t ∈ s :=
        hs (p t.2).property a.property (by linarith [t.1.property.2]) t.1.property.1 (by ring)
      refine ⟨{ toFun := fun t => ⟨g t, hg t⟩
                continuous_toFun := by fun_prop
                map_zero_left := ?_
                map_one_left := ?_
                prop' := ?_ }⟩
      · intro b
        apply Subtype.ext
        simp [g]
      · intro b
        apply Subtype.ext
        simp [g, GenLoop.const]
      · intro t b hb
        apply Subtype.ext
        have hp := GenLoop.boundary p b hb
        change g (t, b) = (p b).val
        simp only [g, hp]
        ring
    have : Subsingleton (π_ n s a) := ⟨by
      rintro ⟨p⟩ ⟨q⟩
      exact Quotient.sound ((hnull p).trans (hnull q).symm)⟩
    have : Subsingleton (π_ n Unit (f a)) := ⟨by
      rintro ⟨p⟩ ⟨q⟩
      have he : p = q := by ext
      exact congrArg (Quotient.mk _) he⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩

private theorem real_local : locallyWeaklyContractible ℝ := by
  intro x V hV hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV x hx
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hsub,
    convex_weak (convex_ball x r) ⟨x, mem_ball_self hr⟩⟩

private noncomputable def f (x : ℝ) : ℝ := infDist x cantorSet

private theorem f_proper : IsProperMap f := by
  have hf : Continuous f := continuous_infDist_pt _
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine (isCompact_closedBall (0 : ℝ) (R + 2)).of_isClosed_subset (hK.isClosed.preimage hf) ?_
  intro x hx
  have hr : f x ≤ R := by
    have h := mem_closedBall.mp (hR hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ f x from infDist_nonneg)] at h
    exact h
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff ⟨0, zero_mem_cantorSet⟩).mp
    (show infDist x cantorSet < R + 1 from by change f x < R + 1; linarith)
  have hy1 : dist y 0 ≤ 1 := by
    have h := cantorSet_subset_unitInterval hy
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg h.1] using h.2
  have ht := dist_triangle x y 0
  exact mem_closedBall.mpr (by linarith)

private theorem center_fiber : f ⁻¹' ({0} : Set ℝ) = cantorSet := by
  ext x
  exact (isClosed_cantorSet.mem_iff_infDist_zero ⟨0, zero_mem_cantorSet⟩).symm

private theorem cantor_components_uncountable : ¬ Countable (ZerothHomotopy cantorSet) := by
  intro hc
  let e := cantorSetHomeomorphNatToBool
  have inj : Function.Injective (ZerothHomotopy.mk (X := cantorSet)) := by
    intro a b h
    obtain ⟨p⟩ := Quotient.exact h
    apply e.injective
    funext i
    let g (t : unitInterval) : Bool := e (p t) i
    have hg : Continuous g := (continuous_apply i).comp (e.continuous.comp p.continuous)
    have hpre : IsPreconnected (range g) := isPreconnected_range hg
    have hsub : (range g).Subsingleton := hpre.subsingleton
    have he : g 0 = g 1 := hsub (mem_range_self _) (mem_range_self _)
    simpa [g] using he
  have hc' : Countable cantorSet := inj.countable
  have : Countable (ℕ → Bool) := e.toEquiv.countable_iff.mp hc'
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun i => !(g i i))
  have hdiag : g n n = !(g n n) := congrFun hn n
  cases he : g n n <;> simp [he] at hdiag

private theorem open_components_countable (U : Set ℝ) (hU : IsOpen U) :
    Countable (ZerothHomotopy U) := by
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have : SecondCountableTopology (ZerothHomotopy U) :=
    ZerothHomotopy.isQuotientMap_mk.secondCountableTopology (fun _ _ => isOpen_discrete _)
  exact Set.countable_univ_iff.mp (isLindelof_univ.countable_of_discrete)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447546.main) := by
  intro h
  obtain ⟨U, hU, _, _, ht⟩ := h ℝ ℝ real_local real_local f f_proper 0 univ isOpen_univ (mem_univ _)
  rw [center_fiber] at ht
  exact cantor_components_uncountable
    ((weak_countable ht).mp (open_components_countable _ (hU.preimage f_proper.continuous)))
