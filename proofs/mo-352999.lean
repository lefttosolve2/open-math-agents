import OMAStatements.S_mo_352999
open OMA.S_mo_352999
open scoped Manifold ContDiff Topology

private lemma allIntSolutions (f : ℤ → ℤ) : IsSolution intExp f := by
  exact ⟨contMDiff_of_discreteTopology, rfl⟩

private lemma intSolutionsNoChart (n : ℕ) :
    ¬ Nonempty (ChartedSpace (Fin n → ℝ) (Solutions intExp)) := by
  classical
  rintro ⟨charts⟩
  letI : ChartedSpace (Fin n → ℝ) (Solutions intExp) := charts
  letI : LocallyCompactSpace (Solutions intExp) :=
    ChartedSpace.locallyCompactSpace (Fin n → ℝ) (Solutions intExp)
  let lift : (ℤ → ℤ) → Solutions intExp := fun f => ⟨f, allIntSolutions f⟩
  have hlift : Continuous lift := continuous_id.subtype_mk allIntSolutions
  let z : ℤ → ℤ := fun _ => 0
  obtain ⟨K, hK, hzK⟩ := exists_compact_mem_nhds (lift z)
  have hz : lift ⁻¹' K ∈ 𝓝 z := hlift.continuousAt.preimage_mem_nhds hzK
  rw [nhds_pi] at hz
  obtain ⟨I, hI, U, hU, hsub⟩ := Filter.mem_pi.mp hz
  obtain ⟨i, hi⟩ := hI.exists_notMem
  have hc : Continuous (fun f : Solutions intExp => f.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hf := isCompact_iff_finite.mp (hK.image hc)
  have hall : (fun f : Solutions intExp => f.val i) '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro m
    let f : ℤ → ℤ := fun j => if j = i then m else z j
    have hmem : f ∈ I.pi U := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa [f, hji] using mem_of_mem_nhds (hU j)
    exact ⟨lift f, hsub hmem, by simp [lift, f]⟩
  rw [hall] at hf
  exact Set.infinite_univ.not_finite hf

private lemma constantSolution {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (exponential : TangentBundle 𝓘(ℝ, E) M → M)
    (h : ∀ x : M, exponential ⟨x, 0⟩ = x) (c : M) :
    IsSolution exponential (fun _ => c) := by
  refine ⟨contMDiff_const, ?_⟩
  funext v
  change c = exponential ⟨c, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun _ : M => c) v.1) v.2⟩
  rw [mfderiv_const, zero_apply, h]

private lemma affineSolution (p : ℝ × ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => p.1 * x + p.2) ∧
      ∀ x v : ℝ, p.1 * (x + v) + p.2 =
        p.1 * x + p.2 + deriv (fun t : ℝ => p.1 * t + p.2) x * v := by
  constructor
  · fun_prop
  · intro x v
    have hd : HasDerivAt (fun t : ℝ => p.1 * t + p.2) p.1 x := by
      simpa [id] using (((hasDerivAt_id x).const_mul p.1).add_const p.2)
    rw [hd.deriv]
    ring

private def mo352999AffineHomeomorph : (ℝ × ℝ) ≃ₜ RealSolutions where
  toEquiv :=
    { toFun := fun p => ⟨fun x => p.1 * x + p.2, affineSolution p⟩
      invFun := fun f => (f.val 1 - f.val 0, f.val 0)
      left_inv := by
        intro p
        simp
      right_inv := by
        intro f
        apply Subtype.ext
        funext x
        change (f.val 1 - f.val 0) * x + f.val 0 = f.val x
        have h₁ := f.property.2 0 1
        have hx := f.property.2 0 x
        simp only [zero_add, mul_one] at h₁
        simp only [zero_add] at hx
        rw [h₁, hx]
        ring }
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun x => (continuous_fst.mul continuous_const).add continuous_snd
  continuous_invFun := by
    have h (x : ℝ) : Continuous (fun f : RealSolutions => f.val x) :=
      (continuous_apply x).comp continuous_subtype_val
    exact ((h 1).sub (h 0)).prodMk (h 0)

theorem OMA.solution : type_of% @OMA.S_mo_352999.main := by
  refine ⟨⟨?_, allIntSolutions, intSolutionsNoChart⟩, ?_, ⟨mo352999AffineHomeomorph, ?_⟩⟩
  · letI : IsManifold 𝓘(ℝ, ZeroModel) ∞ ℤ := IsManifold.of_discreteTopology ∞
    letI : ContMDiffAdd 𝓘(ℝ, ZeroModel) ∞ ℤ := ⟨contMDiff_of_discreteTopology⟩
    exact ⟨contMDiff_of_discreteTopology⟩
  · intro E M _ _ _ _ _ exponential hexp hg
    obtain ⟨a, b, hab⟩ := exists_pair_ne M
    obtain ⟨g, h, _⟩ := hg ⟨fun _ => a, constantSolution exponential hexp a⟩
    have ha : g.val a = a := congrFun h a
    have hb : g.val a = b := congrFun h b
    exact hab (ha.symm.trans hb)
  · intro p x
    rfl
