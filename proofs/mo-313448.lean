import OMAStatements.S_mo_313448

-- Problem: A generalization of the character group
-- Upstream: formal-conjectures statements/mo-313448.lean:0 (declaration OMA.S_mo_313448.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For the one-point group, evaluation at the point identifies `Chars` with the torsion subgroup
`T ≅ ℚ/ℤ` of the circle, with the subspace topology. Suppose `Chars` were locally compact: some
compact `K` contains an open `U ∋ 0`, and `U = e⁻¹(V)` for an open `V ∋ 0` of the circle. Since
`T` is dense, `V ⊆ closure (V ∩ T) ⊆ closure (e(K)) = e(K) ⊆ T` (`e(K)` is compact, hence closed).
But the preimage of `V` in `ℝ` is a nonempty open set consisting of rational numbers only, so it
would have Lebesgue measure zero, which is impossible.
-/

open Set Topology MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_313448.main := by
  intro hlc
  let T := AddCommGroup.torsion OMA.S_mo_313448.Torus
  let mk : ℝ → OMA.S_mo_313448.Torus := QuotientAddGroup.mk
  have hmk : Continuous mk := continuous_quotient_mk'
  -- rational points are torsion, torsion points come from rationals
  have hratT : ∀ q : ℚ, mk q ∈ T := by
    intro q
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨q.den, q.den_pos, ?_⟩
    show (q.den : ℕ) • (QuotientAddGroup.mk (q : ℝ) : OMA.S_mo_313448.Torus) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨q.num, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul]
    have := Rat.mul_den_eq_num q
    exact_mod_cast this.symm.trans (mul_comm _ _)
  have hTrat : ∀ x : ℝ, mk x ∈ T → x ∈ range ((↑) : ℚ → ℝ) := by
    intro x hx
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx
    obtain ⟨n, hn, hnx⟩ := hx
    have : (QuotientAddGroup.mk (n • x) : OMA.S_mo_313448.Torus) = 0 := by
      rw [QuotientAddGroup.mk_nsmul]; exact hnx
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at this
    obtain ⟨k, hk⟩ := this
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
    refine ⟨(k : ℚ) / n, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
    linarith
  -- the evaluation embedding
  let e : OMA.S_mo_313448.Chars → OMA.S_mo_313448.Torus := fun f => f.1 ()
  have he : IsEmbedding e :=
    (Homeomorph.continuousMapOfUnique (X := Unit) (Y := OMA.S_mo_313448.Torus)).symm.isEmbedding.comp
      IsEmbedding.subtypeVal
  have hrange_sub : range e ⊆ T := by
    rintro _ ⟨f, rfl⟩
    have h := f.2 () ()
    have : f.1 (() + ()) - f.1 () - f.1 () = -(f.1 ()) := by
      rw [show (() + () : Unit) = () from rfl]; abel
    rw [this] at h
    simpa using T.neg_mem h
  have hrange_sup : (T : Set OMA.S_mo_313448.Torus) ⊆ range e := by
    intro x hx
    refine ⟨⟨ContinuousMap.const Unit x, fun a b => ?_⟩, rfl⟩
    simp only [ContinuousMap.const_apply, sub_self, zero_sub]
    exact T.neg_mem hx
  have hdense : Dense (range e) := by
    refine Dense.mono hrange_sup ?_
    -- `T` contains the image of the dense set of rationals
    have hd : DenseRange (fun q : ℚ => mk q) :=
      (QuotientAddGroup.mk_surjective.denseRange.comp Rat.denseRange_cast hmk)
    exact hd.mono (by rintro _ ⟨q, rfl⟩; exact hratT q)
  -- local compactness at a point
  let c0 : OMA.S_mo_313448.Chars :=
    ⟨ContinuousMap.const Unit 0, fun _ _ => by simpa using T.zero_mem⟩
  obtain ⟨K, hK, hKn⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds c0
  obtain ⟨U, hUK, hUo, hU0⟩ := mem_nhds_iff.1 hKn
  obtain ⟨V, hVo, hVU⟩ := he.isInducing.isOpen_iff.1 hUo
  have hKc : IsClosed (e '' K) := (hK.image he.continuous).isClosed
  have hVsub : V ⊆ e '' K := by
    intro v hv
    have h1 := hdense.open_subset_closure_inter hVo hv
    have h2 : V ∩ range e ⊆ e '' K := by
      rintro _ ⟨hyV, c, rfl⟩
      have hc : c ∈ U := by rw [← hVU]; exact hyV
      exact ⟨c, hUK hc, rfl⟩
    exact hKc.closure_subset (closure_mono h2 h1)
  have hVT : V ⊆ T := fun v hv => by
    obtain ⟨c, -, rfl⟩ := hVsub hv
    exact hrange_sub ⟨c, rfl⟩
  have hVne : V.Nonempty := ⟨e c0, by rw [← mem_preimage, hVU]; exact hU0⟩
  -- the preimage in `ℝ` is open, nonempty and consists of rationals
  have hpo : IsOpen (mk ⁻¹' V) := hVo.preimage hmk
  obtain ⟨v, hv⟩ := hVne
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  have hpne : (mk ⁻¹' V).Nonempty := ⟨x, hv⟩
  have hpos := hpo.measure_pos volume hpne
  have hsub : mk ⁻¹' V ⊆ range ((↑) : ℚ → ℝ) := fun y hy => hTrat y (hVT hy)
  have hzero : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
  exact (measure_mono_null hsub hzero ▸ hpos).ne' rfl
