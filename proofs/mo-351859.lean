import OMAStatements.S_mo_351859

namespace FlowExtensionAux

open OMA.S_mo_351859 Filter Set Function
open scoped NNReal Topology

variable {X : Type*} [MetricSpace X]
  (φ : Flow ℝ≥0 X) (b : X → ℝ → X)

lemma inverse_eval (hb : ∀ x, OrbitThrough φ x (b x)) (s : ℝ≥0) (x : X) : φ s (b x (-(s : ℝ))) = x := by
  have he := (hb x).2.2 (-(s : ℝ)) s
  rw [neg_add_cancel, (hb x).2.1] at he
  exact he.symm

lemma continuous_backward [LocallyCompactSpace X] (hb : ∀ x, OrbitThrough φ x (b x))
    (hinj : ∀ s : ℝ≥0, Injective (φ s)) :
    Continuous (fun p : ℝ≥0 × X => b p.2 (-(p.1 : ℝ))) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  let R : ℝ≥0 := t + 1
  have htR : t < R := by simp [R]
  let I : Set ℝ≥0 := Iic R
  have hI : IsCompact I := by
    have he : I = Icc 0 R := by ext s; simp [I]
    rw [he]
    exact isCompact_Icc
  have hI0 : (0 : ℝ≥0) ∈ I := by
    change 0 ≤ R
    exact zero_le
  let bx : ℝ≥0 → X := fun s => b x (-(s : ℝ))
  have cbx : Continuous bx := (hb x).1.comp NNReal.continuous_coe.neg
  obtain ⟨K, hK, hpath, _⟩ := exists_compact_between (hI.image cbx) isOpen_univ (subset_univ _)
  have hxK : x ∈ interior K := by
    have h := hpath (mem_image_of_mem bx hI0)
    simpa [bx, (hb x).2.1] using h
  have hKf : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier
    (by rw [frontier, hK.isClosed.closure_eq]; exact sdiff_subset)
  let bad : Set X := (uncurry φ) '' (I ×ˢ frontier K)
  have hbad : IsClosed bad := ((hI.prod hKf).image φ.cont').isClosed
  have hx_bad : x ∉ bad := by
    rintro ⟨⟨s,z⟩, ⟨hs,hz⟩, he⟩
    change φ s z = x at he
    have hz' := hinj s (he.trans (inverse_eval φ b hb s x).symm)
    have hmem := hpath (mem_image_of_mem bx hs)
    exact hz.2 (hz' ▸ hmem)
  have hyK {y : X} (hy : y ∈ interior K) (hbad_y : y ∉ bad)
      {s : ℝ≥0} (hs : s ∈ I) : b y (-(s : ℝ)) ∈ K := by
    let byy : ℝ≥0 → X := fun u => b y (-(u : ℝ))
    have hbyy : Continuous byy := (hb y).1.comp NNReal.continuous_coe.neg
    have hcon : IsPreconnected (byy '' I) := isPreconnected_Iic.image byy hbyy.continuousOn
    have hmeets : ((byy '' I) ∩ interior K).Nonempty := by
      refine ⟨y, ?_, hy⟩
      exact ⟨0, hI0, by simp [byy, (hb y).2.1]⟩
    have hin : byy '' I ⊆ interior K := by
      refine hcon.subset_of_closure_inter_subset isOpen_interior hmeets ?_
      rintro z ⟨hzclose, ⟨u, hu, rfl⟩⟩
      by_contra hnot
      have hzfront : byy u ∈ frontier K := ⟨closure_mono interior_subset hzclose, hnot⟩
      exact hbad_y ⟨(u, byy u), ⟨hu, hzfront⟩, inverse_eval φ b hb u y⟩
    exact interior_subset (hin (mem_image_of_mem byy hs))
  rw [continuousAt_def]
  intro V hV
  obtain ⟨U, hUV, hU, htU⟩ := mem_nhds_iff.mp hV
  let F : ℝ≥0 × X → ℝ≥0 × X := fun p => (p.1, φ p.1 p.2)
  have hF : Continuous F := continuous_fst.prodMk φ.cont'
  have hcompact : IsCompact (K \ U) := hK.diff hU
  let misses : Set (ℝ≥0 × X) := F '' (I ×ˢ (K \ U))
  have hmisses : IsClosed misses := ((hI.prod hcompact).image hF).isClosed
  have hnot : (t, x) ∉ misses := by
    rintro ⟨⟨s, z⟩, ⟨_, hz⟩, he⟩
    change (s, φ s z) = (t, x) at he
    obtain rfl := congrArg Prod.fst he
    have hz' : z = b x (-(s : ℝ)) :=
      hinj s ((congrArg Prod.snd he).trans (inverse_eval φ b hb s x).symm)
    exact hz.2 (hz' ▸ htU)
  have ev₁ : ∀ᶠ p : ℝ≥0 × X in 𝓝 (t, x), p.1 ∈ I :=
    continuous_fst.continuousAt (Iic_mem_nhds htR)
  have ev₂ : ∀ᶠ p : ℝ≥0 × X in 𝓝 (t, x), p.2 ∈ interior K :=
    continuous_snd.continuousAt (isOpen_interior.mem_nhds hxK)
  have ev₃ : ∀ᶠ p : ℝ≥0 × X in 𝓝 (t, x), p.2 ∉ bad :=
    continuous_snd.continuousAt (x := (t,x))
      (hbad.isOpen_compl.mem_nhds (show x ∈ badᶜ from hx_bad))
  have ev₄ : ∀ᶠ p : ℝ≥0 × X in 𝓝 (t, x), p ∉ misses :=
    hmisses.isOpen_compl.mem_nhds hnot
  filter_upwards [ev₁, ev₂, ev₃, ev₄] with p hpi hpk hpb hpm
  apply hUV
  change b p.2 (-(p.1 : ℝ)) ∈ U
  by_contra hpu
  have hpK := hyK hpk hpb hpi
  exact hpm ⟨(p.1, b p.2 (-(p.1 : ℝ))), ⟨hpi, hpK, hpu⟩, by
    change (p.1, φ p.1 (b p.2 (-(p.1 : ℝ)))) = p
    rw [inverse_eval φ b hb]⟩

end FlowExtensionAux

open OMA.S_mo_351859 FlowExtensionAux Function
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_351859.main := by
  intro X _ _ φ h
  choose b hb hu using h
  have shift (x : X) (r : ℝ) : b (b x r) = fun s => b x (s + r) := by
    symm
    apply hu
    refine ⟨(hb x).1.comp (continuous_id.add continuous_const), by simp, ?_⟩
    intro s t
    simpa only [add_right_comm s (t : ℝ) r] using (hb x).2.2 (s + r) t
  have forward (s : ℝ≥0) (x : X) : b x (s : ℝ) = φ s x := by
    simpa only [zero_add, (hb x).2.1] using (hb x).2.2 0 s
  have injective (s : ℝ≥0) : Injective (φ s) := by
    intro x y hxy
    have inv (z : X) : b (φ s z) (-(s : ℝ)) = z := by
      rw [← forward, shift]
      simp [(hb z).2.1]
    rw [← inv x, ← inv y, hxy]
  have negCont := continuous_backward φ b hb injective
  have hcont : Continuous (fun p : ℝ × X => b p.2 p.1) := by
    let f : ℝ × X → X := fun p => φ p.1.toNNReal p.2
    let g : ℝ × X → X := fun p => b p.2 (-(((-p.1).toNNReal : ℝ≥0) : ℝ))
    have hf : Continuous f := φ.continuous (continuous_real_toNNReal.comp continuous_fst) continuous_snd
    have hg : Continuous g :=
      negCont.comp ((continuous_real_toNNReal.comp continuous_fst.neg).prodMk continuous_snd)
    have hp := hf.if_le hg
      (show Continuous (fun _ : ℝ × X => (0 : ℝ)) from continuous_const)
      continuous_fst (fun p hp => by simp [f, g, ← hp, (hb p.2).2.1])
    convert hp using 1
    funext p
    by_cases h₀ : 0 ≤ p.1
    · simp only [if_pos h₀, f]
      rw [← forward, Real.coe_toNNReal _ h₀]
    · simp only [if_neg h₀, g]
      rw [Real.coe_toNNReal _ (by linarith), neg_neg]
  refine ⟨{
    toFun := fun t x => b x t
    cont' := hcont
    map_add' := ?_
    map_zero' := fun x => (hb x).2.1
  }, forward⟩
  intro s t x
  change b x (s + t) = b (b x t) s
  rw [shift]
