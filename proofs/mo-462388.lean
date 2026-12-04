import OMAStatements.S_mo_462388

namespace OMA.P_mo_462388

open OMA.S_mo_462388 TopologicalSpace Filter Topology

theorem solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : TopologicalSpace (ZMod p) := ⊥
  let _ : DiscreteTopology (ZMod p) := ⟨rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- MetrizableSpace (ℕ → ZMod p): countable product of metrizable (discrete) spaces!
    infer_instance
  · -- CompactSpace ((ℕ → Bool) → ZMod p): Tychonoff!
    infer_instance
  · -- TotallyDisconnectedSpace ((ℕ → Bool) → ZMod p)
    infer_instance
  · -- SeparableSpace ((ℕ → Bool) → ZMod p): functions depending on finitely many coordinates!
    classical
    let I := Σ N : ℕ, (Fin N → Bool) → ZMod p
    let u : I → ((ℕ → Bool) → ZMod p) := fun ⟨N, g⟩ α => g (fun i : Fin N => α i)
    have hI_count : Countable I := inferInstance
    refine SeparableSpace.of_denseRange u ?_
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro h
    rw [mem_closure_iff_nhds]
    intro W hW
    rw [nhds_pi, Filter.mem_pi'] at hW
    obtain ⟨F, t, ht, hsub⟩ := hW
    -- Pick N large enough that α ↦ (fun i : Fin N => α i) is injective on F!
    let diffIdx : (ℕ → Bool) × (ℕ → Bool) → ℕ := fun p =>
      if hne : p.1 ≠ p.2 then Nat.find (Function.ne_iff.mp hne) + 1 else 0
    let N : ℕ := (F ×ˢ F).sup diffIdx
    let res : (ℕ → Bool) → (Fin N → Bool) := fun α i => α i.1
    have hres_inj : ∀ α ∈ F, ∀ β ∈ F, res α = res β → α = β := by
      intro α hα β hβ heq
      by_contra hne
      let k := Nat.find (Function.ne_iff.mp hne)
      have hk_ne : α k ≠ β k := Nat.find_spec (Function.ne_iff.mp hne)
      have hk_lt : k < N := by
        have hle : diffIdx (α, β) ≤ N := Finset.le_sup (Finset.mem_product.mpr ⟨hα, hβ⟩)
        simp only [diffIdx, dif_pos hne] at hle
        omega
      have hsame : α k = β k := congrFun heq ⟨k, hk_lt⟩
      exact hk_ne hsame
    let g : (Fin N → Bool) → ZMod p := fun x =>
      if hx : ∃ α ∈ F, res α = x then h hx.choose else 0
    refine ⟨u ⟨N, g⟩, hsub fun α hα => ?_, ⟨N, g⟩, rfl⟩
    have hex : ∃ β ∈ F, res β = res α := ⟨α, hα, rfl⟩
    have hval : u ⟨N, g⟩ α = h α := by
      change g (res α) = h α
      simp only [g, dif_pos hex]
      have hchoose : hex.choose = α := hres_inj hex.choose hex.choose_spec.1 α hα hex.choose_spec.2
      rw [hchoose]
    rw [hval]
    exact mem_of_mem_nhds (ht α)
  · -- ¬ MetrizableSpace ((ℕ → Bool) → ZMod p): not first-countable at 0!
    intro hmet
    have hfc : FirstCountableTopology ((ℕ → Bool) → ZMod p) := inferInstance
    obtain ⟨U, hU_basis⟩ := Filter.exists_antitone_basis (𝓝 (0 : (ℕ → Bool) → ZMod p))
    -- For each n : ℕ, since U n ∈ 𝓝 0, there is a finite set F n : Finset (ℕ → Bool)
    -- such that {f | ∀ α ∈ F n, f α = 0} ⊆ U n!
    have hexF : ∀ n : ℕ, ∃ F : Finset (ℕ → Bool),
        {f : (ℕ → Bool) → ZMod p | ∀ α ∈ F, f α = 0} ⊆ U n := by
      intro n
      have hmem : U n ∈ 𝓝 (0 : (ℕ → Bool) → ZMod p) := hU_basis.mem n
      rw [nhds_pi, Filter.mem_pi'] at hmem
      obtain ⟨F, t, ht, hsub⟩ := hmem
      refine ⟨F, fun f hf => hsub fun α hα => ?_⟩
      have hf0 : f α = 0 := hf α hα
      rw [hf0]
      exact mem_of_mem_nhds (ht α)
    choose F hF using hexF
    -- The union ⋃ n, (F n : Set (ℕ → Bool)) is countable, while (ℕ → Bool) is uncountable!
    have hcount : (⋃ n : ℕ, (F n : Set (ℕ → Bool))).Countable :=
      Set.countable_iUnion fun n => (F n).countable_toSet
    have hex_out : ∃ α₀ : ℕ → Bool, α₀ ∉ ⋃ n : ℕ, (F n : Set (ℕ → Bool)) := by
      by_contra hall
      push Not at hall
      have huniv : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ n : ℕ, (F n : Set (ℕ → Bool)) :=
        fun α _ => hall α
      have hsub_c : Countable (Set.univ : Set (ℕ → Bool)) := (hcount.mono huniv).to_subtype
      have huc : Countable (ℕ → Bool) := @Countable.of_equiv _ _ hsub_c (Equiv.Set.univ (ℕ → Bool))
      have hcard := Cardinal.mk_le_aleph0 (α := ℕ → Bool)
      have hcard2 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
        rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_denumerable]
        simp only [Cardinal.lift_id]
        exact Cardinal.two_power_aleph0
      rw [hcard2] at hcard
      exact not_lt_of_ge hcard Cardinal.aleph0_lt_continuum
    obtain ⟨α₀, hα₀⟩ := hex_out
    have hnbhd : {f : (ℕ → Bool) → ZMod p | f α₀ = 0} ∈ 𝓝 (0 : (ℕ → Bool) → ZMod p) := by
      have hopen : IsOpen ((fun f : (ℕ → Bool) → ZMod p => f α₀) ⁻¹' ({0} : Set (ZMod p))) :=
        (isOpen_discrete ({0} : Set (ZMod p))).preimage (continuous_apply α₀)
      exact hopen.mem_nhds rfl
    obtain ⟨n, hn⟩ := hU_basis.mem_iff.mp hnbhd
    -- Define g : (ℕ → Bool) → ZMod p equal to 1 at α₀ and 0 elsewhere!
    classical
    let g : (ℕ → Bool) → ZMod p := fun α => if α = α₀ then 1 else 0
    have hg_F : ∀ α ∈ F n, g α = 0 := by
      intro α hα
      have hne : α ≠ α₀ := fun heq => hα₀ (Set.mem_iUnion.mpr ⟨n, heq ▸ hα⟩)
      simp [g, hne]
    have hg0 : g α₀ = 0 := hn (hF n hg_F)
    simp only [g, ↓reduceIte] at hg0
    exact one_ne_zero hg0

end OMA.P_mo_462388

theorem OMA.solution : type_of% @OMA.S_mo_462388.main :=
  OMA.P_mo_462388.solution
