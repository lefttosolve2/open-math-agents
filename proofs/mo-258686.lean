import OMAStatements.S_mo_258686

open Filter OMA.S_mo_258686
open scoped Topology

private lemma no_torsion {G : Type*} [AddGroup G] [TopologicalSpace G] {U : Set G}
    (hU : IsDivisibleNeighborhood U) {x : G} (hx : x ∈ U) {n : ℕ}
    (hn : 0 < n) (h : n • x = 0) : x = 0 := by
  obtain ⟨y, _, hy⟩ := hU.2.2 0 hU.2.1 n hn
  exact (hy x ⟨hx, h⟩).trans (hy 0 ⟨hU.2.1, nsmul_zero _⟩).symm

private lemma bounded_exponent {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {n : ℕ} (hn : 0 < n) (hnG : ∀ x : G, n • x = 0) :
    (∃ U : Set G, IsDivisibleNeighborhood U) ↔ DiscreteTopology G := by
  constructor
  · rintro ⟨U, hU⟩
    apply discreteTopology_iff_isOpen_singleton_zero.mpr
    convert hU.1 using 1
    exact Set.Subset.antisymm (by simpa using hU.2.1) (fun x hx => no_torsion hU hx hn (hnG x))
  · intro h
    refine ⟨{0}, isOpen_discrete _, Set.mem_singleton 0, ?_⟩
    intro x hx k hk
    have hx' : x = 0 := hx
    subst x
    exact ⟨0, ⟨Set.mem_singleton 0, nsmul_zero _⟩, fun _ h => h.1⟩

private lemma product_nondiscrete : ¬ DiscreteTopology (ℕ → ZMod 2) := by
  intro hd
  let u (n : ℕ) (i : ℕ) : ZMod 2 := if n = i then 1 else 0
  have hu : Tendsto u atTop (𝓝 (0 : ℕ → ZMod 2)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [u, ne_of_gt hn]
  have he : ∀ᶠ n in atTop, u n ∈ ({0} : Set (ℕ → ZMod 2)) :=
    hu.eventually ((isOpen_discrete _).mem_nhds (Set.mem_singleton 0))
  obtain ⟨n, hn⟩ := he.exists
  have hz := congrFun (show u n = 0 from hn) n
  simp [u] at hz

theorem OMA.solution : type_of% @OMA.S_mo_258686.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ U hU x hx n hn h
    exact no_torsion hU hx hn h
  · intro G _ _ _ H hH hbij
    refine ⟨hH, H.zero_mem, ?_⟩
    intro x hx n hn
    obtain ⟨y, hy⟩ := (hbij n hn).2 ⟨x, hx⟩
    refine ⟨y, ⟨y.property, congrArg Subtype.val hy⟩, ?_⟩
    rintro z ⟨hz, hzx⟩
    apply congrArg Subtype.val ((hbij n hn).1 (show n • (⟨z, hz⟩ : H) = n • y from ?_))
    exact (Subtype.ext hzx).trans hy.symm
  · intro G _ _ _ n hn hG
    exact bounded_exponent hn hG
  · refine ⟨ℕ → ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, product_nondiscrete, ?_⟩
    apply mt (bounded_exponent (n := 2) (by decide) ?_).mp product_nondiscrete
    intro x
    funext i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
