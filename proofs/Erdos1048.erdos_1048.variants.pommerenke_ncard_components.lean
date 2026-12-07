import FormalConjectures.ErdosProblems.«1048»

/-!
# The n components of Pommerenke's polynomial level set

Shortened from @michielkosters's proof (open-math-agents PR #589): branches are
`ζ ^ k * w ^ (1 / n)` on the closed ball, enumerated via `IsPrimitiveRoot.nthRoots_eq`.

Target: Erdos1048.erdos_1048.variants.pommerenke_ncard_components.
-/

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.pommerenke_ncard_components := by
  intro r hr n hn f hf
  have hn0 : n ≠ 0 := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn0⟩
  let B : Set ℂ := Metric.closedBall ((r : ℂ) ^ n) 1
  have hB : B ⊆ Complex.slitPlane := fun w hw => Or.inl (by
    have h := (Complex.re_le_norm _).trans
      ((Complex.dist_eq _ _).symm.trans_le (Metric.mem_closedBall'.1 hw))
    simp [← Complex.ofReal_pow] at h
    linarith [one_lt_pow₀ hr hn0])
  let g : Fin n → ℂ → ℂ := fun k w => ζ ^ (k : ℕ) * w ^ (n⁻¹ : ℂ)
  have hg_pow : ∀ k w, g k w ^ n = w := fun k w => by
    simp only [g, mul_pow, pow_right_comm _ _ n, hζ.pow_eq_one, one_pow, one_mul,
      Complex.cpow_nat_inv_pow _ hn0]
  let C : Fin n → Set ℂ := fun k => g k '' B
  have hg_cont : ∀ k, ContinuousOn (g k) B :=
    fun k => continuousOn_const.mul (continuousOn_id.cpow_const hB)
  have hC_conn : ∀ k, IsConnected (C k) :=
    fun k => (Metric.isConnected_closedBall zero_le_one).image _ (hg_cont k)
  have hC_closed : ∀ k, IsClosed (C k) :=
    fun k => ((isCompact_closedBall _ 1).image_of_continuousOn (hg_cont k)).isClosed
  have hC_disj : ∀ j k : Fin n, j ≠ k → Disjoint (C j) (C k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨v, -, hv⟩
    obtain rfl : v = w := by rw [← hg_pow k v, hv, hg_pow]
    exact hjk (Fin.ext (hζ.pow_inj j.2 k.2 (mul_right_cancel₀
      (Complex.cpow_ne_zero_iff.2 (.inl (Complex.slitPlane_ne_zero (hB hw)))) hv.symm)))
  have h_union : Erdos1043.levelSet f = ⋃ k, C k := by
    ext z
    rw [Set.mem_iUnion, show z ∈ Erdos1043.levelSet f ↔ z ^ n ∈ B by
      simp [hf, Erdos1043.levelSet, B, Complex.dist_eq]]
    constructor
    · intro hz
      have := (Polynomial.mem_nthRoots (x := z) (n.pos_of_ne_zero hn0)).2 rfl
      rw [hζ.nthRoots_eq (Complex.cpow_nat_inv_pow _ hn0), Multiset.mem_map] at this
      obtain ⟨i, hi, h⟩ := this
      exact ⟨⟨i, Multiset.mem_range.1 hi⟩, _, hz, h⟩
    · rintro ⟨k, w, hw, rfl⟩
      rwa [hg_pow]
  rw [h_union]
  have h_comp : ∀ k, ∀ z ∈ C k, connectedComponentIn (⋃ k, C k) z = C k := by
    intro k z hz
    let V := ⋃ (j) (_ : j ≠ k), C j
    have h_sub : connectedComponentIn (⋃ k, C k) z ⊆ C k ∪ V :=
      (connectedComponentIn_subset _ _).trans (iSup_split_single C k).le
    refine Set.Subset.antisymm (fun x hx => by_contra fun hxk => ?_)
      ((hC_conn k).isPreconnected.subset_connectedComponentIn hz (Set.subset_iUnion C k))
    obtain ⟨y, -, hyC, hyV⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      (C k) V (hC_closed k)
      (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hC_closed j) h_sub
      ⟨z, mem_connectedComponentIn (Set.mem_iUnion_of_mem k hz), hz⟩
      ⟨x, hx, (h_sub hx).resolve_left hxk⟩
    exact (Set.disjoint_iUnion₂_right.2 fun j hj => hC_disj k j hj.symm).notMem_of_mem_left hyC hyV
  have h_set_eq : {K | ∃ z ∈ ⋃ k, C k, K = connectedComponentIn (⋃ k, C k) z} = Set.range C := by
    ext K
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hz⟩ := Set.mem_iUnion.1 hz
      exact ⟨k, (h_comp k z hz).symm⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨z, hz⟩ := (hC_conn k).nonempty
      exact ⟨z, Set.mem_iUnion_of_mem k hz, (h_comp k z hz).symm⟩
  rw [h_set_eq, Set.ncard_range_of_injective fun j k h => by_contra fun hne =>
    (hC_conn k).nonempty.ne_empty (by simpa [h] using hC_disj j k hne), Nat.card_fin]
