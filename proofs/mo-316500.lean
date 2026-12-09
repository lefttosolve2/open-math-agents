import OMAStatements.S_mo_316500

open CategoryTheory Simplicial Set Filter Topology

universe u

namespace OMA.S_mo_316500

lemma finite_faces {S : SSet.{u}} (a : S.N) : (Iic a).Finite := by
  let T := Σ n : Fin (a.dim + 1), ⦋n.val⦌ ⟶ ⦋a.dim⦌
  let g : T → S.S := fun t => SSet.S.mk (dim := t.1.val) ((ConcreteCategory.hom (S.map t.2.op)) a.simplex)
  have hg : (range g).Finite := finite_range g
  apply (hg.preimage (fun x _ y _ h => (SSet.N.ext_iff x y).2 h)).subset
  intro b hb
  obtain ⟨f, hf, he⟩ := SSet.N.le_iff_exists_mono.mp hb
  have := hf
  have hd : b.dim ≤ a.dim := SimplexCategory.len_le_of_mono f
  refine ⟨⟨⟨b.dim, Nat.lt_succ_of_le hd⟩, f⟩, ?_⟩
  exact congrArg (fun z => SSet.S.mk (dim := b.dim) z) he

section
variable {S : SSet.{u}} {X : Type u} [TopologicalSpace X]

lemma cell_nonempty (R : CWRealization S X) (a : S.N) : ∃ x : X, R.carrier x = a := by
  let p : stdSimplex ℝ (Fin (a.dim+1)) :=
    ⟨fun _ => ((a.dim : ℝ) + 1)⁻¹, by
      constructor
      · intro i
        positivity
      · simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_succ, ne_of_gt (show 0 < (a.dim : ℝ) + 1 by positivity)]⟩
  refine ⟨simplexMap R.charts a p, (R.interiors a).mapsTo ?_⟩
  intro i
  change 0 < ((a.dim : ℝ) + 1)⁻¹
  positivity

lemma finite_cofaces [T2Space X] [FirstCountableTopology X] (R : CWRealization S X) (a : S.N) : (Ici a).Finite := by
  classical
  by_contra h
  have hi : (Ici a \ {a}).Infinite := Set.Infinite.sdiff h (finite_singleton a)
  let e := hi.natEmbedding
  let b : ℕ → S.N := fun n => (e n).val
  have hb : Function.Injective b := fun i j hij => e.injective (Subtype.ext hij)
  obtain ⟨x, hx⟩ := cell_nonempty R a
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 x)
  have hp (n : ℕ) : ∃ y ∈ U n, R.carrier y = b n := by
    have hxb : x ∈ closure {y | R.carrier y = b n} := by
      rw [R.denseCell, R.faces]
      change R.carrier x ≤ b n
      rw [hx]
      exact (e n).property.1
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hxb (U n) (hU.mem n)
    exact ⟨y, hy, hy'⟩
  choose p hpU hpb using hp
  have hc : IsClosed (range p) := by
    apply R.weakTopology
    intro c
    have hf : (p '' (b ⁻¹' Iic c)).Finite := ((finite_faces c).preimage hb.injOn).image p
    have heq : (simplexMap R.charts c) ⁻¹' range p =
        (simplexMap R.charts c) ⁻¹' (p '' (b ⁻¹' Iic c)) := by
      ext z
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_, hn⟩
        change b n ≤ c
        rw [← hpb n, hn]
        exact (R.faces c).le (mem_range_self z)
      · rintro ⟨n, _, hn⟩
        exact ⟨n, hn⟩
    rw [heq]
    exact hf.isClosed.preimage (simplexMap R.charts c).continuous
  have hxr : x ∉ range p := by
    rintro ⟨n, hn⟩
    have heq : b n = a := (hpb n).symm.trans ((congrArg R.carrier hn).trans hx)
    exact (e n).property.2 (mem_singleton_iff.mpr heq)
  obtain ⟨n, hn⟩ := hU.mem_iff.mp (hc.isOpen_compl.mem_nhds hxr)
  exact (hn (hpU n)) (mem_range_self n)

lemma open_star (R : CWRealization S X) (a : S.N) : IsOpen {y | a ≤ R.carrier y} := by
  apply isClosed_compl_iff.mp
  apply R.weakTopology
  intro c
  let B : Set S.N := fun b => ¬ a ≤ b
  let J := ↑(Iic c ∩ B)
  have hf : Finite J := ((finite_faces c).subset inter_subset_left).to_subtype
  let F : Set X := ⋃ b : J, range (simplexMap R.charts b.val)
  have heq : (simplexMap R.charts c) ⁻¹' {y | a ≤ R.carrier y}ᶜ =
      (simplexMap R.charts c) ⁻¹' F := by
    ext z
    let y := simplexMap R.charts c z
    change (¬ a ≤ R.carrier y) ↔ y ∈ F
    have hz : R.carrier y ≤ c := (R.faces c).le (mem_range_self z)
    constructor
    · intro hn
      apply mem_iUnion.mpr
      refine ⟨⟨R.carrier y, hz, hn⟩, ?_⟩
      exact (R.faces (R.carrier y)).ge (show R.carrier y ≤ R.carrier y from le_rfl)
    · intro hn
      obtain ⟨b, hb⟩ := mem_iUnion.mp hn
      have hby : R.carrier y ≤ b.val := (R.faces b.val).le hb
      exact fun ha => b.property.2 (ha.trans hby)
  have hF : IsClosed F := by
    apply isClosed_iUnion_of_finite
    intro b
    rw [← R.denseCell]
    exact isClosed_closure
  rw [heq]
  exact hF.preimage (simplexMap R.charts c).continuous

lemma first_of_finite [T2Space X] (R : CWRealization S X) (h : ∀ a : S.N, (Ici a).Finite) : FirstCountableTopology X := by
  classical
  constructor
  intro x
  let I := ↑(Ici (R.carrier x))
  have hI : Finite I := (h (R.carrier x)).to_subtype
  let f := fun i : I => simplexMap R.charts i.val
  let K := fun i : I => f i ⁻¹' ({x} : Set X)
  let d := fun n : ℕ => (1 : ℝ) / (n + 1)
  let V := fun n : I → ℕ => {y | R.carrier x ≤ R.carrier y} \
    ⋃ i : I, f i '' (Metric.thickening (d (n i)) (K i))ᶜ
  have hV (n : I → ℕ) : V n ∈ 𝓝 x := by
    have hc : IsClosed (⋃ i : I, f i '' (Metric.thickening (d (n i)) (K i))ᶜ) := by
      apply isClosed_iUnion_of_finite
      intro i
      exact ((Metric.isOpen_thickening.isClosed_compl).isCompact.image (f i).continuous).isClosed
    apply ((open_star R (R.carrier x)).sdiff hc).mem_nhds
    refine ⟨(show R.carrier x ≤ R.carrier x from le_rfl), ?_⟩
    intro hx
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hx
    have hzK : z ∈ K i := mem_singleton_iff.mpr hzx
    exact hz (Metric.self_subset_thickening (by dsimp [d]; positivity) _ hzK)
  have hb : (𝓝 x).HasBasis (fun _ : I → ℕ => True) V := by
    refine ⟨fun U => ⟨?_, ?_⟩⟩
    · intro hU
      obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
      have hsmall (i : I) : ∃ n : ℕ, Metric.thickening (d n) (K i) ⊆ (f i) ⁻¹' W := by
        have hk : IsCompact (K i) := (isClosed_singleton.preimage (f i).continuous).isCompact
        have hmem : (f i) ⁻¹' W ∈ nhdsSet (K i) :=
          ((hWo.preimage (f i).continuous).mem_nhdsSet).mpr (fun z hz => by
            have hh : f i z = x := mem_singleton_iff.mp hz
            change f i z ∈ W
            rw [hh]
            exact hxW)
        obtain ⟨ε, hε, he⟩ := (Metric.mem_nhdsSet_iff hk).mp hmem
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact ⟨n, (Metric.thickening_mono hn.le _).trans he⟩
      choose n hn using hsmall
      refine ⟨n, trivial, fun y hy => hWU ?_⟩
      let i : I := ⟨R.carrier y, hy.1⟩
      have hyr : y ∈ range (f i) := (R.faces (R.carrier y)).ge (show R.carrier y ≤ R.carrier y from le_rfl)
      obtain ⟨z, hz⟩ := hyr
      rw [← hz]
      apply hn i
      by_contra hbad
      exact hy.2 (mem_iUnion.mpr ⟨i, z, hbad, hz⟩)
    · rintro ⟨n, _, hn⟩
      exact mem_of_superset (hV n) hn
  exact hb.isCountablyGenerated

end
end OMA.S_mo_316500

theorem OMA.solution : type_of% @OMA.S_mo_316500.main := by
  intro G X _ _ R
  constructor
  · intro h a
    let := h
    exact OMA.S_mo_316500.finite_cofaces R a
  · exact OMA.S_mo_316500.first_of_finite R
