import OMAStatements.S_mo_419317

-- Credit: @Oceanswave

/-!
Proof of `mo-419317`: Given complexes `K, L` in an abelian category with every
`K.homology i` injective and every `L.homology i` projective, and degreewise
isomorphisms `e i : K.homology i ≅ L.homology i`, we extend each projection
`K.homologyπ i : K.cycles i ⟶ K.homology i` along `K.iCycles i` to `r i : K.X i ⟶ K.homology i`,
split each `L.homologyπ i : L.cycles i ⟶ L.homology i` by `s i : L.homology i ⟶ L.cycles i`,
and define `f.f i = r i ≫ (e i).hom ≫ s i ≫ L.iCycles i`. Both compositions with differentials
vanish, and `f` induces `(e i).hom` on homology in every degree, hence is a quasi-isomorphism.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem OMA.solution : type_of% @OMA.S_mo_419317.main := by
  intro C _ _ ι c K L hK hL e
  let r : ∀ i, K.X i ⟶ K.homology i := fun i =>
    have : Injective (K.homology i) := hK i
    Injective.factorThru (K.homologyπ i) (K.iCycles i)
  have hr : ∀ i, K.iCycles i ≫ r i = K.homologyπ i := fun i => by
    have : Injective (K.homology i) := hK i
    exact Injective.comp_factorThru (K.homologyπ i) (K.iCycles i)
  let s : ∀ i, L.homology i ⟶ L.cycles i := fun i =>
    have : Projective (L.homology i) := hL i
    Projective.factorThru (𝟙 (L.homology i)) (L.homologyπ i)
  have hs : ∀ i, s i ≫ L.homologyπ i = 𝟙 (L.homology i) := fun i => by
    have : Projective (L.homology i) := hL i
    exact Projective.factorThru_comp (𝟙 (L.homology i)) (L.homologyπ i)
  let f : K ⟶ L :=
    { f := fun i => r i ≫ (e i).hom ≫ s i ≫ L.iCycles i
      comm' := fun i j _ => by
        have hlhs : (r i ≫ (e i).hom ≫ s i ≫ L.iCycles i) ≫ L.d i j = 0 := by
          simp only [Category.assoc, L.iCycles_d, comp_zero]
        have hrhs : K.d i j ≫ (r j ≫ (e j).hom ≫ s j ≫ L.iCycles j) = 0 := by
          calc K.d i j ≫ (r j ≫ (e j).hom ≫ s j ≫ L.iCycles j)
            _ = (K.toCycles i j ≫ K.iCycles j) ≫ r j ≫ (e j).hom ≫ s j ≫ L.iCycles j := by
              rw [K.toCycles_i]
            _ = K.toCycles i j ≫ (K.iCycles j ≫ r j) ≫ (e j).hom ≫ s j ≫ L.iCycles j := by
              simp only [Category.assoc]
            _ = (K.toCycles i j ≫ K.homologyπ j) ≫ (e j).hom ≫ s j ≫ L.iCycles j := by
              rw [hr j, ← Category.assoc]
            _ = 0 := by
              rw [K.toCycles_comp_homologyπ, zero_comp]
        exact hlhs.trans hrhs.symm }
  have hcy : ∀ i, cyclesMap f i = K.homologyπ i ≫ (e i).hom ≫ s i := fun i => by
    rw [← cancel_mono (L.iCycles i)]
    calc cyclesMap f i ≫ L.iCycles i
      _ = K.iCycles i ≫ f.f i := by rw [cyclesMap_i]
      _ = (K.iCycles i ≫ r i) ≫ (e i).hom ≫ s i ≫ L.iCycles i := by
        change K.iCycles i ≫ r i ≫ (e i).hom ≫ s i ≫ L.iCycles i = _
        simp only [Category.assoc]
      _ = (K.homologyπ i ≫ (e i).hom ≫ s i) ≫ L.iCycles i := by
        rw [hr i]
        simp only [Category.assoc]
  have hhom : ∀ i, homologyMap f i = (e i).hom := fun i => by
    rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, hcy i]
    calc (K.homologyπ i ≫ (e i).hom ≫ s i) ≫ L.homologyπ i
      _ = K.homologyπ i ≫ (e i).hom ≫ (s i ≫ L.homologyπ i) := by
        simp only [Category.assoc]
      _ = K.homologyπ i ≫ (e i).hom := by
        rw [hs i, Category.comp_id]
  refine ⟨f, ?_, hhom⟩
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, hhom i]
  infer_instance
