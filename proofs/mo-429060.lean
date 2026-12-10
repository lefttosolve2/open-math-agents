import OMAStatements.S_mo_429060
import Mathlib

open OMA.S_mo_429060

private lemma continuous_comp_explicit {X Y Z : Type*}
    (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (tZ : TopologicalSpace Z)
    {f : X → Y} {g : Y → Z}
    (hg : @Continuous Y Z tY tZ g) (hf : @Continuous X Y tX tY f) :
    @Continuous X Z tX tZ (g ∘ f) := by
  let : TopologicalSpace X := tX
  let : TopologicalSpace Y := tY
  let : TopologicalSpace Z := tZ
  exact hg.comp hf

private lemma continuous_subtype_val_explicit {X : Type*} (t : TopologicalSpace X)
    (A : Set X) :
    @Continuous A X (TopologicalSpace.induced Subtype.val t) t Subtype.val := by
  let : TopologicalSpace X := t
  exact continuous_subtype_val

private lemma isClosed_subtype_image {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClosed A) {S : Set A} (hS : IsClosed S) :
    IsClosed (Subtype.val '' S) := by
  rcases isClosed_induced_iff.mp hS with ⟨D, hD, hSD⟩
  have himage : Subtype.val '' S = A ∩ D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      have hy' : y ∈ Subtype.val ⁻¹' D := by
        rw [hSD]
        exact hy
      exact hy'
    · rintro ⟨hxA, hxD⟩
      let y : A := ⟨x, hxA⟩
      refine ⟨y, ?_, rfl⟩
      have hy' : y ∈ Subtype.val ⁻¹' D := hxD
      rwa [hSD] at hy'
  rw [himage]
  exact hA.inter hD

private lemma continuous_of_finite_closed_cover
    {X Y ι : Type*} [Finite ι]
    (tX : TopologicalSpace X) (tY : TopologicalSpace Y)
    (f : X → Y) (A : ι → Set X)
    (hA : ∀ i, @IsClosed X tX (A i))
    (hcover : (⋃ i, A i) = Set.univ)
    (hf : ∀ i, @Continuous (A i) Y
      (TopologicalSpace.induced Subtype.val tX) tY (fun x => f x.1)) :
    @Continuous X Y tX tY f := by
  let : TopologicalSpace X := tX
  let : TopologicalSpace Y := tY
  rw [continuous_iff_isClosed]
  intro C hC
  have hclosed (i : ι) :
      IsClosed (Subtype.val '' (Subtype.val ⁻¹' (f ⁻¹' C) : Set (A i))) := by
    apply isClosed_subtype_image (hA i)
    exact hC.preimage (hf i)
  have hEq : f ⁻¹' C =
      ⋃ i, Subtype.val '' (Subtype.val ⁻¹' (f ⁻¹' C) : Set (A i)) := by
    ext x
    constructor
    · intro hx
      have hxuniv : x ∈ (⋃ i, A i) := by
        rw [hcover]
        trivial
      rcases Set.mem_iUnion.mp hxuniv with ⟨i, hxi⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      refine ⟨⟨x, hxi⟩, ?_, rfl⟩
      exact hx
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, y, hy, rfl⟩
      exact hy
  rw [hEq]
  exact isClosed_iUnion_of_finite hclosed

theorem OMA.solution : type_of% @OMA.S_mo_429060.main := by
  intro V K
  have h_dual_primal : dual K ≤ primal K := by
    unfold dual
    refine iSup_le fun t => ?_
    exact continuous_iff_coinduced_le.mp
      (continuous_subtype_val_explicit (primal K) (block t))
  have h_primal_dual : primal K ≤ dual K := by
    unfold primal
    refine iSup_le fun s => ?_
    apply continuous_iff_coinduced_le.mp
    have hmain : @Continuous (simplex s) (Point K)
        (simplexTopology s) (dual K) Subtype.val := by
      classical
      let : TopologicalSpace (simplex s) := simplexTopology s
      have hsp : @Continuous (simplex s) (Point K)
          (simplexTopology s) (primal K) Subtype.val := by
        apply continuous_iff_coinduced_le.mpr
        exact le_iSup (fun r : Face K =>
          TopologicalSpace.coinduced (Subtype.val : simplex r → Point K)
            (simplexTopology r)) s
      let ι := {t : Face K // t.val ⊆ s.val}
      let g : ι → {t : Finset V // t ∈ s.val.powerset} := fun t =>
        ⟨t.1.1, Finset.mem_powerset.mpr t.2⟩
      have hg : Function.Injective g := by
        intro a b hab
        have h : a.1.1 = b.1.1 := congrArg (fun z => z.1) hab
        exact Subtype.ext (Subtype.ext h)
      let : Finite ι := Finite.of_injective g hg
      let A : ι → Set (simplex s) := fun t => {x | x.1 ∈ block t.1}
      have hcoord (w : V) : Continuous (fun x : simplex s => x.1.1 w) := by
        have hF : Continuous (fun x : simplex s => x.1.1) := by
          exact continuous_induced_dom
        exact (continuous_apply w).comp hF
      have hAclosed : ∀ t, IsClosed (A t) := by
        intro t
        have hset : A t = ⋂ v ∈ t.1.1, ⋂ w : V,
            {x : simplex s | x.1.1 w ≤ x.1.1 v} := by
          ext x
          simp [A, block]
        rw [hset]
        refine isClosed_iInter fun v => ?_
        refine isClosed_iInter fun _ => ?_
        exact isClosed_iInter fun w => isClosed_le (hcoord w) (hcoord v)
      have hcover : (⋃ t, A t) = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro x
        obtain ⟨v, hv, hmax⟩ :=
          Finset.exists_max_image s.val (fun z => x.1.1 z) (K.nonempty s.1 s.2)
        let t0 : Finset V := s.val.filter (fun z => x.1.1 z = x.1.1 v)
        have ht0sub : t0 ⊆ s.val := by
          intro z hz
          exact (Finset.mem_filter.mp hz).1
        have ht0ne : t0.Nonempty := by
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
        have ht0face : t0 ∈ K.faces := K.hered s.1 s.2 t0 ht0ne ht0sub
        let ti : ι := ⟨⟨t0, ht0face⟩, ht0sub⟩
        have hx : x ∈ A ti := by
          change ∀ u ∈ t0, ∀ w, x.1.1 w ≤ x.1.1 u
          intro u hu w
          have hueq : x.1.1 u = x.1.1 v := (Finset.mem_filter.mp hu).2
          by_cases hw : w ∈ s.val
          · rw [hueq]
            exact hmax w hw
          · have hzero : x.1.1 w = 0 := x.2 w hw
            rw [hueq, hzero]
            exact x.1.2.1 v
        exact Set.mem_iUnion.mpr ⟨ti, hx⟩
      have hcont : ∀ t, @Continuous (A t) (Point K)
          (TopologicalSpace.induced Subtype.val (simplexTopology s)) (dual K)
          (fun x => x.1.1) := by
        intro t
        let g : A t → block t.1 := fun x => ⟨x.1.1, x.2⟩
        have hsub : @Continuous (A t) (simplex s)
            (TopologicalSpace.induced Subtype.val (simplexTopology s))
            (simplexTopology s) Subtype.val :=
          continuous_subtype_val_explicit (simplexTopology s) (A t)
        have hg' : @Continuous (A t) (Point K)
            (TopologicalSpace.induced Subtype.val (simplexTopology s))
            (primal K) (fun x => x.1.1) := by
          have hc := continuous_comp_explicit
            (TopologicalSpace.induced Subtype.val (simplexTopology s))
            (simplexTopology s) (primal K) hsp hsub
          simpa only [Function.comp_def] using hc
        have hg : @Continuous (A t) (block t.1)
            (TopologicalSpace.induced Subtype.val (simplexTopology s))
            (TopologicalSpace.induced Subtype.val (primal K)) g := by
          apply continuous_induced_rng.mpr
          simpa only [g, Function.comp_def] using hg'
        have hb : @Continuous (block t.1) (Point K)
            (TopologicalSpace.induced Subtype.val (primal K)) (dual K)
            Subtype.val := by
          apply continuous_iff_coinduced_le.mpr
          exact le_iSup (fun r : Face K =>
            TopologicalSpace.coinduced (Subtype.val : block r → Point K)
              (TopologicalSpace.induced Subtype.val (primal K))) t.1
        have hc := continuous_comp_explicit
          (TopologicalSpace.induced Subtype.val (simplexTopology s))
          (TopologicalSpace.induced Subtype.val (primal K)) (dual K) hb hg
        simpa only [g, Function.comp_def] using hc
      exact continuous_of_finite_closed_cover
        (simplexTopology s) (dual K) (Subtype.val : simplex s → Point K)
        A hAclosed hcover hcont
    exact hmain
  have htop : dual K = primal K := le_antisymm h_dual_primal h_primal_dual
  rw [htop]
  let : TopologicalSpace (Point K) := primal K
  exact ⟨Homeomorph.refl _, fun _ => rfl⟩
