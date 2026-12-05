import OMAStatements.S_mo_216170

open Set
open scoped unitInterval Topology

namespace OMA.S_mo_216170

lemma cof_closed {X : Type} [TopologicalSpace X] [T2Space X] (S : Set X)
    (hS : IsCofibration S) : IsClosed S := by
  obtain ⟨r, h1, h2⟩ := hS
  have hA : IsClosed {p : I × X | r p = p} := isClosed_eq r.continuous continuous_id
  have : S = (fun x => ((1 : I), x)) ⁻¹' {p : I × X | r p = p} := by
    ext x
    simp only [mem_preimage, mem_setOf_eq]
    constructor
    · intro hx; exact h1 _ (Or.inr hx)
    · intro hx
      rcases h2 ((1 : I), x) with h | h
      · rw [hx] at h; exact absurd h one_ne_zero
      · rw [hx] at h; exact h
  rw [this]
  exact hA.preimage (continuous_const.prodMk continuous_id)

lemma strata_open {X J : Type} [TopologicalSpace X] (S : J → Set X)
    (hlf : LocallyFinite S) (hpart : ∀ x, ∃! j, x ∈ S j) (hc : ∀ j, IsClosed (S j))
    (j : J) : IsOpen (S j) := by
  classical
  let T : J → Set X := fun i => if i = j then ∅ else S i
  have hT : LocallyFinite T := hlf.subset (fun i => by
    simp only [T]; split_ifs <;> simp)
  have hTc : IsClosed (⋃ i, T i) := hT.isClosed_iUnion (fun i => by
    simp only [T]; split_ifs
    · exact isClosed_empty
    · exact hc i)
  have : (S j)ᶜ = ⋃ i, T i := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, T]
    constructor
    · intro hx
      obtain ⟨i, hi, _⟩ := hpart x
      refine ⟨i, ?_⟩
      split_ifs with h
      · subst h; exact hx hi
      · exact hi
    · rintro ⟨i, hi⟩ hx
      split_ifs at hi with h
      · exact hi
      · obtain ⟨k, _, hk⟩ := hpart x
        exact h ((hk i hi).trans (hk j hx).symm)
  rw [← isClosed_compl_iff, this]
  exact hTc

lemma glue_fib {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (S : J → Set X) (hpart : ∀ x, ∃! j, x ∈ S j)
    (hopen : ∀ j, IsOpen (S j)) (hfib : ∀ j, IsFibration (restrictTo f (S j))) :
    IsFibration f := by
  intro Z _ u H hH
  have key : ∀ j, ∃ L : C(I × {z : Z // u z ∈ S j}, S j),
      (∀ z, L (0, z) = ⟨u z.1, z.2⟩) ∧ ∀ p, f (L p) = H (p.1, p.2.1) := by
    intro j
    obtain ⟨L, h1, h2⟩ := hfib j {z : Z // u z ∈ S j}
      ⟨fun z => ⟨u z.1, z.2⟩, (u.continuous.comp continuous_subtype_val).subtype_mk _⟩
      ⟨fun p => H (p.1, p.2.1), H.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
      (fun z => hH z.1)
    exact ⟨L, h1, h2⟩
  choose L hL1 hL2 using key
  let C : J → Set (I × Z) := fun j => {p | u p.2 ∈ S j}
  let φ : ∀ j, C(C j, X) := fun j =>
    ⟨fun p => (L j (p.1.1, ⟨p.1.2, p.2⟩)).1, continuous_subtype_val.comp
      ((L j).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))⟩
  have hφ : ∀ (i j) (x : I × Z) (hxi : x ∈ C i) (hxj : x ∈ C j),
      φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    obtain ⟨k, _, hk⟩ := hpart (u x.2)
    have : i = j := (hk i hxi).trans (hk j hxj).symm
    subst this; rfl
  have hC : ∀ x : I × Z, ∃ i, C i ∈ 𝓝 x := by
    intro x
    obtain ⟨k, hk, _⟩ := hpart (u x.2)
    exact ⟨k, ((hopen k).preimage (u.continuous.comp continuous_snd)).mem_nhds hk⟩
  refine ⟨ContinuousMap.liftCover C φ hφ hC, ?_, ?_⟩
  · intro z
    obtain ⟨k, hk, _⟩ := hpart (u z)
    have hm : ((0 : I), z) ∈ C k := hk
    rw [show ((0 : I), z) = ((⟨((0 : I), z), hm⟩ : C k) : I × Z) from rfl,
      ContinuousMap.liftCover_coe]
    show (L k (0, ⟨z, hk⟩)).1 = u z
    rw [hL1]
  · intro p
    obtain ⟨k, hk, _⟩ := hpart (u p.2)
    have hm : p ∈ C k := hk
    rw [show p = ((⟨p, hm⟩ : C k) : I × Z) from rfl, ContinuousMap.liftCover_coe]
    exact hL2 k (p.1, ⟨p.2, hk⟩)

/-- affine reparametrization -/
def aff (s τ : I) : I :=
  ⟨s.1 + (1 - s.1) * τ.1, by
    have := s.2.1; have := s.2.2; have := τ.2.1; have := τ.2.2
    constructor <;> nlinarith⟩

lemma continuous_aff : Continuous (fun q : I × I => aff q.1 q.2) := by
  unfold aff
  fun_prop

lemma fib_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : IsFibration f) (y : Y) :
    ∃ r : C(HomotopyFiber f y, Fiber f y),
        (r.comp (comparison f y)).Homotopic (ContinuousMap.id _) ∧
        ((comparison f y).comp r).Homotopic (ContinuousMap.id _) := by
  obtain ⟨L, hL0, hL⟩ := hf (HomotopyFiber f y)
    ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
    ⟨fun q => q.2.1.2 q.1, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst)⟩
    (fun z => z.2.1)
  have hL' : ∀ t p, f (L (t, p)) = p.1.2 t := fun t p => hL (t, p)
  have hr : ∀ p : HomotopyFiber f y, f (L (1, p)) = y := fun p => (hL' 1 p).trans p.2.2
  let r : C(HomotopyFiber f y, Fiber f y) := ⟨fun p => ⟨L (1, p), hr p⟩,
    (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, ?_, ?_⟩
  · refine ⟨{
      toFun := fun q => ⟨L (σ q.1, comparison f y q.2), (hL' _ _).trans rfl⟩
      continuous_toFun := (L.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          ((comparison f y).continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x; apply Subtype.ext; simp [r]
    · intro x; apply Subtype.ext; simp [hL0, comparison]
  · apply ContinuousMap.Homotopic.symm
    let Φ : C((I × HomotopyFiber f y) × I, Y) :=
      ⟨fun q => q.1.2.1.2 (aff q.1.1 q.2), continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))).prodMk
          (continuous_aff.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
    refine ⟨{
      toFun := fun q => ⟨(L q, Φ.curry q), by
          show q.2.1.2 (aff q.1 0) = f (L q)
          have h0 : aff q.1 0 = q.1 := by apply Subtype.ext; simp [aff]
          rw [h0]; exact (hL q).symm, by
          show q.2.1.2 (aff q.1 1) = y
          have h1 : aff q.1 1 = 1 := by apply Subtype.ext; simp [aff]
          rw [h1]; exact q.2.2.2⟩
      continuous_toFun := (L.continuous.prodMk Φ.curry.continuous).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · exact hL0 p
      · ext τ
        show p.1.2 (aff 0 τ) = p.1.2 τ
        have h0 : aff 0 τ = τ := by apply Subtype.ext; simp [aff]
        rw [h0]
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · ext τ
        show p.1.2 (aff 1 τ) = y
        have h1 : aff 1 τ = 1 := by apply Subtype.ext; simp [aff]
        rw [h1]; exact p.2.2

end OMA.S_mo_216170

open OMA.S_mo_216170 in
theorem OMA.solution : type_of% @OMA.S_mo_216170.main := by
  intro X Y J _ _ _ f S hlf hpart hcof hfib y
  have hc : ∀ j, IsClosed (S j) := fun j => cof_closed _ (hcof j)
  exact fib_equiv f (glue_fib f S hpart (strata_open S hlf hpart hc) hfib) y
