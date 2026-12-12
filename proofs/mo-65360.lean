import OMAStatements.S_mo_65360

namespace PrimitiveCriterion

open Set TopologicalSpace
open scoped Pointwise Topology

/-- Countable unions of closed sets. -/
def IsFσ {G : Type*} [TopologicalSpace G] (S : Set G) : Prop :=
  ∃ C : ℕ → Set G, (∀ n, IsClosed (C n)) ∧ S = ⋃ n, C n

private theorem wordGraph_closed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (K : Set G) (hK : IsCompact K) (n : ℕ) :
    IsClosed {p : G × G | p.2 ∈ (K ∪ {p.1, p.1⁻¹}) ^ n} := by
  induction n with
  | zero =>
    simpa only [pow_zero, Set.mem_one, Set.mem_ofPred_eq] using (isClosed_eq continuous_snd (continuous_const : Continuous (fun _ : G × G => (1 : G))))
  | succ n ih =>
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let C : Set (G × G) := {p | p.2 ∈ (K ∪ {p.1, p.1⁻¹}) ^ n}
    let fK : (G × G) × K → G × G := fun p => (p.1.1, (p.2 : G)⁻¹ * p.1.2)
    let fg : G × G → G × G := fun p => (p.1, p.1⁻¹ * p.2)
    let fi : G × G → G × G := fun p => (p.1, p.1 * p.2)
    have hc : IsClosed C := ih
    have hck : IsClosed (Prod.fst '' (fK ⁻¹' C)) :=
      isClosedMap_fst_of_compactSpace _ (hc.preimage (by unfold fK; fun_prop))
    have hcg : IsClosed (fg ⁻¹' C) := hc.preimage (by unfold fg; fun_prop)
    have hci : IsClosed (fi ⁻¹' C) := hc.preimage (by unfold fi; fun_prop)
    have heq : {p : G × G | p.2 ∈ (K ∪ {p.1, p.1⁻¹}) ^ (n+1)} =
        Prod.fst '' (fK ⁻¹' C) ∪ (fg ⁻¹' C ∪ fi ⁻¹' C) := by
      ext ⟨g,u⟩
      constructor
      · intro hu
        change u ∈ (K ∪ {g,g⁻¹}) ^ (n+1) at hu
        rw [pow_succ', Set.mem_mul] at hu
        obtain ⟨a, ha, b, hb, hab⟩ := hu
        have htail : (g, a⁻¹ * u) ∈ C := by
          change a⁻¹ * u ∈ (K ∪ {g,g⁻¹}) ^ n
          rw [← hab, inv_mul_cancel_left]
          exact hb
        rcases Set.mem_or_mem_of_mem_union ha with hKa | hga
        · exact Or.inl ⟨((g,u), ⟨a,hKa⟩), htail, rfl⟩
        · rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hga :
              a = g ∨ a = g⁻¹) with rfl | rfl
          · exact Or.inr (Or.inl htail)
          · exact Or.inr (Or.inr (by simpa only [Set.mem_preimage, fi, inv_inv] using htail))
      · intro hu
        change u ∈ (K ∪ {g,g⁻¹}) ^ (n+1)
        rw [pow_succ', Set.mem_mul]
        have step (a : G) (ha : a ∈ K ∪ {g,g⁻¹}) (ht : (g, a⁻¹ * u) ∈ C) :
            ∃ a ∈ K ∪ {g,g⁻¹}, ∃ b ∈ (K ∪ {g,g⁻¹}) ^ n, a * b = u :=
          ⟨a, ha, a⁻¹ * u, ht, mul_inv_cancel_left a u⟩
        rcases Set.mem_or_mem_of_mem_union hu with hu | hu
        · obtain ⟨⟨p,k⟩, hk, hp⟩ := hu
          change p = (g,u) at hp
          subst p
          exact step k (Or.inl k.property) hk
        · rcases Set.mem_or_mem_of_mem_union hu with hg | hi
          · exact step g (Or.inr (Set.mem_insert _ _)) hg
          · apply step g⁻¹ (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            simpa only [Set.mem_preimage, fi, inv_inv] using hi
    rw [heq]
    exact hck.union (hcg.union hci)

theorem thick_isFσ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (K : Set G) (hK : IsCompact K) (n : ℕ) :
    IsFσ {g : G | (interior ((K ∪ {g,g⁻¹}) ^ n)).Nonempty} := by
  classical
  obtain ⟨B, hB, hne, hbas⟩ := exists_countable_basis G
  let : Countable B := hB.to_subtype
  let : Encodable B := Encodable.ofCountable B
  let W (g : G) := (K ∪ {g,g⁻¹}) ^ n
  let D (U : Set G) : Set G := {g | U ⊆ W g}
  have hc (U : Set G) : IsClosed (D U) := by
    have heq : D U = ⋂ u : U, {g : G | (g, (u : G)) ∈ {p : G × G | p.2 ∈ W p.1}} := by
      ext g
      simp [D, Set.subset_def]
    rw [heq]
    apply isClosed_iInter
    intro u
    exact (wordGraph_closed K hK n).preimage (continuous_id.prodMk continuous_const)
  let C : ℕ → Set G := fun i =>
    match Encodable.decode (α := B) i with | some U => D U | none => ∅
  refine ⟨C, ?_, ?_⟩
  · intro i
    unfold C
    split
    · exact hc _
    · exact isClosed_empty
  · ext g
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨U,hUB,_,hU⟩ := hbas.mem_nhds_iff.mp (isOpen_interior.mem_nhds hu)
      let V : B := ⟨U,hUB⟩
      refine Set.mem_iUnion.mpr ⟨Encodable.encode V, ?_⟩
      have hs : U ⊆ W g := hU.trans interior_subset
      simpa only [C, Encodable.encodek, D, Set.mem_ofPred_eq] using hs
    · intro hg
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
      cases e : Encodable.decode (α := B) i with
      | none => simp [C, e] at hi
      | some U =>
        have hs : (U : Set G) ⊆ W g := by simpa [C, D, e] using hi
        have hU : (U : Set G).Nonempty := nonempty_iff_ne_empty.mpr (fun h => hne (h ▸ U.property))
        exact hU.mono (interior_maximal hs (hbas.isOpen U.property))

end PrimitiveCriterion
open MeasureTheory Set TopologicalSpace Filter
open scoped Pointwise Topology
noncomputable section
namespace PrimitiveCriterion
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]

open OMA.S_mo_65360
private def pieces (H : Subgroup G) (e : CompactExhaustion G) (g : G) (m n : ℕ) :=
  (((H : Set G) ∩ e m) ∪ {g,g⁻¹}) ^ n

omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem compactPow {S : Set G} (hs : IsCompact S) (n : ℕ) : IsCompact (S ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ n ih => rw [pow_succ]; exact ih.mul hs

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem countPow {S : Set G} (hs : S.Countable) (n : ℕ) : (S ^ n).Countable := by
  induction n with
  | zero => rw [pow_zero]; exact countable_singleton _
  | succ n ih => rw [pow_succ]; exact ih.image2 hs (· * ·)

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem cover (H : Subgroup G) (e : CompactExhaustion G) (g : G)
    (h : Subgroup.closure ((H : Set G) ∪ {g}) = ⊤) :
    (⋃ p : ℕ × ℕ, pieces H e g p.1 p.2) = univ := by
  have mono (m l n : ℕ) (hm : m ≤ l) : pieces H e g m n ⊆ pieces H e g l n :=
    Set.pow_subset_pow_left (union_subset_union (inter_subset_inter_right _ (e.subset hm)) Subset.rfl)
  have prod (m n l k : ℕ) {a b : G} (ha : a ∈ pieces H e g m n) (hb : b ∈ pieces H e g l k) :
      a * b ∈ pieces H e g (max m l) (n+k) := by
    unfold pieces
    rw [pow_add]
    exact Set.mul_mem_mul (mono m _ _ (le_max_left m l) ha) (mono l _ _ (le_max_right m l) hb)
  have both (x : G) (hx : x ∈ Subgroup.closure ((H : Set G) ∪ {g})) :
      ∃ m n, x ∈ pieces H e g m n ∧ x⁻¹ ∈ pieces H e g m n := by
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx|hx
      · obtain ⟨i,hi⟩ := e.exists_mem x
        obtain ⟨j,hj⟩ := e.exists_mem x⁻¹
        refine ⟨max i j, 1, ?_⟩
        simp only [pieces, pow_one]
        exact ⟨Or.inl ⟨hx, e.subset (le_max_left i j) hi⟩,
          Or.inl ⟨H.inv_mem hx, e.subset (le_max_right i j) hj⟩⟩
      · obtain rfl : x = g := hx
        exact ⟨0,1,by simp [pieces]⟩
    | one => exact ⟨0,0,by simp [pieces]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m,n,hx,hxi⟩ := hx
      obtain ⟨l,k,hy,hyi⟩ := hy
      exact ⟨max m l, n+k, prod m n l k hx hy, by
        rw [mul_inv_rev, max_comm, Nat.add_comm]
        exact prod l k m n hyi hxi⟩
    | inv x _ hx =>
      obtain ⟨m,n,hx,hxi⟩ := hx
      exact ⟨m,n,hxi,by rwa [inv_inv]⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨m,n,hx,_⟩ := both x (by rw [h]; exact Subgroup.mem_top x)
  exact mem_iUnion.mpr ⟨(m,n),hx⟩

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem good_iff (H : Subgroup G) (hc : IsClosed (H : Set G))
    (e : CompactExhaustion G) (g : G) :
    Thick H g ↔ ∃ p : ℕ × ℕ, (interior (pieces H e g p.1 p.2)).Nonempty := by
  constructor
  · rintro ⟨C,hC,hCH,n,hn⟩
    obtain ⟨m,hm⟩ := e.exists_superset_of_isCompact hC
    exact ⟨(m,n),hn.mono (interior_mono (Set.pow_subset_pow_left
      (union_subset_union (subset_inter hCH hm) Subset.rfl)))⟩
  · rintro ⟨⟨m,n⟩,hp⟩
    exact ⟨(H : Set G) ∩ e m, (e.isCompact m).inter_left hc, inter_subset_left, n, hp⟩

private theorem thick_of_top (H : Subgroup G) (hc : IsClosed (H : Set G)) (g : G)
    (h : Subgroup.closure ((H : Set G) ∪ {g}) = ⊤) : Thick H g := by
  let e := CompactExhaustion.choice G
  apply (good_iff H hc e g).mpr
  refine nonempty_interior_of_iUnion_of_closed (fun p => ?_) (cover H e g h)
  exact (compactPow (((e.isCompact p.1).inter_left hc).union
    (isCompact_singleton.insert _)) p.2).isClosed

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem larger (H : Subgroup G) (g : G) (hg : g ∉ H) :
    H < Subgroup.closure ((H : Set G) ∪ {g}) :=
  lt_of_le_not_ge (fun _ hx => Subgroup.subset_closure (Or.inl hx))
    (fun h => hg (h (Subgroup.subset_closure (Or.inr rfl))))

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [BorelSpace G] in
private theorem positive_of_thick (H : Subgroup G) (g : G) (h : Thick H g) : Positive μ H g := by
  obtain ⟨C,hC,hCH,n,hn⟩ := h
  exact ⟨C,hC,hCH,n,lt_of_lt_of_le (isOpen_interior.measure_pos μ hn)
    (measure_mono interior_subset)⟩

private theorem top_of_positive (H : Subgroup G) (hH : MaximalClosed H)
    (g : G) (hg : g ∉ H) (h : Positive μ H g) :
    Subgroup.closure ((H : Set G) ∪ {g}) = ⊤ := by
  let L := Subgroup.closure ((H : Set G) ∪ {g})
  obtain ⟨C,hC,hCH,n,hn⟩ := h
  let S := C ∪ {g,g⁻¹}
  have hs : S ⊆ L := by
    have h1 : g ∈ L := Subgroup.subset_closure (Or.inr rfl)
    rintro x (hx | hx)
    · exact Subgroup.subset_closure (Or.inl (hCH hx))
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact h1
      · exact L.inv_mem h1
  have pow (m : ℕ) : S ^ m ⊆ L := by
    induction m with
    | zero => rw [pow_zero]; exact singleton_subset_iff.mpr L.one_mem
    | succ m ih =>
      rw [pow_succ]
      rintro x ⟨a,ha,b,hb,rfl⟩
      exact L.mul_mem (ih ha) (hs hb)
  have hc : IsCompact S := hC.union (isCompact_singleton.insert _)
  have nb := μ.div_mem_nhds_one_of_haar_pos (S^n) (compactPow hc n).measurableSet hn
  have op := L.isOpen_of_mem_nhds (mem_of_superset nb (Set.div_subset_iff.mpr
    fun _ ha _ hb => L.div_mem (pow n ha) (pow n hb)))
  exact hH.2.2 L (larger H g hg) (L.isClosed_of_isOpen op)

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [Measure.IsHaarMeasure μ] in
private theorem coatom_iff (H : Subgroup G) (hH : MaximalClosed H) :
    IsCoatom H ↔ ∀ g ∉ H, Subgroup.closure ((H : Set G) ∪ {g}) = ⊤ := by
  refine ⟨fun h g hg => h.2 _ (larger H g hg), fun h => ⟨hH.1, ?_⟩⟩
  intro L hL
  obtain ⟨g,hg,hg'⟩ := Set.exists_of_ssubset (show (H : Set G) ⊂ L from hL)
  have hl : Subgroup.closure ((H : Set G) ∪ {g}) ≤ L :=
    (Subgroup.closure_le L).mpr (union_subset hL.le (singleton_subset_iff.mpr hg))
  rw [h g hg'] at hl
  exact top_unique hl

omit [MeasurableSpace G] [BorelSpace G] [Measure.IsHaarMeasure μ] in
omit [T2Space G] in
private theorem countable (H : Subgroup G) (hc : (H : Set G).Countable) (h : IsCoatom H) :
    (Set.univ : Set G).Countable := by
  obtain ⟨g,_,hg⟩ := Set.exists_of_ssubset (show (H : Set G) ⊂ (⊤ : Subgroup G) from
    (show H < ⊤ from lt_top_iff_ne_top.mpr h.1))
  let e := CompactExhaustion.choice G
  rw [← cover H e g (h.2 _ (larger H g hg))]
  exact Set.countable_iUnion fun p =>
    countPow ((hc.mono inter_subset_left).union ((countable_singleton _).insert _)) p.2

omit [MeasurableSpace G] [BorelSpace G] [Measure.IsHaarMeasure μ] in
private theorem exceptions (H : Subgroup G) (hH : MaximalClosed H)
    (crit : ∀ g ∉ H, Thick H g ↔ Subgroup.closure ((H : Set G) ∪ {g}) = ⊤) :
    IsGδ (Exceptions H) := by
  let e := CompactExhaustion.choice G
  let D := fun p : ℕ × ℕ => {g | (interior (pieces H e g p.1 p.2)).Nonempty}
  have gd (p : ℕ × ℕ) : IsGδ (D p)ᶜ := by
    obtain ⟨C,hc,he⟩ : IsFσ (D p) := thick_isFσ ((H : Set G) ∩ e p.1)
      ((e.isCompact _).inter_left hH.2.1) p.2
    rw [he, compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun i => (hc i).isOpen_compl
  have ex : Exceptions H = (H : Set G)ᶜ ∩ ⋂ p, (D p)ᶜ := by
    ext g
    simp only [Exceptions, ne_eq, mem_ofPred, mem_inter_iff, mem_compl_iff, mem_iInter, D]
    by_cases hg : g ∈ H
    · simp [hg]
    · rw [← crit g hg, good_iff H hH.2.1 e g, not_exists]
      rfl
  rw [ex]
  exact hH.2.1.isOpen_compl.isGδ.inter (IsGδ.iInter gd)

end PrimitiveCriterion

open OMA.S_mo_65360 PrimitiveCriterion

theorem OMA.solution : type_of% @OMA.S_mo_65360.main := by
  intro G _ _ _ _ _ _ _ _ μ _ H hH
  have cp (g : G) (hg : g ∉ H) :
      Positive μ H g ↔ Subgroup.closure ((H : Set G) ∪ {g}) = ⊤ :=
    ⟨top_of_positive μ H hH g hg, fun h => positive_of_thick μ H g (thick_of_top H hH.2.1 g h)⟩
  have ct (g : G) (hg : g ∉ H) :
      Thick H g ↔ Subgroup.closure ((H : Set G) ∪ {g}) = ⊤ :=
    ⟨fun h => (cp g hg).mp (positive_of_thick μ H g h), thick_of_top H hH.2.1 g⟩
  exact ⟨(coatom_iff H hH).trans (forall_congr' fun g => forall_congr' fun hg => (cp g hg).symm),
    (coatom_iff H hH).trans (forall_congr' fun g => forall_congr' fun hg => (ct g hg).symm),
    fun g hg => ⟨(cp g hg).trans (ct g hg).symm, ct g hg⟩, exceptions H hH ct, countable H⟩
