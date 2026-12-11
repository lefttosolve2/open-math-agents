import OMAReductions.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1

namespace HamH1
open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

theorem ray_empty : IsEmpty (Ray G) :=
  ⟨fun r => not_injective_infinite_finite r.vertex r.vertex.injective⟩

theorem isOpen_edgeInterval (e : Edge G) (a b : ℝ) :
    @IsOpen _ (graphEndTopology G) (openEdgeInterval e a b) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨e, a, b, rfl⟩)

theorem isOpen_vertexNbhd (v : V) (ε : Edge G → OpenUnitInterval) :
    @IsOpen _ (graphEndTopology G) (vertexNeighborhood v ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inl ⟨v, ε, rfl⟩))

theorem sep_vi (v : V) (e : Edge G) (t : OpenUnitInterval) :
    ∃ U W : Set (Point G), @IsOpen _ (graphEndTopology G) U ∧ @IsOpen _ (graphEndTopology G) W ∧
      Point.vertex v ∈ U ∧ Point.interior e t ∈ W ∧ Disjoint U W := by
  obtain ⟨t, ht0, ht1⟩ := t
  have hm1 := min_le_left t (1 - t)
  have hm2 := min_le_right t (1 - t)
  have hpos : 0 < min t (1 - t) := lt_min ht0 (by linarith)
  have hδ : min t (1 - t) / 2 ∈ OpenUnitInterval := ⟨by linarith, by linarith⟩
  refine ⟨vertexNeighborhood v (fun _ => ⟨_, hδ⟩),
    openEdgeInterval e (t - min t (1 - t) / 2) (t + min t (1 - t) / 2),
    isOpen_vertexNbhd _ _, isOpen_edgeInterval _ _ _, rfl,
    ⟨⟨t, ht0, ht1⟩, rfl, by simp only; linarith, by simp only; linarith⟩, ?_⟩
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨⟨s, hs0, hs1⟩, rfl, h1, h2⟩ := hq
  simp only [vertexNeighborhood, Set.mem_setOf_eq] at hp h1 h2
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

theorem t2 : @T2Space (Point G) (graphEndTopology G) := by
  have hω : ∀ ω : End G, False := fun ω =>
    Quot.ind (β := fun _ => False) (fun r => (ray_empty (G := G)).elim r) ω
  have half : (1/2 : ℝ) ∈ OpenUnitInterval := ⟨by norm_num, by norm_num⟩
  letI : TopologicalSpace (Point G) := graphEndTopology G
  refine ⟨fun x y hxy => ?_⟩
  cases x with
  | endPoint ω => exact (hω ω).elim
  | vertex v =>
    cases y with
    | endPoint ω => exact (hω ω).elim
    | interior e t => exact sep_vi v e t
    | vertex w =>
      have hvw : v ≠ w := fun h => hxy (h ▸ rfl)
      refine ⟨vertexNeighborhood v (fun _ => ⟨1/2, half⟩),
        vertexNeighborhood w (fun _ => ⟨1/2, half⟩),
        isOpen_vertexNbhd _ _, isOpen_vertexNbhd _ _, rfl, rfl, ?_⟩
      rw [Set.disjoint_left]
      intro p hp hq
      cases p with
      | endPoint ω => exact hω ω
      | vertex u => exact hvw ((show u = v from hp).symm.trans hq)
      | interior f s =>
        simp only [vertexNeighborhood, Set.mem_setOf_eq] at hp hq
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hvw (h1.symm.trans h3)
        · linarith
        · linarith
        · exact hvw (h1.symm.trans h3)
  | interior e t =>
    cases y with
    | endPoint ω => exact (hω ω).elim
    | vertex w =>
      obtain ⟨U, W, hU, hW, h1, h2, hd⟩ := sep_vi w e t
      exact ⟨W, U, hW, hU, h2, h1, hd.symm⟩
    | interior e' t' =>
      by_cases hee : e = e'
      · subst hee
        have htt : t.val ≠ t'.val := fun h => hxy (by rw [Subtype.ext h])
        have hr : 0 < |t.val - t'.val| := abs_pos.2 (sub_ne_zero.2 htt)
        refine ⟨openEdgeInterval e (t.val - |t.val - t'.val| / 2) (t.val + |t.val - t'.val| / 2),
          openEdgeInterval e (t'.val - |t.val - t'.val| / 2) (t'.val + |t.val - t'.val| / 2),
          isOpen_edgeInterval _ _ _, isOpen_edgeInterval _ _ _,
          ⟨t, rfl, by linarith, by linarith⟩, ⟨t', rfl, by linarith, by linarith⟩, ?_⟩
        rw [Set.disjoint_left]
        intro p hp hq
        obtain ⟨s, rfl, h1, h2⟩ := hp
        obtain ⟨s', hss, h3, h4⟩ := hq
        cases hss
        rcases abs_cases (t.val - t'.val) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 h2 h3 h4 <;> linarith
      · refine ⟨openEdgeInterval e 0 1, openEdgeInterval e' 0 1,
          isOpen_edgeInterval _ _ _, isOpen_edgeInterval _ _ _,
          ⟨t, rfl, t.2.1, t.2.2⟩, ⟨t', rfl, t'.2.1, t'.2.2⟩, ?_⟩
        rw [Set.disjoint_left]
        intro p hp hq
        obtain ⟨s, rfl, _, _⟩ := hp
        obtain ⟨s', hss, _, _⟩ := hq
        cases hss
        exact hee rfl

variable {n : ℕ} [NeZero n] (e : ZMod n ≃ V) (hadj : ∀ i, G.Adj (e i) (e (i + 1)))

noncomputable def edgeOf (k : ℤ) : Edge G :=
  if h : e (k : ZMod n) < e ((k : ZMod n) + 1) then ⟨(e k, e ((k : ZMod n) + 1)), h, hadj k⟩
  else ⟨(e ((k : ZMod n) + 1), e k), lt_of_le_of_ne (not_lt.1 h) (hadj k).ne.symm, (hadj k).symm⟩

noncomputable def parOf (k : ℤ) (f : ℝ) : ℝ :=
  if e (k : ZMod n) < e ((k : ZMod n) + 1) then f else 1 - f

theorem parOf_mem (k : ℤ) {f : ℝ} (h0 : 0 < f) (h1 : f < 1) : parOf e k f ∈ OpenUnitInterval := by
  unfold parOf; split_ifs <;> constructor <;> linarith

theorem fract_pos {x : ℝ} (h : Int.fract x ≠ 0) : 0 < Int.fract x :=
  lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)

noncomputable def hmap (x : ℝ) : Point G :=
  if hf : Int.fract x = 0 then Point.vertex (e (⌊x⌋ : ZMod n))
  else Point.interior (edgeOf e hadj ⌊x⌋)
    ⟨parOf e ⌊x⌋ (Int.fract x), parOf_mem e _ (fract_pos hf) (Int.fract_lt_one x)⟩

theorem hmap_periodic : Function.Periodic (hmap e hadj) (n : ℝ) := by
  intro x
  have h1 : ⌊x + (n:ℝ)⌋ = ⌊x⌋ + (n:ℤ) := Int.floor_add_natCast x n
  have h2 : Int.fract (x + (n:ℝ)) = Int.fract x := Int.fract_add_natCast x n
  have h3 : (((⌊x⌋ + (n:ℤ) : ℤ)) : ZMod n) = (⌊x⌋ : ZMod n) := by simp
  unfold hmap edgeOf parOf
  simp only [h1, h2, h3]

theorem floor_eq_of_fract {x : ℝ} : x = ⌊x⌋ + Int.fract x := by
  rw [Int.fract]; ring

theorem hmap_int (k : ℤ) : hmap e hadj (k : ℝ) = Point.vertex (e (k : ZMod n)) := by
  unfold hmap
  rw [dif_pos (Int.fract_intCast k), Int.floor_intCast]

theorem hmap_ioo (k : ℤ) (y : ℝ) (h1 : (k : ℝ) < y) (h2 : y < k + 1) :
    ∃ ht, hmap e hadj y = Point.interior (edgeOf e hadj k) ⟨parOf e k (y - k), ht⟩ := by
  have hfl : ⌊y⌋ = k := by rw [Int.floor_eq_iff]; constructor <;> linarith
  have hfr : Int.fract y = y - k := by rw [Int.fract, hfl]
  have hne : Int.fract y ≠ 0 := by rw [hfr]; linarith
  unfold hmap
  rw [dif_neg hne]
  refine ⟨?_, ?_⟩
  · exact parOf_mem e k (by linarith) (by linarith)
  · congr 2 <;> simp [hfl, hfr]

theorem parOf_cont (k : ℤ) : Continuous (fun y : ℝ => parOf e k (y - k)) := by
  unfold parOf; split_ifs <;> fun_prop

theorem interior_nhds (U : Set (Point G)) (x : ℝ) (hx : Int.fract x ≠ 0) (T : Set ℝ)
    (hT : IsOpen T) (hxT : parOf e ⌊x⌋ (Int.fract x) ∈ T)
    (hTU : ∀ t (ht : t ∈ OpenUnitInterval), t ∈ T → Point.interior (edgeOf e hadj ⌊x⌋) ⟨t, ht⟩ ∈ U) :
    hmap e hadj ⁻¹' U ∈ nhds x := by
  set k := ⌊x⌋ with hk
  have hx1 : (k : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (by
    intro h; apply hx; rw [Int.fract, ← hk, h]; ring)
  have hx2 : x < k + 1 := Int.lt_floor_add_one x
  have hO : IsOpen (Set.Ioo (k : ℝ) (k + 1) ∩ (fun y : ℝ => parOf e k (y - k)) ⁻¹' T) :=
    isOpen_Ioo.inter (hT.preimage (parOf_cont e k))
  refine Filter.mem_of_superset (hO.mem_nhds ⟨⟨hx1, hx2⟩, ?_⟩) ?_
  · change parOf e k (x - k) ∈ T
    have : Int.fract x = x - k := rfl
    rwa [← this]
  · rintro y ⟨⟨hy1, hy2⟩, hyT⟩
    obtain ⟨ht, hy⟩ := hmap_ioo e hadj k y hy1 hy2
    change hmap e hadj y ∈ U
    rw [hy]
    exact hTU _ ht hyT

theorem mem_right (ε : Edge G → OpenUnitInterval) (k : ℤ) (s : ℝ)
    (hs : s < (ε (edgeOf e hadj k)).val) (ht : parOf e k s ∈ OpenUnitInterval) :
    Point.interior (edgeOf e hadj k) ⟨parOf e k s, ht⟩ ∈ vertexNeighborhood (e (k : ZMod n)) ε := by
  revert ht hs
  unfold vertexNeighborhood edgeOf parOf
  split_ifs with h
  · intro hs ht; left; exact ⟨rfl, hs⟩
  · intro hs ht; right; refine ⟨rfl, ?_⟩; change 1 - _ < 1 - s; linarith

theorem mem_left (ε : Edge G → OpenUnitInterval) (k : ℤ) (s : ℝ)
    (hs : 1 - (ε (edgeOf e hadj k)).val < s) (ht : parOf e k s ∈ OpenUnitInterval) :
    Point.interior (edgeOf e hadj k) ⟨parOf e k s, ht⟩ ∈
      vertexNeighborhood (e ((k : ZMod n) + 1)) ε := by
  revert ht hs
  unfold vertexNeighborhood edgeOf parOf
  split_ifs with h
  · intro hs ht; right; exact ⟨rfl, hs⟩
  · intro hs ht; left; refine ⟨rfl, ?_⟩; change 1 - s < _; linarith

theorem hmap_continuous : @Continuous ℝ (Point G) _ (graphEndTopology G) (hmap e hadj) := by
  rw [continuous_generateFrom_iff]
  rintro U (⟨E, a, b, rfl⟩ | ⟨v, ε, rfl⟩ | ⟨removed, root, ε, -, ⟨r, -⟩, rfl⟩)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨t, ht, hat, htb⟩ := hx
    have hfx : Int.fract x ≠ 0 := by
      intro h0; unfold hmap at ht; rw [dif_pos h0] at ht; simp at ht
    have hE : edgeOf e hadj ⌊x⌋ = E ∧ parOf e ⌊x⌋ (Int.fract x) = t.val := by
      unfold hmap at ht; rw [dif_neg hfx] at ht
      simp only [Point.interior.injEq] at ht
      exact ⟨ht.1, by rw [← ht.2]⟩
    refine interior_nhds e hadj _ x hfx (Set.Ioo a b) isOpen_Ioo (by rw [hE.2]; exact ⟨hat, htb⟩) ?_
    intro s hs hsT
    exact ⟨⟨s, hs⟩, by rw [hE.1], hsT.1, hsT.2⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    by_cases hfx : Int.fract x = 0
    · have hxk : x = (⌊x⌋ : ℝ) := by
        have := floor_eq_of_fract (x := x); rw [hfx] at this; linarith
      have hv : e (⌊x⌋ : ZMod n) = v := by
        change hmap e hadj x ∈ vertexNeighborhood v ε at hx
        rw [hxk, hmap_int] at hx; exact hx
      have hcast : (((⌊x⌋ - 1 : ℤ)) : ZMod n) + 1 = (⌊x⌋ : ZMod n) := by push_cast; ring
      have hp := (ε (edgeOf e hadj ⌊x⌋)).2
      have hm := (ε (edgeOf e hadj (⌊x⌋ - 1))).2
      rw [hxk]
      refine Filter.mem_of_superset (Ioo_mem_nhds (a := (⌊x⌋ : ℝ) - (ε (edgeOf e hadj (⌊x⌋ - 1))).val)
        (b := (⌊x⌋ : ℝ) + (ε (edgeOf e hadj ⌊x⌋)).val) (by linarith [hm.1]) (by linarith [hp.1])) ?_
      rintro y ⟨hy1, hy2⟩
      change hmap e hadj y ∈ vertexNeighborhood v ε
      rcases lt_trichotomy y ⌊x⌋ with hlt | heq | hgt
      · obtain ⟨ht, hy⟩ := hmap_ioo e hadj (⌊x⌋ - 1) y (by push_cast; linarith [hm.2])
          (by push_cast; linarith)
        rw [hy, ← hv, ← hcast]
        exact mem_left e hadj ε _ _ (by push_cast; linarith) ht
      · rw [heq, hmap_int, hv]; rfl
      · obtain ⟨ht, hy⟩ := hmap_ioo e hadj ⌊x⌋ y hgt (by linarith [hp.2])
        rw [hy, ← hv]
        exact mem_right e hadj ε _ _ (by linarith) ht
    · have hx' := hx
      change hmap e hadj x ∈ vertexNeighborhood v ε at hx'
      unfold hmap at hx'; rw [dif_neg hfx] at hx'
      set E := edgeOf e hadj ⌊x⌋
      refine interior_nhds e hadj _ x hfx
        {t | (E.val.1 = v ∧ t < (ε E).val) ∨ (E.val.2 = v ∧ 1 - (ε E).val < t)} ?_ hx' ?_
      · apply IsOpen.union
        · by_cases h : E.val.1 = v
          · simp only [h, true_and]; exact isOpen_Iio
          · simp only [h, false_and]; exact isOpen_empty
        · by_cases h : E.val.2 = v
          · simp only [h, true_and]; exact isOpen_Ioi
          · simp only [h, false_and]; exact isOpen_empty
      · intro s hs hsT
        exact hsT
  · exact (ray_empty.false r).elim

theorem two_ne (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem edge_eq (hn : 3 ≤ n) (k l : ℤ) (h : edgeOf e hadj k = edgeOf e hadj l) :
    (k : ZMod n) = (l : ZMod n) := by
  have h2 := two_ne hn
  unfold edgeOf at h
  split_ifs at h with h1 h3 h3 <;>
    simp only [Subtype.mk.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  · exact h.1
  · exfalso; apply h2; linear_combination h.2 - h.1
  · exfalso; apply h2; linear_combination h.1 - h.2
  · exact h.2

theorem hmap_inj (hn : 3 ≤ n) (x y : ℝ) (h : hmap e hadj x = hmap e hadj y) :
    ∃ m : ℤ, x - y = m * n := by
  have key : ∀ k l : ℤ, (k : ZMod n) = (l : ZMod n) → Int.fract x = Int.fract y →
      ⌊x⌋ = k → ⌊y⌋ = l → ∃ m : ℤ, x - y = m * n := by
    intro k l hkl hf hk hl
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hkl
    obtain ⟨c, hc⟩ := hkl
    refine ⟨-c, ?_⟩
    rw [floor_eq_of_fract (x := x), floor_eq_of_fract (x := y), hk, hl, hf]
    have : ((l - k : ℤ) : ℝ) = ((n * c : ℤ) : ℝ) := by rw [hc]
    push_cast at this ⊢
    linarith
  unfold hmap at h
  by_cases hx : Int.fract x = 0 <;> by_cases hy : Int.fract y = 0
  · rw [dif_pos hx, dif_pos hy] at h
    simp only [Point.vertex.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact key _ _ h (by rw [hx, hy]) rfl rfl
  · rw [dif_pos hx, dif_neg hy] at h
    simp at h
  · rw [dif_neg hx, dif_pos hy] at h
    simp at h
  · rw [dif_neg hx, dif_neg hy] at h
    simp only [Point.interior.injEq, Subtype.mk.injEq] at h
    obtain ⟨he, hp⟩ := h
    have hkl := edge_eq e hadj hn _ _ he
    refine key _ _ hkl ?_ rfl rfl
    unfold parOf at hp
    rw [hkl] at hp
    split_ifs at hp <;> linarith

theorem vertex_mem (v : V) : ∃ x : ℝ, hmap e hadj x = Point.vertex v := by
  refine ⟨((e.symm v).val : ℝ), ?_⟩
  have h1 : ⌊(((e.symm v).val : ℕ) : ℝ)⌋ = ((e.symm v).val : ℤ) := Int.floor_natCast _
  have h2 : Int.fract (((e.symm v).val : ℕ) : ℝ) = 0 := Int.fract_natCast _
  unfold hmap
  rw [dif_pos h2, h1]
  simp

end HamH1

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs in
theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1.H1 := by
  intro V _ _ G ⟨n, hn, e, hadj⟩
  letI : TopologicalSpace (Point G) := graphEndTopology G
  haveI : NeZero n := ⟨by omega⟩
  haveI : T2Space (Point G) := HamH1.t2
  have hper := HamH1.hmap_periodic e hadj
  let H : AddCircle (n : ℝ) → Point G := hper.lift
  have hHc : Continuous H :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (HamH1.hmap_continuous e hadj)
  have hHi : Function.Injective H := by
    intro a b hab
    induction a using QuotientAddGroup.induction_on with | H x => ?_
    induction b using QuotientAddGroup.induction_on with | H y => ?_
    obtain ⟨m, hm⟩ := HamH1.hmap_inj e hadj hn x y hab
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by rw [zsmul_eq_mul]; linarith⟩
  haveI : Fact (0 < (n : ℝ)) := ⟨by positivity⟩
  refine ⟨Set.range H, ?_, ?_⟩
  · intro v
    obtain ⟨x, hx⟩ := HamH1.vertex_mem e hadj v
    exact ⟨(x : AddCircle (n : ℝ)), hx⟩
  · let E1 : AddCircle (n : ℝ) ≃ₜ Set.range H :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective H hHi) (hHc.subtype_mk _)
    let E2 : AddCircle (2 * Real.pi) ≃ₜ AddCircle (n : ℝ) :=
      AddCircle.homeomorphAddCircle _ _ (by positivity) (by positivity)
    let E3 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
      Homeomorph.subtype Complex.orthonormalBasisOneI.repr.symm.toHomeomorph (fun x => by
        change x ∈ Metric.sphere 0 1 ↔
          Complex.orthonormalBasisOneI.repr.symm x ∈ Metric.sphere (0 : ℂ) 1
        simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map])
    exact ⟨E3.trans (AddCircle.homeomorphCircle'.symm.trans (E2.trans E1))⟩
