import OMAStatements.S_mo_292129

/-!
# A counterexample to MathOverflow 292129, Question 1

The underlying countable space has one distinguished point and one isolated
point for each finite binary string. A neighborhood of the distinguished point
contains cofinitely many entries in cofinitely many rows of every branch.
Adding a limit point for each row gives a sequential extension. The trace space
has only finite compact subsets, hence a countable k-network of singletons.

An embedding into a sequential space with a countable k-network would give a
countable family on the trace that detects accumulation by infinite intersections.
This argument is the Pytkeev-network implication, cf. Banakh, Proposition 1.8,
<https://arxiv.org/abs/1311.1468>. The proof below handles an ambient space
without separation axioms by saturating the set with singleton closures.
A binary-branch diagonal rules out every such countable family on the trace.

Source: <https://mathoverflow.net/questions/292129>.
Credit: @sunidhiashtekar. The branch construction and diagonal were developed
with a second mathematical check by GPT-6.2 Astra.
-/

open Filter Set Topology


namespace Tree292129

/-- The compact-set covering property of a k-network. -/
def CoversCompacts {Y : Type} [TopologicalSpace Y] (N : Set (Set Y)) : Prop :=
  ∀ U : Set Y, IsOpen U → ∀ K : Set Y, IsCompact K → K ⊆ U →
    ∃ F : Set (Set Y), F.Finite ∧ F ⊆ N ∧ K ⊆ ⋃₀ F ∧ ⋃₀ F ⊆ U

/-- An embedded T₁ space inherits this countable Pytkeev network property from any
sequential ambient space with a countable k-network. No T₁ condition on the ambient
space is needed: take the union of singleton closures before extracting a sequence. -/
theorem necessary_network {X Y : Type} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [SequentialSpace Y] {f : X → Y} (hf : IsEmbedding f)
    {N : Set (Set Y)} (hN : N.Countable) (hK : CoversCompacts N) :
    ∃ P : Set (Set X), P.Countable ∧ ∀ p A U, p ∈ closure A → p ∉ A →
      IsOpen U → p ∈ U → ∃ W ∈ P, W ⊆ U ∧ (W ∩ A).Infinite := by
  classical
  refine ⟨(fun V : Set Y => f ⁻¹' V) '' N, hN.image _, ?_⟩
  intro p A U hpA hpn hU hpU
  obtain ⟨V, hv, hVU⟩ := hf.isInducing.isOpen_iff.mp hU
  have hpV : f p ∈ V := by rw [← hVU] at hpU; exact hpU
  let D := V ∩ f '' A
  let E := ⋃ y ∈ D, closure ({y} : Set Y)
  let B := Vᶜ ∪ E
  have hpD : f p ∈ closure D := by
    have hpC := image_closure_subset_closure_image hf.continuous (mem_image_of_mem f hpA)
    apply mem_closure_iff.mpr
    intro W hw hpW
    obtain ⟨z, ⟨hzW, hzV⟩, hzA⟩ := mem_closure_iff.mp hpC (W ∩ V) (hw.inter hv) ⟨hpW, hpV⟩
    exact ⟨z, hzW, hzV, hzA⟩
  have hdE : D ⊆ E := fun y hy => mem_iUnion₂.mpr ⟨y, hy, subset_closure (mem_singleton y)⟩
  have hpnB : f p ∉ B := by
    intro hb
    rcases hb with hn | he
    · exact hn hpV
    · obtain ⟨y, hy, hc⟩ := mem_iUnion₂.mp he
      obtain ⟨x, hxA, rfl⟩ := hy.2
      apply hpn
      have he : p ∈ closure ({x} : Set X) := by
        rwa [hf.closure_eq_preimage_closure_image, image_singleton]
      have he' : p = x := by simpa only [isClosed_singleton.closure_eq, mem_singleton_iff] using he
      exact he'.symm ▸ hxA
  have hnclosed : ¬ IsClosed B := fun h => hpnB
    (closure_minimal (hdE.trans subset_union_right) h hpD)
  have hnseq : ¬ IsSeqClosed B := fun h => hnclosed h.isClosed
  simp only [IsSeqClosed, not_forall] at hnseq
  obtain ⟨b, y, hb, hbt, hy⟩ := hnseq
  have hyV : y ∈ V := by by_contra hn; exact hy (Or.inl hn)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hbt.eventually_mem (hv.mem_nhds hyV))
  have hdata (n : ℕ) : ∃ z ∈ D, b (n + k) ∈ closure ({z} : Set Y) := by
    have hnV := hk (n+k) (by omega)
    obtain ⟨z, hz, hbz⟩ := mem_iUnion₂.mp ((hb (n+k)).resolve_left (fun h => h hnV))
    exact ⟨z, hz, hbz⟩
  choose a ha hba using hdata
  have hsub : Tendsto (fun n : ℕ => b (n+k)) atTop (𝓝 y) :=
    hbt.comp (show StrictMono (fun n : ℕ => n + k) by intro i j h; exact Nat.add_lt_add_right h _).tendsto_atTop
  have hta : Tendsto a atTop (𝓝 y) := by
    apply tendsto_def.mpr
    intro W hW
    obtain ⟨O, hOW, hOo, hyo⟩ := mem_nhds_iff.mp hW
    filter_upwards [hsub.eventually_mem (hOo.mem_nhds hyo)] with n hn
    obtain ⟨z, hzO, hz⟩ := mem_closure_iff.mp (hba n) O hOo hn
    have he : z = a n := hz
    exact hOW (he ▸ hzO)
  have hia : (range a).Infinite := by
    intro hfin
    have hclosed : IsClosed (⋃ z ∈ range a, closure ({z} : Set Y)) :=
      hfin.isClosed_biUnion (fun _ _ => isClosed_closure)
    have hym := hclosed.mem_of_tendsto hta (Eventually.of_forall fun n =>
      mem_iUnion₂.mpr ⟨a n, mem_range_self n, subset_closure (mem_singleton (a n))⟩)
    obtain ⟨z, ⟨n, rfl⟩, hz⟩ := mem_iUnion₂.mp hym
    exact hy (Or.inr (mem_iUnion₂.mpr ⟨a n, ha n, hz⟩))
  obtain ⟨F, hfF, hFN, hcover, hFV⟩ := hK V hv (insert y (range a))
    hta.isCompact_insert_range (insert_subset hyV (by rintro _ ⟨n, rfl⟩; exact (ha n).1))
  have hex : ∃ Z ∈ F, (Z ∩ range a).Infinite := by
    by_contra! h
    apply hia
    apply (hfF.biUnion h).subset
    intro z hz
    obtain ⟨Z, hZF, hzZ⟩ := mem_sUnion.mp (hcover (mem_insert_of_mem y hz))
    exact mem_iUnion₂.mpr ⟨Z, hZF, hzZ, hz⟩
  obtain ⟨Z, hzF, hzInf⟩ := hex
  refine ⟨f ⁻¹' Z, mem_image_of_mem _ (hFN hzF), ?_, ?_⟩
  · intro x hx
    rw [← hVU]
    exact hFV (mem_sUnion_of_mem hx hzF)
  · intro hfin
    apply hzInf
    apply (hfin.image f).subset
    rintro z ⟨hzZ, n, rfl⟩
    obtain ⟨x, hx, he⟩ := (ha n).2
    have hxZ : f x ∈ Z := he.symm ▸ hzZ
    exact ⟨x, ⟨hxZ, hx⟩, he⟩

end Tree292129


namespace Tree292129

abbrev Branch := ℕ → Bool
abbrev Node := List Bool

def node (f : Branch) (n : ℕ) : Node := List.ofFn (fun i : Fin n => f i)

def Good (V : Set Node) : Prop :=
  ∀ g : Branch, ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, node g (Nat.pair i j) ∈ V

@[simp] theorem node_length (f : Branch) (n : ℕ) : (node f n).length = n := by
  simp [node]

theorem node_injective (f : Branch) : Function.Injective (node f) := by
  intro n m h
  simpa using congrArg List.length h

private theorem node_agree {f g : Branch} {n m k : ℕ} (h : node f n = node g m)
    (hk : k < n) : f k = g k := by
  have hn : n = m := by simpa using congrArg List.length h
  subst m
  have he := congrArg (fun s : List Bool => s[k]?) h
  simpa [node, List.getElem?_eq_getElem, hk] using he

private theorem unbounded_hits {B : Set Node} {f : Branch}
    (h : (B ∩ range (node f)).Infinite) (M : ℕ) :
    ∃ m, M ≤ m ∧ node f m ∈ B := by
  by_contra! hn
  apply h
  apply ((finite_Iio M).image (node f)).subset
  rintro _ ⟨hb, m, rfl⟩
  refine ⟨m, ?_, rfl⟩
  exact lt_of_not_ge (fun hm => hn m hm hb)

theorem diagonal (P : Set (Set Node)) (hP : P.Countable) :
    ∃ f : Branch, ∃ V : Set Node, Good V ∧
      ∀ B ∈ P, B ⊆ V → (B ∩ range (node f)).Finite := by
  classical
  obtain ⟨N, hN⟩ := countable_iff_exists_subset_range.mp hP
  let Fits (q : ℕ × Node) (g : Branch) : Prop :=
    node g q.2.length = q.2 ∧ (N q.1 ∩ range (node g)).Infinite
  let rep (q : ℕ × Node) : Branch :=
    if h : ∃ g, Fits q g then h.choose else fun _ => false
  have hrep (q) (h : ∃ g, Fits q g) : Fits q (rep q) := by
    simpa [rep, h] using h.choose_spec
  obtain ⟨f, hf⟩ : ∃ f, ∀ q, rep q ≠ f := by
    refine ⟨fun n => !(rep ((Encodable.decode n).getD (0, [])) n), ?_⟩
    intro q he
    have h := congrFun he (Encodable.encode q)
    simp at h
  let I := {i : ℕ // (N i ∩ range (node f)).Infinite}
  have pick (i : I) : ∃ w : Node, w ∈ N i ∧ w ∉ range (node f) ∧
      ∀ (g : Branch) (m : ℕ), node g m = w → ∀ k < i.val, g k = f k := by
    let q : ℕ × Node := (i.val, node f i.val)
    have hr : Fits q (rep q) := hrep q ⟨f, by simp [Fits, q, i.property]⟩
    obtain ⟨d, hd⟩ : ∃ d, rep q d ≠ f d := by
      by_contra! he
      exact hf q (funext he)
    obtain ⟨m, hm, hB⟩ := unbounded_hits hr.2 (max i.val (d+1))
    refine ⟨node (rep q) m, hB, ?_, ?_⟩
    · rintro ⟨l, hl⟩
      exact hd (node_agree hl.symm (by omega))
    · intro g l hl k hk
      have hprefix : node (rep q) i.val = node f i.val := by
        simpa [q] using hr.1
      exact (node_agree hl.symm (by omega)).symm.trans (node_agree hprefix hk)
  choose w hwN hwoff hwprefix using pick
  let V : Set Node := (range w)ᶜ
  refine ⟨f, V, ?_, ?_⟩
  · intro g
    by_cases hgf : g = f
    · subst g
      exact Eventually.of_forall fun i => Eventually.of_forall fun j hi => by
        obtain ⟨r, hr⟩ := hi
        exact hwoff r ⟨_, hr.symm⟩
    · obtain ⟨d, hd⟩ : ∃ d, g d ≠ f d := by
        by_contra! he
        exact hgf (funext he)
      let small : Set I := {r | r.val ≤ d}
      have hs : small.Finite := (finite_Iic d).preimage Subtype.val_injective.injOn
      obtain ⟨M, hM⟩ := (hs.image (fun r => (w r).length)).bddAbove
      apply Eventually.of_forall
      intro i
      filter_upwards [eventually_gt_atTop M] with j hj
      rintro ⟨r, hr⟩
      by_cases hrd : r.val ≤ d
      · have hb := hM (show (w r).length ∈ (fun r => (w r).length) '' small from
            ⟨r, hrd, rfl⟩)
        rw [hr, node_length] at hb
        exact (not_lt_of_ge hb) (hj.trans_le (Nat.right_le_pair _ _))
      · exact hd (hwprefix r g _ hr.symm d (by omega))
  · intro B hB hBV
    obtain ⟨i, rfl⟩ := hN hB
    by_contra hi
    let r : I := ⟨i, hi⟩
    exact hBV (hwN r) ⟨r, rfl⟩

end Tree292129


namespace Tree292129
private theorem good_mono {U V : Set Node} (hU : Good U) (h : U ⊆ V) : Good V :=
  fun g => (hU g).mono fun _ hi => hi.mono fun _ hj => h hj

private theorem good_inter {U V : Set Node} (hu : Good U) (hv : Good V) : Good (U ∩ V) :=
  fun g => ((hu g).and (hv g)).mono fun _ h => h.1.and h.2

/-- The limit point is `base`; every finite binary string is an isolated point. -/
inductive Points where
  | base
  | tip (s : Node)
  deriving DecidableEq

open Points (base tip)

def leafBasic (U : Set Points) : Set Node := {s | tip s ∈ U}

instance pointsTopology : TopologicalSpace Points where
  IsOpen U := base ∈ U → Good (leafBasic U)
  isOpen_univ := fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial
  isOpen_inter := fun _ _ hu hv hp => good_inter (hu hp.1) (hv hp.2)
  isOpen_sUnion := by
    intro F hF hp
    obtain ⟨U, hu, hpU⟩ := mem_sUnion.mp hp
    exact good_mono (hF U hu hpU) (fun _ hs => mem_sUnion_of_mem hs hu)

theorem points_open (U : Set Points) : IsOpen U ↔ base ∈ U → Good (leafBasic U) := Iff.rfl

theorem leaf_open (s : Node) : IsOpen ({tip s} : Set Points) :=
  (points_open _).mpr (by intro h; cases (show base = tip s from h))

/-- A row is an intermediate limit of leaves; the rows in a single branch converge
 to the common root. The topology is generated by these convergences. -/
def Host := Points ⊕ (Branch × ℕ)

def incl (x : Points) : Host := Sum.inl x

def row (g : Branch) (i : ℕ) : Host := Sum.inr (g,i)

def root : Host := incl base

def rowsOpen (U : Set Host) : Prop :=
  (root ∈ U → ∀ g : Branch, ∀ᶠ i : ℕ in atTop, row g i ∈ U) ∧
  (∀ g : Branch, ∀ i : ℕ, row g i ∈ U →
    ∀ᶠ j : ℕ in atTop, incl (tip (node g (Nat.pair i j))) ∈ U)

instance hostTopology : TopologicalSpace Host where
  IsOpen := rowsOpen
  isOpen_univ := ⟨fun _ _ => Eventually.of_forall fun _ => trivial,
    fun _ _ _ => Eventually.of_forall fun _ => trivial⟩
  isOpen_inter := fun _ _ hu hv =>
    ⟨fun hp g => (hu.1 hp.1 g).and (hv.1 hp.2 g),
      fun g i hi => (hu.2 g i hi.1).and (hv.2 g i hi.2)⟩
  isOpen_sUnion := by
    intro F hF
    refine ⟨?_, ?_⟩
    · intro hp g
      obtain ⟨U, hU, hpU⟩ := mem_sUnion.mp hp
      exact ((hF U hU).1 hpU g).mono fun _ hi => mem_sUnion_of_mem hi hU
    · intro g i hi
      obtain ⟨U, hU, hiU⟩ := mem_sUnion.mp hi
      exact ((hF U hU).2 g i hiU).mono fun _ hj => mem_sUnion_of_mem hj hU

theorem host_open (U : Set Host) : IsOpen U ↔ rowsOpen U := Iff.rfl

private theorem tendsto_of_open {Y : Type} [TopologicalSpace Y] (u : ℕ → Y) (y : Y)
    (h : ∀ U : Set Y, IsOpen U → y ∈ U → ∀ᶠ n : ℕ in atTop, u n ∈ U) :
    Tendsto u atTop (𝓝 y) := by
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨U, hUV, ho, hy⟩ := mem_nhds_iff.mp hV
  exact (h U ho hy).mono (fun _ hn => hUV hn)

private theorem rows_tendsto (g : Branch) : Tendsto (row g) atTop (𝓝 root) :=
  tendsto_of_open _ _ fun U hU hr => ((host_open U).mp hU).1 hr g

private theorem leaves_tendsto (g : Branch) (i : ℕ) :
    Tendsto (fun j : ℕ => incl (tip (node g (Nat.pair i j)))) atTop (𝓝 (row g i)) :=
  tendsto_of_open _ _ fun U hU hr => ((host_open U).mp hU).2 g i hr

private theorem closed_avoids_tail {Y : Type} [TopologicalSpace Y] {C : Set Y}
    (hC : IsSeqClosed C) {u : ℕ → Y} {x : Y} (ht : Tendsto u atTop (𝓝 x)) (hx : x ∉ C) :
    ∀ᶠ n : ℕ in atTop, u n ∈ Cᶜ := by
  by_contra h
  have hf : ∃ᶠ n : ℕ in atTop, u n ∈ C := by simpa only [mem_compl_iff, not_not] using not_eventually.mp h
  obtain ⟨a, ha, haC⟩ := extraction_of_frequently_atTop hf
  exact hx (hC haC (ht.comp ha.tendsto_atTop))

instance hostSequential : SequentialSpace Host where
  isClosed_of_seq C hC := isOpen_compl_iff.mp <| (host_open Cᶜ).mpr
    ⟨fun hr g => closed_avoids_tail hC (rows_tendsto g) hr,
      fun g i hi => closed_avoids_tail hC (leaves_tendsto g i) hi⟩

def liftOpen (U : Set Points) : Set Host := {y | match y with
  | Sum.inl x => x ∈ U
  | Sum.inr (g,i) => ∀ᶠ j : ℕ in atTop, tip (node g (Nat.pair i j)) ∈ U}

theorem incl_embedding : IsEmbedding incl := by
  refine ⟨⟨?_⟩, Sum.inl_injective⟩
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    apply isOpen_induced_iff.mpr
    refine ⟨liftOpen U, (host_open _).mpr ?_, rfl⟩
    exact ⟨fun hp => (points_open _).mp hU hp, fun _ _ hi => hi⟩
  · intro hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    apply (points_open _).mpr
    intro hp g
    have hVV := (host_open V).mp hV
    exact (hVV.1 hp g).mono (fun i hi => hVV.2 g i hi)

instance pointsCountable : Countable Points := by
  let code : Points → Option Node := fun x => match x with
    | base => none
    | tip s => some s
  have hinj : Function.Injective code := by
    intro x y h
    cases x <;> cases y <;> simp_all [code]
  exact hinj.countable

instance pointsT1 : T1Space Points where
  t1 x := by
    apply isOpen_compl_iff.mp
    apply (points_open _).mpr
    cases x with
    | base => exact fun h => False.elim (h rfl)
    | tip s =>
      intro _ g
      apply Eventually.of_forall
      intro i
      apply eventually_atTop.mpr
      refine ⟨s.length+1, ?_⟩
      intro j hj he
      have hs : node g (Nat.pair i j) = s := Points.tip.inj he
      have hl : (node g (Nat.pair i j)).length = Nat.pair i j := by simp [node]
      have hbound := Nat.right_le_pair i j
      rw [hs] at hl
      omega

theorem branch_closure (f : Branch) : base ∈ closure (tip '' range (node f)) := by
  apply mem_closure_iff.mpr
  intro U hU hp
  have hg : Good (leafBasic U) := (points_open _).mp hU hp
  obtain ⟨i, hi⟩ := (hg f).exists
  obtain ⟨j, hj⟩ := hi.exists
  exact ⟨tip (node f (Nat.pair i j)), hj, mem_image_of_mem _ (mem_range_self _)⟩

end Tree292129


namespace Tree292129

open Points (base tip)

private def nodeRow (s : Node) : ℕ := (Nat.unpair s.length).1

@[simp] private theorem nodeRow_node (g : Branch) (i j : ℕ) :
    nodeRow (node g (Nat.pair i j)) = i := by simp [nodeRow, Nat.unpair_pair]

/-- Every infinite set of leaves has an infinite subset that can be excluded from
a root neighborhood. Use an infinite row when one exists, and the whole set otherwise. -/
private theorem small_subset (A : Set Node) (hA : A.Infinite) :
    ∃ H : Set Node, H ⊆ A ∧ H.Infinite ∧ Good Hᶜ := by
  classical
  by_cases h : ∃ i : ℕ, (A ∩ {s | nodeRow s = i}).Infinite
  · obtain ⟨k, hk⟩ := h
    refine ⟨A ∩ {s | nodeRow s = k}, inter_subset_left, hk, ?_⟩
    intro g
    filter_upwards [eventually_gt_atTop k] with i hi
    exact Eventually.of_forall fun j hj => hi.ne' (by simpa using hj.2)
  · push Not at h
    refine ⟨A, Subset.rfl, hA, ?_⟩
    intro g
    apply Eventually.of_forall
    intro i
    let u : ℕ → Node := fun j => node g (Nat.pair i j)
    have hinj : Function.Injective u := (node_injective g).comp fun a b hab => (Nat.pair_eq_pair.mp hab).2
    have hf : (u ⁻¹' (A ∩ {s | nodeRow s = i})).Finite := (h i).preimage hinj.injOn
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hf.compl_mem_cofinite] with j hj
    intro hjA
    exact hj ⟨hjA, nodeRow_node g i j⟩

private theorem points_compact_finite {K : Set Points} (hK : IsCompact K) : K.Finite := by
  classical
  by_contra hInf
  have hl : (leafBasic K).Infinite := by
    intro h
    have hs : (({base} : Set Points) ∪ tip '' leafBasic K).Finite :=
      (finite_singleton base).union (h.image _)
    apply hInf (hs.subset ?_)
    intro x hx
    cases x with
    | base => exact Or.inl rfl
    | tip s => exact Or.inr ⟨s, hx, rfl⟩
  obtain ⟨H, hH, hi, hg⟩ := small_subset (leafBasic K) hl
  let L : Set Points := tip '' H
  have hLK : L ⊆ K := by rintro _ ⟨s, hs, rfl⟩; exact hH hs
  have hLc : IsClosed L := by
    apply isOpen_compl_iff.mp
    apply (points_open _).mpr
    intro _
    apply good_mono hg
    intro s hs hn
    obtain ⟨t, ht, he⟩ := hn
    exact hs ((Points.tip.inj he) ▸ ht)
  have hd : IsDiscrete L := by
    apply IsDiscrete.of_nhdsWithin
    rintro _ ⟨s, hs, rfl⟩
    rw [← (isOpen_singleton_iff_nhds_eq_pure _).mp (leaf_open s)]
    exact nhdsWithin_le_nhds
  have hcompact := hK.inter_right hLc
  rw [inter_eq_right.mpr hLK] at hcompact
  exact (hi.image (fun _ _ _ _ e => Points.tip.inj e)) (hcompact.finite hd)

private theorem points_k_network :
    ∃ N : Set (Set Points), N.Countable ∧ CoversCompacts N := by
  refine ⟨range (fun x : Points => ({x} : Set Points)), countable_range _, ?_⟩
  intro U _ K hK hKU
  let F := (fun x : Points => ({x} : Set Points)) '' K
  have hcover : ⋃₀ F = K := by ext x; simp [F]
  exact ⟨F, (points_compact_finite hK).image _, image_subset_range _ _,
    hcover.ge, hcover.le.trans hKU⟩

/-- The binary-branch space cannot embed in a sequential space with a countable k-network. -/
theorem no_countable_network_embedding {Y : Type} [TopologicalSpace Y] [SequentialSpace Y]
    (f : Points → Y) (hf : IsEmbedding f) {N : Set (Set Y)}
    (hN : N.Countable) (hK : CoversCompacts N) : False := by
  obtain ⟨P, hP, hp⟩ := necessary_network hf hN hK
  let Q : Set (Set Node) := leafBasic '' P
  obtain ⟨g, V, hV, hdiag⟩ := diagonal Q (hP.image _)
  let U : Set Points := insert base (tip '' V)
  have hu : leafBasic U = V := by ext s; simp [leafBasic, U]
  have hU : IsOpen U := (points_open _).mpr fun _ => hu.symm ▸ hV
  let A : Set Points := tip '' range (node g)
  have hnot : base ∉ A := by simp [A]
  obtain ⟨W, hW, hWU, hInf⟩ := hp base A U (branch_closure g) hnot hU (mem_insert _ _)
  have hQV : leafBasic W ⊆ V := by
    rw [← hu]
    exact fun _ hs => hWU hs
  have hfin : (leafBasic W ∩ range (node g)).Finite :=
    hdiag _ (mem_image_of_mem _ hW) hQV
  apply hInf
  apply (hfin.image tip).subset
  rintro _ ⟨hsW, s, hs, rfl⟩
  exact ⟨s, ⟨hsW, hs⟩, rfl⟩

end Tree292129

/-- MathOverflow 292129, Question 1 has a negative answer. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292129.main) := by
  intro h
  have hs : OMA.S_mo_292129.IsSubsequential Tree292129.Points :=
    ⟨Tree292129.Host, Tree292129.hostTopology, Tree292129.hostSequential,
      Tree292129.incl, Tree292129.incl_embedding⟩
  have hk : OMA.S_mo_292129.HasCountableKNetwork Tree292129.Points :=
    Tree292129.points_k_network
  obtain ⟨Y, hY, hseq, hN, f, hf⟩ := h Tree292129.Points hs hk
  obtain ⟨N, hcount, hcover⟩ := hN
  exact @Tree292129.no_countable_network_embedding Y hY hseq f hf N hcount hcover

