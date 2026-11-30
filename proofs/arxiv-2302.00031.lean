import OMAStatements.S_arxiv_2302_00031

namespace BB
open Classical
open OMA.S_arxiv_2302_00031

section generic
variable {W : Type} [Fintype W]

/-- edges of `H` with exactly one endpoint in `A` -/
noncomputable def bd (H : SimpleGraph W) (A : Finset W) : Finset (Sym2 W) :=
  Finset.univ.filter (fun e => e ∈ H.edgeSet ∧ ∃ a ∈ A, ∃ b, b ∉ A ∧ e = s(a, b))

/-- union of the boundaries of a collection of cuts -/
noncomputable def bdU (H : SimpleGraph W) (𝒜 : Finset (Finset W)) : Finset (Sym2 W) :=
  𝒜.biUnion (bd H)

/-- all cuts `A ⊆ R` with `a ∈ A`, `b ∉ A` -/
noncomputable def cuts (R : Finset W) (a b : W) : Finset (Finset W) :=
  R.powerset.filter (fun A => a ∈ A ∧ b ∉ A)

/-- nonempty collections of cuts -/
noncomputable def colls (R : Finset W) (a b : W) : Finset (Finset (Finset W)) :=
  (cuts R a b).powerset.filter (fun 𝒜 => 𝒜.Nonempty)

/-- the inclusion-exclusion term of a collection -/
noncomputable def term (H : SimpleGraph W) (q : Sym2 W → ℝ) (𝒜 : Finset (Finset W)) : ℝ :=
  (-1 : ℝ) ^ (𝒜.card + 1) * ∏ e ∈ bdU H 𝒜, q e

lemma bb_one_sub {ι : Type} (s : Finset ι) (P : ι → Prop) :
    (if ∃ i ∈ s, P i then (1:ℝ) else 0) =
      ∑ t ∈ s.powerset.filter (fun t => t.Nonempty),
        (-1 : ℝ) ^ (t.card + 1) * (if ∀ i ∈ t, P i then 1 else 0) := by
  have h1 : ∏ i ∈ s, ((-(if P i then (1:ℝ) else 0)) + 1) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, (-(if P i then (1:ℝ) else 0))) * ∏ i ∈ s \ t, (1:ℝ) :=
    Finset.prod_add _ _ s
  have h2 : ∀ t : Finset ι, (∏ i ∈ t, (-(if P i then (1:ℝ) else 0))) * ∏ i ∈ s \ t, (1:ℝ) =
      (-1:ℝ) ^ t.card * (if ∀ i ∈ t, P i then 1 else 0) := by
    intro t
    rw [Finset.prod_neg, Finset.prod_boole, Finset.prod_const_one, mul_one]
  have h3 : ∏ i ∈ s, ((-(if P i then (1:ℝ) else 0)) + 1) =
      if ∀ i ∈ s, ¬ P i then 1 else 0 := by
    rw [← Finset.prod_boole]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : P i <;> simp [h]
  have h4 : s.powerset.filter (fun t => ¬ t.Nonempty) = {∅} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    constructor
    · intro h
      exact h.2
    · intro h
      subst h
      exact ⟨Finset.empty_subset _, rfl⟩
  have h5 := Finset.sum_filter_add_sum_filter_not s.powerset (fun t => t.Nonempty)
    (fun t => (-1:ℝ) ^ t.card * (if ∀ i ∈ t, P i then 1 else 0))
  rw [h4, Finset.sum_singleton] at h5
  simp only [Finset.card_empty, pow_zero, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, if_true, one_mul] at h5
  rw [Finset.sum_congr rfl (fun t _ => h2 t)] at h1
  rw [h3, ← h5] at h1
  have h6 : ∑ t ∈ s.powerset.filter (fun t => t.Nonempty),
        (-1 : ℝ) ^ (t.card + 1) * (if ∀ i ∈ t, P i then 1 else 0)
      = - ∑ t ∈ s.powerset.filter (fun t => t.Nonempty),
        (-1 : ℝ) ^ t.card * (if ∀ i ∈ t, P i then 1 else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [h6]
  by_cases hex : ∃ i ∈ s, P i
  · have hn : ¬ ∀ i ∈ s, ¬ P i := by
      intro h
      obtain ⟨i, hi, hp⟩ := hex
      exact h i hi hp
    rw [if_pos hex]
    rw [if_neg hn] at h1
    linarith
  · have hn : ∀ i ∈ s, ¬ P i := by
      intro i hi hp
      exact hex ⟨i, hi, hp⟩
    rw [if_neg hex]
    rw [if_pos hn] at h1
    linarith

lemma bb_wsum (p : Sym2 W → ℝ) (E X : Finset (Sym2 W)) (hX : X ⊆ E) :
    ∑ S ∈ E.powerset, (if Disjoint X S then (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) else 0)
      = ∏ e ∈ X, (1 - p e) := by
  rw [← Finset.sum_filter]
  have hf : E.powerset.filter (fun S => Disjoint X S) = (E \ X).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    rw [disjoint_comm]
  rw [hf]
  have h1 : ∀ S ∈ (E \ X).powerset, (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e)
      = ((∏ e ∈ S, p e) * ∏ e ∈ (E \ X) \ S, (1 - p e)) * ∏ e ∈ X, (1 - p e) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hXS : X ⊆ E \ S := by
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨hX hx, fun h => (Finset.mem_sdiff.mp (hS h)).2 hx⟩
    rw [mul_assoc, ← Finset.prod_sdiff hXS,
      show (E \ S) \ X = (E \ X) \ S from sdiff_right_comm _ _ _]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.prod_add]
  simp

lemma bb_cut (H : SimpleGraph W) (E : Finset (Sym2 W)) (hE : ∀ e, e ∈ E ↔ e ∈ H.edgeSet)
    (R : Finset W) (a b : W) (haR : a ∈ R)
    (hcl : ∀ x y, H.Adj x y → x ∈ R → y ∈ R) (S : Finset (Sym2 W)) (hS : S ⊆ E) :
    ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a b ↔
      ∃ A ∈ cuts R a b, Disjoint (bd H A) S := by
  have hadj : ∀ x y, (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Adj x y →
      s(x, y) ∈ S ∧ H.Adj x y := by
    intro x y h
    rw [SimpleGraph.fromEdgeSet_adj] at h
    have h1 : s(x, y) ∈ S := h.1
    exact ⟨h1, (SimpleGraph.mem_edgeSet H).mp ((hE _).mp (hS h1))⟩
  constructor
  · intro hnr
    refine ⟨Finset.univ.filter
      (fun x => (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a x), ?_, ?_⟩
    · simp only [cuts, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      refine ⟨?_, SimpleGraph.Reachable.refl a, hnr⟩
      intro x hx
      rw [Finset.mem_filter] at hx
      have hrt := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hx.2
      clear hx
      induction hrt with
      | refl => exact haR
      | tail _ hyz ih => exact hcl _ _ (hadj _ _ hyz).2 ih
    · rw [Finset.disjoint_left]
      intro e he heS
      simp only [bd, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨heH, x, hx, y, hy, rfl⟩ := he
      try simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      apply hy
      apply hx.trans
      apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨heS, ((SimpleGraph.mem_edgeSet H).mp heH).ne⟩
  · rintro ⟨A, hA, hdis⟩ hr
    simp only [cuts, Finset.mem_filter, Finset.mem_powerset] at hA
    obtain ⟨_, haA, hbA⟩ := hA
    apply hbA
    have hrt := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hr
    clear hr hbA
    induction hrt with
    | refl => exact haA
    | @tail y z _ hyz ih =>
      by_contra hz
      obtain ⟨h1, h2⟩ := hadj _ _ hyz
      have hm : s(y, z) ∈ bd H A := by
        simp only [bd, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(SimpleGraph.mem_edgeSet H).mpr h2, y, ih, z, hz, rfl⟩
      exact Finset.disjoint_left.mp hdis hm h1

lemma bb_main (H : SimpleGraph W) (p : Sym2 W → ℝ) (E : Finset (Sym2 W))
    (hE : ∀ e, e ∈ E ↔ e ∈ H.edgeSet) (R : Finset W) (a b : W) (haR : a ∈ R)
    (hcl : ∀ x y, H.Adj x y → x ∈ R → y ∈ R) :
    1 - ∑ S ∈ E.powerset,
      (if (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a b then
        (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) else 0)
      = ∑ 𝒜 ∈ colls R a b, term H (fun e => 1 - p e) 𝒜 := by
  have htot : ∑ S ∈ E.powerset, (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) = 1 := by
    rw [← Finset.prod_add]
    simp
  have e1 : (1:ℝ) - ∑ S ∈ E.powerset,
      (if (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a b then
        (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) else 0)
      = ∑ S ∈ E.powerset, ((∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) -
      (if (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a b then
        (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) else 0)) := by
    rw [Finset.sum_sub_distrib, htot]
  have hsum : ∀ S ∈ E.powerset, ((∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) -
      (if (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a b then
        (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) else 0)) =
      ∑ 𝒜 ∈ colls R a b, (-1 : ℝ) ^ (𝒜.card + 1) *
        (if Disjoint (bdU H 𝒜) S then (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) else 0) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have h1 := bb_one_sub (cuts R a b) (fun A => Disjoint (bd H A) S)
    have h2 : ∀ 𝒜 : Finset (Finset W),
        (if Disjoint (bdU H 𝒜) S then (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) else 0) =
        (if ∀ A ∈ 𝒜, Disjoint (bd H A) S then (1:ℝ) else 0) *
          ((∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e)) := by
      intro 𝒜
      have hd : Disjoint (bdU H 𝒜) S ↔ ∀ A ∈ 𝒜, Disjoint (bd H A) S :=
        Finset.disjoint_biUnion_left _ _ _
      by_cases hc : ∀ A ∈ 𝒜, Disjoint (bd H A) S
      · rw [if_pos (hd.mpr hc), if_pos hc, one_mul]
      · rw [if_neg (fun h => hc (hd.mp h)), if_neg hc, zero_mul]
    have h3 : ((∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) -
        (if (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a b then
          (∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e) else 0)) =
        (if ∃ A ∈ cuts R a b, Disjoint (bd H A) S then (1:ℝ) else 0) *
          ((∏ e ∈ S, p e) * ∏ e ∈ E \ S, (1 - p e)) := by
      by_cases hr : (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a b
      · have hn : ¬ ∃ A ∈ cuts R a b, Disjoint (bd H A) S :=
          fun h => ((bb_cut H E hE R a b haR hcl S hS).mpr h) hr
        rw [if_pos hr, if_neg hn]
        ring
      · have hn : ∃ A ∈ cuts R a b, Disjoint (bd H A) S :=
          (bb_cut H E hE R a b haR hcl S hS).mp hr
        rw [if_neg hr, if_pos hn]
        ring
    have h1' : (if ∃ A ∈ cuts R a b, Disjoint (bd H A) S then (1:ℝ) else 0) =
        ∑ t ∈ colls R a b, (-1:ℝ) ^ (t.card + 1) *
          (if ∀ i ∈ t, Disjoint (bd H i) S then (1:ℝ) else 0) := by
      rw [colls]
      convert h1
    rw [h3, h1', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro 𝒜 _
    rw [h2, mul_assoc]
  have hbd : ∀ 𝒜, bdU H 𝒜 ⊆ E := by
    intro 𝒜 e he
    simp only [bdU, Finset.mem_biUnion, bd, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    obtain ⟨_, _, h, _⟩ := he
    exact (hE e).mpr h
  rw [e1, Finset.sum_congr rfl hsum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro 𝒜 _
  rw [← Finset.mul_sum, bb_wsum p E _ (hbd 𝒜)]
  rfl

/-- (PART 1, probability) inclusion-exclusion over cuts. `R` contains the component of `a`. -/
lemma ie (H : SimpleGraph W) (p : Sym2 W → ℝ) (R : Finset W) (a b : W) (haR : a ∈ R)
    (hcl : ∀ x y, H.Adj x y → x ∈ R → y ∈ R) :
    1 - twoPoint H p a b = ∑ 𝒜 ∈ colls R a b, term H (fun e => 1 - p e) 𝒜 := by
  unfold twoPoint
  refine bb_main H p _ ?_ R a b haR hcl
  intro e
  exact SimpleGraph.mem_edgeFinset


end generic

section bunkbed
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- the bunkbed graph -/
abbrev HH : SimpleGraph (V × Bool) := G □ (⊤ : SimpleGraph Bool)

/-- vertices x of G such that exactly one of the two copies lies in A -/
noncomputable def supp (A : Finset (V × Bool)) : Finset V :=
  Finset.univ.filter (fun x => ((x, false) ∈ A) ≠ ((x, true) ∈ A))

noncomputable def suppU (𝒜 : Finset (Finset (V × Bool))) : Finset V := 𝒜.biUnion supp

/-- adjacency inside the vertex set S -/
def adjIn (S : Finset V) (x y : V) : Prop := G.Adj x y ∧ x ∈ S ∧ y ∈ S

/-- u and v are joined by a path of G all of whose vertices lie in S -/
def conn (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ Relation.ReflTransGen (adjIn G S) u v

/-- the vertices of S reachable from v inside S (empty if v is not in S) -/
noncomputable def Kset (S : Finset V) (v : V) : Finset V :=
  Finset.univ.filter (fun x => x ∈ S ∧ Relation.ReflTransGen (adjIn G S) v x)

/-- the set `{x_- : x ∈ K}` (minus copy is `false`) -/
noncomputable def Bset (K : Finset V) : Finset (V × Bool) :=
  K.image (fun x => (x, false))

/-- all vertices of the component of u (both copies) -/
noncomputable def Rset (u : V) : Finset (V × Bool) :=
  Finset.univ.filter (fun w => G.Reachable u w.1)

/-! PART 3 helpers.
  Standalone injection helper (reusable for dom_strict; copy it with its helpers below):

  lemma iota_exists (q : Sym2 (V × Bool) → ℝ)
      (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
      (v : V) (𝒜 : Finset (Finset (V × Bool))) :
      ∃ ι : Sym2 (V × Bool) → Sym2 (V × Bool),
        (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), ι e ∈ bdU (HH G) 𝒜) ∧
        Set.InjOn ι (bd (HH G) (Bset (Kset G (suppU 𝒜) v)) : Set (Sym2 (V × Bool))) ∧
        (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), q (ι e) = q e) ∧
        (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)),
          (∃ x ∈ Kset G (suppU 𝒜) v, ι e = s((x, false), (x, true))) ∨
          (∃ x y t, x ∈ Kset G (suppU 𝒜) v ∧ y ∉ Kset G (suppU 𝒜) v ∧ G.Adj x y ∧
            ι e = s((x, t), (y, t))))
-/

lemma mem_Kset (S : Finset V) (v x : V) :
    x ∈ Kset G S v ↔ x ∈ S ∧ Relation.ReflTransGen (adjIn G S) v x := by
  simp [Kset]

lemma rtg_symm (S : Finset V) {a b : V} (h : Relation.ReflTransGen (adjIn G S) a b) :
    Relation.ReflTransGen (adjIn G S) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih

lemma rtg_mem (S : Finset V) {a b : V} (h : Relation.ReflTransGen (adjIn G S) a b)
    (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.2

lemma rtg_reach (S : Finset V) {a b : V} (h : Relation.ReflTransGen (adjIn G S) a b) :
    G.Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih => exact ih.trans hbc.1.reachable

lemma K_closed (S : Finset V) (v : V) (A : Finset (V × Bool)) (hA : supp A ⊆ S) (x y : V)
    (hxy : G.Adj x y) (hx : x ∈ Kset G S v) (hy : y ∉ Kset G S v) :
    ((y, false) ∈ A ↔ (y, true) ∈ A) := by
  rw [mem_Kset] at hx hy
  have hyS : y ∉ S := fun hyS => hy ⟨hyS, hx.2.tail ⟨hxy, hx.1, hyS⟩⟩
  have h2 : y ∉ supp A := fun h => hyS (hA h)
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at h2
  exact Iff.of_eq h2

lemma mem_supp (A : Finset (V × Bool)) (x : V) :
    x ∈ supp A ↔ ¬ ((x, false) ∈ A ↔ (x, true) ∈ A) := by
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, eq_iff_iff]

lemma mem_Bset (K : Finset V) (x : V) (c : Bool) : (x, c) ∈ Bset K ↔ c = false ∧ x ∈ K := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
    simp only [Prod.mk.injEq] at hyx
    obtain ⟨rfl, rfl⟩ := hyx
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact Finset.mem_image.2 ⟨x, hx, rfl⟩

lemma supp_Bset (K : Finset V) : supp (Bset K) = K := by
  ext x
  rw [mem_supp, mem_Bset, mem_Bset]
  by_cases hx : x ∈ K <;> simp [hx]

lemma mem_bd' {W : Type} [Fintype W] (H : SimpleGraph W) (A : Finset W) (a b : W) :
    s(a, b) ∈ bd H A ↔ H.Adj a b ∧ ((a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A)) := by
  simp only [bd, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, c, hc, d, hd, he⟩
    refine ⟨hadj, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hc, hd⟩
    · exact Or.inr ⟨hc, hd⟩
  · rintro ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact ⟨hadj, a, ha, b, hb, rfl⟩
    · exact ⟨hadj, b, hb, a, ha, Sym2.eq_swap⟩

lemma bd_edge {W : Type} [Fintype W] (H : SimpleGraph W) (A : Finset W) (e : Sym2 W)
    (h : e ∈ bd H A) : e ∈ H.edgeSet :=
  (Finset.mem_filter.1 h).2.1

lemma bdU_edge {W : Type} [Fintype W] (H : SimpleGraph W) (𝒜 : Finset (Finset W))
    (e : Sym2 W) (h : e ∈ bdU H 𝒜) : e ∈ H.edgeSet := by
  simp only [bdU, Finset.mem_biUnion] at h
  obtain ⟨A, -, hA⟩ := h
  exact bd_edge H A e hA

noncomputable def rhoF (K : Finset V) (a b : V × Bool) : Sym2 (V × Bool) :=
  if a.2 = b.2 ∧ (a.1 ∈ K ∨ b.1 ∈ K) then s((a.1, !a.2), (b.1, !b.2)) else s(a, b)

lemma rhoF_symm (K : Finset V) (a b : V × Bool) : rhoF K a b = rhoF K b a := by
  unfold rhoF
  by_cases h : a.2 = b.2 ∧ (a.1 ∈ K ∨ b.1 ∈ K)
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
    exact Sym2.eq_swap
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
    exact Sym2.eq_swap

noncomputable def rho (K : Finset V) : Sym2 (V × Bool) → Sym2 (V × Bool) :=
  Sym2.lift ⟨rhoF K, rhoF_symm K⟩

lemma rho_mk' (K : Finset V) (x y : V) (c d : Bool) :
    rho K s((x, c), (y, d)) =
      if c = d ∧ (x ∈ K ∨ y ∈ K) then s((x, !c), (y, !d)) else s((x, c), (y, d)) := rfl

lemma rho_rho (K : Finset V) (e : Sym2 (V × Bool)) : rho K (rho K e) = e := by
  induction e using Sym2.ind with
  | h a b =>
    rcases a with ⟨x, c⟩
    rcases b with ⟨y, d⟩
    by_cases h : c = d ∧ (x ∈ K ∨ y ∈ K)
    · obtain ⟨rfl, hK⟩ := h
      rw [rho_mk' K x y c c, if_pos (show c = c ∧ (x ∈ K ∨ y ∈ K) from ⟨rfl, hK⟩),
        rho_mk' K x y (!c) (!c), if_pos (show (!c) = (!c) ∧ (x ∈ K ∨ y ∈ K) from ⟨rfl, hK⟩),
        Bool.not_not]
    · rw [rho_mk' K x y c d, if_neg h, rho_mk' K x y c d, if_neg h]

lemma q_rho (q : Sym2 (V × Bool) → ℝ)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (K : Finset V) (e : Sym2 (V × Bool)) (he : e ∈ (HH G).edgeSet) : q (rho K e) = q e := by
  induction e using Sym2.ind with
  | h a b =>
    rcases a with ⟨x, c⟩
    rcases b with ⟨y, d⟩
    rw [rho_mk']
    by_cases h : c = d ∧ (x ∈ K ∨ y ∈ K)
    · rw [if_pos h]
      obtain ⟨rfl, -⟩ := h
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.boxProd_adj] at he
      have hxy : G.Adj x y := by
        rcases he with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · simp at h1
      cases c
      · exact hsymm x y hxy
      · exact (hsymm x y hxy).symm
    · rw [if_neg h]

noncomputable def flipV (K : Finset V) (w : V × Bool) : V × Bool :=
  (w.1, if w.1 ∈ K then !w.2 else w.2)

lemma flipV_flipV (K : Finset V) (w : V × Bool) : flipV K (flipV K w) = w := by
  rcases w with ⟨x, c⟩
  by_cases h : x ∈ K <;> simp [flipV, h]

noncomputable def tauA (K : Finset V) (A : Finset (V × Bool)) : Finset (V × Bool) :=
  A.image (flipV K)

lemma mem_tauA (K : Finset V) (A : Finset (V × Bool)) (w : V × Bool) :
    w ∈ tauA K A ↔ flipV K w ∈ A := by
  unfold tauA
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    rwa [flipV_flipV]
  · intro h
    exact Finset.mem_image.2 ⟨_, h, flipV_flipV K w⟩

lemma mem_tauA' (K : Finset V) (A : Finset (V × Bool)) (x : V) (c : Bool) :
    (x, c) ∈ tauA K A ↔ (x, if x ∈ K then !c else c) ∈ A := mem_tauA K A (x, c)

lemma tauA_tauA (K : Finset V) (A : Finset (V × Bool)) : tauA K (tauA K A) = A := by
  ext w
  rw [mem_tauA, mem_tauA, flipV_flipV]

lemma supp_tauA (K : Finset V) (A : Finset (V × Bool)) : supp (tauA K A) = supp A := by
  ext x
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_tauA', mem_tauA']
  by_cases h : x ∈ K
  · rw [if_pos h, if_pos h]
    exact ne_comm
  · rw [if_neg h, if_neg h]


lemma u_notin_K (S : Finset V) (u v : V) (h : ¬ conn G S u v) : u ∉ Kset G S v := by
  intro hu
  rw [mem_Kset] at hu
  exact h ⟨hu.1, rtg_symm G S hu.2⟩


lemma tau_cut (R : Finset (V × Bool)) (hR : ∀ x, (x, false) ∈ R ↔ (x, true) ∈ R) (u v : V)
    (b : Bool) (S : Finset V) (hu : u ∉ Kset G S v) (A : Finset (V × Bool))
    (hA : A ∈ cuts R (u, false) (v, b)) (hAS : supp A ⊆ S) :
    tauA (Kset G S v) A ∈ cuts R (u, false) (v, !b) := by
  simp only [cuts, Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  obtain ⟨hAR, huA, hvA⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rcases w with ⟨x, c⟩
    rw [mem_tauA'] at hw
    have h1 := hAR hw
    have key : ∀ c d : Bool, (x, c) ∈ R → (x, d) ∈ R := by
      intro c d hc
      cases c <;> cases d
      · exact hc
      · exact (hR x).1 hc
      · exact (hR x).2 hc
      · exact hc
    exact key _ _ h1
  · rw [mem_tauA', if_neg hu]
    exact huA
  · rw [mem_tauA']
    by_cases hv : v ∈ Kset G S v
    · rw [if_pos hv, Bool.not_not]
      exact hvA
    · rw [if_neg hv]
      have hvS : v ∉ S := fun h => hv ((mem_Kset G S v v).2 ⟨h, Relation.ReflTransGen.refl⟩)
      have h2 : v ∉ supp A := fun h => hvS (hAS h)
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at h2
      cases b
      · rw [Bool.not_false, ← h2]
        exact hvA
      · rw [Bool.not_true, h2]
        exact hvA

noncomputable def Phi (v : V) (𝒜 : Finset (Finset (V × Bool))) : Finset (Finset (V × Bool)) :=
  𝒜.image (tauA (Kset G (suppU 𝒜) v))

lemma Phi_def (v : V) (𝒜 : Finset (Finset (V × Bool))) :
    Phi G v 𝒜 = 𝒜.image (tauA (Kset G (suppU 𝒜) v)) := rfl

lemma suppU_image (K : Finset V) (𝒜 : Finset (Finset (V × Bool))) :
    suppU (𝒜.image (tauA K)) = suppU 𝒜 := by
  unfold suppU
  rw [Finset.image_biUnion]
  simp only [supp_tauA]

lemma suppU_Phi (v : V) (𝒜 : Finset (Finset (V × Bool))) : suppU (Phi G v 𝒜) = suppU 𝒜 :=
  suppU_image _ _

lemma Phi_Phi (v : V) (𝒜 : Finset (Finset (V × Bool))) : Phi G v (Phi G v 𝒜) = 𝒜 := by
  rw [Phi_def G v (Phi G v 𝒜), suppU_Phi, Phi_def G v 𝒜, Finset.image_image]
  have h : tauA (Kset G (suppU 𝒜) v) ∘ tauA (Kset G (suppU 𝒜) v) = id :=
    funext (fun A => tauA_tauA _ A)
  rw [h, Finset.image_id]

lemma Phi_mem (R : Finset (V × Bool)) (hR : ∀ x, (x, false) ∈ R ↔ (x, true) ∈ R) (u v : V)
    (b : Bool) (𝒜 : Finset (Finset (V × Bool)))
    (h : 𝒜 ∈ (colls R (u, false) (v, b)).filter (fun 𝒜 => ¬ conn G (suppU 𝒜) u v)) :
    Phi G v 𝒜 ∈ (colls R (u, false) (v, !b)).filter (fun 𝒜 => ¬ conn G (suppU 𝒜) u v) := by
  simp only [colls, Finset.mem_filter, Finset.mem_powerset] at h ⊢
  obtain ⟨⟨hsub, hne⟩, hc⟩ := h
  rw [suppU_Phi]
  refine ⟨⟨?_, ?_⟩, hc⟩
  · intro A' hA'
    rw [Phi_def, Finset.mem_image] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    exact tau_cut G R hR u v b _ (u_notin_K G _ u v hc) A (hsub hA)
      (Finset.subset_biUnion_of_mem supp hA)
  · rw [Phi_def]
    exact hne.image _


lemma bd_tau (K : Finset V) (A : Finset (V × Bool))
    (hB : ∀ x y, G.Adj x y → x ∈ K → y ∉ K → ((y, false) ∈ A ↔ (y, true) ∈ A))
    (e : Sym2 (V × Bool)) : e ∈ bd (HH G) (tauA K A) ↔ rho K e ∈ bd (HH G) A := by
  induction e using Sym2.ind with
  | h a b =>
    rcases a with ⟨x, c⟩
    rcases b with ⟨y, d⟩
    have hflip : ∀ z k, ((z, false) ∈ A ↔ (z, true) ∈ A) → ((z, k) ∈ A ↔ (z, !k) ∈ A) := by
      intro z k hz
      cases k
      · exact hz
      · exact hz.symm
    rw [rho_mk']
    by_cases hcd : c = d
    · subst hcd
      by_cases hK : x ∈ K ∨ y ∈ K
      · rw [if_pos (show c = c ∧ (x ∈ K ∨ y ∈ K) from ⟨rfl, hK⟩), mem_bd', mem_bd',
          mem_tauA', mem_tauA']
        by_cases hadj : G.Adj x y
        · have e1 : (x, if x ∈ K then !c else c) ∈ A ↔ (x, !c) ∈ A := by
            by_cases hx : x ∈ K
            · rw [if_pos hx]
            · rw [if_neg hx]
              exact hflip x c (hB y x hadj.symm (hK.resolve_left hx) hx)
          have e2 : (y, if y ∈ K then !c else c) ∈ A ↔ (y, !c) ∈ A := by
            by_cases hy : y ∈ K
            · rw [if_pos hy]
            · rw [if_neg hy]
              exact hflip y c (hB x y hadj (hK.resolve_right hy) hy)
          rw [e1, e2]
          simp [SimpleGraph.boxProd_adj, hadj]
        · simp [SimpleGraph.boxProd_adj, hadj]
      · rw [if_neg (show ¬ (c = c ∧ (x ∈ K ∨ y ∈ K)) from fun h => hK h.2), mem_bd', mem_bd',
          mem_tauA', mem_tauA']
        have hK' : x ∉ K ∧ y ∉ K := not_or.1 hK
        rw [if_neg hK'.1, if_neg hK'.2]
    · rw [if_neg (show ¬ (c = d ∧ (x ∈ K ∨ y ∈ K)) from fun h => hcd h.1), mem_bd', mem_bd',
        mem_tauA', mem_tauA']
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : x ∈ K
        · rw [if_pos hx, if_pos hx]
          have hd : d = !c := by
            cases c <;> cases d <;> first | rfl | exact absurd rfl hcd
          subst hd
          rw [Bool.not_not]
          exact and_congr_right (fun _ => or_comm)
        · rw [if_neg hx, if_neg hx]
      · simp [SimpleGraph.boxProd_adj, hxy, hcd]

lemma term_Phi (q : Sym2 (V × Bool) → ℝ)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (v : V) (𝒜 : Finset (Finset (V × Bool))) :
    term (HH G) q (Phi G v 𝒜) = term (HH G) q 𝒜 := by
  set K := Kset G (suppU 𝒜) v with hKdef
  have hPhi : Phi G v 𝒜 = 𝒜.image (tauA K) := rfl
  have hinj : Function.Injective (tauA K) :=
    Function.LeftInverse.injective (g := tauA K) (f := tauA K) (fun A => tauA_tauA K A)
  have hcard : (Phi G v 𝒜).card = 𝒜.card := by
    rw [hPhi]
    exact Finset.card_image_of_injective _ hinj
  have hB : ∀ A ∈ 𝒜, ∀ x y, G.Adj x y → x ∈ K → y ∉ K → ((y, false) ∈ A ↔ (y, true) ∈ A) :=
    fun A hA x y hxy hx hy =>
      K_closed G _ v A (Finset.subset_biUnion_of_mem supp hA) x y hxy hx hy
  have hmem : ∀ e, e ∈ bdU (HH G) (Phi G v 𝒜) ↔ rho K e ∈ bdU (HH G) 𝒜 := by
    intro e
    rw [hPhi]
    simp only [bdU, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨A', ⟨A, hA, rfl⟩, he⟩
      exact ⟨A, hA, (bd_tau G K A (hB A hA) e).1 he⟩
    · rintro ⟨A, hA, he⟩
      exact ⟨tauA K A, ⟨A, hA, rfl⟩, (bd_tau G K A (hB A hA) e).2 he⟩
  unfold term
  rw [hcard]
  congr 1
  refine Finset.prod_nbij' (rho K) (rho K) ?_ ?_ ?_ ?_ ?_
  · intro e he
    exact (hmem e).1 he
  · intro e he
    rw [hmem, rho_rho]
    exact he
  · intro e _
    exact rho_rho K e
  · intro e _
    exact rho_rho K e
  · intro e he
    simp only [bdU, Finset.mem_biUnion] at he
    obtain ⟨A', -, hA'⟩ := he
    exact (q_rho G q hsymm K e (bd_edge _ _ _ hA')).symm

/-- (PART 2, flip) the collections whose support does not connect u to v cancel between the two sides. -/
lemma flip_cancel (q : Sym2 (V × Bool) → ℝ)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (R : Finset (V × Bool)) (hR : ∀ x, (x, false) ∈ R ↔ (x, true) ∈ R) (u v : V) :
    ∑ 𝒜 ∈ (colls R (u, false) (v, true)).filter (fun 𝒜 => ¬ conn G (suppU 𝒜) u v), term (HH G) q 𝒜
    = ∑ 𝒜 ∈ (colls R (u, false) (v, false)).filter (fun 𝒜 => ¬ conn G (suppU 𝒜) u v), term (HH G) q 𝒜 := by
  refine Finset.sum_nbij' (Phi G v) (Phi G v) ?_ ?_ ?_ ?_ ?_
  · intro 𝒜 h
    exact Phi_mem G R hR u v true 𝒜 h
  · intro 𝒜 h
    exact Phi_mem G R hR u v false 𝒜 h
  · intro 𝒜 _
    exact Phi_Phi G v 𝒜
  · intro 𝒜 _
    exact Phi_Phi G v 𝒜
  · intro 𝒜 _
    exact (term_Phi G q hsymm v 𝒜).symm


lemma bd_B_cases (K : Finset V) (e : Sym2 (V × Bool)) (he : e ∈ bd (HH G) (Bset K)) :
    (∃ x ∈ K, e = s((x, false), (x, true))) ∨
    (∃ x y, x ∈ K ∧ y ∉ K ∧ G.Adj x y ∧ e = s((x, false), (y, false))) := by
  simp only [bd, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨hE, a, ha, b, hb, rfl⟩ := he
  rcases a with ⟨x, c⟩
  rcases b with ⟨y, d⟩
  obtain ⟨rfl, hx⟩ := (mem_Bset K x c).1 ha
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.boxProd_adj] at hE
  rcases hE with ⟨hxy, hcd⟩ | ⟨hcd, hxy⟩
  · try dsimp only at hxy hcd
    subst hcd
    exact Or.inr ⟨x, y, hx, fun hy => hb ((mem_Bset K y false).2 ⟨rfl, hy⟩), hxy, rfl⟩
  · try dsimp only at hxy hcd
    have hd : d = true := by
      cases d
      · simp at hcd
      · rfl
    subst hd
    subst hxy
    exact Or.inl ⟨_, hx, rfl⟩

lemma rho_bd_fix (K : Finset V) (e : Sym2 (V × Bool)) (he : e ∈ bd (HH G) (Bset K))
    (hr : rho K e ∈ bd (HH G) (Bset K)) : rho K e = e := by
  rcases bd_B_cases G K e he with ⟨x, hx, rfl⟩ | ⟨x, y, hx, hy, hxy, rfl⟩
  · rw [rho_mk', if_neg (by simp)]
  · rw [rho_mk', if_pos ⟨rfl, Or.inl hx⟩] at hr
    rw [mem_bd', mem_Bset, mem_Bset] at hr
    simp at hr

lemma bd_or_rho (v : V) (𝒜 : Finset (Finset (V × Bool))) (e : Sym2 (V × Bool))
    (he : e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v))) :
    e ∈ bdU (HH G) 𝒜 ∨ rho (Kset G (suppU 𝒜) v) e ∈ bdU (HH G) 𝒜 := by
  have hKS : ∀ x, x ∈ Kset G (suppU 𝒜) v → ∃ A ∈ 𝒜, x ∈ supp A := by
    intro x hx
    have := ((mem_Kset G _ v x).1 hx).1
    simpa only [suppU, Finset.mem_biUnion] using this
  rcases bd_B_cases G _ e he with ⟨x, hx, rfl⟩ | ⟨x, y, hx, hy, hxy, rfl⟩
  · left
    obtain ⟨A, hA, hxA⟩ := hKS x hx
    simp only [bdU, Finset.mem_biUnion]
    refine ⟨A, hA, ?_⟩
    rw [mem_bd']
    rw [mem_supp] at hxA
    refine ⟨by simp [SimpleGraph.boxProd_adj], ?_⟩
    tauto
  · obtain ⟨A, hA, hxA⟩ := hKS x hx
    have hAS : supp A ⊆ suppU 𝒜 := Finset.subset_biUnion_of_mem supp hA
    have hy' := K_closed G (suppU 𝒜) v A hAS x y hxy hx hy
    rw [mem_supp] at hxA
    rw [rho_mk', if_pos ⟨rfl, Or.inl hx⟩]
    have h1 : (HH G).Adj (x, false) (y, false) := by simp [SimpleGraph.boxProd_adj, hxy]
    have h2 : (HH G).Adj (x, !false) (y, !false) := by simp [SimpleGraph.boxProd_adj, hxy]
    by_cases hb : s((x, false), (y, false)) ∈ bd (HH G) A
    · left
      simp only [bdU, Finset.mem_biUnion]
      exact ⟨A, hA, hb⟩
    · right
      simp only [bdU, Finset.mem_biUnion]
      refine ⟨A, hA, ?_⟩
      rw [mem_bd'] at hb ⊢
      refine ⟨h2, ?_⟩
      simp only [Bool.not_false]
      tauto

lemma iota_exists (q : Sym2 (V × Bool) → ℝ)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (v : V) (𝒜 : Finset (Finset (V × Bool))) :
    ∃ ι : Sym2 (V × Bool) → Sym2 (V × Bool),
      (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), ι e ∈ bdU (HH G) 𝒜) ∧
      Set.InjOn ι (bd (HH G) (Bset (Kset G (suppU 𝒜) v)) : Set (Sym2 (V × Bool))) ∧
      (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), q (ι e) = q e) ∧
      (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)),
        (∃ x ∈ Kset G (suppU 𝒜) v, ι e = s((x, false), (x, true))) ∨
        (∃ x y t, x ∈ Kset G (suppU 𝒜) v ∧ y ∉ Kset G (suppU 𝒜) v ∧ G.Adj x y ∧
          ι e = s((x, t), (y, t)))) := by
  refine ⟨fun e => if e ∈ bdU (HH G) 𝒜 then e else rho (Kset G (suppU 𝒜) v) e,
    ?_, ?_, ?_, ?_⟩
  · intro e he
    dsimp only
    by_cases h : e ∈ bdU (HH G) 𝒜
    · rw [if_pos h]
      exact h
    · rw [if_neg h]
      exact (bd_or_rho G v 𝒜 e he).resolve_left h
  · intro e1 he1 e2 he2 h12
    have he1' := Finset.mem_coe.1 he1
    have he2' := Finset.mem_coe.1 he2
    dsimp only at h12
    by_cases h1 : e1 ∈ bdU (HH G) 𝒜 <;> by_cases h2 : e2 ∈ bdU (HH G) 𝒜
    · rw [if_pos h1, if_pos h2] at h12
      exact h12
    · rw [if_pos h1, if_neg h2] at h12
      rw [h12] at he1'
      rw [h12, rho_bd_fix G _ e2 he2' he1']
    · rw [if_neg h1, if_pos h2] at h12
      rw [← h12] at he2'
      rw [← h12, rho_bd_fix G _ e1 he1' he2']
    · rw [if_neg h1, if_neg h2] at h12
      have h3 := congrArg (rho (Kset G (suppU 𝒜) v)) h12
      rwa [rho_rho, rho_rho] at h3
  · intro e he
    dsimp only
    by_cases h : e ∈ bdU (HH G) 𝒜
    · rw [if_pos h]
    · rw [if_neg h]
      exact q_rho G q hsymm _ e (bd_edge _ _ e he)
  · intro e he
    dsimp only
    rcases bd_B_cases G _ e he with ⟨x, hx, rfl⟩ | ⟨x, y, hx, hy, hxy, rfl⟩
    · left
      refine ⟨x, hx, ?_⟩
      by_cases h : s((x, false), (x, true)) ∈ bdU (HH G) 𝒜
      · rw [if_pos h]
      · rw [if_neg h, rho_mk', if_neg (by simp)]
    · right
      by_cases h : s((x, false), (y, false)) ∈ bdU (HH G) 𝒜
      · rw [if_pos h]
        exact ⟨x, y, false, hx, hy, hxy, rfl⟩
      · rw [if_neg h, rho_mk', if_pos ⟨rfl, Or.inl hx⟩]
        exact ⟨x, y, true, hx, hy, hxy, rfl⟩

/-- (PART 3a) membership: for a connected support the set B_K is a cut and a connected collection. -/
lemma Bset_cut (S : Finset V) (u v : V) (hc : conn G S u v) :
    Bset (Kset G S v) ∈ cuts (Rset G u) (u, false) (v, true) ∧ conn G (supp (Bset (Kset G S v))) u v := by
  obtain ⟨huS, huv⟩ := hc
  have hvS : v ∈ S := rtg_mem G S huv huS
  have hvu := rtg_symm G S huv
  have huK : u ∈ Kset G S v := (mem_Kset G S v u).2 ⟨huS, hvu⟩
  refine ⟨?_, ?_⟩
  · simp only [cuts, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, (mem_Bset _ u false).2 ⟨rfl, huK⟩,
      fun h => absurd ((mem_Bset _ v true).1 h).1 (by decide)⟩
    intro w hw
    rcases w with ⟨x, c⟩
    have hxK := ((mem_Bset _ x c).1 hw).2
    rw [mem_Kset] at hxK
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact rtg_reach G S (huv.trans hxK.2)
  · rw [supp_Bset]
    refine ⟨huK, ?_⟩
    have key : ∀ b, Relation.ReflTransGen (adjIn G S) u b →
        Relation.ReflTransGen (adjIn G (Kset G S v)) u b := by
      intro b hb
      induction hb with
      | refl => exact Relation.ReflTransGen.refl
      | tail hub hbc ih =>
        refine ih.tail ⟨hbc.1, ?_, ?_⟩
        · exact (mem_Kset G S v _).2 ⟨hbc.2.1, hvu.trans hub⟩
        · exact (mem_Kset G S v _).2 ⟨hbc.2.2, hvu.trans (hub.tail hbc)⟩
    exact key v huv

/-- (PART 3b) domination, non strict -/
lemma dom_le (q : Sym2 (V × Bool) → ℝ)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (hq : ∀ e ∈ (HH G).edgeSet, 0 ≤ q e ∧ q e ≤ 1) (u v : V) (side : Bool)
    (𝒜 : Finset (Finset (V × Bool))) (h𝒜 : 𝒜 ∈ colls (Rset G u) (u, false) (v, side))
    (hc : conn G (suppU 𝒜) u v) :
    ∏ e ∈ bdU (HH G) 𝒜, q e ≤ ∏ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), q e := by
  obtain ⟨ι, hmem, hinj, hqι, -⟩ := iota_exists G q hsymm v 𝒜
  set B := bd (HH G) (Bset (Kset G (suppU 𝒜) v)) with hB
  have hsub : B.image ι ⊆ bdU (HH G) 𝒜 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    exact hmem e' he'
  rw [← Finset.prod_sdiff hsub, Finset.prod_image hinj]
  have h1 : ∏ e ∈ B, q (ι e) = ∏ e ∈ B, q e := Finset.prod_congr rfl hqι
  rw [h1]
  have hnn : 0 ≤ ∏ e ∈ B, q e :=
    Finset.prod_nonneg (fun e he => (hq e (bd_edge _ _ e he)).1)
  have hle : ∏ e ∈ bdU (HH G) 𝒜 \ B.image ι, q e ≤ 1 := by
    apply Finset.prod_le_one
    · intro e he
      exact (hq e (bdU_edge _ _ e (Finset.mem_sdiff.1 he).1)).1
    · intro e he
      exact (hq e (bdU_edge _ _ e (Finset.mem_sdiff.1 he).1)).2
  exact mul_le_of_le_one_left hnn hle

lemma iota_star (q : Sym2 (V × Bool) → ℝ)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (v : V) (𝒜 : Finset (Finset (V × Bool))) :
    ∃ ι : Sym2 (V × Bool) → Sym2 (V × Bool),
      (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), ι e ∈ bdU (HH G) 𝒜) ∧
      Set.InjOn ι (bd (HH G) (Bset (Kset G (suppU 𝒜) v)) : Set (Sym2 (V × Bool))) ∧
      (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), q (ι e) = q e) ∧
      (∀ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)),
        ι e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)) ∨
        (rho (Kset G (suppU 𝒜) v) (ι e) ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)) ∧
          rho (Kset G (suppU 𝒜) v) (ι e) ∉ bdU (HH G) 𝒜)) := by
  refine ⟨fun e => if e ∈ bdU (HH G) 𝒜 then e else rho (Kset G (suppU 𝒜) v) e,
    ?_, ?_, ?_, ?_⟩
  · intro e he
    dsimp only
    by_cases h : e ∈ bdU (HH G) 𝒜
    · rw [if_pos h]
      exact h
    · rw [if_neg h]
      exact (bd_or_rho G v 𝒜 e he).resolve_left h
  · intro e1 he1 e2 he2 h12
    have he1' := Finset.mem_coe.1 he1
    have he2' := Finset.mem_coe.1 he2
    dsimp only at h12
    by_cases h1 : e1 ∈ bdU (HH G) 𝒜 <;> by_cases h2 : e2 ∈ bdU (HH G) 𝒜
    · rw [if_pos h1, if_pos h2] at h12
      exact h12
    · rw [if_pos h1, if_neg h2] at h12
      rw [h12] at he1'
      rw [h12, rho_bd_fix G _ e2 he2' he1']
    · rw [if_neg h1, if_pos h2] at h12
      rw [← h12] at he2'
      rw [← h12, rho_bd_fix G _ e1 he1' he2']
    · rw [if_neg h1, if_neg h2] at h12
      have h3 := congrArg (rho (Kset G (suppU 𝒜) v)) h12
      rwa [rho_rho, rho_rho] at h3
  · intro e he
    dsimp only
    by_cases h : e ∈ bdU (HH G) 𝒜
    · rw [if_pos h]
    · rw [if_neg h]
      exact q_rho G q hsymm _ e (bd_edge _ _ e he)
  · intro e he
    dsimp only
    by_cases h : e ∈ bdU (HH G) 𝒜
    · rw [if_pos h]
      exact Or.inl he
    · rw [if_neg h, rho_rho]
      exact Or.inr ⟨he, h⟩

lemma hor_bdB (K : Finset V) {x y : V} {c : Bool}
    (h : s((x, c), (y, c)) ∈ bd (HH G) (Bset K)) : ¬ (x ∈ K ↔ y ∈ K) := by
  rw [mem_bd', mem_Bset, mem_Bset] at h
  rcases h with ⟨-, ⟨⟨hc, hx⟩, hy⟩ | ⟨⟨hc, hy⟩, hx⟩⟩
  · exact fun hiff => hy ⟨hc, hiff.1 hx⟩
  · exact fun hiff => hx ⟨hc, hiff.2 hy⟩

lemma star_hor (K : Finset V) (𝒜 : Finset (Finset (V × Bool)))
    (hall : ∀ e ∈ bdU (HH G) 𝒜, e ∈ bd (HH G) (Bset K) ∨
      (rho K e ∈ bd (HH G) (Bset K) ∧ rho K e ∉ bdU (HH G) 𝒜))
    (x y : V) (t : Bool) (he : s((x, t), (y, t)) ∈ bdU (HH G) 𝒜) : ¬ (x ∈ K ↔ y ∈ K) := by
  have h := hall _ he
  rw [rho_mk'] at h
  by_cases hxy : x ∈ K ∨ y ∈ K
  · rw [if_pos ⟨rfl, hxy⟩] at h
    rcases h with h | h
    · exact hor_bdB G K h
    · exact hor_bdB G K h.1
  · rw [if_neg (fun h' => hxy h'.2)] at h
    rcases h with h | h
    · exact hor_bdB G K h
    · exact hor_bdB G K h.1

lemma star_top (K : Finset V) (𝒜 : Finset (Finset (V × Bool)))
    (hall : ∀ e ∈ bdU (HH G) 𝒜, e ∈ bd (HH G) (Bset K) ∨
      (rho K e ∈ bd (HH G) (Bset K) ∧ rho K e ∉ bdU (HH G) 𝒜))
    (x y : V) (he : s((x, true), (y, true)) ∈ bdU (HH G) 𝒜) (hx : x ∈ K) :
    s((x, false), (y, false)) ∉ bdU (HH G) 𝒜 := by
  have h := hall _ he
  rw [rho_mk', if_pos ⟨rfl, Or.inl hx⟩] at h
  rcases h with h | h
  · rw [mem_bd', mem_Bset, mem_Bset] at h
    rcases h with ⟨-, ⟨⟨hc, -⟩, -⟩ | ⟨⟨hc, -⟩, -⟩⟩ <;> exact absurd hc (by decide)
  · exact h.2

lemma star_vert (K : Finset V) (𝒜 : Finset (Finset (V × Bool)))
    (hall : ∀ e ∈ bdU (HH G) 𝒜, e ∈ bd (HH G) (Bset K) ∨
      (rho K e ∈ bd (HH G) (Bset K) ∧ rho K e ∉ bdU (HH G) 𝒜))
    (x : V) (he : s((x, false), (x, true)) ∈ bdU (HH G) 𝒜) : x ∈ K := by
  have h := hall _ he
  rw [rho_mk', if_neg (by simp)] at h
  have h' : s((x, false), (x, true)) ∈ bd (HH G) (Bset K) := by
    rcases h with h | h
    · exact h
    · exact h.1
  rw [mem_bd', mem_Bset, mem_Bset] at h'
  rcases h' with ⟨-, ⟨⟨-, hx⟩, -⟩ | ⟨⟨hc, -⟩, -⟩⟩
  · exact hx
  · exact absurd hc (by decide)

lemma mem_bdU_of {𝒜 : Finset (Finset (V × Bool))} {A : Finset (V × Bool)} (hA : A ∈ 𝒜)
    {e : Sym2 (V × Bool)} (h : e ∈ bd (HH G) A) : e ∈ bdU (HH G) 𝒜 := by
  simp only [bdU, Finset.mem_biUnion]
  exact ⟨A, hA, h⟩

lemma hor_in_bd (A : Finset (V × Bool)) {x y : V} {t : Bool} (hxy : G.Adj x y)
    (h : ¬ ((x, t) ∈ A ↔ (y, t) ∈ A)) : s((x, t), (y, t)) ∈ bd (HH G) A := by
  rw [mem_bd']
  refine ⟨by simp [SimpleGraph.boxProd_adj, hxy], ?_⟩
  tauto

lemma vert_in_bd (A : Finset (V × Bool)) {x : V}
    (h : ¬ ((x, false) ∈ A ↔ (x, true) ∈ A)) : s((x, false), (x, true)) ∈ bd (HH G) A := by
  rw [mem_bd']
  refine ⟨by simp [SimpleGraph.boxProd_adj], ?_⟩
  tauto

lemma key_false (u v : V) (side : Bool) (𝒜 : Finset (Finset (V × Bool)))
    (h𝒜 : 𝒜 ∈ colls (Rset G u) (u, false) (v, side))
    (hc : conn G (suppU 𝒜) u v) (hneg : side = false ∨ 2 ≤ 𝒜.card)
    (hall : ∀ e ∈ bdU (HH G) 𝒜, e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)) ∨
      (rho (Kset G (suppU 𝒜) v) e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)) ∧
        rho (Kset G (suppU 𝒜) v) e ∉ bdU (HH G) 𝒜)) : False := by
  set K := Kset G (suppU 𝒜) v with hK
  obtain ⟨huS, huv⟩ := hc
  have hvu := rtg_symm G _ huv
  have huK : u ∈ K := (mem_Kset G _ v u).2 ⟨huS, hvu⟩
  have hvK : v ∈ K := (mem_Kset G _ v v).2 ⟨rtg_mem G _ huv huS, Relation.ReflTransGen.refl⟩
  have hcol := Finset.mem_filter.1 h𝒜
  have hcuts : ∀ A ∈ 𝒜, A ⊆ Rset G u ∧ (u, false) ∈ A ∧ (v, side) ∉ A := by
    intro A hA
    have h1 := Finset.mem_powerset.1 hcol.1 hA
    simp only [cuts, Finset.mem_filter, Finset.mem_powerset] at h1
    exact h1
  have hE1 : ∀ A ∈ 𝒜, ∀ x y t, G.Adj x y → x ∈ K → y ∈ K → ((x, t) ∈ A ↔ (y, t) ∈ A) := by
    intro A hA x y t hxy hx hy
    by_contra hne
    exact star_hor G K 𝒜 hall x y t (mem_bdU_of G hA (hor_in_bd G A hxy hne))
      (iff_of_true hx hy)
  have hKc : ∀ A ∈ 𝒜, ∀ w ∈ K, ∀ t, ((w, t) ∈ A ↔ (u, t) ∈ A) := by
    intro A hA w hw t
    have hw' := (mem_Kset G _ v w).1 hw
    have huw : Relation.ReflTransGen (adjIn G (suppU 𝒜)) u w := huv.trans hw'.2
    have key : ∀ z, Relation.ReflTransGen (adjIn G (suppU 𝒜)) u z →
        (z ∈ K ∧ ((z, t) ∈ A ↔ (u, t) ∈ A)) := by
      intro z hz
      induction hz with
      | refl => exact ⟨huK, Iff.rfl⟩
      | tail hub hbc ih =>
        have hcK : _ ∈ K := (mem_Kset G _ v _).2 ⟨hbc.2.2, hvu.trans (hub.tail hbc)⟩
        exact ⟨hcK, (hE1 A hA _ _ t hbc.1 ih.1 hcK).symm.trans ih.2⟩
    exact (key w huw).2
  cases side with
  | false =>
    obtain ⟨A, hA⟩ := hcol.2
    obtain ⟨-, hu, hv⟩ := hcuts A hA
    exact hv ((hKc A hA v hvK false).2 hu)
  | true =>
    have hcard : 2 ≤ 𝒜.card := hneg.resolve_left (by decide)
    have hKf : ∀ A ∈ 𝒜, ∀ w ∈ K, (w, false) ∈ A :=
      fun A hA w hw => (hKc A hA w hw false).2 (hcuts A hA).2.1
    have hKt : ∀ A ∈ 𝒜, ∀ w ∈ K, (w, true) ∉ A := fun A hA w hw h =>
      (hcuts A hA).2.2 ((hKc A hA v hvK true).2 ((hKc A hA w hw true).1 h))
    have hE2 : ∀ A ∈ 𝒜, ∀ x, x ∉ K → ((x, false) ∈ A ↔ (x, true) ∈ A) := by
      intro A hA x hx
      by_contra hne
      exact hx (star_vert G K 𝒜 hall x (mem_bdU_of G hA (vert_in_bd G A hne)))
    have hE3 : ∀ A ∈ 𝒜, ∀ y z, G.Adj y z → y ∉ K → z ∉ K →
        ((y, false) ∈ A ↔ (z, false) ∈ A) := by
      intro A hA y z hyz hy hz
      by_contra hne
      exact star_hor G K 𝒜 hall y z false (mem_bdU_of G hA (hor_in_bd G A hyz hne))
        (iff_of_false hy hz)
    have hE4 : ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, ∀ x y, G.Adj x y → x ∈ K → y ∉ K →
        (y, false) ∈ A → (y, false) ∈ A' := by
      intro A hA A' hA' x y hxy hx hy hyA
      by_contra hyA'
      have hb1 : s((x, true), (y, true)) ∈ bdU (HH G) 𝒜 :=
        mem_bdU_of G hA (hor_in_bd G A (t := true) hxy
          (fun h => hKt A hA x hx (h.2 ((hE2 A hA y hy).1 hyA))))
      have hb2 : s((x, false), (y, false)) ∈ bdU (HH G) 𝒜 :=
        mem_bdU_of G hA' (hor_in_bd G A' (t := false) hxy
          (fun h => hyA' (h.1 (hKf A' hA' x hx))))
      exact star_top G K 𝒜 hall x y hb1 hx hb2
    have hR : ∀ y, G.Reachable u y →
        y ∈ K ∨ ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, (y, false) ∈ A → (y, false) ∈ A' := by
      intro y hy
      rw [SimpleGraph.reachable_iff_reflTransGen] at hy
      induction hy with
      | refl => exact Or.inl huK
      | @tail b c _ hbc ih =>
        by_cases hcK : c ∈ K
        · exact Or.inl hcK
        · right
          intro A hA A' hA' hcA
          by_cases hbK : b ∈ K
          · exact hE4 A hA A' hA' b c hbc hbK hcK hcA
          · rcases ih with h | h
            · exact absurd h hbK
            · exact (hE3 A' hA' b c hbc hbK hcK).1
                (h A hA A' hA' ((hE3 A hA b c hbc hbK hcK).2 hcA))
    have hsub : ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, A ⊆ A' := by
      intro A hA A' hA' w hw
      rcases w with ⟨y, c⟩
      by_cases hyK : y ∈ K
      · cases c
        · exact hKf A' hA' y hyK
        · exact absurd hw (hKt A hA y hyK)
      · have hyR : G.Reachable u y := by
          have h0 := (hcuts A hA).1 hw
          simpa [Rset] using h0
        rcases hR y hyR with h | h
        · exact absurd h hyK
        · cases c
          · exact h A hA A' hA' hw
          · exact (hE2 A' hA' y hyK).1 (h A hA A' hA' ((hE2 A hA y hyK).2 hw))
    obtain ⟨A, hA, A', hA', hne⟩ := Finset.one_lt_card.1 hcard
    exact hne (Finset.Subset.antisymm (hsub A hA A' hA') (hsub A' hA' A hA))

/-- (PART 3c) domination, strict, for the negatively signed collections -/
lemma dom_strict (q : Sym2 (V × Bool) → ℝ) (ε : ℝ) (hε : ε < 1)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (hq : ∀ e ∈ (HH G).edgeSet, 0 ≤ q e ∧ q e ≤ ε) (u v : V) (side : Bool)
    (𝒜 : Finset (Finset (V × Bool))) (h𝒜 : 𝒜 ∈ colls (Rset G u) (u, false) (v, side))
    (hc : conn G (suppU 𝒜) u v) (hneg : side = false ∨ 2 ≤ 𝒜.card) :
    ∏ e ∈ bdU (HH G) 𝒜, q e ≤ ε * ∏ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), q e := by
  obtain ⟨ι, hmem, hinj, hqι, h4⟩ := iota_star G q hsymm v 𝒜
  have hne : (bdU (HH G) 𝒜 \ (bd (HH G) (Bset (Kset G (suppU 𝒜) v))).image ι).Nonempty := by
    by_contra hemp
    apply key_false G u v side 𝒜 h𝒜 hc hneg
    intro e he
    have hi : e ∈ (bd (HH G) (Bset (Kset G (suppU 𝒜) v))).image ι := by
      by_contra hni
      exact hemp ⟨e, Finset.mem_sdiff.2 ⟨he, hni⟩⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hi
    exact h4 e' he'
  set B := bd (HH G) (Bset (Kset G (suppU 𝒜) v)) with hB
  have hsub : B.image ι ⊆ bdU (HH G) 𝒜 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    exact hmem e' he'
  rw [← Finset.prod_sdiff hsub, Finset.prod_image hinj]
  have h1 : ∏ e ∈ B, q (ι e) = ∏ e ∈ B, q e := Finset.prod_congr rfl hqι
  rw [h1]
  have hnn : 0 ≤ ∏ e ∈ B, q e :=
    Finset.prod_nonneg (fun e he => (hq e (bd_edge _ _ e he)).1)
  have hle : ∏ e ∈ bdU (HH G) 𝒜 \ B.image ι, q e ≤ ε := by
    obtain ⟨e0, he0⟩ := hne
    rw [← Finset.mul_prod_erase _ _ he0]
    have h0 := hq e0 (bdU_edge _ _ e0 (Finset.mem_sdiff.1 he0).1)
    have hr : ∀ e ∈ (bdU (HH G) 𝒜 \ B.image ι).erase e0, 0 ≤ q e ∧ q e ≤ ε := fun e he =>
      hq e (bdU_edge _ _ e (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase he)).1)
    have hp1 : ∏ e ∈ (bdU (HH G) 𝒜 \ B.image ι).erase e0, q e ≤ 1 :=
      Finset.prod_le_one (fun e he => (hr e he).1) (fun e he => (hr e he).2.trans hε.le)
    have hp0 : 0 ≤ ∏ e ∈ (bdU (HH G) 𝒜 \ B.image ι).erase e0, q e :=
      Finset.prod_nonneg (fun e he => (hr e he).1)
    calc q e0 * ∏ e ∈ (bdU (HH G) 𝒜 \ B.image ι).erase e0, q e ≤ ε * 1 :=
          mul_le_mul h0.2 hp1 hp0 (h0.1.trans h0.2)
      _ = ε := mul_one ε
  exact mul_le_mul_of_nonneg_right hle hnn

end bunkbed


section assembly
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma m_nonneg (q : Sym2 (V × Bool) → ℝ) (hq : ∀ e ∈ (HH G).edgeSet, 0 ≤ q e)
    (𝒜 : Finset (Finset (V × Bool))) : 0 ≤ ∏ e ∈ bdU (HH G) 𝒜, q e :=
  Finset.prod_nonneg (fun e he => hq e (bdU_edge _ _ e he))

lemma mB_nonneg (q : Sym2 (V × Bool) → ℝ) (hq : ∀ e ∈ (HH G).edgeSet, 0 ≤ q e)
    (A : Finset (V × Bool)) : 0 ≤ ∏ e ∈ bd (HH G) A, q e :=
  Finset.prod_nonneg (fun e he => hq e (bd_edge _ _ e he))

lemma term_ge (q : Sym2 (V × Bool) → ℝ) (𝒜 : Finset (Finset (V × Bool)))
    (hm : 0 ≤ ∏ e ∈ bdU (HH G) 𝒜, q e) :
    -(∏ e ∈ bdU (HH G) 𝒜, q e) ≤ term (HH G) q 𝒜 ∧ term (HH G) q 𝒜 ≤ ∏ e ∈ bdU (HH G) 𝒜, q e := by
  unfold term
  rcases neg_one_pow_eq_or ℝ (𝒜.card + 1) with h | h <;> rw [h] <;> constructor <;> linarith

lemma term_one (q : Sym2 (V × Bool) → ℝ) (𝒜 : Finset (Finset (V × Bool))) (h : 𝒜.card = 1) :
    term (HH G) q 𝒜 = ∏ e ∈ bdU (HH G) 𝒜, q e := by
  unfold term; rw [h]; norm_num

lemma key_ineq (q : Sym2 (V × Bool) → ℝ) (ε : ℝ) (hε : ε < 1) (hε0 : 0 ≤ ε)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (hq : ∀ e ∈ (HH G).edgeSet, 0 ≤ q e ∧ q e ≤ ε)
    (hMε : 2 * (Fintype.card (Finset (Finset (V × Bool))) : ℝ) * ε ≤ 1) (u v : V) :
    ∑ 𝒜 ∈ (colls (Rset G u) (u, false) (v, false)).filter (fun 𝒜 => conn G (suppU 𝒜) u v),
        term (HH G) q 𝒜
      ≤ ∑ 𝒜 ∈ (colls (Rset G u) (u, false) (v, true)).filter (fun 𝒜 => conn G (suppU 𝒜) u v),
        term (HH G) q 𝒜 := by
  have hq0 : ∀ e ∈ (HH G).edgeSet, 0 ≤ q e := fun e he => (hq e he).1
  set M : ℝ := (Fintype.card (Finset (Finset (V × Bool))) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set R := Rset G u with hRdef
  set 𝔎 : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter
    (fun K => Bset K ∈ cuts R (u, false) (v, true) ∧ conn G K u v) with h𝔎
  set Sstar : ℝ := ∑ K ∈ 𝔎, ∏ e ∈ bd (HH G) (Bset K), q e with hS
  have hS0 : 0 ≤ Sstar := Finset.sum_nonneg (fun K _ => mB_nonneg G q hq0 _)
  have hKmem : ∀ 𝒜 : Finset (Finset (V × Bool)), conn G (suppU 𝒜) u v →
      Kset G (suppU 𝒜) v ∈ 𝔎 := by
    intro 𝒜 hc
    obtain ⟨h1, h2⟩ := Bset_cut G (suppU 𝒜) u v hc
    simp only [h𝔎, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h1, ?_⟩
    rw [supp_Bset] at h2
    exact h2
  have hle : ∀ 𝒜 : Finset (Finset (V × Bool)), conn G (suppU 𝒜) u v →
      ∏ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), q e ≤ Sstar := by
    intro 𝒜 hc
    exact Finset.single_le_sum (f := fun K => ∏ e ∈ bd (HH G) (Bset K), q e)
      (fun K _ => mB_nonneg G q hq0 _) (hKmem 𝒜 hc)
  have hcardle : ∀ T : Finset (Finset (Finset (V × Bool))), (T.card : ℝ) ≤ M := by
    intro T
    have : T.card ≤ Fintype.card (Finset (Finset (V × Bool))) := Finset.card_le_univ T
    rw [hM]; exact_mod_cast this
  have hεS : 0 ≤ ε * Sstar := mul_nonneg hε0 hS0
  -- negative side
  have hneg : ∑ 𝒜 ∈ (colls R (u, false) (v, false)).filter (fun 𝒜 => conn G (suppU 𝒜) u v),
        term (HH G) q 𝒜 ≤ M * (ε * Sstar) := by
    calc _ ≤ ∑ 𝒜 ∈ (colls R (u, false) (v, false)).filter (fun 𝒜 => conn G (suppU 𝒜) u v),
          ε * Sstar := by
          apply Finset.sum_le_sum
          intro 𝒜 h𝒜
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h𝒜
          have h5 := (term_ge G q 𝒜 (m_nonneg G q hq0 𝒜)).2
          have h3 := dom_strict G q ε hε hsymm hq u v false 𝒜 h1 h2 (Or.inl rfl)
          have h4 := hle 𝒜 h2
          have h6 : ε * ∏ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), q e ≤ ε * Sstar :=
            mul_le_mul_of_nonneg_left h4 hε0
          linarith
      _ ≤ M * (ε * Sstar) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hcardle _) hεS
  -- positive side
  set Tp := (colls R (u, false) (v, true)).filter (fun 𝒜 => conn G (suppU 𝒜) u v) with hTp
  set g : Finset (Finset (V × Bool)) → ℝ :=
    fun 𝒜 => if 𝒜.card = 1 then ∏ e ∈ bdU (HH G) 𝒜, q e else 0 with hg
  have hg0 : ∀ 𝒜, 0 ≤ g 𝒜 := by
    intro 𝒜
    simp only [hg]
    split_ifs
    · exact m_nonneg G q hq0 𝒜
    · exact le_refl _
  have hpt : ∀ 𝒜 ∈ Tp, g 𝒜 - ε * Sstar ≤ term (HH G) q 𝒜 := by
    intro 𝒜 h𝒜
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h𝒜
    by_cases hc1 : 𝒜.card = 1
    · have : g 𝒜 = ∏ e ∈ bdU (HH G) 𝒜, q e := by simp [hg, hc1]
      rw [term_one G q 𝒜 hc1, this]
      linarith
    · have hne : 𝒜.Nonempty := (Finset.mem_filter.1 h1).2
      have hpos : 0 < 𝒜.card := Finset.card_pos.2 hne
      have h2le : 2 ≤ 𝒜.card := by omega
      have h5 := (term_ge G q 𝒜 (m_nonneg G q hq0 𝒜)).1
      have h3 := dom_strict G q ε hε hsymm hq u v true 𝒜 h1 h2 (Or.inr h2le)
      have h4 := hle 𝒜 h2
      have h6 : ε * ∏ e ∈ bd (HH G) (Bset (Kset G (suppU 𝒜) v)), q e ≤ ε * Sstar :=
        mul_le_mul_of_nonneg_left h4 hε0
      have : g 𝒜 = 0 := by simp [hg, hc1]
      rw [this]
      have h7 := m_nonneg G q hq0 𝒜
      linarith
  have himg : 𝔎.image (fun K => ({Bset K} : Finset (Finset (V × Bool)))) ⊆ Tp := by
    intro 𝒜 h
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 h
    simp only [h𝔎, Finset.mem_filter, Finset.mem_univ, true_and] at hK
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · simp only [colls, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
      exact ⟨hK.1, Finset.singleton_nonempty _⟩
    · have : suppU ({Bset K} : Finset (Finset (V × Bool))) = K := by
        simp [suppU, supp_Bset]
      rw [this]; exact hK.2
  have hgsum : Sstar ≤ ∑ 𝒜 ∈ Tp, g 𝒜 := by
    calc Sstar = ∑ 𝒜 ∈ 𝔎.image (fun K => ({Bset K} : Finset (Finset (V × Bool)))), g 𝒜 := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro K _
            simp [hg, bdU]
          · intro K1 _ K2 _ hK
            have : ({Bset K1} : Finset (Finset (V × Bool))) = {Bset K2} := hK
            have h2 : Bset K1 = Bset K2 := Finset.singleton_injective this
            exact Finset.image_injective (fun a b (h : (a, false) = (b, false)) => (Prod.mk.inj h).1) h2
      _ ≤ ∑ 𝒜 ∈ Tp, g 𝒜 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun a _ _ => hg0 a)
  have hpos : ∑ 𝒜 ∈ Tp, g 𝒜 - M * (ε * Sstar) ≤ ∑ 𝒜 ∈ Tp, term (HH G) q 𝒜 := by
    have h1 : ∑ 𝒜 ∈ Tp, (g 𝒜 - ε * Sstar) ≤ ∑ 𝒜 ∈ Tp, term (HH G) q 𝒜 :=
      Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Tp.card : ℝ) * (ε * Sstar) ≤ M * (ε * Sstar) :=
      mul_le_mul_of_nonneg_right (hcardle _) hεS
    linarith
  have h2M : M * (ε * Sstar) ≤ Sstar / 2 := by
    have : M * ε * 2 ≤ 1 := by linarith
    nlinarith
  linarith

end assembly


section finalpart
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma main_ineq (q : Sym2 (V × Bool) → ℝ) (ε : ℝ) (hε : ε < 1) (hε0 : 0 ≤ ε)
    (hsymm : ∀ x y, G.Adj x y → q s((x, true), (y, true)) = q s((x, false), (y, false)))
    (hq : ∀ e ∈ (HH G).edgeSet, 0 ≤ q e ∧ q e ≤ ε)
    (hMε : 2 * (Fintype.card (Finset (Finset (V × Bool))) : ℝ) * ε ≤ 1) (u v : V) :
    ∑ 𝒜 ∈ colls (Rset G u) (u, false) (v, false), term (HH G) q 𝒜
      ≤ ∑ 𝒜 ∈ colls (Rset G u) (u, false) (v, true), term (HH G) q 𝒜 := by
  have hR : ∀ x, (x, false) ∈ Rset G u ↔ (x, true) ∈ Rset G u := by
    intro x; simp [Rset]
  have hfc := flip_cancel G q hsymm (Rset G u) hR u v
  have hk := key_ineq G q ε hε hε0 hsymm hq hMε u v
  rw [← Finset.sum_filter_add_sum_filter_not (colls (Rset G u) (u, false) (v, false))
      (fun 𝒜 => conn G (suppU 𝒜) u v),
    ← Finset.sum_filter_add_sum_filter_not (colls (Rset G u) (u, false) (v, true))
      (fun 𝒜 => conn G (suppU 𝒜) u v)]
  linarith

end finalpart

end BB

open OMA.S_arxiv_2302_00031 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00031.main := by
  intro V _ G
  have hMpos : (0 : ℝ) ≤ (Fintype.card (Finset (Finset (V × Bool))) : ℝ) := Nat.cast_nonneg _
  refine ⟨1 / (2 * (Fintype.card (Finset (Finset (V × Bool))) : ℝ) + 2), by positivity, ?_⟩
  intro p hsymm hp u v
  set ε : ℝ := 1 / (2 * (Fintype.card (Finset (Finset (V × Bool))) : ℝ) + 2) with hε
  have hεpos : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]; linarith
  have hMε : 2 * (Fintype.card (Finset (Finset (V × Bool))) : ℝ) * ε ≤ 1 := by
    rw [hε, mul_one_div, div_le_one (by positivity)]; linarith
  have hq : ∀ e ∈ (BB.HH G).edgeSet, 0 ≤ (fun e => 1 - p e) e ∧ (fun e => 1 - p e) e ≤ ε := by
    intro e he
    obtain ⟨h1, h2⟩ := hp e he
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  have hsq : ∀ x y, G.Adj x y → (fun e => 1 - p e) s((x, true), (y, true))
      = (fun e => 1 - p e) s((x, false), (y, false)) := by
    intro x y hxy
    simp only [hsymm x y hxy]
  have hmain := BB.main_ineq G (fun e => 1 - p e) ε hε1 hεpos.le hsq hq hMε u v
  have haR : ((u, false) : V × Bool) ∈ BB.Rset G u := by simp [BB.Rset]
  have hcl : ∀ x y : V × Bool, (BB.HH G).Adj x y → x ∈ BB.Rset G u → y ∈ BB.Rset G u := by
    intro x y hxy hx
    simp only [BB.Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [SimpleGraph.boxProd_adj] at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hx.trans h1.reachable
    · rw [← h2]; exact hx
  have h1 := BB.ie (BB.HH G) p (BB.Rset G u) (u, false) (v, true) haR hcl
  have h2 := BB.ie (BB.HH G) p (BB.Rset G u) (u, false) (v, false) haR hcl
  linarith
