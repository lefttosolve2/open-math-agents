import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1

-- Reduction opg-bouchets-6-flow-conjecture.R1.H2.R3 of step opg-bouchets-6-flow-conjecture.R1.H2
-- Credit: @vovakirdan

/-!
## A perfect matching test for lifting residues

Start from an assignment of residues 1 through 5 whose incidence sums
vanish modulo 6. The modular input follows informally by forgetting the
balance condition in DeVos et al. (Theorem 3 in arXiv:2612.06685).
That paper uses factors to obtain an integer 8-flow. Here the exact
6-flow obstruction is encoded on an auxiliary simple graph.

A vertex gets one slot per six units of normalized incoming residue.
Each edge has a separate port at each end. Equal signs allow a link
between the ports. Opposite signs require a dummy matched to one port.
Each other port must match a slot at its own vertex. The resulting bit
at either end determines the same choice between r and r-6. Counting
matched slots by reindexing sums proves integral conservation.

Tutte supplies a matching at score zero. The converse builds a matching
by numbering the selected ports at each vertex. The improvement problem
permits moving between different modular flows, since a fixed modular
flow need not lift.
-/
namespace OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R3

open OMA.S_opg_bouchets_6_flow_conjecture SimpleGraph Finset

private theorem mate {A : Type} [Finite A] (G : SimpleGraph A)
    (h : Nat.card {u : Set A // G.IsTutteViolator u} = 0) :
    ∃ m : Equiv.Perm A, (∀ x, m (m x) = x) ∧ ∀ x, G.Adj x (m x) := by
  have clear (u : Set A) : ¬ G.IsTutteViolator u := by
    intro bad
    exact (Nat.card_pos_iff.mpr ⟨⟨⟨u,bad⟩⟩,inferInstance⟩).ne' h
  obtain ⟨M,ok⟩ := SimpleGraph.tutte.mpr clear
  have unique := Subgraph.isPerfectMatching_iff.mp ok
  choose f hf using fun x => (unique x).exists
  have inv (x : A) : f (f x) = x := (unique (f x)).unique (hf _) (hf x).symm
  exact ⟨⟨f,f,inv,inv⟩,inv,fun x => M.adj_sub (hf x)⟩

/-- At each edge the matched ports either both use vertex slots
or both avoid them for equal signs. Opposite signs force exactly one
to use a vertex slot. The two ports of a loop remain distinct. -/
private theorem port_assignment {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (s t : E → Bool) (b : V → ℕ) :
    let A := (E ⊕ E) ⊕ ((Σ v, Fin (b v)) ⊕ {e : E // s e ≠ t e})
    let edge : E ⊕ E → E := Sum.elim id id
    let atV : E ⊕ E → V := Sum.elim src tgt
    let rel : A → A → Prop := Sum.elim
      (fun z => Sum.elim
        (fun w => edge z = edge w ∧ s (edge z) = t (edge z))
        (Sum.elim (fun k => atV z = k.1) (fun e => edge z = e.1)))
      (fun _ _ => False)
    Nat.card {u : Set A // (SimpleGraph.fromRel rel).IsTutteViolator u} = 0 →
    ∃ L R : E → Bool,
      (∀ e, (L e = s e ↔ R e = t e)) ∧
      ∀ v, (∑ e ∈ univ.filter (fun e => src e = v), if L e then (1:ℤ) else 0) +
        (∑ e ∈ univ.filter (fun e => tgt e = v), if R e then (1:ℤ) else 0) = b v := by
  classical
  intro A edge atV rel zero
  obtain ⟨m,inv,adj⟩ := mate (SimpleGraph.fromRel rel) zero
  let slot : A → Bool := Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false))
  let used (z : E ⊕ E) := slot (m (.inl z))
  have port (z : E ⊕ E) (no : used z = false) :
      (∃ w, m (.inl z) = .inl w ∧ z ≠ w ∧ edge z = edge w ∧ s (edge z) = t (edge z)) ∨
      ∃ h : s (edge z) ≠ t (edge z), m (.inl z) = .inr (.inr ⟨edge z,h⟩) := by
    have hh := (SimpleGraph.fromRel_adj rel _ _).mp (adj (.inl z))
    unfold used at no
    cases hm : m (.inl z) with
    | inl w =>
      rw [hm] at hh
      simp only [rel, Sum.elim_inl] at hh
      rcases hh with ⟨ne,⟨eq,a⟩|⟨eq,a⟩⟩
      · exact Or.inl ⟨w,rfl,fun e => ne (congrArg Sum.inl e),eq,a⟩
      · exact Or.inl ⟨w,rfl,fun e => ne (congrArg Sum.inl e),eq.symm,by rw [← eq]; exact a⟩
    | inr y =>
      rcases y with k|⟨e,he⟩
      · simp [hm,slot] at no
      rw [hm] at hh
      have eq : edge z = e := by simpa [rel] using hh
      subst e
      exact Or.inr ⟨he,rfl⟩
  have backwards (x y : A) (eq : m x = y) : m y = x := by rw [← eq, inv]
  refine ⟨fun e => used (.inl e),fun e => used (.inr e),?_,?_⟩
  · intro e
    by_cases h : s e = t e
    · have eq : used (.inl e) = false ↔ used (.inr e) = false := by
        constructor
        · intro l
          rcases port (.inl e) l with ⟨w,hw,ne,a,_⟩|⟨hn,_⟩
          · rcases w with j|j
            · exact (ne (congrArg Sum.inl (show e = j from a))).elim
            · change e = j at a
              subst j
              unfold used
              rw [backwards _ _ hw]
              rfl
          exact (hn h).elim
        · intro r
          rcases port (.inr e) r with ⟨w,hw,ne,a,_⟩|⟨hn,_⟩
          · rcases w with j|j
            · change e = j at a
              subst j
              unfold used
              rw [backwards _ _ hw]
              rfl
            · exact (ne (congrArg Sum.inr (show e = j from a))).elim
          exact (hn h).elim
      change used (.inl e) = s e ↔ used (.inr e) = t e
      rw [h]
      grind
    · let dummy : A := .inr (.inr ⟨e,h⟩)
      have mateD : m dummy = .inl (.inl e) ∨ m dummy = .inl (.inr e) := by
        have hh := (SimpleGraph.fromRel_adj rel _ _).mp (adj dummy)
        rcases hm : m dummy with (i|i)|k
        · rw [hm] at hh
          have eq : i = e := by simpa [dummy,rel,edge] using hh
          exact Or.inl (by rw [eq])
        · rw [hm] at hh
          have eq : i = e := by simpa [dummy,rel,edge] using hh
          exact Or.inr (by rw [eq])
        · simp [hm,dummy,rel] at hh
      have one : used (.inl e) = false ∨ used (.inr e) = false := by
        unfold used
        rcases mateD with l|r
        · left; rw [backwards _ _ l]; rfl
        · right; rw [backwards _ _ r]; rfl
      have both : ¬ (used (.inl e) = false ∧ used (.inr e) = false) := by
        rintro ⟨l,r⟩
        rcases port (.inl e) l with ⟨_,_,_,_,eq⟩|⟨_,hl⟩
        · exact h eq
        rcases port (.inr e) r with ⟨_,_,_,_,eq⟩|⟨_,hr⟩
        · exact h eq
        exact Sum.inl_ne_inr (Sum.inl.inj (m.injective (hl.trans hr.symm)))
      change used (.inl e) = s e ↔ used (.inr e) = t e
      grind
  · intro v
    let w : A → ℤ := Sum.elim (fun _ => 0)
      (Sum.elim (fun k => if k.1 = v then 1 else 0) (fun _ => 0))
    have lhs (z : E ⊕ E) :
        w (m (.inl z)) = if atV z = v then (if used z then 1 else 0) else 0 := by
      have hh := (SimpleGraph.fromRel_adj rel _ _).mp (adj (.inl z))
      unfold used
      rcases hm : m (.inl z) with k|(a|d)
      · simp [w,slot]
      · rw [hm] at hh
        have eq : atV z = a.1 := by simpa [rel] using hh
        simp [w,slot,eq]
      · simp [w,slot]
    have rhs (y : (Σ v, Fin (b v)) ⊕ {e : E // s e ≠ t e}) : w (m (.inr y)) = 0 := by
      have hh := (SimpleGraph.fromRel_adj rel _ _).mp (adj (.inr y))
      rcases hm : m (.inr y) with i|j
      · rfl
      · simp [hm,rel] at hh
    have sum := Equiv.sum_comp m w
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type w] at sum
    simp only [lhs, rhs, sum_const_zero, add_zero, Fintype.sum_sum_type] at sum
    have count : (∑ k : Σ z, Fin (b z), if k.1 = v then (1:ℤ) else 0) = b v := by
      rw [Fintype.sum_sigma]
      rw [sum_eq_single v]
      · simp
      · intro i _ ne
        simp [ne]
      · simp
    simp only [w, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add, add_zero, count] at sum
    simp only [sum_filter]
    exact sum

private theorem minimize {X Y : Type} {ok : X → Y → Prop} {score : Y → ℕ}
    (start : ∃ r b, ok r b)
    (improve : ∀ r b, ok r b → 0 < score b → ∃ r' b', ok r' b' ∧ score b' < score b) :
    ∃ r b, ok r b ∧ score b = 0 := by
  classical
  have someValue : ∃ n, ∃ r b, ok r b ∧ score b = n := by
    obtain ⟨r,b,h⟩ := start
    exact ⟨_,r,b,h,rfl⟩
  obtain ⟨r,b,h,eq⟩ := Nat.find_spec someValue
  refine ⟨r,b,h,?_⟩
  by_contra! hne
  obtain ⟨s,c,good,lt⟩ := improve r b h (Nat.pos_of_ne_zero hne)
  exact (Nat.find_min' someValue ⟨s,c,good,rfl⟩).not_gt (lt.trans_eq eq)

private lemma edge_value (r : ℤ) (x u : Bool) :
    sgn x * (r - 6 * (if u = x then 1 else 0)) =
      (if x then r else 6-r) - 6*(if u then 1 else 0) := by
  cases x <;> cases u <;> simp [sgn]

private lemma recover {V E : Type} [DecidableEq V] [Fintype E]
    (src tgt : E → V) (s t : E → Bool) (r : E → ℤ) (b : V → ℕ)
    (bounds : ∀ e, 1 ≤ r e ∧ r e ≤ 5)
    (res : ∀ v, (∑ e ∈ univ.filter (fun e => src e = v), if s e then r e else 6-r e) +
      (∑ e ∈ univ.filter (fun e => tgt e = v), if t e then r e else 6-r e) = 6 * b v)
    (L R : E → Bool) (pair : ∀ e, (L e = s e ↔ R e = t e))
    (deg : ∀ v, (∑ e ∈ univ.filter (fun e => src e = v), if L e then (1:ℤ) else 0) +
      (∑ e ∈ univ.filter (fun e => tgt e = v), if R e then (1:ℤ) else 0) = b v) :
    ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt s t 6 φ := by
  let φ (e : E) := r e - 6 * (if L e = s e then 1 else 0)
  refine ⟨φ,?_,?_⟩
  · intro e
    have := bounds e
    unfold φ
    split <;> rw [abs_lt] <;> omega
  · intro v
    have right (e : E) : sgn (t e) * φ e =
        (if t e then r e else 6-r e) - 6*(if R e then 1 else 0) := by
      unfold φ
      rw [if_congr (pair e) rfl rfl, edge_value]
    have left (e : E) : sgn (s e) * φ e =
        (if s e then r e else 6-r e) - 6*(if L e then 1 else 0) := edge_value _ _ _
    simp only [left,right,sum_sub_distrib,← mul_sum]
    linarith [res v,deg v]

private theorem barrier_free {A : Type} [Finite A] (G : SimpleGraph A)
    (m : A → A) (inv : ∀ x, m (m x) = x) (adj : ∀ x, G.Adj x (m x)) :
    Nat.card {u : Set A // G.IsTutteViolator u} = 0 := by
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun x y => m x = y
      adj_sub := by intro x y h; rw [← h]; exact adj x
      edge_vert := by intros; trivial
      symm := ⟨by intro x y h; rw [← h]; exact inv x⟩ }
  have perfect : M.IsPerfectMatching :=
    Subgraph.isPerfectMatching_iff.mpr fun x => ⟨m x,rfl,fun _ h => Eq.symm h⟩
  have none := SimpleGraph.tutte.mp ⟨M,perfect⟩
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun u => none u.val u.property⟩)

/-- Converse to the slot count. An assignment of end bits creates
a perfect matching by numbering the selected ports at each vertex. -/
private theorem from_bits {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (s t : E → Bool) (b : V → ℕ) (L R : E → Bool)
    (pair : ∀ e, (L e = s e ↔ R e = t e))
    (deg : ∀ v, (∑ e ∈ univ.filter (fun e => src e = v), if L e then (1:ℤ) else 0) +
      (∑ e ∈ univ.filter (fun e => tgt e = v), if R e then (1:ℤ) else 0) = b v) :
    let A := (E ⊕ E) ⊕ ((Σ v, Fin (b v)) ⊕ {e : E // s e ≠ t e})
    let edge : E ⊕ E → E := Sum.elim id id
    let atV : E ⊕ E → V := Sum.elim src tgt
    let rel : A → A → Prop := Sum.elim
      (fun z => Sum.elim
        (fun w => edge z = edge w ∧ s (edge z) = t (edge z))
        (Sum.elim (fun k => atV z = k.1) (fun e => edge z = e.1)))
      (fun _ _ => False)
    Nat.card {u : Set A // (SimpleGraph.fromRel rel).IsTutteViolator u} = 0 := by
  classical
  intro A edge atV rel
  let used : E ⊕ E → Bool := Sum.elim L R
  let S := {z : E ⊕ E // used z = true}
  let key : S → V := fun x => atV x.val
  have sz (v : V) : Fintype.card {x : S // key x = v} = b v := by
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun z => used z = true) (fun z => atV z = v)), Fintype.card_subtype, card_filter,
      Fintype.sum_sum_type]
    have h := deg v
    rw [sum_filter,sum_filter] at h
    rw [← Nat.cast_inj (R := ℤ)]
    push_cast
    simpa only [used, atV, Sum.elim_inl, Sum.elim_inr, ← ite_and, and_comm] using h
  let π : S ≃ (Σ v, Fin (b v)) :=
    (Equiv.sigmaFiberEquiv key).symm.trans
      (Equiv.sigmaCongrRight fun v => Fintype.equivFinOfCardEq (sz v))
  have fibre (z : S) : (π z).1 = atV z.val := rfl
  let dummy (e : {e : E // s e ≠ t e}) : E ⊕ E :=
    if L e.val then .inr e.val else .inl e.val
  let dest (z : E ⊕ E) : A :=
    if h : used z = true then .inr (.inl (π ⟨z,h⟩))
    else if h : s (edge z) = t (edge z) then .inl z.swap
    else .inr (.inr ⟨edge z,h⟩)
  let m : A → A := Sum.elim dest (Sum.elim
    (fun k => .inl (π.symm k).val) (fun e => .inl (dummy e)))
  have agree : ∀ a b l r : Bool, (l = a ↔ r = b) → (a = b ↔ l = r) := by decide
  have eq (e : E) : s e = t e → L e = R e := (agree _ _ _ _ (pair e)).mp
  have ne (e : E) : s e ≠ t e → L e ≠ R e := mt (agree _ _ _ _ (pair e)).mpr
  apply barrier_free (SimpleGraph.fromRel rel) m
  · rintro (z|⟨k,j⟩|⟨e,h⟩)
    · change m (dest z) = _
      by_cases hz : used z = true
      · simp [dest,hz,m]
      rcases z with e|e
      · change ¬ L e = true at hz
        by_cases h : s e = t e
        · have hn := eq e h
          simp [m,dest,used,edge,h,hz,← hn]
        simp [m,dest,used,edge,h,hz,dummy]
      · change ¬ R e = true at hz
        by_cases h : s e = t e
        · have hn := eq e h
          simp [m,dest,used,edge,h,hz,hn]
        have hl : L e = true := by have := ne e h; grind
        simp [m,dest,used,edge,h,hz,dummy,hl]
    · change dest (π.symm ⟨k,j⟩).val = _
      unfold dest
      rw [dif_pos (π.symm ⟨k,j⟩).property]
      simp
    · change dest (dummy ⟨e,h⟩) = _
      by_cases hl : L e = true
      · have hr : R e = false := by have := ne e h; grind
        simp [dummy,hl,dest,used,edge,hr,h]
      simp [dummy,hl,dest,used,edge,h]
  · rintro (z|k|e)
    · change (SimpleGraph.fromRel rel).Adj (.inl z) (dest z)
      rw [SimpleGraph.fromRel_adj]
      unfold dest
      split
      · exact ⟨by simp,Or.inl rfl⟩
      split
      next h =>
        refine ⟨?_,Or.inl ⟨?_,h⟩⟩
        · intro e
          have := Sum.inl.inj e
          cases z <;> cases this
        · cases z <;> rfl
      exact ⟨by simp,Or.inl rfl⟩
    · rw [SimpleGraph.fromRel_adj]
      refine ⟨by simp [m],Or.inr ?_⟩
      change atV (π.symm k).val = k.1
      rw [← fibre,π.apply_symm_apply]
    · rw [SimpleGraph.fromRel_adj]
      refine ⟨by simp [m],Or.inr ?_⟩
      change edge (dummy e) = e.val
      unfold dummy
      split <;> rfl

private theorem pack {V E : Type} [DecidableEq V] [Fintype E]
    (src tgt : E → V) (s t : E → Bool) (φ : E → ℤ)
    (h : IsNowhereZeroFlow src tgt s t 6 φ) :
    ∃ (r : E → ℤ) (b : V → ℕ) (L R : E → Bool),
      ((∀ e, 1 ≤ r e ∧ r e ≤ 5) ∧
        ∀ v, (∑ e ∈ univ.filter (fun e => src e = v), if s e then r e else 6-r e) +
          (∑ e ∈ univ.filter (fun e => tgt e = v), if t e then r e else 6-r e) = 6 * b v) ∧
      (∀ e, (L e = s e ↔ R e = t e)) ∧
      ∀ v, (∑ e ∈ univ.filter (fun e => src e = v), if L e then (1:ℤ) else 0) +
        (∑ e ∈ univ.filter (fun e => tgt e = v), if R e then (1:ℤ) else 0) = b v := by
  let r (e : E) := if φ e < 0 then φ e + 6 else φ e
  let mark (e : E) (x : Bool) := if φ e < 0 then x else !x
  let L (e : E) := mark e (s e)
  let R (e : E) := mark e (t e)
  let count (v : V) := (∑ e ∈ univ.filter (fun e => src e = v), if L e then (1:ℤ) else 0) +
    (∑ e ∈ univ.filter (fun e => tgt e = v), if R e then (1:ℤ) else 0)
  let b (v : V) := (count v).toNat
  have cast (v : V) : (b v : ℤ) = count v := by
    apply Int.toNat_of_nonneg
    unfold count
    exact add_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num))
      (sum_nonneg (fun _ _ => by split <;> norm_num))
  have normalize (e : E) (x : Bool) :
      (if x then r e else 6-r e) = sgn x * φ e + 6 * (if mark e x then 1 else 0) := by
    cases x <;> by_cases he : φ e < 0 <;> simp [r,sgn,mark,he]
    ring
  refine ⟨r,b,L,R,⟨?_,?_⟩,?_,fun v => (cast v).symm⟩
  · intro e
    obtain ⟨nz,bd⟩ := h.1 e
    rw [abs_lt] at bd
    unfold r
    split <;> omega
  · intro v
    rw [cast]
    unfold count L R
    simp only [normalize,sum_add_distrib,← mul_sum]
    linarith [h.2 v]
  · intro e
    by_cases he : φ e < 0 <;> simp [L,R,mark,he]

/-- The nonzero modular 6-flow input (without a prescribed lift). In
ordinary residues, each negative incidence contributes 6-r instead of
-r. Thus the raw sum is nonnegative and its quotient is a slot count. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (s t : E → Bool),
    2 ≤ Fintype.card V → (∃ e, s e = t e) →
    (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt s t k φ) →
    ∃ (r : E → ℤ) (b : V → ℕ),
      (∀ e, 1 ≤ r e ∧ r e ≤ 5) ∧
      ∀ v, (∑ e ∈ univ.filter (fun e => src e = v), if s e then r e else 6-r e) +
        (∑ e ∈ univ.filter (fun e => tgt e = v), if t e then r e else 6-r e) = 6 * b v

/-- Descent on the number of Tutte obstructions. One may change all
residues, and only strict improvement, not elimination in one step, is
asked for. The matching graph itself only sees the demand vector. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (s t : E → Bool),
    2 ≤ Fintype.card V → (∃ e, s e = t e) →
    (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt s t k φ) →
    let ok (r : E → ℤ) (b : V → ℕ) :=
      (∀ e, 1 ≤ r e ∧ r e ≤ 5) ∧
      ∀ v, (∑ e ∈ univ.filter (fun e => src e = v), if s e then r e else 6-r e) +
        (∑ e ∈ univ.filter (fun e => tgt e = v), if t e then r e else 6-r e) = 6 * b v
    let score (b : V → ℕ) :=
      let A := (E ⊕ E) ⊕ ((Σ v, Fin (b v)) ⊕ {e : E // s e ≠ t e})
      let edge : E ⊕ E → E := Sum.elim id id
      let atV : E ⊕ E → V := Sum.elim src tgt
      let rel : A → A → Prop := Sum.elim
        (fun z => Sum.elim
          (fun w => edge z = edge w ∧ s (edge z) = t (edge z))
          (Sum.elim (fun k => atV z = k.1) (fun e => edge z = e.1)))
        (fun _ _ => False)
      Nat.card {u : Set A // (SimpleGraph.fromRel rel).IsTutteViolator u}
    ∀ r b, ok r b → 0 < score b → ∃ r' b', ok r' b' ∧ score b' < score b

theorem main : H1 → H2 → OMA.R_opg_bouchets_6_flow_conjecture_R1.H2 := by
  intro start improve V E _ _ _ src tgt s t size edge flow
  obtain ⟨r,b,⟨bounds,res⟩,zero⟩ := minimize
    (start V E src tgt s t size edge flow)
    (improve V E src tgt s t size edge flow)
  obtain ⟨L,R,pair,deg⟩ := port_assignment src tgt s t b zero
  exact recover src tgt s t r b bounds res L R pair deg


/-- Both modular input and descent are necessary. In fact, a genuine
integer solution gives a new residue vector with no obstruction. -/
theorem necessary (h : OMA.R_opg_bouchets_6_flow_conjecture_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro V E _ _ _ src tgt s t size edge flow
    obtain ⟨φ,hφ⟩ := h V E src tgt s t size edge flow
    obtain ⟨r,b,_,_,ok,_⟩ := pack src tgt s t φ hφ
    exact ⟨r,b,ok⟩
  · intro V E _ _ _ src tgt s t size edge flow ok score _ _ _ pos
    obtain ⟨φ,hφ⟩ := h V E src tgt s t size edge flow
    obtain ⟨r,b,L,R,good,pair,deg⟩ := pack src tgt s t φ hφ
    have zero : score b = 0 := from_bits src tgt s t b L R pair deg
    exact ⟨r,b,good,zero.trans_lt pos⟩

end OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R3
