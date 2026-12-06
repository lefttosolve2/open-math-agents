import OMAStatements.S_mo_460186

/-!
# The first-order zero-one law for finite stochastic block models

Fix the block proportions and the symmetric matrix of edge probabilities.
A pattern of edges from a proposed vertex to a bounded set is feasible if its
block has positive probability and each requested edge or nonedge is possible.
For any fixed depth, two graphs realizing all feasible extensions agree on
every graph sentence of that depth, by a back-and-forth induction.

Under the registered joint probability distribution, disjoint candidate vertices
have independent opportunities to realize a fixed extension conditional on the
labels of the bounded set. A finite product computation gives its missing-witness
probability. A union bound over polynomially many requests shows that the
probability of any feasible extension failing tends to zero. This argument
includes zero-mass blocks, deterministic block pairs and rank-zero sentences.

Source: https://mathoverflow.net/questions/460186
-/

namespace BlockLaw
open FirstOrder FirstOrder.Language

variable {A B K : Type}

structure World (A K : Type) where
  graph : SimpleGraph A
  label : A → K

/-- Allowed labels and oriented adjacency patterns for distinct vertices. -/
structure Laws (K : Type) where
  live : K → Prop
  allowed : K → K → Bool → Prop

noncomputable def edge (g : SimpleGraph A) (x y : A) : Bool := by classical exact decide (g.Adj x y)

@[simp] theorem edge_eq (g : SimpleGraph A) (x y : A) : edge g x y = true ↔ g.Adj x y := by
  classical simp [edge]

def Legal (L : Laws K) (M : World A K) : Prop :=
  (∀ x, L.live (M.label x)) ∧ ∀ x y, x ≠ y →
    L.allowed (M.label x) (M.label y) (edge M.graph x y)

/-- Realization of all feasible one-point extensions over at most R earlier vertices. -/
def Rich (L : Laws K) (M : World A K) (R : ℕ) : Prop :=
  ∀ (s : Finset A), s.card ≤ R → ∀ (c : K), L.live c → ∀ b : s → Bool,
    (∀ v : s, L.allowed c (M.label v) (b v)) →
    ∃ w, w ∉ s ∧ M.label w = c ∧ ∀ v : s, edge M.graph w v = b v

structure Match (M : World A K) (N : World B K) {l : ℕ}
    (x : Fin l → A) (y : Fin l → B) : Prop where
  eqv : ∀ i j, x i = x j ↔ y i = y j
  adj : ∀ i j, M.graph.Adj (x i) (x j) ↔ N.graph.Adj (y i) (y j)
  labels : ∀ i, M.label (x i) = N.label (y i)

theorem Match.symm {M : World A K} {N : World B K} {l : ℕ}
    {x : Fin l → A} {y : Fin l → B} (h : Match M N x y) : Match N M y x :=
  ⟨fun i j => (h.eqv i j).symm,fun i j => (h.adj i j).symm,fun i => (h.labels i).symm⟩

private theorem extend_match {M : World A K} {N : World B K} {l : ℕ}
    {x : Fin l → A} {y : Fin l → B} (h : Match M N x y) (a : A) (b : B)
    (same : ∀ j, a = x j ↔ b = y j)
    (edges : ∀ j, M.graph.Adj a (x j) ↔ N.graph.Adj b (y j))
    (label : M.label a = N.label b) : Match M N (Fin.snoc x a) (Fin.snoc y b) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simpa using same _
    · simpa [eq_comm] using same _
    · simpa using h.eqv _ _
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simpa using edges _
    · simpa [M.graph.adj_comm (x _ ) a,N.graph.adj_comm (y _) b] using edges _
    · simpa using h.adj _ _
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using label
    · simpa using h.labels _

theorem forth {L : Laws K} {M : World A K} {N : World B K} {R l : ℕ}
    {x : Fin l → A} {y : Fin l → B} (h : Match M N x y)
    (lm : Legal L M) (rn : Rich L N R) (small : l ≤ R) (a : A) :
    ∃ b, Match M N (Fin.snoc x a) (Fin.snoc y b) := by
  classical
  by_cases old : ∃ i, x i=a
  · obtain ⟨i,hi⟩ := old
    subst a
    exact ⟨y i,extend_match h _ _ (h.eqv i) (h.adj i) (h.labels i)⟩
  · let s := Finset.univ.image y
    have chooseIndex (v : s) : ∃ j, y j = v.val := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp v.property
      exact ⟨i,hi⟩
    let index (v : s) := Classical.choose (chooseIndex v)
    have agrees (v : s) : y (index v) = v.val := Classical.choose_spec (chooseIndex v)
    let bit (v : s) := edge M.graph a (x (index v))
    have size : s.card ≤ R := (Finset.card_image_le.trans (by simpa using small))
    obtain ⟨b,nb,lab,adj⟩ := rn s size (M.label a) (lm.1 a) bit (by
      intro v
      rw [← agrees v,← h.labels]
      exact lm.2 _ _ (fun e => old ⟨_,e.symm⟩))
    refine ⟨b,extend_match h a b ?_ ?_ lab.symm⟩
    · intro j
      exact iff_of_false (fun e => old ⟨_,e.symm⟩) (fun e => nb (by simp [s,e]))
    · intro j
      let v : s := ⟨y j,by simp [s]⟩
      have e : x (index v) = x j := (h.eqv _ _).mpr (agrees v)
      have step := adj v
      change edge N.graph b (y j) = edge M.graph a (x (index v)) at step
      rw [e] at step
      rw [← edge_eq,← edge_eq,step]

end BlockLaw

namespace BlockLaw
open FirstOrder FirstOrder.Language
variable {K A B : Type}

def depth {l : ℕ} : Language.graph.BoundedFormula Empty l → ℕ
  | .falsum | .equal .. | .rel .. => 0
  | .imp x y => max (depth x) (depth y)
  | .all x => depth x + 1

private def coord {l : ℕ} (t : Language.graph.Term (Empty ⊕ Fin l)) : Fin l :=
  match t with
  | .var (.inl v) => v.elim
  | .var (.inr v) => v
  | .func f _ => nomatch f

private theorem term_at {l : ℕ} (G : SimpleGraph A) (x : Fin l → A)
    (t : Language.graph.Term (Empty ⊕ Fin l)) :
    letI := G.structure
    t.realize (Sum.elim Empty.elim x) = x (coord t) := by
  cases t with
  | var i => cases i with
    | inl e => exact e.elim
    | inr v => rfl
  | func f _ => nomatch f

private def eval {l : ℕ} (G : SimpleGraph A) (x : Fin l → A)
    (f : Language.graph.BoundedFormula Empty l) : Prop :=
  letI := G.structure
  f.Realize Empty.elim x

theorem transfer {R : ℕ} {L : Laws K} (M : World A K) (N : World B K)
    (lm : Legal L M) (ln : Legal L N) (rm : Rich L M R) (rn : Rich L N R)
    {l : ℕ} (f : Language.graph.BoundedFormula Empty l)
    (x : Fin l → A) (y : Fin l → B) (h : Match M N x y) (small : l+depth f ≤ R) :
    eval M.graph x f ↔ eval N.graph y f := by
  induction f with
  | falsum => rfl
  | equal t u =>
    simp only [eval,BoundedFormula.Realize,term_at]
    exact h.eqv _ _
  | rel rel ts =>
    change graphRel _ at rel
    cases rel
    change M.graph.Adj _ _ ↔ N.graph.Adj _ _
    simp only [term_at]
    exact h.adj _ _
  | imp f g ihf ihg =>
    change (eval M.graph x f → eval M.graph x g) ↔ (eval N.graph y f → eval N.graph y g)
    simp only [depth] at small
    rw [ihf x y h (by omega),ihg x y h (by omega)]
  | all f ih =>
    change (∀ a, eval M.graph (Fin.snoc x a) f) ↔ (∀ b, eval N.graph (Fin.snoc y b) f)
    simp only [depth] at small
    constructor
    · intro allM b
      obtain ⟨a,hab⟩ := forth h.symm ln rm (by omega) b
      exact (ih _ _ hab.symm (by omega)).mp (allM a)
    · intro allN a
      obtain ⟨b,hab⟩ := forth h lm rn (by omega) a
      exact (ih _ _ hab (by omega)).mpr (allN b)

/-- All compatible rich finite models, possibly of different sizes, agree on a
given sentence once its quantifier depth fits the extension budget. -/
theorem sentence_transfer {k n n' : ℕ} (L : Laws (Fin k))
    (M : World (Fin n) (Fin k)) (N : World (Fin n') (Fin k)) (f : Language.graph.Sentence)
    (lm : Legal L M) (ln : Legal L N) (rm : Rich L M (depth f)) (rn : Rich L N (depth f)) :
    OMA.S_mo_460186.satisfies M.graph f ↔ OMA.S_mo_460186.satisfies N.graph f := by
  unfold OMA.S_mo_460186.satisfies Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (default : Empty → Fin n) Empty.elim,
      Subsingleton.elim (default : Empty → Fin n') Empty.elim]
  apply transfer M N lm ln rm rn f default default
  · exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  · simp

end BlockLaw

namespace BlockLaw
open OMA.S_mo_460186

abbrev PairIndex (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def decode {n : ℕ} (t : PairIndex n → Bool) : SimpleGraph (Fin n) where
  Adj a b := if h : a < b then t ⟨(a,b),h⟩ = true else
    if h : b < a then t ⟨(b,a),h⟩ = true else False
  symm := ⟨by
    intro a b
    rcases lt_trichotomy a b with h|rfl|h
    · simp [h,not_lt.mpr h.le]
    · simp
    · simp [h,not_lt.mpr h.le]⟩
  loopless := ⟨by simp⟩

private theorem forward_edge {n : ℕ} (t : PairIndex n → Bool) (e : PairIndex n) :
    (decode t).Adj e.val.1 e.val.2 ↔ t e = true := by simp [decode,e.property]

noncomputable def graphBits (n : ℕ) : SimpleGraph (Fin n) ≃ (PairIndex n → Bool) where
  toFun G e := edge G e.val.1 e.val.2
  invFun t := decode t
  left_inv G := by
    ext a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [decode,h]
    · simp
    · simp [decode,h,not_lt.mpr h.le,G.adj_comm b a]
  right_inv t := by
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [edge_eq,forward_edge]

def trial (x : ℝ) (b : Bool) : ℝ := if b then x else 1-x

theorem trial_sum (x : ℝ) : ∑ b : Bool, trial x b = 1 := by simp [trial]

theorem bit_weight {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (z : Fin n → Fin k) (t : PairIndex n → Bool) :
    sampleWeight p W z (decode t) =
      (∏ i, p (z i)) * ∏ e : PairIndex n, trial (W (z e.val.1) (z e.val.2)) (t e) := by
  classical
  unfold sampleWeight
  congr 1
  rw [Finset.prod_subtype (p := fun e : Fin n × Fin n => e.1<e.2) _ (by simp) _]
  apply Finset.prod_congr rfl
  intro e _
  rw [if_congr (forward_edge t e) rfl rfl]
  rfl

theorem sum_independent {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] (f : A → B → ℝ) :
    ∑ t : A → B, ∏ a, f a (t a) = ∏ a, ∑ b, f a b := by
  classical
  simpa using Finset.sum_prod_piFinset (Finset.univ : Finset B) f

theorem sum_graph_weights {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (z : Fin n → Fin k) : ∑ G : SimpleGraph (Fin n), sampleWeight p W z G = ∏ i, p (z i) := by
  classical
  rw [← (graphBits n).symm.sum_comp (sampleWeight p W z)]
  change (∑ t, sampleWeight p W z (decode t)) = _
  simp_rw [bit_weight]
  rw [← Finset.mul_sum,sum_independent]
  simp [trial]

theorem total_weight {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∑ i, p i = 1) : (∑ z : Fin n → Fin k, ∑ G : SimpleGraph (Fin n), sampleWeight p W z G) = 1 := by
  classical
  simp_rw [sum_graph_weights]
  rw [sum_independent (fun _ i => p i)]
  simp [hp]

def support {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) : Laws (Fin k) :=
  ⟨fun i => 0 < p i,fun i j b => 0 < trial (W i j) b⟩

theorem weight_nonneg {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin n → Fin k) (G : SimpleGraph (Fin n)) : 0 ≤ sampleWeight p W z G := by
  classical
  apply mul_nonneg (Finset.prod_nonneg (fun _ _ => hp _)) (Finset.prod_nonneg ?_)
  intro e _
  split <;> have h := hw (z e.1) (z e.2) <;> simp only [Set.mem_Icc] at h <;> linarith

end BlockLaw

namespace BlockLaw
open OMA.S_mo_460186

theorem legal_of_weight_ne_zero {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (ws : ∀ i j, W i j = W j i)
    (z : Fin n → Fin k) (G : SimpleGraph (Fin n)) (nz : sampleWeight p W z G ≠ 0) :
    Legal (support p W) ⟨G,z⟩ := by
  classical
  unfold sampleWeight at nz
  have fac := mul_ne_zero_iff.mp nz
  have pos (i j : Fin n) (hij : i < j) : 0 < trial (W (z i) (z j)) (edge G i j) := by
    have entry := (Finset.prod_ne_zero_iff.mp fac.2) (i,j) (by simp [hij])
    have bounds := hw (z i) (z j)
    by_cases h : G.Adj i j <;> simp [h,edge,trial] at entry ⊢ <;> rcases bounds with ⟨_,_⟩ <;> grind
  constructor
  · intro i
    exact lt_of_le_of_ne (hp _) ((Finset.prod_ne_zero_iff.mp fac.1 i (Finset.mem_univ i)).symm)
  · intro i j ne
    change 0 < trial (W (z i) (z j)) (edge G i j)
    rcases lt_or_gt_of_ne ne with h|h
    · exact pos i j h
    · have e : edge G i j = edge G j i := by
        apply Bool.eq_iff_iff.mpr
        simp [G.adj_comm i j]
      rw [ws (z i) (z j),e]
      exact pos j i h

theorem positive_support {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (ws : ∀ i j, W i j = W j i) (z : Fin n → Fin k) (G : SimpleGraph (Fin n))
    (bad : ¬ Legal (support p W) ⟨G,z⟩) : sampleWeight p W z G = 0 :=
  not_not.mp (fun nz => bad (legal_of_weight_ne_zero p W hp hw ws _ _ nz))

end BlockLaw

namespace BlockLaw
section Finite
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
open Classical

noncomputable def average (w : I → D → ℝ) (F : (I → D) → ℝ) : ℝ := by
  classical exact ∑ t, (∏ i, w i (t i)) * F t

theorem avg_const (w : I → D → ℝ) (norm : ∀ i, ∑ d, w i d = 1) (a : ℝ) :
    average w (fun _ => a) = a := by
  classical
  rw [average,← Finset.sum_mul,sum_independent]
  simp [norm]

theorem avg_reindex (e : J ≃ I) (w : I → D → ℝ) (F : (J → D) → ℝ) :
    average w (fun t => F (t ∘ e)) = average (fun j => w (e j)) F := by
  classical
  let E : (I → D) ≃ (J → D) :=
    ⟨fun t => t ∘ e,fun t => t ∘ e.symm,by intro t; ext; simp,by intro t; ext; simp⟩
  unfold average
  apply Fintype.sum_equiv E
  intro t
  rw [← e.prod_comp (fun i => w i (t i))]
  rfl

theorem avg_split (h : I → Prop) [DecidablePred h] (w : I → D → ℝ)
    (F : (I → D) → ℝ) :
    let e := Equiv.piEquivPiSubtypeProd h (fun _ => D)
    average w F = average (fun i : Subtype h => w i) (fun u =>
      average (fun i : {i // ¬ h i} => w i) (fun v => F (e.symm (u,v)))) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd h (fun _ => D)
  dsimp only
  unfold average
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr (by ext z; simp)
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr (by ext z; simp)
  intro v _
  rw [← Fintype.prod_subtype_mul_prod_subtype h]
  have sub (a : Subtype h) : e.symm (u,v) a = u a := by
    simp [e,Equiv.piEquivPiSubtypeProd,a.property]
  have comp (a : {i // ¬ h i}) : e.symm (u,v) a = v a := by
    simp [e,Equiv.piEquivPiSubtypeProd,a.property]
  simp only [sub,comp,mul_assoc]
  congr 2

theorem avg_restrict (h : I → Prop) [DecidablePred h] (w : I → D → ℝ)
    (norm : ∀ i, ∑ d, w i d = 1) (F : (Subtype h → D) → ℝ) :
    average w (fun t => F (fun i => t i)) = average (fun i : Subtype h => w i) F := by
  classical
  rw [avg_split h]
  congr 1
  funext u
  have eqn (v : {i // ¬ h i} → D) : (fun i : Subtype h =>
      (Equiv.piEquivPiSubtypeProd h (fun _ => D)).symm (u,v) i) = u := by
    funext i
    simp [Equiv.piEquivPiSubtypeProd,i.property]
  simp only [eqn]
  exact avg_const (fun i : {i // ¬ h i} => w i) (fun i => norm i) _

theorem avg_embed (e : J ↪ I) (w : I → D → ℝ) (norm : ∀ i, ∑ d, w i d = 1)
    (F : (J → D) → ℝ) :
    average w (fun t => F (t ∘ e)) = average (fun j => w (e j)) F := by
  classical
  let q := Equiv.ofInjective e e.injective
  have one := avg_restrict (fun i => i ∈ Set.range e) w norm
    (fun t => F (t ∘ q))
  apply one.trans
  convert! (avg_reindex q (fun i => w i.val) F) using 2

end Finite

/-- Independent array rows multiply, including arbitrary functions of each row. -/
theorem avg_rows {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    (w : I × J → D → ℝ) (F : I → (J → D) → ℝ) :
    average w (fun t => ∏ i, F i (fun j => t (i,j))) =
      ∏ i, average (fun j => w (i,j)) (F i) := by
  classical
  let : DecidableEq (I × J) := Classical.decEq _
  unfold average
  calc
    _ = ∑ r : I → J → D, ∏ i, ((∏ j, w (i,j) (r i j))*F i (r i)) := by
      apply Fintype.sum_equiv (Equiv.curry I J D)
      intro t
      rw [Fintype.prod_prod_type,Finset.prod_mul_distrib]
      rfl
    _ = _ := sum_independent (fun i t => (∏ j, w (i,j) (t j))*F i t)

end BlockLaw

namespace BlockLaw
open OMA.S_mo_460186
open Classical

def pairOf {n : ℕ} (a b : Fin n) (ne : a ≠ b) : PairIndex n :=
  if h : a < b then ⟨(a,b),h⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt h) ne.symm⟩

theorem pair_cases {n : ℕ} (a b : Fin n) (ne : a ≠ b) :
    (pairOf a b ne).val = (a,b) ∨ (pairOf a b ne).val = (b,a) := by
  unfold pairOf; split <;> simp

private theorem pair_same {n : ℕ} (t : PairIndex n → Bool) (a b : Fin n) (ne : a ≠ b) :
    t (pairOf a b ne) = edge (decode t) a b := by
  apply Bool.eq_iff_iff.mpr
  rw [edge_eq]
  by_cases h : a<b <;> simp [decode,pairOf,h,show ¬a<b → b<a by omega]

def stars {n : ℕ} (s : Finset (Fin n)) : ({v // v ∉ s} × s) ↪ PairIndex n where
  toFun y := pairOf y.1 y.2 (fun e => y.1.property (e ▸ y.2.property))
  inj' := by
    rintro ⟨v,u⟩ ⟨v',u'⟩ h
    have eq := congrArg Subtype.val h
    dsimp at eq
    rcases pair_cases (n:=n) v.val u.val (fun e => v.property (e ▸ u.property)) with a|a <;>
      rcases pair_cases (n:=n) v'.val u'.val (fun e => v'.property (e ▸ u'.property)) with b|b <;> rw [a,b] at eq <;>
      simp only [Prod.mk.injEq] at eq
    · exact Prod.ext (Subtype.ext eq.1) (Subtype.ext eq.2)
    · exact (v.property (eq.1 ▸ u'.property)).elim
    · exact (v.property (eq.2 ▸ u'.property)).elim
    · exact Prod.ext (Subtype.ext eq.2) (Subtype.ext eq.1)

noncomputable def miss {J D : Type} (active : Prop) (b t : J → D) : ℝ := by
  classical exact if active ∧ t=b then 0 else 1

theorem miss_mass {J D : Type} [Fintype J] [Fintype D] (w : J → D → ℝ)
    (norm : ∀ j, ∑ d, w j d = 1) (active : Prop) (b : J → D) :
    average w (miss active b) = if active then 1 - ∏ j, w j (b j) else 1 := by
  classical
  by_cases h : active
  · have point (t : J → D) : (∏ j, w j (t j)) * miss active b t =
        (∏ j, w j (t j)) - (if t=b then (∏ j, w j (b j)) else 0) := by
      by_cases e : t=b <;> simp [miss,h,e]
    simp only [average,point,Finset.sum_sub_distrib]
    rw [sum_independent]; simp [norm,h]
  · have he : miss active b = fun _ => 1 := by funext t; simp [miss,h]
    rw [he,if_neg h,avg_const w norm]

def Missing {k n : ℕ} (s : Finset (Fin n)) (c : Fin k) (b : s → Bool)
    (z : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : {v // v ∉ s}, z v = c → ¬ ∀ u : s, edge G v u = b u

noncomputable def coin {k n : ℕ} (W : Fin k → Fin k → ℝ) (z : Fin n → Fin k)
    (e : PairIndex n) := trial (W (z e.val.1) (z e.val.2))

theorem coin_star {k n : ℕ} (W : Fin k → Fin k → ℝ) (symm : ∀ i j, W i j=W j i)
    (z : Fin n → Fin k) (s : Finset (Fin n)) (y : {v // v ∉ s} × s) (b : Bool) :
    coin W z (stars s y) b = trial (W (z y.1) (z y.2)) b := by
  unfold coin
  rcases pair_cases (n:=n) y.1.val y.2.val (fun e => y.1.property (e ▸ y.2.property)) with h|h <;> change (stars s y).val = _ at h <;> rw [h]
  simp only; rw [symm (z y.2) (z y.1)]

theorem missing_rows {k n : ℕ} (s : Finset (Fin n)) (c : Fin k) (b : s → Bool)
    (z : Fin n → Fin k) (t : PairIndex n → Bool) :
    (if Missing s c b z (decode t) then (1 : ℝ) else 0) =
      ∏ v : {v // v ∉ s}, miss (z v=c) b (fun u => t (stars s (v,u))) := by
  classical
  have row_ok (v : {v // v ∉ s}) :
      (fun u : s => t (stars s (v,u))) = b ↔ ∀ u : s, edge (decode t) v u = b u := by
    rw [funext_iff]; apply forall_congr'; intro u
    rw [show t (stars s (v,u))=edge (decode t) v u from pair_same t v.val u.val (fun eq => v.property (eq ▸ u.property))]
  by_cases good : Missing s c b z (decode t)
  · rw [if_pos good]
    symm
    apply Finset.prod_eq_one
    intro v _
    unfold miss
    exact if_neg (fun h => good v h.1 ((row_ok v).mp h.2))
  · rw [if_neg good]
    unfold Missing at good
    push Not at good
    obtain ⟨v,hc,hb⟩ := good
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [miss,hc,(row_ok v).mpr hb]

theorem conditional_missing {k n : ℕ} (W : Fin k → Fin k → ℝ) (symm : ∀ i j, W i j=W j i)
    (s : Finset (Fin n)) (c : Fin k) (b : s → Bool) (z : Fin n → Fin k) :
    average (coin W z) (fun t => if Missing s c b z (decode t) then 1 else 0) =
      ∏ v : {v // v ∉ s}, if z v=c then 1 - ∏ u : s, trial (W c (z u)) (b u) else 1 := by
  classical
  simp_rw [missing_rows]
  let F (r : ({v // v ∉ s} × s) → Bool) := ∏ v : {v // v ∉ s}, miss (z v=c) b (fun u => r (v,u))
  change average _ (fun t => F (t ∘ (stars s))) = _
  rw [avg_embed (stars s) (coin W z) (fun _ => trial_sum _) F]
  unfold F
  rw [avg_rows]
  apply Finset.prod_congr rfl
  intro v _
  rw [miss_mass (fun j => coin W z (stars s (v,j))) (fun _ => trial_sum _)]
  simp_rw [coin_star W symm]
  by_cases e : z v=c <;> simp [e]

end BlockLaw

namespace BlockLaw
open OMA.S_mo_460186 Classical

noncomputable def mass {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (E : (Fin n → Fin k) → SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ z, ∑ G, if E z G then sampleWeight p W z G else 0

theorem mass_bits {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (E : (Fin n → Fin k) → SimpleGraph (Fin n) → Prop) :
    mass p W E = average (fun _ i => p i) (fun z =>
      average (coin W z) (fun t => if E z (decode t) then 1 else 0)) := by
  classical
  unfold mass average
  apply Finset.sum_congr (by ext; simp)
  intro z _
  rw [← (graphBits n).symm.sum_comp (fun G => if E z G then sampleWeight p W z G else 0),
      Finset.mul_sum]
  apply Finset.sum_congr (by ext; simp)
  intro t _
  change (if E z (decode t) then sampleWeight p W z (decode t) else 0) = _
  by_cases h : E z (decode t) <;> simp [h,bit_weight,coin]

theorem avg_delta {I D : Type} [Fintype I] [Fintype D] (w : I → D → ℝ)
    (b : I → D) (a : ℝ) :
    average w (fun u => if u=b then a else 0) = (∏ i, w i (b i))*a := by
  classical simp [average,mul_ite]

theorem avg_product {I D : Type} [Fintype I] [Fintype D] (w f : I → D → ℝ) :
    average w (fun t => ∏ i, f i (t i)) = ∏ i, ∑ d, w i d * f i d := by
  classical
  simp only [average,← Finset.prod_mul_distrib]
  exact sum_independent (fun i d => w i d * f i d)

theorem avg_miss_color {k : ℕ} (p : Fin k → ℝ) (hp : ∑ d, p d = 1) (c : Fin k) (Q : ℝ) :
    (∑ d, p d * (if d=c then 1-Q else 1)) = 1 - p c * Q := by
  classical
  have step (d : Fin k) : p d * (if d=c then 1-Q else 1) =
      p d - (if d=c then p c * Q else 0) := by
    by_cases e : d=c <;> simp [e] <;> ring
  simp [step,Finset.sum_sub_distrib,hp]

def Event {k n : ℕ} (s : Finset (Fin n)) (τ : s → Fin k) (c : Fin k)
    (b : s → Bool) (z : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop :=
  (fun i : s => z i) = τ ∧ Missing s c b z G

theorem fixed_mass {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∑ d, p d = 1) (ws : ∀ i j, W i j=W j i)
    (s : Finset (Fin n)) (τ : s → Fin k) (c : Fin k) (b : s → Bool) :
    mass p W (Event s τ c b) = (∏ u : s, p (τ u)) *
      (1 - p c * ∏ u : s, trial (W c (τ u)) (b u)) ^ (n - s.card) := by
  classical
  let Q := ∏ u : s, trial (W c (τ u)) (b u)
  let F (z : Fin n → Fin k) := if (fun u : s => z u) = τ then
    ∏ v : {v // v ∉ s}, (if z v = c then 1-Q else 1) else 0
  have inner (z : Fin n → Fin k) : average (coin W z)
      (fun t => if Event s τ c b z (decode t) then 1 else 0) = F z := by
    by_cases h : (fun u : s => z u) = τ
    · simp only [Event,h,true_and,F,if_true]
      rw [conditional_missing W ws]
      simp only [Q,show ∀ u : s, z u = τ u from fun u => congrFun h u]
    · simp only [Event,h,false_and,if_false,F]
      exact avg_const _ (fun _ => trial_sum _) 0
  rw [mass_bits]
  simp_rw [inner]
  rw [avg_split (fun v => v ∈ s)]
  let e := Equiv.piEquivPiSubtypeProd (fun v => v ∈ s) (fun _ => Fin k)
  have inner' (u : s → Fin k) :
      average (fun _ d => p d) (fun v : {v // v ∉ s} → Fin k => F (e.symm (u,v))) =
        if u=τ then (1-p c*Q)^(n-s.card) else 0 := by
    have eq (v : {v // v ∉ s} → Fin k) : (fun i : s => e.symm (u,v) i) = u := by
      funext i; simp [e,Equiv.piEquivPiSubtypeProd,i.property]
    have other (v : {v // v ∉ s} → Fin k) (i : {v // v ∉ s}) : e.symm (u,v) i = v i := by
      simp [e,Equiv.piEquivPiSubtypeProd,i.property]
    have rep (v : {v // v ∉ s} → Fin k) : F (e.symm (u,v)) =
        if u=τ then ∏ i : {v // v ∉ s}, (if v i=c then 1-Q else 1) else 0 := by
      unfold F
      rw [eq]
      simp_rw [other]
    simp_rw [rep]
    by_cases h : u=τ
    · simp only [if_pos h]
      rw [avg_product (fun _ d => p d) (fun (_ : {v // v ∉ s}) d => if d=c then 1-Q else 1)]
      simp_rw [avg_miss_color p hp c Q]
      simp [Fintype.card_subtype_compl]
    · simp only [if_neg h]
      exact avg_const _ (fun _ => hp) 0
  have target := avg_delta (fun (_ : s) d => p d) τ ((1-p c*Q)^(n-s.card))
  convert! target using 1
  congr 1
  · apply Subsingleton.elim
  · funext u
    convert! inner' u using 1
    by_cases h : u=τ <;> simp [h]

end BlockLaw

namespace BlockLaw
open OMA.S_mo_460186 Classical

theorem uniform_floor {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (∀ c, 0 < p c → δ ≤ p c) ∧
      ∀ i j b, 0 < trial (W i j) b → δ ≤ trial (W i j) b := by
  classical
  let vals := (Finset.univ.image p) ∪ (Finset.univ.image
    (fun a : Fin k × Fin k × Bool => trial (W a.1 a.2.1) a.2.2))
  let pos := insert (1/2 : ℝ) (vals.filter (0 < ·))
  have half : (1/2 : ℝ) ∈ pos := Finset.mem_insert_self _ _
  have low := pos.min'_le _ half
  refine ⟨pos.min' ⟨_,half⟩, ?_, lt_of_le_of_lt low (by norm_num), ?_, ?_⟩
  · have h := pos.min'_mem ⟨_,half⟩
    rcases Finset.mem_insert.mp h with h|h
    · rw [h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  · intro c hc
    exact pos.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ c)),hc⟩))
  · intro i j b hb
    exact pos.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,j,b))),hb⟩))

theorem label_le_one {k : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i=1) (i : Fin k) :
    p i ≤ 1 := by
  rw [← norm]
  exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)

theorem trial_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ trial x b ∧ trial x b ≤ 1 := by
  rcases hx with ⟨_,_⟩
  cases b <;> simp only [trial,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith

theorem q_bounds {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) (R : ℕ) :
    0 < 1-δ^(R+1) ∧ 1-δ^(R+1) < 1 :=
  ⟨sub_pos.mpr (pow_lt_one₀ hd.le h1 (by omega)),sub_lt_self _ (pow_pos hd _)⟩

def Feasible {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (s : Finset (Fin n)) (τ : s → Fin k) (c : Fin k) (b : s → Bool) : Prop :=
  0 < p c ∧ ∀ u : s, 0 < trial (W c (τ u)) (b u)

theorem fixed_le {k n R : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ d, p d = 1) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (ws : ∀ i j, W i j=W j i) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1)
    (pd : ∀ c, 0 < p c → δ ≤ p c) (wd : ∀ i j b, 0 < trial (W i j) b → δ ≤ trial (W i j) b)
    (s : Finset (Fin n)) (small : s.card ≤ R) (τ : s → Fin k) (c : Fin k) (b : s → Bool)
    (ok : Feasible p W s τ c b) :
    mass p W (Event s τ c b) ≤ (1-δ^(R+1))^(n-R) := by
  classical
  rw [fixed_mass p W norm ws]
  let f (u : s) := trial (W c (τ u)) (b u)
  let Q := ∏ u : s, f u
  have lo : δ^s.card ≤ Q := by
    simpa [Q] using Finset.prod_le_prod (s:=Finset.univ) (f:=fun (_ : s) => δ)
      (g:=f) (fun _ _ => hd.le) (fun u _ => wd _ _ _ (ok.2 u))
  have pos : 0 ≤ Q := (pow_nonneg hd.le _).trans lo
  have hi : Q ≤ 1 := by
    simpa [Q] using Finset.prod_le_prod (s:=Finset.univ) (f:=f) (g:=fun _ => (1:ℝ))
      (fun u _ => (trial_unit (hw _ _) _).1) (fun u _ => (trial_unit (hw _ _) _).2)
  have lab : (∏ u : s, p (τ u)) ≤ 1 := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun u : s => p (τ u)) (g:=fun _ => (1:ℝ))
      (fun u _ => hp _) (fun u _ => label_le_one p hp norm _)
  have chance : δ^(R+1) ≤ p c * Q := by
    rw [pow_succ]
    calc
      δ^R * δ ≤ Q * p c := mul_le_mul ((pow_le_pow_of_le_one hd.le h1.le small).trans lo)
        (pd _ ok.1) hd.le pos
      _ = _ := mul_comm _ _
  have nz : 0 ≤ 1-p c*Q :=
    sub_nonneg.mpr ((mul_le_mul (label_le_one p hp norm c) hi pos zero_le_one).trans_eq (one_mul _))
  have q := q_bounds hd h1 R
  change (∏ u : s, p (τ u)) * (1-p c*Q)^(n-s.card) ≤ _
  calc
    _ ≤ (1-p c*Q)^(n-s.card) := mul_le_of_le_one_left (pow_nonneg nz _) lab
    _ ≤ (1-δ^(R+1))^(n-s.card) := pow_le_pow_left₀ nz (sub_le_sub_left chance 1) _
    _ ≤ _ := pow_le_pow_of_le_one q.1.le q.2.le (by omega)

end BlockLaw

namespace BlockLaw
open OMA.S_mo_460186 Classical

abbrev Requests (k n R : ℕ) := (r : Fin (R+1)) ×
  (s : ↥((Finset.univ : Finset (Fin n)).powersetCard r)) ×
    (s.val → Fin k) × Fin k × (s.val → Bool)

theorem requests_card (k n R : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (Requests k n R) ≤ (R+1) * ((n^R) * (k^R * (k*2^R))) := by
  classical
  unfold Requests
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (R+1), (n^R) * (k^R * (k*2^R)) := by
      apply Finset.sum_le_sum
      intro r _
      rw [Fintype.card_sigma]
      have hr : r.val ≤ R := by omega
      calc
        _ ≤ ∑ _ : ↥((Finset.univ : Finset (Fin n)).powersetCard r),
            k^R * (k*2^R) := by
          apply Finset.sum_le_sum
          intro s _
          have hs := (Finset.mem_powersetCard.mp s.property).2
          simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
            Fintype.card_coe,hs]
          gcongr <;> omega
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,
            Finset.card_powersetCard,Fintype.card_fin,nsmul_eq_mul]
          gcongr
          exact (Nat.choose_le_pow n r).trans (Nat.pow_le_pow_right hn hr)
    _ = _ := by simp

def fails {k n R : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (i : Requests k n R) (z : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop :=
  Feasible p W i.2.1.val i.2.2.1 i.2.2.2.1 i.2.2.2.2 ∧
  Event i.2.1.val i.2.2.1 i.2.2.2.1 i.2.2.2.2 z G

theorem covered {k n R : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (z : Fin n → Fin k) (G : SimpleGraph (Fin n))
    (h : ¬ Rich (support p W) ⟨G,z⟩ R) : ∃ i : Requests k n R, fails p W i z G := by
  classical
  unfold Rich at h
  push Not at h
  obtain ⟨s,small,c,hc,b,ok,missing⟩ := h
  let r : Fin (R+1) := ⟨s.card, by omega⟩
  have hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard r := by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩
  refine ⟨⟨r,⟨s,hs⟩,(fun i => z i),c,b⟩,⟨hc,ok⟩,rfl,?_⟩
  intro v hv hb
  obtain ⟨u,hu⟩ := missing v v.property hv
  exact hu (hb u)

theorem union_le {I : Type} [Fintype I] {k n : ℕ}
    (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (A : (Fin n → Fin k) → SimpleGraph (Fin n) → Prop)
    (B : I → (Fin n → Fin k) → SimpleGraph (Fin n) → Prop)
    (hit : ∀ z G, A z G → ∃ i, B i z G) : mass p W A ≤ ∑ i, mass p W (B i) := by
  classical
  unfold mass
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (i : I) z =>
    ∑ G, if B i z G then sampleWeight p W z G else 0)]
  apply Finset.sum_le_sum
  intro z _
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (i : I) G =>
    if B i z G then sampleWeight p W z G else 0)]
  apply Finset.sum_le_sum
  intro G _
  have nonneg (i : I) : 0 ≤ (if B i z G then sampleWeight p W z G else 0) := by
    split <;> first | exact weight_nonneg p W hp hw _ _ | rfl
  by_cases h : A z G
  · obtain ⟨i,hi⟩ := hit z G h
    rw [if_pos h]
    exact (if_pos hi : (if B i z G then sampleWeight p W z G else 0) = _).symm.le.trans
      (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i))
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun i _ => nonneg i)

theorem nonrich_bound {k n R : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ d, p d = 1) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (ws : ∀ i j, W i j=W j i) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1)
    (pd : ∀ c, 0 < p c → δ ≤ p c) (wd : ∀ i j b, 0 < trial (W i j) b → δ ≤ trial (W i j) b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    mass (n:=n) p W (fun z G => ¬Rich (support p W) ⟨G,z⟩ R) ≤
      (((R+1) * (n^R * (k^R*(k*2^R))) : ℕ) : ℝ) * (1-δ^(R+1))^(n-R) := by
  classical
  have q := q_bounds hd h1 R
  calc
    _ ≤ ∑ i : Requests k n R, mass p W (fails p W i) :=
      union_le p W hp hw _ _ (covered p W)
    _ ≤ ∑ _ : Requests k n R, (1-δ^(R+1))^(n-R) := by
      apply Finset.sum_le_sum
      rintro ⟨r,s,τ,c,b⟩ _
      have small := (Finset.mem_powersetCard.mp s.property).2
      by_cases ok : Feasible p W s.val τ c b
      · have eq : fails p W (⟨r,⟨s,τ,c,b⟩⟩ : Requests k n R) = Event s.val τ c b := by
          funext z G; simp [fails,ok]
        rw [eq]
        exact fixed_le (R:=R) p W hp norm hw ws hd h1 pd wd s.val (by omega) τ c b ok
      · simp [mass,fails,ok,pow_nonneg q.1.le]
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg q.1.le _)
      exact_mod_cast requests_card k n R hn hk

end BlockLaw

namespace BlockLaw
open OMA.S_mo_460186 Classical Filter Topology

private theorem envelope_limit (k R : ℕ) {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    Tendsto (fun n : ℕ => (((R+1)*(n^R*(k^R*(k*2^R))) : ℕ) : ℝ) * q^(n-R))
      atTop (𝓝 0) := by
  let C : ℝ := (R+1 : ℕ) * ((k^R*(k*2^R) : ℕ) : ℝ) / q^R
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one R hq.le h1).const_mul C
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop R] with n hn
  have poweq : q^n = q^(n-R)*q^R := by rw [← pow_add,Nat.sub_add_cancel hn]
  dsimp [C]
  push_cast
  rw [poweq]
  field_simp

theorem negligible {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ d, p d = 1) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (ws : ∀ i j, W i j=W j i) (R : ℕ)
    (E : (n : ℕ) → (Fin n → Fin k) → SimpleGraph (Fin n) → Prop)
    (reject : ∀ n z G, Legal (support p W) ⟨G,z⟩ → Rich (support p W) ⟨G,z⟩ R → ¬ E n z G) :
    Tendsto (fun n => mass p W (E n)) atTop (𝓝 0) := by
  classical
  obtain ⟨δ,hd,h1,pd,wd⟩ := uniform_floor p W
  have q := q_bounds hd h1 R
  apply squeeze_zero' _ _ (envelope_limit k R q.1 q.2)
  · apply Eventually.of_forall
    intro n
    apply Finset.sum_nonneg
    intro z _
    apply Finset.sum_nonneg
    intro G _
    split <;> first | exact weight_nonneg p W hp hw _ _ | rfl
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply le_trans _ (nonrich_bound p W hp norm hw ws hd h1 pd wd hn hk)
    unfold mass
    apply Finset.sum_le_sum
    intro z _
    apply Finset.sum_le_sum
    intro G _
    by_cases e : E n z G
    · rw [if_pos e]
      by_cases h : Legal (support p W) ⟨G,z⟩
      · rw [if_pos (fun rich => reject n z G h rich e)]
      · simp [positive_support p W hp hw ws z G h]
    · rw [if_neg e]
      split <;> first | exact weight_nonneg p W hp hw _ _ | rfl

theorem complement {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (norm : ∑ i, p i=1) (f : FirstOrder.Language.graph.Sentence) :
    sentenceProbability p W f n =
      1 - mass p W (fun (_ : Fin n → Fin k) G => ¬satisfies G f) := by
  classical
  apply eq_sub_of_add_eq
  unfold sentenceProbability mass
  rw [← Finset.sum_add_distrib]
  convert! total_weight (n:=n) p W norm using 1
  apply Finset.sum_congr (by ext; simp)
  intro z _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr (by ext; simp)
  intro G _
  by_cases h : satisfies G f <;> simp [h]

theorem zero_one {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ d, p d = 1) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (ws : ∀ i j, W i j=W j i) (f : FirstOrder.Language.graph.Sentence) :
    Tendsto (fun n : ℕ => sentenceProbability p W f (n + 1)) atTop (𝓝 0) ∨
    Tendsto (fun n : ℕ => sentenceProbability p W f (n + 1)) atTop (𝓝 1) := by
  classical
  let L := support p W
  by_cases existsTrue : ∃ (m : ℕ) (M : World (Fin m) (Fin k)),
      Legal L M ∧ Rich L M (depth f) ∧ satisfies M.graph f
  · right
    obtain ⟨m,M,lm,rm,truth⟩ := existsTrue
    have small := negligible hk p W hp norm hw ws (depth f) (fun _ _ G => ¬satisfies G f)
      (by
        intro n z G legal rich no
        exact no ((sentence_transfer L M ⟨G,z⟩ f lm legal rm rich).mp truth))
    have goal := (tendsto_const_nhds (x:=(1:ℝ))).sub small
    rw [sub_zero] at goal
    simp_rw [complement p W norm f]
    exact goal.comp (tendsto_add_atTop_nat 1)
  · left
    have small := negligible hk p W hp norm hw ws (depth f) (fun _ _ G => satisfies G f)
      (by intro n z G legal rich truth; exact existsTrue ⟨n,⟨G,z⟩,legal,rich,truth⟩)
    apply (small.comp (tendsto_add_atTop_nat 1)).congr
    intro n
    change mass p W (fun (_ : Fin (n+1) → Fin k) G => satisfies G f) = sentenceProbability p W f (n+1)
    unfold mass sentenceProbability
    rfl

end BlockLaw

theorem OMA.solution : type_of% @OMA.S_mo_460186.main := by
  intro k hk p W hp norm hw ws f
  exact BlockLaw.zero_one hk p W hp norm hw ws f
