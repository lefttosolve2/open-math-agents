import Mathlib

namespace OMA.S_mo_205847

/-- The unit interval `[0, 1]` used for internal edge lengths in the Boardman-Vogt
`W`-construction. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- Zero length in `[0, 1]`. -/
def zeroLen : UnitInterval := ⟨0, le_rfl, zero_le_one⟩

/-- Unit length in `[0, 1]`. -/
def oneLen : UnitInterval := ⟨1, zero_le_one, le_rfl⟩

/-- Maximum of two edge lengths in `[0, 1]`. -/
def maxLen (a b : UnitInterval) : UnitInterval :=
  ⟨max a.1 b.1, le_max_of_le_left a.2.1, max_le a.2.2 b.2.2⟩

/-- Insertion index for sequential partial composition: plugging at `j : Fin (m + 1)` inside
the block inserted at `i : Fin (k + 1)`. -/
def insIdx {k m : ℕ} (i : Fin (k + 1)) (j : Fin (m + 1)) : Fin (k + m + 1) :=
  ⟨i.1 + j.1,
    (Nat.add_assoc k m 1).symm ▸
      Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ i.2 : i.1 ≤ k) j.2⟩

/-- Shifted second index in parallel partial composition when `i < j`: after replacing slot `i`
by `m` inputs, original slot `j` moves to `j - 1 + m` in `Fin (k + m + 1)`. -/
def parShiftIdx {k m : ℕ} (i j : Fin (k + 2)) (h : i.1 < j.1) : Fin (k + m + 1) :=
  ⟨j.1 - 1 + m,
    Nat.add_right_comm k 1 m ▸
      Nat.add_lt_add_right
        (Nat.sub_lt_right_of_lt_add (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) j.2)
        m⟩

/-- First index in parallel partial composition when `i < j`: after replacing slot `j` by `n`
inputs, original slot `i` stays at `i` in `Fin (k + n + 1)`. -/
def parKeepIdx {k n : ℕ} (i j : Fin (k + 2)) (h : i.1 < j.1) : Fin (k + n + 1) :=
  ⟨i.1,
    Nat.add_right_comm k 1 n ▸
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ j.2))
        (Nat.le_add_right (k + 1) n)⟩

/-- Embeds `k : Fin (m + 1)` (`k ≠ j`) into `Fin (m + n)` skipping the `n`-element block
starting at `j`. -/
def skipBlock {m n : ℕ} (j k : Fin (m + 1)) (hne : k ≠ j) : Fin (m + n) :=
  if hk : k.1 < j.1 then
    ⟨k.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ j.2 : j.1 ≤ m))
      (Nat.le_add_right m n)⟩
  else
    ⟨k.1 - 1 + n,
      Nat.add_lt_add_right
        (Nat.sub_lt_right_of_lt_add
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le j.1)
            (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hk)
              (fun heq => hne (Fin.ext heq.symm)))))
          k.2)
        n⟩

/-- Block permutation `σ ∘_i τ ∈ Σ_{m+n}` induced by `σ ∈ Σ_{m+1}` and `τ ∈ Σ_n` at slot `i`
in a symmetric operad: maps block `i` to block `σ i` via `τ`, and permutes the remaining `m`
singleton inputs according to `σ`. -/
def compPermFun {m n : ℕ} (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin (m + 1))) (τ : Equiv.Perm (Fin n)) (x : Fin (m + n)) : Fin (m + n) :=
  if h1 : x.1 < i.1 then
    let k : Fin (m + 1) := ⟨x.1, Nat.lt_trans h1 i.2⟩
    skipBlock (σ i) (σ k) (fun heq => Nat.lt_irrefl i.1 (congrArg Fin.val (σ.injective heq) ▸ h1))
  else if h2 : x.1 < i.1 + n then
    let r : Fin n := ⟨x.1 - i.1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
    ⟨(σ i).1 + (τ r).1,
      Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ (σ i).2 : (σ i).1 ≤ m) (τ r).2⟩
  else
    let k : Fin (m + 1) :=
      ⟨x.1 - n + 1,
        Nat.succ_lt_succ (Nat.sub_lt_left_of_lt_add
          (Nat.le_trans (Nat.le_add_left n i.1) (Nat.le_of_not_lt h2))
          (Nat.add_comm m n ▸ x.2))⟩
    skipBlock (σ i) (σ k) (fun heq =>
      have hki : x.1 - n + 1 = i.1 := congrArg Fin.val (σ.injective heq)
      have hle : i.1 ≤ x.1 - n := Nat.le_sub_of_add_le (Nat.le_of_not_lt h2)
      Nat.lt_irrefl i.1 (Nat.lt_of_le_of_lt hle (hki ▸ Nat.lt_succ_self (x.1 - n))))

/-- The canonical `(m × n) ↔ (n × m)` transpose permutation in `Σ_{m*n}` appearing in the
Boardman-Vogt interchange relation. -/
def transposePerm (m n : ℕ) : Equiv.Perm (Fin (m * n)) :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin m) (Fin n))).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m)))

/-- A symmetric topological operad (in partial-composition presentation). -/
structure TopOperad : Type 1 where
  op : ℕ → Type
  top : ∀ n, TopologicalSpace (op n)
  unit : op 1
  act : ∀ {n : ℕ}, op n → Equiv.Perm (Fin n) → op n
  pcomp : ∀ {m n : ℕ}, Fin (m + 1) → op (m + 1) → op n → op (m + n)
  act_one : ∀ {n : ℕ} (x : op n), act x 1 = x
  act_mul : ∀ {n : ℕ} (x : op n) (σ τ : Equiv.Perm (Fin n)),
    act x (σ * τ) = act (act x σ) τ
  continuous_act : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)),
    @Continuous (op n) (op n) (top n) (top n) (fun x => act x σ)
  continuous_pcomp : ∀ {m n : ℕ} (i : Fin (m + 1)),
    @Continuous (op (m + 1) × op n) (op (m + n))
      (@instTopologicalSpaceProd _ _ (top (m + 1)) (top n)) (top (m + n))
      (fun p => pcomp i p.1 p.2)
  pcomp_unit_left : ∀ {n : ℕ} (x : op n),
    pcomp (0 : Fin 1) unit x = (Nat.zero_add n).symm ▸ x
  pcomp_unit_right : ∀ {m : ℕ} (i : Fin (m + 1)) (x : op (m + 1)),
    pcomp i x unit = x
  pcomp_seq_assoc : ∀ {k m n : ℕ} (i : Fin (k + 1)) (j : Fin (m + 1))
      (x : op (k + 1)) (y : op (m + 1)) (z : op n),
    pcomp (insIdx i j) (pcomp (m := k) (n := m + 1) i x y) z =
      @Eq.rec ℕ (k + (m + n)) (fun t _ => op t)
        (pcomp i x (pcomp j y z)) (k + m + n) (Nat.add_assoc k m n).symm
  pcomp_par_assoc : ∀ {k m n : ℕ} (i j : Fin (k + 2)) (h : i.1 < j.1)
      (x : op (k + 2)) (y : op m) (z : op n),
    pcomp (parShiftIdx i j h)
        (@Eq.rec ℕ (k + 1 + m) (fun t _ => op t) (pcomp i x y) (k + m + 1)
          (Nat.add_right_comm k 1 m)) z =
      @Eq.rec ℕ (k + n + m) (fun t _ => op t)
        (pcomp (parKeepIdx i j h)
          (@Eq.rec ℕ (k + 1 + n) (fun t _ => op t) (pcomp j x z) (k + n + 1)
            (Nat.add_right_comm k 1 n)) y)
        (k + m + n) (Nat.add_right_comm k n m)
  pcomp_equiv : ∀ {m n : ℕ} (i : Fin (m + 1))
      (σ : Equiv.Perm (Fin (m + 1))) (τ : Equiv.Perm (Fin n))
      (x : op (m + 1)) (y : op n) (π : Equiv.Perm (Fin (m + n))),
    (∀ u, π u = compPermFun i σ τ u) →
    pcomp i (act x σ) (act y τ) = act (pcomp (σ i) x y) π

/-- A morphism of symmetric topological operads. -/
structure TopOperadHom (P Q : TopOperad) : Type where
  map : ∀ n, P.op n → Q.op n
  continuous_map : ∀ n, @Continuous (P.op n) (Q.op n) (P.top n) (Q.top n) (map n)
  map_unit : map 1 P.unit = Q.unit
  map_act : ∀ {n : ℕ} (x : P.op n) (σ : Equiv.Perm (Fin n)),
    map n (P.act x σ) = Q.act (map n x) σ
  map_pcomp : ∀ {m n : ℕ} (i : Fin (m + 1)) (x : P.op (m + 1)) (y : P.op n),
    map (m + n) (P.pcomp i x y) = Q.pcomp i (map (m + 1) x) (map n y)

/-- An isomorphism of symmetric topological operads. -/
structure TopOperadIso (P Q : TopOperad) : Type where
  toHom : TopOperadHom P Q
  invHom : TopOperadHom Q P
  left_inv : ∀ n (x : P.op n), invHom.map n (toHom.map n x) = x
  right_inv : ∀ n (y : Q.op n), toHom.map n (invHom.map n y) = y

/-- Auxiliary recursion plugging `q : R.op n` into the first `a` inputs of an operation
in `R.op (a + b)`, leaving the last `b` inputs untouched. -/
def plugAllAux (R : TopOperad) {n : ℕ} (q : R.op n) :
    ∀ (a b : ℕ), R.op (a + b) → R.op (a * n + b)
  | 0, b, x =>
      @Eq.rec ℕ (0 + b) (fun t _ => R.op t) x (0 * n + b)
        (congrArg (· + b) (Nat.zero_mul n)).symm
  | a + 1, b, x =>
      let x1 : R.op ((a + b) + 1) :=
        @Eq.rec ℕ (a + 1 + b) (fun t _ => R.op t) x ((a + b) + 1) (Nat.add_right_comm a 1 b)
      let y : R.op ((a + b) + n) :=
        R.pcomp ⟨a, Nat.lt_succ_of_le (Nat.le_add_right a b)⟩ x1 q
      let h2 : a + b + n = a + (n + b) :=
        (Nat.add_assoc a b n).trans (congrArg (a + ·) (Nat.add_comm b n))
      let z : R.op (a * n + (n + b)) :=
        plugAllAux R q a (n + b) (@Eq.rec ℕ (a + b + n) (fun t _ => R.op t) y (a + (n + b)) h2)
      let h3 : a * n + (n + b) = (a + 1) * n + b :=
        (Nat.add_assoc (a * n) n b).symm.trans (congrArg (· + b) (Nat.succ_mul a n).symm)
      @Eq.rec ℕ (a * n + (n + b)) (fun t _ => R.op t) z ((a + 1) * n + b) h3

/-- Full diagonal composition `γ(p; q, ..., q) ∈ R.op (m * n)`. -/
def plugAll (R : TopOperad) {m n : ℕ} (p : R.op m) (q : R.op n) : R.op (m * n) :=
  plugAllAux R q m 0 p

/-- The Boardman-Vogt interchange law for two operad morphisms `f : P → R`, `g : Q → R`. -/
def Interchanges {P Q R : TopOperad} (f : TopOperadHom P R) (g : TopOperadHom Q R) : Prop :=
  ∀ (m n : ℕ) (p : P.op m) (q : Q.op n),
    plugAll R (f.map m p) (g.map n q) =
      R.act (Nat.mul_comm n m ▸ plugAll R (g.map n q) (f.map m p)) (transposePerm m n)

/-- Universal property of the Boardman-Vogt tensor product `T ≅ P ⊗_{BV} Q`:
`T` is equipped with interchanging operad morphisms `iP : P → T` and `iQ : Q → T`,
initial among all pairs of interchanging morphisms out of `P` and `Q`. -/
structure IsBVTensor (P Q T : TopOperad) : Prop where
  exists_univ : ∃ (iP : TopOperadHom P T) (iQ : TopOperadHom Q T),
    Interchanges iP iQ ∧
    ∀ (R : TopOperad) (f : TopOperadHom P R) (g : TopOperadHom Q R),
      Interchanges f g →
      ∃! h : TopOperadHom T R,
        (∀ n x, h.map n (iP.map n x) = f.map n x) ∧
        (∀ n y, h.map n (iQ.map n y) = g.map n y)

/-- Unlabeled rooted tree shapes with at least one internal vertex, indexed by leaf arity. -/
inductive TreeShape : ℕ → Type
  | corolla (k : ℕ) : TreeShape k
  | graft {m n : ℕ} (i : Fin (m + 1)) (s₁ : TreeShape (m + 1)) (s₂ : TreeShape n) :
      TreeShape (m + n)
  | perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : TreeShape n) : TreeShape n

/-- The space of `P`-vertex labelings and `[0, 1]` internal edge lengths for a tree shape `s`. -/
def Labeling (P : TopOperad) : ∀ {n : ℕ}, TreeShape n → Type
  | _, .corolla k => P.op k
  | _, .graft _ s₁ s₂ => Labeling P s₁ × UnitInterval × Labeling P s₂
  | _, .perm _ s => Labeling P s

/-- Product topology on vertex labels and internal edge lengths for a tree shape `s`. -/
instance labelingTop (P : TopOperad) : ∀ {n : ℕ} (s : TreeShape n), TopologicalSpace (Labeling P s)
  | _, .corolla k => P.top k
  | _, .graft _ s₁ s₂ =>
      @instTopologicalSpaceProd _ _ (labelingTop P s₁)
        (@instTopologicalSpaceProd _ _ inferInstance (labelingTop P s₂))
  | _, .perm _ s => labelingTop P s

/-- Nonempty `P`-labeled trees with internal edge lengths in `[0, 1]`. -/
def WTree (P : TopOperad) (n : ℕ) : Type :=
  Σ s : TreeShape n, Labeling P s

/-- Disjoint-union topology on `WTree P n` over all tree shapes. -/
instance wTreeTop (P : TopOperad) (n : ℕ) : TopologicalSpace (WTree P n) :=
  @instTopologicalSpaceSigma _ _ (labelingTop P)

/-- Single-vertex corolla tree labeled by `p ∈ P(k)`. -/
def wCorolla {P : TopOperad} (k : ℕ) (p : P.op k) : WTree P k :=
  ⟨.corolla k, p⟩

/-- Grafting `t₂` onto the `i`-th leaf of `t₁` along an internal edge of length `l ∈ [0, 1]`. -/
def wGraft {P : TopOperad} {m n : ℕ} (i : Fin (m + 1))
    (t₁ : WTree P (m + 1)) (l : UnitInterval) (t₂ : WTree P n) : WTree P (m + n) :=
  ⟨.graft i t₁.1 t₂.1, (t₁.2, l, t₂.2)⟩

/-- Leaf-label permutation on a `P`-labeled tree. -/
def wPerm {P : TopOperad} {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : WTree P n) : WTree P n :=
  ⟨.perm σ t.1, t.2⟩

/-- Raw space of `P`-labeled trees with edge lengths, adjoining the vertex-free identity
tree `|` in arity `1`. -/
def WRaw (P : TopOperad) (n : ℕ) : Type :=
  PLift (n = 1) ⊕ WTree P n

/-- Topology on `WRaw P n`: disjoint union of the isolated identity tree (in arity `1`) and
`WTree P n`. -/
instance wRawTop (P : TopOperad) (n : ℕ) : TopologicalSpace (WRaw P n) :=
  @instTopologicalSpaceSum _ _ ⊥ (wTreeTop P n)

/-- The vertex-free identity tree `|` in `WRaw P 1`. -/
def wRawId (P : TopOperad) : WRaw P 1 :=
  Sum.inl ⟨rfl⟩

/-- Inclusion of nonempty trees into `WRaw P n`. -/
def wRawTree {P : TopOperad} {n : ℕ} (t : WTree P n) : WRaw P n :=
  Sum.inr t

/-- Symmetric group action on raw trees. -/
def wRawAct {P : TopOperad} {n : ℕ} : WRaw P n → Equiv.Perm (Fin n) → WRaw P n
  | Sum.inl h, _ => Sum.inl h
  | Sum.inr t, σ => Sum.inr (wPerm σ t)

/-- Partial composition on raw trees: grafts nonempty trees along an internal edge of
length `1`, and acts as identity for the vertex-free tree `|`. -/
def wRawPcomp {P : TopOperad} {m n : ℕ} (i : Fin (m + 1)) :
    WRaw P (m + 1) → WRaw P n → WRaw P (m + n)
  | Sum.inl h, y =>
      @Eq.rec ℕ n (fun t _ => WRaw P t) y (m + n)
        ((congrArg (· + n) (Nat.add_right_cancel h.down)).trans (Nat.zero_add n)).symm
  | Sum.inr t₁, Sum.inl h =>
      @Eq.rec ℕ (m + 1) (fun t _ => WRaw P t) (Sum.inr t₁) (m + n)
        (congrArg (m + ·) h.down).symm
  | Sum.inr t₁, Sum.inr t₂ =>
      Sum.inr (wGraft i t₁ oneLen t₂)

/-- Internal Boardman-Vogt equivalence relation on nonempty `P`-labeled trees: tree
isomorphisms (associativity of grafting and symmetric equivariance), contraction of
length-`0` internal edges, and removal of interior unit vertices taking `max` of the two
adjacent internal edge lengths. -/
inductive WTreeRel (P : TopOperad) : ∀ {n : ℕ}, WTree P n → WTree P n → Prop
  | refl {n} (t : WTree P n) : WTreeRel P t t
  | symm {n} {t₁ t₂ : WTree P n} : WTreeRel P t₁ t₂ → WTreeRel P t₂ t₁
  | trans {n} {t₁ t₂ t₃ : WTree P n} :
      WTreeRel P t₁ t₂ → WTreeRel P t₂ t₃ → WTreeRel P t₁ t₃
  | graft_congr {m n} (i : Fin (m + 1)) (l : UnitInterval)
      {t₁ t₁' : WTree P (m + 1)} {t₂ t₂' : WTree P n} :
      WTreeRel P t₁ t₁' → WTreeRel P t₂ t₂' →
      WTreeRel P (wGraft i t₁ l t₂) (wGraft i t₁' l t₂')
  | perm_congr {n} (σ : Equiv.Perm (Fin n)) {t t' : WTree P n} :
      WTreeRel P t t' → WTreeRel P (wPerm σ t) (wPerm σ t')
  | seq_assoc {k m n} (i : Fin (k + 1)) (j : Fin (m + 1))
      (t₁ : WTree P (k + 1)) (l₁ : UnitInterval) (t₂ : WTree P (m + 1))
      (l₂ : UnitInterval) (t₃ : WTree P n) :
      WTreeRel P (wGraft (insIdx i j) (wGraft (m := k) (n := m + 1) i t₁ l₁ t₂) l₂ t₃)
        (@Eq.rec ℕ (k + (m + n)) (fun t _ => WTree P t)
          (wGraft i t₁ l₁ (wGraft j t₂ l₂ t₃)) (k + m + n) (Nat.add_assoc k m n).symm)
  | par_assoc {k m n} (i j : Fin (k + 2)) (h : i.1 < j.1)
      (t₁ : WTree P (k + 2)) (l₁ : UnitInterval) (t₂ : WTree P m)
      (l₂ : UnitInterval) (t₃ : WTree P n) :
      WTreeRel P
        (wGraft (parShiftIdx i j h)
          (@Eq.rec ℕ (k + 1 + m) (fun t _ => WTree P t) (wGraft i t₁ l₁ t₂) (k + m + 1)
            (Nat.add_right_comm k 1 m)) l₂ t₃)
        (@Eq.rec ℕ (k + n + m) (fun t _ => WTree P t)
          (wGraft (parKeepIdx i j h)
            (@Eq.rec ℕ (k + 1 + n) (fun t _ => WTree P t) (wGraft j t₁ l₂ t₃) (k + n + 1)
              (Nat.add_right_comm k 1 n)) l₁ t₂)
          (k + m + n) (Nat.add_right_comm k n m))
  | perm_one {n} (t : WTree P n) : WTreeRel P (wPerm 1 t) t
  | perm_mul {n} (σ τ : Equiv.Perm (Fin n)) (t : WTree P n) :
      WTreeRel P (wPerm (σ * τ) t) (wPerm τ (wPerm σ t))
  | perm_corolla {k} (σ : Equiv.Perm (Fin k)) (p : P.op k) :
      WTreeRel P (wPerm σ (wCorolla k p)) (wCorolla k (P.act p σ))
  | perm_graft {m n} (i : Fin (m + 1))
      (σ : Equiv.Perm (Fin (m + 1))) (τ : Equiv.Perm (Fin n))
      (t₁ : WTree P (m + 1)) (l : UnitInterval) (t₂ : WTree P n)
      (π : Equiv.Perm (Fin (m + n))) :
      (∀ u, π u = compPermFun i σ τ u) →
      WTreeRel P (wGraft i (wPerm σ t₁) l (wPerm τ t₂))
        (wPerm π (wGraft (σ i) t₁ l t₂))
  | zero_contract {m n} (i : Fin (m + 1)) (p : P.op (m + 1)) (q : P.op n) :
      WTreeRel P (wGraft i (wCorolla (m + 1) p) zeroLen (wCorolla n q))
        (wCorolla (m + n) (P.pcomp i p q))
  | unit_mid {m n} (i : Fin (m + 1)) (t₁ : WTree P (m + 1))
      (l₁ l₂ : UnitInterval) (t₂ : WTree P n) :
      WTreeRel P
        (wGraft i t₁ l₁
          (@Eq.rec ℕ (0 + n) (fun t _ => WTree P t)
            (wGraft 0 (wCorolla 1 P.unit) l₂ t₂) n (Nat.zero_add n)))
        (wGraft i t₁ (maxLen l₁ l₂) t₂)

/-- Full Boardman-Vogt equivalence relation on `WRaw P n`, adding boundary unit removal
(standalone unit, unit at the root, and unit at a leaf). -/
inductive WRel (P : TopOperad) : ∀ {n : ℕ}, WRaw P n → WRaw P n → Prop
  | ofTree {n} {t₁ t₂ : WTree P n} :
      WTreeRel P t₁ t₂ → WRel P (wRawTree t₁) (wRawTree t₂)
  | refl {n} (x : WRaw P n) : WRel P x x
  | symm {n} {x y : WRaw P n} : WRel P x y → WRel P y x
  | trans {n} {x y z : WRaw P n} : WRel P x y → WRel P y z → WRel P x z
  | unit_alone : WRel P (wRawTree (wCorolla 1 P.unit)) (wRawId P)
  | unit_root {n} (l : UnitInterval) (t : WTree P n) :
      WRel P
        (wRawTree (@Eq.rec ℕ (0 + n) (fun k _ => WTree P k)
          (wGraft 0 (wCorolla 1 P.unit) l t) n (Nat.zero_add n)))
        (wRawTree t)
  | unit_leaf {m} (i : Fin (m + 1)) (l : UnitInterval) (t : WTree P (m + 1)) :
      WRel P (wRawTree (wGraft i t l (wCorolla 1 P.unit))) (wRawTree t)

/-- Characterization of `WP` as the Boardman-Vogt `W`-construction of `P`:
the canonical quotient map `mk n : WRaw P n → WP.op n` is a topological quotient map
whose kernel is exactly `WRel P`, compatible with the operad unit, symmetric action,
and length-`1` grafting composition. -/
structure IsWConstruction (P WP : TopOperad) : Prop where
  exists_quot : ∃ mk : ∀ n, WRaw P n → WP.op n,
    (∀ n, @Topology.IsQuotientMap (WRaw P n) (WP.op n) (wRawTop P n) (WP.top n) (mk n)) ∧
    (∀ {n} (t₁ t₂ : WRaw P n), mk n t₁ = mk n t₂ ↔ WRel P t₁ t₂) ∧
    mk 1 (wRawId P) = WP.unit ∧
    (∀ {n} (t : WRaw P n) (σ : Equiv.Perm (Fin n)),
      mk n (wRawAct t σ) = WP.act (mk n t) σ) ∧
    (∀ {m n} (i : Fin (m + 1)) (t₁ : WRaw P (m + 1)) (t₂ : WRaw P n),
      mk (m + n) (wRawPcomp i t₁ t₂) = WP.pcomp i (mk (m + 1) t₁) (mk n t₂))

/-- MO 205847: Does the Boardman-Vogt `W`-construction commute (up to isomorphism of
symmetric topological operads) with the Boardman-Vogt tensor product `⊗_{BV}`, i.e.,
is `W(P ⊗_{BV} Q) ≅ W(P) ⊗_{BV} W(Q)` for all topological operads `P` and `Q`? -/
theorem main :
    ∀ (P Q PQ WP WQ WPQ WPWQ : TopOperad),
      IsBVTensor P Q PQ →
      IsWConstruction P WP →
      IsWConstruction Q WQ →
      IsWConstruction PQ WPQ →
      IsBVTensor WP WQ WPWQ →
      Nonempty (TopOperadIso WPQ WPWQ) := by
  sorry

end OMA.S_mo_205847
