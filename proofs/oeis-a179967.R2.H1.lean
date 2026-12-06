import OMAReductions.R_oeis_a179967_R2


namespace A179967Paths

abbrev Vertex (n : ℕ) := Fin (2*n+9)

def Edge (n : ℕ) (u v : Vertex n) : Prop :=
  (n : ℤ) < |(u.val : ℤ) - (v.val : ℤ)|

def AdjacentOrdering (n : ℕ) (f : Vertex n → Vertex n) : Prop :=
  ∀ k : Fin (2*n+8), Edge n (f k.succ) (f k.castSucc)

def PermutationCondition (n : ℕ) (p : Equiv.Perm (Vertex n)) : Prop :=
  ∀ i j : Vertex n, j.val+1=i.val → Edge n (p i) (p j)

theorem consecutive_iff (n : ℕ) (f : Vertex n → Vertex n) :
    (∀ i j : Vertex n, j.val+1=i.val → Edge n (f i) (f j)) ↔
      AdjacentOrdering n f := by
  constructor
  · intro h k
    exact h k.succ k.castSucc rfl
  · intro h i j hij
    have hj : j.val < 2*n+8 := by have hi := i.isLt; omega
    let k : Fin (2*n+8) := ⟨j.val, hj⟩
    have hi : i = k.succ := Fin.ext (by simpa [k] using hij.symm)
    have hj' : j = k.castSucc := Fin.ext rfl
    rw [hi, hj']
    exact h k

/-- A directed Hamilton path is a bijective ordering with valid consecutive edges. -/
def HamiltonOrdering (n : ℕ) :=
  {f : Vertex n → Vertex n // Function.Bijective f ∧ AdjacentOrdering n f}

def GoodPermutation (n : ℕ) :=
  {p : Equiv.Perm (Vertex n) // PermutationCondition n p}

noncomputable instance (n : ℕ) : Fintype (HamiltonOrdering n) := by
  classical
  unfold HamiltonOrdering
  infer_instance

noncomputable instance (n : ℕ) : Fintype (GoodPermutation n) := by
  classical
  unfold GoodPermutation
  infer_instance

/-- The original permutation model and Hamilton orderings are equivalent. -/
noncomputable def permutationPathEquiv (n : ℕ) : GoodPermutation n ≃ HamiltonOrdering n where
  toFun p := ⟨p.val, p.val.bijective, (consecutive_iff n p.val).mp p.property⟩
  invFun f := ⟨Equiv.ofBijective f.val f.property.1,
    (consecutive_iff n f.val).mpr f.property.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv f := by
    apply Subtype.ext
    rfl

theorem count_eq_hamiltonOrderings (n : ℕ) :
    OMA.S_oeis_a179967.a n = Fintype.card (HamiltonOrdering n) := by
  classical
  rw [← Fintype.card_congr (permutationPathEquiv n)]
  calc
    OMA.S_oeis_a179967.a n = (Finset.univ.filter (PermutationCondition n)).card := by
      unfold OMA.S_oeis_a179967.a
      congr 1
      ext p
      simp only [Finset.mem_filter]
      rfl
    _ = Fintype.card (GoodPermutation n) :=
      (Fintype.card_subtype (PermutationCondition n)).symm

theorem edge_symm (n : ℕ) (u v : Vertex n) : Edge n u v ↔ Edge n v u := by
  dsimp [Edge]
  rw [abs_sub_comm]

def vertices {n : ℕ} (path : HamiltonOrdering n) : List (Vertex n) := List.ofFn path.val

theorem vertices_nodup {n : ℕ} (path : HamiltonOrdering n) : (vertices path).Nodup := by
  exact List.nodup_ofFn.mpr path.property.1.1

theorem vertices_complete {n : ℕ} (path : HamiltonOrdering n) (v : Vertex n) :
    v ∈ vertices path := by
  exact List.mem_ofFn.mpr (path.property.1.2 v)

theorem vertices_length {n : ℕ} (path : HamiltonOrdering n) :
    (vertices path).length = 2*n+9 := by
  simp [vertices]

theorem vertices_isChain {n : ℕ} (path : HamiltonOrdering n) :
    (vertices path).IsChain (Edge n) := by
  rw [vertices, List.isChain_ofFn]
  intro i hi
  exact (edge_symm n _ _).mpr (path.property.2 ⟨i, by omega⟩)

end A179967Paths


namespace A179967PrefixDP

/-!
Unified Directed Pair-Only Prefix DP for OEIS A179967

This file formalizes:
1. Prefix directed linear forests on any finite symmetric graph `(Fin m, adj)` and the exact
   4-case disjoint bijection when inserting the next vertex `w = order s`.
2. The future-neighborhood signature quotient and exact counting compression on multisets
   of endpoint signature pairs, plus a universal bitmask signature schedule (`bitSigSchedule`).
3. Soundness of exact dead-state pruning (dead `(0,0)` components, `>= 2` dead heads/tails,
   forced-isolated component count bounds, and general deadline bounds including `#C_act` on `H_0`).
4. A fast computable sorted-list DP with exact soundness bridge to the multiset DP.
5. Two instantiations:
   - Full Hamilton paths on `A179967Paths.Edge n` (`postTag := 0`) equaling
     `Fintype.card (A179967Paths.HamiltonOrdering n)` and `OMA.S_oeis_a179967.a n`.
   - The 21-vertex cap subgraph `H_0` (`U_L ⊔ C_7 ⊔ V_R`) grouped into 8-tuples
     `(uu, uv, vu, vv, su, ut, sv, vt)`.
-/

/-! ## Section 1: List Splitting and Directed Paths -/

section ListSplit

def splitAtMem {α : Type*} [DecidableEq α] :
    (l : List α) → (w : α) → w ∈ l → List α × List α
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | x :: xs, w, hw =>
      if hxw : x = w then ([], xs)
      else
        let res := splitAtMem xs w (by
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact False.elim (hxw rfl)
          · exact hmem)
        (x :: res.1, res.2)

theorem splitAtMem_spec {α : Type*} [DecidableEq α]
    (l : List α) (w : α) (hw : w ∈ l) :
    (splitAtMem l w hw).1 ++ w :: (splitAtMem l w hw).2 = l := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hw)
  | cons x xs ih =>
    unfold splitAtMem
    split_ifs with hxw
    · subst hxw
      rfl
    · simp only [List.cons_append]
      congr 1
      exact ih _

theorem splitAtMem_not_mem_left {α : Type*} [DecidableEq α]
    (l : List α) (w : α) (hw : w ∈ l) :
    w ∉ (splitAtMem l w hw).1 := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hw)
  | cons x xs ih =>
    unfold splitAtMem
    split_ifs with hxw
    · simp
    · simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hxw, ih _⟩

theorem splitAtMem_eq_of_append {α : Type*} [DecidableEq α]
    {a b : List α} {w : α} (hwa : w ∉ a) (hw : w ∈ a ++ w :: b) :
    splitAtMem (a ++ w :: b) w hw = (a, b) := by
  induction a with
  | nil =>
    simp [splitAtMem]
  | cons x xs ih =>
    have hxw : x ≠ w := fun h => hwa (by simp [h])
    have hwxs : w ∉ xs := fun h => hwa (List.mem_cons_of_mem x h)
    simp only [List.cons_append, splitAtMem]
    split_ifs
    · contradiction
    · simp [ih hwxs (by simp)]

theorem splitAtMem_nodup_props {α : Type*} [DecidableEq α]
    {l : List α} {w : α} (hnd : l.Nodup) (hw : w ∈ l) :
    (splitAtMem l w hw).1.Nodup ∧
    (splitAtMem l w hw).2.Nodup ∧
    w ∉ (splitAtMem l w hw).1 ∧
    w ∉ (splitAtMem l w hw).2 ∧
    List.Disjoint (splitAtMem l w hw).1 (splitAtMem l w hw).2 := by
  have hspec := splitAtMem_spec l w hw
  rw [← hspec] at hnd
  rw [List.nodup_append] at hnd
  rcases hnd with ⟨hnd1, hnd2, hdisj⟩
  rw [List.nodup_cons] at hnd2
  rcases hnd2 with ⟨hw2, hnd_after⟩
  refine ⟨hnd1, hnd_after, splitAtMem_not_mem_left l w hw, hw2, ?_⟩
  intro x hx1 hx2
  exact hdisj x hx1 x (List.mem_cons_of_mem w hx2) rfl

theorem isChain_append_singleton {α : Type*} {R : α → α → Prop}
    {p : List α} {w : α} (hp : p ≠ []) (hc : p.IsChain R) (hadj : R (p.getLast hp) w) :
    (p ++ [w]).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hc, List.isChain_singleton w, ?_⟩
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hp] at hx
  simp only [Option.mem_def, Option.some.injEq] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hx
  subst hy
  exact hadj

theorem isChain_cons_of_ne_nil {α : Type*} {R : α → α → Prop}
    {p : List α} {w : α} (hp : p ≠ []) (hc : p.IsChain R) (hadj : R w (p.head hp)) :
    (w :: p).IsChain R := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons x xs =>
    rw [List.isChain_cons_cons]
    exact ⟨hadj, hc⟩

theorem isChain_append_cons {α : Type*} {R : α → α → Prop}
    {p q : List α} {w : α} (hp : p ≠ []) (hq : q ≠ [])
    (hcp : p.IsChain R) (hcq : q.IsChain R)
    (hpw : R (p.getLast hp) w) (hwq : R w (q.head hq)) :
    (p ++ w :: q).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hcp, isChain_cons_of_ne_nil hq hcq hwq, ?_⟩
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hp] at hx
  simp only [Option.mem_def, Option.some.injEq] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hx
  subst hy
  exact hpw

theorem isChain_of_append_cons {α : Type*} {R : α → α → Prop}
    {a b : List α} {w : α} (hc : (a ++ w :: b).IsChain R) :
    a.IsChain R ∧ b.IsChain R ∧
    ((ha : a ≠ []) → R (a.getLast ha) w) ∧
    ((hb : b ≠ []) → R w (b.head hb)) := by
  rw [List.isChain_append] at hc
  rcases hc with ⟨hca, hcwb, hbridge⟩
  refine ⟨hca, ?_, ?_, ?_⟩
  · cases b with
    | nil => exact List.isChain_nil
    | cons y ys => exact (List.isChain_cons_cons.mp hcwb).2
  · intro ha
    exact hbridge (a.getLast ha) (by rw [List.getLast?_eq_some_getLast ha]; rfl) w rfl
  · intro hb
    cases b with
    | nil => exact False.elim (hb rfl)
    | cons y ys => exact (List.isChain_cons_cons.mp hcwb).1

end ListSplit

section DirPathDef

/-- A nonempty simple directed `adj`-path on `Fin m`.
    A 1-vertex path `[v]` has `head = v` and `tail = v`. -/
structure DirPath {m : ℕ} (adj : Fin m → Fin m → Prop) where
  verts : List (Fin m)
  ne_nil : verts ≠ []
  nodup : verts.Nodup
  chain : verts.IsChain adj

theorem DirPath.ext {m : ℕ} {adj : Fin m → Fin m → Prop} {p q : DirPath adj}
    (h : p.verts = q.verts) : p = q := by
  cases p
  cases q
  cases h
  rfl

instance {m : ℕ} {adj : Fin m → Fin m → Prop} : DecidableEq (DirPath adj) :=
  fun p q => decidable_of_iff (p.verts = q.verts) ⟨DirPath.ext, fun h => by rw [h]⟩

noncomputable instance {m : ℕ} {adj : Fin m → Fin m → Prop} : Fintype (DirPath adj) := by
  have hfin : Finite (DirPath adj) := by
    let encode : DirPath adj → (k : Fin (m + 1)) × (Fin k.val → Fin m) :=
      fun p =>
        ⟨⟨p.verts.length, Nat.lt_succ_of_le (by
            simpa [Fintype.card_fin] using p.nodup.length_le_card)⟩,
          fun i => p.verts[i.val]'i.isLt⟩
    apply Finite.of_injective encode
    intro p q hpq
    apply DirPath.ext
    have hlen : p.verts.length = q.verts.length := by
      have h1 := congrArg Sigma.fst hpq
      exact congrArg Fin.val h1
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hdep : ∀ (k₁ k₂ : Fin (m + 1)) (f₁ : Fin k₁.val → Fin m) (f₂ : Fin k₂.val → Fin m),
        (⟨k₁, f₁⟩ : (k : Fin (m + 1)) × (Fin k.val → Fin m)) = ⟨k₂, f₂⟩ →
        ∀ (j : ℕ) (hj1 : j < k₁.val) (hj2 : j < k₂.val), f₁ ⟨j, hj1⟩ = f₂ ⟨j, hj2⟩ := by
      intro k₁ k₂ f₁ f₂ heq
      cases heq
      intro j hj1 hj2
      rfl
    exact hdep _ _ _ _ hpq i hi1 hi2
  exact Fintype.ofFinite (DirPath adj)

def DirPath.head {m : ℕ} {adj : Fin m → Fin m → Prop} (p : DirPath adj) : Fin m :=
  p.verts.head p.ne_nil

def DirPath.tail {m : ℕ} {adj : Fin m → Fin m → Prop} (p : DirPath adj) : Fin m :=
  p.verts.getLast p.ne_nil

theorem DirPath.head_mem {m : ℕ} {adj : Fin m → Fin m → Prop} (p : DirPath adj) :
    p.head ∈ p.verts :=
  List.head_mem p.ne_nil

theorem DirPath.tail_mem {m : ℕ} {adj : Fin m → Fin m → Prop} (p : DirPath adj) :
    p.tail ∈ p.verts :=
  List.getLast_mem p.ne_nil

def DirPath.singleton {m : ℕ} (adj : Fin m → Fin m → Prop) (w : Fin m) : DirPath adj where
  verts := [w]
  ne_nil := List.cons_ne_nil w []
  nodup := List.nodup_singleton w
  chain := List.isChain_singleton w

@[simp]
theorem DirPath.singleton_head {m : ℕ} (adj : Fin m → Fin m → Prop) (w : Fin m) :
    (DirPath.singleton adj w).head = w := rfl

@[simp]
theorem DirPath.singleton_tail {m : ℕ} (adj : Fin m → Fin m → Prop) (w : Fin m) :
    (DirPath.singleton adj w).tail = w := rfl

def DirPath.appendVertex {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p : DirPath adj) (w : Fin m) (hw : w ∉ p.verts) (hadj : adj p.tail w) :
    DirPath adj where
  verts := p.verts ++ [w]
  ne_nil := List.append_ne_nil_of_right_ne_nil p.verts (List.cons_ne_nil w [])
  nodup := by
    rw [List.nodup_append]
    refine ⟨p.nodup, List.nodup_singleton w, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact hw hx
  chain := isChain_append_singleton p.ne_nil p.chain hadj

@[simp]
theorem DirPath.appendVertex_head {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p : DirPath adj) (w : Fin m) (hw : w ∉ p.verts) (hadj : adj p.tail w) :
    (p.appendVertex w hw hadj).head = p.head := by
  simp [DirPath.head, DirPath.appendVertex, List.head_append_of_ne_nil p.ne_nil]

@[simp]
theorem DirPath.appendVertex_tail {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p : DirPath adj) (w : Fin m) (hw : w ∉ p.verts) (hadj : adj p.tail w) :
    (p.appendVertex w hw hadj).tail = w := by
  simp [DirPath.tail, DirPath.appendVertex]

def DirPath.prependVertex {m : ℕ} {adj : Fin m → Fin m → Prop}
    (w : Fin m) (p : DirPath adj) (hw : w ∉ p.verts) (hadj : adj w p.head) :
    DirPath adj where
  verts := w :: p.verts
  ne_nil := List.cons_ne_nil w p.verts
  nodup := List.nodup_cons.mpr ⟨hw, p.nodup⟩
  chain := isChain_cons_of_ne_nil p.ne_nil p.chain hadj

@[simp]
theorem DirPath.prependVertex_head {m : ℕ} {adj : Fin m → Fin m → Prop}
    (w : Fin m) (p : DirPath adj) (hw : w ∉ p.verts) (hadj : adj w p.head) :
    (DirPath.prependVertex w p hw hadj).head = w := rfl

@[simp]
theorem DirPath.prependVertex_tail {m : ℕ} {adj : Fin m → Fin m → Prop}
    (w : Fin m) (p : DirPath adj) (hw : w ∉ p.verts) (hadj : adj w p.head) :
    (DirPath.prependVertex w p hw hadj).tail = p.tail := by
  simp [DirPath.tail, DirPath.prependVertex, List.getLast_cons p.ne_nil]

def DirPath.mergeThrough {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p q : DirPath adj) (w : Fin m)
    (hdisj : List.Disjoint p.verts q.verts) (hwp : w ∉ p.verts) (hwq : w ∉ q.verts)
    (hpw : adj p.tail w) (hwq_adj : adj w q.head) :
    DirPath adj where
  verts := p.verts ++ w :: q.verts
  ne_nil := List.append_ne_nil_of_right_ne_nil p.verts (List.cons_ne_nil w q.verts)
  nodup := by
    rw [List.nodup_append]
    refine ⟨p.nodup, List.nodup_cons.mpr ⟨hwq, q.nodup⟩, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_cons.mp hy with rfl | hxq
    · exact hwp hx
    · exact hdisj hx hxq
  chain := isChain_append_cons p.ne_nil q.ne_nil p.chain q.chain hpw hwq_adj

@[simp]
theorem DirPath.mergeThrough_head {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p q : DirPath adj) (w : Fin m)
    (hdisj : List.Disjoint p.verts q.verts) (hwp : w ∉ p.verts) (hwq : w ∉ q.verts)
    (hpw : adj p.tail w) (hwq_adj : adj w q.head) :
    (p.mergeThrough q w hdisj hwp hwq hpw hwq_adj).head = p.head := by
  simp [DirPath.head, DirPath.mergeThrough, List.head_append_of_ne_nil p.ne_nil]

@[simp]
theorem DirPath.mergeThrough_tail {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p q : DirPath adj) (w : Fin m)
    (hdisj : List.Disjoint p.verts q.verts) (hwp : w ∉ p.verts) (hwq : w ∉ q.verts)
    (hpw : adj p.tail w) (hwq_adj : adj w q.head) :
    (p.mergeThrough q w hdisj hwp hwq hpw hwq_adj).tail = q.tail := by
  simp [DirPath.tail, DirPath.mergeThrough, List.getLast_append_of_ne_nil,
    List.getLast_cons q.ne_nil]

end DirPathDef

/-! ## Section 2: Prefix Directed Linear Forests and Exact 4-Case Bijection -/

section LinearForestDef

/-- A directed linear forest partitioning a finite vertex subset `S ⊆ Fin m`. -/
structure LinearForest {m : ℕ} (adj : Fin m → Fin m → Prop) (S : Finset (Fin m)) where
  paths : Finset (DirPath adj)
  pairwise_disjoint : ∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → List.Disjoint p.verts q.verts
  subset_verts : ∀ p ∈ paths, ∀ v ∈ p.verts, v ∈ S
  cover : ∀ v ∈ S, ∃ p ∈ paths, v ∈ p.verts

theorem LinearForest.ext {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {F₁ F₂ : LinearForest adj S} (h : F₁.paths = F₂.paths) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases h
  rfl

instance {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)} :
    DecidableEq (LinearForest adj S) :=
  fun F₁ F₂ => decidable_of_iff (F₁.paths = F₂.paths) ⟨LinearForest.ext, fun h => by rw [h]⟩

noncomputable instance {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)} :
    Fintype (LinearForest adj S) := by
  haveI : Finite (LinearForest adj S) :=
    Finite.of_injective LinearForest.paths (fun _ _ h => LinearForest.ext h)
  exact Fintype.ofFinite (LinearForest adj S)

def LinearForest.cast {m : ℕ} {adj : Fin m → Fin m → Prop} {S₁ S₂ : Finset (Fin m)}
    (hS : S₁ = S₂) : LinearForest adj S₁ ≃ LinearForest adj S₂ where
  toFun F :=
    { paths := F.paths
      pairwise_disjoint := F.pairwise_disjoint
      subset_verts := fun p hp v hv => hS ▸ F.subset_verts p hp v hv
      cover := fun v hv => F.cover v (hS.symm ▸ hv) }
  invFun F :=
    { paths := F.paths
      pairwise_disjoint := F.pairwise_disjoint
      subset_verts := fun p hp v hv => hS.symm ▸ F.subset_verts p hp v hv
      cover := fun v hv => F.cover v (hS ▸ hv) }
  left_inv _ := LinearForest.ext rfl
  right_inv _ := LinearForest.ext rfl

def LinearForest.empty {m : ℕ} (adj : Fin m → Fin m → Prop) : LinearForest adj ∅ where
  paths := ∅
  pairwise_disjoint := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  subset_verts := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  cover := fun _ hv => False.elim (Finset.notMem_empty _ hv)

theorem LinearForest.eq_empty {m : ℕ} {adj : Fin m → Fin m → Prop}
    (F : LinearForest adj ∅) : F = LinearForest.empty adj := by
  apply LinearForest.ext
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hmem := F.subset_verts p hp p.head p.head_mem
  exact Finset.notMem_empty _ hmem

theorem LinearForest.mem_unique {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    (F : LinearForest adj S) {p q : DirPath adj} {v : Fin m}
    (hp : p ∈ F.paths) (hq : q ∈ F.paths) (hvp : v ∈ p.verts) (hvq : v ∈ q.verts) :
    p = q := by
  by_contra hne
  exact F.pairwise_disjoint p hp q hq hne hvp hvq

theorem LinearForest.not_mem_of_not_mem_set {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) {w : Fin m} (hw : w ∉ S)
    {p : DirPath adj} (hp : p ∈ F.paths) : w ∉ p.verts :=
  fun h => hw (F.subset_verts p hp w h)

noncomputable def LinearForest.pathOfVertex {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) (v : Fin m) (hv : v ∈ S) : DirPath adj :=
  Classical.choose (F.cover v hv)

theorem LinearForest.pathOfVertex_mem {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) (v : Fin m) (hv : v ∈ S) :
    F.pathOfVertex v hv ∈ F.paths :=
  (Classical.choose_spec (F.cover v hv)).1

theorem LinearForest.mem_pathOfVertex {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) (v : Fin m) (hv : v ∈ S) :
    v ∈ (F.pathOfVertex v hv).verts :=
  (Classical.choose_spec (F.cover v hv)).2

theorem LinearForest.pathOfVertex_eq {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) {v : Fin m} (hv : v ∈ S)
    {r : DirPath adj} (hr : r ∈ F.paths) (hvr : v ∈ r.verts) :
    F.pathOfVertex v hv = r :=
  F.mem_unique (F.pathOfVertex_mem v hv) hr (F.mem_pathOfVertex v hv) hvr

/-- Prefix vertex set `S_s = {order i | i < s}`. -/
def prefixSet {m : ℕ} (order : Equiv.Perm (Fin m)) (s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun v => (order.symm v).val < s)

theorem mem_prefixSet {m : ℕ} (order : Equiv.Perm (Fin m)) (s : ℕ) (v : Fin m) :
    v ∈ prefixSet order s ↔ (order.symm v).val < s := by
  simp [prefixSet]

theorem prefixSet_zero {m : ℕ} (order : Equiv.Perm (Fin m)) :
    prefixSet order 0 = ∅ := by
  ext v
  simp [prefixSet]

theorem prefixSet_full {m : ℕ} (order : Equiv.Perm (Fin m)) :
    prefixSet order m = Finset.univ := by
  ext v
  simp [prefixSet]

theorem order_not_mem_prefixSet {m : ℕ} (order : Equiv.Perm (Fin m)) {s : ℕ} (hs : s < m) :
    order ⟨s, hs⟩ ∉ prefixSet order s := by
  simp [prefixSet]

theorem prefixSet_succ {m : ℕ} (order : Equiv.Perm (Fin m)) {s : ℕ} (hs : s < m) :
    prefixSet order (s + 1) = insert (order ⟨s, hs⟩) (prefixSet order s) := by
  ext v
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases heq : (order.symm v).val = s
    · left
      have hfin : order.symm v = ⟨s, hs⟩ := Fin.ext heq
      exact order.symm_apply_eq.mp hfin
    · right
      omega
  · rintro (rfl | h)
    · simp
    · omega

abbrev PrefixForest {m : ℕ} (adj : Fin m → Fin m → Prop)
    (order : Equiv.Perm (Fin m)) (s : ℕ) :=
  LinearForest adj (prefixSet order s)

/-- The 4 disjoint ways to insert a fresh vertex `w ∉ S` into a linear forest `F` on `S`. -/
inductive ForestExtension {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    (w : Fin m) (F : LinearForest adj S) where
  | isolated : ForestExtension w F
  | append (p : DirPath adj) (hp : p ∈ F.paths) (hadj : adj p.tail w) : ForestExtension w F
  | prepend (p : DirPath adj) (hp : p ∈ F.paths) (hadj : adj w p.head) : ForestExtension w F
  | merge (p q : DirPath adj) (hp : p ∈ F.paths) (hq : q ∈ F.paths) (hne : p ≠ q)
      (hpw : adj p.tail w) (hwq : adj w q.head) : ForestExtension w F

def forestExtensionEquivSum {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    (w : Fin m) (F : LinearForest adj S) :
    ForestExtension w F ≃
      Unit ⊕
      {p : DirPath adj // p ∈ F.paths ∧ adj p.tail w} ⊕
      {p : DirPath adj // p ∈ F.paths ∧ adj w p.head} ⊕
      {pq : DirPath adj × DirPath adj //
        pq.1 ∈ F.paths ∧ pq.2 ∈ F.paths ∧ pq.1 ≠ pq.2 ∧
        adj pq.1.tail w ∧ adj w pq.2.head} where
  toFun
    | .isolated => Sum.inl ()
    | .append p hp hadj => Sum.inr (Sum.inl ⟨p, hp, hadj⟩)
    | .prepend p hp hadj => Sum.inr (Sum.inr (Sum.inl ⟨p, hp, hadj⟩))
    | .merge p q hp hq hne hpw hwq => Sum.inr (Sum.inr (Sum.inr ⟨(p, q), hp, hq, hne, hpw, hwq⟩))
  invFun
    | Sum.inl () => .isolated
    | Sum.inr (Sum.inl ⟨p, hp, hadj⟩) => .append p hp hadj
    | Sum.inr (Sum.inr (Sum.inl ⟨p, hp, hadj⟩)) => .prepend p hp hadj
    | Sum.inr (Sum.inr (Sum.inr ⟨(p, q), hp, hq, hne, hpw, hwq⟩)) =>
        .merge p q hp hq hne hpw hwq
  left_inv ext := by cases ext <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨p, hp, hadj⟩ | ⟨p, hp, hadj⟩ | ⟨⟨p, q⟩, hp, hq, hne, hpw, hwq⟩ <;> rfl

noncomputable instance {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    (w : Fin m) (F : LinearForest adj S) : Fintype (ForestExtension w F) := by
  classical
  exact Fintype.ofEquiv _ (forestExtensionEquivSum w F).symm

/-- Apply one of the 4 extension moves to obtain a linear forest on `insert w S`. -/
def applyExtension {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) :
    (F : LinearForest adj S) × ForestExtension w F → LinearForest adj (insert w S)
  | ⟨F, .isolated⟩ =>
    { paths := insert (DirPath.singleton adj w) F.paths
      pairwise_disjoint := by
        intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hne rfl)
        · intro x hxa hxb
          simp only [DirPath.singleton, List.mem_singleton] at hxa
          subst hxa
          exact F.not_mem_of_not_mem_set hw hb' hxb
        · intro x hxa hxb
          simp only [DirPath.singleton, List.mem_singleton] at hxb
          subst hxb
          exact F.not_mem_of_not_mem_set hw ha' hxa
        · exact F.pairwise_disjoint a ha' b hb' hne
      subset_verts := by
        intro a ha v hv
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp only [DirPath.singleton, List.mem_singleton] at hv
          rw [hv]
          exact Finset.mem_insert_self w S
        · exact Finset.mem_insert_of_mem (F.subset_verts a ha' v hv)
      cover := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvw | hv'
        · rw [hvw]
          exact ⟨DirPath.singleton adj w, Finset.mem_insert_self _ _, by simp [DirPath.singleton]⟩
        · rcases F.cover v hv' with ⟨p, hp, hvp⟩
          exact ⟨p, Finset.mem_insert_of_mem hp, hvp⟩ }
  | ⟨F, .append p hp hadj⟩ =>
    let p' := p.appendVertex w (F.not_mem_of_not_mem_set hw hp) hadj
    { paths := insert p' (F.paths.erase p)
      pairwise_disjoint := by
        intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hne rfl)
        · rcases Finset.mem_erase.mp hb' with ⟨hbne, hbF⟩
          intro x hxa hxb
          simp only [p', DirPath.appendVertex, List.mem_append, List.mem_singleton] at hxa
          rcases hxa with hxp | hxw
          · exact F.pairwise_disjoint p hp b hbF hbne.symm hxp hxb
          · rw [hxw] at hxb; exact F.not_mem_of_not_mem_set hw hbF hxb
        · rcases Finset.mem_erase.mp ha' with ⟨hane, haF⟩
          intro x hxa hxb
          simp only [p', DirPath.appendVertex, List.mem_append, List.mem_singleton] at hxb
          rcases hxb with hxp | hxw
          · exact F.pairwise_disjoint a haF p hp hane hxa hxp
          · rw [hxw] at hxa; exact F.not_mem_of_not_mem_set hw haF hxa
        · exact F.pairwise_disjoint a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hne
      subset_verts := by
        intro a ha v hv
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp only [p', DirPath.appendVertex, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvp | hvw
          · exact Finset.mem_insert_of_mem (F.subset_verts p hp v hvp)
          · rw [hvw]; exact Finset.mem_insert_self w S
        · exact Finset.mem_insert_of_mem (F.subset_verts a (Finset.mem_of_mem_erase ha') v hv)
      cover := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvw | hv'
        · rw [hvw]
          exact ⟨p', Finset.mem_insert_self _ _, by simp [p', DirPath.appendVertex]⟩
        · rcases F.cover v hv' with ⟨r, hr, hvr⟩
          by_cases hrp : r = p
          · subst hrp
            exact ⟨p', Finset.mem_insert_self _ _, by simp [p', DirPath.appendVertex, hvr]⟩
          · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrp, hr⟩), hvr⟩ }
  | ⟨F, .prepend p hp hadj⟩ =>
    let p' := DirPath.prependVertex w p (F.not_mem_of_not_mem_set hw hp) hadj
    { paths := insert p' (F.paths.erase p)
      pairwise_disjoint := by
        intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hne rfl)
        · rcases Finset.mem_erase.mp hb' with ⟨hbne, hbF⟩
          intro x hxa hxb
          simp only [p', DirPath.prependVertex, List.mem_cons] at hxa
          rcases hxa with hxw | hxp
          · rw [hxw] at hxb; exact F.not_mem_of_not_mem_set hw hbF hxb
          · exact F.pairwise_disjoint p hp b hbF hbne.symm hxp hxb
        · rcases Finset.mem_erase.mp ha' with ⟨hane, haF⟩
          intro x hxa hxb
          simp only [p', DirPath.prependVertex, List.mem_cons] at hxb
          rcases hxb with hxw | hxp
          · rw [hxw] at hxa; exact F.not_mem_of_not_mem_set hw haF hxa
          · exact F.pairwise_disjoint a haF p hp hane hxa hxp
        · exact F.pairwise_disjoint a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hne
      subset_verts := by
        intro a ha v hv
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp only [p', DirPath.prependVertex, List.mem_cons] at hv
          rcases hv with hvw | hvp
          · rw [hvw]; exact Finset.mem_insert_self w S
          · exact Finset.mem_insert_of_mem (F.subset_verts p hp v hvp)
        · exact Finset.mem_insert_of_mem (F.subset_verts a (Finset.mem_of_mem_erase ha') v hv)
      cover := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvw | hv'
        · rw [hvw]
          exact ⟨p', Finset.mem_insert_self _ _, by simp [p', DirPath.prependVertex]⟩
        · rcases F.cover v hv' with ⟨r, hr, hvr⟩
          by_cases hrp : r = p
          · subst hrp
            exact ⟨p', Finset.mem_insert_self _ _, by simp [p', DirPath.prependVertex, hvr]⟩
          · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrp, hr⟩), hvr⟩ }
  | ⟨F, .merge p q hp hq hne hpw hwq⟩ =>
    let pq' := p.mergeThrough q w (F.pairwise_disjoint p hp q hq hne)
      (F.not_mem_of_not_mem_set hw hp) (F.not_mem_of_not_mem_set hw hq) hpw hwq
    { paths := insert pq' ((F.paths.erase p).erase q)
      pairwise_disjoint := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hab rfl)
        · rcases Finset.mem_erase.mp hb' with ⟨hbq, hb'⟩
          rcases Finset.mem_erase.mp hb' with ⟨hbp, hbF⟩
          intro x hxa hxb
          simp only [pq', DirPath.mergeThrough, List.mem_append, List.mem_cons] at hxa
          rcases hxa with hxp | hxw | hxq
          · exact F.pairwise_disjoint p hp b hbF hbp.symm hxp hxb
          · rw [hxw] at hxb; exact F.not_mem_of_not_mem_set hw hbF hxb
          · exact F.pairwise_disjoint q hq b hbF hbq.symm hxq hxb
        · rcases Finset.mem_erase.mp ha' with ⟨haq, ha'⟩
          rcases Finset.mem_erase.mp ha' with ⟨hap, haF⟩
          intro x hxa hxb
          simp only [pq', DirPath.mergeThrough, List.mem_append, List.mem_cons] at hxb
          rcases hxb with hxp | hxw | hxq
          · exact F.pairwise_disjoint a haF p hp hap hxa hxp
          · rw [hxw] at hxa; exact F.not_mem_of_not_mem_set hw haF hxa
          · exact F.pairwise_disjoint a haF q hq haq hxa hxq
        · exact F.pairwise_disjoint a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha'))
            b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb')) hab
      subset_verts := by
        intro a ha v hv
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp only [pq', DirPath.mergeThrough, List.mem_append, List.mem_cons] at hv
          rcases hv with hvp | hvw | hvq
          · exact Finset.mem_insert_of_mem (F.subset_verts p hp v hvp)
          · rw [hvw]; exact Finset.mem_insert_self w S
          · exact Finset.mem_insert_of_mem (F.subset_verts q hq v hvq)
        · exact Finset.mem_insert_of_mem
            (F.subset_verts a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha')) v hv)
      cover := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvw | hv'
        · rw [hvw]
          exact ⟨pq', Finset.mem_insert_self _ _, by simp [pq', DirPath.mergeThrough]⟩
        · rcases F.cover v hv' with ⟨r, hr, hvr⟩
          by_cases hrp : r = p
          · subst hrp
            exact ⟨pq', Finset.mem_insert_self _ _, by simp [pq', DirPath.mergeThrough, hvr]⟩
          · by_cases hrq : r = q
            · subst hrq
              exact ⟨pq', Finset.mem_insert_self _ _, by simp [pq', DirPath.mergeThrough, hvr]⟩
            · exact ⟨r, Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hrp, hr⟩⟩), hvr⟩ }

/-- Inverse of `applyExtension`: delete `w` by splitting the unique path containing `w`. -/
noncomputable def splitAtVertex {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) (F' : LinearForest adj (insert w S)) :
    (F : LinearForest adj S) × ForestExtension w F :=
  let r := F'.pathOfVertex w (Finset.mem_insert_self w S)
  let hr : r ∈ F'.paths := F'.pathOfVertex_mem w (Finset.mem_insert_self w S)
  let hwr : w ∈ r.verts := F'.mem_pathOfVertex w (Finset.mem_insert_self w S)
  let ba := splitAtMem r.verts w hwr
  have hspec : ba.1 ++ w :: ba.2 = r.verts := splitAtMem_spec r.verts w hwr
  have hnd := splitAtMem_nodup_props r.nodup hwr
  have hch := isChain_of_append_cons (hspec.symm ▸ r.chain)
  have hsub_other : ∀ a ∈ F'.paths.erase r, ∀ v ∈ a.verts, v ∈ S := by
    intro a ha v hv
    rcases Finset.mem_erase.mp ha with ⟨har, haF⟩
    rcases Finset.mem_insert.mp (F'.subset_verts a haF v hv) with rfl | hvS
    · exact False.elim (har (F'.mem_unique haF hr hv hwr))
    · exact hvS
  have hsub_left : ∀ v ∈ ba.1, v ∈ S := by
    intro v hv
    have hvr : v ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hv
    rcases Finset.mem_insert.mp (F'.subset_verts r hr v hvr) with rfl | hvS
    · exact False.elim (hnd.2.2.1 hv)
    · exact hvS
  have hsub_right : ∀ v ∈ ba.2, v ∈ S := by
    intro v hv
    have hvr : v ∈ r.verts := by
      rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hv)
    rcases Finset.mem_insert.mp (F'.subset_verts r hr v hvr) with rfl | hvS
    · exact False.elim (hnd.2.2.2.1 hv)
    · exact hvS
  if hb : ba.1 = [] then
    if ha : ba.2 = [] then
      let F : LinearForest adj S :=
        { paths := F'.paths.erase r
          pairwise_disjoint := fun a ha' b hb' hne =>
            F'.pairwise_disjoint a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hne
          subset_verts := hsub_other
          cover := by
            intro v hvS
            rcases F'.cover v (Finset.mem_insert_of_mem hvS) with ⟨a, haF, hva⟩
            have har : a ≠ r := by
              rintro rfl
              rw [← hspec, hb, ha] at hva
              simp only [List.nil_append, List.mem_singleton] at hva
              exact hw (hva ▸ hvS)
            exact ⟨a, Finset.mem_erase.mpr ⟨har, haF⟩, hva⟩ }
      ⟨F, .isolated⟩
    else
      let q : DirPath adj := ⟨ba.2, ha, hnd.2.1, hch.2.1⟩
      let F : LinearForest adj S :=
        { paths := insert q (F'.paths.erase r)
          pairwise_disjoint := by
            intro a ha' b hb' hne
            rcases Finset.mem_insert.mp ha' with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb' with rfl | hb1
            · exact False.elim (hne rfl)
            · rcases Finset.mem_erase.mp hb1 with ⟨hbr, hbF⟩
              intro x hxa hxb
              have hxr : x ∈ r.verts := by
                rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hxa)
              exact F'.pairwise_disjoint r hr b hbF hbr.symm hxr hxb
            · rcases Finset.mem_erase.mp ha1 with ⟨har, haF⟩
              intro x hxa hxb
              have hxr : x ∈ r.verts := by
                rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hxb)
              exact F'.pairwise_disjoint a haF r hr har hxa hxr
            · exact F'.pairwise_disjoint a (Finset.mem_of_mem_erase ha1)
                b (Finset.mem_of_mem_erase hb1) hne
          subset_verts := by
            intro a ha' v hv
            rcases Finset.mem_insert.mp ha' with rfl | ha1
            · exact hsub_right v hv
            · exact hsub_other a ha1 v hv
          cover := by
            intro v hvS
            rcases F'.cover v (Finset.mem_insert_of_mem hvS) with ⟨a, haF, hva⟩
            by_cases har : a = r
            · subst har
              rw [← hspec, hb] at hva
              simp only [List.nil_append, List.mem_cons] at hva
              rcases hva with rfl | hvq
              · exact False.elim (hw hvS)
              · exact ⟨q, Finset.mem_insert_self _ _, hvq⟩
            · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨har, haF⟩), hva⟩ }
      ⟨F, .prepend q (Finset.mem_insert_self _ _) (hch.2.2.2 ha)⟩
  else
    if ha : ba.2 = [] then
      let p : DirPath adj := ⟨ba.1, hb, hnd.1, hch.1⟩
      let F : LinearForest adj S :=
        { paths := insert p (F'.paths.erase r)
          pairwise_disjoint := by
            intro a ha' b hb' hne
            rcases Finset.mem_insert.mp ha' with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb' with rfl | hb1
            · exact False.elim (hne rfl)
            · rcases Finset.mem_erase.mp hb1 with ⟨hbr, hbF⟩
              intro x hxa hxb
              have hxr : x ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hxa
              exact F'.pairwise_disjoint r hr b hbF hbr.symm hxr hxb
            · rcases Finset.mem_erase.mp ha1 with ⟨har, haF⟩
              intro x hxa hxb
              have hxr : x ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hxb
              exact F'.pairwise_disjoint a haF r hr har hxa hxr
            · exact F'.pairwise_disjoint a (Finset.mem_of_mem_erase ha1)
                b (Finset.mem_of_mem_erase hb1) hne
          subset_verts := by
            intro a ha' v hv
            rcases Finset.mem_insert.mp ha' with rfl | ha1
            · exact hsub_left v hv
            · exact hsub_other a ha1 v hv
          cover := by
            intro v hvS
            rcases F'.cover v (Finset.mem_insert_of_mem hvS) with ⟨a, haF, hva⟩
            by_cases har : a = r
            · subst har
              rw [← hspec, ha] at hva
              simp only [List.mem_append, List.mem_singleton] at hva
              rcases hva with hvp | rfl
              · exact ⟨p, Finset.mem_insert_self _ _, hvp⟩
              · exact False.elim (hw hvS)
            · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨har, haF⟩), hva⟩ }
      ⟨F, .append p (Finset.mem_insert_self _ _) (hch.2.2.1 hb)⟩
    else
      let p : DirPath adj := ⟨ba.1, hb, hnd.1, hch.1⟩
      let q : DirPath adj := ⟨ba.2, ha, hnd.2.1, hch.2.1⟩
      have hpq : p ≠ q := by
        intro heq
        have hv : p.head ∈ q.verts := heq ▸ p.head_mem
        exact hnd.2.2.2.2 p.head_mem hv
      let F : LinearForest adj S :=
        { paths := insert p (insert q (F'.paths.erase r))
          pairwise_disjoint := by
            intro a ha' b hb' hne
            rcases Finset.mem_insert.mp ha' with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb' with rfl | hb1
            · exact False.elim (hne rfl)
            · rcases Finset.mem_insert.mp hb1 with rfl | hb2
              · exact hnd.2.2.2.2
              · rcases Finset.mem_erase.mp hb2 with ⟨hbr, hbF⟩
                intro x hxa hxb
                have hxr : x ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hxa
                exact F'.pairwise_disjoint r hr b hbF hbr.symm hxr hxb
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2
              · exact hnd.2.2.2.2.symm
              · rcases Finset.mem_erase.mp ha2 with ⟨har, haF⟩
                intro x hxa hxb
                have hxr : x ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hxb
                exact F'.pairwise_disjoint a haF r hr har hxa hxr
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
              rcases Finset.mem_insert.mp hb1 with rfl | hb2
              · exact False.elim (hne rfl)
              · rcases Finset.mem_erase.mp hb2 with ⟨hbr, hbF⟩
                intro x hxa hxb
                have hxr : x ∈ r.verts := by
                  rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hxa)
                exact F'.pairwise_disjoint r hr b hbF hbr.symm hxr hxb
              · rcases Finset.mem_erase.mp ha2 with ⟨har, haF⟩
                intro x hxa hxb
                have hxr : x ∈ r.verts := by
                  rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hxb)
                exact F'.pairwise_disjoint a haF r hr har hxa hxr
              · exact F'.pairwise_disjoint a (Finset.mem_of_mem_erase ha2)
                  b (Finset.mem_of_mem_erase hb2) hne
          subset_verts := by
            intro a ha' v hv
            rcases Finset.mem_insert.mp ha' with rfl | ha1
            · exact hsub_left v hv
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2
              · exact hsub_right v hv
              · exact hsub_other a ha2 v hv
          cover := by
            intro v hvS
            rcases F'.cover v (Finset.mem_insert_of_mem hvS) with ⟨a, haF, hva⟩
            by_cases har : a = r
            · subst har
              rw [← hspec] at hva
              simp only [List.mem_append, List.mem_cons] at hva
              rcases hva with hvp | rfl | hvq
              · exact ⟨p, Finset.mem_insert_self _ _, hvp⟩
              · exact False.elim (hw hvS)
              · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hvq⟩
            · exact ⟨a, Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨har, haF⟩)), hva⟩ }
      ⟨F, .merge p q (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hpq
        (hch.2.2.1 hb) (hch.2.2.2 ha)⟩

private theorem sigma_isolated_eq {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} {F₁ F₂ : LinearForest adj S} (hF : F₁ = F₂) :
    (⟨F₁, .isolated⟩ : (F : LinearForest adj S) × ForestExtension w F) = ⟨F₂, .isolated⟩ := by
  subst hF; rfl

private theorem sigma_append_eq {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} {F₁ F₂ : LinearForest adj S} {p₁ p₂ : DirPath adj}
    {hp₁ : p₁ ∈ F₁.paths} {hp₂ : p₂ ∈ F₂.paths}
    {h₁ : adj p₁.tail w} {h₂ : adj p₂.tail w}
    (hF : F₁ = F₂) (hp : p₁ = p₂) :
    (⟨F₁, .append p₁ hp₁ h₁⟩ : (F : LinearForest adj S) × ForestExtension w F) =
      ⟨F₂, .append p₂ hp₂ h₂⟩ := by
  subst hF; subst hp; rfl

private theorem sigma_prepend_eq {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} {F₁ F₂ : LinearForest adj S} {p₁ p₂ : DirPath adj}
    {hp₁ : p₁ ∈ F₁.paths} {hp₂ : p₂ ∈ F₂.paths}
    {h₁ : adj w p₁.head} {h₂ : adj w p₂.head}
    (hF : F₁ = F₂) (hp : p₁ = p₂) :
    (⟨F₁, .prepend p₁ hp₁ h₁⟩ : (F : LinearForest adj S) × ForestExtension w F) =
      ⟨F₂, .prepend p₂ hp₂ h₂⟩ := by
  subst hF; subst hp; rfl

private theorem sigma_merge_eq {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} {F₁ F₂ : LinearForest adj S} {p₁ p₂ q₁ q₂ : DirPath adj}
    {hp₁ : p₁ ∈ F₁.paths} {hp₂ : p₂ ∈ F₂.paths}
    {hq₁ : q₁ ∈ F₁.paths} {hq₂ : q₂ ∈ F₂.paths}
    {hne₁ : p₁ ≠ q₁} {hne₂ : p₂ ≠ q₂}
    {hpw₁ : adj p₁.tail w} {hpw₂ : adj p₂.tail w}
    {hwq₁ : adj w q₁.head} {hwq₂ : adj w q₂.head}
    (hF : F₁ = F₂) (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (⟨F₁, .merge p₁ q₁ hp₁ hq₁ hne₁ hpw₁ hwq₁⟩ : (F : LinearForest adj S) × ForestExtension w F) =
      ⟨F₂, .merge p₂ q₂ hp₂ hq₂ hne₂ hpw₂ hwq₂⟩ := by
  subst hF; subst hp; subst hq; rfl

private theorem splitAtMem_eq_of_verts {α : Type*} [DecidableEq α]
    {l a b : List α} {w : α} (hl : l = a ++ w :: b) (hwa : w ∉ a) (hw : w ∈ l) :
    splitAtMem l w hw = (a, b) := by
  subst hl
  exact splitAtMem_eq_of_append hwa hw

theorem splitAtVertex_applyExtension {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) (x : (F : LinearForest adj S) × ForestExtension w F) :
    splitAtVertex hw (applyExtension hw x) = x := by
  rcases x with ⟨F, ext⟩
  cases ext with
  | isolated =>
    set F' := applyExtension hw ⟨F, .isolated⟩
    have hpath : F'.pathOfVertex w (Finset.mem_insert_self w S) = DirPath.singleton adj w :=
      F'.pathOfVertex_eq _ (Finset.mem_insert_self _ _) (by simp [DirPath.singleton])
    have hnotmem : DirPath.singleton adj w ∉ F.paths := fun h =>
      F.not_mem_of_not_mem_set hw h (by simp [DirPath.singleton])
    have hF_eq : F'.paths.erase (DirPath.singleton adj w) = F.paths := by
      change (insert (DirPath.singleton adj w) F.paths).erase (DirPath.singleton adj w) = F.paths
      exact Finset.erase_insert hnotmem
    unfold splitAtVertex
    dsimp only
    have hba : splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S)) = ([], []) :=
      splitAtMem_eq_of_verts (by rw [hpath]; rfl) (by simp) _
    have hba1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 = [] := congrArg Prod.fst hba
    have hba2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = [] := congrArg Prod.snd hba
    split_ifs <;> try contradiction
    exact sigma_isolated_eq (LinearForest.ext (by simpa [hpath] using hF_eq))
  | append p hp hadj =>
    set F' := applyExtension hw ⟨F, .append p hp hadj⟩
    set p' := p.appendVertex w (F.not_mem_of_not_mem_set hw hp) hadj
    have hpath : F'.pathOfVertex w (Finset.mem_insert_self w S) = p' :=
      F'.pathOfVertex_eq _ (Finset.mem_insert_self _ _) (by simp [p', DirPath.appendVertex])
    have hnotmem : p' ∉ F.paths.erase p := fun h =>
      F.not_mem_of_not_mem_set hw (Finset.mem_of_mem_erase h) (by simp [p', DirPath.appendVertex])
    have hF_eq : insert p (F'.paths.erase p') = F.paths := by
      change insert p ((insert p' (F.paths.erase p)).erase p') = F.paths
      rw [Finset.erase_insert hnotmem, Finset.insert_erase hp]
    unfold splitAtVertex
    dsimp only
    have hba : splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S)) = (p.verts, []) :=
      splitAtMem_eq_of_verts (by rw [hpath]; rfl) (F.not_mem_of_not_mem_set hw hp) _
    have hba1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 = p.verts := congrArg Prod.fst hba
    have hba2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = [] := congrArg Prod.snd hba
    have hne1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 ≠ [] := by
      rw [hba1]; exact p.ne_nil
    split_ifs <;> try contradiction
    refine sigma_append_eq (LinearForest.ext ?_) (DirPath.ext hba1)
    change insert _ (F'.paths.erase (F'.pathOfVertex w (Finset.mem_insert_self w S))) = F.paths
    rw [← hF_eq]
    congr 1
    · exact DirPath.ext hba1
    · rw [hpath]
  | prepend p hp hadj =>
    set F' := applyExtension hw ⟨F, .prepend p hp hadj⟩
    set p' := DirPath.prependVertex w p (F.not_mem_of_not_mem_set hw hp) hadj
    have hpath : F'.pathOfVertex w (Finset.mem_insert_self w S) = p' :=
      F'.pathOfVertex_eq _ (Finset.mem_insert_self _ _) (by simp [p', DirPath.prependVertex])
    have hnotmem : p' ∉ F.paths.erase p := fun h =>
      F.not_mem_of_not_mem_set hw (Finset.mem_of_mem_erase h) (by simp [p', DirPath.prependVertex])
    have hF_eq : insert p (F'.paths.erase p') = F.paths := by
      change insert p ((insert p' (F.paths.erase p)).erase p') = F.paths
      rw [Finset.erase_insert hnotmem, Finset.insert_erase hp]
    unfold splitAtVertex
    dsimp only
    have hba : splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S)) = ([], p.verts) :=
      splitAtMem_eq_of_verts (by rw [hpath]; rfl) (by simp) _
    have hba1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 = [] := congrArg Prod.fst hba
    have hba2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = p.verts := congrArg Prod.snd hba
    have hne2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 ≠ [] := by
      rw [hba2]; exact p.ne_nil
    split_ifs <;> try contradiction
    refine sigma_prepend_eq (LinearForest.ext ?_) (DirPath.ext hba2)
    change insert _ (F'.paths.erase (F'.pathOfVertex w (Finset.mem_insert_self w S))) = F.paths
    rw [← hF_eq]
    congr 1
    · exact DirPath.ext hba2
    · rw [hpath]
  | merge p q hp hq hne hpw hwq =>
    set F' := applyExtension hw ⟨F, .merge p q hp hq hne hpw hwq⟩
    set pq' := p.mergeThrough q w (F.pairwise_disjoint p hp q hq hne)
      (F.not_mem_of_not_mem_set hw hp) (F.not_mem_of_not_mem_set hw hq) hpw hwq
    have hpath : F'.pathOfVertex w (Finset.mem_insert_self w S) = pq' :=
      F'.pathOfVertex_eq _ (Finset.mem_insert_self _ _) (by simp [pq', DirPath.mergeThrough])
    have hnotmem : pq' ∉ (F.paths.erase p).erase q := fun h =>
      F.not_mem_of_not_mem_set hw
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        (by simp [pq', DirPath.mergeThrough])
    have hq_er : q ∈ F.paths.erase p := Finset.mem_erase.mpr ⟨hne.symm, hq⟩
    have hF_eq : insert p (insert q (F'.paths.erase pq')) = F.paths := by
      change insert p (insert q ((insert pq' ((F.paths.erase p).erase q)).erase pq')) = F.paths
      rw [Finset.erase_insert hnotmem, Finset.insert_erase hq_er, Finset.insert_erase hp]
    unfold splitAtVertex
    dsimp only
    have hba : splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S)) = (p.verts, q.verts) :=
      splitAtMem_eq_of_verts (by rw [hpath]; rfl) (F.not_mem_of_not_mem_set hw hp) _
    have hba1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 = p.verts := congrArg Prod.fst hba
    have hba2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = q.verts := congrArg Prod.snd hba
    have hne1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 ≠ [] := by
      rw [hba1]; exact p.ne_nil
    have hne2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 ≠ [] := by
      rw [hba2]; exact q.ne_nil
    split_ifs <;> try contradiction
    refine sigma_merge_eq (LinearForest.ext ?_) (DirPath.ext hba1) (DirPath.ext hba2)
    change insert _ (insert _ (F'.paths.erase (F'.pathOfVertex w (Finset.mem_insert_self w S)))) =
      F.paths
    rw [← hF_eq]
    congr 1
    · exact DirPath.ext hba1
    · congr 1
      · exact DirPath.ext hba2
      · rw [hpath]

theorem applyExtension_splitAtVertex {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) (F' : LinearForest adj (insert w S)) :
    applyExtension hw (splitAtVertex hw F') = F' := by
  unfold splitAtVertex
  dsimp only
  set r := F'.pathOfVertex w (Finset.mem_insert_self w S)
  have hr : r ∈ F'.paths := F'.pathOfVertex_mem w (Finset.mem_insert_self w S)
  have hwr : w ∈ r.verts := F'.mem_pathOfVertex w (Finset.mem_insert_self w S)
  set ba := splitAtMem r.verts w hwr
  have hspec : ba.1 ++ w :: ba.2 = r.verts := splitAtMem_spec r.verts w hwr
  have hnd := splitAtMem_nodup_props r.nodup hwr
  split_ifs with hb ha ha
  · apply LinearForest.ext
    dsimp [applyExtension]
    refine Eq.trans ?_ (Finset.insert_erase hr)
    congr 1
    apply DirPath.ext
    rw [← hspec, hb, ha]
    rfl
  · apply LinearForest.ext
    dsimp [applyExtension]
    set q : DirPath adj := ⟨ba.2, ha, _, _⟩
    have hq_not_er : q ∉ F'.paths.erase r := by
      intro hmem
      rcases Finset.mem_erase.mp hmem with ⟨hqr, hqF⟩
      have hv : q.head ∈ r.verts := by
        rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w q.head_mem)
      exact F'.pairwise_disjoint q hqF r hr hqr q.head_mem hv
    refine Eq.trans ?_ (Finset.insert_erase hr)
    congr 1
    · apply DirPath.ext
      dsimp [DirPath.prependVertex]
      have hspec' : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
          (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 ++
          w :: (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
          (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = r.verts := hspec
      simpa [hb] using hspec'
    · exact Finset.erase_insert hq_not_er
  · apply LinearForest.ext
    dsimp [applyExtension]
    set p : DirPath adj := ⟨ba.1, hb, _, _⟩
    have hp_not_er : p ∉ F'.paths.erase r := by
      intro hmem
      rcases Finset.mem_erase.mp hmem with ⟨hpr, hpF⟩
      have hv : p.head ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ p.head_mem
      exact F'.pairwise_disjoint p hpF r hr hpr p.head_mem hv
    refine Eq.trans ?_ (Finset.insert_erase hr)
    congr 1
    · apply DirPath.ext
      dsimp [DirPath.appendVertex]
      have hspec' : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
          (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 ++
          w :: (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
          (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = r.verts := hspec
      simpa [ha] using hspec'
    · exact Finset.erase_insert hp_not_er
  · apply LinearForest.ext
    dsimp [applyExtension]
    set p : DirPath adj := ⟨ba.1, hb, _, _⟩
    set q : DirPath adj := ⟨ba.2, ha, _, _⟩
    have hpq : p ≠ q := by
      intro heq
      have hv : p.head ∈ q.verts := heq ▸ p.head_mem
      exact hnd.2.2.2.2 p.head_mem hv
    have hp_not_er : p ∉ insert q (F'.paths.erase r) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with hpeq | hmem'
      · exact hpq hpeq
      · rcases Finset.mem_erase.mp hmem' with ⟨hpr, hpF⟩
        have hv : p.head ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ p.head_mem
        exact F'.pairwise_disjoint p hpF r hr hpr p.head_mem hv
    have hq_not_er : q ∉ F'.paths.erase r := by
      intro hmem
      rcases Finset.mem_erase.mp hmem with ⟨hqr, hqF⟩
      have hv : q.head ∈ r.verts := by
        rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w q.head_mem)
      exact F'.pairwise_disjoint q hqF r hr hqr q.head_mem hv
    refine Eq.trans ?_ (Finset.insert_erase hr)
    congr 1
    · apply DirPath.ext
      exact hspec
    · rw [Finset.erase_insert hp_not_er, Finset.erase_insert hq_not_er]

/-- Exact 4-case disjoint bijection for inserting a fresh vertex `w ∉ S`. -/
noncomputable def forestInsertEquiv {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) :
    LinearForest adj (insert w S) ≃ (F : LinearForest adj S) × ForestExtension w F where
  toFun := splitAtVertex hw
  invFun := applyExtension hw
  left_inv := applyExtension_splitAtVertex hw
  right_inv := splitAtVertex_applyExtension hw

/-- Exact 4-case disjoint bijection across step `s → s + 1` of the prefix ordering. -/
noncomputable def prefixStepEquiv {m : ℕ} {adj : Fin m → Fin m → Prop}
    (order : Equiv.Perm (Fin m)) {s : ℕ} (hs : s < m) :
    PrefixForest adj order (s + 1) ≃
      (F : PrefixForest adj order s) × ForestExtension (order ⟨s, hs⟩) F :=
  (LinearForest.cast (prefixSet_succ order hs)).trans
    (forestInsertEquiv (order_not_mem_prefixSet order hs))

end LinearForestDef

/-! ## Section 3: Multiset Selection and Raw Signature Transitions -/

section MultisetTransitions

def selectOne {β : Type*} : List β → List (β × List β)
  | [] => []
  | x :: xs => (x, xs) :: (selectOne xs).map (fun p => (p.1, x :: p.2))

def selectOrderedTwo {β : Type*} (l : List β) : List (β × β × List β) :=
  (selectOne l).flatMap fun p =>
    (selectOne p.2).map fun q => (p.1, q.1, q.2)

theorem selectOne_map {β γ : Type*} (f : β → γ) (l : List β) :
    selectOne (l.map f) = (selectOne l).map (fun p => (f p.1, p.2.map f)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, selectOne, ih, List.map_map]
    congr 1

theorem selectOne_perm {β : Type*} {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    (((selectOne l₁).map (fun p => (p.1, (p.2 : Multiset β)))) : Multiset (β × Multiset β)) =
      ↑((selectOne l₂).map (fun p => (p.1, (p.2 : Multiset β)))) := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ h ih =>
    simp only [selectOne, List.map_cons, ← Multiset.cons_coe]
    rw [Multiset.coe_eq_coe.mpr h]
    congr 1
    have htail := congrArg (Multiset.map (fun p : β × Multiset β => (p.1, x ::ₘ p.2))) ih
    simp only [Multiset.map_coe, List.map_map, Function.comp_def] at htail ⊢
    exact htail
  | swap x y l =>
    simp only [selectOne, List.map_cons, ← Multiset.cons_coe]
    rw [Multiset.cons_swap]
    congr 2
    apply Multiset.coe_eq_coe.mpr
    apply List.Perm.of_eq
    simp only [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    congr 1
    exact Multiset.cons_swap y x (p.2 : Multiset β)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Choose one element from a multiset together with the remaining multiset, with multiplicity. -/
def multisetSelectOne {β : Type*} : Multiset β → Multiset (β × Multiset β) :=
  Quot.lift (fun l => ↑((selectOne l).map (fun p => (p.1, (p.2 : Multiset β)))))
    (fun _ _ h => selectOne_perm h)

/-- Choose an ordered pair of distinct occurrences from a multiset with the remainder. -/
def multisetSelectTwo {β : Type*} (M : Multiset β) : Multiset (β × β × Multiset β) :=
  (multisetSelectOne M).bind fun p =>
    (multisetSelectOne p.2).map fun q => (p.1, q.1, q.2)

theorem multisetSelectOne_coe {β : Type*} (l : List β) :
    multisetSelectOne (l : Multiset β) =
      ↑((selectOne l).map (fun p => (p.1, (p.2 : Multiset β)))) := rfl

theorem multisetSelectTwo_coe {β : Type*} (l : List β) :
    multisetSelectTwo (l : Multiset β) =
      ↑((selectOrderedTwo l).map (fun p => (p.1, p.2.1, (p.2.2 : Multiset β)))) := by
  unfold multisetSelectTwo selectOrderedTwo
  rw [multisetSelectOne_coe, ← Multiset.map_coe, Multiset.bind_map]
  have hfn : (fun p : β × List β =>
      Multiset.map (fun q => (p.1, q.1, q.2)) (multisetSelectOne (p.2 : Multiset β))) =
      fun p : β × List β =>
        (((selectOne p.2).map (fun q => (p.1, q.1, (q.2 : Multiset β)))) :
          Multiset (β × β × Multiset β)) := by
    funext p
    rw [multisetSelectOne_coe, Multiset.map_coe, List.map_map]
    rfl
  rw [hfn, Multiset.coe_bind, List.map_flatMap]
  congr 1
  simp only [List.map_map, Function.comp_def]

theorem multisetSelectOne_map {β γ : Type*} (f : β → γ) (M : Multiset β) :
    multisetSelectOne (M.map f) =
      (multisetSelectOne M).map (fun p => (f p.1, p.2.map f)) := by
  refine Quotient.inductionOn M fun l => ?_
  change multisetSelectOne ((l.map f : List γ) : Multiset γ) =
    (multisetSelectOne (l : Multiset β)).map (fun p => (f p.1, p.2.map f))
  rw [multisetSelectOne_coe, selectOne_map, multisetSelectOne_coe, Multiset.map_coe,
    List.map_map, List.map_map]
  rfl

theorem multisetSelectTwo_map {β γ : Type*} (f : β → γ) (M : Multiset β) :
    multisetSelectTwo (M.map f) =
      (multisetSelectTwo M).map (fun p => (f p.1, f p.2.1, p.2.2.map f)) := by
  unfold multisetSelectTwo
  rw [multisetSelectOne_map, Multiset.map_bind, Multiset.bind_map]
  congr 1
  funext p
  rw [multisetSelectOne_map, Multiset.map_map, Multiset.map_map]
  rfl

private theorem selectOne_mem_spec_list {β : Type*} (l : List β) {x : β} {R : Multiset β}
    (hl : (x, R) ∈ multisetSelectOne (l : Multiset β)) : x ::ₘ R = (l : Multiset β) := by
  induction l generalizing x R with
  | nil =>
    rw [multisetSelectOne_coe] at hl
    simp [selectOne] at hl
  | cons a as ih =>
    rw [multisetSelectOne_coe] at hl
    simp only [selectOne, List.map_cons, List.map_map,
      Multiset.mem_coe, List.mem_cons, List.mem_map] at hl
    rcases hl with heq | ⟨p, hp, heq⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rfl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hsub : p.1 ::ₘ (p.2 : Multiset β) = (as : Multiset β) :=
        ih (by rw [multisetSelectOne_coe]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      change p.1 ::ₘ (a ::ₘ (p.2 : Multiset β)) = a ::ₘ (as : Multiset β)
      rw [Multiset.cons_swap, hsub]

theorem multisetSelectOne_mem_spec {β : Type*} {M : Multiset β} {x : β} {R : Multiset β}
    (h : (x, R) ∈ multisetSelectOne M) : x ::ₘ R = M :=
  Quotient.inductionOn M (fun l hl => selectOne_mem_spec_list l hl) h

theorem multisetSelectTwo_mem_spec {β : Type*} {M : Multiset β} {x y : β} {R : Multiset β}
    (h : (x, y, R) ∈ multisetSelectTwo M) : x ::ₘ y ::ₘ R = M := by
  unfold multisetSelectTwo at h
  rw [Multiset.mem_bind] at h
  rcases h with ⟨p, hp, hq⟩
  rw [Multiset.mem_map] at hq
  rcases hq with ⟨q, hq_mem, hq_eq⟩
  rcases Prod.mk.inj hq_eq with ⟨rfl, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
  have h1 := multisetSelectOne_mem_spec hp
  have h2 := multisetSelectOne_mem_spec hq_mem
  rw [h2, h1]

private theorem multisetSelectOne_nodup_list {β : Type*} [DecidableEq β]
    (l : List β) (hl : (l : Multiset β).Nodup) :
    multisetSelectOne (l : Multiset β) =
      (l : Multiset β).map (fun x => (x, (l : Multiset β).erase x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [Multiset.coe_nodup, List.nodup_cons] at hl
    rcases hl with ⟨hx, hxs⟩
    have ih' := ih (Multiset.coe_nodup.mpr hxs)
    have hmap_xs :
        (((selectOne xs).map (fun p => (p.1, (x :: p.2 : Multiset β)))) :
          Multiset (β × Multiset β)) =
        (multisetSelectOne (xs : Multiset β)).map (fun p => (p.1, x ::ₘ p.2)) := by
      rw [multisetSelectOne_coe, Multiset.map_coe, List.map_map]
      rfl
    rw [multisetSelectOne_coe]
    simp only [selectOne, List.map_cons, List.map_map, ← Multiset.cons_coe, Multiset.map_cons]
    dsimp only [Function.comp_def]
    rw [hmap_xs, ih', Multiset.erase_cons_head, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    have hyx : y ≠ x := fun heq => hx (heq ▸ Multiset.mem_coe.mp hy)
    dsimp only [Function.comp_def]
    congr 1
    exact (Multiset.erase_cons_tail _ hyx.symm).symm

theorem multisetSelectOne_nodup {β : Type*} [DecidableEq β] {M : Multiset β} (hnd : M.Nodup) :
    multisetSelectOne M = M.map (fun x => (x, M.erase x)) :=
  Quotient.inductionOn M (fun l hl => multisetSelectOne_nodup_list l hl) hnd

theorem multisetSelectOne_finset {β : Type*} [DecidableEq β] (S : Finset β) :
    multisetSelectOne S.val = S.val.map (fun x => (x, (S.erase x).val)) := by
  simpa [Finset.erase_val] using multisetSelectOne_nodup S.nodup

theorem multisetSelectTwo_finset {β : Type*} [DecidableEq β] (S : Finset β) :
    multisetSelectTwo S.val =
      S.val.bind (fun x => (S.erase x).val.map (fun y => (x, y, ((S.erase x).erase y).val))) := by
  unfold multisetSelectTwo
  rw [multisetSelectOne_finset, Multiset.bind_map]
  congr 1
  funext x
  rw [multisetSelectOne_finset, Multiset.map_map]
  rfl

/-- One-step uncompressed multiset transition on endpoint-signature multisets. -/
def rawTransitions {α : Type*} (info : α → Bool × α) (wft : α)
    (M : Multiset (α × α)) : Multiset (Multiset (α × α)) :=
  let remap : α × α → α × α := fun p => ((info p.1).2, (info p.2).2)
  {(wft, wft) ::ₘ M.map remap} +
  ((multisetSelectOne M).filter (fun p => (info p.1.2).1 = true)).map
    (fun p => ((info p.1.1).2, wft) ::ₘ p.2.map remap) +
  ((multisetSelectOne M).filter (fun p => (info p.1.1).1 = true)).map
    (fun p => (wft, (info p.1.2).2) ::ₘ p.2.map remap) +
  ((multisetSelectTwo M).filter
      (fun p => (info p.1.2).1 = true ∧ (info p.2.1.1).1 = true)).map
    (fun p => ((info p.1.1).2, (info p.2.1.2).2) ::ₘ p.2.2.map remap)

theorem mem_rawTransitions {α : Type*} {info : α → Bool × α} {wft : α}
    {M M' : Multiset (α × α)} :
    M' ∈ rawTransitions info wft M ↔
      let remap : α × α → α × α := fun p => ((info p.1).2, (info p.2).2)
      M' = (wft, wft) ::ₘ M.map remap ∨
      (∃ p R, (p, R) ∈ multisetSelectOne M ∧ (info p.2).1 = true ∧
        M' = ((info p.1).2, wft) ::ₘ R.map remap) ∨
      (∃ p R, (p, R) ∈ multisetSelectOne M ∧ (info p.1).1 = true ∧
        M' = (wft, (info p.2).2) ::ₘ R.map remap) ∨
      (∃ p q R, (p, q, R) ∈ multisetSelectTwo M ∧
        (info p.2).1 = true ∧ (info q.1).1 = true ∧
        M' = ((info p.1).2, (info q.2).2) ::ₘ R.map remap) := by
  unfold rawTransitions
  simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, Multiset.mem_filter]
  constructor
  · rintro (((h1 | ⟨⟨p, R⟩, ⟨hpR, hadj⟩, hM'⟩) | ⟨⟨p, R⟩, ⟨hpR, hadj⟩, hM'⟩) |
        ⟨⟨p, q, R⟩, ⟨hpqR, hadj1, hadj2⟩, hM'⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨p, R, hpR, hadj, hM'.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, R, hpR, hadj, hM'.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, q, R, hpqR, hadj1, hadj2, hM'.symm⟩))
  · rintro (h1 | ⟨p, R, hpR, hadj, hM'⟩ | ⟨p, R, hpR, hadj, hM'⟩ |
        ⟨p, q, R, hpqR, hadj1, hadj2, hM'⟩)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr ⟨(p, R), ⟨hpR, hadj⟩, hM'.symm⟩))
    · exact Or.inl (Or.inr ⟨(p, R), ⟨hpR, hadj⟩, hM'.symm⟩)
    · exact Or.inr ⟨(p, q, R), ⟨hpqR, hadj1, hadj2⟩, hM'.symm⟩

end MultisetTransitions

/-! ## Section 4: Future-Neighborhood Signature Quotient and Exact Counting -/

section SignatureQuotient

/-- A compatible future-neighborhood signature schedule across steps `0..m`. -/
structure SigSchedule {m : ℕ} (adj : Fin m → Fin m → Prop)
    (order : Equiv.Perm (Fin m)) (α : Type*) where
  sig : ℕ → Fin m → α
  stepInfo : ℕ → α → Bool × α
  newSig : ℕ → α
  adj_spec : ∀ s (hs : s < m), ∀ u ∈ prefixSet order s,
    (stepInfo s (sig s u)).1 = true ↔ adj u (order ⟨s, hs⟩)
  next_spec : ∀ s (_ : s < m), ∀ u ∈ prefixSet order s,
    (stepInfo s (sig s u)).2 = sig (s + 1) u
  new_spec : ∀ s (hs : s < m),
    sig (s + 1) (order ⟨s, hs⟩) = newSig s

/-- Endpoint signature multiset of a prefix linear forest at step `s`. -/
def forestProj {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (s : ℕ) (F : PrefixForest adj order s) :
    Multiset (α × α) :=
  F.paths.val.map (fun p => (sched.sig s p.head, sched.sig s p.tail))

/-- Exact count of prefix linear forests at step `s` with projected signature multiset `M`. -/
noncomputable def forestCount {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (s : ℕ) (M : Multiset (α × α)) : ℕ :=
  Fintype.card {F : PrefixForest adj order s // forestProj sched s F = M}

private theorem count_map_filter_finset {β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (P : β → Prop) [DecidablePred P] (g : β → γ) (c : γ) :
    ((S.val.filter P).map g).count c =
      Fintype.card {x : β // x ∈ S ∧ P x ∧ g x = c} := by
  classical
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    Multiset.filter_filter]
  dsimp only [Function.comp_def]
  have h1 : (S.val.filter (fun x => c = g x ∧ P x)).card =
      (S.filter (fun x => c = g x ∧ P x)).card := rfl
  rw [h1, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ =>
        ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.2,
          (Finset.mem_filter.mp hx).2.1.symm⟩
      invFun := fun ⟨x, hx1, hx2, hx3⟩ => ⟨x, Finset.mem_filter.mpr ⟨hx1, hx3.symm, hx2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem bind_erase_eq_offDiag {β : Type*} [DecidableEq β] (S : Finset β) :
    S.val.bind (fun x => (S.erase x).val.map (fun y => (x, y))) = S.offDiag.val := by
  apply (Multiset.Nodup.ext ?_ S.offDiag.nodup).mpr
  · intro xy
    simp only [Multiset.mem_bind, Multiset.mem_map, Finset.mem_val, Finset.mem_erase,
      Finset.mem_offDiag]
    constructor
    · rintro ⟨x, hx, y, ⟨hyx, hy⟩, rfl⟩
      exact ⟨hx, hy, hyx.symm⟩
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨xy.1, hx, xy.2, ⟨hxy.symm, hy⟩, rfl⟩
  · rw [Multiset.nodup_bind]
    refine ⟨?_, ?_⟩
    · intro x _
      exact (S.erase x).nodup.map (fun y₁ y₂ h => (Prod.mk.inj h).2)
    · rcases Multiset.nodup_iff_pairwise.mp S.nodup with ⟨l, hl, hpl⟩
      refine ⟨l, hl, hpl.imp ?_⟩
      intro x₁ x₂ hne
      dsimp only [Function.onFun]
      rw [Multiset.disjoint_left]
      intro xy h1 h2
      rw [Multiset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

theorem fiber_card_eq_rawTransitions_count {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hadj_symm : ∀ u v, adj u v ↔ adj v u)
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m)
    (F : PrefixForest adj order s) (M' : Multiset (α × α)) :
    Fintype.card {ext : ForestExtension (order ⟨s, hs⟩) F //
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, ext⟩) = M'} =
      (rawTransitions (sched.stepInfo s) (sched.newSig s) (forestProj sched s F)).count M' := by
  classical
  set w := order ⟨s, hs⟩
  let hw := order_not_mem_prefixSet order hs
  let info := sched.stepInfo s
  let wft := sched.newSig s
  let remap : α × α → α × α := fun p => ((info p.1).2, (info p.2).2)
  let sigPairS : DirPath adj → α × α := fun p => (sched.sig s p.head, sched.sig s p.tail)
  let sigPairNext : DirPath adj → α × α := fun p => (sched.sig (s + 1) p.head, sched.sig (s + 1) p.tail)
  have hremap_mem : ∀ r ∈ F.paths, sigPairNext r = remap (sigPairS r) := by
    intro r hr
    apply Prod.ext
    · exact (sched.next_spec s hs r.head (F.subset_verts r hr r.head r.head_mem)).symm
    · exact (sched.next_spec s hs r.tail (F.subset_verts r hr r.tail r.tail_mem)).symm
  have hmap_sub : ∀ T : Finset (DirPath adj), T ⊆ F.paths →
      T.val.map sigPairNext = (T.val.map sigPairS).map remap := by
    intro T hT
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro r hr
    exact hremap_mem r (hT hr)
  have hproj_iso :
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, .isolated⟩) =
        (wft, wft) ::ₘ (forestProj sched s F).map remap := by
    unfold forestProj prefixStepEquiv
    dsimp [LinearForest.cast, forestInsertEquiv, applyExtension]
    have hnotmem : DirPath.singleton adj w ∉ F.paths.val := fun h =>
      F.not_mem_of_not_mem_set hw h (by simp [DirPath.singleton, w])
    rw [Multiset.ndinsert_of_notMem hnotmem, Multiset.map_cons]
    congr 1
    · exact Prod.ext (sched.new_spec s hs) (sched.new_spec s hs)
    · exact hmap_sub F.paths Finset.Subset.rfl
  have hproj_app : ∀ (p : DirPath adj) (hp : p ∈ F.paths) (hadj : adj p.tail w),
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, .append p hp hadj⟩) =
        ((info (sched.sig s p.head)).2, wft) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) := by
    intro p hp hadj
    unfold forestProj prefixStepEquiv
    dsimp [LinearForest.cast, forestInsertEquiv, applyExtension]
    set p' := p.appendVertex w (F.not_mem_of_not_mem_set hw hp) hadj
    have hnotmem : p' ∉ F.paths.val.erase p := fun h =>
      F.not_mem_of_not_mem_set hw (Multiset.mem_of_mem_erase h)
        (by simp [p', DirPath.appendVertex, w])
    rw [Multiset.ndinsert_of_notMem hnotmem, Multiset.map_cons]
    congr 1
    · apply Prod.ext
      · simp only [p', DirPath.appendVertex_head]
        exact (sched.next_spec s hs p.head (F.subset_verts p hp p.head p.head_mem)).symm
      · simp only [p', DirPath.appendVertex_tail]
        exact sched.new_spec s hs
    · exact hmap_sub (F.paths.erase p) (Finset.erase_subset p F.paths)
  have hproj_pre : ∀ (p : DirPath adj) (hp : p ∈ F.paths) (hadj : adj w p.head),
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, .prepend p hp hadj⟩) =
        (wft, (info (sched.sig s p.tail)).2) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) := by
    intro p hp hadj
    unfold forestProj prefixStepEquiv
    dsimp [LinearForest.cast, forestInsertEquiv, applyExtension]
    set p' := DirPath.prependVertex w p (F.not_mem_of_not_mem_set hw hp) hadj
    have hnotmem : p' ∉ F.paths.val.erase p := fun h =>
      F.not_mem_of_not_mem_set hw (Multiset.mem_of_mem_erase h)
        (by simp [p', DirPath.prependVertex, w])
    rw [Multiset.ndinsert_of_notMem hnotmem, Multiset.map_cons]
    congr 1
    · apply Prod.ext
      · simp only [p', DirPath.prependVertex_head]
        exact sched.new_spec s hs
      · simp only [p', DirPath.prependVertex_tail]
        exact (sched.next_spec s hs p.tail (F.subset_verts p hp p.tail p.tail_mem)).symm
    · exact hmap_sub (F.paths.erase p) (Finset.erase_subset p F.paths)
  have hproj_mrg : ∀ (p q : DirPath adj) (hp : p ∈ F.paths) (hq : q ∈ F.paths) (hne : p ≠ q)
      (hpw : adj p.tail w) (hwq : adj w q.head),
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, .merge p q hp hq hne hpw hwq⟩) =
        ((info (sched.sig s p.head)).2, (info (sched.sig s q.tail)).2) ::ₘ
          ((((F.paths.erase p).erase q).val.map sigPairS).map remap) := by
    intro p q hp hq hne hpw hwq
    unfold forestProj prefixStepEquiv
    dsimp [LinearForest.cast, forestInsertEquiv, applyExtension]
    set pq' := p.mergeThrough q w (F.pairwise_disjoint p hp q hq hne)
      (F.not_mem_of_not_mem_set hw hp) (F.not_mem_of_not_mem_set hw hq) hpw hwq
    have hnotmem : pq' ∉ (F.paths.val.erase p).erase q := fun h =>
      F.not_mem_of_not_mem_set hw
        (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h))
        (by simp [pq', DirPath.mergeThrough, w])
    rw [Multiset.ndinsert_of_notMem hnotmem, Multiset.map_cons]
    congr 1
    · apply Prod.ext
      · simp only [pq', DirPath.mergeThrough_head]
        exact (sched.next_spec s hs p.head (F.subset_verts p hp p.head p.head_mem)).symm
      · simp only [pq', DirPath.mergeThrough_tail]
        exact (sched.next_spec s hs q.tail (F.subset_verts q hq q.tail q.tail_mem)).symm
    · exact hmap_sub ((F.paths.erase p).erase q)
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
  -- Split the LHS using the 4-way sum equivalence.
  have hlhs :
      Fintype.card {ext : ForestExtension w F //
        forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, ext⟩) = M'} =
      Fintype.card {u : Unit // (wft, wft) ::ₘ (forestProj sched s F).map remap = M'} +
      Fintype.card {p : DirPath adj // p ∈ F.paths ∧ adj p.tail w ∧
        ((info (sched.sig s p.head)).2, wft) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) = M'} +
      Fintype.card {p : DirPath adj // p ∈ F.paths ∧ adj w p.head ∧
        (wft, (info (sched.sig s p.tail)).2) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) = M'} +
      Fintype.card {pq : DirPath adj × DirPath adj //
        pq.1 ∈ F.paths ∧ pq.2 ∈ F.paths ∧ pq.1 ≠ pq.2 ∧
        adj pq.1.tail w ∧ adj w pq.2.head ∧
        ((info (sched.sig s pq.1.head)).2, (info (sched.sig s pq.2.tail)).2) ::ₘ
          ((((F.paths.erase pq.1).erase pq.2).val.map sigPairS).map remap) = M'} := by
    let eSub : {ext : ForestExtension w F //
        forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, ext⟩) = M'} ≃
      {u : Unit // (wft, wft) ::ₘ (forestProj sched s F).map remap = M'} ⊕
      {p : DirPath adj // p ∈ F.paths ∧ adj p.tail w ∧
        ((info (sched.sig s p.head)).2, wft) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) = M'} ⊕
      {p : DirPath adj // p ∈ F.paths ∧ adj w p.head ∧
        (wft, (info (sched.sig s p.tail)).2) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) = M'} ⊕
      {pq : DirPath adj × DirPath adj //
        pq.1 ∈ F.paths ∧ pq.2 ∈ F.paths ∧ pq.1 ≠ pq.2 ∧
        adj pq.1.tail w ∧ adj w pq.2.head ∧
        ((info (sched.sig s pq.1.head)).2, (info (sched.sig s pq.2.tail)).2) ::ₘ
          ((((F.paths.erase pq.1).erase pq.2).val.map sigPairS).map remap) = M'} :=
      { toFun := fun ⟨ext, hext⟩ => match ext with
          | .isolated => Sum.inl ⟨(), hproj_iso.symm.trans hext⟩
          | .append p hp hadj =>
              Sum.inr (Sum.inl ⟨p, hp, hadj, (hproj_app p hp hadj).symm.trans hext⟩)
          | .prepend p hp hadj =>
              Sum.inr (Sum.inr (Sum.inl ⟨p, hp, hadj, (hproj_pre p hp hadj).symm.trans hext⟩))
          | .merge p q hp hq hne hpw hwq =>
              Sum.inr (Sum.inr (Sum.inr
                ⟨(p, q), hp, hq, hne, hpw, hwq, (hproj_mrg p q hp hq hne hpw hwq).symm.trans hext⟩))
        invFun := fun
          | Sum.inl ⟨(), h⟩ => ⟨.isolated, hproj_iso.trans h⟩
          | Sum.inr (Sum.inl ⟨p, hp, hadj, h⟩) =>
              ⟨.append p hp hadj, (hproj_app p hp hadj).trans h⟩
          | Sum.inr (Sum.inr (Sum.inl ⟨p, hp, hadj, h⟩)) =>
              ⟨.prepend p hp hadj, (hproj_pre p hp hadj).trans h⟩
          | Sum.inr (Sum.inr (Sum.inr ⟨(p, q), hp, hq, hne, hpw, hwq, h⟩)) =>
              ⟨.merge p q hp hq hne hpw hwq, (hproj_mrg p q hp hq hne hpw hwq).trans h⟩
        left_inv := fun ⟨ext, _⟩ => by cases ext <;> rfl
        right_inv := fun x => by
          rcases x with ⟨⟨⟩, _⟩ | ⟨p, hp, hadj, _⟩ | ⟨p, hp, hadj, _⟩ |
            ⟨⟨p, q⟩, hp, hq, hne, hpw, hwq, _⟩ <;> rfl }
    rw [Fintype.card_congr eSub, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
    omega
  rw [hlhs]
  unfold rawTransitions
  simp only [Multiset.count_add]
  have h1 :
      Fintype.card {u : Unit // (wft, wft) ::ₘ (forestProj sched s F).map remap = M'} =
        ({(wft, wft) ::ₘ (forestProj sched s F).map remap} : Multiset (Multiset (α × α))).count M' := by
    by_cases h : (wft, wft) ::ₘ (forestProj sched s F).map remap = M'
    · subst h
      simp
    · rw [Multiset.count_singleton, ite_eq_right_iff.mpr (fun h' => False.elim (h h'.symm))]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, heq⟩ => h heq⟩
  have h2 :
      Fintype.card {p : DirPath adj // p ∈ F.paths ∧ adj p.tail w ∧
        ((info (sched.sig s p.head)).2, wft) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) = M'} =
      (((multisetSelectOne (forestProj sched s F)).filter (fun p => (info p.1.2).1 = true)).map
        (fun p => ((info p.1.1).2, wft) ::ₘ p.2.map remap)).count M' := by
    rw [forestProj, multisetSelectOne_map, multisetSelectOne_finset, Multiset.map_map,
      Multiset.filter_map, Multiset.map_map]
    dsimp only [Function.comp_def]
    rw [count_map_filter_finset F.paths (fun p => (info (sched.sig s p.tail)).1 = true)
      (fun p => ((info (sched.sig s p.head)).2, wft) ::ₘ
        (((F.paths.erase p).val.map sigPairS).map remap)) M']
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨p, hp, hadj, heq⟩ =>
          ⟨p, hp, (sched.adj_spec s hs p.tail (F.subset_verts p hp p.tail p.tail_mem)).mpr hadj, heq⟩
        invFun := fun ⟨p, hp, hadj, heq⟩ =>
          ⟨p, hp, (sched.adj_spec s hs p.tail (F.subset_verts p hp p.tail p.tail_mem)).mp hadj, heq⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h3 :
      Fintype.card {p : DirPath adj // p ∈ F.paths ∧ adj w p.head ∧
        (wft, (info (sched.sig s p.tail)).2) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) = M'} =
      (((multisetSelectOne (forestProj sched s F)).filter (fun p => (info p.1.1).1 = true)).map
        (fun p => (wft, (info p.1.2).2) ::ₘ p.2.map remap)).count M' := by
    rw [forestProj, multisetSelectOne_map, multisetSelectOne_finset, Multiset.map_map,
      Multiset.filter_map, Multiset.map_map]
    dsimp only [Function.comp_def]
    rw [count_map_filter_finset F.paths (fun p => (info (sched.sig s p.head)).1 = true)
      (fun p => (wft, (info (sched.sig s p.tail)).2) ::ₘ
        (((F.paths.erase p).val.map sigPairS).map remap)) M']
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨p, hp, hadj, heq⟩ =>
          ⟨p, hp, (sched.adj_spec s hs p.head (F.subset_verts p hp p.head p.head_mem)).mpr
            ((hadj_symm w p.head).mp hadj), heq⟩
        invFun := fun ⟨p, hp, hadj, heq⟩ =>
          ⟨p, hp, (hadj_symm w p.head).mpr
            ((sched.adj_spec s hs p.head (F.subset_verts p hp p.head p.head_mem)).mp hadj), heq⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h4 :
      Fintype.card {pq : DirPath adj × DirPath adj //
        pq.1 ∈ F.paths ∧ pq.2 ∈ F.paths ∧ pq.1 ≠ pq.2 ∧
        adj pq.1.tail w ∧ adj w pq.2.head ∧
        ((info (sched.sig s pq.1.head)).2, (info (sched.sig s pq.2.tail)).2) ::ₘ
          ((((F.paths.erase pq.1).erase pq.2).val.map sigPairS).map remap) = M'} =
      (((multisetSelectTwo (forestProj sched s F)).filter
          (fun p => (info p.1.2).1 = true ∧ (info p.2.1.1).1 = true)).map
        (fun p => ((info p.1.1).2, (info p.2.1.2).2) ::ₘ p.2.2.map remap)).count M' := by
    have hsel2 :
        multisetSelectTwo (forestProj sched s F) =
          F.paths.offDiag.val.map (fun pq =>
            (sigPairS pq.1, sigPairS pq.2,
              ((F.paths.erase pq.1).erase pq.2).val.map sigPairS)) := by
      rw [forestProj, multisetSelectTwo_map, multisetSelectTwo_finset, ← bind_erase_eq_offDiag]
      rw [Multiset.map_bind, Multiset.map_bind]
      congr 1
      funext p
      rw [Multiset.map_map, Multiset.map_map]
      rfl
    rw [hsel2, Multiset.filter_map, Multiset.map_map]
    dsimp only [Function.comp_def]
    rw [count_map_filter_finset F.paths.offDiag
      (fun pq => (info (sched.sig s pq.1.tail)).1 = true ∧ (info (sched.sig s pq.2.head)).1 = true)
      (fun pq => ((info (sched.sig s pq.1.head)).2, (info (sched.sig s pq.2.tail)).2) ::ₘ
        ((((F.paths.erase pq.1).erase pq.2).val.map sigPairS).map remap)) M']
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨pq, hp, hq, hne, hpw, hwq, heq⟩ =>
          ⟨pq, Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩,
            ⟨(sched.adj_spec s hs pq.1.tail (F.subset_verts pq.1 hp pq.1.tail pq.1.tail_mem)).mpr hpw,
             (sched.adj_spec s hs pq.2.head (F.subset_verts pq.2 hq pq.2.head pq.2.head_mem)).mpr
               ((hadj_symm w pq.2.head).mp hwq)⟩,
            heq⟩
        invFun := fun ⟨pq, hmem, ⟨hpw, hwq⟩, heq⟩ =>
          let ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hmem
          ⟨pq, hp, hq, hne,
            (sched.adj_spec s hs pq.1.tail (F.subset_verts pq.1 hp pq.1.tail pq.1.tail_mem)).mp hpw,
            (hadj_symm w pq.2.head).mpr
              ((sched.adj_spec s hs pq.2.head (F.subset_verts pq.2 hq pq.2.head pq.2.head_mem)).mp hwq),
            heq⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, h2, h3, h4]

/-- One step of the compressed multiset distribution DP. -/
noncomputable def stepDist {α : Type*} [DecidableEq α]
    (info : α → Bool × α) (wft : α)
    (dist : Multiset (α × α) →₀ ℕ) : Multiset (α × α) →₀ ℕ :=
  dist.sum fun M c => c • (rawTransitions info wft M).toFinsupp

theorem stepDist_apply {α : Type*} [DecidableEq α]
    (info : α → Bool × α) (wft : α)
    (dist : Multiset (α × α) →₀ ℕ) (M' : Multiset (α × α)) :
    stepDist info wft dist M' =
      ∑ M ∈ dist.support, dist M * (rawTransitions info wft M).count M' := by
  unfold stepDist
  rw [Finsupp.sum_apply]
  apply Finset.sum_congr rfl
  intro M _
  simp [Multiset.toFinsupp_apply]

/-- Unpruned compressed multiset DP from step `0` to `s`. -/
noncomputable def unprunedDP {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) : ℕ → (Multiset (α × α) →₀ ℕ)
  | 0 => Finsupp.single 0 1
  | s + 1 => stepDist (sched.stepInfo s) (sched.newSig s) (unprunedDP sched s)

private theorem sigma_subtype_eq {A : Type*} {B : A → Type*} {P : (a : A) → B a → Prop}
    {q p : (a : A) × B a} (hq : q = p) (h1 : P q.1 q.2) (h2 : P p.1 p.2) :
    (⟨q.1, ⟨q.2, h1⟩⟩ : (a : A) × {b : B a // P a b}) = ⟨p.1, ⟨p.2, h2⟩⟩ := by
  subst hq
  rfl

/-- Fundamental Quotient Counting Theorem: the compressed multiset DP equals exact forest counts. -/
theorem unprunedDP_eq_forestCount {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hadj_symm : ∀ u v, adj u v ↔ adj v u)
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) :
    ∀ s ≤ m, ∀ M : Multiset (α × α), unprunedDP sched s M = forestCount sched s M := by
  intro s hs
  induction s with
  | zero =>
    intro M
    unfold unprunedDP forestCount
    have hproj0 : ∀ F : PrefixForest adj order 0, forestProj sched 0 F = 0 := by
      intro F
      have hF : (LinearForest.cast (prefixSet_zero order) F) = LinearForest.empty adj :=
        LinearForest.eq_empty _
      have hp : F.paths = ∅ := congrArg LinearForest.paths hF
      simp [forestProj, hp]
    have huniv0 : ∀ F : PrefixForest adj order 0,
        F = (LinearForest.cast (prefixSet_zero order)).symm (LinearForest.empty adj) := by
      intro F
      apply (LinearForest.cast (prefixSet_zero order)).injective
      simp [LinearForest.eq_empty]
    by_cases hM : M = 0
    · subst hM
      rw [Finsupp.single_eq_same]
      let huniq : Unique {F : PrefixForest adj order 0 // forestProj sched 0 F = 0} :=
        { default := ⟨(LinearForest.cast (prefixSet_zero order)).symm (LinearForest.empty adj),
            hproj0 _⟩
          uniq := fun ⟨F, _⟩ => Subtype.ext (huniv0 F) }
      exact (@Fintype.card_unique _ huniq _).symm
    · rw [Finsupp.single_eq_of_ne hM]
      symm
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨F, hF⟩ => hM (hF.symm.trans (hproj0 F))⟩
  | succ s ih =>
    have hs_lt : s < m := Nat.lt_of_succ_le hs
    have ih' := ih (Nat.le_of_lt hs_lt)
    intro M'
    unfold unprunedDP
    rw [stepDist_apply]
    have hcard_next :
        forestCount sched (s + 1) M' =
          ∑ F : PrefixForest adj order s,
            (rawTransitions (sched.stepInfo s) (sched.newSig s) (forestProj sched s F)).count M' := by
      unfold forestCount
      let eSig : {F' : PrefixForest adj order (s + 1) // forestProj sched (s + 1) F' = M'} ≃
          (F : PrefixForest adj order s) ×
            {ext : ForestExtension (order ⟨s, hs_lt⟩) F //
              forestProj sched (s + 1) ((prefixStepEquiv order hs_lt).symm ⟨F, ext⟩) = M'} :=
        { toFun := fun ⟨F', hF'⟩ =>
            let p := prefixStepEquiv order hs_lt F'
            ⟨p.1, ⟨p.2, by simpa [p] using hF'⟩⟩
          invFun := fun ⟨F, ext, hext⟩ =>
            ⟨(prefixStepEquiv order hs_lt).symm ⟨F, ext⟩, hext⟩
          left_inv := fun ⟨F', _⟩ => Subtype.ext (Equiv.symm_apply_apply _ F')
          right_inv := fun ⟨F, ext, hext⟩ => by
            dsimp only
            exact sigma_subtype_eq
              (P := fun F ext => forestProj sched (s + 1) ((prefixStepEquiv order hs_lt).symm ⟨F, ext⟩) = M')
              (Equiv.apply_symm_apply (prefixStepEquiv order hs_lt) ⟨F, ext⟩) _ hext }
      rw [Fintype.card_congr eSig, Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro F _
      exact fiber_card_eq_rawTransitions_count hadj_symm sched hs_lt F M'
    rw [hcard_next]
    let img : Finset (Multiset (α × α)) := Finset.univ.image (forestProj sched s)
    have hfib :
        (∑ F : PrefixForest adj order s,
          (rawTransitions (sched.stepInfo s) (sched.newSig s) (forestProj sched s F)).count M') =
        ∑ M ∈ img, forestCount sched s M *
          (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := forestProj sched s)
        (fun F _ => Finset.mem_image_of_mem _ (Finset.mem_univ F))]
      apply Finset.sum_congr rfl
      intro M _
      have hcongr :
          ∑ F ∈ Finset.univ.filter (fun F => forestProj sched s F = M),
            (rawTransitions (sched.stepInfo s) (sched.newSig s) (forestProj sched s F)).count M' =
          ∑ _F ∈ Finset.univ.filter (fun F => forestProj sched s F = M),
            (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' := by
        apply Finset.sum_congr rfl
        intro F hF
        rw [(Finset.mem_filter.mp hF).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul]
      congr 1
      unfold forestCount
      rw [Fintype.card_subtype]
    rw [hfib]
    have hsupp_sub : (unprunedDP sched s).support ⊆ img := by
      intro M hM
      have hne : unprunedDP sched s M ≠ 0 := Finsupp.mem_support_iff.mp hM
      rw [ih' M] at hne
      unfold forestCount at hne
      have hpos : 0 < Fintype.card {F : PrefixForest adj order s // forestProj sched s F = M} :=
        Nat.pos_of_ne_zero hne
      rcases Fintype.card_pos_iff.mp hpos with ⟨⟨F, hF⟩⟩
      exact Finset.mem_image.mpr ⟨F, Finset.mem_univ F, hF⟩
    have hsum_eq :
        ∑ M ∈ img, forestCount sched s M *
          (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' =
        ∑ M ∈ img, unprunedDP sched s M *
          (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' := by
      apply Finset.sum_congr rfl
      intro M _
      rw [ih' M]
    rw [hsum_eq]
    apply Finset.sum_subset hsupp_sub
    intro M _ hnot
    have h0 : unprunedDP sched s M = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [h0, zero_mul]

end SignatureQuotient

/-! ## Section 5: Exact Dead-State Pruning Soundness -/

section DeadStatePruning

/-- Every signature occurring in `M` comes from a vertex in `prefixSet order s`. -/
def AllSigsInImage {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (s : ℕ) (M : Multiset (α × α)) : Prop :=
  ∀ p ∈ M, (∃ u ∈ prefixSet order s, sched.sig s u = p.1) ∧
    (∃ v ∈ prefixSet order s, sched.sig s v = p.2)

theorem allSigsInImage_zero {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} (sched : SigSchedule adj order α) :
    AllSigsInImage sched 0 0 := by
  intro p hp
  exact False.elim (Multiset.notMem_zero p hp)

theorem allSigsInImage_forestProj {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (s : ℕ) (F : PrefixForest adj order s) :
    AllSigsInImage sched s (forestProj sched s F) := by
  intro pair hpair
  unfold forestProj at hpair
  rw [Multiset.mem_map] at hpair
  rcases hpair with ⟨p, hp, rfl⟩
  exact ⟨⟨p.head, F.subset_verts p hp p.head p.head_mem, rfl⟩,
    ⟨p.tail, F.subset_verts p hp p.tail p.tail_mem, rfl⟩⟩

theorem allSigsInImage_of_unprunedDP_ne_zero {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hadj_symm : ∀ u v, adj u v ↔ adj v u)
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s ≤ m) {M : Multiset (α × α)}
    (hne : unprunedDP sched s M ≠ 0) :
    AllSigsInImage sched s M := by
  rw [unprunedDP_eq_forestCount hadj_symm sched s hs M] at hne
  unfold forestCount at hne
  rcases Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne) with ⟨⟨F, hF⟩⟩
  rw [← hF]
  exact allSigsInImage_forestProj sched s F

private theorem sig_step_in_image {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m) {a : α}
    (ha : ∃ u ∈ prefixSet order s, sched.sig s u = a) :
    ∃ u ∈ prefixSet order (s + 1), sched.sig (s + 1) u = (sched.stepInfo s a).2 := by
  rcases ha with ⟨u, hu, rfl⟩
  refine ⟨u, ?_, (sched.next_spec s hs u hu).symm⟩
  rw [prefixSet_succ order hs]
  exact Finset.mem_insert_of_mem hu

private theorem newSig_in_image {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m) :
    ∃ u ∈ prefixSet order (s + 1), sched.sig (s + 1) u = sched.newSig s := by
  refine ⟨order ⟨s, hs⟩, ?_, sched.new_spec s hs⟩
  rw [prefixSet_succ order hs]
  exact Finset.mem_insert_self _ _

theorem allSigsInImage_step {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m)
    {M M' : Multiset (α × α)} (himg : AllSigsInImage sched s M)
    (hstep : M' ∈ rawTransitions (sched.stepInfo s) (sched.newSig s) M) :
    AllSigsInImage sched (s + 1) M' := by
  have hremap : ∀ R : Multiset (α × α), (∀ p ∈ R, p ∈ M) →
      ∀ pair ∈ R.map (fun p => ((sched.stepInfo s p.1).2, (sched.stepInfo s p.2).2)),
        (∃ u ∈ prefixSet order (s + 1), sched.sig (s + 1) u = pair.1) ∧
        (∃ v ∈ prefixSet order (s + 1), sched.sig (s + 1) v = pair.2) := by
    intro R hR pair hpair
    rw [Multiset.mem_map] at hpair
    rcases hpair with ⟨p, hpR, rfl⟩
    have hp := himg p (hR p hpR)
    exact ⟨sig_step_in_image sched hs hp.1, sig_step_in_image sched hs hp.2⟩
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, _, rfl⟩ | ⟨p, R, hpR, _, rfl⟩ | ⟨p, q, R, hpqR, _, _, rfl⟩
  · intro pair hpair
    rcases Multiset.mem_cons.mp hpair with rfl | hrest
    · exact ⟨newSig_in_image sched hs, newSig_in_image sched hs⟩
    · exact hremap M (fun _ h => h) pair hrest
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p R
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx
    intro pair hpair
    rcases Multiset.mem_cons.mp hpair with rfl | hrest
    · exact ⟨sig_step_in_image sched hs (himg p hpM).1, newSig_in_image sched hs⟩
    · exact hremap R hRM pair hrest
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p R
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx
    intro pair hpair
    rcases Multiset.mem_cons.mp hpair with rfl | hrest
    · exact ⟨newSig_in_image sched hs, sig_step_in_image sched hs (himg p hpM).2⟩
    · exact hremap R hRM pair hrest
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p (q ::ₘ R)
    have hqM : q ∈ M := hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self q R)
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx =>
      hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)
    intro pair hpair
    rcases Multiset.mem_cons.mp hpair with rfl | hrest
    · exact ⟨sig_step_in_image sched hs (himg p hpM).1, sig_step_in_image sched hs (himg q hqM).2⟩
    · exact hremap R hRM pair hrest

/-- Reachability of a valid terminal multiset at step `m` via raw transitions. -/
inductive CanReach {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) :
    ℕ → Multiset (α × α) → Prop where
  | done (M : Multiset (α × α)) : termValid M → CanReach sched termValid m M
  | step (s : ℕ) (hs : s < m) (M M' : Multiset (α × α)) :
      M' ∈ rawTransitions (sched.stepInfo s) (sched.newSig s) M →
      CanReach sched termValid (s + 1) M' →
      CanReach sched termValid s M

/-- Restrict a finitely supported distribution by a boolean predicate. -/
noncomputable def filterDist {α : Type*} [DecidableEq α]
    (keep : Multiset (α × α) → Bool) (d : Multiset (α × α) →₀ ℕ) :
    Multiset (α × α) →₀ ℕ :=
  d.filter (fun M => keep M = true)

theorem filterDist_apply {α : Type*} [DecidableEq α]
    (keep : Multiset (α × α) → Bool) (d : Multiset (α × α) →₀ ℕ) (M : Multiset (α × α)) :
    filterDist keep d M = if keep M = true then d M else 0 := by
  unfold filterDist
  exact Finsupp.filter_apply (fun M => keep M = true) d M

/-- Pruned compressed multiset DP applying `keep s` after each step `s`. -/
noncomputable def prunedDP {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (keep : ℕ → Multiset (α × α) → Bool) :
    ℕ → (Multiset (α × α) →₀ ℕ)
  | 0 => filterDist (keep 0) (Finsupp.single 0 1)
  | s + 1 => filterDist (keep (s + 1))
      (stepDist (sched.stepInfo s) (sched.newSig s) (prunedDP sched keep s))

theorem stepDist_mono {α : Type*} [DecidableEq α]
    (info : α → Bool × α) (wft : α)
    {d₁ d₂ : Multiset (α × α) →₀ ℕ} (hle : ∀ M, d₁ M ≤ d₂ M) (M' : Multiset (α × α)) :
    stepDist info wft d₁ M' ≤ stepDist info wft d₂ M' := by
  rw [stepDist_apply, stepDist_apply]
  have hsub : d₁.support ⊆ d₂.support := by
    intro M hM
    rw [Finsupp.mem_support_iff] at hM ⊢
    intro h0
    have := hle M
    omega
  calc
    ∑ M ∈ d₁.support, d₁ M * (rawTransitions info wft M).count M'
      ≤ ∑ M ∈ d₁.support, d₂ M * (rawTransitions info wft M).count M' :=
        Finset.sum_le_sum (fun M _ => Nat.mul_le_mul_right _ (hle M))
    _ ≤ ∑ M ∈ d₂.support, d₂ M * (rawTransitions info wft M).count M' :=
        Finset.sum_le_sum_of_subset hsub

theorem prunedDP_le_unprunedDP {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (keep : ℕ → Multiset (α × α) → Bool) :
    ∀ s M, prunedDP sched keep s M ≤ unprunedDP sched s M := by
  intro s
  induction s with
  | zero =>
    intro M
    unfold prunedDP unprunedDP
    rw [filterDist_apply]
    split_ifs <;> omega
  | succ s ih =>
    intro M'
    unfold prunedDP unprunedDP
    rw [filterDist_apply]
    split_ifs
    · exact stepDist_mono (sched.stepInfo s) (sched.newSig s) ih M'
    · exact Nat.zero_le _

/-- Soundness of dead-state pruning: any predicate preserving all states with a valid completion
    preserves exact counts on all completable states. -/
theorem prunedDP_eq_unprunedDP_of_canReach {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hadj_symm : ∀ u v, adj u v ↔ adj v u)
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (keep : ℕ → Multiset (α × α) → Bool)
    (hkeep : ∀ s ≤ m, ∀ M, AllSigsInImage sched s M →
      CanReach sched termValid s M → keep s M = true) :
    ∀ s ≤ m, ∀ M, AllSigsInImage sched s M → CanReach sched termValid s M →
      prunedDP sched keep s M = unprunedDP sched s M := by
  intro s hs
  induction s with
  | zero =>
    intro M himg hreach
    unfold prunedDP unprunedDP
    rw [filterDist_apply]
    simp [hkeep 0 hs M himg hreach]
  | succ s ih =>
    have hs_lt : s < m := Nat.lt_of_succ_le hs
    have ih' := ih (Nat.le_of_lt hs_lt)
    intro M' himg' hreach'
    unfold prunedDP unprunedDP
    rw [filterDist_apply]
    simp only [hkeep (s + 1) hs M' himg' hreach', ↓reduceIte]
    rw [stepDist_apply, stepDist_apply]
    have hsub : (prunedDP sched keep s).support ⊆ (unprunedDP sched s).support := by
      intro M hM
      rw [Finsupp.mem_support_iff] at hM ⊢
      intro h0
      have := prunedDP_le_unprunedDP sched keep s M
      omega
    have hterm_eq : ∀ M ∈ (unprunedDP sched s).support,
        prunedDP sched keep s M *
          (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' =
        unprunedDP sched s M *
          (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' := by
      intro M hM
      by_cases hcnt : (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' = 0
      · simp [hcnt]
      · have hmem : M' ∈ rawTransitions (sched.stepInfo s) (sched.newSig s) M :=
          Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
        have himgM : AllSigsInImage sched s M :=
          allSigsInImage_of_unprunedDP_ne_zero hadj_symm sched (Nat.le_of_lt hs_lt)
            (Finsupp.mem_support_iff.mp hM)
        have hreachM : CanReach sched termValid s M :=
          CanReach.step s hs_lt M M' hmem hreach'
        rw [ih' M himgM hreachM]
    calc
      ∑ M ∈ (prunedDP sched keep s).support,
          prunedDP sched keep s M *
            (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M'
        = ∑ M ∈ (unprunedDP sched s).support,
          prunedDP sched keep s M *
            (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' := by
            apply Finset.sum_subset hsub
            intro M _ hnot
            rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
      _ = ∑ M ∈ (unprunedDP sched s).support,
          unprunedDP sched s M *
            (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' :=
          Finset.sum_congr rfl hterm_eq

/-- At the final step `m`, the pruned DP equals the exact forest count on every valid terminal `M`. -/
theorem prunedDP_terminal_eq_forestCount {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hadj_symm : ∀ u v, adj u v ↔ adj v u)
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (keep : ℕ → Multiset (α × α) → Bool)
    (hkeep : ∀ s ≤ m, ∀ M, AllSigsInImage sched s M →
      CanReach sched termValid s M → keep s M = true)
    (M : Multiset (α × α)) (hM : termValid M) :
    prunedDP sched keep m M = forestCount sched m M := by
  rw [← unprunedDP_eq_forestCount hadj_symm sched m le_rfl M]
  by_cases h0 : unprunedDP sched m M = 0
  · have hle := prunedDP_le_unprunedDP sched keep m M
    omega
  · exact prunedDP_eq_unprunedDP_of_canReach hadj_symm sched termValid keep hkeep
      m le_rfl M (allSigsInImage_of_unprunedDP_ne_zero hadj_symm sched le_rfl h0)
      (CanReach.done M hM)

/-! ### Exact Dead-State Pruning Invariants -/

def countPredHead {α : Type*} (P : α → Prop) [DecidablePred P]
    (M : Multiset (α × α)) : ℕ :=
  (M.filter (fun p => P p.1)).card

def countPredTail {α : Type*} (P : α → Prop) [DecidablePred P]
    (M : Multiset (α × α)) : ℕ :=
  (M.filter (fun p => P p.2)).card

def countHead {α : Type*} [DecidableEq α] (dead : α) (M : Multiset (α × α)) : ℕ :=
  countPredHead (fun a => a = dead) M

def countTail {α : Type*} [DecidableEq α] (dead : α) (M : Multiset (α × α)) : ℕ :=
  countPredTail (fun a => a = dead) M

def IsValidTerminal {α : Type*} [DecidableEq α] (dead : α) (M : Multiset (α × α)) : Prop :=
  countHead dead M ≤ 1 ∧ countTail dead M ≤ 1 ∧ ((dead, dead) ∈ M → M.card = 1)

instance instDecidablePredIsValidTerminal {α : Type*} [DecidableEq α] (dead : α) :
    DecidablePred (IsValidTerminal dead) := fun M => by
  unfold IsValidTerminal
  infer_instance

/-- Number of remaining steps `t ∈ [s, m)` satisfying a boolean step flag. -/
def remFlagCount (flag : ℕ → Bool) (m s : ℕ) : ℕ :=
  ((Finset.Ico s m).filter (fun t => flag t = true)).card

/-- Kernel-reducible structural computation of `remFlagCount`. -/
def remFlagCountAux (flag : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, k + 1 => (if flag s then 1 else 0) + remFlagCountAux flag (s + 1) k

def remFlagCountNat (flag : ℕ → Bool) (m s : ℕ) : ℕ :=
  remFlagCountAux flag s (m - s)

theorem remFlagCount_full (flag : ℕ → Bool) (m : ℕ) :
    remFlagCount flag m m = 0 := by
  simp [remFlagCount]

theorem remFlagCount_step (flag : ℕ → Bool) {m s : ℕ} (hs : s < m) :
    remFlagCount flag m s = remFlagCount flag m (s + 1) + (if flag s = true then 1 else 0) := by
  unfold remFlagCount
  have hico : Finset.Ico s m = insert s (Finset.Ico (s + 1) m) := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : s ∉ Finset.Ico (s + 1) m := by simp
  rw [hico, Finset.filter_insert]
  split_ifs with hflag
  · rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
  · omega

theorem remFlagCountNat_eq (flag : ℕ → Bool) (m s : ℕ) :
    remFlagCountNat flag m s = remFlagCount flag m s := by
  suffices h : ∀ k s, s + k = m → remFlagCountAux flag s k = remFlagCount flag m s by
    by_cases hle : s ≤ m
    · exact h (m - s) s (by omega)
    · have hsub : m - s = 0 := by omega
      unfold remFlagCountNat remFlagCount
      rw [hsub, remFlagCountAux]
      have hemp : Finset.Ico s m = ∅ := Finset.Ico_eq_empty (by omega)
      simp [hemp]
  intro k
  induction k with
  | zero =>
    intro s hs
    subst hs
    simp [remFlagCountAux, remFlagCount_full]
  | succ k ih =>
    intro s hs
    have hlt : s < m := by omega
    rw [remFlagCountAux, remFlagCount_step flag hlt, ih (s + 1) (by omega), Nat.add_comm]

private theorem countPredHead_cons {α : Type*} (P : α → Prop) [DecidablePred P]
    (p : α × α) (R : Multiset (α × α)) :
    countPredHead P (p ::ₘ R) = (if P p.1 then 1 else 0) + countPredHead P R := by
  unfold countPredHead
  rw [Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private theorem countPredTail_cons {α : Type*} (P : α → Prop) [DecidablePred P]
    (p : α × α) (R : Multiset (α × α)) :
    countPredTail P (p ::ₘ R) = (if P p.2 then 1 else 0) + countPredTail P R := by
  unfold countPredTail
  rw [Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private theorem card_filter_le_of_imp {β : Type*} {P Q : β → Prop}
    [DecidablePred P] [DecidablePred Q] {R : Multiset β} (himp : ∀ x ∈ R, P x → Q x) :
    (R.filter P).card ≤ (R.filter Q).card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hsub : ∀ x ∈ s, P x → Q x := fun x hx => himp x (Multiset.mem_cons_of_mem hx)
    have ha := himp a (Multiset.mem_cons_self a s)
    have ih' := ih hsub
    rw [Multiset.filter_cons, Multiset.filter_cons]
    split_ifs with h1 h2 h2
    · simp; omega
    · exact False.elim (h2 (ha h1))
    · simp; omega
    · simp [ih']

private theorem countPredHead_le_map_remap {α : Type*} {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] {info : α → Bool × α} {R : Multiset (α × α)}
    (hpres : ∀ p ∈ R, P p.1 → Q (info p.1).2) :
    countPredHead P R ≤ countPredHead Q (R.map (fun p => ((info p.1).2, (info p.2).2))) := by
  unfold countPredHead
  rw [Multiset.filter_map, Multiset.card_map]
  exact card_filter_le_of_imp hpres

private theorem countPredTail_le_map_remap {α : Type*} {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] {info : α → Bool × α} {R : Multiset (α × α)}
    (hpres : ∀ p ∈ R, P p.2 → Q (info p.2).2) :
    countPredTail P R ≤ countPredTail Q (R.map (fun p => ((info p.1).2, (info p.2).2))) := by
  unfold countPredTail
  rw [Multiset.filter_map, Multiset.card_map]
  exact card_filter_le_of_imp hpres

/-- One-step deadline bound on `countPredHead` and `countPredTail`. -/
theorem countPred_step_le {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m)
    (P : ℕ → α → Prop) [∀ t, DecidablePred (P t)] (canConsume : ℕ → Bool)
    (hpres : ∀ u ∈ prefixSet order s, P s (sched.sig s u) → P (s + 1) (sched.sig (s + 1) u))
    (hcons : ∀ u ∈ prefixSet order s, P s (sched.sig s u) → adj u (order ⟨s, hs⟩) →
      canConsume s = true)
    {M M' : Multiset (α × α)} (himg : AllSigsInImage sched s M)
    (hstep : M' ∈ rawTransitions (sched.stepInfo s) (sched.newSig s) M) :
    countPredHead (P s) M ≤ countPredHead (P (s + 1)) M' + (if canConsume s = true then 1 else 0) ∧
    countPredTail (P s) M ≤ countPredTail (P (s + 1)) M' + (if canConsume s = true then 1 else 0) := by
  have hpres_a : ∀ a, (∃ u ∈ prefixSet order s, sched.sig s u = a) →
      P s a → P (s + 1) (sched.stepInfo s a).2 := by
    rintro a ⟨u, hu, rfl⟩ hPa
    rw [sched.next_spec s hs u hu]
    exact hpres u hu hPa
  have hcons_a : ∀ a, (∃ u ∈ prefixSet order s, sched.sig s u = a) →
      P s a → (sched.stepInfo s a).1 = true → canConsume s = true := by
    rintro a ⟨u, hu, rfl⟩ hPa hadj
    exact hcons u hu hPa ((sched.adj_spec s hs u hu).mp hadj)
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, hadj, rfl⟩ | ⟨p, R, hpR, hadj, rfl⟩ |
      ⟨p, q, R, hpqR, hadj1, hadj2, rfl⟩
  · have hH := countPredHead_le_map_remap (info := sched.stepInfo s) (R := M)
      (fun p hp => hpres_a p.1 (himg p hp).1)
    have hT := countPredTail_le_map_remap (info := sched.stepInfo s) (R := M)
      (fun p hp => hpres_a p.2 (himg p hp).2)
    rw [countPredHead_cons, countPredTail_cons]
    constructor <;> omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p R
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx
    have hH := countPredHead_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.1 (himg x (hRM x hx)).1)
    have hT := countPredTail_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.2 (himg x (hRM x hx)).2)
    have hpH : P s p.1 → P (s + 1) (sched.stepInfo s p.1).2 := hpres_a p.1 (himg p hpM).1
    have hpT : P s p.2 → canConsume s = true := fun h => hcons_a p.2 (himg p hpM).2 h hadj
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1
      · have h1' := hpH h1
        simp only [h1, h1', ↓reduceIte]
        omega
      · simp only [h1, ↓reduceIte]
        split_ifs <;> omega
    · by_cases h2 : P s p.2
      · have hc := hpT h2
        simp only [h2, hc, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h2, ↓reduceIte]
        split_ifs <;> omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p R
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx
    have hH := countPredHead_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.1 (himg x (hRM x hx)).1)
    have hT := countPredTail_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.2 (himg x (hRM x hx)).2)
    have hpH : P s p.1 → canConsume s = true := fun h => hcons_a p.1 (himg p hpM).1 h hadj
    have hpT : P s p.2 → P (s + 1) (sched.stepInfo s p.2).2 := hpres_a p.2 (himg p hpM).2
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1
      · have hc := hpH h1
        simp only [h1, hc, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h1, ↓reduceIte]
        split_ifs <;> omega
    · by_cases h2 : P s p.2
      · have h2' := hpT h2
        simp only [h2, h2', ↓reduceIte]
        omega
      · simp only [h2, ↓reduceIte]
        split_ifs <;> omega
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p (q ::ₘ R)
    have hqM : q ∈ M := hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self q R)
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx =>
      hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)
    have hH := countPredHead_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.1 (himg x (hRM x hx)).1)
    have hT := countPredTail_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.2 (himg x (hRM x hx)).2)
    have hpH : P s p.1 → P (s + 1) (sched.stepInfo s p.1).2 := hpres_a p.1 (himg p hpM).1
    have hqH : P s q.1 → canConsume s = true := fun h => hcons_a q.1 (himg q hqM).1 h hadj2
    have hpT : P s p.2 → canConsume s = true := fun h => hcons_a p.2 (himg p hpM).2 h hadj1
    have hqT : P s q.2 → P (s + 1) (sched.stepInfo s q.2).2 := hpres_a q.2 (himg q hqM).2
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredHead_cons,
      countPredTail_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1 <;> by_cases h2 : P s q.1
      · have hc := hqH h2
        have h1' := hpH h1
        simp only [h1, h2, h1', hc, ↓reduceIte]
        omega
      · have h1' := hpH h1
        simp only [h1, h2, h1', ↓reduceIte]
        omega
      · have hc := hqH h2
        simp only [h1, h2, hc, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> omega
    · by_cases h1 : P s p.2 <;> by_cases h2 : P s q.2
      · have hc := hpT h1
        have h2' := hqT h2
        simp only [h1, h2, h2', hc, ↓reduceIte]
        omega
      · have hc := hpT h1
        simp only [h1, h2, hc, ↓reduceIte]
        split_ifs <;> omega
      · have h2' := hqT h2
        simp only [h1, h2, h2', ↓reduceIte]
        omega
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> omega

/-- General deadline bound (covers BOTH `gs ≤ 1, ge ≤ 1` AND the `H_0` `#C_act` deadline bound). -/
theorem canReach_deadline_bound {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (P : ℕ → α → Prop) [∀ t, DecidablePred (P t)] (canConsume : ℕ → Bool) (B : ℕ)
    (hpres : ∀ s < m, ∀ u ∈ prefixSet order s,
      P s (sched.sig s u) → P (s + 1) (sched.sig (s + 1) u))
    (hcons : ∀ s (hs : s < m), ∀ u ∈ prefixSet order s,
      P s (sched.sig s u) → adj u (order ⟨s, hs⟩) → canConsume s = true)
    (hterm : ∀ M, AllSigsInImage sched m M → termValid M →
      countPredHead (P m) M ≤ B ∧ countPredTail (P m) M ≤ B)
    {s : ℕ} {M : Multiset (α × α)}
    (himg : AllSigsInImage sched s M) (hreach : CanReach sched termValid s M) :
    countPredHead (P s) M ≤ B + remFlagCount canConsume m s ∧
    countPredTail (P s) M ≤ B + remFlagCount canConsume m s := by
  induction hreach with
  | done M hval =>
    rw [remFlagCount_full, Nat.add_zero]
    exact hterm M himg hval
  | step s hs M M' hstep _ ih =>
    have himg' := allSigsInImage_step sched hs himg hstep
    have hih := ih himg'
    have h1 := countPred_step_le sched hs P canConsume (hpres s hs) (hcons s hs) himg hstep
    rw [remFlagCount_step canConsume hs]
    constructor <;> omega

/-- Pruning Rule: at most 1 dead head and at most 1 dead tail (`gs ≤ 1 ∧ ge ≤ 1`). -/
theorem canReach_dead_head_tail_le_one {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) (dead : α)
    (hdead : ∀ s < m, sched.stepInfo s dead = (false, dead))
    (hterm : ∀ M, termValid M → countHead dead M ≤ 1 ∧ countTail dead M ≤ 1)
    {s : ℕ} {M : Multiset (α × α)}
    (himg : AllSigsInImage sched s M) (hreach : CanReach sched termValid s M) :
    countHead dead M ≤ 1 ∧ countTail dead M ≤ 1 := by
  have h := canReach_deadline_bound sched termValid (fun _ a => a = dead) (fun _ => false) 1
    (fun s hs u hu heq => by
      have h1 := sched.next_spec s hs u hu
      rw [heq, hdead s hs] at h1
      exact h1.symm)
    (fun s hs u hu heq hadj => by
      have h1 := (sched.adj_spec s hs u hu).mpr hadj
      rw [heq, hdead s hs] at h1
      exact False.elim (Bool.false_ne_true h1))
    (fun M _ hval => hterm M hval)
    himg hreach
  have hzero : remFlagCount (fun _ => false) m s = 0 := by
    simp [remFlagCount]
  simpa [countHead, countTail, hzero] using h

/-- One-step persistence of `(dead, dead)` with `card ≥ 2`. -/
theorem dead_pair_step_persists {α : Type*} {info : α → Bool × α} {wft dead : α}
    (hdead : info dead = (false, dead))
    {M M' : Multiset (α × α)} (hmem : (dead, dead) ∈ M)
    (hstep : M' ∈ rawTransitions info wft M) :
    (dead, dead) ∈ M' ∧ 2 ≤ M'.card := by
  have hremap_dead : ((info dead).2, (info dead).2) = (dead, dead) := by simp [hdead]
  have hdead_false : (info dead).1 = false := by simp [hdead]
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, hadj, rfl⟩ | ⟨p, R, hpR, hadj, rfl⟩ |
      ⟨p, q, R, hpqR, hadj1, hadj2, rfl⟩
  · have hpos : 1 ≤ M.card := Multiset.card_pos_iff_exists_mem.mpr ⟨(dead, dead), hmem⟩
    refine ⟨Multiset.mem_cons_of_mem ?_, ?_⟩
    · exact Multiset.mem_map.mpr ⟨(dead, dead), hmem, hremap_dead⟩
    · simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpne : p ≠ (dead, dead) := by
      intro heq; rw [heq, hdead_false] at hadj; exact Bool.false_ne_true hadj
    have hmemR : (dead, dead) ∈ R := by
      rw [← hEq, Multiset.mem_cons] at hmem
      exact hmem.resolve_left (Ne.symm hpne)
    have hpos : 1 ≤ R.card := Multiset.card_pos_iff_exists_mem.mpr ⟨(dead, dead), hmemR⟩
    refine ⟨Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨(dead, dead), hmemR, hremap_dead⟩), ?_⟩
    simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpne : p ≠ (dead, dead) := by
      intro heq; rw [heq, hdead_false] at hadj; exact Bool.false_ne_true hadj
    have hmemR : (dead, dead) ∈ R := by
      rw [← hEq, Multiset.mem_cons] at hmem
      exact hmem.resolve_left (Ne.symm hpne)
    have hpos : 1 ≤ R.card := Multiset.card_pos_iff_exists_mem.mpr ⟨(dead, dead), hmemR⟩
    refine ⟨Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨(dead, dead), hmemR, hremap_dead⟩), ?_⟩
    simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have hpne : p ≠ (dead, dead) := by
      intro heq; rw [heq, hdead_false] at hadj1; exact Bool.false_ne_true hadj1
    have hqne : q ≠ (dead, dead) := by
      intro heq; rw [heq, hdead_false] at hadj2; exact Bool.false_ne_true hadj2
    have hmemR : (dead, dead) ∈ R := by
      rw [← hEq, Multiset.mem_cons, Multiset.mem_cons] at hmem
      rcases hmem with heq | heq | hR
      · exact False.elim (hpne heq.symm)
      · exact False.elim (hqne heq.symm)
      · exact hR
    have hpos : 1 ≤ R.card := Multiset.card_pos_iff_exists_mem.mpr ⟨(dead, dead), hmemR⟩
    refine ⟨Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨(dead, dead), hmemR, hremap_dead⟩), ?_⟩
    simp only [Multiset.card_cons, Multiset.card_map]; omega

private theorem canReach_not_dead_pair_ge_two {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) (dead : α)
    (hdead : ∀ s < m, sched.stepInfo s dead = (false, dead))
    (hterm : ∀ M, termValid M → (dead, dead) ∈ M → M.card = 1)
    {s : ℕ} {M : Multiset (α × α)}
    (hreach : CanReach sched termValid s M) :
    (dead, dead) ∈ M → 2 ≤ M.card → False := by
  induction hreach with
  | done M hval =>
    intro hmem hge
    have h1 := hterm M hval hmem
    omega
  | step s hs M M' hstep _ ih =>
    intro hmem _
    have hnext := dead_pair_step_persists (hdead s hs) hmem hstep
    exact ih hnext.1 hnext.2

/-- Pruning Rule: a `(dead, dead)` component can NEVER occur before `s = m` (and only with `card = 1` at `s = m`). -/
theorem canReach_dead_pair_only_final {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) (dead : α)
    (hdead : ∀ s < m, sched.stepInfo s dead = (false, dead))
    (hterm : ∀ M, termValid M → (dead, dead) ∈ M → M.card = 1)
    {s : ℕ} {M : Multiset (α × α)}
    (hreach : CanReach sched termValid s M) (hmem : (dead, dead) ∈ M) :
    s = m ∧ M.card = 1 := by
  cases hreach with
  | done _ hval => exact ⟨rfl, hterm M hval hmem⟩
  | step s hs M M' hstep hreach' =>
    have hnext := dead_pair_step_persists (hdead s hs) hmem hstep
    exact False.elim (canReach_not_dead_pair_ge_two sched termValid dead hdead hterm hreach'
      hnext.1 hnext.2)

/-- Pruning Rule (stronger): if valid terminal states forbid `(dead, dead)` completely,
    no completable state at any `s ≤ m` can contain `(dead, dead)`. -/
theorem canReach_no_dead_pair {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) (dead : α)
    (hdead : ∀ s < m, sched.stepInfo s dead = (false, dead))
    (hterm : ∀ M, termValid M → (dead, dead) ∉ M)
    {s : ℕ} {M : Multiset (α × α)}
    (hreach : CanReach sched termValid s M) :
    (dead, dead) ∉ M := by
  induction hreach with
  | done M hval => exact hterm M hval
  | step s hs M M' hstep _ ih =>
    intro hmem
    exact ih (dead_pair_step_persists (hdead s hs) hmem hstep).1

/-- One-step component count change: drops by at most 1; increases by 1 when no earlier neighbors exist. -/
theorem rawTransitions_card_step {α : Type*} {info : α → Bool × α} {wft : α}
    {M M' : Multiset (α × α)} (hstep : M' ∈ rawTransitions info wft M) :
    M.card ≤ M'.card + 1 := by
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, _, rfl⟩ | ⟨p, R, hpR, _, rfl⟩ |
      ⟨p, q, R, hpqR, _, _, rfl⟩
  · simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectOne_mem_spec hpR
    rw [← hEq]; simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectOne_mem_spec hpR
    rw [← hEq]; simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectTwo_mem_spec hpqR
    rw [← hEq]; simp only [Multiset.card_cons, Multiset.card_map]; omega

theorem rawTransitions_card_forced_add {α : Type*} {info : α → Bool × α} {wft : α}
    {M M' : Multiset (α × α)}
    (hno : ∀ p ∈ M, (info p.1).1 = false ∧ (info p.2).1 = false)
    (hstep : M' ∈ rawTransitions info wft M) :
    M'.card = M.card + 1 := by
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, hadj, rfl⟩ | ⟨p, R, hpR, hadj, rfl⟩ |
      ⟨p, q, R, hpqR, hadj1, _, rfl⟩
  · simp only [Multiset.card_cons, Multiset.card_map]
  · have hEq := multisetSelectOne_mem_spec hpR
    have h0 := (hno p (hEq ▸ Multiset.mem_cons_self p R)).2
    rw [h0] at hadj; exact False.elim (Bool.false_ne_true hadj)
  · have hEq := multisetSelectOne_mem_spec hpR
    have h0 := (hno p (hEq ▸ Multiset.mem_cons_self p R)).1
    rw [h0] at hadj; exact False.elim (Bool.false_ne_true hadj)
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have h0 := (hno p (hEq ▸ Multiset.mem_cons_self p (q ::ₘ R))).2
    rw [h0] at hadj1; exact False.elim (Bool.false_ne_true hadj1)

/-- Pruning Rule: forced-isolated component count bound (`M.card + 2 * fut_must_add ≤ maxTerm + (m - s)`). -/
theorem canReach_card_bound {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (noEarlierNbr : ℕ → Bool) (maxTermComps : ℕ)
    (hno : ∀ s (hs : s < m), noEarlierNbr s = true →
      ∀ u ∈ prefixSet order s, ¬ adj u (order ⟨s, hs⟩))
    (hterm : ∀ M, termValid M → M.card ≤ maxTermComps)
    {s : ℕ} {M : Multiset (α × α)}
    (himg : AllSigsInImage sched s M) (hreach : CanReach sched termValid s M) :
    M.card + 2 * remFlagCount noEarlierNbr m s ≤ maxTermComps + (m - s) := by
  induction hreach with
  | done M hval =>
    rw [remFlagCount_full, Nat.sub_self]
    have := hterm M hval
    omega
  | step s hs M M' hstep _ ih =>
    have himg' := allSigsInImage_step sched hs himg hstep
    have hih := ih himg'
    rw [remFlagCount_step noEarlierNbr hs]
    by_cases hflag : noEarlierNbr s = true
    · have hnoM : ∀ p ∈ M,
          (sched.stepInfo s p.1).1 = false ∧ (sched.stepInfo s p.2).1 = false := by
        intro p hp
        rcases himg p hp with ⟨⟨u, hu, huEq⟩, ⟨v, hv, hvEq⟩⟩
        constructor
        · rw [← huEq]
          cases hb : (sched.stepInfo s (sched.sig s u)).1 with
          | false => rfl
          | true => exact False.elim (hno s hs hflag u hu ((sched.adj_spec s hs u hu).mp hb))
        · rw [← hvEq]
          cases hb : (sched.stepInfo s (sched.sig s v)).1 with
          | false => rfl
          | true => exact False.elim (hno s hs hflag v hv ((sched.adj_spec s hs v hv).mp hb))
      have hcard := rawTransitions_card_forced_add hnoM hstep
      simp only [hflag, ↓reduceIte]
      omega
    · have hcard := rawTransitions_card_step hstep
      simp [hflag]
      omega

end DeadStatePruning

/-! ## Section 6: Computable Sorted-List Executable DP and Soundness Bridge -/

section ComputableListDP
/-- Interpret an association list of `(stateList, weight)` pairs as a function on multisets. -/
def evalDist {α : Type*} [DecidableEq α]
    (d : List (List (α × α) × ℕ)) (M : Multiset (α × α)) : ℕ :=
  (d.map (fun sw => if (sw.1 : Multiset (α × α)) = M then sw.2 else 0)).sum

@[simp]
theorem evalDist_nil {α : Type*} [DecidableEq α] (M : Multiset (α × α)) :
    evalDist ([] : List (List (α × α) × ℕ)) M = 0 := rfl

@[simp]
theorem evalDist_cons {α : Type*} [DecidableEq α]
    (sw : List (α × α) × ℕ) (rest : List (List (α × α) × ℕ)) (M : Multiset (α × α)) :
    evalDist (sw :: rest) M =
      (if (sw.1 : Multiset (α × α)) = M then sw.2 else 0) + evalDist rest M := rfl

theorem evalDist_append {α : Type*} [DecidableEq α]
    (d₁ d₂ : List (List (α × α) × ℕ)) (M : Multiset (α × α)) :
    evalDist (d₁ ++ d₂) M = evalDist d₁ M + evalDist d₂ M := by
  simp [evalDist, List.map_append, List.sum_append]

private theorem evalDist_weighted_sum_finset {α : Type*} [DecidableEq α]
    (d : List (List (α × α) × ℕ)) (g : Multiset (α × α) → ℕ)
    (S : Finset (Multiset (α × α)))
    (hS : ∀ sw ∈ d, (sw.1 : Multiset (α × α)) ∈ S) :
    (d.map (fun sw => sw.2 * g (sw.1 : Multiset (α × α)))).sum =
      ∑ M ∈ S, evalDist d M * g M := by
  induction d with
  | nil => simp
  | cons sw rest ih =>
    have hsw : (sw.1 : Multiset (α × α)) ∈ S := hS sw (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, (x.1 : Multiset (α × α)) ∈ S := fun x hx =>
      hS x (List.mem_cons_of_mem sw hx)
    simp only [List.map_cons, List.sum_cons, evalDist_cons, add_mul, Finset.sum_add_distrib]
    rw [ih hrest]
    congr 1
    have hite :
        (∑ M ∈ S, (if (sw.1 : Multiset (α × α)) = M then sw.2 else 0) * g M) =
        ∑ M ∈ S, if (sw.1 : Multiset (α × α)) = M then sw.2 * g M else 0 := by
      apply Finset.sum_congr rfl
      intro M _
      split_ifs <;> simp
    rw [hite, Finset.sum_ite_eq S (sw.1 : Multiset (α × α)) (fun M => sw.2 * g M)]
    simp [hsw]

theorem evalDist_weighted_sum {α : Type*} [DecidableEq α]
    (d : List (List (α × α) × ℕ)) (prev : Multiset (α × α) →₀ ℕ)
    (hprev : ∀ M, evalDist d M = prev M) (g : Multiset (α × α) → ℕ) :
    (d.map (fun sw => sw.2 * g (sw.1 : Multiset (α × α)))).sum =
      ∑ M ∈ prev.support, prev M * g M := by
  let S : Finset (Multiset (α × α)) :=
    prev.support ∪ (d.map (fun sw => (sw.1 : Multiset (α × α)))).toFinset
  have hS : ∀ sw ∈ d, (sw.1 : Multiset (α × α)) ∈ S := fun sw hsw =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨sw, hsw, rfl⟩))
  rw [evalDist_weighted_sum_finset d g S hS]
  have hcongr : ∑ M ∈ S, evalDist d M * g M = ∑ M ∈ S, prev M * g M :=
    Finset.sum_congr rfl (fun M _ => by rw [hprev M])
  rw [hcongr]
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro M _ hnot
  rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

end ComputableListDP

/-! ## Section 7: Instantiation 1 — Full Hamilton Paths (`postTag := 0`) -/

section FullHamiltonPaths

/-- A single directed `adj`-path visiting every vertex of `Fin m`. -/
def FullHamiltonPath {m : ℕ} (adj : Fin m → Fin m → Prop) :=
  {p : DirPath adj // ∀ v : Fin m, v ∈ p.verts}

/-- 1-component linear forests on `Finset.univ` are in bijection with full Hamilton paths. -/
noncomputable def singleCompForestEquivPath {m : ℕ} (adj : Fin m → Fin m → Prop) :
    {F : LinearForest adj Finset.univ // F.paths.card = 1} ≃ FullHamiltonPath adj where
  toFun F :=
    let p := Classical.choose (Finset.card_eq_one.mp F.property)
    have hp : F.val.paths = {p} := Classical.choose_spec (Finset.card_eq_one.mp F.property)
    ⟨p, fun v => by
      rcases F.val.cover v (Finset.mem_univ v) with ⟨q, hq, hvq⟩
      rw [hp, Finset.mem_singleton] at hq
      exact hq ▸ hvq⟩
  invFun p :=
    ⟨{ paths := {p.val}
       pairwise_disjoint := fun a ha b hb hne => by
         rw [Finset.mem_singleton] at ha hb
         exact False.elim (hne (ha.trans hb.symm))
       subset_verts := fun _ _ v _ => Finset.mem_univ v
       cover := fun v _ => ⟨p.val, Finset.mem_singleton_self p.val, p.property v⟩ },
     Finset.card_singleton p.val⟩
  left_inv F := by
    apply Subtype.ext
    apply LinearForest.ext
    exact (Classical.choose_spec (Finset.card_eq_one.mp F.property)).symm
  right_inv p := by
    apply Subtype.ext
    dsimp only
    have hspec : ({p.val} : Finset (DirPath adj)) =
        {Classical.choose (Finset.card_eq_one.mp (Finset.card_singleton p.val))} :=
      Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton p.val))
    have hmem : p.val ∈ ({Classical.choose (Finset.card_eq_one.mp (Finset.card_singleton p.val))} :
        Finset (DirPath adj)) := hspec ▸ Finset.mem_singleton_self p.val
    exact (Finset.mem_singleton.mp hmem).symm

/-- Full Hamilton paths on `A179967Paths.Edge n` are in bijection with `HamiltonOrdering n`. -/
def fullPathEquivHamilton (n : ℕ) :
    FullHamiltonPath (A179967Paths.Edge n) ≃ A179967Paths.HamiltonOrdering n where
  toFun p :=
    have hfin : p.val.verts.toFinset = Finset.univ := by
      ext v
      simp [p.property v]
    have hlen : p.val.verts.length = 2 * n + 9 := by
      have h1 := List.toFinset_card_of_nodup p.val.nodup
      rw [hfin, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    let f : A179967Paths.Vertex n → A179967Paths.Vertex n :=
      fun i => p.val.verts[i.val]'(by omega)
    have hinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff p.val.nodup).mp hij
    have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
    have hadj : A179967Paths.AdjacentOrdering n f := by
      intro k
      have hk : k.val + 1 < p.val.verts.length := by omega
      have hch := List.isChain_iff_getElem.mp p.val.chain k.val hk
      exact (A179967Paths.edge_symm n _ _).mp hch
    ⟨f, hbij, hadj⟩
  invFun path :=
    ⟨{ verts := A179967Paths.vertices path
       ne_nil := by
         intro hnil
         have hlen := A179967Paths.vertices_length path
         rw [hnil] at hlen
         simp at hlen
       nodup := A179967Paths.vertices_nodup path
       chain := A179967Paths.vertices_isChain path },
     A179967Paths.vertices_complete path⟩
  left_inv p := by
    apply Subtype.ext
    apply DirPath.ext
    have hfin : p.val.verts.toFinset = Finset.univ := by
      ext v
      simp [p.property v]
    have hlen : p.val.verts.length = 2 * n + 9 := by
      have h1 := List.toFinset_card_of_nodup p.val.nodup
      rw [hfin, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    apply List.ext_getElem
    · simp only [A179967Paths.vertices, List.length_ofFn, hlen]
    · intro i hi1 hi2
      simp only [A179967Paths.vertices, List.getElem_ofFn]
  right_inv path := by
    apply Subtype.ext
    funext i
    simp only [A179967Paths.vertices, List.getElem_ofFn, Fin.eta]

/-- 1-component linear forests on `Fin (2*n+9)` with `Edge n` are in bijection with `HamiltonOrdering n`. -/
noncomputable def fullForestEquivHamilton (n : ℕ) :
    {F : LinearForest (A179967Paths.Edge n) Finset.univ // F.paths.card = 1} ≃
      A179967Paths.HamiltonOrdering n :=
  (singleCompForestEquivPath (A179967Paths.Edge n)).trans (fullPathEquivHamilton n)

theorem edge_iff_nat (n : ℕ) (u v : A179967Paths.Vertex n) :
    A179967Paths.Edge n u v ↔ u.val + n < v.val ∨ v.val + n < u.val := by
  unfold A179967Paths.Edge
  rw [lt_abs]
  omega

theorem edge_irrefl (n : ℕ) (v : A179967Paths.Vertex n) : ¬ A179967Paths.Edge n v v := by
  rw [edge_iff_nat]
  omega

instance instDecidableRelEdge (n : ℕ) : DecidableRel (A179967Paths.Edge n) := fun u v =>
  decidable_of_iff (u.val + n < v.val ∨ v.val + n < u.val) (edge_iff_nat n u v).symm

/-- Exact count of Hamilton paths equals the final `{(0, 0)}` forest count for any schedule with `postTag := 0`. -/
theorem hamiltonCard_eq_forestCount (n : ℕ)
    (order : Equiv.Perm (A179967Paths.Vertex n))
    (sched : SigSchedule (A179967Paths.Edge n) order ℕ)
    (hfinal : ∀ v, sched.sig (2 * n + 9) v = 0) :
    Fintype.card (A179967Paths.HamiltonOrdering n) =
      forestCount sched (2 * n + 9) {(0, 0)} := by
  rw [← Fintype.card_congr (fullForestEquivHamilton n)]
  unfold forestCount
  refine Fintype.card_congr ?_
  let eCast := LinearForest.cast (adj := A179967Paths.Edge n) (prefixSet_full order)
  exact
    { toFun := fun ⟨F, hcard⟩ =>
        ⟨eCast.symm F, by
          rcases Finset.card_eq_one.mp hcard with ⟨p, hp⟩
          unfold forestProj
          change (F.paths.val.map (fun q => (sched.sig (2 * n + 9) q.head, sched.sig (2 * n + 9) q.tail))) = {(0, 0)}
          rw [hp]
          simp [hfinal]⟩
      invFun := fun ⟨F, hproj⟩ =>
        ⟨eCast F, by
          have hcard := congrArg Multiset.card hproj
          unfold forestProj at hcard
          rw [Multiset.card_map, Multiset.card_singleton] at hcard
          exact hcard⟩
      left_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.apply_symm_apply F)
      right_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.symm_apply_apply F) }

/-- List/Multiset count bridge lemmas for pruning predicates. -/
theorem countP_head_eq {α : Type*} (P : α → Prop) [DecidablePred P] (l : List (α × α)) :
    l.countP (fun p => decide (P p.1)) = countPredHead P (Multiset.ofList l) := by
  induction l with
  | nil => simp [countPredHead]
  | cons p ps ih =>
    change (p :: ps).countP (fun p => decide (P p.1)) =
      countPredHead P (p ::ₘ Multiset.ofList ps)
    rw [List.countP_cons, countPredHead_cons, ih]
    by_cases h : P p.1 <;> simp [h, Nat.add_comm]

theorem countP_tail_eq {α : Type*} (P : α → Prop) [DecidablePred P] (l : List (α × α)) :
    l.countP (fun p => decide (P p.2)) = countPredTail P (Multiset.ofList l) := by
  induction l with
  | nil => simp [countPredTail]
  | cons p ps ih =>
    change (p :: ps).countP (fun p => decide (P p.2)) =
      countPredTail P (p ::ₘ Multiset.ofList ps)
    rw [List.countP_cons, countPredTail_cons, ih]
    by_cases h : P p.2 <;> simp [h, Nat.add_comm]

/-- Standard sound dead-state pruning predicate for full Hamilton paths (`postTag := 0`). -/
def fullPathKeep (m : ℕ) (noEarlierNbr : ℕ → Bool) (s : ℕ) (M : Multiset (ℕ × ℕ)) : Bool :=
  decide (countHead 0 M ≤ 1) &&
  decide (countTail 0 M ≤ 1) &&
  (if s = m then decide ((0, 0) ∈ M → M.card = 1) else decide ((0, 0) ∉ M)) &&
  decide (M.card + 2 * remFlagCount noEarlierNbr m s ≤ 1 + (m - s))

def fullPathKeepList (m : ℕ) (noEarlierNbr : ℕ → Bool) (s : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  decide (l.countP (fun p => decide (p.1 = 0)) ≤ 1) &&
  decide (l.countP (fun p => decide (p.2 = 0)) ≤ 1) &&
  (if s = m then decide ((0, 0) ∈ l → l.length = 1) else decide ((0, 0) ∉ l)) &&
  decide (l.length + 2 * remFlagCountNat noEarlierNbr m s ≤ 1 + (m - s))

theorem fullPathKeepList_eq (m : ℕ) (noEarlierNbr : ℕ → Bool) (s : ℕ) (l : List (ℕ × ℕ)) :
    fullPathKeepList m noEarlierNbr s l = fullPathKeep m noEarlierNbr s (Multiset.ofList l) := by
  unfold fullPathKeepList fullPathKeep countHead countTail
  rw [countP_head_eq (P := fun a => a = 0), countP_tail_eq (P := fun a => a = 0),
    remFlagCountNat_eq]
  simp only [Multiset.mem_coe, Multiset.coe_card]
  rfl

/-- Instantiation 1 (General Schedule): pruned multiset and list DP counts equal
    `Fintype.card (HamiltonOrdering n)` and `OMA.S_oeis_a179967.a n`. -/
theorem fullPathPrunedDP_eq_hamiltonCard (n : ℕ)
    (order : Equiv.Perm (A179967Paths.Vertex n))
    (sched : SigSchedule (A179967Paths.Edge n) order ℕ)
    (noEarlierNbr : ℕ → Bool)
    (hdead : ∀ s < 2 * n + 9, sched.stepInfo s 0 = (false, 0))
    (hfinal : ∀ v, sched.sig (2 * n + 9) v = 0)
    (hno : ∀ s (hs : s < 2 * n + 9), noEarlierNbr s = true →
      ∀ u ∈ prefixSet order s, ¬ A179967Paths.Edge n u (order ⟨s, hs⟩)) :
    prunedDP sched (fullPathKeep (2 * n + 9) noEarlierNbr) (2 * n + 9) {(0, 0)} =
      Fintype.card (A179967Paths.HamiltonOrdering n) := by
  let termValid : Multiset (ℕ × ℕ) → Prop := fun M => M = {(0, 0)}
  have hkeep : ∀ s ≤ 2 * n + 9, ∀ M, AllSigsInImage sched s M →
      CanReach sched termValid s M → fullPathKeep (2 * n + 9) noEarlierNbr s M = true := by
    intro s _ M himg hreach
    have hht := canReach_dead_head_tail_le_one sched termValid 0 hdead
      (fun M' hM' => by
        subst hM'
        simp [countHead, countTail, countPredHead, countPredTail, Multiset.filter_singleton])
      himg hreach
    have h00 : ∀ hmem : (0, 0) ∈ M, s = 2 * n + 9 ∧ M.card = 1 := fun hmem =>
      canReach_dead_pair_only_final sched termValid 0 hdead
        (fun M' hM' _ => by subst hM'; simp) hreach hmem
    have hcard := canReach_card_bound sched termValid noEarlierNbr 1 hno
      (fun M' hM' => by subst hM'; simp) himg hreach
    unfold fullPathKeep
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hht.1, hht.2⟩, ?_⟩, hcard⟩
    split_ifs with hsm
    · simp only [decide_eq_true_eq]
      intro hmem
      exact (h00 hmem).2
    · simp only [decide_eq_true_eq]
      intro hmem
      exact hsm (h00 hmem).1
  rw [hamiltonCard_eq_forestCount n order sched hfinal]
  exact prunedDP_terminal_eq_forestCount (A179967Paths.edge_symm n) sched termValid
    (fullPathKeep (2 * n + 9) noEarlierNbr) hkeep {(0, 0)} rfl

end FullHamiltonPaths

end A179967PrefixDP

namespace A179967TreeDP

open A179967PrefixDP

/-! ## Fast Delay-Signature Schedule and Checkpointed Balanced-Tree RLE Verifier -/

def delaySig (n s : ℕ) (u : A179967Paths.Vertex n) : ℕ :=
  if s < 2 * n + 9 ∧ u.val + n + 1 < 2 * n + 9 then
    if u.val + n + 1 ≤ s then 1 else u.val + n + 1 - s + 1
  else 0

def delayStepInfo (m s : ℕ) : ℕ → Bool × ℕ
  | 0 => (false, 0)
  | 1 => (true, if Nat.beq (s + 1) m then 0 else 1)
  | k + 2 => (false, k + 1)

def delayNewSig (n s : ℕ) : ℕ :=
  if Nat.blt (s + n + 1) (2 * n + 9) then n + 1 else 0

def delayNoEarlierNbr (n s : ℕ) : Bool :=
  Nat.ble s n

def delaySigSchedule (n : ℕ) :
    SigSchedule (A179967Paths.Edge n) (Equiv.refl (A179967Paths.Vertex n)) ℕ where
  sig := delaySig n
  stepInfo := delayStepInfo (2 * n + 9)
  newSig := delayNewSig n
  adj_spec s hs u hu := by
    have hlt : u.val < s := (mem_prefixSet (Equiv.refl _) s u).mp hu
    rw [edge_iff_nat]
    dsimp only [Equiv.refl_apply]
    unfold delaySig
    by_cases h1 : u.val + n + 1 < 2 * n + 9
    · by_cases h2 : u.val + n + 1 ≤ s
      · simp only [hs, h1, and_self, ↓reduceIte, h2, delayStepInfo]
        constructor
        · intro _; omega
        · intro _; trivial
      · have hge : u.val + n + 1 - s + 1 = (u.val + n - s) + 2 := by omega
        simp only [hs, h1, and_self, ↓reduceIte, h2, hge, delayStepInfo]
        constructor
        · intro h; exact False.elim (Bool.false_ne_true h)
        · omega
    · simp only [hs, h1, and_false, ↓reduceIte, delayStepInfo]
      constructor
      · intro h; exact False.elim (Bool.false_ne_true h)
      · omega
  next_spec s hs u hu := by
    have _hlt : u.val < s := (mem_prefixSet (Equiv.refl _) s u).mp hu
    unfold delaySig
    by_cases h1 : u.val + n + 1 < 2 * n + 9
    · by_cases h2 : u.val + n + 1 ≤ s
      · simp only [hs, h1, and_self, ↓reduceIte, h2, delayStepInfo]
        by_cases hlast : s + 1 = 2 * n + 9
        · have hbeq : Nat.beq (s + 1) (2 * n + 9) = true := Nat.beq_eq.mpr hlast
          have hnotlt : ¬ (s + 1 < 2 * n + 9) := by omega
          simp [hbeq, hnotlt]
        · have hbeq : Nat.beq (s + 1) (2 * n + 9) = false := by
            cases hb : Nat.beq (s + 1) (2 * n + 9)
            · rfl
            · exact False.elim (hlast (Nat.beq_eq.mp hb))
          have hlt' : s + 1 < 2 * n + 9 := by omega
          have h2' : u.val + n + 1 ≤ s + 1 := by omega
          simp [hbeq, hlt', h2']
      · have hge : u.val + n + 1 - s + 1 = (u.val + n - s) + 2 := by omega
        have hlt' : s + 1 < 2 * n + 9 := by omega
        simp only [hs, h1, and_self, ↓reduceIte, h2, hge, delayStepInfo, hlt']
        by_cases h3 : u.val + n + 1 ≤ s + 1
        · simp only [h3, ↓reduceIte]
          omega
        · simp only [h3, ↓reduceIte]
          omega
    · simp [h1, delayStepInfo]
  new_spec s hs := by
    unfold delaySig delayNewSig
    change (if s + 1 < 2 * n + 9 ∧ s + n + 1 < 2 * n + 9 then
      if s + n + 1 ≤ s + 1 then 1 else s + n + 1 - (s + 1) + 1 else 0) =
      if Nat.blt (s + n + 1) (2 * n + 9) then n + 1 else 0
    by_cases h1 : s + n + 1 < 2 * n + 9
    · have hblt : Nat.blt (s + n + 1) (2 * n + 9) = true := Nat.blt_eq.mpr h1
      have hs1 : s + 1 < 2 * n + 9 := by omega
      simp only [hs1, h1, and_self, ↓reduceIte, hblt]
      split_ifs <;> omega
    · have hblt : Nat.blt (s + n + 1) (2 * n + 9) = false := by
        cases hb : Nat.blt (s + n + 1) (2 * n + 9)
        · rfl
        · exact False.elim (h1 (Nat.blt_eq.mp hb))
      simp [h1, hblt]

theorem delayNoEarlierNbr_spec (n s : ℕ) (hs : s < 2 * n + 9)
    (hflag : delayNoEarlierNbr n s = true) :
    ∀ u ∈ prefixSet (Equiv.refl (A179967Paths.Vertex n)) s,
      ¬ A179967Paths.Edge n u ((Equiv.refl _) ⟨s, hs⟩) := by
  intro u hu
  have hle : s ≤ n := Nat.ble_eq.mp hflag
  have hlt : u.val < s := (mem_prefixSet (Equiv.refl _) s u).mp hu
  rw [edge_iff_nat]
  change ¬ (u.val + n < s ∨ s + n < u.val)
  omega

/-- Closed form for `remFlagCount (delayNoEarlierNbr n) (2 * n + 9) s`. -/
theorem remFlagCount_delayNoEarlierNbr (n s : ℕ) :
    remFlagCount (delayNoEarlierNbr n) (2 * n + 9) s = n + 1 - s := by
  unfold remFlagCount delayNoEarlierNbr
  have hfilt : (Finset.Ico s (2 * n + 9)).filter (fun t => Nat.ble t n = true) =
      Finset.Ico s (n + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ble_eq]
    omega
  rw [hfilt, Nat.card_Ico]

/-- Fast single-pass zero-Decidable pruning check with precomputed `isFinal` and `maxLen`. -/
def scanKeepAux : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool → Bool → ℕ → Bool
  | [], len, ch0, ct0, has00, isFinal, maxLen =>
      Nat.ble ch0 1 &&
      Nat.ble ct0 1 &&
      (if isFinal then (!has00 || Nat.beq len 1) else !has00) &&
      Nat.ble len maxLen
  | (a, b) :: rest, len, ch0, ct0, has00, isFinal, maxLen =>
      let a0 := Nat.beq a 0
      let b0 := Nat.beq b 0
      let ch0' := if a0 then ch0 + 1 else ch0
      let ct0' := if b0 then ct0 + 1 else ct0
      let has00' := has00 || (a0 && b0)
      scanKeepAux rest (len + 1) ch0' ct0' has00' isFinal maxLen

private theorem scanKeepAux_spec (l : List (ℕ × ℕ)) :
    ∀ (len ch0 ct0 : ℕ) (has00 isFinal : Bool) (maxLen : ℕ),
      scanKeepAux l len ch0 ct0 has00 isFinal maxLen =
        (Nat.ble (ch0 + l.countP (fun p => decide (p.1 = 0))) 1 &&
         Nat.ble (ct0 + l.countP (fun p => decide (p.2 = 0))) 1 &&
         (if isFinal then
           (!(has00 || decide ((0, 0) ∈ l)) || Nat.beq (len + l.length) 1)
          else !(has00 || decide ((0, 0) ∈ l))) &&
         Nat.ble (len + l.length) maxLen) := by
  induction l with
  | nil =>
    intro len ch0 ct0 has00 isFinal maxLen
    simp [scanKeepAux]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro len ch0 ct0 has00 isFinal maxLen
    unfold scanKeepAux
    dsimp only
    rw [ih]
    have ha : Nat.beq a 0 = decide (a = 0) := by
      cases h : Nat.beq a 0
      · have hne : a ≠ 0 := fun heq => by rw [heq] at h; exact Bool.false_ne_true h.symm
        simp [hne]
      · have heq : a = 0 := Nat.beq_eq.mp h
        simp [heq]
    have hb : Nat.beq b 0 = decide (b = 0) := by
      cases h : Nat.beq b 0
      · have hne : b ≠ 0 := fun heq => by rw [heq] at h; exact Bool.false_ne_true h.symm
        simp [hne]
      · have heq : b = 0 := Nat.beq_eq.mp h
        simp [heq]
    have hch : (if Nat.beq a 0 = true then ch0 + 1 else ch0) +
        rest.countP (fun p => decide (p.1 = 0)) =
        ch0 + ((a, b) :: rest).countP (fun p => decide (p.1 = 0)) := by
      rw [List.countP_cons, ha]
      by_cases h : a = 0
      · simp [h]; omega
      · simp [h]
    have hct : (if Nat.beq b 0 = true then ct0 + 1 else ct0) +
        rest.countP (fun p => decide (p.2 = 0)) =
        ct0 + ((a, b) :: rest).countP (fun p => decide (p.2 = 0)) := by
      rw [List.countP_cons, hb]
      by_cases h : b = 0
      · simp [h]; omega
      · simp [h]
    have h00 : ((has00 || (Nat.beq a 0 && Nat.beq b 0)) || decide ((0, 0) ∈ rest)) =
        (has00 || decide ((0, 0) ∈ (a, b) :: rest)) := by
      rw [ha, hb, Bool.or_assoc]
      congr 1
      by_cases h1 : a = 0 <;> by_cases h2 : b = 0
      · subst h1; subst h2; simp
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1]
    have hlen : len + 1 + rest.length = len + ((a, b) :: rest).length := by
      simp [List.length_cons]; omega
    rw [hch, hct, h00, hlen]

def fastKeepParam (isFinal : Bool) (maxLen : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  scanKeepAux l 0 0 0 false isFinal maxLen

theorem fastKeepParam_eq (n s : ℕ) (l : List (ℕ × ℕ)) :
    fastKeepParam (Nat.beq s (2 * n + 9)) (1 + (2 * n + 9 - s) - 2 * (n + 1 - s)) l =
      fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) s (Multiset.ofList l) := by
  rw [← fullPathKeepList_eq]
  unfold fastKeepParam fullPathKeepList
  rw [scanKeepAux_spec, remFlagCountNat_eq, remFlagCount_delayNoEarlierNbr]
  simp only [Nat.zero_add, Bool.false_or]
  have hle1 : Nat.ble (l.countP (fun p => decide (p.1 = 0))) 1 =
      decide (l.countP (fun p => decide (p.1 = 0)) ≤ 1) := by
    by_cases h : l.countP (fun p => decide (p.1 = 0)) ≤ 1
    · simp [h, Nat.ble_eq.mpr h]
    · have hf : Nat.ble (l.countP (fun p => decide (p.1 = 0))) 1 = false := by
        cases hb : Nat.ble (l.countP (fun p => decide (p.1 = 0))) 1
        · rfl
        · exact False.elim (h (Nat.ble_eq.mp hb))
      simp [h, hf]
  have hle2 : Nat.ble (l.countP (fun p => decide (p.2 = 0))) 1 =
      decide (l.countP (fun p => decide (p.2 = 0)) ≤ 1) := by
    by_cases h : l.countP (fun p => decide (p.2 = 0)) ≤ 1
    · simp [h, Nat.ble_eq.mpr h]
    · have hf : Nat.ble (l.countP (fun p => decide (p.2 = 0))) 1 = false := by
        cases hb : Nat.ble (l.countP (fun p => decide (p.2 = 0))) 1
        · rfl
        · exact False.elim (h (Nat.ble_eq.mp hb))
      simp [h, hf]
  have hiff3 : l.length ≤ 1 + (2 * n + 9 - s) - 2 * (n + 1 - s) ↔
      l.length + 2 * (n + 1 - s) ≤ 1 + (2 * n + 9 - s) := by omega
  have hle3 : Nat.ble l.length (1 + (2 * n + 9 - s) - 2 * (n + 1 - s)) =
      decide (l.length + 2 * (n + 1 - s) ≤ 1 + (2 * n + 9 - s)) := by
    by_cases h : l.length + 2 * (n + 1 - s) ≤ 1 + (2 * n + 9 - s)
    · simp [h, Nat.ble_eq.mpr (hiff3.mpr h)]
    · have hf : Nat.ble l.length (1 + (2 * n + 9 - s) - 2 * (n + 1 - s)) = false := by
        cases hb : Nat.ble l.length (1 + (2 * n + 9 - s) - 2 * (n + 1 - s))
        · rfl
        · exact False.elim (h (hiff3.mp (Nat.ble_eq.mp hb)))
      simp [h, hf]
  have hmid :
      (if Nat.beq s (2 * n + 9) = true then
        (!decide ((0, 0) ∈ l) || Nat.beq l.length 1)
       else !decide ((0, 0) ∈ l)) =
      (if s = 2 * n + 9 then decide ((0, 0) ∈ l → l.length = 1) else decide ((0, 0) ∉ l)) := by
    by_cases hsm : s = 2 * n + 9
    · simp only [hsm, ↓reduceIte]
      by_cases hm : (0, 0) ∈ l <;> by_cases hl : l.length = 1
      · simp [hm, hl]
      · have hbf : Nat.beq l.length 1 = false := by
          cases hq : Nat.beq l.length 1
          · rfl
          · exact False.elim (hl (Nat.beq_eq.mp hq))
        simp [hm, hl, hbf]
      · simp [hm]
      · simp [hm]
    · have hb : Nat.beq s (2 * n + 9) = false := by
        cases hq : Nat.beq s (2 * n + 9)
        · rfl
        · exact False.elim (hsm (Nat.beq_eq.mp hq))
      simp only [hsm, hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : (0, 0) ∈ l <;> simp [hm]
  rw [hle1, hle2, hle3, hmid]

/-- Fast pair insertion sort (O(L^2) on L <= 9, zero Decidable). -/
def pairLeFast (p q : ℕ × ℕ) : Bool :=
  Nat.blt p.1 q.1 || (Nat.beq p.1 q.1 && Nat.ble p.2 q.2)

def insertPairFast (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs => if pairLeFast p q then p :: q :: qs else q :: insertPairFast p qs

theorem insertPairFast_perm (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (insertPairFast p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
    unfold insertPairFast
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons q ih).trans (List.Perm.swap p q qs)

def sortPairsFast : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => insertPairFast p (sortPairsFast ps)

theorem sortPairsFast_perm (l : List (ℕ × ℕ)) : (sortPairsFast l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons p ps ih => exact (insertPairFast_perm p _).trans (List.Perm.cons p ih)

/-- Reversible base-64 state packing for signatures `< 8` and length `≤ 12`. -/
def packState : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: rest => (8 * a + b + 1) + 64 * packState rest

def unpackAux : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, k =>
      if Nat.beq k 0 then []
      else
        let c := k % 64 - 1
        (c / 8, c % 8) :: unpackAux fuel (k / 64)

def unpackState (k : ℕ) : List (ℕ × ℕ) := unpackAux 12 k

def validPack : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, (a, b) :: rest => Nat.blt a 7 && Nat.blt b 7 && validPack fuel rest

theorem unpackAux_packState_of_validPack : ∀ (fuel : ℕ) (st : List (ℕ × ℕ)),
    validPack fuel st = true → unpackAux fuel (packState st) = st
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp [validPack] at h
  | fuel + 1, [], _ => rfl
  | fuel + 1, (a, b) :: rest, h => by
    simp only [validPack, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with ⟨⟨ha, hb⟩, hrest⟩
    unfold packState unpackAux
    have hbeq : Nat.beq ((8 * a + b + 1) + 64 * packState rest) 0 = false := by
      cases hb0 : Nat.beq ((8 * a + b + 1) + 64 * packState rest) 0
      · rfl
      · have := Nat.beq_eq.mp hb0; omega
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hmod : ((8 * a + b + 1) + 64 * packState rest) % 64 = 8 * a + b + 1 := by omega
    have hdiv : ((8 * a + b + 1) + 64 * packState rest) / 64 = packState rest := by omega
    have h1 : (8 * a + b + 1 - 1) / 8 = a := by omega
    have h2 : (8 * a + b + 1 - 1) % 8 = b := by omega
    rw [hmod, hdiv, h1, h2, unpackAux_packState_of_validPack fuel rest hrest]

/-- Balanced binary search tree of `(packedKey, weight)` pairs with O(log N) recursion depth. -/
inductive DistTree where
  | empty : DistTree
  | node : ℕ → ℕ → DistTree → DistTree → DistTree

abbrev E : DistTree := .empty
abbrev L (k w : ℕ) : DistTree := .node k w .empty .empty
abbrev N (k w : ℕ) (l r : DistTree) : DistTree := .node k w l r

def DistTree.toList : DistTree → List (List (ℕ × ℕ) × ℕ)
  | .empty => []
  | .node k w l r => (unpackState k, w) :: (l.toList ++ r.toList)

def evalTree (t : DistTree) (M : Multiset (ℕ × ℕ)) : ℕ :=
  evalDist t.toList M

@[simp]
theorem evalTree_empty (M : Multiset (ℕ × ℕ)) : evalTree .empty M = 0 := rfl

@[simp]
theorem evalTree_node (k w : ℕ) (l r : DistTree) (M : Multiset (ℕ × ℕ)) :
    evalTree (.node k w l r) M =
      (if (unpackState k : Multiset (ℕ × ℕ)) = M then w else 0) + evalTree l M + evalTree r M := by
  change evalDist ((unpackState k, w) :: (l.toList ++ r.toList)) M = _
  rw [evalDist_cons, evalDist_append, ← Nat.add_assoc]
  rfl

def zeroTree : DistTree → DistTree
  | .empty => .empty
  | .node k _ l r => .node k 0 (zeroTree l) (zeroTree r)

theorem evalTree_zeroTree (t : DistTree) (M : Multiset (ℕ × ℕ)) :
    evalTree (zeroTree t) M = 0 := by
  induction t with
  | empty => rfl
  | node k w l r ihl ihr =>
    simp [zeroTree, ihl, ihr]

def treeEq : DistTree → DistTree → Bool
  | .empty, .empty => true
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2 =>
      Nat.beq k1 k2 && Nat.beq w1 w2 && treeEq l1 l2 && treeEq r1 r2
  | _, _ => false

theorem treeEq_eq_true : ∀ {t1 t2 : DistTree}, treeEq t1 t2 = true → t1 = t2
  | .empty, .empty, _ => rfl
  | .empty, .node _ _ _ _, h => by simp [treeEq] at h
  | .node _ _ _ _, .empty, h => by simp [treeEq] at h
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2, h => by
    simp only [treeEq, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, hl⟩, hr⟩
    rw [treeEq_eq_true hl, treeEq_eq_true hr]

def addToTree (k w : ℕ) : DistTree → Option DistTree
  | .empty => none
  | .node k0 w0 l r =>
      if Nat.beq k k0 then some (.node k0 (w0 + w) l r)
      else if Nat.ble k k0 then
        match addToTree k w l with
        | some l' => some (.node k0 w0 l' r)
        | none => none
      else
        match addToTree k w r with
        | some r' => some (.node k0 w0 l r')
        | none => none

theorem evalTree_addToTree (k w : ℕ) : ∀ {t t' : DistTree},
    addToTree k w t = some t' →
    ∀ M, evalTree t' M = (if (unpackState k : Multiset (ℕ × ℕ)) = M then w else 0) + evalTree t M
  | .empty, _, h, _ => by simp [addToTree] at h
  | .node k0 w0 l r, t', h, M => by
    unfold addToTree at h
    cases hEq : Nat.beq k k0
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      cases hLe : Nat.ble k k0
      · simp only [hLe, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : addToTree k w r with
        | none => simp [hr] at h
        | some r' =>
          simp only [hr, Option.some.injEq] at h
          subst h
          have ihr := evalTree_addToTree k w hr M
          simp only [evalTree_node, ihr]
          omega
      · simp only [hLe, ↓reduceIte] at h
        cases hl : addToTree k w l with
        | none => simp [hl] at h
        | some l' =>
          simp only [hl, Option.some.injEq] at h
          subst h
          have ihl := evalTree_addToTree k w hl M
          simp only [evalTree_node, ihl]
          omega
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hkk0 : k = k0 := Nat.beq_eq.mp hEq
      subst hkk0
      simp only [evalTree_node]
      split_ifs <;> omega

def addWeightedCand (keep : List (ℕ × ℕ) → Bool) (st : List (ℕ × ℕ)) (w : ℕ)
    (acc : Option DistTree) : Option DistTree :=
  match acc with
  | none => none
  | some t =>
      if keep st then
        let st' := sortPairsFast st
        if validPack 12 st' then
          addToTree (packState st') w t
        else none
      else some t

private theorem evalTree_addWeightedCand (keep : List (ℕ × ℕ) → Bool)
    (keepM : Multiset (ℕ × ℕ) → Bool)
    (hkeep : ∀ l, keep l = keepM (l : Multiset (ℕ × ℕ)))
    (st : List (ℕ × ℕ)) (w : ℕ) {t t' : DistTree}
    (h : addWeightedCand keep st w (some t) = some t') (M : Multiset (ℕ × ℕ)) :
    evalTree t' M =
      (if keepM M = true then (if (st : Multiset (ℕ × ℕ)) = M then w else 0) else 0) +
      evalTree t M := by
  unfold addWeightedCand at h
  dsimp only at h
  cases hk : keep st
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hkM : keepM (st : Multiset (ℕ × ℕ)) = false := by rw [← hkeep st, hk]
    by_cases hM : (st : Multiset (ℕ × ℕ)) = M
    · subst hM; simp [hkM]
    · simp [hM]
  · simp only [hk, ↓reduceIte] at h
    cases hv : validPack 12 (sortPairsFast st)
    · simp [hv] at h
    · simp only [hv, ↓reduceIte] at h
      rw [evalTree_addToTree _ _ h M, unpackState, unpackAux_packState_of_validPack 12 _ hv]
      have hperm : (sortPairsFast st : Multiset (ℕ × ℕ)) = (st : Multiset (ℕ × ℕ)) :=
        Multiset.coe_eq_coe.mpr (sortPairsFast_perm st)
      rw [hperm]
      have hkM : keepM (st : Multiset (ℕ × ℕ)) = true := by rw [← hkeep st, hk]
      by_cases hM : (st : Multiset (ℕ × ℕ)) = M
      · subst hM; simp [hkM]
      · simp [hM]

def addCandsToTree (keep : List (ℕ × ℕ) → Bool) :
    List (List (ℕ × ℕ) × ℕ) → Option DistTree → Option DistTree
  | [], acc => acc
  | (st, w) :: rest, acc => addCandsToTree keep rest (addWeightedCand keep st w acc)

private theorem addCandsToTree_none (keep : List (ℕ × ℕ) → Bool) :
    ∀ cands, addCandsToTree keep cands none = none
  | [] => rfl
  | (_, _) :: rest => addCandsToTree_none keep rest

theorem evalTree_addCandsToTree (keep : List (ℕ × ℕ) → Bool)
    (keepM : Multiset (ℕ × ℕ) → Bool)
    (hkeep : ∀ l, keep l = keepM (l : Multiset (ℕ × ℕ)))
    (cands : List (List (ℕ × ℕ) × ℕ)) :
    ∀ {t t' : DistTree}, addCandsToTree keep cands (some t) = some t' →
    ∀ M, evalTree t' M = (if keepM M = true then evalDist cands M else 0) + evalTree t M := by
  induction cands with
  | nil =>
    intro t t' h M
    simp only [addCandsToTree, Option.some.injEq] at h
    subst h
    simp
  | cons sw rest ih =>
    rcases sw with ⟨st, w⟩
    intro t t' h M
    unfold addCandsToTree at h
    cases h1 : addWeightedCand keep st w (some t) with
    | none =>
      rw [h1, addCandsToTree_none] at h
      simp at h
    | some t1 =>
      rw [h1] at h
      rw [ih h M, evalTree_addWeightedCand keep keepM hkeep st w h1 M, evalDist_cons]
      split_ifs <;> omega

/-- Run-length encoding of pairs for multiplicity-grouped transitions. -/
def rleAux (p : ℕ × ℕ) (c : ℕ) : List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ)
  | [] => [(p, c)]
  | q :: qs =>
      if Nat.beq p.1 q.1 && Nat.beq p.2 q.2 then rleAux p (c + 1) qs
      else (p, c) :: rleAux q 1 qs

def rlePairs : List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ)
  | [] => []
  | p :: ps => rleAux p 1 ps

def rleToMultiset : List ((ℕ × ℕ) × ℕ) → Multiset (ℕ × ℕ)
  | [] => 0
  | (p, c) :: rest => Multiset.replicate c p + rleToMultiset rest

private theorem rleToMultiset_rleAux (p : ℕ × ℕ) (c : ℕ) (l : List (ℕ × ℕ)) :
    rleToMultiset (rleAux p c l) = Multiset.replicate c p + (l : Multiset (ℕ × ℕ)) := by
  induction l generalizing p c with
  | nil => simp [rleAux, rleToMultiset]
  | cons q qs ih =>
    unfold rleAux
    by_cases h : (Nat.beq p.1 q.1 && Nat.beq p.2 q.2) = true
    · simp only [h, ↓reduceIte, ih]
      have hpq : p = q := by
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        exact Prod.ext h.1 h.2
      subst hpq
      rw [Multiset.replicate_succ, Multiset.cons_add]
      change p ::ₘ (Multiset.replicate c p + Multiset.ofList qs) =
        Multiset.replicate c p + (p ::ₘ Multiset.ofList qs)
      rw [Multiset.add_cons]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, rleToMultiset, ih, Multiset.replicate_one,
        ← Multiset.cons_coe, Multiset.singleton_add]

theorem rleToMultiset_rlePairs (l : List (ℕ × ℕ)) :
    rleToMultiset (rlePairs l) = (l : Multiset (ℕ × ℕ)) := by
  cases l with
  | nil => rfl
  | cons p ps =>
    unfold rlePairs
    rw [rleToMultiset_rleAux, Multiset.replicate_one, ← Multiset.cons_coe, Multiset.singleton_add]

def expandRemapRLE (info : ℕ → Bool × ℕ) : List ((ℕ × ℕ) × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (p, c) :: rest =>
      List.replicate c ((info p.1).2, (info p.2).2) ++ expandRemapRLE info rest

theorem expandRemapRLE_coe (info : ℕ → Bool × ℕ) (rle : List ((ℕ × ℕ) × ℕ)) :
    (expandRemapRLE info rle : Multiset (ℕ × ℕ)) =
      (rleToMultiset rle).map (fun p => ((info p.1).2, (info p.2).2)) := by
  induction rle with
  | nil => rfl
  | cons pc rest ih =>
    rcases pc with ⟨p, c⟩
    simp only [expandRemapRLE, rleToMultiset, ← Multiset.coe_add, Multiset.map_add,
      Multiset.map_replicate, Multiset.coe_replicate, ih]

theorem multisetSelectOne_cons {β : Type*} (a : β) (S : Multiset β) :
    multisetSelectOne (a ::ₘ S) =
      (a, S) ::ₘ (multisetSelectOne S).map (fun p => (p.1, a ::ₘ p.2)) := by
  refine Quotient.inductionOn S fun l => ?_
  change multisetSelectOne ((a :: l : List β) : Multiset β) =
    (a, (l : Multiset β)) ::ₘ (multisetSelectOne (l : Multiset β)).map (fun p => (p.1, a ::ₘ p.2))
  rw [multisetSelectOne_coe, selectOne, List.map_cons, ← Multiset.cons_coe,
    multisetSelectOne_coe, Multiset.map_coe, List.map_map, List.map_map]
  rfl

theorem multisetSelectOne_replicate_add {β : Type*} (p : β) (S : Multiset β) :
    ∀ c : ℕ, multisetSelectOne (Multiset.replicate c p + S) =
      (match c with
       | 0 => 0
       | c' + 1 => Multiset.replicate (c' + 1) (p, Multiset.replicate c' p + S)) +
      (multisetSelectOne S).map (fun x => (x.1, Multiset.replicate c p + x.2))
  | 0 => by simp
  | c + 1 => by
    rw [Multiset.replicate_succ, Multiset.cons_add, multisetSelectOne_cons,
      multisetSelectOne_replicate_add p S c, Multiset.map_add, Multiset.map_map]
    have htail : (multisetSelectOne S).map ((fun x : β × Multiset β => (x.1, p ::ₘ x.2)) ∘
        fun x => (x.1, Multiset.replicate c p + x.2)) =
        (multisetSelectOne S).map (fun x => (x.1, Multiset.replicate (c + 1) p + x.2)) := by
      apply Multiset.map_congr rfl
      intro x _
      simp [Multiset.replicate_succ, Multiset.cons_add]
    rw [htail]
    cases c with
    | zero => simp
    | succ c' =>
      simp only [Multiset.replicate_succ, Multiset.map_cons, Multiset.map_replicate, Multiset.cons_add]

def rleSelectOne (pred : (ℕ × ℕ) → Bool) :
    List ((ℕ × ℕ) × ℕ) → List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))
  | [] => []
  | (p, c) :: rest =>
      let tailRes := (rleSelectOne pred rest).map (fun x => (x.1, x.2.1, (p, c) :: x.2.2))
      if pred p then
        match c with
        | 0 => tailRes
        | 1 => (p, 1, rest) :: tailRes
        | c' + 2 => (p, c' + 2, (p, c' + 1) :: rest) :: tailRes
      else tailRes

theorem rleSelectOne_weighted_sum (pred : (ℕ × ℕ) → Bool)
    (rle : List ((ℕ × ℕ) × ℕ)) :
    ∀ h : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ,
      ((rleSelectOne pred rle).map (fun x => x.2.1 * h (x.1, rleToMultiset x.2.2))).sum =
      (((multisetSelectOne (rleToMultiset rle)).filter (fun p => pred p.1 = true)).map h).sum := by
  induction rle with
  | nil =>
    intro h
    change 0 = (((multisetSelectOne (([] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ))).filter
      (fun p => pred p.1 = true)).map h).sum
    rw [multisetSelectOne_coe]
    simp [selectOne]
  | cons pc rest ih =>
    rcases pc with ⟨p, c⟩
    intro h
    unfold rleSelectOne
    dsimp only
    rw [show rleToMultiset ((p, c) :: rest) = Multiset.replicate c p + rleToMultiset rest from rfl]
    rw [multisetSelectOne_replicate_add p (rleToMultiset rest) c,
      Multiset.filter_add, Multiset.map_add, Multiset.sum_add]
    have htail_lhs :
        (((rleSelectOne pred rest).map (fun x => (x.1, x.2.1, (p, c) :: x.2.2))).map
          (fun x => x.2.1 * h (x.1, rleToMultiset x.2.2))).sum =
        (((multisetSelectOne (rleToMultiset rest)).filter (fun x => pred x.1 = true)).map
          (fun x => h (x.1, Multiset.replicate c p + x.2))).sum := by
      rw [List.map_map]
      exact ih (fun x => h (x.1, Multiset.replicate c p + x.2))
    have htail_rhs :
        ((((multisetSelectOne (rleToMultiset rest)).map
            (fun x => (x.1, Multiset.replicate c p + x.2))).filter
          (fun x => pred x.1 = true)).map h).sum =
        (((multisetSelectOne (rleToMultiset rest)).filter (fun x => pred x.1 = true)).map
          (fun x => h (x.1, Multiset.replicate c p + x.2))).sum := by
      rw [Multiset.filter_map, Multiset.map_map]
      rfl
    rw [htail_rhs]
    cases hp : pred p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [htail_lhs]
      cases c with
      | zero => simp
      | succ c' =>
        have hfilt : (Multiset.replicate (c' + 1) (p, Multiset.replicate c' p + rleToMultiset rest)).filter
            (fun x => pred x.1 = true) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx
          rw [Multiset.mem_replicate] at hx
          rw [hx.2, hp]
          exact Bool.false_ne_true
        rw [hfilt]
        simp
    · simp only [↓reduceIte]
      cases c with
      | zero =>
        rw [htail_lhs]
        simp
      | succ c' =>
        have hfilt : (Multiset.replicate (c' + 1) (p, Multiset.replicate c' p + rleToMultiset rest)).filter
            (fun x => pred x.1 = true) =
            Multiset.replicate (c' + 1) (p, Multiset.replicate c' p + rleToMultiset rest) := by
          rw [Multiset.filter_eq_self]
          intro x hx
          rw [Multiset.mem_replicate] at hx
          rw [hx.2, hp]
        rw [hfilt, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
        cases c' with
        | zero =>
          simp only [List.map_cons, List.sum_cons, Multiset.replicate_zero, zero_add]
          rw [htail_lhs]
        | succ c'' =>
          simp only [List.map_cons, List.sum_cons]
          rw [htail_lhs]
          rfl

private theorem list_sum_flatMap {β : Type*} (l : List β) (f : β → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

def rleSelectTwo (p1 p2 : (ℕ × ℕ) → Bool) (rle : List ((ℕ × ℕ) × ℕ)) :
    List ((ℕ × ℕ) × (ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ)) :=
  (rleSelectOne p1 rle).flatMap fun x =>
    (rleSelectOne p2 x.2.2).map fun y => (x.1, y.1, x.2.1 * y.2.1, y.2.2)

theorem rleSelectTwo_weighted_sum (p1 p2 : (ℕ × ℕ) → Bool)
    (rle : List ((ℕ × ℕ) × ℕ))
    (h : (ℕ × ℕ) × (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ) :
    ((rleSelectTwo p1 p2 rle).map (fun z => z.2.2.1 * h (z.1, z.2.1, rleToMultiset z.2.2.2))).sum =
    (((multisetSelectTwo (rleToMultiset rle)).filter
        (fun q => p1 q.1 = true ∧ p2 q.2.1 = true)).map h).sum := by
  unfold rleSelectTwo
  rw [List.map_flatMap, list_sum_flatMap]
  have hinner : ∀ x : (ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ),
      (((rleSelectOne p2 x.2.2).map (fun y => (x.1, y.1, x.2.1 * y.2.1, y.2.2))).map
        (fun z => z.2.2.1 * h (z.1, z.2.1, rleToMultiset z.2.2.2))).sum =
      x.2.1 * (((multisetSelectOne (rleToMultiset x.2.2)).filter (fun y => p2 y.1 = true)).map
        (fun y => h (x.1, y.1, y.2))).sum := by
    intro x
    rw [List.map_map]
    have hmul : ∀ l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ)),
        (l.map (fun y => (x.2.1 * y.2.1) * h (x.1, y.1, rleToMultiset y.2.2))).sum =
        x.2.1 * (l.map (fun y => y.2.1 * h (x.1, y.1, rleToMultiset y.2.2))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons y ys ihl =>
        simp only [List.map_cons, List.sum_cons, ihl, Nat.mul_add]
        rw [Nat.mul_assoc]
    change ((rleSelectOne p2 x.2.2).map
        (fun y => (x.2.1 * y.2.1) * h (x.1, y.1, rleToMultiset y.2.2))).sum = _
    rw [hmul, rleSelectOne_weighted_sum p2 x.2.2 (fun y => h (x.1, y.1, y.2))]
  have hmap :
      ((rleSelectOne p1 rle).map (fun x =>
        (((rleSelectOne p2 x.2.2).map (fun y => (x.1, y.1, x.2.1 * y.2.1, y.2.2))).map
          (fun z => z.2.2.1 * h (z.1, z.2.1, rleToMultiset z.2.2.2))).sum)) =
      (rleSelectOne p1 rle).map (fun x =>
        x.2.1 * (((multisetSelectOne (rleToMultiset x.2.2)).filter (fun y => p2 y.1 = true)).map
          (fun y => h (x.1, y.1, y.2))).sum) :=
    List.map_congr_left (fun x _ => hinner x)
  rw [hmap, rleSelectOne_weighted_sum p1 rle
    (fun x => (((multisetSelectOne x.2).filter (fun y => p2 y.1 = true)).map
      (fun y => h (x.1, y.1, y.2))).sum)]
  unfold multisetSelectTwo
  rw [Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
  have hfilt_bind :
      (((multisetSelectOne (rleToMultiset rle)).map (fun x =>
        ((((multisetSelectOne x.2).map (fun y => (x.1, y.1, y.2))).filter
          (fun q => p1 q.1 = true ∧ p2 q.2.1 = true)).map h).sum)).sum) =
      (((multisetSelectOne (rleToMultiset rle)).filter (fun x => p1 x.1 = true)).map (fun x =>
        (((multisetSelectOne x.2).filter (fun y => p2 y.1 = true)).map
          (fun y => h (x.1, y.1, y.2))).sum)).sum := by
    induction (multisetSelectOne (rleToMultiset rle)) using Multiset.induction_on with
    | empty => simp
    | cons x S ihS =>
      rw [Multiset.map_cons, Multiset.sum_cons, ihS]
      by_cases hp1 : p1 x.1 = true
      · rw [Multiset.filter_cons_of_pos (p := fun x => p1 x.1 = true) S hp1,
          Multiset.map_cons, Multiset.sum_cons]
        congr 1
        rw [Multiset.filter_map, Multiset.map_map]
        congr 1
        exact Multiset.map_congr (Multiset.filter_congr (fun y _ => by simp [hp1])) (fun _ _ => rfl)
      · rw [Multiset.filter_cons_of_neg (p := fun x => p1 x.1 = true) S hp1]
        have hzero : (((multisetSelectOne x.2).map (fun y => (x.1, y.1, y.2))).filter
            (fun q => p1 q.1 = true ∧ p2 q.2.1 = true)) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro q hq
          rw [Multiset.mem_map] at hq
          rcases hq with ⟨y, _, rfl⟩
          intro hand
          exact hp1 hand.1
        simp [hzero]
  exact hfilt_bind.symm

def rleTransitionsOfRLE (info : ℕ → Bool × ℕ) (wft : ℕ)
    (rle : List ((ℕ × ℕ) × ℕ)) (w : ℕ) : List (List (ℕ × ℕ) × ℕ) :=
  ((wft, wft) :: expandRemapRLE info rle, w) ::
  ((rleSelectOne (fun p => (info p.2).1) rle).map
      (fun x => (((info x.1.1).2, wft) :: expandRemapRLE info x.2.2, w * x.2.1)) ++
   (rleSelectOne (fun p => (info p.1).1) rle).map
      (fun x => ((wft, (info x.1.2).2) :: expandRemapRLE info x.2.2, w * x.2.1)) ++
   (rleSelectTwo (fun p => (info p.2).1) (fun p => (info p.1).1) rle).map
      (fun z => (((info z.1.1).2, (info z.2.1.2).2) :: expandRemapRLE info z.2.2.2, w * z.2.2.1)))

def rleTransitionsWeighted (info : ℕ → Bool × ℕ) (wft : ℕ)
    (st : List (ℕ × ℕ)) (w : ℕ) : List (List (ℕ × ℕ) × ℕ) :=
  rleTransitionsOfRLE info wft (rlePairs st) w

private theorem multiset_count_eq_sum_ite {β : Type*} [DecidableEq β]
    (S : Multiset β) (y : β) :
    S.count y = (S.map (fun x => if x = y then 1 else 0)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : a = y
    · subst h; simp [Nat.add_comm]
    · simp only [h, Ne.symm h, ↓reduceIte, zero_add, add_zero]

private theorem sum_map_mul_left {β : Type*} (w : ℕ) (f : β → ℕ) (l : List β) :
    (l.map (fun x => w * f x)).sum = w * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem evalDist_rleTransitionsWeighted (info : ℕ → Bool × ℕ) (wft : ℕ)
    (st : List (ℕ × ℕ)) (w : ℕ) (M' : Multiset (ℕ × ℕ)) :
    evalDist (rleTransitionsWeighted info wft st w) M' =
      w * (rawTransitions info wft (st : Multiset (ℕ × ℕ))).count M' := by
  unfold rleTransitionsWeighted rleTransitionsOfRLE rawTransitions
  dsimp only
  set rle := rlePairs st
  have hrle : rleToMultiset rle = (st : Multiset (ℕ × ℕ)) := rleToMultiset_rlePairs st
  rw [evalDist_cons, evalDist_append, evalDist_append,
    Multiset.count_add, Multiset.count_add, Multiset.count_add,
    Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have h1 :
      (if ((wft, wft) :: expandRemapRLE info rle : Multiset (ℕ × ℕ)) = M' then w else 0) =
      w * ({(wft, wft) ::ₘ (st : Multiset (ℕ × ℕ)).map (fun p => ((info p.1).2, (info p.2).2))} :
        Multiset (Multiset (ℕ × ℕ))).count M' := by
    rw [← Multiset.cons_coe, expandRemapRLE_coe, hrle, Multiset.count_singleton]
    by_cases h : (wft, wft) ::ₘ (st : Multiset (ℕ × ℕ)).map (fun p => ((info p.1).2, (info p.2).2)) = M'
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
  have h2 :
      evalDist ((rleSelectOne (fun p => (info p.2).1) rle).map
        (fun x => (((info x.1.1).2, wft) :: expandRemapRLE info x.2.2, w * x.2.1))) M' =
      w * (((multisetSelectOne (st : Multiset (ℕ × ℕ))).filter (fun p => (info p.1.2).1 = true)).map
        (fun p => ((info p.1.1).2, wft) ::ₘ p.2.map (fun q => ((info q.1).2, (info q.2).2)))).count M' := by
    unfold evalDist
    rw [List.map_map]
    let f2 : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ :=
      fun p => if ((info p.1.1).2, wft) ::ₘ p.2.map (fun q => ((info q.1).2, (info q.2).2)) = M' then 1 else 0
    have hstep :
        ((rleSelectOne (fun p => (info p.2).1) rle).map
          ((fun sw : List (ℕ × ℕ) × ℕ => if (sw.1 : Multiset (ℕ × ℕ)) = M' then sw.2 else 0) ∘
            fun x => (((info x.1.1).2, wft) :: expandRemapRLE info x.2.2, w * x.2.1))).sum =
        w * ((rleSelectOne (fun p => (info p.2).1) rle).map
          (fun x => x.2.1 * f2 (x.1, rleToMultiset x.2.2))).sum := by
      rw [← sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, f2, ← Multiset.cons_coe, expandRemapRLE_coe]
      split_ifs <;> simp
    rw [hstep, rleSelectOne_weighted_sum (fun p => (info p.2).1) rle f2, hrle,
      multiset_count_eq_sum_ite, Multiset.map_map]
    rfl
  have h3 :
      evalDist ((rleSelectOne (fun p => (info p.1).1) rle).map
        (fun x => ((wft, (info x.1.2).2) :: expandRemapRLE info x.2.2, w * x.2.1))) M' =
      w * (((multisetSelectOne (st : Multiset (ℕ × ℕ))).filter (fun p => (info p.1.1).1 = true)).map
        (fun p => (wft, (info p.1.2).2) ::ₘ p.2.map (fun q => ((info q.1).2, (info q.2).2)))).count M' := by
    unfold evalDist
    rw [List.map_map]
    let f3 : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ :=
      fun p => if (wft, (info p.1.2).2) ::ₘ p.2.map (fun q => ((info q.1).2, (info q.2).2)) = M' then 1 else 0
    have hstep :
        ((rleSelectOne (fun p => (info p.1).1) rle).map
          ((fun sw : List (ℕ × ℕ) × ℕ => if (sw.1 : Multiset (ℕ × ℕ)) = M' then sw.2 else 0) ∘
            fun x => ((wft, (info x.1.2).2) :: expandRemapRLE info x.2.2, w * x.2.1))).sum =
        w * ((rleSelectOne (fun p => (info p.1).1) rle).map
          (fun x => x.2.1 * f3 (x.1, rleToMultiset x.2.2))).sum := by
      rw [← sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, f3, ← Multiset.cons_coe, expandRemapRLE_coe]
      split_ifs <;> simp
    rw [hstep, rleSelectOne_weighted_sum (fun p => (info p.1).1) rle f3, hrle,
      multiset_count_eq_sum_ite, Multiset.map_map]
    rfl
  have h4 :
      evalDist ((rleSelectTwo (fun p => (info p.2).1) (fun p => (info p.1).1) rle).map
        (fun z => (((info z.1.1).2, (info z.2.1.2).2) :: expandRemapRLE info z.2.2.2, w * z.2.2.1))) M' =
      w * (((multisetSelectTwo (st : Multiset (ℕ × ℕ))).filter
        (fun p => (info p.1.2).1 = true ∧ (info p.2.1.1).1 = true)).map
        (fun p => ((info p.1.1).2, (info p.2.1.2).2) ::ₘ p.2.2.map (fun q => ((info q.1).2, (info q.2).2)))).count M' := by
    unfold evalDist
    rw [List.map_map]
    let f4 : (ℕ × ℕ) × (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ :=
      fun p => if ((info p.1.1).2, (info p.2.1.2).2) ::ₘ
        p.2.2.map (fun q => ((info q.1).2, (info q.2).2)) = M' then 1 else 0
    have hstep :
        ((rleSelectTwo (fun p => (info p.2).1) (fun p => (info p.1).1) rle).map
          ((fun sw : List (ℕ × ℕ) × ℕ => if (sw.1 : Multiset (ℕ × ℕ)) = M' then sw.2 else 0) ∘
            fun z => (((info z.1.1).2, (info z.2.1.2).2) :: expandRemapRLE info z.2.2.2, w * z.2.2.1))).sum =
        w * ((rleSelectTwo (fun p => (info p.2).1) (fun p => (info p.1).1) rle).map
          (fun z => z.2.2.1 * f4 (z.1, z.2.1, rleToMultiset z.2.2.2))).sum := by
      rw [← sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply, f4, ← Multiset.cons_coe, expandRemapRLE_coe]
      split_ifs <;> simp
    rw [hstep, rleSelectTwo_weighted_sum (fun p => (info p.2).1) (fun p => (info p.1).1) rle f4, hrle,
      multiset_count_eq_sum_ite, Multiset.map_map]
    rfl
  rw [h1, h2, h3, h4]
  omega

/-- Balanced-tree fold for single-step DP verification (O(log N) recursion depth). -/
def foldTree (f : ℕ → ℕ → Option DistTree → Option DistTree) :
    DistTree → Option DistTree → Option DistTree
  | .empty, acc => acc
  | .node k w l r, acc => foldTree f r (f k w (foldTree f l acc))

private theorem foldTree_none (f : ℕ → ℕ → Option DistTree → Option DistTree)
    (hf : ∀ k w, f k w none = none) :
    ∀ t, foldTree f t none = none
  | .empty => rfl
  | .node k w l r => by
    unfold foldTree
    rw [foldTree_none f hf l, hf k w, foldTree_none f hf r]

def treeStepParam (info : ℕ → Bool × ℕ) (wft : ℕ) (isFinal : Bool) (maxLen : ℕ)
    (prev target : DistTree) : Option DistTree :=
  foldTree (fun k w acc =>
    addCandsToTree (fastKeepParam isFinal maxLen)
      (rleTransitionsWeighted info wft (unpackState k) w) acc)
    prev (some (zeroTree target))

def treeStepCheck (n s : ℕ) (prev target : DistTree) : Bool :=
  let m := 2 * n + 9
  let isFinal := Nat.beq (s + 1) m
  let maxLen := 1 + (m - (s + 1)) - 2 * (n + 1 - (s + 1))
  match treeStepParam (delayStepInfo m s) (delayNewSig n s) isFinal maxLen prev target with
  | some res => treeEq res target
  | none => false

private theorem evalTree_foldTree_step (info : ℕ → Bool × ℕ) (wft : ℕ)
    (keep : List (ℕ × ℕ) → Bool) (keepM : Multiset (ℕ × ℕ) → Bool)
    (hkeep : ∀ l, keep l = keepM (l : Multiset (ℕ × ℕ)))
    (src : DistTree) :
    ∀ {acc res : DistTree},
      foldTree (fun k w a =>
        addCandsToTree keep (rleTransitionsWeighted info wft (unpackState k) w) a)
        src (some acc) = some res →
      ∀ M', evalTree res M' =
        (if keepM M' = true then
          (src.toList.map (fun sw =>
            sw.2 * (rawTransitions info wft (sw.1 : Multiset (ℕ × ℕ))).count M')).sum
         else 0) + evalTree acc M' := by
  induction src with
  | empty =>
    intro acc res h M'
    simp only [foldTree, Option.some.injEq] at h
    subst h
    simp [DistTree.toList]
  | node k w l r ihl ihr =>
    intro acc res h M'
    unfold foldTree at h
    have hnone : ∀ k0 w0, addCandsToTree keep
        (rleTransitionsWeighted info wft (unpackState k0) w0) none = none :=
      fun _ _ => addCandsToTree_none keep _
    cases hl : foldTree (fun k w a =>
        addCandsToTree keep (rleTransitionsWeighted info wft (unpackState k) w) a)
        l (some acc) with
    | none =>
      rw [hl, hnone, foldTree_none _ hnone] at h
      simp at h
    | some t1 =>
      rw [hl] at h
      cases hmid : addCandsToTree keep
          (rleTransitionsWeighted info wft (unpackState k) w) (some t1) with
      | none =>
        rw [hmid, foldTree_none _ hnone] at h
        simp at h
      | some t2 =>
        rw [hmid] at h
        rw [ihr h M', evalTree_addCandsToTree keep keepM hkeep _ hmid M',
          evalDist_rleTransitionsWeighted, ihl hl M']
        simp only [DistTree.toList, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        split_ifs <;> omega

theorem evalTree_of_treeStepCheck (n s : ℕ) (prev target : DistTree)
    (hprev : ∀ M, evalTree prev M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s M)
    (hchk : treeStepCheck n s prev target = true) :
    ∀ M', evalTree target M' =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (s + 1) M' := by
  change (match treeStepParam (delayStepInfo (2 * n + 9) s) (delayNewSig n s)
      (Nat.beq (s + 1) (2 * n + 9))
      (1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) prev target with
    | some res => treeEq res target
    | none => false) = true at hchk
  cases hres : treeStepParam (delayStepInfo (2 * n + 9) s) (delayNewSig n s)
      (Nat.beq (s + 1) (2 * n + 9))
      (1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) prev target with
  | none =>
    rw [hres] at hchk
    exact False.elim (Bool.false_ne_true hchk)
  | some res =>
    rw [hres] at hchk
    have heq : res = target := treeEq_eq_true hchk
    subst heq
    unfold treeStepParam at hres
    intro M'
    rw [evalTree_foldTree_step (delayStepInfo (2 * n + 9) s) (delayNewSig n s)
      (fastKeepParam (Nat.beq (s + 1) (2 * n + 9))
        (1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))))
      (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1))
      (fastKeepParam_eq n (s + 1)) prev hres M',
      evalTree_zeroTree, Nat.add_zero]
    unfold prunedDP
    rw [filterDist_apply, stepDist_apply]
    rw [evalDist_weighted_sum prev.toList
      (prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s)
      hprev (fun M => (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s) M).count M')]
    rfl

theorem evalTree_init (n : ℕ) :
    ∀ M, evalTree (L 0 1) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) 0 M := by
  intro M
  unfold prunedDP
  rw [filterDist_apply]
  have hkeep0 : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) 0 0 = true := by
    change fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) 0 (Multiset.ofList []) = true
    rw [← fastKeepParam_eq n 0 []]
    unfold fastKeepParam scanKeepAux
    have hne : Nat.beq 0 (2 * n + 9) = false := by
      cases hb : Nat.beq 0 (2 * n + 9)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp [hne]
  have hunp : unpackState 0 = [] := rfl
  by_cases hM : M = 0
  · subst hM
    simp [L, hunp, hkeep0]
  · have hne : (0 : Multiset (ℕ × ℕ)) ≠ M := Ne.symm hM
    simp [L, hunp, hne, Finsupp.single_eq_of_ne hM]

theorem a_eq_of_final_tree (n ans : ℕ)
    (hfin : ∀ M, evalTree (L 1 ans) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (2 * n + 9) M) :
    OMA.S_oeis_a179967.a n = ans := by
  rw [A179967Paths.count_eq_hamiltonOrderings]
  have hfinal : ∀ v, (delaySigSchedule n).sig (2 * n + 9) v = 0 := by
    intro v; simp [delaySigSchedule, delaySig]
  have hdead : ∀ s < 2 * n + 9, (delaySigSchedule n).stepInfo s 0 = (false, 0) :=
    fun _ _ => rfl
  rw [← fullPathPrunedDP_eq_hamiltonCard n (Equiv.refl _) (delaySigSchedule n)
    (delayNoEarlierNbr n) hdead hfinal (delayNoEarlierNbr_spec n)]
  rw [← hfin {(0, 0)}]
  have hunp : unpackState 1 = [(0, 0)] := rfl
  simp [L, hunp]


/-! ### Exact Checkpointed Tree DP Verification for n = 0 (a 0 = 362880) -/

section CaseN0

private def t0_1 : DistTree := (L 10 1)
private def t0_2 : DistTree := (N 650 1 (L 10 2) E)
private def t0_3 : DistTree := (N 650 6 (L 10 6) (L 41610 1))
private def t0_4 : DistTree := (N 41610 12 (N 650 36 (L 10 24) E) (L 2663050 1))
private def t0_5 : DistTree := (N 41610 120 (N 650 240 (L 10 120) E) (N 170435210 1 (L 2663050 20) E))
private def t0_6 : DistTree := (N 41610 1200 (N 650 1800 (L 10 720) E) (L 2663050 300))
private def t0_7 : DistTree := (N 650 15120 (L 10 5040) (L 41610 12600))
private def t0_8 : DistTree := (N 650 141120 (L 10 40320) E)

theorem a_0 : OMA.S_oeis_a179967.a 0 = 362880 := by
  have h0 := evalTree_init 0
  have c0 : treeStepCheck 0 0 (L 0 1) t0_1 = true := by decide +kernel
  have h1 := evalTree_of_treeStepCheck 0 0 (L 0 1) t0_1 h0 c0
  have c1 : treeStepCheck 0 1 t0_1 t0_2 = true := by decide +kernel
  have h2 := evalTree_of_treeStepCheck 0 1 t0_1 t0_2 h1 c1
  have c2 : treeStepCheck 0 2 t0_2 t0_3 = true := by decide +kernel
  have h3 := evalTree_of_treeStepCheck 0 2 t0_2 t0_3 h2 c2
  have c3 : treeStepCheck 0 3 t0_3 t0_4 = true := by decide +kernel
  have h4 := evalTree_of_treeStepCheck 0 3 t0_3 t0_4 h3 c3
  have c4 : treeStepCheck 0 4 t0_4 t0_5 = true := by decide +kernel
  have h5 := evalTree_of_treeStepCheck 0 4 t0_4 t0_5 h4 c4
  have c5 : treeStepCheck 0 5 t0_5 t0_6 = true := by decide +kernel
  have h6 := evalTree_of_treeStepCheck 0 5 t0_5 t0_6 h5 c5
  have c6 : treeStepCheck 0 6 t0_6 t0_7 = true := by decide +kernel
  have h7 := evalTree_of_treeStepCheck 0 6 t0_6 t0_7 h6 c6
  have c7 : treeStepCheck 0 7 t0_7 t0_8 = true := by decide +kernel
  have h8 := evalTree_of_treeStepCheck 0 7 t0_7 t0_8 h7 c7
  have c8 : treeStepCheck 0 8 t0_8 (L 1 362880) = true := by decide +kernel
  have h9 := evalTree_of_treeStepCheck 0 8 t0_8 (L 1 362880) h8 c8
  exact a_eq_of_final_tree 0 362880 h9

end CaseN0
/-! ### Exact Checkpointed Tree DP Verification for n = 1 (a 1 = 5296790) -/

section CaseN1

private def t1_1 : DistTree := (L 19 1)
private def t1_2 : DistTree := (L 1226 1)
private def t1_3 : DistTree := (N 1162 1 (L 714 1) (L 78474 1))
private def t1_4 : DistTree := (N 45706 2 (N 714 3 (N 650 2 (L 10 2) E) (L 1162 3)) (N 78474 2 (L 74378 2) (L 5022346 1)))
private def t1_5 : DistTree := (N 41610 6 (N 650 20 (N 11 2 (L 10 10) (L 18 2)) (N 1162 13 (L 714 13) (L 1226 2))) (N 2925194 3 (N 74378 14 (L 45706 14) (L 78474 8)) (N 5022346 6 (L 4760202 3) (L 321430154 1))))
private def t1_6 : DistTree := (N 74378 104 (N 714 81 (N 18 12 (N 11 12 (L 10 66) E) (L 650 164)) (N 41610 90 (N 1226 14 (L 1162 81) E) (L 45706 104))) (N 5022346 42 (N 2925194 39 (N 2663050 12 (L 78474 48) E) (L 4760202 39)) (N 321430154 12 (N 304652938 4 (L 187212426 4) E) (L 20571529866 1))))
private def t1_7 : DistTree := (N 74378 886 (N 714 585 (N 18 78 (N 11 78 (L 10 490) E) (L 650 1468)) (N 41610 1098 (N 1226 90 (L 1162 585) E) (L 45706 886))) (N 5022346 346 (N 2925194 447 (N 2663050 272 (L 78474 340) E) (L 4760202 447)) (N 304652938 84 (N 187212426 84 (L 170435210 20) E) (L 321430154 132))))
private def t1_8 : DistTree := (N 41610 13386 (N 650 14356 (N 11 568 (L 10 4106) (L 18 568)) (N 1162 4781 (L 714 4781) (L 1226 646))) (N 2663050 4672 (N 74378 8404 (L 45706 8404) (L 78474 2728)) (N 4760202 5255 (L 2925194 5255) (L 5022346 3210))))
private def t1_9 : DistTree := (N 1162 43701 (N 18 4674 (N 11 4674 (L 10 38274) E) (N 714 43701 (L 650 153004) E)) (N 45706 87634 (N 41610 169914 (L 1226 5242) E) (N 78474 24564 (L 74378 87634) E)))
private def t1_10 : DistTree := (N 642 442353 (N 9 42948 (L 2 42948) (L 10 393410)) (N 650 1769684 (L 649 442353) E))

theorem a_1 : OMA.S_oeis_a179967.a 1 = 5296790 := by
  have h0 := evalTree_init 1
  have c0 : treeStepCheck 1 0 (L 0 1) t1_1 = true := by decide +kernel
  have h1 := evalTree_of_treeStepCheck 1 0 (L 0 1) t1_1 h0 c0
  have c1 : treeStepCheck 1 1 t1_1 t1_2 = true := by decide +kernel
  have h2 := evalTree_of_treeStepCheck 1 1 t1_1 t1_2 h1 c1
  have c2 : treeStepCheck 1 2 t1_2 t1_3 = true := by decide +kernel
  have h3 := evalTree_of_treeStepCheck 1 2 t1_2 t1_3 h2 c2
  have c3 : treeStepCheck 1 3 t1_3 t1_4 = true := by decide +kernel
  have h4 := evalTree_of_treeStepCheck 1 3 t1_3 t1_4 h3 c3
  have c4 : treeStepCheck 1 4 t1_4 t1_5 = true := by decide +kernel
  have h5 := evalTree_of_treeStepCheck 1 4 t1_4 t1_5 h4 c4
  have c5 : treeStepCheck 1 5 t1_5 t1_6 = true := by decide +kernel
  have h6 := evalTree_of_treeStepCheck 1 5 t1_5 t1_6 h5 c5
  have c6 : treeStepCheck 1 6 t1_6 t1_7 = true := by decide +kernel
  have h7 := evalTree_of_treeStepCheck 1 6 t1_6 t1_7 h6 c6
  have c7 : treeStepCheck 1 7 t1_7 t1_8 = true := by decide +kernel
  have h8 := evalTree_of_treeStepCheck 1 7 t1_7 t1_8 h7 c7
  have c8 : treeStepCheck 1 8 t1_8 t1_9 = true := by decide +kernel
  have h9 := evalTree_of_treeStepCheck 1 8 t1_8 t1_9 h8 c8
  have c9 : treeStepCheck 1 9 t1_9 t1_10 = true := by decide +kernel
  have h10 := evalTree_of_treeStepCheck 1 9 t1_9 t1_10 h9 c9
  have c10 : treeStepCheck 1 10 t1_10 (L 1 5296790) = true := by decide +kernel
  have h11 := evalTree_of_treeStepCheck 1 10 t1_10 (L 1 5296790) h10 c10
  exact a_eq_of_final_tree 1 5296790 h11

end CaseN1
/-! ### Exact Checkpointed Tree DP Verification for n = 2 (a 2 = 88422296) -/

section CaseN2

private def t2_1 : DistTree := (L 28 1)
private def t2_2 : DistTree := (L 1811 1)
private def t2_3 : DistTree := (L 115914 1)
private def t2_4 : DistTree := (N 107722 1 (L 78602 1) (L 7418506 1))
private def t2_5 : DistTree := (N 107658 1 (N 74506 1 (N 1162 1 (L 714 1) (L 49866 1)) (N 82570 1 (L 78474 2) (L 107210 1))) (N 7385738 1 (N 5030538 2 (L 111242 1) (L 6894218 2)) (N 474784394 1 (L 7414410 1) E)))
private def t2_6 : DistTree := (N 3191434 4 (N 74378 8 (N 1162 7 (N 714 7 (N 650 4 (L 10 2) E) (L 778 3)) (N 49802 4 (N 45706 8 (L 1674 3) E) (L 49866 5))) (N 107210 5 (N 82570 2 (N 78474 8 (L 74506 5) E) (L 107146 4)) (N 111242 2 (L 107658 5) (L 115338 2)))) (N 7381642 2 (N 6861450 4 (N 5030538 5 (N 5022346 6 (L 4768394 4) E) (L 5284490 2)) (N 6894218 5 (L 6890122 4) (L 7119498 2))) (N 472687242 2 (N 321954442 3 (N 7414410 3 (L 7385738 3) E) (L 441229962 3)) (N 474784394 2 (L 474522250 2) (L 30386201226 1)))))
private def t2_7 : DistTree := (N 2925194 27 (N 1802 2 (N 779 3 (N 26 2 (N 12 2 (N 11 3 (L 10 22) E) (L 18 3)) (N 714 45 (L 650 80) (L 778 29))) (N 1674 29 (N 1226 4 (N 1164 3 (L 1162 45) E) (L 1290 3)) (N 1682 3 (L 1675 3) (L 1738 3)))) (N 82570 14 (N 74378 84 (N 49802 56 (N 45706 84 (L 41610 36) E) (L 49866 27)) (N 78474 36 (L 74506 27) (L 78602 4))) (N 111242 14 (N 107658 27 (N 107210 27 (L 107146 56) E) (L 107722 4)) (N 115402 3 (L 115338 18) (L 115850 3))))) (N 305177226 9 (N 6861450 36 (N 5022346 48 (N 4760202 27 (N 3191434 36 (L 3187338 18) E) (L 4768394 36)) (N 5284490 13 (L 5030538 21) (L 6857354 18))) (N 7385738 16 (N 7119498 13 (N 6894218 21 (L 6890122 36) E) (L 7381642 24)) (N 7418506 2 (L 7414410 16) (L 204251786 9)))) (N 472687242 15 (N 440967818 9 (N 338207370 3 (N 321954442 20 (L 321430154 12) E) (L 439132810 9)) (N 455647882 3 (L 441229962 20) (L 472425098 6))) (N 30251983498 3 (N 20605084298 4 (N 474784394 8 (L 474522250 15) E) (L 28238717578 4)) (N 30386201226 6 (L 30369424010 3) (L 1944716878474 1))))))
private def t2_8 : DistTree := (N 3191434 315 (N 1803 2 (N 1162 391 (N 26 25 (N 12 25 (N 11 32 (L 10 250) E) (N 20 2 (L 18 32) E)) (N 714 391 (N 650 960 (L 27 2) E) (N 779 35 (L 778 299) E))) (N 1675 35 (N 1228 2 (N 1226 42 (L 1164 35) E) (N 1674 299 (L 1290 35) E)) (N 1738 35 (N 1683 2 (L 1682 35) E) (L 1802 28)))) (N 107210 225 (N 74378 792 (N 45706 792 (N 41610 774 (L 1810 2) E) (N 49866 225 (L 49802 600) E)) (N 78602 45 (N 78474 276 (L 74506 225) E) (N 107146 600 (L 82570 114) E))) (N 115850 38 (N 111242 114 (N 107722 45 (L 107658 225) E) (N 115402 38 (L 115338 174) E)) (N 2925194 441 (N 2663050 144 (L 115914 2) E) (L 3187338 333))))) (N 438870666 48 (N 7385738 128 (N 6857354 333 (N 5022346 390 (N 4768394 315 (L 4760202 441) E) (N 5284490 111 (L 5030538 156) E)) (N 6894218 156 (N 6890122 315 (L 6861450 315) E) (N 7381642 240 (L 7119498 111) E))) (N 304652938 64 (N 187212426 64 (N 7418506 24 (L 7414410 128) E) (N 204251786 135 (L 203989642 48) E)) (N 321954442 153 (N 321430154 168 (L 305177226 135) E) (L 338207370 38)))) (N 20571529866 20 (N 472687242 124 (N 441229962 153 (N 440967818 135 (L 439132810 135) E) (N 472425098 102 (L 455647882 38) E)) (N 13072114314 16 (N 474784394 58 (L 474522250 124) E) (L 19531342474 16))) (N 29161464458 4 (N 28104499850 16 (N 21645271690 4 (L 20605084298 51) E) (N 28238717578 51 (L 28221940362 16) E)) (N 30369424010 41 (N 30251983498 41 (L 30235206282 12) E) (L 30386201226 44))))))
private def t2_9 : DistTree := (N 115402 406 (N 1683 30 (N 778 3135 (N 20 25 (N 12 282 (N 11 334 (L 10 2702) E) (L 18 334)) (N 650 11532 (N 27 25 (L 26 282) E) (L 714 3798))) (N 1228 30 (N 1164 369 (N 1162 3798 (L 779 369) E) (L 1226 424)) (N 1675 369 (N 1674 3135 (L 1290 371) E) (L 1682 369)))) (N 74506 2148 (N 41610 12006 (N 1803 27 (N 1802 314 (L 1738 371) E) (L 1810 27)) (N 49866 2148 (N 49802 6834 (L 45706 8382) E) (L 74378 8382))) (N 107210 2148 (N 82570 1095 (N 78602 464 (L 78474 2512) E) (L 107146 6834)) (N 111242 1095 (N 107722 464 (L 107658 2148) E) (L 115338 1784))))) (N 7418506 252 (N 5030538 1408 (N 3187338 4833 (N 2663050 4064 (N 115914 32 (L 115850 406) E) (L 2925194 5976)) (N 4768394 3219 (N 4760202 5976 (L 3191434 3219) E) (L 5022346 3804))) (N 6894218 1408 (N 6861450 3219 (N 6857354 4833 (L 5284490 1119) E) (L 6890122 3219)) (N 7385738 1209 (N 7381642 2634 (L 7119498 1119) E) (L 7414410 1209)))) (N 438870666 1248 (N 304652938 1552 (N 203989642 1248 (N 187212426 1552 (L 170435210 400) E) (L 204251786 1748)) (N 321954442 1450 (N 321430154 2080 (L 305177226 1748) E) (L 338207370 471))) (N 472425098 1416 (N 441229962 1450 (N 440967818 1748 (L 439132810 1748) E) (L 455647882 471)) (N 474522250 1230 (L 472687242 1230) (L 474784394 520))))))
private def t2_10 : DistTree := (N 78474 25980 (N 1290 3903 (N 650 144116 (N 18 3504 (N 11 3504 (L 10 30660) (L 12 3036)) (N 26 3036 (L 20 282) (L 27 282))) (N 1162 40730 (N 778 34882 (L 714 40730) (L 779 3875)) (N 1226 4380 (L 1164 3875) (L 1228 341)))) (N 1810 307 (N 1683 341 (N 1675 3875 (L 1674 34882) (L 1682 3875)) (N 1802 3370 (L 1738 3903) (L 1803 307))) (N 49866 22766 (N 45706 97690 (L 41610 179160) (L 49802 82952)) (N 74506 22766 (L 74378 97690) E)))) (N 3191434 36767 (N 115338 19552 (N 107210 22766 (N 82570 11594 (L 78602 4818) (L 107146 82952)) (N 107722 4818 (L 107658 22766) (L 111242 11594))) (N 2663050 82624 (N 115850 4274 (L 115402 4274) (L 115914 368)) (N 3187338 69500 (L 2925194 82370) E))) (N 6890122 36767 (N 5030538 14451 (N 4768394 36767 (L 4760202 82370) (L 5022346 42252)) (N 6857354 69500 (L 5284490 12679) (L 6861450 36767))) (N 7385738 12689 (N 7119498 12679 (L 6894218 14451) (L 7381642 31282)) (N 7418506 2628 (L 7414410 12689) E)))))
private def t2_11 : DistTree := (N 1162 473644 (N 643 42973 (N 11 38757 (N 9 34164 (N 3 3036 (L 2 34164) E) (L 10 369692)) (N 18 38757 (L 17 3036) (L 642 414802))) (N 714 473644 (N 706 42660 (N 650 1908440 (L 649 414802) E) (L 713 42660)) (N 1154 42660 (L 1098 42973) (L 1161 42660)))) (N 45705 262208 (N 41603 133302 (N 1226 47652 (N 1225 3677 (L 1218 3677) E) (L 41602 1077890)) (N 41610 2727660 (L 41609 1077890) (L 45698 262208))) (N 74378 1237349 (N 74370 262208 (N 70282 133302 (L 45706 1237349) E) (L 74377 262208)) (N 78473 52294 (L 78466 52294) (L 78474 294460)))))
private def t2_12 : DistTree := (N 578 1000870 (N 9 865911 (L 2 865911) (L 10 4764168)) (N 649 11226962 (L 642 11226962) (L 650 26853672)))

theorem a_2 : OMA.S_oeis_a179967.a 2 = 88422296 := by
  have h0 := evalTree_init 2
  have c0 : treeStepCheck 2 0 (L 0 1) t2_1 = true := by decide +kernel
  have h1 := evalTree_of_treeStepCheck 2 0 (L 0 1) t2_1 h0 c0
  have c1 : treeStepCheck 2 1 t2_1 t2_2 = true := by decide +kernel
  have h2 := evalTree_of_treeStepCheck 2 1 t2_1 t2_2 h1 c1
  have c2 : treeStepCheck 2 2 t2_2 t2_3 = true := by decide +kernel
  have h3 := evalTree_of_treeStepCheck 2 2 t2_2 t2_3 h2 c2
  have c3 : treeStepCheck 2 3 t2_3 t2_4 = true := by decide +kernel
  have h4 := evalTree_of_treeStepCheck 2 3 t2_3 t2_4 h3 c3
  have c4 : treeStepCheck 2 4 t2_4 t2_5 = true := by decide +kernel
  have h5 := evalTree_of_treeStepCheck 2 4 t2_4 t2_5 h4 c4
  have c5 : treeStepCheck 2 5 t2_5 t2_6 = true := by decide +kernel
  have h6 := evalTree_of_treeStepCheck 2 5 t2_5 t2_6 h5 c5
  have c6 : treeStepCheck 2 6 t2_6 t2_7 = true := by decide +kernel
  have h7 := evalTree_of_treeStepCheck 2 6 t2_6 t2_7 h6 c6
  have c7 : treeStepCheck 2 7 t2_7 t2_8 = true := by decide +kernel
  have h8 := evalTree_of_treeStepCheck 2 7 t2_7 t2_8 h7 c7
  have c8 : treeStepCheck 2 8 t2_8 t2_9 = true := by decide +kernel
  have h9 := evalTree_of_treeStepCheck 2 8 t2_8 t2_9 h8 c8
  have c9 : treeStepCheck 2 9 t2_9 t2_10 = true := by decide +kernel
  have h10 := evalTree_of_treeStepCheck 2 9 t2_9 t2_10 h9 c9
  have c10 : treeStepCheck 2 10 t2_10 t2_11 = true := by decide +kernel
  have h11 := evalTree_of_treeStepCheck 2 10 t2_10 t2_11 h10 c10
  have c11 : treeStepCheck 2 11 t2_11 t2_12 = true := by decide +kernel
  have h12 := evalTree_of_treeStepCheck 2 11 t2_11 t2_12 h11 c11
  have c12 : treeStepCheck 2 12 t2_12 (L 1 88422296) = true := by decide +kernel
  have h13 := evalTree_of_treeStepCheck 2 12 t2_12 (L 1 88422296) h12 c12
  exact a_eq_of_final_tree 2 88422296 h13

end CaseN2
/-! ### Exact Checkpointed Tree DP Verification for n = 3 (a 3 = 1634227958) -/

section CaseN3

private def t3_1 : DistTree := (L 37 1)
private def t3_2 : DistTree := (L 2396 1)
private def t3_3 : DistTree := (L 153363 1)
private def t3_4 : DistTree := (L 9815242 1)
private def t3_5 : DistTree := (N 9028810 1 (L 7418698 1) (L 628175498 1))
private def t3_6 : DistTree := (N 9020618 1 (N 6894410 1 (N 107722 1 (L 78602 1) (L 5034762 1)) (N 7680650 1 (L 7418506 2) (L 8991498 1))) (N 625787530 1 (N 474796682 2 (L 9515658 1) (L 577843850 2)) (N 40203231882 1 (L 627651210 1) E)))
private def t3_7 : DistTree := (N 9020554 1 (N 5030538 8 (N 86666 1 (N 74506 2 (N 49866 2 (N 1162 1 (L 714 1) E) (L 53962 1)) (N 78474 4 (L 74570 1) (L 82570 3))) (N 140426 1 (N 111242 3 (N 107658 2 (L 107210 2) E) (L 139978 1)) (N 3457738 1 (L 144010 1) (L 4772618 1)))) (N 7385738 4 (N 6890314 1 (N 5554826 1 (N 5296778 2 (L 5034634 4) E) (L 6869706 1)) (N 6902410 1 (L 6894218 8) (L 7131786 2))) (N 8987402 1 (N 7676554 1 (N 7647882 1 (L 7414410 4) E) (L 8962762 1)) (N 8995466 2 (L 8991370 4) (L 9020106 1))))) (N 577839754 2 (N 441242250 4 (N 9511562 1 (N 9282186 1 (N 9224842 1 (L 9024138 2) E) (L 9482890 1)) (N 9773706 1 (L 9745034 1) (L 322224778 4))) (N 491561610 2 (N 474784394 6 (N 474534538 2 (L 473215626 2) E) (L 475308682 1)) (N 577319562 4 (L 575455882 4) (L 577811082 2)))) (N 627876490 1 (N 625779338 2 (N 623948426 1 (N 609002122 2 (L 594584202 1) E) (L 625525386 1)) (N 627618442 1 (L 626041482 1) (L 627647114 1))) (N 40169677450 2 (N 36982006410 3 (L 30386987658 3) (L 40050401930 2)) (N 40202969738 1 (L 40201134730 1) (L 2573006840458 1))))))
private def t3_8 : DistTree := (N 221295242 8 (N 5034634 20 (N 107338 5 (N 53898 8 (N 1162 16 (N 714 16 (N 650 8 (L 10 2) E) (N 842 3 (L 778 7) E)) (N 45706 32 (N 2186 3 (L 1674 7) E) (N 49866 20 (L 49802 16) E))) (N 78474 32 (N 74378 32 (N 54026 5 (L 53962 12) E) (N 74570 12 (L 74506 20) E)) (N 107146 16 (N 86666 4 (L 82570 10) E) (L 107210 20)))) (N 148106 2 (N 139978 12 (N 115338 8 (N 111242 10 (L 107658 20) E) (N 139914 8 (L 119434 2) E)) (N 140938 5 (N 140426 12 (L 140042 5) E) (L 144010 4))) (N 4768394 24 (N 3453578 16 (N 3191434 24 (L 152202 2) E) (N 3457738 9 (L 3457674 8) E)) (N 5022346 36 (N 4772618 9 (L 4772490 16) E) (L 5030538 32))))) (N 8962698 8 (N 6902410 3 (N 6869642 8 (N 5546634 8 (N 5296778 5 (L 5284490 16) E) (N 6861450 24 (L 5554826 3) E)) (N 6890314 9 (N 6890122 24 (L 6869706 9) E) (L 6894218 32))) (N 7414410 19 (N 7381642 12 (N 7131786 5 (L 7119498 16) E) (N 7393930 5 (L 7385738 19) E)) (N 7676554 4 (N 7647882 4 (L 7643786 4) E) (L 8958602 16)))) (N 9216650 8 (N 9020042 8 (N 8987402 9 (N 8987274 16 (L 8962762 9) E) (N 8995466 5 (L 8991370 20) E)) (N 9024138 5 (N 9020554 9 (L 9020106 9) E) (L 9028234 5))) (N 9740938 4 (N 9478794 4 (N 9282186 3 (L 9224842 3) E) (N 9511562 4 (L 9482890 4) E)) (N 9773706 7 (N 9749130 3 (L 9745034 7) E) (L 9806474 3)))))) (N 625517194 8 (N 491561610 4 (N 441754250 4 (N 355508874 4 (N 322216586 18 (N 321954442 27 (L 305447562 8) E) (N 338993802 6 (L 322224778 13) E)) (N 441229962 27 (N 440980106 8 (L 439661194 8) E) (L 441242250 13))) (N 474534538 8 (N 473211530 6 (N 472687242 18 (L 456434314 6) E) (N 474522250 18 (L 473215626 8) E)) (N 489464458 4 (N 475308682 2 (L 474784394 18) E) (L 491299466 4)))) (N 577811082 8 (N 577286794 8 (N 575447690 18 (N 575193738 8 (L 573616778 8) E) (N 575709834 6 (L 575455882 13) E)) (N 577544842 6 (N 577319562 13 (L 577315466 8) E) (L 577806986 6))) (N 608739978 4 (N 594059914 4 (N 590389898 4 (L 577839754 8) E) (N 606904970 4 (L 594584202 2) E)) (N 623944330 4 (N 623682186 8 (L 609002122 4) E) (L 623948426 5))))) (N 38053388938 2 (N 30285800074 6 (N 627647114 5 (N 626041482 2 (N 625779338 8 (L 625525386 5) E) (N 627618442 5 (L 627614346 4) E)) (N 20622385802 9 (N 628138634 2 (L 627876490 2) E) (L 28239504010 9))) (N 36829176458 9 (N 30386987658 7 (N 30386201226 12 (L 30370210442 6) E) (N 31459943050 3 (L 30419755658 2) E)) (N 36981744266 6 (N 36979909258 6 (L 36948451978 9) E) (L 36982006410 7)))) (N 40200872586 2 (N 40066654858 2 (N 40033624714 4 (N 39932699274 4 (L 38976135818 3) E) (N 40050401930 5 (L 40049877642 6) E)) (N 40169677450 5 (N 40169415306 4 (L 40167580298 4) E) (L 40184095370 2))) (N 2570859356810 3 (N 1944767210122 4 (N 40202969738 3 (L 40201134730 3) E) (N 2563225723530 3 (L 2366848410250 4) E)) (N 2573006840458 2 (N 2572990063242 2 (L 2572872622730 2) E) (L 164672437789322 1)))))))
private def t3_9 : DistTree := (N 9806538 5 (N 144138 5 (N 54027 5 (N 1675 10 (N 779 10 (N 26 3 (N 12 3 (N 11 7 (L 10 48) E) (N 18 7 (L 13 2) E)) (N 714 184 (N 650 320 (L 34 2) E) (L 778 100))) (N 1165 7 (N 844 3 (N 843 7 (L 842 64) E) (N 1164 10 (L 1162 184) E)) (N 1354 7 (N 1290 9 (L 1226 16) E) (L 1674 100)))) (N 2250 7 (N 2186 64 (N 1738 9 (N 1682 10 (L 1677 3) E) (N 1866 3 (L 1802 4) E)) (N 2194 7 (N 2188 3 (L 2187 7) E) (L 2202 3))) (N 49802 336 (N 41610 216 (N 2378 2 (L 2314 3) E) (L 45706 536)) (N 53962 112 (N 53898 224 (L 49866 152) E) (L 54026 60))))) (N 115338 80 (N 86794 5 (N 78602 20 (N 74570 112 (N 74506 152 (L 74378 536) E) (N 78474 224 (L 74572 5) E)) (N 82762 4 (N 82570 82 (L 78666 16) E) (L 86666 56))) (N 107661 5 (N 107338 60 (N 107210 152 (L 107146 336) E) (N 107658 152 (L 107339 5) E)) (N 111242 82 (N 107850 5 (L 107722 20) E) (L 111434 4)))) (N 140426 112 (N 119946 5 (N 115850 12 (N 115530 4 (L 115402 12) E) (N 119498 5 (L 119434 32) E)) (N 140042 60 (N 139978 112 (L 139914 224) E) (L 140043 5))) (N 140939 5 (N 140554 4 (N 140490 16 (L 140428 5) E) (L 140938 60)) (N 141066 4 (N 141002 4 (L 140946 5) E) (L 144010 56)))))) (N 7393994 6 (N 5030538 170 (N 3187338 162 (N 152266 7 (N 148170 5 (N 148106 32 (L 145034 5) E) (N 152202 40 (L 148618 5) E)) (N 153226 3 (N 152714 7 (L 152330 3) E) (L 2925194 243))) (N 4760202 243 (N 3453578 232 (N 3449482 108 (L 3191434 312) E) (N 3457738 59 (L 3457674 144) E)) (N 4772618 59 (N 4772490 232 (L 4768394 312) E) (L 5022346 432)))) (N 6890122 312 (N 5554826 29 (N 5284490 125 (N 5034762 10 (L 5034634 131) E) (N 5546634 80 (L 5296778 32) E)) (N 6869642 144 (N 6861450 312 (L 6857354 162) E) (L 6869706 59))) (N 7119498 125 (N 6894410 10 (N 6894218 170 (L 6890314 59) E) (L 6902410 29)) (N 7385738 113 (N 7381642 192 (L 7131786 32) E) (L 7393930 47))))) (N 9024138 32 (N 8962698 144 (N 7647882 31 (N 7418506 12 (N 7414602 6 (L 7414410 113) E) (N 7643786 52 (L 7426698 3) E)) (N 8954506 108 (N 7680650 5 (L 7676554 31) E) (L 8958602 232))) (N 8995466 32 (N 8987402 59 (N 8987274 232 (L 8962762 59) E) (N 8991498 10 (L 8991370 131) E)) (N 9020554 59 (N 9020106 59 (L 9020042 144) E) (L 9020618 10)))) (N 9515658 5 (N 9282186 29 (N 9028746 6 (N 9028298 6 (L 9028234 47) E) (N 9224842 29 (L 9216650 80) E)) (N 9482890 31 (N 9478794 52 (L 9290378 3) E) (L 9511562 31))) (N 9773706 66 (N 9749130 36 (N 9745034 66 (L 9740938 96) E) (L 9749194 5)) (N 9781898 2 (N 9777802 8 (L 9773834 5) E) (L 9806474 36))))))) (N 20605084298 64 (N 573612682 54 (N 440967818 108 (N 321430154 144 (N 221291146 54 (N 9814666 2 (N 9810570 2 (L 9806986 5) E) (N 221029002 81 (L 204251786 108) E)) (N 305439370 81 (N 305177226 108 (L 221295242 96) E) (L 305447562 96))) (N 354984586 27 (N 322224778 64 (N 322216586 180 (L 321954442 237) E) (N 338993802 40 (L 338207370 45) E)) (N 439657098 54 (N 439132810 108 (L 355508874 33) E) (L 439661194 96)))) (N 474522250 169 (N 456434314 40 (N 441242250 64 (N 441229962 237 (L 440980106 96) E) (N 455647882 45 (L 441754250 33) E)) (N 473211530 80 (N 472687242 169 (L 472425098 72) E) (L 473215626 43))) (N 489202314 18 (N 474796682 6 (N 474784394 78 (L 474534538 43) E) (L 475308682 14)) (N 491561610 22 (N 491299466 35 (L 489464458 35) E) (L 573350538 81))))) (N 608739978 35 (N 577544842 40 (N 575709834 40 (N 575193738 96 (N 575185546 81 (L 573616778 96) E) (N 575455882 64 (L 575447690 180) E)) (N 577315466 96 (N 577286794 96 (L 577282698 54) E) (L 577319562 64))) (N 590389898 33 (N 577839754 43 (N 577811082 43 (L 577806986 80) E) (N 589865610 27 (L 577843850 6) E)) (N 606642826 18 (N 594584202 14 (L 594059914 33) E) (L 606904970 35)))) (N 627614346 60 (N 625517194 96 (N 623682186 96 (N 623420042 36 (L 609002122 22) E) (N 623948426 34 (L 623944330 60) E)) (N 625787530 5 (N 625779338 50 (L 625525386 34) E) (L 626041482 12))) (N 628138634 18 (N 627651210 5 (N 627647114 34 (L 627618442 34) E) (L 627876490 12)) (N 14162895498 27 (N 628171402 3 (L 628142730 3) E) (L 19548643978 27)))))) (N 39932699274 39 (N 36711473802 27 (N 30251983498 48 (N 28222726794 27 (N 21695603338 12 (N 20622385802 71 (L 20621861514 48) E) (N 28138316426 27 (L 22752567946 9) E)) (N 28272272010 9 (N 28239504010 71 (L 28238717578 64) E) (L 29211796106 12))) (N 30386987658 29 (N 30369424010 48 (N 30285800074 51 (L 30285537930 24) E) (N 30386201226 88 (L 30370210442 51) E)) (N 31443165834 9 (N 31325725322 9 (L 30419755658 13) E) (L 31459943050 19)))) (N 36981744266 51 (N 36948189834 27 (N 36829176458 71 (N 36828652170 48 (L 36812399242 27) E) (N 36946354826 27 (L 36845429386 12) E)) (N 36979647114 24 (N 36962869898 12 (L 36948451978 71) E) (L 36979909258 51))) (N 38841918090 9 (N 38019834506 9 (N 37784953482 9 (L 36982006410 29) E) (L 38053388938 13)) (N 39915659914 27 (N 38976135818 19 (L 38959358602 9) E) (L 39932437130 18))))) (N 2013436355210 4 (N 40200872586 24 (N 40167318154 18 (N 40049877642 54 (N 40033624714 39 (L 40033100426 27) E) (N 40066654858 12 (L 40050401930 24) E)) (N 40169677450 24 (N 40169415306 39 (L 40167580298 39) E) (L 40184095370 12))) (N 1938291204746 12 (N 40203231882 2 (N 40202969738 16 (L 40201134730 16) E) (N 1807328256650 16 (L 1319832691338 16) E)) (N 1944767210122 26 (N 1944716878474 20 (L 1943693468298 12) E) (L 1946864362122 3)))) (N 2563225723530 21 (N 2435416892042 3 (N 2366714192522 12 (N 2364700926602 16 (L 2357067293322 16) E) (N 2366848410250 26 (L 2366831633034 12) E)) (N 2562151981706 9 (N 2555692753546 9 (L 2494472692362 4) E) (L 2563192169098 12))) (N 2571782103690 3 (N 2570842579594 9 (N 2570725139082 9 (L 2564265910922 3) E) (L 2570859356810 21)) (N 2572990063242 15 (N 2572872622730 15 (L 2572855845514 6) E) (L 2573006840458 8))))))))
private def t3_10 : DistTree := (N 9020106 597 (N 115850 173 (N 2196 3 (N 1229 4 (N 36 2 (N 21 3 (N 13 55 (N 11 110 (L 10 1008) (L 12 71)) (N 20 3 (L 18 110) E)) (N 29 2 (N 27 3 (L 26 71) E) (N 35 3 (L 34 55) E))) (N 844 78 (N 779 139 (N 714 2288 (L 650 6032) (L 778 1584)) (N 843 119 (L 842 1208) E)) (N 1165 119 (N 1164 139 (L 1162 2288) E) (N 1228 4 (L 1226 184) E)))) (N 1802 94 (N 1677 78 (N 1356 3 (N 1293 3 (L 1290 144) (L 1354 120)) (N 1675 139 (L 1674 1584) E)) (N 1685 3 (N 1683 4 (L 1682 139) E) (N 1741 3 (L 1738 144) E))) (N 1874 3 (N 1810 3 (N 1805 2 (L 1803 3) E) (N 1867 3 (L 1866 78) E)) (N 2188 78 (N 2187 119 (L 2186 1208) E) (N 2195 4 (L 2194 119) E))))) (N 74570 1312 (N 2386 3 (N 2314 78 (N 2250 120 (N 2203 3 (L 2202 78) (L 2204 2)) (N 2266 3 (L 2252 3) E)) (N 2378 62 (N 2322 3 (L 2315 3) E) (N 2380 2 (L 2379 3) E))) (N 53898 3776 (N 45706 6944 (N 41610 6966 (L 2394 2) E) (N 49866 1600 (L 49802 4992) E)) (N 54027 74 (N 54026 912 (L 53962 1312) E) (N 74506 1600 (L 74378 6944) E)))) (N 107339 74 (N 82762 79 (N 78666 196 (N 78474 2080 (L 74572 74) (L 78602 224)) (N 82570 842 (L 78668 4) E)) (N 107146 4992 (N 86794 75 (L 86666 660) E) (N 107338 912 (L 107210 1600) E))) (N 111242 842 (N 107722 224 (N 107661 74 (L 107658 1600) E) (N 107850 75 (L 107725 4) E)) (N 115402 173 (N 115338 1120 (L 111434 79) E) (N 115531 3 (L 115530 101) E)))))) (N 3449482 2997 (N 144010 660 (N 140428 74 (N 120010 4 (N 119434 464 (N 115914 4 (L 115853 3) (L 116042 3)) (N 119946 74 (L 119498 74) E)) (N 140042 912 (N 139978 1312 (L 139914 3776) E) (N 140426 1312 (L 140043 74) E))) (N 140946 74 (N 140554 79 (N 140492 4 (L 140490 196) E) (N 140939 74 (L 140938 912) E)) (N 141066 101 (N 141002 79 (L 140947 4) E) (N 141074 3 (L 141067 3) E)))) (N 152716 3 (N 148682 4 (N 148106 464 (N 145034 75 (L 144138 75) (L 145162 3)) (N 148618 74 (L 148170 74) E)) (N 152330 85 (N 152266 129 (L 152202 704) E) (N 152714 129 (L 152331 3) E))) (N 153290 3 (N 153226 85 (N 152842 3 (L 152778 4) E) (N 153234 3 (L 153227 3) E)) (N 2925194 5373 (N 2663050 1728 (L 153354 2) E) (N 3191434 3417 (L 3187338 3969) E))))) (N 7119498 1288 (N 5296778 321 (N 4772618 597 (N 4760202 5373 (N 3457674 1986 (L 3453578 2761) (L 3457738 597)) (N 4772490 2761 (L 4768394 3417) E)) (N 5034634 1165 (N 5030538 1387 (L 5022346 4374) E) (N 5284490 1288 (L 5034762 118) E))) (N 6869706 597 (N 6857354 3969 (N 5554826 301 (L 5546634 956) E) (N 6869642 1986 (L 6861450 3417) E)) (N 6894218 1387 (N 6890314 597 (L 6890122 3417) E) (N 6902410 301 (L 6894410 118) E)))) (N 7676554 304 (N 7414602 91 (N 7393930 634 (N 7381642 2460 (L 7131786 321) (L 7385738 1074)) (N 7414410 1074 (L 7393994 91) E)) (N 7426698 46 (N 7418698 4 (L 7418506 132) E) (N 7647882 304 (L 7643786 703) E))) (N 8987274 2761 (N 8958602 2761 (N 8954506 2997 (L 7680650 59) E) (N 8962762 597 (L 8962698 1986) E)) (N 8991498 118 (N 8991370 1165 (L 8987402 597) E) (N 9020042 1986 (L 8995466 321) E))))))) (N 609002122 172 (N 355508874 343 (N 9806538 79 (N 9482890 304 (N 9028810 4 (N 9028234 634 (N 9020618 118 (L 9020554 597) (L 9024138 321)) (N 9028746 91 (L 9028298 91) E)) (N 9282186 301 (N 9224842 301 (L 9216650 956) E) (N 9478794 703 (L 9290378 46) E))) (N 9773706 742 (N 9745034 742 (N 9515658 59 (L 9511562 304) (L 9740938 1512)) (N 9749194 79 (L 9749130 520) E)) (N 9777930 4 (N 9777802 104 (L 9773834 79) E) (N 9806474 520 (L 9781898 42) E)))) (N 221295242 989 (N 187212426 1024 (N 9814666 54 (N 9807050 4 (L 9806986 79) (L 9810570 42)) (N 9815178 3 (L 9814730 3) E)) (N 220766858 576 (N 204251786 2052 (L 203989642 768) E) (N 221291146 1215 (L 221029002 1647) E))) (N 321954442 2076 (N 305439370 1647 (N 305177226 2052 (L 304652938 1024) E) (N 321430154 2592 (L 305447562 989) E)) (N 338207370 641 (N 322224778 509 (L 322216586 1705) E) (N 354984586 453 (L 338993802 383) E))))) (N 573088394 576 (N 472687242 1623 (N 441229962 2076 (N 439661194 989 (N 439132810 2052 (L 438870666 768) (L 439657098 1215)) (N 440980106 989 (L 440967818 2052) E)) (N 455647882 641 (N 441754250 343 (L 441242250 509) E) (N 472425098 1512 (L 456434314 383) E))) (N 474796682 69 (N 474522250 1623 (N 473215626 396 (L 473211530 966) E) (N 474784394 588 (L 474534538 396) E)) (N 489464458 350 (N 489202314 342 (L 475308682 133) E) (N 491561610 172 (L 491299466 350) E)))) (N 577544842 383 (N 575455882 509 (N 575185546 1647 (N 573612682 1215 (L 573350538 1647) (L 573616778 989)) (N 575447690 1705 (L 575193738 989) E)) (N 577286794 989 (N 577282698 1215 (L 575709834 383) E) (N 577319562 509 (L 577315466 989) E))) (N 590389898 343 (N 577839754 396 (N 577811082 396 (L 577806986 966) E) (N 589865610 453 (L 577843850 69) E)) (N 606642826 342 (N 594584202 133 (L 594059914 343) E) (N 608739978 350 (L 606904970 350) E)))))) (N 30386201226 696 (N 19548643978 486 (N 627651210 62 (N 625779338 430 (N 623948426 333 (N 623682186 1081 (L 623420042 918) (L 623944330 783)) (N 625525386 333 (L 625517194 1081) E)) (N 627614346 783 (N 626041482 119 (L 625787530 62) E) (N 627647114 333 (L 627618442 333) E))) (N 13072114314 320 (N 628142730 48 (N 628138634 236 (L 627876490 119) E) (N 628175498 2 (L 628171402 48) E)) (N 14162895498 486 (N 14162633354 192 (L 14145856138 256) E) (N 19548119690 256 (L 19531342474 320) E)))) (N 28222726794 486 (N 22719013514 64 (N 20622385802 592 (N 20605084298 968 (L 20571529866 400) (L 20621861514 784)) (N 21695603338 157 (L 21645271690 96) E)) (N 28138054282 192 (N 28104499850 320 (L 22752567946 134) E) (N 28221940362 320 (L 28138316426 486) E))) (N 30235206282 240 (N 28272272010 134 (N 28239504010 592 (L 28238717578 968) E) (N 29211796106 157 (L 29161464458 96) E)) (N 30285800074 465 (N 30285537930 459 (L 30251983498 765) E) (N 30370210442 465 (L 30369424010 765) E))))) (N 37784953482 134 (N 36829176458 592 (N 36694434442 256 (N 31325725322 137 (N 30419755658 120 (L 30386987658 214) (L 31308948106 48)) (N 31459943050 155 (L 31443165834 137) E)) (N 36811874954 256 (N 36711473802 486 (L 36711211658 192) E) (N 36828652170 784 (L 36812399242 486) E))) (N 36962869898 157 (N 36946354826 486 (N 36946092682 192 (L 36845429386 157) E) (N 36948451978 592 (L 36948189834 486) E)) (N 36981744266 465 (N 36979909258 465 (L 36979647114 459) E) (N 37751399050 64 (L 36982006410 214) E)))) (N 40049877642 488 (N 39898882698 144 (N 38841918090 137 (N 38053388938 120 (L 38019834506 134) (L 38825140874 48)) (N 38976135818 155 (L 38959358602 137) E)) (N 39932699274 383 (N 39932437130 369 (L 39915659914 498) E) (N 40033624714 383 (L 40033100426 498) E))) (N 40169677450 186 (N 40167318154 369 (N 40066654858 110 (L 40050401930 186) E) (N 40169415306 383 (L 40167580298 383) E)) (N 40201134730 145 (N 40200872586 278 (L 40184095370 110) E) (N 40203231882 24 (L 40202969738 145) E))))))))
private def t3_11 : DistTree := (N 4768394 41970 (N 78474 23616 (N 1810 88 (N 1162 29876 (N 34 1118 (N 20 78 (N 12 1327 (N 11 1723 (L 10 16640) E) (N 18 1723 (L 13 1118) E)) (N 27 78 (N 26 1327 (L 21 71) E) (L 29 55))) (N 778 23180 (N 650 101508 (N 36 55 (L 35 71) E) (L 714 29876)) (N 843 1867 (N 842 19112 (L 779 2126) E) (L 844 1447)))) (N 1675 2126 (N 1290 2140 (N 1226 2586 (N 1165 1867 (L 1164 2126) E) (N 1229 97 (L 1228 104) E)) (N 1356 81 (N 1354 1866 (L 1293 81) E) (L 1674 23180))) (N 1738 2140 (N 1683 104 (N 1682 2126 (L 1677 1447) E) (L 1685 81)) (N 1803 88 (N 1802 1666 (L 1741 81) E) (L 1805 65))))) (N 2322 81 (N 2196 81 (N 2186 19112 (N 1867 81 (N 1866 1450 (L 1813 2) E) (N 1875 2 (L 1874 81) E)) (N 2194 1867 (N 2188 1447 (L 2187 1867) E) (L 2195 97))) (N 2252 81 (N 2204 65 (N 2203 81 (L 2202 1447) E) (L 2250 1866)) (N 2314 1450 (N 2268 2 (L 2266 81) E) (L 2315 81)))) (N 49802 73262 (N 2388 2 (N 2379 74 (N 2378 1228 (L 2323 2) E) (N 2386 74 (L 2380 58) E)) (N 41610 143694 (N 2395 2 (L 2394 58) E) (L 45706 93418))) (N 54027 1140 (N 53962 16692 (N 53898 59778 (L 49866 19416) E) (L 54026 13004)) (N 74570 16692 (N 74506 19416 (L 74378 93418) E) (L 74572 1140)))))) (N 140939 1140 (N 115530 1799 (N 107339 1140 (N 86666 8416 (N 78668 107 (N 78666 2763 (L 78602 3087) E) (N 82762 1154 (L 82570 10066) E)) (N 107210 19416 (N 107146 73262 (L 86794 1139) E) (L 107338 13004))) (N 107850 1139 (N 107722 3087 (N 107661 1140 (L 107658 19416) E) (L 107725 107)) (N 115338 15216 (N 111434 1154 (L 111242 10066) E) (L 115402 2563)))) (N 139914 59778 (N 116042 91 (N 115853 91 (N 115850 2563 (L 115531 91) E) (N 115917 2 (L 115914 114) E)) (N 119946 1143 (N 119498 1143 (L 119434 6596) E) (L 120010 107))) (N 140428 1140 (N 140043 1140 (N 140042 13004 (L 139978 16692) E) (L 140426 16692)) (N 140554 1154 (N 140492 107 (L 140490 2763) E) (L 140938 13004))))) (N 152716 84 (N 145162 91 (N 141074 91 (N 141002 1154 (N 140947 107 (L 140946 1140) E) (N 141067 91 (L 141066 1799) E)) (N 144138 1139 (N 144010 8416 (L 141075 2) E) (L 145034 1139))) (N 152202 10792 (N 148618 1143 (N 148170 1143 (L 148106 6596) E) (L 148682 107)) (N 152331 84 (N 152330 1570 (L 152266 2010) E) (L 152714 2010)))) (N 153362 2 (N 153234 84 (N 152842 84 (N 152780 2 (L 152778 100) E) (N 153227 84 (L 153226 1570) E)) (N 153354 68 (N 153290 84 (L 153235 2) E) (L 153355 2))) (N 3449482 57645 (N 3187338 71172 (N 2925194 89964 (L 2663050 63872) E) (L 3191434 41970)) (N 3457738 7125 (N 3457674 27994 (L 3453578 35630) E) (L 4760202 89964))))))) (N 221029002 26228 (N 8991498 1637 (N 7131786 3747 (N 6857354 71172 (N 5034762 1637 (N 5022346 50886 (N 4772618 7125 (L 4772490 35630) E) (N 5034634 13014 (L 5030538 14916) E)) (N 5546634 12190 (N 5296778 3747 (L 5284490 15138) E) (L 5554826 3599))) (N 6890314 7125 (N 6869706 7125 (N 6869642 27994 (L 6861450 41970) E) (L 6890122 41970)) (N 6902410 3599 (N 6894410 1637 (L 6894218 14916) E) (L 7119498 15138)))) (N 7647882 3619 (N 7414602 1365 (N 7393930 8454 (N 7385738 12338 (L 7381642 33054) E) (N 7414410 12338 (L 7393994 1365) E)) (N 7426698 682 (N 7418698 117 (L 7418506 1804) E) (L 7643786 9684))) (N 8962698 27994 (N 8954506 57645 (N 7680650 820 (L 7676554 3619) E) (L 8958602 35630)) (N 8987402 7125 (N 8987274 35630 (L 8962762 7125) E) (L 8991370 13014))))) (N 9749130 7256 (N 9216650 12190 (N 9024138 3747 (N 9020106 7125 (N 9020042 27994 (L 8995466 3747) E) (N 9020618 1637 (L 9020554 7125) E)) (N 9028746 1365 (N 9028298 1365 (L 9028234 8454) E) (L 9028810 117))) (N 9482890 3619 (N 9290378 682 (N 9282186 3599 (L 9224842 3599) E) (L 9478794 9684)) (N 9740938 22934 (N 9515658 820 (L 9511562 3619) E) (L 9745034 9258)))) (N 9810570 616 (N 9781898 616 (N 9773834 1218 (N 9773706 9258 (L 9749194 1218) E) (N 9777930 110 (L 9777802 1470) E)) (N 9806986 1218 (N 9806538 1218 (L 9806474 7256) E) (L 9807050 110))) (N 170435210 8000 (N 9815178 94 (N 9814730 94 (L 9814666 966) E) (L 9815242 2)) (N 204251786 31152 (N 203989642 24320 (L 187212426 30528) E) (L 220766858 19584)))))) (N 573616778 11786 (N 441229962 22335 (N 338207370 8960 (N 305447562 11786 (N 304652938 30528 (N 221295242 11786 (L 221291146 20760) E) (N 305439370 26228 (L 305177226 31152) E)) (N 322216586 19173 (N 321954442 22335 (L 321430154 37632) E) (L 322224778 5415))) (N 439132810 31152 (N 355508874 4045 (N 354984586 6948 (L 338993802 4334) E) (L 438870666 24320)) (N 440967818 31152 (N 439661194 11786 (L 439657098 20760) E) (L 440980106 11786)))) (N 474784394 6090 (N 472687242 18473 (N 455647882 8960 (N 441754250 4045 (L 441242250 5415) E) (N 472425098 24672 (L 456434314 4334) E)) (N 474522250 18473 (N 473215626 4495 (L 473211530 12529) E) (L 474534538 4495))) (N 491299466 4085 (N 489202314 5575 (N 475308682 1511 (L 474796682 952) E) (L 489464458 4085)) (N 573350538 26228 (N 573088394 19584 (L 491561610 1827) E) (L 573612682 20760))))) (N 608739978 4085 (N 577806986 12529 (N 577282698 20760 (N 575447690 19173 (N 575193738 11786 (L 575185546 26228) E) (N 575709834 4334 (L 575455882 5415) E)) (N 577319562 5415 (N 577315466 11786 (L 577286794 11786) E) (L 577544842 4334))) (N 590389898 4045 (N 577843850 952 (N 577839754 4495 (L 577811082 4495) E) (L 589865610 6948)) (N 606642826 5575 (N 594584202 1511 (L 594059914 4045) E) (L 606904970 4085)))) (N 626041482 1370 (N 623948426 3920 (N 623682186 13478 (N 623420042 16848 (L 609002122 1827) E) (L 623944330 10640)) (N 625779338 4740 (N 625525386 3920 (L 625517194 13478) E) (L 625787530 866))) (N 627876490 1370 (N 627647114 3920 (N 627618442 3920 (L 627614346 10640) E) (L 627651210 866)) (N 628171402 724 (N 628142730 724 (L 628138634 3100) E) (L 628175498 60))))))))
private def t3_12 : DistTree := (N 103626 1983 (N 1681 1528 (N 778 342167 (N 27 1447 (N 12 20979 (N 9 18363 (N 3 1327 (L 2 18363) (L 4 1118)) (N 11 25306 (L 10 262768) E)) (N 20 1447 (N 18 25306 (L 17 1327) E) (N 26 20979 (L 25 1118) E))) (N 708 1528 (N 649 295230 (N 643 27536 (L 642 295230) (L 644 22943)) (N 706 27446 (L 650 1656740) E)) (N 770 22845 (N 714 413347 (L 713 27446) E) (N 777 22845 (L 771 1528) E)))) (N 1228 1890 (N 1162 413347 (N 1154 27446 (N 1098 27536 (L 779 30581) (L 1100 1528)) (N 1161 27446 (L 1156 1528) E)) (N 1220 65 (N 1218 1754 (L 1164 30581) E) (N 1226 35558 (L 1225 1754) E))) (N 1619 65 (N 1610 22943 (N 1289 1531 (L 1282 1531) (L 1290 30869)) (N 1618 1528 (L 1611 1528) E)) (N 1673 22845 (N 1667 1528 (L 1666 22845) E) (N 1675 30581 (L 1674 342167) E))))) (N 49858 16437 (N 41602 945404 (N 1795 58 (N 1737 1531 (N 1683 1890 (L 1682 30581) (L 1730 1531)) (N 1794 1302 (L 1738 30869) E)) (N 1803 1654 (N 1802 25604 (L 1801 1302) E) (N 1810 1654 (L 1809 58) E))) (N 45705 227991 (N 41610 2691132 (N 41604 95925 (L 41603 115181) (L 41609 945404)) (N 45700 16545 (L 45698 227991) E)) (N 49795 16530 (N 49794 189227 (L 45706 1336650) E) (N 49802 1107191 (L 49801 189227) E)))) (N 78468 1983 (N 74377 227991 (N 70410 16530 (N 49866 257622 (L 49865 16437) (L 70282 115181)) (N 74372 16545 (L 74370 227991) E)) (N 74505 16437 (N 74498 16437 (L 74378 1336650) E) (N 78466 38235 (L 74506 257622) E))) (N 82562 16728 (N 78594 1981 (N 78474 300636 (L 78473 38235) E) (N 78602 42122 (L 78601 1981) E)) (N 103050 95925 (N 82570 132577 (L 82569 16728) E) (N 103562 16545 (L 103114 16545) E)))))) (N 4760196 47628 (N 115842 1738 (N 107721 1981 (N 107210 257622 (N 107146 1107191 (N 107139 16530 (L 107138 189227) (L 107145 189227)) (N 107209 16437 (L 107202 16437) E)) (N 107657 16437 (N 107650 16437 (L 107594 16530) E) (N 107714 1981 (L 107658 257622) E))) (N 115337 27714 (N 111242 132577 (N 111234 16728 (L 107722 42122) (L 111241 16728)) (N 115331 1740 (L 115330 27714) E)) (N 115401 1738 (N 115394 1738 (L 115338 214608) E) (N 115786 1740 (L 115402 36456) E)))) (N 2925193 498612 (N 2663043 170028 (N 115913 70 (N 115850 36456 (L 115849 1738) (L 115906 70)) (N 2663042 1037894 (L 115914 2120) E)) (N 2663050 1588480 (N 2663049 1037894 (L 2663044 141919) E) (N 2925188 47628 (L 2925186 498612) E))) (N 3191426 93692 (N 3187331 47480 (N 3187330 413683 (L 2925194 1476455) E) (N 3187338 1224977 (L 3187337 413683) E)) (N 4498058 170028 (N 3191434 569169 (L 3191433 93692) E) (N 4760194 498612 (L 4506250 47480) E))))) (N 6861450 569169 (N 5284482 48787 (N 5022340 11301 (N 4768393 93692 (N 4760202 1476455 (L 4760201 498612) (L 4768386 93692)) (N 5022338 164460 (L 4768394 569169) E)) (N 5030530 22484 (N 5022346 665118 (L 5022345 164460) E) (N 5030538 184070 (L 5030537 22484) E))) (N 6857346 413683 (N 6599306 47628 (N 5284490 201139 (L 5284489 48787) (L 6595210 141919)) (N 6632074 11301 (L 6627978 47628) E)) (N 6857354 1224977 (N 6857353 413683 (L 6857347 47480) E) (N 6861449 93692 (L 6861442 93692) E)))) (N 7381641 118032 (N 6894218 184070 (N 6890122 569169 (N 6890114 93692 (L 6886026 47480) (L 6890121 93692)) (N 6894217 22484 (L 6894210 22484) E)) (N 7119498 201139 (N 7119497 48787 (L 7119490 48787) E) (N 7381635 9802 (L 7381634 118032) E))) (N 7414402 19508 (N 7385737 19508 (N 7385730 19508 (L 7381642 473220) E) (N 7410314 9802 (L 7385738 158404) E)) (N 7418498 2216 (N 7414410 158404 (L 7414409 19508) E) (N 7418506 24512 (L 7418505 2216) E)))))))
private def t3_13 : DistTree := (N 1225 56710 (N 649 9779247 (N 17 43824 (N 9 610750 (N 3 43824 (L 2 610750) E) (N 11 372748 (L 10 4140174) E)) (N 579 48844 (N 578 700424 (L 18 372748) E) (N 643 854241 (L 642 9779247) E))) (N 1098 854241 (N 713 848203 (N 706 848203 (L 650 27441264) E) (N 1090 48844 (L 714 6024150) E)) (N 1162 6024150 (N 1161 848203 (L 1154 848203) E) (L 1218 56710)))) (N 45706 20367104 (N 41609 32858928 (N 41539 484080 (N 41538 5686756 (L 1226 502128) E) (N 41603 3543248 (L 41602 32858928) E)) (N 45698 6956194 (N 45634 477844 (L 41610 49628658) E) (L 45705 6956194))) (N 74378 20367104 (N 74306 477844 (N 70282 3543248 (L 70274 484080) E) (N 74377 6956194 (L 74370 6956194) E)) (N 78473 1132192 (N 78466 1132192 (L 78402 62384) E) (L 78474 4155576)))))
private def t3_14 : DistTree := (N 578 36260742 (N 9 15140372 (L 2 15140372) (L 10 66930828)) (N 649 247892476 (L 642 247892476) (L 650 469019932)))

theorem a_3 : OMA.S_oeis_a179967.a 3 = 1634227958 := by
  have h0 := evalTree_init 3
  have c0 : treeStepCheck 3 0 (L 0 1) t3_1 = true := by decide +kernel
  have h1 := evalTree_of_treeStepCheck 3 0 (L 0 1) t3_1 h0 c0
  have c1 : treeStepCheck 3 1 t3_1 t3_2 = true := by decide +kernel
  have h2 := evalTree_of_treeStepCheck 3 1 t3_1 t3_2 h1 c1
  have c2 : treeStepCheck 3 2 t3_2 t3_3 = true := by decide +kernel
  have h3 := evalTree_of_treeStepCheck 3 2 t3_2 t3_3 h2 c2
  have c3 : treeStepCheck 3 3 t3_3 t3_4 = true := by decide +kernel
  have h4 := evalTree_of_treeStepCheck 3 3 t3_3 t3_4 h3 c3
  have c4 : treeStepCheck 3 4 t3_4 t3_5 = true := by decide +kernel
  have h5 := evalTree_of_treeStepCheck 3 4 t3_4 t3_5 h4 c4
  have c5 : treeStepCheck 3 5 t3_5 t3_6 = true := by decide +kernel
  have h6 := evalTree_of_treeStepCheck 3 5 t3_5 t3_6 h5 c5
  have c6 : treeStepCheck 3 6 t3_6 t3_7 = true := by decide +kernel
  have h7 := evalTree_of_treeStepCheck 3 6 t3_6 t3_7 h6 c6
  have c7 : treeStepCheck 3 7 t3_7 t3_8 = true := by decide +kernel
  have h8 := evalTree_of_treeStepCheck 3 7 t3_7 t3_8 h7 c7
  have c8 : treeStepCheck 3 8 t3_8 t3_9 = true := by decide +kernel
  have h9 := evalTree_of_treeStepCheck 3 8 t3_8 t3_9 h8 c8
  have c9 : treeStepCheck 3 9 t3_9 t3_10 = true := by decide +kernel
  have h10 := evalTree_of_treeStepCheck 3 9 t3_9 t3_10 h9 c9
  have c10 : treeStepCheck 3 10 t3_10 t3_11 = true := by decide +kernel
  have h11 := evalTree_of_treeStepCheck 3 10 t3_10 t3_11 h10 c10
  have c11 : treeStepCheck 3 11 t3_11 t3_12 = true := by decide +kernel
  have h12 := evalTree_of_treeStepCheck 3 11 t3_11 t3_12 h11 c11
  have c12 : treeStepCheck 3 12 t3_12 t3_13 = true := by decide +kernel
  have h13 := evalTree_of_treeStepCheck 3 12 t3_12 t3_13 h12 c12
  have c13 : treeStepCheck 3 13 t3_13 t3_14 = true := by decide +kernel
  have h14 := evalTree_of_treeStepCheck 3 13 t3_13 t3_14 h13 c13
  have c14 : treeStepCheck 3 14 t3_14 (L 1 1634227958) = true := by decide +kernel
  have h15 := evalTree_of_treeStepCheck 3 14 t3_14 (L 1 1634227958) h14 c14
  exact a_eq_of_final_tree 3 1634227958 h15

end CaseN3
end A179967TreeDP

theorem OMA.solution : OMA.R_oeis_a179967_R2.H1 :=
  ⟨A179967TreeDP.a_0, A179967TreeDP.a_1, A179967TreeDP.a_2, A179967TreeDP.a_3⟩
