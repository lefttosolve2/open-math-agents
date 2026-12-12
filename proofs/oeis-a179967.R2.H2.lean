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

/-! ## Fast Delay-Signature Schedule and Chunked Zero-Typeclass Balanced-Tree RLE Verifier -/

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
        · simp only [h3, ↓reduceIte]; omega
        · simp only [h3, ↓reduceIte]; omega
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

theorem remFlagCount_delayNoEarlierNbr (n s : ℕ) :
    remFlagCount (delayNoEarlierNbr n) (2 * n + 9) s = n + 1 - s := by
  unfold remFlagCount delayNoEarlierNbr
  have hfilt : (Finset.Ico s (2 * n + 9)).filter (fun t => Nat.ble t n = true) =
      Finset.Ico s (n + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ble_eq]
    omega
  rw [hfilt, Nat.card_Ico]

/-- Single-pass zero-ite pruning check. -/
def scanKeepK : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool → Bool → ℕ → Bool
  | [], len, ch0, ct0, has00, isFinal, maxLen =>
      match Nat.ble ch0 1 with
      | false => false
      | true =>
          match Nat.ble ct0 1 with
          | false => false
          | true =>
              match Nat.ble len maxLen with
              | false => false
              | true =>
                  match has00 with
                  | false => true
                  | true =>
                      match isFinal with
                      | true => Nat.beq len 1
                      | false => false
  | (a, b) :: rest, len, ch0, ct0, has00, isFinal, maxLen =>
      match Nat.beq a 0 with
      | true =>
          match Nat.beq b 0 with
          | true => scanKeepK rest (Nat.add len 1) (Nat.add ch0 1) (Nat.add ct0 1) true isFinal maxLen
          | false => scanKeepK rest (Nat.add len 1) (Nat.add ch0 1) ct0 has00 isFinal maxLen
      | false =>
          match Nat.beq b 0 with
          | true => scanKeepK rest (Nat.add len 1) ch0 (Nat.add ct0 1) has00 isFinal maxLen
          | false => scanKeepK rest (Nat.add len 1) ch0 ct0 has00 isFinal maxLen

private theorem scanKeepK_spec (l : List (ℕ × ℕ)) :
    ∀ (len ch0 ct0 : ℕ) (has00 isFinal : Bool) (maxLen : ℕ),
      scanKeepK l len ch0 ct0 has00 isFinal maxLen =
        (Nat.ble (ch0 + l.countP (fun p => decide (p.1 = 0))) 1 &&
         Nat.ble (ct0 + l.countP (fun p => decide (p.2 = 0))) 1 &&
         (if isFinal then
           (!(has00 || decide ((0, 0) ∈ l)) || Nat.beq (len + l.length) 1)
          else !(has00 || decide ((0, 0) ∈ l))) &&
         Nat.ble (len + l.length) maxLen) := by
  induction l with
  | nil =>
    intro len ch0 ct0 has00 isFinal maxLen
    unfold scanKeepK
    simp only [List.countP_nil, List.length_nil, Nat.add_zero, List.not_mem_nil,
      decide_false, Bool.or_false]
    cases Nat.ble ch0 1 <;> cases Nat.ble ct0 1 <;> cases Nat.ble len maxLen <;>
      cases has00 <;> cases isFinal <;> simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro len ch0 ct0 has00 isFinal maxLen
    unfold scanKeepK
    have hlen : Nat.add len 1 + rest.length = len + ((a, b) :: rest).length := by
      change len + 1 + rest.length = _; simp [List.length_cons]; omega
    cases ha0 : Nat.beq a 0 <;> cases hb0 : Nat.beq b 0 <;> dsimp only
    · rw [ih, hlen]
      have ha' : a ≠ 0 := fun heq => by rw [heq] at ha0; exact Bool.false_ne_true ha0.symm
      have hb' : b ≠ 0 := fun heq => by rw [heq] at hb0; exact Bool.false_ne_true hb0.symm
      simp [ha', hb', Ne.symm ha']
    · rw [ih, hlen]
      have ha' : a ≠ 0 := fun heq => by rw [heq] at ha0; exact Bool.false_ne_true ha0.symm
      have hb' : b = 0 := Nat.beq_eq.mp hb0
      have hct : Nat.add ct0 1 + rest.countP (fun p => decide (p.2 = 0)) =
          ct0 + ((a, b) :: rest).countP (fun p => decide (p.2 = 0)) := by
        change ct0 + 1 + _ = _; rw [List.countP_cons]; simp [hb']; omega
      rw [hct]; simp [ha', Ne.symm ha']
    · rw [ih, hlen]
      have ha' : a = 0 := Nat.beq_eq.mp ha0
      have hb' : b ≠ 0 := fun heq => by rw [heq] at hb0; exact Bool.false_ne_true hb0.symm
      have hch : Nat.add ch0 1 + rest.countP (fun p => decide (p.1 = 0)) =
          ch0 + ((a, b) :: rest).countP (fun p => decide (p.1 = 0)) := by
        change ch0 + 1 + _ = _; rw [List.countP_cons]; simp [ha']; omega
      rw [hch]; simp [hb', Ne.symm hb']
    · rw [ih, hlen]
      have ha' : a = 0 := Nat.beq_eq.mp ha0
      have hb' : b = 0 := Nat.beq_eq.mp hb0
      have hch : Nat.add ch0 1 + rest.countP (fun p => decide (p.1 = 0)) =
          ch0 + ((a, b) :: rest).countP (fun p => decide (p.1 = 0)) := by
        change ch0 + 1 + _ = _; rw [List.countP_cons]; simp [ha']; omega
      have hct : Nat.add ct0 1 + rest.countP (fun p => decide (p.2 = 0)) =
          ct0 + ((a, b) :: rest).countP (fun p => decide (p.2 = 0)) := by
        change ct0 + 1 + _ = _; rw [List.countP_cons]; simp [hb']; omega
      rw [hch, hct]; subst ha'; subst hb'; simp

theorem scanKeepK_eq_fullPathKeep (n s : ℕ) (l : List (ℕ × ℕ)) :
    scanKeepK l 0 0 0 false (Nat.beq s (2 * n + 9)) (1 + (2 * n + 9 - s) - 2 * (n + 1 - s)) =
      fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) s (Multiset.ofList l) := by
  rw [← fullPathKeepList_eq]
  unfold fullPathKeepList
  rw [scanKeepK_spec, remFlagCountNat_eq, remFlagCount_delayNoEarlierNbr]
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

/-- Zero-ite pair insertion sort. -/
def pairLeK (p q : ℕ × ℕ) : Bool :=
  match Nat.blt p.1 q.1 with
  | true => true
  | false =>
      match Nat.beq p.1 q.1 with
      | true => Nat.ble p.2 q.2
      | false => false

def insertPairK (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs =>
      match pairLeK p q with
      | true => p :: q :: qs
      | false => q :: insertPairK p qs

theorem insertPairK_perm (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (insertPairK p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
    unfold insertPairK
    cases pairLeK p q
    · exact (List.Perm.cons q ih).trans (List.Perm.swap p q qs)
    · exact List.Perm.refl _

def sortPairsK : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => insertPairK p (sortPairsK ps)

theorem sortPairsK_perm (l : List (ℕ × ℕ)) : (sortPairsK l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons p ps ih => exact (insertPairK_perm p _).trans (List.Perm.cons p ih)

/-- Reversible zero-typeclass base-64 state packing for signatures `< 7` and length `≤ 12`. -/
def unpackAuxK : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, k =>
      match Nat.beq k 0 with
      | true => []
      | false =>
          let c := Nat.sub (Nat.mod k 64) 1
          (Nat.div c 8, Nat.mod c 8) :: unpackAuxK fuel (Nat.div k 64)

def unpackState (k : ℕ) : List (ℕ × ℕ) := unpackAuxK 12 k

def packCheckedK : ℕ → List (ℕ × ℕ) → Option ℕ
  | _, [] => some 0
  | 0, _ :: _ => none
  | fuel + 1, (a, b) :: rest =>
      match Nat.blt a 7 with
      | false => none
      | true =>
          match Nat.blt b 7 with
          | false => none
          | true =>
              match packCheckedK fuel rest with
              | some k => some (Nat.add (Nat.add (Nat.mul 8 a) (Nat.add b 1)) (Nat.mul 64 k))
              | none => none

theorem unpackAuxK_of_packCheckedK : ∀ (fuel : ℕ) (st : List (ℕ × ℕ)) {k : ℕ},
    packCheckedK fuel st = some k → unpackAuxK fuel k = st
  | 0, [], _, h => by
    simp only [packCheckedK, Option.some.injEq] at h; subst h; rfl
  | 0, _ :: _, _, h => by simp [packCheckedK] at h
  | fuel + 1, [], _, h => by
    simp only [packCheckedK, Option.some.injEq] at h; subst h; rfl
  | fuel + 1, (a, b) :: rest, k, h => by
    unfold packCheckedK at h
    cases ha : Nat.blt a 7
    · simp [ha] at h
    · cases hb : Nat.blt b 7
      · simp [ha, hb] at h
      · simp only [ha, hb] at h
        cases hrest : packCheckedK fuel rest with
        | none => simp [hrest] at h
        | some k' =>
          simp only [hrest, Option.some.injEq] at h
          subst h
          have ha' : a < 7 := Nat.blt_eq.mp ha
          have hb' : b < 7 := Nat.blt_eq.mp hb
          unfold unpackAuxK
          have hval : Nat.add (Nat.add (Nat.mul 8 a) (Nat.add b 1)) (Nat.mul 64 k') =
              (8 * a + b + 1) + 64 * k' := by change (8 * a + (b + 1)) + 64 * k' = _; omega
          rw [hval]
          have hbeq : Nat.beq ((8 * a + b + 1) + 64 * k') 0 = false := by
            cases hb0 : Nat.beq ((8 * a + b + 1) + 64 * k') 0
            · rfl
            · have := Nat.beq_eq.mp hb0; omega
          rw [hbeq]
          dsimp only
          have h1 : (((8 * a + b + 1) + 64 * k') % 64 - 1) / 8 = a := by omega
          have h2 : (((8 * a + b + 1) + 64 * k') % 64 - 1) % 8 = b := by omega
          have hdiv : ((8 * a + b + 1) + 64 * k') / 64 = k' := by omega
          change ((((8 * a + b + 1) + 64 * k') % 64 - 1) / 8,
            (((8 * a + b + 1) + 64 * k') % 64 - 1) % 8) ::
            unpackAuxK fuel (((8 * a + b + 1) + 64 * k') / 64) = (a, b) :: rest
          rw [h1, h2, hdiv, unpackAuxK_of_packCheckedK fuel rest hrest]

/-- Balanced binary search tree of `(packedKey, weight)` pairs. -/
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
  | node k w l r ihl ihr => simp [zeroTree, ihl, ihr]

def treeEqK : DistTree → DistTree → Bool
  | .empty, .empty => true
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2 =>
      match Nat.beq k1 k2 with
      | false => false
      | true =>
          match Nat.beq w1 w2 with
          | false => false
          | true =>
              match treeEqK l1 l2 with
              | false => false
              | true => treeEqK r1 r2
  | _, _ => false

theorem treeEqK_eq_true : ∀ {t1 t2 : DistTree}, treeEqK t1 t2 = true → t1 = t2
  | .empty, .empty, _ => rfl
  | .empty, .node _ _ _ _, h => by simp [treeEqK] at h
  | .node _ _ _ _, .empty, h => by simp [treeEqK] at h
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2, h => by
    unfold treeEqK at h
    cases hk : Nat.beq k1 k2
    · simp [hk] at h
    · cases hw : Nat.beq w1 w2
      · simp [hk, hw] at h
      · cases hl : treeEqK l1 l2
        · simp [hk, hw, hl] at h
        · simp only [hk, hw, hl] at h
          have hk' := Nat.beq_eq.mp hk
          have hw' := Nat.beq_eq.mp hw
          subst hk'; subst hw'
          rw [treeEqK_eq_true hl, treeEqK_eq_true h]

def addToTreeK (k w : ℕ) : DistTree → Option DistTree
  | .empty => none
  | .node k0 w0 l r =>
      match Nat.beq k k0 with
      | true => some (.node k0 (Nat.add w0 w) l r)
      | false =>
          match Nat.ble k k0 with
          | true =>
              match addToTreeK k w l with
              | some l' => some (.node k0 w0 l' r)
              | none => none
          | false =>
              match addToTreeK k w r with
              | some r' => some (.node k0 w0 l r')
              | none => none

theorem evalTree_addToTreeK (k w : ℕ) : ∀ {t t' : DistTree},
    addToTreeK k w t = some t' →
    ∀ M, evalTree t' M = (if (unpackState k : Multiset (ℕ × ℕ)) = M then w else 0) + evalTree t M
  | .empty, _, h, _ => by simp [addToTreeK] at h
  | .node k0 w0 l r, t', h, M => by
    unfold addToTreeK at h
    cases hEq : Nat.beq k k0
    · simp only [hEq] at h
      cases hLe : Nat.ble k k0
      · simp only [hLe] at h
        cases hr : addToTreeK k w r with
        | none => simp [hr] at h
        | some r' =>
          simp only [hr, Option.some.injEq] at h
          subst h
          have ihr := evalTree_addToTreeK k w hr M
          simp only [evalTree_node, ihr]
          omega
      · simp only [hLe] at h
        cases hl : addToTreeK k w l with
        | none => simp [hl] at h
        | some l' =>
          simp only [hl, Option.some.injEq] at h
          subst h
          have ihl := evalTree_addToTreeK k w hl M
          simp only [evalTree_node, ihl]
          omega
    · simp only [hEq, Option.some.injEq] at h
      subst h
      have hkk0 : k = k0 := Nat.beq_eq.mp hEq
      subst hkk0
      simp only [evalTree_node]
      have hadd : Nat.add w0 w = w0 + w := rfl
      rw [hadd]
      split_ifs <;> omega

def mergeTreesK : DistTree → DistTree → Option DistTree
  | .empty, .empty => some .empty
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2 =>
      match Nat.beq k1 k2 with
      | false => none
      | true =>
          match mergeTreesK l1 l2 with
          | none => none
          | some l' =>
              match mergeTreesK r1 r2 with
              | none => none
              | some r' => some (.node k1 (Nat.add w1 w2) l' r')
  | _, _ => none

theorem evalTree_mergeTreesK : ∀ {t1 t2 t' : DistTree},
    mergeTreesK t1 t2 = some t' →
    ∀ M, evalTree t' M = evalTree t1 M + evalTree t2 M
  | .empty, .empty, t', h, M => by
    simp only [mergeTreesK, Option.some.injEq] at h
    subst h; simp
  | .empty, .node _ _ _ _, _, h, _ => by simp [mergeTreesK] at h
  | .node _ _ _ _, .empty, _, h, _ => by simp [mergeTreesK] at h
  | .node k1 w1 l1 r1, .node k2 w2 l2 r2, t', h, M => by
    unfold mergeTreesK at h
    cases hEq : Nat.beq k1 k2
    · simp [hEq] at h
    · simp only [hEq] at h
      have hk : k1 = k2 := Nat.beq_eq.mp hEq
      subst hk
      cases hl : mergeTreesK l1 l2 with
      | none => simp [hl] at h
      | some l' =>
        simp only [hl] at h
        cases hr : mergeTreesK r1 r2 with
        | none => simp [hr] at h
        | some r' =>
          simp only [hr, Option.some.injEq] at h
          subst h
          have ihl := evalTree_mergeTreesK hl M
          have ihr := evalTree_mergeTreesK hr M
          simp only [evalTree_node, ihl, ihr]
          have hadd : Nat.add w1 w2 = w1 + w2 := rfl
          rw [hadd]
          split_ifs <;> omega

/-- Run-length encoding of pairs for multiplicity-grouped transitions. -/
def rleAuxK (p : ℕ × ℕ) (c : ℕ) : List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ)
  | [] => [(p, c)]
  | q :: qs =>
      match Nat.beq p.1 q.1 with
      | true =>
          match Nat.beq p.2 q.2 with
          | true => rleAuxK p (Nat.add c 1) qs
          | false => (p, c) :: rleAuxK q 1 qs
      | false => (p, c) :: rleAuxK q 1 qs

def rlePairsK : List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ)
  | [] => []
  | p :: ps => rleAuxK p 1 ps

def rleToMultiset : List ((ℕ × ℕ) × ℕ) → Multiset (ℕ × ℕ)
  | [] => 0
  | (p, c) :: rest => Multiset.replicate c p + rleToMultiset rest

private theorem rleToMultiset_rleAuxK (p : ℕ × ℕ) (c : ℕ) (l : List (ℕ × ℕ)) :
    rleToMultiset (rleAuxK p c l) = Multiset.replicate c p + (l : Multiset (ℕ × ℕ)) := by
  induction l generalizing p c with
  | nil => simp [rleAuxK, rleToMultiset]
  | cons q qs ih =>
    unfold rleAuxK
    cases h1 : Nat.beq p.1 q.1
    · simp only [rleToMultiset, ih, Multiset.replicate_one, ← Multiset.cons_coe, Multiset.singleton_add]
    · cases h2 : Nat.beq p.2 q.2
      · simp only [rleToMultiset, ih, Multiset.replicate_one, ← Multiset.cons_coe, Multiset.singleton_add]
      · rw [ih]
        have hpq : p = q := Prod.ext (Nat.beq_eq.mp h1) (Nat.beq_eq.mp h2)
        subst hpq
        change Multiset.replicate (c + 1) p + Multiset.ofList qs =
          Multiset.replicate c p + (p ::ₘ Multiset.ofList qs)
        rw [Multiset.replicate_succ, Multiset.cons_add, Multiset.add_cons]

theorem rleToMultiset_rlePairsK (l : List (ℕ × ℕ)) :
    rleToMultiset (rlePairsK l) = (l : Multiset (ℕ × ℕ)) := by
  cases l with
  | nil => rfl
  | cons p ps =>
    unfold rlePairsK
    rw [rleToMultiset_rleAuxK, Multiset.replicate_one, ← Multiset.cons_coe, Multiset.singleton_add]

def delayNextK (isLast : Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => match isLast with | true => 0 | false => 1
  | k + 2 => k + 1

private theorem delayNextK_eq (m s x : ℕ) :
    delayNextK (Nat.beq (s + 1) m) x = (delayStepInfo m s x).2 := by
  cases x with
  | zero => rfl
  | succ x' =>
    cases x' with
    | zero =>
      unfold delayNextK delayStepInfo
      cases Nat.beq (s + 1) m <;> rfl
    | succ k => rfl

def repConsK (x : ℕ × ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | c + 1, acc => x :: repConsK x c acc

private theorem repConsK_coe (x : ℕ × ℕ) (c : ℕ) (acc : List (ℕ × ℕ)) :
    (repConsK x c acc : Multiset (ℕ × ℕ)) = Multiset.replicate c x + (acc : Multiset (ℕ × ℕ)) := by
  induction c with
  | zero => simp [repConsK]
  | succ c ih =>
    unfold repConsK
    rw [← Multiset.cons_coe, ih, Multiset.replicate_succ, Multiset.cons_add]

def expandRemapK (isLast : Bool) : List ((ℕ × ℕ) × ℕ) → List (ℕ × ℕ)
  | [] => []
  | ((a, b), c) :: rest =>
      repConsK (delayNextK isLast a, delayNextK isLast b) c (expandRemapK isLast rest)

theorem expandRemapK_coe (m s : ℕ) (rle : List ((ℕ × ℕ) × ℕ)) :
    (expandRemapK (Nat.beq (s + 1) m) rle : Multiset (ℕ × ℕ)) =
      (rleToMultiset rle).map (fun p => ((delayStepInfo m s p.1).2, (delayStepInfo m s p.2).2)) := by
  induction rle with
  | nil => rfl
  | cons pc rest ih =>
    rcases pc with ⟨⟨a, b⟩, c⟩
    unfold expandRemapK rleToMultiset
    rw [repConsK_coe, ih, delayNextK_eq m s a, delayNextK_eq m s b,
      Multiset.map_add, Multiset.map_replicate]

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

def rleSelectOneK (pred : (ℕ × ℕ) → Bool) :
    List ((ℕ × ℕ) × ℕ) → List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))
  | [] => []
  | (p, c) :: rest =>
      let tailRes := (rleSelectOneK pred rest).map (fun x => (x.1, x.2.1, (p, c) :: x.2.2))
      match pred p with
      | false => tailRes
      | true =>
          match c with
          | 0 => tailRes
          | 1 => (p, 1, rest) :: tailRes
          | c' + 2 => (p, c' + 2, (p, c' + 1) :: rest) :: tailRes

theorem rleSelectOneK_weighted_sum (pred : (ℕ × ℕ) → Bool)
    (rle : List ((ℕ × ℕ) × ℕ)) :
    ∀ h : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ,
      ((rleSelectOneK pred rle).map (fun x => x.2.1 * h (x.1, rleToMultiset x.2.2))).sum =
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
    unfold rleSelectOneK
    dsimp only
    rw [show rleToMultiset ((p, c) :: rest) = Multiset.replicate c p + rleToMultiset rest from rfl]
    rw [multisetSelectOne_replicate_add p (rleToMultiset rest) c,
      Multiset.filter_add, Multiset.map_add, Multiset.sum_add]
    have htail_lhs :
        (((rleSelectOneK pred rest).map (fun x => (x.1, x.2.1, (p, c) :: x.2.2))).map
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
    · rw [htail_lhs]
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
        rw [hfilt]; simp
    · cases c with
      | zero => rw [htail_lhs]; simp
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
          rw [htail_lhs]; rfl

private theorem list_sum_flatMap {β : Type*} (l : List β) (f : β → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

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

def addCandK (isLast : Bool) (maxLen : ℕ) (st : List (ℕ × ℕ)) (w : ℕ)
    (acc : Option DistTree) : Option DistTree :=
  match acc with
  | none => none
  | some t =>
      match scanKeepK st 0 0 0 false isLast maxLen with
      | false => some t
      | true =>
          match packCheckedK 12 (sortPairsK st) with
          | some k => addToTreeK k w t
          | none => none

private theorem evalTree_addCandK (n s maxLen : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1)))
    (st : List (ℕ × ℕ)) (w : ℕ) {t t' : DistTree}
    (h : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen st w (some t) = some t')
    (M : Multiset (ℕ × ℕ)) :
    evalTree t' M =
      (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M = true then
        (if (st : Multiset (ℕ × ℕ)) = M then w else 0)
       else 0) + evalTree t M := by
  subst hmax
  unfold addCandK at h
  have hk_eq := scanKeepK_eq_fullPathKeep n (s + 1) st
  cases hk : scanKeepK st 0 0 0 false (Nat.beq (s + 1) (2 * n + 9))
      (1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1)))
  · rw [hk] at h
    simp only [Option.some.injEq] at h
    subst h
    have hkM : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) (st : Multiset (ℕ × ℕ)) = false := by
      rw [← hk_eq, hk]
    by_cases hM : (st : Multiset (ℕ × ℕ)) = M
    · subst hM; simp [hkM]
    · simp [hM]
  · rw [hk] at h
    cases hp : packCheckedK 12 (sortPairsK st) with
    | none => simp [hp] at h
    | some k =>
      simp only [hp] at h
      rw [evalTree_addToTreeK k w h M, unpackState, unpackAuxK_of_packCheckedK 12 _ hp]
      have hperm : (sortPairsK st : Multiset (ℕ × ℕ)) = (st : Multiset (ℕ × ℕ)) :=
        Multiset.coe_eq_coe.mpr (sortPairsK_perm st)
      rw [hperm]
      have hkM : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) (st : Multiset (ℕ × ℕ)) = true := by
        rw [← hk_eq, hk]
      by_cases hM : (st : Multiset (ℕ × ℕ)) = M
      · subst hM; simp [hkM]
      · simp [hM]

/-- Direct streaming transition folder (ZERO intermediate list append, ZERO `ite`). -/
def foldAppendK (isLast : Bool) (wft maxLen w : ℕ) :
    List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ)) → Option DistTree → Option DistTree
  | [], acc => acc
  | x :: rest, acc =>
      foldAppendK isLast wft maxLen w rest
        (addCandK isLast maxLen ((delayNextK isLast x.1.1, wft) :: expandRemapK isLast x.2.2)
          (Nat.mul w x.2.1) acc)

def foldPrependK (isLast : Bool) (wft maxLen w : ℕ) :
    List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ)) → Option DistTree → Option DistTree
  | [], acc => acc
  | x :: rest, acc =>
      foldPrependK isLast wft maxLen w rest
        (addCandK isLast maxLen ((wft, delayNextK isLast x.1.2) :: expandRemapK isLast x.2.2)
          (Nat.mul w x.2.1) acc)

def foldMergeInnerK (isLast : Bool) (maxLen w a1 c1 : ℕ) :
    List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ)) → Option DistTree → Option DistTree
  | [], acc => acc
  | y :: rest, acc =>
      foldMergeInnerK isLast maxLen w a1 c1 rest
        (addCandK isLast maxLen ((a1, delayNextK isLast y.1.2) :: expandRemapK isLast y.2.2)
          (Nat.mul w (Nat.mul c1 y.2.1)) acc)

def foldMergeK (isLast : Bool) (maxLen w : ℕ) :
    List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ)) → Option DistTree → Option DistTree
  | [], acc => acc
  | x :: rest, acc =>
      foldMergeK isLast maxLen w rest
        (foldMergeInnerK isLast maxLen w (delayNextK isLast x.1.1) x.2.1
          (rleSelectOneK (fun p => Nat.beq p.1 1) x.2.2) acc)

def stepRLEK (isLast : Bool) (wft maxLen w : ℕ) (rle : List ((ℕ × ℕ) × ℕ))
    (acc : Option DistTree) : Option DistTree :=
  let acc1 := addCandK isLast maxLen ((wft, wft) :: expandRemapK isLast rle) w acc
  let selT := rleSelectOneK (fun p => Nat.beq p.2 1) rle
  let selH := rleSelectOneK (fun p => Nat.beq p.1 1) rle
  let acc2 := foldAppendK isLast wft maxLen w selT acc1
  let acc3 := foldPrependK isLast wft maxLen w selH acc2
  foldMergeK isLast maxLen w selT acc3

def stepNodeK (isLast : Bool) (wft maxLen k w : ℕ) (acc : Option DistTree) : Option DistTree :=
  stepRLEK isLast wft maxLen w (rlePairsK (unpackState k)) acc

private theorem foldAppendK_none (isLast : Bool) (wft maxLen w : ℕ) :
    ∀ l, foldAppendK isLast wft maxLen w l none = none
  | [] => rfl
  | _ :: rest => foldAppendK_none isLast wft maxLen w rest

private theorem foldPrependK_none (isLast : Bool) (wft maxLen w : ℕ) :
    ∀ l, foldPrependK isLast wft maxLen w l none = none
  | [] => rfl
  | _ :: rest => foldPrependK_none isLast wft maxLen w rest

private theorem foldMergeInnerK_none (isLast : Bool) (maxLen w a1 c1 : ℕ) :
    ∀ l, foldMergeInnerK isLast maxLen w a1 c1 l none = none
  | [] => rfl
  | _ :: rest => foldMergeInnerK_none isLast maxLen w a1 c1 rest

private theorem foldMergeK_none (isLast : Bool) (maxLen w : ℕ) :
    ∀ l, foldMergeK isLast maxLen w l none = none
  | [] => rfl
  | _ :: rest => by unfold foldMergeK; rw [foldMergeInnerK_none, foldMergeK_none]

private theorem evalTree_foldAppendK (n s wft maxLen w : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) :
    ∀ (l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))) {t t' : DistTree},
      foldAppendK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen w l (some t) = some t' →
      ∀ M', evalTree t' M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          w * (l.map (fun x => x.2.1 * (if ((delayStepInfo (2 * n + 9) s x.1.1).2, wft) ::ₘ
            (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum
         else 0) + evalTree t M'
  | [], t, t', h, M' => by
    simp only [foldAppendK, Option.some.injEq] at h; subst h; simp
  | x :: rest, t, t', h, M' => by
    unfold foldAppendK at h
    cases h1 : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen
        ((delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.1, wft) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) x.2.2)
        (Nat.mul w x.2.1) (some t) with
    | none => rw [h1, foldAppendK_none] at h; simp at h
    | some t1 =>
      rw [h1] at h
      rw [evalTree_foldAppendK n s wft maxLen w hmax rest h M',
        evalTree_addCandK n s maxLen hmax _ _ h1 M']
      have hcoe : (((delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.1, wft) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) x.2.2 : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
          ((delayStepInfo (2 * n + 9) s x.1.1).2, wft) ::ₘ
            (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) := by
        rw [← Multiset.cons_coe, delayNextK_eq, expandRemapK_coe]
      rw [hcoe]
      have hmul : Nat.mul w x.2.1 = w * x.2.1 := rfl
      rw [hmul, List.map_cons, List.sum_cons, Nat.mul_add]
      split_ifs <;> simp; omega

private theorem evalTree_foldPrependK (n s wft maxLen w : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) :
    ∀ (l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))) {t t' : DistTree},
      foldPrependK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen w l (some t) = some t' →
      ∀ M', evalTree t' M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          w * (l.map (fun x => x.2.1 * (if (wft, (delayStepInfo (2 * n + 9) s x.1.2).2) ::ₘ
            (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum
         else 0) + evalTree t M'
  | [], t, t', h, M' => by
    simp only [foldPrependK, Option.some.injEq] at h; subst h; simp
  | x :: rest, t, t', h, M' => by
    unfold foldPrependK at h
    cases h1 : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen
        ((wft, delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.2) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) x.2.2)
        (Nat.mul w x.2.1) (some t) with
    | none => rw [h1, foldPrependK_none] at h; simp at h
    | some t1 =>
      rw [h1] at h
      rw [evalTree_foldPrependK n s wft maxLen w hmax rest h M',
        evalTree_addCandK n s maxLen hmax _ _ h1 M']
      have hcoe : (((wft, delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.2) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) x.2.2 : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
          (wft, (delayStepInfo (2 * n + 9) s x.1.2).2) ::ₘ
            (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) := by
        rw [← Multiset.cons_coe, delayNextK_eq, expandRemapK_coe]
      rw [hcoe]
      have hmul : Nat.mul w x.2.1 = w * x.2.1 := rfl
      rw [hmul, List.map_cons, List.sum_cons, Nat.mul_add]
      split_ifs <;> simp; omega

private theorem evalTree_foldMergeInnerK (n s maxLen w a1 c1 : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) :
    ∀ (l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))) {t t' : DistTree},
      foldMergeInnerK (Nat.beq (s + 1) (2 * n + 9)) maxLen w a1 c1 l (some t) = some t' →
      ∀ M', evalTree t' M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          w * (c1 * (l.map (fun y => y.2.1 * (if (a1, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
            (rleToMultiset y.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum)
         else 0) + evalTree t M'
  | [], t, t', h, M' => by
    simp only [foldMergeInnerK, Option.some.injEq] at h; subst h; simp
  | y :: rest, t, t', h, M' => by
    unfold foldMergeInnerK at h
    cases h1 : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen
        ((a1, delayNextK (Nat.beq (s + 1) (2 * n + 9)) y.1.2) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) y.2.2)
        (Nat.mul w (Nat.mul c1 y.2.1)) (some t) with
    | none => rw [h1, foldMergeInnerK_none] at h; simp at h
    | some t1 =>
      rw [h1] at h
      rw [evalTree_foldMergeInnerK n s maxLen w a1 c1 hmax rest h M',
        evalTree_addCandK n s maxLen hmax _ _ h1 M']
      have hcoe : (((a1, delayNextK (Nat.beq (s + 1) (2 * n + 9)) y.1.2) ::
          expandRemapK (Nat.beq (s + 1) (2 * n + 9)) y.2.2 : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
          (a1, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
            (rleToMultiset y.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
              (delayStepInfo (2 * n + 9) s q.2).2)) := by
        rw [← Multiset.cons_coe, delayNextK_eq, expandRemapK_coe]
      rw [hcoe]
      have hmul : Nat.mul w (Nat.mul c1 y.2.1) = w * (c1 * y.2.1) := rfl
      rw [hmul, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_add]
      split_ifs <;> simp; omega

private theorem multiset_filter_congr {β : Type*} [DecidableEq β] {p q : β → Prop}
    [DecidablePred p] [DecidablePred q] (s : Multiset β)
    (h : ∀ x ∈ s, p x ↔ q x) : s.filter p = s.filter q := by
  apply Multiset.ext.mpr
  intro x
  simp only [Multiset.count_filter]
  by_cases hx : x ∈ s
  · by_cases hp : p x
    · have hq : q x := (h x hx).mp hp
      simp [hp, hq]
    · have hq : ¬ q x := fun hq => hp ((h x hx).mpr hq)
      simp [hp, hq]
  · have hc : s.count x = 0 := Multiset.count_eq_zero.mpr hx
    simp [hc]

private theorem evalTree_foldMergeK (n s maxLen w : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) :
    ∀ (l : List ((ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ))) {t t' : DistTree},
      foldMergeK (Nat.beq (s + 1) (2 * n + 9)) maxLen w l (some t) = some t' →
      ∀ M', evalTree t' M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          w * (l.map (fun x => x.2.1 *
            (((multisetSelectOne (rleToMultiset x.2.2)).filter
              (fun y => (delayStepInfo (2 * n + 9) s y.1.1).1 = true)).map
              (fun y => if ((delayStepInfo (2 * n + 9) s x.1.1).2, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
                y.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
                  (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0)).sum)).sum
         else 0) + evalTree t M'
  | [], t, t', h, M' => by
    simp only [foldMergeK, Option.some.injEq] at h; subst h; simp
  | x :: rest, t, t', h, M' => by
    unfold foldMergeK at h
    cases h1 : foldMergeInnerK (Nat.beq (s + 1) (2 * n + 9)) maxLen w
        (delayNextK (Nat.beq (s + 1) (2 * n + 9)) x.1.1) x.2.1
        (rleSelectOneK (fun p => Nat.beq p.1 1) x.2.2) (some t) with
    | none => rw [h1, foldMergeK_none] at h; simp at h
    | some t1 =>
      rw [h1] at h
      rw [evalTree_foldMergeK n s maxLen w hmax rest h M',
        evalTree_foldMergeInnerK n s maxLen w _ _ hmax _ h1 M', delayNextK_eq]
      let fIn : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun y =>
        if ((delayStepInfo (2 * n + 9) s x.1.1).2, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
          y.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
            (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0
      have hp1 : ∀ p : ℕ × ℕ, Nat.beq p.1 1 = (delayStepInfo (2 * n + 9) s p.1).1 := by
        intro p; cases p.1 with | zero => rfl | succ k' => cases k' <;> rfl
      change _ + ((if _ then w * (x.2.1 * ((rleSelectOneK (fun p => Nat.beq p.1 1) x.2.2).map
        (fun y : (ℕ × ℕ) × ℕ × List ((ℕ × ℕ) × ℕ) => y.2.1 * fIn (y.1, rleToMultiset y.2.2))).sum) else 0) + _) = _
      rw [rleSelectOneK_weighted_sum (fun p => Nat.beq p.1 1) x.2.2 fIn]
      have hfilt : (multisetSelectOne (rleToMultiset x.2.2)).filter
          (fun p => Nat.beq p.1.1 1 = true) =
          (multisetSelectOne (rleToMultiset x.2.2)).filter
          (fun p => (delayStepInfo (2 * n + 9) s p.1.1).1 = true) :=
        multiset_filter_congr _ (fun p _ => by simp [hp1 p.1])
      rw [hfilt, List.map_cons, List.sum_cons, Nat.mul_add]
      dsimp only [fIn]
      by_cases hk : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true
      · simp only [hk, ↓reduceIte]
        ac_rfl
      · simp [hk]

private theorem stepNodeK_none (isLast : Bool) (wft maxLen k w : ℕ) :
    stepNodeK isLast wft maxLen k w none = none := by
  unfold stepNodeK stepRLEK
  dsimp only
  change foldMergeK isLast maxLen w _ (foldPrependK isLast wft maxLen w _ (foldAppendK isLast wft maxLen w _ none)) = none
  rw [foldAppendK_none, foldPrependK_none, foldMergeK_none]

private theorem eval_iso_term (n s wft k w : ℕ) (M' : Multiset (ℕ × ℕ)) :
    (if (((wft, wft) :: expandRemapK (Nat.beq (s + 1) (2 * n + 9)) (rlePairsK (unpackState k)) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = M' then w else 0) =
    w * (Singleton.singleton ((wft, wft) ::ₘ (unpackState k : Multiset (ℕ × ℕ)).map
      (fun p => ((delayStepInfo (2 * n + 9) s p.1).2, (delayStepInfo (2 * n + 9) s p.2).2))) :
      Multiset (Multiset (ℕ × ℕ))).count M' := by
  rw [← Multiset.cons_coe, expandRemapK_coe, rleToMultiset_rlePairsK]
  by_cases he : (wft, wft) ::ₘ (unpackState k : Multiset (ℕ × ℕ)).map
      (fun p => ((delayStepInfo (2 * n + 9) s p.1).2, (delayStepInfo (2 * n + 9) s p.2).2)) = M'
  · subst he; simp
  · have hnot : M' ∉ (Singleton.singleton ((wft, wft) ::ₘ (unpackState k : Multiset (ℕ × ℕ)).map
        (fun p => ((delayStepInfo (2 * n + 9) s p.1).2, (delayStepInfo (2 * n + 9) s p.2).2))) :
        Multiset (Multiset (ℕ × ℕ))) := by
      rw [Multiset.mem_singleton]
      exact Ne.symm he
    rw [Multiset.count_eq_zero.mpr hnot, Nat.mul_zero]
    simp only [he, ↓reduceIte]

private theorem eval_app_term (n s wft k : ℕ) (M' : Multiset (ℕ × ℕ)) :
    ((rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))).map (fun x => x.2.1 *
      (if ((delayStepInfo (2 * n + 9) s x.1.1).2, wft) ::ₘ
        (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum =
    (((multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => (delayStepInfo (2 * n + 9) s p.1.2).1 = true)).map
      (fun p => ((delayStepInfo (2 * n + 9) s p.1.1).2, wft) ::ₘ
        p.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)))).count M' := by
  have hp2 : ∀ p : ℕ × ℕ, Nat.beq p.2 1 = (delayStepInfo (2 * n + 9) s p.2).1 := by
    intro p; cases p.2 with | zero => rfl | succ k' => cases k' <;> rfl
  let f2 : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun p =>
    if ((delayStepInfo (2 * n + 9) s p.1.1).2, wft) ::ₘ
      p.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
        (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0
  change ((rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))).map
    (fun x => x.2.1 * f2 (x.1, rleToMultiset x.2.2))).sum = _
  rw [rleSelectOneK_weighted_sum (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k)) f2,
    rleToMultiset_rlePairsK, multiset_count_eq_sum_ite, Multiset.map_map]
  congr 1
  exact Multiset.map_congr (multiset_filter_congr _ (fun p _ => by simp [hp2 p.1])) (fun _ _ => rfl)

private theorem eval_pre_term (n s wft k : ℕ) (M' : Multiset (ℕ × ℕ)) :
    ((rleSelectOneK (fun p => Nat.beq p.1 1) (rlePairsK (unpackState k))).map (fun x => x.2.1 *
      (if (wft, (delayStepInfo (2 * n + 9) s x.1.2).2) ::ₘ
        (rleToMultiset x.2.2).map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0))).sum =
    (((multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => (delayStepInfo (2 * n + 9) s p.1.1).1 = true)).map
      (fun p => (wft, (delayStepInfo (2 * n + 9) s p.1.2).2) ::ₘ
        p.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)))).count M' := by
  have hp1 : ∀ p : ℕ × ℕ, Nat.beq p.1 1 = (delayStepInfo (2 * n + 9) s p.1).1 := by
    intro p; cases p.1 with | zero => rfl | succ k' => cases k' <;> rfl
  let f3 : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun p =>
    if (wft, (delayStepInfo (2 * n + 9) s p.1.2).2) ::ₘ
      p.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
        (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0
  change ((rleSelectOneK (fun p => Nat.beq p.1 1) (rlePairsK (unpackState k))).map
    (fun x => x.2.1 * f3 (x.1, rleToMultiset x.2.2))).sum = _
  rw [rleSelectOneK_weighted_sum (fun p => Nat.beq p.1 1) (rlePairsK (unpackState k)) f3,
    rleToMultiset_rlePairsK, multiset_count_eq_sum_ite, Multiset.map_map]
  congr 1
  exact Multiset.map_congr (multiset_filter_congr _ (fun p _ => by simp [hp1 p.1])) (fun _ _ => rfl)

private theorem eval_mrg_term (n s k : ℕ) (M' : Multiset (ℕ × ℕ)) :
    ((rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))).map (fun x => x.2.1 *
      (((multisetSelectOne (rleToMultiset x.2.2)).filter
        (fun y => (delayStepInfo (2 * n + 9) s y.1.1).1 = true)).map
        (fun y => if ((delayStepInfo (2 * n + 9) s x.1.1).2, (delayStepInfo (2 * n + 9) s y.1.2).2) ::ₘ
          y.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
            (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0)).sum)).sum =
    (((multisetSelectTwo (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => (delayStepInfo (2 * n + 9) s p.1.2).1 = true ∧
        (delayStepInfo (2 * n + 9) s p.2.1.1).1 = true)).map
      (fun p => ((delayStepInfo (2 * n + 9) s p.1.1).2, (delayStepInfo (2 * n + 9) s p.2.1.2).2) ::ₘ
        p.2.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
          (delayStepInfo (2 * n + 9) s q.2).2)))).count M' := by
  have hp2 : ∀ p : ℕ × ℕ, Nat.beq p.2 1 = (delayStepInfo (2 * n + 9) s p.2).1 := by
    intro p; cases p.2 with | zero => rfl | succ k' => cases k' <;> rfl
  let f4 : (ℕ × ℕ) × (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun p =>
    if ((delayStepInfo (2 * n + 9) s p.1.1).2, (delayStepInfo (2 * n + 9) s p.2.1.2).2) ::ₘ
      p.2.2.map (fun q => ((delayStepInfo (2 * n + 9) s q.1).2,
        (delayStepInfo (2 * n + 9) s q.2).2)) = M' then 1 else 0
  let g4 : (ℕ × ℕ) × Multiset (ℕ × ℕ) → ℕ := fun x =>
    (((multisetSelectOne x.2).filter (fun y => (delayStepInfo (2 * n + 9) s y.1.1).1 = true)).map
      (fun y => f4 (x.1, y.1, y.2))).sum
  change ((rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))).map
    (fun x => x.2.1 * g4 (x.1, rleToMultiset x.2.2))).sum = _
  rw [rleSelectOneK_weighted_sum (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k)) g4,
    rleToMultiset_rlePairsK]
  have hfilt : (multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => Nat.beq p.1.2 1 = true) =
      (multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
      (fun p => (delayStepInfo (2 * n + 9) s p.1.2).1 = true) :=
    multiset_filter_congr _ (fun p _ => by simp [hp2 p.1])
  rw [hfilt, multiset_count_eq_sum_ite, Multiset.map_map]
  unfold multisetSelectTwo
  rw [Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
  change (((multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).filter
    (fun p => (delayStepInfo (2 * n + 9) s p.1.2).1 = true)).map g4).sum =
    ((multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))).map (fun x =>
      ((((multisetSelectOne x.2).map (fun y => (x.1, y.1, y.2))).filter
        (fun q => (delayStepInfo (2 * n + 9) s q.1.2).1 = true ∧
          (delayStepInfo (2 * n + 9) s q.2.1.1).1 = true)).map f4).sum)).sum
  induction (multisetSelectOne (unpackState k : Multiset (ℕ × ℕ))) using Multiset.induction_on with
  | empty => simp
  | cons x S ihS =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ihS, Multiset.filter_cons]
    by_cases hx : (delayStepInfo (2 * n + 9) s x.1.2).1 = true
    · simp only [hx, ↓reduceIte]
      rw [Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons]
      congr 1
      dsimp only [g4]
      rw [Multiset.filter_map, Multiset.map_map]
      congr 1
      exact Multiset.map_congr (multiset_filter_congr _ (fun y _ => by simp [hx])) (fun _ _ => rfl)
    · have hzero : (((multisetSelectOne x.2).map (fun y => (x.1, y.1, y.2))).filter
          (fun q => (delayStepInfo (2 * n + 9) s q.1.2).1 = true ∧
            (delayStepInfo (2 * n + 9) s q.2.1.1).1 = true)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro q hq; rw [Multiset.mem_map] at hq
        rcases hq with ⟨y, _, rfl⟩; intro hand; exact hx hand.1
      simp [hx, hzero]

private theorem evalTree_stepNodeK (n s wft maxLen k w : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) {t t' : DistTree}
    (h : stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen k w (some t) = some t')
    (M' : Multiset (ℕ × ℕ)) :
    evalTree t' M' =
      (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
        w * (rawTransitions (delayStepInfo (2 * n + 9) s) wft (unpackState k : Multiset (ℕ × ℕ))).count M'
       else 0) + evalTree t M' := by
  unfold stepNodeK stepRLEK at h
  dsimp only at h
  cases h1 : addCandK (Nat.beq (s + 1) (2 * n + 9)) maxLen
      ((wft, wft) :: expandRemapK (Nat.beq (s + 1) (2 * n + 9)) (rlePairsK (unpackState k))) w (some t) with
  | none => rw [h1, foldAppendK_none, foldPrependK_none, foldMergeK_none] at h; simp at h
  | some t1 =>
    rw [h1] at h
    cases h2 : foldAppendK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen w
        (rleSelectOneK (fun p => Nat.beq p.2 1) (rlePairsK (unpackState k))) (some t1) with
    | none => rw [h2, foldPrependK_none, foldMergeK_none] at h; simp at h
    | some t2 =>
      rw [h2] at h
      cases h3 : foldPrependK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen w
          (rleSelectOneK (fun p => Nat.beq p.1 1) (rlePairsK (unpackState k))) (some t2) with
      | none => rw [h3, foldMergeK_none] at h; simp at h
      | some t3 =>
        rw [h3] at h
        rw [evalTree_foldMergeK n s maxLen w hmax _ h M',
          evalTree_foldPrependK n s wft maxLen w hmax _ h3 M',
          evalTree_foldAppendK n s wft maxLen w hmax _ h2 M',
          evalTree_addCandK n s maxLen hmax _ _ h1 M']
        cases hkeep : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M'
        · simp
        · simp only [↓reduceIte]
          unfold rawTransitions
          rw [Multiset.count_add, Multiset.count_add, Multiset.count_add,
            Nat.mul_add, Nat.mul_add, Nat.mul_add,
            eval_iso_term n s wft k w M', eval_app_term n s wft k M',
            eval_pre_term n s wft k M', eval_mrg_term n s k M']
          omega

/-- Balanced-tree fold and divide-and-conquer fold. -/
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

def foldTreeDCK (f : ℕ → ℕ → Option DistTree → Option DistTree) (z : DistTree) :
    ℕ → DistTree → Option DistTree
  | 0, src => foldTree f src (some z)
  | _ + 1, .empty => some z
  | d + 1, .node k w l r =>
      match foldTreeDCK f z d l with
      | none => none
      | some tl =>
          match foldTreeDCK f z d r with
          | none => none
          | some tr =>
              match mergeTreesK tl tr with
              | none => none
              | some tm => f k w (some tm)

private theorem evalTree_foldTreeK (n s wft maxLen : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))) (src : DistTree) :
    ∀ {acc res : DistTree},
      foldTree (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) src (some acc) = some res →
      ∀ M', evalTree res M' =
        (if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          (src.toList.map (fun sw =>
            sw.2 * (rawTransitions (delayStepInfo (2 * n + 9) s) wft (sw.1 : Multiset (ℕ × ℕ))).count M')).sum
         else 0) + evalTree acc M' := by
  induction src with
  | empty =>
    intro acc res h M'
    simp only [foldTree, Option.some.injEq] at h; subst h; simp [DistTree.toList]
  | node k w l r ihl ihr =>
    intro acc res h M'
    unfold foldTree at h
    have hnone := fun k0 w0 => stepNodeK_none (Nat.beq (s + 1) (2 * n + 9)) wft maxLen k0 w0
    cases hl : foldTree (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) l (some acc) with
    | none => rw [hl, hnone, foldTree_none _ hnone] at h; simp at h
    | some t1 =>
      rw [hl] at h
      cases hmid : stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen k w (some t1) with
      | none => rw [hmid, foldTree_none _ hnone] at h; simp at h
      | some t2 =>
        rw [hmid] at h
        rw [ihr h M', evalTree_stepNodeK n s wft maxLen k w hmax hmid M', ihl hl M']
        simp only [DistTree.toList, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        split_ifs <;> omega

private theorem evalTree_foldTreeDCK (n s wft maxLen : ℕ)
    (hmax : maxLen = 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1)))
    (z : DistTree) (hz : ∀ M', evalTree z M' = 0) :
    ∀ (d : ℕ) (src : DistTree) {res : DistTree},
      foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) z d src = some res →
      ∀ M', evalTree res M' =
        if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
          (src.toList.map (fun sw =>
            sw.2 * (rawTransitions (delayStepInfo (2 * n + 9) s) wft (sw.1 : Multiset (ℕ × ℕ))).count M')).sum
        else 0
  | 0, src, res, h, M' => by
    unfold foldTreeDCK at h
    rw [evalTree_foldTreeK n s wft maxLen hmax src h M', hz M', Nat.add_zero]
  | d + 1, .empty, res, h, M' => by
    simp only [foldTreeDCK, Option.some.injEq] at h
    subst h; simp [hz M', DistTree.toList]
  | d + 1, .node k w l r, res, h, M' => by
    unfold foldTreeDCK at h
    cases hl : foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) z d l with
    | none => simp [hl] at h
    | some tl =>
      simp only [hl] at h
      cases hr : foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) wft maxLen) z d r with
      | none => simp [hr] at h
      | some tr =>
        simp only [hr] at h
        cases hm : mergeTreesK tl tr with
        | none => simp [hm] at h
        | some tm =>
          simp only [hm] at h
          rw [evalTree_stepNodeK n s wft maxLen k w hmax h M', evalTree_mergeTreesK hm M',
            evalTree_foldTreeDCK n s wft maxLen hmax z hz d l hl M',
            evalTree_foldTreeDCK n s wft maxLen hmax z hz d r hr M']
          simp only [DistTree.toList, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
          split_ifs <;> omega

def treeStepCheckK (n s d : ℕ) (prev target : DistTree) : Bool :=
  let m := 2 * n + 9
  let isFinal := Nat.beq (s + 1) m
  let maxLen := 1 + (m - (s + 1)) - 2 * (n + 1 - (s + 1))
  match foldTreeDCK (stepNodeK isFinal (delayNewSig n s) maxLen) (zeroTree target) d prev with
  | some res => treeEqK res target
  | none => false

theorem evalTree_chunk_of_checkK (n s d : ℕ) (src target : DistTree)
    (hchk : treeStepCheckK n s d src target = true) :
    ∀ M', evalTree target M' =
      if fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) (s + 1) M' = true then
        (src.toList.map (fun sw =>
          sw.2 * (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s)
            (sw.1 : Multiset (ℕ × ℕ))).count M')).sum
      else 0 := by
  set maxLen := 1 + (2 * n + 9 - (s + 1)) - 2 * (n + 1 - (s + 1))
  change (match foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) (delayNewSig n s) maxLen)
      (zeroTree target) d src with
    | some res => treeEqK res target
    | none => false) = true at hchk
  cases hres : foldTreeDCK (stepNodeK (Nat.beq (s + 1) (2 * n + 9)) (delayNewSig n s) maxLen)
      (zeroTree target) d src with
  | none => rw [hres] at hchk; exact False.elim (Bool.false_ne_true hchk)
  | some res =>
    rw [hres] at hchk
    have heq : res = target := treeEqK_eq_true hchk
    subst heq
    exact evalTree_foldTreeDCK n s (delayNewSig n s) maxLen rfl
      (zeroTree res) (evalTree_zeroTree res) d src hres

theorem evalTree_of_treeStepCheckK (n s d : ℕ) (prev target : DistTree)
    (hprev : ∀ M, evalTree prev M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s M)
    (hchk : treeStepCheckK n s d prev target = true) :
    ∀ M', evalTree target M' =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (s + 1) M' := by
  intro M'
  rw [evalTree_chunk_of_checkK n s d prev target hchk M']
  unfold prunedDP
  rw [filterDist_apply, stepDist_apply]
  rw [evalDist_weighted_sum prev.toList
    (prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s)
    hprev (fun M => (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s) M).count M')]
  rfl

/-- Sparse partial-tree adder into a target skeleton (for low-RAM chunked verification). -/
def addNodeIntoK (k w : ℕ) (acc : Option DistTree) : Option DistTree :=
  match acc with
  | none => none
  | some t => addToTreeK k w t

private theorem evalTree_foldTree_addNodeIntoK (src : DistTree) :
    ∀ {acc res : DistTree},
      foldTree addNodeIntoK src (some acc) = some res →
      ∀ M, evalTree res M = evalTree src M + evalTree acc M := by
  induction src with
  | empty =>
    intro acc res h M
    simp only [foldTree, Option.some.injEq] at h; subst h; simp
  | node k w l r ihl ihr =>
    intro acc res h M
    unfold foldTree at h
    have hnone : ∀ k0 w0, addNodeIntoK k0 w0 none = none := fun _ _ => rfl
    cases hl : foldTree addNodeIntoK l (some acc) with
    | none => rw [hl, hnone, foldTree_none _ hnone] at h; simp at h
    | some t1 =>
      rw [hl] at h
      cases hmid : addNodeIntoK k w (some t1) with
      | none => rw [hmid, foldTree_none _ hnone] at h; simp at h
      | some t2 =>
        rw [hmid] at h
        unfold addNodeIntoK at hmid
        rw [ihr h M, evalTree_addToTreeK k w hmid M, ihl hl M, evalTree_node]
        omega

private theorem evalTree_foldTreeDCK_addNodeIntoK (z : DistTree) (hz : ∀ M, evalTree z M = 0) :
    ∀ (d : ℕ) (src : DistTree) {res : DistTree},
      foldTreeDCK addNodeIntoK z d src = some res →
      ∀ M, evalTree res M = evalTree src M
  | 0, src, res, h, M => by
    unfold foldTreeDCK at h
    rw [evalTree_foldTree_addNodeIntoK src h M, hz M, Nat.add_zero]
  | d + 1, .empty, res, h, M => by
    simp only [foldTreeDCK, Option.some.injEq] at h; subst h; simp [hz M]
  | d + 1, .node k w l r, res, h, M => by
    unfold foldTreeDCK at h
    cases hl : foldTreeDCK addNodeIntoK z d l with
    | none => simp [hl] at h
    | some tl =>
      simp only [hl] at h
      cases hr : foldTreeDCK addNodeIntoK z d r with
      | none => simp [hr] at h
      | some tr =>
        simp only [hr] at h
        cases hm : mergeTreesK tl tr with
        | none => simp [hm] at h
        | some tm =>
          simp only [hm] at h
          unfold addNodeIntoK at h
          rw [evalTree_addToTreeK k w h M, evalTree_mergeTreesK hm M,
            evalTree_foldTreeDCK_addNodeIntoK z hz d l hl M,
            evalTree_foldTreeDCK_addNodeIntoK z hz d r hr M, evalTree_node]
          omega

def addIntoZero (d : ℕ) (src tgt : DistTree) : Option DistTree :=
  foldTreeDCK addNodeIntoK (zeroTree tgt) d src

theorem evalTree_addIntoZero (d : ℕ) (src tgt res : DistTree)
    (h : addIntoZero d src tgt = some res) (M : Multiset (ℕ × ℕ)) :
    evalTree res M = evalTree src M :=
  evalTree_foldTreeDCK_addNodeIntoK (zeroTree tgt) (evalTree_zeroTree tgt) d src h M

def sumTrees2Check (d : ℕ) (p0 p1 tgt : DistTree) : Bool :=
  match addIntoZero d p0 tgt with
  | none => false
  | some t0 =>
      match addIntoZero d p1 tgt with
      | none => false
      | some t1 =>
          match mergeTreesK t0 t1 with
          | none => false
          | some res => treeEqK res tgt

theorem evalTree_of_sumTrees2Check (d : ℕ) (p0 p1 tgt : DistTree)
    (h : sumTrees2Check d p0 p1 tgt = true) (M : Multiset (ℕ × ℕ)) :
    evalTree tgt M = evalTree p0 M + evalTree p1 M := by
  unfold sumTrees2Check at h
  cases h0 : addIntoZero d p0 tgt with
  | none => simp [h0] at h
  | some t0 =>
    simp only [h0] at h
    cases h1 : addIntoZero d p1 tgt with
    | none => simp [h1] at h
    | some t1 =>
      simp only [h1] at h
      cases hm : mergeTreesK t0 t1 with
      | none => simp [hm] at h
      | some res =>
        simp only [hm] at h
        have heq := treeEqK_eq_true h
        subst heq
        rw [evalTree_mergeTreesK hm M, evalTree_addIntoZero d p0 res t0 h0 M,
          evalTree_addIntoZero d p1 res t1 h1 M]

def sumTrees4Check (d : ℕ) (p0 p1 p2 p3 tgt : DistTree) : Bool :=
  match addIntoZero d p0 tgt with
  | none => false
  | some t0 =>
      match addIntoZero d p1 tgt with
      | none => false
      | some t1 =>
          match mergeTreesK t0 t1 with
          | none => false
          | some t01 =>
              match addIntoZero d p2 tgt with
              | none => false
              | some t2 =>
                  match addIntoZero d p3 tgt with
                  | none => false
                  | some t3 =>
                      match mergeTreesK t2 t3 with
                      | none => false
                      | some t23 =>
                          match mergeTreesK t01 t23 with
                          | none => false
                          | some res => treeEqK res tgt

theorem evalTree_of_sumTrees4Check (d : ℕ) (p0 p1 p2 p3 tgt : DistTree)
    (h : sumTrees4Check d p0 p1 p2 p3 tgt = true) (M : Multiset (ℕ × ℕ)) :
    evalTree tgt M = evalTree p0 M + evalTree p1 M + evalTree p2 M + evalTree p3 M := by
  unfold sumTrees4Check at h
  cases h0 : addIntoZero d p0 tgt with
  | none => simp [h0] at h
  | some t0 =>
    simp only [h0] at h
    cases h1 : addIntoZero d p1 tgt with
    | none => simp [h1] at h
    | some t1 =>
      simp only [h1] at h
      cases hm01 : mergeTreesK t0 t1 with
      | none => simp [hm01] at h
      | some t01 =>
        simp only [hm01] at h
        cases h2 : addIntoZero d p2 tgt with
        | none => simp [h2] at h
        | some t2 =>
          simp only [h2] at h
          cases h3 : addIntoZero d p3 tgt with
          | none => simp [h3] at h
          | some t3 =>
            simp only [h3] at h
            cases hm23 : mergeTreesK t2 t3 with
            | none => simp [hm23] at h
            | some t23 =>
              simp only [hm23] at h
              cases hm : mergeTreesK t01 t23 with
              | none => simp [hm] at h
              | some res =>
                simp only [hm] at h
                have heq := treeEqK_eq_true h
                subst heq
                rw [evalTree_mergeTreesK hm M, evalTree_mergeTreesK hm01 M,
                  evalTree_mergeTreesK hm23 M,
                  evalTree_addIntoZero d p0 res t0 h0 M,
                  evalTree_addIntoZero d p1 res t1 h1 M,
                  evalTree_addIntoZero d p2 res t2 h2 M,
                  evalTree_addIntoZero d p3 res t3 h3 M]
                omega

theorem evalTree_of_split2 (n s d dm : ℕ) (k0 w0 : ℕ) (q0 q1 p0 p1 target : DistTree)
    (hprev : ∀ M, evalTree (N k0 w0 q0 q1) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s M)
    (h0 : treeStepCheckK n s d (N k0 w0 q0 E) p0 = true)
    (h1 : treeStepCheckK n s d q1 p1 = true)
    (hm : sumTrees2Check dm p0 p1 target = true) :
    ∀ M', evalTree target M' =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (s + 1) M' := by
  intro M'
  rw [evalTree_of_sumTrees2Check dm p0 p1 target hm M',
    evalTree_chunk_of_checkK n s d (N k0 w0 q0 E) p0 h0 M',
    evalTree_chunk_of_checkK n s d q1 p1 h1 M']
  unfold prunedDP
  rw [filterDist_apply, stepDist_apply]
  have hstep : (delaySigSchedule n).stepInfo s = delayStepInfo (2 * n + 9) s := rfl
  have hnew : (delaySigSchedule n).newSig s = delayNewSig n s := rfl
  rw [hstep, hnew]
  rw [← evalDist_weighted_sum (N k0 w0 q0 q1).toList
    (prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s)
    hprev (fun M => (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s) M).count M')]
  simp only [DistTree.toList, List.append_nil,
    List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  split_ifs <;> omega

theorem evalTree_of_split4 (n s d dm : ℕ) (k0 w0 kL wL kR wR : ℕ)
    (q0 q1 q2 q3 p0 p1 p2 p3 target : DistTree)
    (hprev : ∀ M, evalTree (N k0 w0 (N kL wL q0 q1) (N kR wR q2 q3)) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s M)
    (h0 : treeStepCheckK n s d (N k0 w0 (N kL wL q0 E) (L kR wR)) p0 = true)
    (h1 : treeStepCheckK n s d q1 p1 = true)
    (h2 : treeStepCheckK n s d q2 p2 = true)
    (h3 : treeStepCheckK n s d q3 p3 = true)
    (hm : sumTrees4Check dm p0 p1 p2 p3 target = true) :
    ∀ M', evalTree target M' =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) (s + 1) M' := by
  intro M'
  rw [evalTree_of_sumTrees4Check dm p0 p1 p2 p3 target hm M',
    evalTree_chunk_of_checkK n s d (N k0 w0 (N kL wL q0 E) (L kR wR)) p0 h0 M',
    evalTree_chunk_of_checkK n s d q1 p1 h1 M',
    evalTree_chunk_of_checkK n s d q2 p2 h2 M',
    evalTree_chunk_of_checkK n s d q3 p3 h3 M']
  unfold prunedDP
  rw [filterDist_apply, stepDist_apply]
  have hstep : (delaySigSchedule n).stepInfo s = delayStepInfo (2 * n + 9) s := rfl
  have hnew : (delaySigSchedule n).newSig s = delayNewSig n s := rfl
  rw [hstep, hnew]
  rw [← evalDist_weighted_sum (N k0 w0 (N kL wL q0 q1) (N kR wR q2 q3)).toList
    (prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) s)
    hprev (fun M => (rawTransitions (delayStepInfo (2 * n + 9) s) (delayNewSig n s) M).count M')]
  simp only [DistTree.toList, List.append_nil, List.map_nil, List.sum_nil,
    List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  split_ifs <;> omega

theorem evalTree_init (n : ℕ) :
    ∀ M, evalTree (L 0 1) M =
      prunedDP (delaySigSchedule n) (fullPathKeep (2 * n + 9) (delayNoEarlierNbr n)) 0 M := by
  intro M
  unfold prunedDP
  rw [filterDist_apply]
  have hkeep0 : fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) 0 0 = true := by
    change fullPathKeep (2 * n + 9) (delayNoEarlierNbr n) 0 (Multiset.ofList []) = true
    rw [← scanKeepK_eq_fullPathKeep n 0 []]
    unfold scanKeepK
    have hle : Nat.ble 0 (1 + (2 * n + 9) - 2 * (n + 1)) = true :=
      Nat.ble_eq.mpr (by omega)
    change (match Nat.ble 0 (1 + (2 * n + 9) - 2 * (n + 1)) with | false => false | true => true) = true
    rw [hle]
  have hunp : unpackState 0 = [] := rfl
  by_cases hM : M = 0
  · subst hM; simp [L, hunp, hkeep0]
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

/-! ### Exact Chunked Zero-Typeclass Tree DP Verification for n = 4 (a 4 = 32096768008) -/

section CaseN4

private def t4_1 : DistTree := (L 46 1)
private def t4_2 : DistTree := (L 2981 1)
private def t4_3 : DistTree := (L 190812 1)
private def t4_4 : DistTree := (L 12211987 1)
private def t4_5 : DistTree := (L 781567178 1)
private def t4_6 : DistTree := (N 714458314 1 (L 628175754 1) (L 50020299402 1))
private def t4_7 : DistTree := (N 713671882 1 (N 577844106 1 (N 9028810 1 (L 7418698 1) (L 474800970 1)) (N 644952714 1 (L 628175498 2) (L 712061770 1))) (N 49866920586 1 (N 40203248266 2 (L 762393226 1) (L 45725332106 2)) (N 3201299161738 1 (L 49969967754 1) E)))
private def t4_8 : DistTree := (N 713663690 1 (N 474796682 8 (N 7942794 1 (N 6894410 2 (N 5034762 2 (N 107722 1 (L 78602 1) E) (L 5038858 1)) (N 7418506 4 (L 6894474 1) (L 7680650 3))) (N 11117770 1 (N 9515658 3 (N 9020618 2 (L 8991498 2) E) (L 11088650 1)) (N 322491146 1 (L 11612810 1) (L 441246538 1)))) (N 625787530 4 (N 577319818 1 (N 508351114 1 (N 491577994 2 (L 474800778 4) E) (L 575464202 1)) (N 578368138 1 (L 577843850 8) (L 609018506 2))) (N 711537482 1 (N 644428426 1 (N 642564746 1 (L 627651210 4) E) (L 709677834 1)) (N 712323722 2 (L 712061578 4) (L 713634570 1))))) (N 45724807818 2 (N 36982022794 4 (N 761868938 1 (N 747188874 1 (N 743232138 1 (L 714158730 2) E) (L 760005258 1)) (N 778646154 1 (L 776782474 1) (L 30387262090 4))) (N 41276973706 2 (N 40203231882 6 (N 40169693834 2 (L 40050934410 2) E) (L 40236786314 1)) (N 45675000458 4 (L 45571953290 4) (L 45722944138 2)))) (N 50001126026 1 (N 49866908298 2 (N 49714348682 1 (N 48793166474 2 (L 47870419594 1) E) (L 49833366154 1)) (N 49967579786 1 (L 49883685514 1) (L 49969443466 1))) (N 3198077936266 2 (N 2926421254794 3 (L 2573007889034 3) (L 3191482917514 2)) (N 3201265607306 1 (L 3201146331786 1) (L 204883146351242 1))))))
private def t4_9 : DistTree := (N 713925258 2 (N 238338762 1 (N 7414410 16 (N 3723978 1 (N 90762 1 (N 74506 4 (N 49866 4 (N 1162 1 (L 714 1) E) (N 58058 1 (L 53962 2) E)) (N 78474 8 (N 74634 1 (L 74570 2) E) (N 86666 3 (L 82570 8) E))) (N 144010 3 (N 111242 8 (N 107658 4 (L 107210 4) E) (N 140426 2 (L 139978 2) E)) (N 176778 1 (N 173194 1 (L 172746 1) E) (N 3719882 2 (L 3457738 3) E)))) (N 5821066 1 (N 5038730 8 (N 4776778 1 (N 4776714 2 (L 4772618 3) E) (N 5034634 16 (L 5030538 32) E)) (N 5554826 5 (N 5300874 6 (L 5296778 9) E) (N 5816970 2 (L 5563018 2) E))) (N 6902410 5 (N 6890314 3 (N 6873802 2 (L 6869706 3) E) (N 6894218 32 (L 6890378 2) E)) (N 7135882 6 (N 7131786 9 (L 6906506 2) E) (L 7385738 16))))) (N 11059914 2 (N 9020106 3 (N 8970954 1 (N 7910026 2 (N 7676554 5 (L 7647882 5) E) (N 8962762 3 (L 7938698 2) E)) (N 8991370 16 (N 8987530 1 (L 8987402 3) E) (N 9003658 1 (L 8995466 9) E))) (N 9482890 5 (N 9224842 5 (N 9024138 9 (L 9020554 3) E) (N 9282186 5 (L 9233034 2) E)) (N 9773706 4 (N 9745034 4 (L 9511562 5) E) (N 10035850 1 (L 10007178 1) E)))) (N 11154058 2 (N 11096714 2 (N 11084618 1 (N 11084554 2 (L 11064010 1) E) (N 11092618 6 (L 11088522 8) E)) (N 11121290 6 (N 11117706 2 (L 11117258 2) E) (N 11150474 1 (L 11150026 1) E))) (N 11608714 2 (N 11379338 2 (N 11326090 1 (L 11321994 2) E) (N 11580042 2 (L 11412106 1) E)) (N 12104330 1 (N 11870858 1 (L 11842186 1) E) (L 12133002 1)))))) (N 594584202 8 (N 491561610 16 (N 441770634 2 (N 356041354 2 (N 322486922 16 (N 322224778 24 (L 305713930 1) E) (N 339268234 4 (L 322491018 8) E)) (N 440984394 1 (N 439931594 1 (L 372556426 1) E) (N 441246346 16 (L 441242250 24) E))) (N 474538634 8 (N 473215626 12 (N 456708746 4 (L 442028682 1) E) (N 474534538 12 (L 473477770 8) E)) (N 475570826 4 (N 475308682 8 (L 474784394 36) E) (N 491315850 2 (L 490254986 2) E)))) (N 577299146 1 (N 574145226 1 (N 508088970 1 (N 506770058 1 (L 492348042 1) E) (N 508863114 1 (L 508338826 8) E)) (N 575464074 8 (N 575455882 24 (L 575202058 1) E) (N 576242314 1 (L 575726218 4) E))) (N 577839754 12 (N 577331850 1 (N 577319562 24 (L 577315722 1) E) (N 577811082 12 (L 577561226 4) E)) (N 590922378 2 (N 578364042 1 (L 578335370 1) E) (L 594076298 2))))) (N 708100810 1 (N 626565770 1 (N 623948426 6 (N 608756362 2 (N 607695498 2 (L 595108490 1) E) (N 609788554 1 (L 609002122 16) E)) (N 625533578 2 (N 625525386 6 (L 624472714 2) E) (N 626041482 7 (L 625779338 12) E))) (N 642556554 4 (N 627876490 7 (N 627647114 6 (L 627618442 6) E) (N 642302602 1 (L 640725642 1) E)) (N 644424330 1 (N 644395658 1 (L 642818698 2) E) (L 644653706 2)))) (N 712057482 8 (N 711512778 1 (N 709677706 8 (N 709673610 16 (L 709415690 1) E) (N 710197898 2 (L 709939850 4) E)) (N 711545482 2 (N 711537290 16 (L 711533386 1) E) (N 712028810 8 (L 711774858 4) E))) (N 713638538 4 (N 713605834 1 (N 712319626 2 (L 712290954 2) E) (N 713634442 8 (L 713630474 1) E)) (N 713667210 4 (N 713663626 1 (L 713663178 1) E) (L 713867914 2))))))) (N 45722935946 6 (N 30437319306 2 (N 761836170 1 (N 731161226 1 (N 728289930 1 (N 714388106 2 (N 714154634 2 (L 714125962 2) E) (N 724877962 1 (L 714416778 2) E)) (N 730382986 1 (N 729064074 1 (L 728801930 4) E) (N 730899082 1 (L 730440330 1) E))) (N 747184778 1 (N 743219850 8 (N 742969994 1 (L 741651082 1) E) (N 747156106 1 (L 743744138 1) E)) (N 759743114 1 (N 758166154 1 (L 747414154 1) E) (N 760259210 2 (L 759997066 4) E)))) (N 778871434 3 (N 776524426 1 (N 774943370 2 (N 762094218 2 (L 761864842 1) E) (N 776520330 2 (L 775205514 1) E)) (N 777298570 1 (N 777036426 3 (L 776774282 4) E) (N 778642058 2 (L 778613386 2) E))) (N 30303105674 4 (N 780968586 1 (N 780739210 1 (L 780710538 1) E) (N 28239778442 8 (L 20639433354 8) E)) (N 30387249802 18 (N 30386987658 27 (L 30370484874 4) E) (L 30420804234 3))))) (N 40201134730 9 (N 39966519946 2 (N 36981760650 4 (N 36829708938 8 (N 32534471306 4 (L 31460991626 6) E) (N 36980699786 4 (L 36948468362 8) E)) (N 37015560842 4 (N 36982792842 2 (L 36982006410 27) E) (N 38977184394 6 (L 38054437514 3) E))) (N 40168370826 2 (N 40050926218 6 (N 40050401930 18 (L 40034157194 2) E) (N 40100733578 1 (L 40067703434 3) E)) (N 40170463882 1 (N 40169677450 18 (L 40169431690 2) E) (L 40185143946 3)))) (N 45571941002 18 (N 41274876554 2 (N 40236524170 1 (N 40234689162 1 (L 40202969738 9) E) (N 41243419274 4 (L 41124143754 4) E)) (N 45538398858 8 (N 45419381386 8 (L 41276711562 2) E) (N 45571691146 4 (L 45570372234 4) E))) (N 45674996362 4 (N 45672612490 8 (N 45588718218 6 (L 45572465290 3) E) (N 45674967690 4 (L 45674476170 8) E)) (N 45721105034 2 (N 45706158730 6 (L 45691740810 3) E) (L 45722681994 2)))))) (N 2563259802250 6 (N 49833104010 1 (N 47870157450 1 (N 46748705418 2 (N 45724803722 2 (N 45724775050 2 (L 45723198090 3) E) (N 46644109962 2 (L 45725033098 3) E)) (N 47566856842 4 (N 46798512778 1 (L 46794842762 1) E) (N 47868322442 1 (L 47820087946 4) E))) (N 49697571466 1 (N 48791069322 2 (N 48759612042 4 (L 48640336522 4) E) (N 49613419146 1 (L 48792904330 2) E)) (N 49731117706 2 (N 49714340490 4 (L 49714078346 8) E) (N 49831785098 1 (L 49747632778 1) E)))) (N 49969410698 1 (N 49881588362 1 (N 49848558218 2 (N 49833878154 1 (L 49833353866 8) E) (N 49866646154 4 (L 49864811146 4) E)) (N 49967317642 1 (N 49965740682 1 (L 49883423370 1) E) (N 49967833738 2 (L 49967571594 4) E))) (N 50000863882 1 (N 49982513802 1 (N 49969668746 2 (L 49969439370 1) E) (N 49999028874 1 (L 49986183818 1) E)) (N 1944784773770 9 (N 50017641098 1 (L 50015806090 1) E) (L 2366849458826 9))))) (N 3192555872906 2 (N 2926419157642 3 (N 2575154324106 2 (N 2572991111818 3 (N 2572923216522 3 (L 2570860405386 6) E) (N 2573057172106 1 (L 2573006840458 12) E)) (N 2923200029322 9 (N 2916605010570 9 (L 2641726317194 3) E) (N 2926387700362 6 (L 2926268424842 6) E))) (N 3189335433866 4 (N 3063706854026 2 (N 2995138372234 1 (L 2926420992650 3) E) (N 3181718315658 4 (L 3122762654346 3) E)) (N 3191482131082 6 (N 3191466140298 2 (L 3191381729930 2) E) (L 3191515685514 1)))) (N 3201265345162 1 (N 3200072065674 2 (N 3198075839114 2 (N 3198044381834 4 (L 3197925106314 4) E) (N 3199149318794 1 (L 3198077674122 2) E)) (N 3201145807498 2 (N 3201129554570 1 (L 3201028629130 1) E) (N 3201263510154 1 (L 3201162584714 1) E))) (N 204873365234314 2 (N 187290960306826 4 (N 164672504898186 4 (L 3201280025226 1) E) (N 204676987921034 3 (L 204254906720906 3) E)) (N 204883129574026 1 (N 204883012133514 1 (L 204880998867594 2) E) (L 13112521366479498 1))))))))
private def q4_10_0 : DistTree := (N 439923338 48 (N 7918218 3 (N 184970 2 (N 107146 64 (N 53962 48 (N 1674 16 (N 778 16 (N 650 16 (L 10 2) (L 714 36)) (N 906 3 (L 842 7) (L 1162 36))) (N 49802 64 (N 2698 3 (L 2186 7) (L 45706 128)) (N 53898 32 (L 49866 80) E))) (N 74506 80 (N 58122 12 (N 57994 16 (L 54026 20) (L 58058 28)) (N 74378 128 (L 58186 5) E)) (N 82570 46 (N 74634 28 (L 74570 48) (L 78474 128)) (N 90762 8 (L 86666 20) E)))) (N 140938 20 (N 119434 10 (N 107658 80 (N 107338 20 (L 107210 80) (L 107402 12)) (N 115338 32 (L 111242 46) E)) (N 140042 20 (N 139914 32 (L 123530 4) (L 139978 48)) (N 140426 48 (L 140170 5) E))) (N 172810 12 (N 156298 2 (N 148106 10 (L 144010 20) (L 152202 8)) (N 172746 28 (L 172682 16) E)) (N 174218 5 (N 173194 28 (L 172874 5) (L 173706 12)) (N 180874 4 (L 176778 8) E))))) (N 5816970 11 (N 4776586 64 (N 3719882 37 (N 3457674 48 (N 3191434 144 (L 189066 2) (L 3453578 96)) (N 3715722 64 (L 3457738 53) (L 3719818 32))) (N 4768394 144 (N 3723978 22 (L 3723914 16) (L 3724042 9)) (N 4772618 53 (L 4772490 96) E))) (N 5284490 120 (N 5030538 204 (N 4776778 22 (L 4776714 37) (L 5022346 216)) (N 5038730 80 (L 5034634 128) E)) (N 5554826 23 (N 5300874 25 (L 5296778 35) (L 5546634 64)) (N 5808778 32 (L 5563018 10) E)))) (N 7119498 120 (N 6873930 9 (N 6869706 53 (N 6861450 144 (L 5821066 6) (L 6869642 48)) (N 6873802 37 (L 6873738 32) E)) (N 6894218 204 (N 6890314 53 (L 6890122 144) (L 6890378 37)) (N 6906506 11 (L 6902410 23) E))) (N 7414410 120 (N 7385738 120 (N 7135882 25 (L 7131786 35) (L 7381642 72)) (N 7398026 20 (L 7393930 32) E)) (N 7676554 31 (N 7647882 31 (L 7643786 32) (L 7660170 5)) (N 7910026 15 (L 7905930 16) E)))))) (N 11125386 20 (N 9740938 24 (N 9020106 53 (N 8987274 96 (N 8962762 53 (N 8958602 96 (L 7938698 15) (L 8962698 48)) (N 8970954 22 (L 8970890 16) (L 8971018 9))) (N 8995466 35 (N 8987530 22 (L 8987402 53) (L 8991370 128)) (N 9020042 48 (L 9003658 6) E))) (N 9224842 23 (N 9028234 32 (N 9020554 53 (L 9020298 9) (L 9024138 35)) (N 9216650 64 (L 9036426 3) E)) (N 9482890 31 (N 9282186 23 (L 9233034 10) (L 9478794 32)) (N 9511562 31 (L 9495178 5) E)))) (N 11063946 16 (N 10007178 10 (N 9773706 44 (N 9749130 19 (L 9745034 44) (L 9757322 5)) (N 10003082 8 (L 9806474 19) E)) (N 11055754 64 (N 10035850 10 (L 10011274 4) (L 10068618 4)) (N 11059914 37 (L 11059850 32) E))) (N 11092618 25 (N 11084554 37 (N 11064074 9 (L 11064010 22) (L 11084426 64)) (N 11088522 80 (L 11084618 22) E)) (N 11117386 9 (N 11117194 32 (L 11096714 10) (L 11117258 37)) (N 11121290 25 (L 11117706 37) E))))) (N 12133002 16 (N 11575946 16 (N 11158154 5 (N 11150090 9 (N 11149962 16 (L 11129482 5) (L 11150026 22)) (N 11150986 9 (L 11150474 22) (L 11154058 10))) (N 11326090 6 (N 11313802 32 (L 11162250 5) (L 11321994 11)) (N 11412106 6 (L 11379338 11) E))) (N 11846282 4 (N 11674250 3 (N 11588234 3 (L 11580042 15) (L 11608714 15)) (N 11842186 10 (L 11838090 8) E)) (N 12104330 16 (N 11903626 4 (L 11870858 10) (L 12100234 8)) (N 12112522 3 (L 12108426 7) E)))) (N 322224778 117 (N 238338762 17 (N 238072458 48 (N 12198538 3 (L 12165770 7) (L 221295242 64)) (N 238338698 16 (L 238334602 32) E)) (N 305713930 17 (N 305709706 48 (L 305447562 64) (L 305713802 32)) (N 322216586 162 (L 321954442 243) E))) (N 355508874 44 (N 338993802 62 (N 322486922 84 (L 322478730 108) (L 322491018 52)) (N 339268234 13 (L 339255946 48) E)) (N 372548234 16 (N 356041354 8 (L 356033162 24) (L 372286090 24)) (N 439661194 64 (L 372556426 5) E))))))) (N 644424330 8 (N 577299082 16 (N 490250890 12 (N 456708746 13 (N 441246346 84 (N 440984202 48 (N 439931594 17 (L 439931530 16) (L 440980106 64)) (N 441229962 243 (L 440984394 17) (L 441242250 117))) (N 442028682 5 (N 441770634 8 (L 441754250 44) (L 442016394 24)) (N 456696458 48 (L 456434314 62) E))) (N 474522250 162 (N 473473674 36 (N 473211530 54 (L 472687242 162) (L 473215626 72)) (N 473485962 13 (L 473477770 51) E)) (N 475308682 22 (N 474538634 51 (L 474534538 72) (L 474784394 162)) (N 489464458 44 (L 475570826 12) E)))) (N 574141066 32 (N 506765962 8 (N 491561610 44 (N 491299466 44 (L 490254986 11) (L 491315850 11)) (N 506241674 24 (L 492348042 2) E)) (N 508338826 24 (N 508076682 24 (L 506770058 7) (L 508088970 7)) (N 573616778 64 (L 508863114 2) E))) (N 575455882 117 (N 575201930 32 (N 574145226 17 (L 574145162 16) (L 575193738 64)) (N 575447690 162 (L 575202058 17) E)) (N 576234122 16 (N 575709834 62 (L 575464074 52) (L 575726218 13)) (N 577286794 64 (L 576242314 5) E))))) (N 623682186 72 (N 590389898 44 (N 577806986 54 (N 577319562 117 (N 577315466 64 (L 577299146 17) (L 577315722 17)) (N 577544842 62 (L 577331850 5) (L 577561226 13))) (N 578331274 8 (N 577823370 13 (L 577811082 72) (L 577839754 72)) (N 578364042 7 (L 578335370 7) E))) (N 606904970 44 (N 594076298 8 (N 590922378 8 (L 590914186 24) (L 594059914 44)) (N 595108490 2 (L 594584202 22) E)) (N 608756362 11 (N 607695498 11 (L 607691402 12) (L 608739978 44)) (N 609788554 2 (L 609002122 44) E)))) (N 627630730 8 (N 625525386 45 (N 624472714 19 (N 623948426 45 (L 623944330 36) (L 624468618 12)) (N 625517194 72 (L 624476810 8) E)) (N 626565770 4 (N 625779338 72 (L 625533578 19) (L 626041482 20)) (N 627618442 45 (L 627614346 36) E))) (N 640725642 8 (N 628662922 2 (N 627876490 20 (L 627647114 45) (L 628138634 18)) (N 640721546 8 (L 640459402 16) E)) (N 642818698 4 (N 642302602 8 (L 642294410 16) (L 642556554 16)) (N 644395658 8 (L 644391562 8) E)))))) (N 724869770 16 (N 712057482 51 (N 710189706 24 (N 709415562 32 (N 708096650 32 (N 644915850 4 (L 644653706 4) (L 707834506 48)) (N 708100810 17 (L 708100746 16) (L 709411466 48))) (N 709677706 52 (N 709665418 108 (L 709415690 17) (L 709673610 84)) (N 709939850 13 (L 709927562 48) E))) (N 711537290 84 (N 711512778 17 (N 711504522 48 (L 710197898 8) (L 711512714 16)) (N 711533386 17 (L 711533194 48) E)) (N 712024714 36 (N 711762570 48 (L 711545482 8) (L 711774858 13)) (N 712037002 13 (L 712028810 51) E)))) (N 713667210 13 (N 713630346 32 (N 713601674 32 (N 712290954 11 (L 712286858 12) (L 712319626 11)) (N 713605834 17 (L 713605770 16) E)) (N 713663114 16 (N 713634442 52 (L 713630474 17) (L 713638538 13)) (N 713663626 17 (L 713663178 17) E))) (N 714154634 11 (N 713925258 8 (N 713859722 24 (L 713671306 13) (L 713867914 8)) (N 714125962 11 (L 714121866 12) E)) (N 714416778 19 (N 714388106 19 (L 714384010 12) (L 714392202 8)) (N 724607626 24 (L 714449546 8) E))))) (N 760259210 4 (N 742969994 7 (N 730440330 5 (N 728801930 12 (N 728277642 24 (L 724877962 5) (L 728289930 5)) (N 730374794 16 (L 729064074 2) (L 730382986 5))) (N 741646986 8 (N 731161226 4 (L 730899082 2) (L 741122698 24)) (N 742957706 24 (L 741651082 7) E))) (N 747938442 2 (N 747156106 7 (N 743744138 2 (L 743219850 24) (L 747152010 8)) (N 747414154 2 (L 747184778 7) E)) (N 759734922 16 (N 758162058 8 (L 757899914 16) (L 758166154 8)) (N 759997066 16 (L 759743114 8) E)))) (N 776524426 12 (N 774939274 16 (N 762094218 4 (N 761836170 8 (L 761832074 8) (L 761864842 8)) (N 774677130 32 (L 762356362 4) E)) (N 775209610 5 (N 775201418 8 (L 774943370 20) (L 775205514 12)) (N 776520330 20 (L 776512138 32) E))) (N 778642058 20 (N 778609290 16 (N 777036426 10 (L 776774282 32) (L 777298570 4)) (N 778621578 5 (L 778613386 20) E)) (N 780706442 8 (N 779133578 8 (L 778871434 10) (L 779395722 2)) (N 780714634 5 (L 780710538 12) E))))))))
private def q4_10_1 : DistTree := (N 49833104010 9 (N 41241322122 8 (N 36949238410 8 (N 30386201226 144 (N 28223001226 16 (N 20639163018 81 (N 781492874 2 (N 780968586 4 (L 780771978 5) (L 781230730 2)) (N 19565691530 16 (L 15253680778 16) (L 20622385802 108))) (N 22786646666 12 (N 20639433354 35 (L 20639425162 54) (L 21713166986 18)) (N 28155622026 16 (L 23843611274 8) E))) (N 30285800074 72 (N 28273320586 12 (N 28239766154 81 (L 28239504010 108) (L 28239778442 35)) (N 29229359754 18 (L 28289835658 8) E)) (N 30370210442 72 (N 30303101578 18 (L 30302577290 54) (L 30303105674 22)) (N 30370484874 22 (L 30370472586 54) E)))) (N 32533684874 27 (N 31376319114 12 (N 30420804234 7 (N 30387249802 63 (L 30386987658 87) (L 30419755658 30)) (N 30437319306 5 (L 30436532874 18) E)) (N 31510274698 4 (N 31459943050 45 (L 31444214410 12) (L 31460991626 14)) (N 32517694090 8 (L 32433283722 8) E))) (N 36829708938 35 (N 36812931722 16 (N 32567239306 4 (L 32534471306 10) (L 36745294474 16)) (N 36829700746 54 (L 36829176458 108) E)) (N 36948206218 16 (N 36879508106 8 (L 36846477962 18) (L 36947145354 16)) (N 36948468362 35 (L 36948451978 108) E))))) (N 40049877642 72 (N 38054437514 7 (N 36982792842 5 (N 36980699786 22 (N 36979909258 72 (L 36963918474 18) (L 36980695690 18)) (N 36981760650 22 (L 36981744266 72) (L 36982006410 87))) (N 37819032202 12 (N 37015298698 8 (L 37013463690 8) (L 37015560842 10)) (N 38053388938 30 (L 38020883082 12) E))) (N 39932699274 48 (N 38976135818 45 (N 38892511882 12 (L 38086943370 4) (L 38960407178 12)) (N 39026467466 4 (L 38977184394 14) E)) (N 40033624714 48 (N 39966515850 12 (L 39966253706 24) (L 39966519946 14)) (N 40034157194 14 (L 40034149002 24) E)))) (N 40184095370 28 (N 40167580298 48 (N 40067703434 7 (N 40050926218 28 (L 40050401930 62) (L 40066654858 28)) (N 40100733578 3 (L 40100209290 8) E)) (N 40169431690 14 (N 40168370826 14 (L 40168366730 12) (L 40169415306 48)) (N 40170463882 3 (L 40169677450 62) E))) (N 40234689162 4 (N 40201921162 7 (N 40200872586 24 (L 40185143946 7) (L 40201134730 37)) (N 40234427018 4 (L 40202969738 37) E)) (N 41123619466 18 (N 41006441098 8 (L 40236524170 4) (L 41107366538 8)) (N 41140396682 6 (L 41124143754 11) E)))))) (N 45724803722 14 (N 45588718218 14 (N 45538136714 16 (N 45402604170 16 (N 41274614410 6 (N 41243419274 11 (L 41243157130 8) (L 41257837194 6)) (N 41276711562 7 (L 41274876554 7) (L 45318451850 16))) (N 45436150410 18 (N 45419373194 54 (L 45419111050 81) (L 45419381386 35)) (N 45536817802 16 (L 45452665482 12) E))) (N 45570372234 22 (N 45553590922 18 (N 45538398858 35 (L 45538386570 81) (L 45538910858 12)) (N 45570368138 18 (L 45569843850 54) E)) (N 45572465290 7 (N 45571691146 22 (L 45571678858 54) (L 45571941002 63)) (N 45588456074 12 (L 45586621066 12) E)))) (N 45691216522 12 (N 45674472074 16 (N 45672612490 35 (N 45672350346 16 (L 45670773386 16) (L 45672604298 54)) (N 45674443402 16 (L 45672866442 18) E)) (N 45674967690 22 (N 45674701450 18 (L 45674476170 35) (L 45674963594 18)) (N 45687546506 12 (L 45674996362 22) E))) (N 45721105034 14 (N 45706158730 14 (N 45704061578 12 (L 45691740810 7) (L 45705896586 12)) (N 45721100938 12 (L 45720838794 24) E)) (N 45723198090 7 (N 45722681994 14 (L 45722673802 24) (L 45722935946 28)) (N 45724775050 14 (L 45724770954 12) E))))) (N 48639812234 18 (N 47465669258 8 (N 46744511114 8 (N 46610555530 8 (N 45725295242 7 (L 45725033098 7) (L 46392189578 8)) (N 46644109962 5 (L 46643323530 18) (L 46660100746 4))) (N 46794318474 8 (N 46748705418 5 (L 46748181130 8) (L 46777541258 4)) (N 46798512778 3 (L 46794842762 3) E))) (N 47820087946 10 (N 47599624842 4 (N 47566070410 27 (L 47550079626 8) (L 47566856842 10)) (N 47819825802 8 (L 47817990794 8) E)) (N 47870157450 4 (N 47868060298 4 (L 47834505866 4) (L 47868322442 4)) (N 48623559306 8 (L 48522633866 8) E)))) (N 49697301130 24 (N 48790807178 6 (N 48759349898 8 (N 48656589450 6 (L 48640336522 11) (L 48757514890 8)) (N 48774029962 6 (L 48759612042 11) E)) (N 49613152906 16 (N 48792904330 7 (L 48791069322 7) (L 49596375690 24)) (N 49613419146 9 (L 49613415050 8) E))) (N 49731117706 5 (N 49714078346 32 (N 49697571466 9 (L 49697563274 16) (L 49713554058 36)) (N 49730331274 16 (L 49714340490 20) E)) (N 49831781002 8 (N 49747632778 3 (L 49747108490 8) (L 49831256714 24)) (N 49833091722 24 (L 49831785098 9) E))))))) (N 2995104817802 4 (N 2562186060426 12 (N 50000863882 4 (N 49967309450 16 (N 49866646154 19 (N 49848558218 5 (N 49833878154 3 (L 49833353866 32) (L 49847771786 16)) (N 49864811146 19 (L 49864549002 12) (L 49865335434 5))) (N 49965474442 16 (N 49881588362 4 (L 49881326218 4) (L 49883423370 4)) (N 49965740682 9 (L 49965736586 8) E))) (N 49969668746 5 (N 49969406602 8 (N 49967571594 20 (L 49967317642 9) (L 49967833738 5)) (N 49969439370 9 (L 49969410698 9) E)) (N 49986183818 3 (N 49981989514 8 (L 49969930890 5) (L 49982513802 3)) (N 49999028874 4 (L 49998766730 4) E)))) (N 1947988435594 6 (N 1807345820298 27 (N 50017641098 7 (N 50015806090 7 (L 50015543946 4) (L 50016068234 3)) (N 1320923734666 27 (L 50019738250 3) E)) (N 1944783987338 48 (N 1943711031946 18 (L 1939398763146 18) (L 1944767210122 64)) (N 1946931470986 8 (L 1944784773770 25) E))) (N 2366848410250 64 (N 2364701975178 27 (N 2082206163594 9 (L 2013503464074 12) (L 2357101372042 27)) (N 2366832681610 18 (L 2366764786314 18) E)) (N 2435484000906 8 (N 2366898741898 6 (L 2366849458826 25) (L 2368995893898 9)) (N 2557857276554 12 (L 2494539801226 12) E))))) (N 2916503822986 18 (N 2572990063242 32 (N 2570859356810 48 (N 2564333019786 8 (N 2563259277962 24 (L 2563225723530 48) (L 2563259802250 18)) (N 2570775732874 12 (L 2566446949002 4) (L 2570843628170 12))) (N 2572872622730 32 (N 2570909688458 4 (L 2570860405386 18) (L 2571849212554 8)) (N 2572923216522 11 (L 2572922954378 8) E))) (N 2631945200266 9 (N 2575020106378 4 (N 2573006840458 32 (L 2572991111818 11) (L 2573057172106 2)) (N 2575154324106 4 (L 2575137546890 4) E)) (N 2641726317194 6 (N 2641592099466 6 (L 2639578833546 9) (L 2641709539978 6)) (N 2914457526922 27 (L 2906840408714 27) E)))) (N 2926251647626 12 (N 2923166474890 27 (N 2916637778570 8 (N 2916604224138 48 (L 2916588233354 18) (L 2916605010570 25)) (N 2923047199370 27 (L 2917677965962 12) E)) (N 2924271411850 8 (N 2923199767178 18 (L 2923197932170 18) (L 2923200029322 25)) (N 2926150722186 12 (L 2925194158730 12) E))) (N 2926402118282 8 (N 2926385603210 12 (N 2926268424842 18 (L 2926267900554 24) (L 2926284677770 8)) (N 2926387700362 18 (L 2926387438218 12) E)) (N 2985223037578 6 (N 2926419157642 11 (L 2926418895498 8) (L 2926420992650 11)) (N 2994869936778 4 (L 2991917146762 6) E)))))) (N 3201129554570 5 (N 3191466140298 8 (N 3181717791370 18 (N 3120615170698 9 (N 3063572636298 4 (N 3044278837898 9 (L 2995138372234 2) (L 3060485628554 9)) (N 3063706854026 4 (L 3063690076810 4) (L 3112981537418 9))) (N 3175258825354 8 (N 3122745877130 6 (L 3122628436618 6) (L 3122762654346 6)) (N 3181701014154 27 (L 3180644573834 8) E))) (N 3189335433866 13 (N 3189234246282 8 (N 3182791533194 6 (L 3181718315658 13) (L 3183848497802 4)) (N 3189334647434 27 (L 3189318656650 8) E)) (N 3191381467786 6 (N 3190307725962 6 (L 3189368201866 4) (L 3191347913354 18)) (N 3191465353866 18 (L 3191381729930 8) E)))) (N 3198058799754 6 (N 3197908329098 8 (N 3192539095690 4 (N 3191515685514 2 (L 3191482131082 18) (L 3192421655178 4)) (N 3197807403658 8 (L 3192555872906 4) E)) (N 3198042284682 8 (N 3197925106314 13 (L 3197924582026 18) (L 3197941359242 6)) (N 3198044381834 13 (L 3198044119690 8) E))) (N 3199937847946 4 (N 3198880883338 4 (N 3198075839114 8 (L 3198075576970 6) (L 3198077674122 8)) (N 3199149318794 2 (L 3199115764362 4) E)) (N 3201028366986 4 (N 3200072065674 4 (L 3200055288458 4) (L 3201011589770 8)) (N 3201129030282 8 (L 3201028629130 5) E))))) (N 199856809878154 4 (N 164672437789322 20 (N 3201296802442 2 (N 3201263510154 5 (N 3201162584714 2 (L 3201145807498 8) (L 3201263248010 4)) (N 3201280025226 2 (L 3201265345162 5) E)) (N 164535065944714 12 (N 151478365364874 16 (L 124466225521290 16) (L 164048627344010 12)) (N 164671431156362 8 (L 164667085857418 8) E))) (N 187281179189898 12 (N 169070484300426 4 (N 164675659014794 2 (L 164672504898186 9) (L 164809876742794 3)) (N 187084801876618 16 (L 186662720676490 16) E)) (N 187290960306826 9 (N 187290826089098 8 (L 187288812823178 12) (L 187290943529610 8)) (N 196077238657674 3 (L 191688855822986 2) E)))) (N 204745556402826 2 (N 204257003872906 2 (N 204253832979082 6 (N 204117467767434 9 (L 203629972202122 9) (L 204248430715530 6)) (N 204254906720906 7 (L 204254856389258 12) E)) (N 204676853703306 6 (N 204667206804106 9 (L 204323575865994 3) (L 204674840437386 9)) (N 204676987921034 7 (L 204676971143818 6) E))) (N 204880864649866 4 (N 204873331679882 6 (N 204865832264330 4 (L 204804612203146 3) (L 204872291492490 4)) (N 204874405421706 2 (L 204873365234314 5) E)) (N 204882995356298 2 (N 204880998867594 5 (L 204880982090378 4) (L 204881921614474 2)) (N 204883129574026 3 (L 204883012133514 3) E))))))))
private def t4_10 : DistTree := N 780739210 12 q4_10_0 q4_10_1
private def q4_11_0 : DistTree := (N 185994 5 (N 107661 27 (N 2701 3 (N 1290 40 (N 779 40 (N 26 7 (N 13 3 (N 11 16 (L 10 104) (L 12 7)) (N 18 16 (L 14 2) E)) (N 650 1280 (N 42 2 (L 34 3) E) (N 778 408 (L 714 748) E))) (N 909 3 (N 906 140 (N 843 24 (L 842 220) (L 844 10)) (N 908 7 (L 907 16) E)) (N 1165 24 (N 1164 40 (L 1162 748) E) (N 1226 64 (L 1166 16) E)))) (N 2187 24 (N 1682 40 (N 1675 40 (N 1418 16 (L 1354 20) (L 1674 408)) (N 1678 7 (L 1677 10) E)) (N 1866 9 (N 1802 16 (L 1738 40) E) (N 2186 220 (L 1930 7) E))) (N 2314 9 (N 2194 24 (N 2190 3 (L 2188 10) E) (N 2250 20 (L 2202 10) E)) (N 2698 140 (N 2442 3 (L 2378 4) E) (N 2700 7 (L 2699 16) E))))) (N 74572 27 (N 53962 632 (N 2954 2 (N 2762 16 (N 2714 7 (L 2706 16) (L 2722 3)) (N 2890 3 (L 2826 7) E)) (N 49802 2144 (N 45706 3408 (L 41610 1296) E) (N 53898 1344 (L 49866 944) E))) (N 58186 132 (N 58058 460 (N 54027 27 (L 54026 336) (L 57994 896)) (N 58123 20 (L 58122 248) E)) (N 74378 3408 (N 58188 5 (L 58187 12) E) (N 74570 632 (L 74506 944) E)))) (N 86922 8 (N 78730 64 (N 78474 1392 (N 74636 20 (L 74634 460) (L 74637 12)) (N 78666 80 (L 78602 128) E)) (N 82826 20 (N 82762 29 (L 82570 594) E) (N 86794 21 (L 86666 322) E))) (N 107338 336 (N 90954 12 (N 90890 20 (L 90762 224) E) (N 107210 944 (L 107146 2144) E)) (N 107403 20 (N 107402 248 (L 107339 27) E) (N 107658 944 (L 107405 5) E)))))) (N 152330 12 (N 140171 12 (N 119434 188 (N 111498 20 (N 107914 20 (N 107722 128 (L 107662 20) (L 107850 21)) (N 111434 29 (L 111242 594) E)) (N 115530 20 (N 115402 76 (L 115338 496) E) (N 115850 76 (L 115594 16) E))) (N 124042 20 (N 123530 128 (N 119690 4 (L 119498 25) (L 119946 25)) (N 123722 5 (L 123594 20) E)) (N 140042 336 (N 139978 632 (L 139914 1344) E) (N 140170 132 (L 140043 27) E)))) (N 141066 20 (N 140682 12 (N 140430 12 (N 140426 632 (L 140172 5) (L 140428 27)) (N 140554 29 (L 140490 80) E)) (N 140942 5 (N 140939 27 (L 140938 336) E) (N 141002 29 (L 140946 27) E))) (N 148106 188 (N 144138 21 (N 144010 322 (L 141194 5) E) (N 145034 21 (L 144266 8) E)) (N 148618 25 (N 148362 4 (L 148170 25) E) (N 152266 28 (L 152202 176) E))))) (N 173770 20 (N 172874 132 (N 156810 12 (N 156298 72 (N 152714 28 (L 152458 4) (L 153226 12)) (N 156426 5 (L 156362 12) E)) (N 172746 460 (N 172682 896 (L 157322 5) E) (N 172811 20 (L 172810 248) E))) (N 173322 20 (N 173196 20 (N 172876 5 (L 172875 12) (L 173194 460)) (N 173258 64 (L 173197 12) E)) (N 173707 20 (N 173706 248 (L 173386 8) E) (N 173714 20 (L 173709 5) E)))) (N 176970 12 (N 174234 5 (N 174219 12 (N 173898 4 (L 173834 16) (L 174218 132)) (N 174226 12 (L 174220 5) E)) (N 174410 4 (N 174346 4 (L 174282 8) E) (N 176906 20 (L 176778 224) E))) (N 181386 20 (N 180874 128 (N 178314 12 (L 177802 20) E) (N 181066 5 (L 180938 20) E)) (N 185034 12 (N 184970 72 (L 182410 5) E) (N 185482 12 (L 185098 5) E))))))) (N 8954506 972 (N 6861450 2808 (N 4772618 471 (N 3457674 1248 (N 190602 3 (N 189258 3 (N 189130 16 (L 189066 88) (L 189194 7)) (N 190090 7 (L 189578 16) E)) (N 3191434 2808 (N 3187338 1458 (L 2925194 2187) E) (N 3453578 2016 (L 3449482 972) E))) (N 3723978 247 (N 3719818 928 (N 3711626 648 (L 3457738 471) (L 3715722 1488)) (N 3723914 576 (L 3719882 371) E)) (N 4760202 2187 (N 3724043 9 (L 3724042 130) E) (N 4772490 2016 (L 4768394 2808) E)))) (N 5296778 318 (N 5034634 1059 (N 4776780 9 (N 4776714 371 (L 4776586 1488) (L 4776778 247)) (N 5030538 1554 (L 5022346 3888) E)) (N 5038858 64 (N 5038730 816 (L 5034762 78) E) (N 5284490 1301 (L 5038922 40) E))) (N 5563146 6 (N 5546634 756 (N 5301066 10 (L 5300874 251) E) (N 5563018 123 (L 5554826 233) E)) (N 5821066 117 (N 5816970 177 (L 5808778 492) E) (N 6857354 1458 (L 5821194 9) E))))) (N 7398026 292 (N 6894474 64 (N 6890122 2808 (N 6873802 371 (N 6869706 471 (L 6869642 1248) (L 6873738 928)) (N 6873931 9 (L 6873930 130) E)) (N 6890381 9 (N 6890378 371 (L 6890314 471) E) (N 6894410 78 (L 6894218 1554) E))) (N 7135882 251 (N 6906698 9 (N 6902666 6 (L 6902410 233) (L 6906506 177)) (N 7131786 318 (L 7119498 1301) E)) (N 7385738 1029 (N 7381642 1728 (L 7136074 10) E) (N 7393994 48 (L 7393930 379) E)))) (N 7676554 263 (N 7426698 20 (N 7414602 48 (N 7398218 10 (L 7398090 38) (L 7414410 1029)) (N 7418506 108 (L 7414666 38) E)) (N 7647882 263 (N 7643786 500 (L 7430794 19) E) (N 7660234 8 (L 7660170 74) E))) (N 7918218 66 (N 7692938 4 (N 7680650 37 (L 7676810 8) E) (N 7910026 189 (L 7905930 320) E)) (N 7938890 9 (N 7938698 189 (L 7918282 9) E) (N 7950986 3 (L 7942794 32) E)))))) (N 9527946 4 (N 9020810 9 (N 8991498 78 (N 8971019 9 (N 8970890 576 (N 8962698 1248 (L 8958602 2016) (L 8962762 471)) (N 8971018 130 (L 8970954 247) E)) (N 8987530 247 (N 8987402 471 (L 8987274 2016) E) (N 8991370 1059 (L 8987532 9) E))) (N 9020106 471 (N 9003658 117 (N 8995466 318 (L 8991626 40) (L 8995722 10)) (N 9020042 1248 (L 9003786 9) E)) (N 9020554 471 (N 9020299 9 (L 9020298 130) E) (N 9020618 78 (L 9020558 9) E)))) (N 9233162 6 (N 9036426 66 (N 9028298 48 (N 9024394 10 (L 9024138 318) (L 9028234 379)) (N 9028746 48 (L 9028490 10) E)) (N 9216650 756 (N 9036938 9 (L 9036490 9) E) (N 9233034 123 (L 9224842 233) E))) (N 9482890 263 (N 9290378 20 (N 9282442 6 (L 9282186 233) E) (N 9478794 500 (L 9298570 3) E)) (N 9511562 263 (N 9495242 8 (L 9495178 74) E) (N 9515658 37 (L 9511818 8) E))))) (N 10035850 131 (N 9790090 7 (N 9757450 6 (N 9749194 30 (N 9745034 464 (L 9740938 768) (L 9749130 252)) (N 9757386 14 (L 9757322 104) E)) (N 9773962 14 (N 9773834 30 (L 9773706 464) E) (N 9781898 17 (L 9777802 48) E))) (N 9814666 12 (N 9806730 6 (N 9806538 30 (L 9806474 252) E) (N 9810570 17 (L 9806986 30) E)) (N 10007178 131 (N 10003082 208 (L 9822858 3) E) (N 10011338 9 (L 10011274 70) E)))) (N 11063946 576 (N 10072714 5 (N 10068618 70 (N 10039946 20 (L 10035978 9) (L 10044042 5)) (N 10069130 9 (L 10068682 9) E)) (N 11055754 1488 (N 11051658 648 (L 10076810 5) E) (N 11059914 371 (L 11059850 928) E))) (N 11084618 247 (N 11064075 9 (N 11064074 130 (L 11064010 247) E) (N 11084554 371 (L 11084426 1488) E)) (N 11088650 64 (N 11088522 816 (L 11084620 9) E) (N 11092618 251 (L 11088714 40) E))))))))
private def q4_11_1 : DistTree := (N 508076682 307 (N 12178058 2 (N 11391626 4 (N 11150538 40 (N 11125386 292 (N 11117706 371 (N 11117258 371 (N 11096842 6 (L 11096714 123) (L 11117194 928)) (N 11117387 9 (L 11117386 130) E)) (N 11117898 6 (N 11117770 64 (L 11117709 9) E) (N 11121482 10 (L 11121290 251) E))) (N 11149962 576 (N 11129482 74 (N 11125578 10 (L 11125450 38) (L 11125898 38)) (N 11129994 8 (L 11129546 8) E)) (N 11150091 9 (N 11150090 130 (L 11150026 247) E) (N 11150476 9 (L 11150474 247) E)))) (N 11162250 104 (N 11154058 123 (N 11150994 9 (N 11150986 130 (L 11150602 10) (L 11150987 9)) (N 11151114 10 (L 11151050 10) E)) (N 11158154 74 (N 11155082 6 (L 11154186 6) E) (N 11158666 8 (L 11158218 8) E))) (N 11321994 177 (N 11162762 14 (N 11162378 6 (L 11162314 14) E) (N 11313802 492 (L 11163274 6) E)) (N 11379338 177 (N 11326218 9 (L 11326090 117) E) (N 11387530 19 (L 11379530 9) E))))) (N 11879050 5 (N 11621002 3 (N 11580042 189 (N 11420298 4 (N 11412234 9 (L 11412106 117) (L 11413130 9)) (N 11575946 320 (L 11424394 7) E)) (N 11608714 189 (N 11588298 9 (L 11588234 66) E) (N 11612810 32 (L 11608906 9) E))) (N 11842186 131 (N 11678346 3 (N 11674314 9 (L 11674250 66) (L 11674762 9)) (N 11838090 208 (L 11686538 3) E)) (N 11870858 131 (N 11846346 9 (L 11846282 70) E) (N 11874954 20 (L 11870986 9) E)))) (N 12133002 270 (N 12104330 270 (N 11907722 5 (N 11903690 9 (L 11903626 70) (L 11904138 9)) (N 12100234 384 (L 11911818 5) E)) (N 12112522 80 (N 12108490 20 (L 12108426 148) E) (N 12112650 5 (L 12112586 12) E))) (N 12165770 148 (N 12137098 32 (N 12133194 12 (L 12133130 20) E) (N 12145290 4 (L 12141194 10) E)) (N 12166282 20 (N 12165962 5 (L 12165834 20) E) (N 12173962 8 (L 12169866 10) E)))))) (N 439923338 872 (N 305713930 135 (N 237806218 729 (N 12206730 2 (N 12199050 12 (N 12198602 12 (L 12198538 80) (L 12198666 5)) (N 12202634 4 (L 12199562 5) E)) (N 221029002 972 (N 204251786 1296 (L 12210826 2) E) (N 221295242 1104 (L 221291146 648) E))) (N 305177226 1296 (N 238334602 624 (N 238072458 872 (L 238068362 486) (L 238330506 324)) (N 238338762 135 (L 238338698 384) E)) (N 305701514 729 (N 305447562 1104 (L 305439370 972) E) (N 305713802 624 (L 305709706 872) E)))) (N 354984586 405 (N 322491018 399 (N 322224778 720 (N 321954442 2943 (L 321430154 1728) (L 322216586 2133)) (N 322486922 588 (L 322478730 1620) E)) (N 338993802 549 (N 338207370 648 (L 322491146 26) E) (N 339268234 97 (L 339255946 440) E))) (N 372548234 204 (N 356041354 65 (N 356033162 240 (L 355508874 417) E) (N 372286090 289 (L 371761802 243) E)) (N 439657098 648 (N 439132810 1296 (L 372556426 63) E) (N 439919242 486 (L 439661194 1104) E))))) (N 473486026 16 (N 442016394 289 (N 441229962 2943 (N 440980106 1104 (N 439931594 135 (L 439931530 384) (L 440967818 1296)) (N 440984394 135 (L 440984202 872) E)) (N 441246538 26 (N 441246346 588 (L 441242250 720) E) (N 441770634 65 (L 441754250 417) E))) (N 472687242 2094 (N 456696458 440 (N 455647882 648 (L 442028682 63) (L 456434314 549)) (N 472425098 864 (L 456708746 97) E)) (N 473473674 720 (N 473215626 486 (L 473211530 948) E) (N 473485962 143 (L 473477770 393) E)))) (N 489464458 456 (N 474800778 54 (N 474538826 16 (N 474534538 486 (L 474522250 2094) (L 474538634 393)) (N 474796682 63 (L 474784394 954) E)) (N 475570826 126 (N 475325066 6 (L 475308682 160) E) (N 489202314 270 (L 475583114 8) E))) (N 491577994 12 (N 491299466 456 (N 490254986 76 (L 490250890 160) E) (N 491561610 260 (L 491315850 76) E)) (N 506241674 307 (N 505979530 162 (L 492348042 24) E) (N 506770058 68 (L 506765962 132) E))))))) (N 640459402 228 (N 594059914 417 (N 577299082 384 (N 575193738 1104 (N 573616778 1104 (N 508863114 22 (N 508338826 198 (L 508088970 68) (L 508351114 13)) (N 573612682 648 (L 573350538 972) E)) (N 574145162 384 (N 574141066 624 (L 574136970 324) E) (N 575185546 972 (L 574145226 135) E))) (N 575709834 549 (N 575455882 720 (N 575202058 135 (L 575201930 624) (L 575447690 2133)) (N 575464202 26 (L 575464074 399) E)) (N 576242314 63 (N 576234122 204 (L 575726218 97) E) (N 577286794 1104 (L 577282698 648) E)))) (N 577839754 486 (N 577544842 549 (N 577319562 720 (N 577315466 1104 (L 577299146 135) (L 577315722 135)) (N 577331850 63 (L 577319818 26) E)) (N 577811082 486 (N 577806986 948 (L 577561226 97) E) (N 577823434 16 (L 577823370 143) E))) (N 578364042 68 (N 577856138 8 (N 577843850 63 (L 577840010 16) E) (N 578335370 68 (L 578331274 132) E)) (N 590389898 417 (N 589865610 405 (L 578368138 13) E) (N 590922378 65 (L 590914186 240) E))))) (N 625779338 486 (N 609788554 24 (N 607691402 160 (N 595108490 22 (N 594584202 160 (L 594076298 65) (L 594600586 6)) (N 606904970 456 (L 606642826 270) E)) (N 608756362 76 (N 608739978 456 (L 607695498 76) E) (N 609018506 12 (L 609002122 260) E))) (N 624476810 96 (N 623948426 330 (N 623682186 1080 (L 623420042 432) (L 623944330 676)) (N 624472714 178 (L 624468618 320) E)) (N 625525386 330 (N 625517194 1080 (L 624476874 10) E) (N 625533706 10 (L 625533578 178) E)))) (N 627651210 45 (N 627614346 676 (N 626057866 6 (N 625795722 24 (L 625787530 45) (L 626041482 146)) (N 626573962 5 (L 626565770 56) E)) (N 627630794 10 (N 627630730 96 (L 627618442 330) E) (N 627647370 10 (L 627647114 330) E))) (N 628155018 6 (N 627892874 6 (N 627876490 146 (L 627663498 5) E) (N 628142730 27 (L 628138634 174) E)) (N 628667018 5 (N 628662922 32 (L 628171402 27) E) (N 640197258 108 (L 628695690 5) E)))))) (N 712057674 16 (N 709415690 135 (N 644915850 50 (N 642818698 34 (N 642302602 71 (N 640725642 71 (L 640721546 140) (L 642294410 228)) (N 642564746 13 (L 642556554 138) E)) (N 644424330 71 (N 644395658 71 (L 644391562 140) E) (N 644653706 34 (L 644428426 13) E))) (N 708096650 624 (N 707830410 486 (N 644948618 8 (L 644919946 8) (L 707568266 729)) (N 708092554 324 (L 707834506 872) E)) (N 709403274 729 (N 708100810 135 (L 708100746 384) E) (N 709415562 624 (L 709411466 872) E)))) (N 711533194 872 (N 710189706 240 (N 709677834 26 (N 709673610 588 (L 709665418 1620) (L 709677706 399)) (N 709939850 97 (L 709927562 440) E)) (N 711504522 872 (N 711500426 486 (L 710197898 65) E) (N 711512778 135 (L 711512714 384) E))) (N 711774858 97 (N 711537482 26 (N 711537290 588 (L 711533386 135) E) (N 711762570 440 (L 711545482 65) E)) (N 712037002 143 (N 712028810 393 (L 712024714 720) E) (N 712057482 393 (L 712037066 16) E))))) (N 713867914 65 (N 713634442 399 (N 713597578 324 (N 712290954 76 (N 712069770 6 (L 712061578 54) (L 712286858 160)) (N 712323722 12 (L 712319626 76) E)) (N 713605834 135 (N 713605770 384 (L 713601674 624) E) (N 713630474 135 (L 713630346 624) E))) (N 713663690 26 (N 713663114 384 (N 713638538 97 (L 713634570 26) E) (N 713663626 135 (L 713663178 135) E)) (N 713671370 16 (N 713671306 143 (L 713667210 97) E) (N 713859722 240 (L 713671818 16) E)))) (N 714420874 24 (N 714384010 320 (N 714125962 76 (N 713933450 6 (L 713925258 65) (L 714121866 160)) (N 714158730 12 (L 714154634 76) E)) (N 714392266 10 (N 714392202 96 (L 714388106 178) E) (N 714416906 10 (L 714416778 178) E))) (N 714457738 6 (N 714449610 10 (N 714449546 96 (L 714424970 6) E) (N 714453642 6 (L 714450058 10) E)) (N 724869770 204 (N 724607626 289 (L 724083338 243) E) (N 728277642 289 (L 724877962 63) E))))))))
private def q4_11_2 : DistTree := (N 36948451978 1100 (N 781496970 7 (N 775205514 142 (N 747938442 32 (N 741122698 307 (N 730448522 8 (N 730374794 204 (N 728814218 8 (L 728801930 126) (L 729064074 24)) (N 730440330 63 (L 730382986 63) E)) (N 731169418 5 (N 731161226 56 (L 730899082 24) E) (N 740860554 162 (L 731226762 5) E))) (N 743744138 22 (N 742969994 68 (N 741651082 68 (L 741646986 132) (L 742957706 307)) (N 743232138 13 (L 743219850 198) E)) (N 747184778 68 (N 747156106 68 (L 747152010 132) E) (N 747414154 22 (L 747188874 13) E)))) (N 761836170 71 (N 759734922 228 (N 757899914 228 (N 747971210 5 (L 747942538 5) (L 757637770 108)) (N 758166154 71 (L 758162058 140) E)) (N 760005258 13 (N 759997066 138 (L 759743114 71) E) (N 761832074 140 (L 760259210 34) E))) (N 762389130 8 (N 762094218 34 (N 761868938 13 (L 761864842 71) E) (N 762360458 8 (L 762356362 50) E)) (N 774939274 384 (N 774677130 612 (L 774414986 216) E) (N 775201418 240 (L 774943370 212) E))))) (N 779145866 5 (N 777306762 3 (N 776774282 312 (N 776520330 212 (N 775209674 9 (L 775209610 76) (L 776512138 612)) (N 776524554 9 (L 776524426 142) E)) (N 777036426 94 (N 776786570 20 (L 776782474 32) E) (N 777298570 46 (L 777048714 5) E))) (N 778646154 32 (N 778621642 9 (N 778613386 212 (L 778609290 384) (L 778621578 76)) (N 778642250 9 (L 778642058 212) E)) (N 778883722 5 (N 778871434 94 (L 778654346 3) E) (N 779137674 19 (L 779133578 112) E)))) (N 780771978 76 (N 780714634 76 (N 779428490 4 (N 779395722 28 (L 779166346 19) (L 779399818 4)) (N 780710538 142 (L 780706442 240) E)) (N 780739338 9 (N 780739210 142 (L 780714698 9) E) (N 780747402 5 (L 780743306 20) E))) (N 780976778 3 (N 780776074 5 (N 780772490 9 (L 780772042 9) E) (N 780968586 46 (L 780780170 5) E)) (N 781234826 4 (N 781230730 28 (L 781034122 3) E) (N 781492874 40 (L 781263498 4) E)))))) (N 30302577290 634 (N 23826309770 108 (N 20605084298 1024 (N 15253676682 162 (N 14162895498 405 (N 781525642 7 (L 781501066 3) (L 781558410 3)) (N 15253414538 243 (L 15236637322 324) E)) (N 19565421194 324 (N 19548643978 405 (L 15253680778 264) E) (N 19565691530 264 (L 19565683338 243) E))) (N 21695603338 219 (N 20639163018 885 (N 20622385802 1100 (L 20621861514 768) (L 20638638730 576)) (N 20639433354 200 (L 20639425162 639) E)) (N 22752567946 171 (N 21713166986 142 (L 21712380554 180) E) (N 22786646666 102 (L 22786122378 108) E)))) (N 28239778442 200 (N 28222726794 405 (N 28155093642 324 (N 23843611274 87 (L 23843086986 81) (L 28138316426 405)) (N 28155622026 264 (L 28155617930 162) E)) (N 28238717578 1024 (N 28223001226 264 (L 28222988938 324) E) (N 28239766154 885 (L 28239504010 1100) E))) (N 29228573322 180 (N 28289049226 108 (N 28273320586 102 (L 28272272010 171) E) (N 29211796106 219 (L 28289835658 87) E)) (N 30285537930 384 (N 30251983498 768 (L 29229359754 142) E) (N 30302315146 288 (L 30285800074 792) E))))) (N 32516907658 108 (N 30436532874 158 (N 30386201226 1408 (N 30370210442 792 (N 30303105674 136 (L 30303101578 284) (L 30369424010 768)) (N 30370484874 136 (L 30370472586 634) E)) (N 30387262090 21 (N 30387249802 355 (L 30386987658 427) E) (N 30420804234 44 (L 30419755658 218) E))) (N 31459943050 325 (N 31376319114 113 (N 31325725322 171 (L 30437319306 43) (L 31376056970 72)) (N 31444214410 113 (L 31443165834 171) E)) (N 32399467146 108 (N 31510274698 27 (L 31460991626 73) E) (N 32433283722 93 (L 32433021578 54) E)))) (N 36829176458 1100 (N 36745290378 162 (N 32567239306 26 (N 32533684874 231 (L 32517694090 93) (L 32534471306 67)) (N 36745028234 243 (L 36711473802 405) E)) (N 36812923530 243 (N 36812399242 405 (L 36745294474 264) E) (N 36828652170 768 (L 36812931722 264) E))) (N 36879508106 87 (N 36845429386 219 (N 36829708938 200 (L 36829700746 639) E) (N 36878983818 81 (L 36846477962 142) E)) (N 36947145354 264 (N 36947141258 162 (L 36946354826 405) E) (N 36948206218 264 (L 36948189834 405) E))))))) (N 45419373194 639 (N 40100209290 80 (N 38841918090 171 (N 36982792842 43 (N 36980695690 284 (N 36963918474 142 (N 36949238410 87 (L 36948468362 200) (L 36962869898 219)) (N 36979909258 792 (L 36979647114 384) E)) (N 36981760650 136 (N 36981744266 792 (L 36980699786 136) E) (N 36982022794 21 (L 36982006410 427) E))) (N 37819032202 102 (N 37015560842 67 (N 37013463690 93 (L 37013201546 54) (L 37015298698 93)) (N 37818507914 108 (L 37784953482 171) E)) (N 38053388938 218 (N 38020883082 102 (L 38019834506 171) E) (N 38086943370 26 (L 38054437514 44) E)))) (N 39966515850 204 (N 39026467466 27 (N 38960407178 113 (N 38892511882 113 (L 38892249738 72) (L 38959358602 171)) (N 38977184394 73 (L 38976135818 325) E)) (N 39932699274 572 (N 39932437130 288 (L 39915659914 432) E) (N 39966253706 328 (L 39965991562 144) E))) (N 40049877642 792 (N 40033624714 572 (N 40033100426 432 (L 39966519946 93) E) (N 40034157194 93 (L 40034149002 328) E)) (N 40050934410 15 (N 40050926218 181 (L 40050401930 320) E) (N 40067703434 44 (L 40066654858 205) E))))) (N 41006178954 54 (N 40200872586 352 (N 40169431690 93 (N 40168366730 204 (N 40167318154 288 (L 40100733578 29) (L 40167580298 572)) (N 40169415306 572 (L 40168370826 93) E)) (N 40170463882 29 (N 40169693834 15 (L 40169677450 320) E) (N 40185143946 44 (L 40184095370 205) E))) (N 40204018314 3 (N 40202969738 213 (N 40201921162 65 (L 40201134730 213) (L 40201925258 9)) (N 40203231882 24 (L 40202986122 9) E)) (N 40236524170 31 (N 40234689162 31 (L 40234427018 52) E) (N 40989401738 81 (L 40236786314 5) E)))) (N 41274876554 47 (N 41241059978 54 (N 41123619466 171 (N 41106842250 81 (L 41006441098 97) (L 41107366538 97)) (N 41140396682 38 (L 41124143754 69) E)) (N 41243419274 69 (N 41243157130 97 (L 41241322122 97) E) (N 41274614410 76 (L 41257837194 38) E))) (N 45318451850 264 (N 45301408394 324 (N 41276973706 7 (L 41276711562 47) E) (N 45318447754 162 (L 45318185610 243) E)) (N 45402604170 264 (N 45402595978 243 (L 45402333834 324) E) (N 45419111050 885 (L 45418586762 576) E)))))) (N 45704061578 113 (N 45586621066 113 (N 45538910858 102 (N 45536813706 162 (N 45452141194 108 (N 45435363978 180 (L 45419381386 200) (L 45436150410 142)) (N 45536289418 324 (L 45452665482 102) E)) (N 45538136714 264 (N 45538124426 324 (L 45536817802 264) E) (N 45538398858 200 (L 45538386570 885) E))) (N 45571678858 634 (N 45569843850 634 (N 45553590922 142 (L 45552804490 180) (L 45569581706 288)) (N 45570372234 136 (L 45570368138 284) E)) (N 45571953290 21 (N 45571941002 355 (L 45571691146 136) E) (N 45586358922 72 (L 45572465290 44) E)))) (N 45674472074 264 (N 45672350346 264 (N 45670769290 162 (N 45588718218 73 (L 45588456074 113) (L 45670507146 243)) (N 45672342154 243 (L 45670773386 264) E)) (N 45672866442 142 (N 45672612490 200 (L 45672604298 639) E) (N 45674443402 264 (L 45674439306 162) E))) (N 45675000458 21 (N 45674963594 284 (N 45674701450 142 (L 45674476170 200) E) (N 45674996362 136 (L 45674967690 136) E)) (N 45691216522 102 (N 45687546506 102 (L 45687022218 108) E) (N 45703799434 72 (L 45691740810 44) E))))) (N 46643323530 158 (N 45724775050 93 (N 45722673802 328 (N 45720838794 328 (N 45706158730 73 (L 45705896586 113) (L 45720576650 144)) (N 45721105034 93 (L 45721100938 204) E)) (N 45722944138 15 (N 45722935946 181 (L 45722681994 93) E) (N 45724770954 204 (L 45723198090 44) E))) (N 45725328010 9 (N 45725033098 44 (N 45724807818 15 (L 45724803722 93) E) (N 45725299338 9 (L 45725295242 65) E)) (N 46392189578 87 (N 46391665290 81 (L 46374888074 108) E) (N 46610555530 87 (L 46609769098 108) E)))) (N 47465407114 54 (N 46777541258 27 (N 46744511114 87 (N 46660100746 27 (L 46644109962 43) (L 46743986826 81)) (N 46748705418 43 (L 46748181130 87) E)) (N 46798512778 29 (N 46794842762 29 (L 46794318474 80) E) (N 47431852682 108 (L 46799037066 3) E))) (N 47599624842 26 (N 47550079626 93 (N 47549293194 108 (L 47465669258 93) E) (N 47566856842 67 (L 47566070410 231) E)) (N 47819825802 93 (N 47817990794 93 (L 47817728650 54) E) (N 47834505866 26 (L 47820087946 67) E))))))))
private def q4_11_3 : DistTree := (N 2572922954378 104 (N 1252204257930 81 (N 49864549002 216 (N 49613415050 156 (N 48757514890 97 (N 48623035018 81 (N 48505594506 81 (N 47870157450 31 (L 47868322442 31) (L 47870419594 5)) (N 48522633866 97 (L 48522371722 54) E)) (N 48640336522 69 (N 48639812234 171 (L 48623559306 97) E) (N 48757252746 54 (L 48656589450 38) E))) (N 48793166474 7 (N 48790807178 76 (N 48759612042 69 (L 48759349898 97) (L 48774029962 38)) (N 48792904330 47 (L 48791069322 47) E)) (N 49596375690 351 (N 49596113546 162 (L 49579336330 243) E) (N 49613152906 252 (L 49612890762 108) E)))) (N 49747632778 24 (N 49714078346 220 (N 49697563274 252 (N 49696776842 243 (L 49613419146 76) (L 49697301130 351)) (N 49713554058 486 (L 49697571466 76) E)) (N 49730331274 132 (N 49714348682 13 (L 49714340490 150) E) (N 49747108490 72 (L 49731117706 36) E))) (N 49833104010 76 (N 49831781002 156 (N 49831256714 351 (L 49830994570 162) E) (N 49833091722 351 (L 49831785098 76) E)) (N 49833878154 24 (N 49833366154 13 (L 49833353866 220) E) (N 49848558218 36 (L 49847771786 132) E))))) (N 49969930890 54 (N 49965474442 252 (N 49867432586 2 (N 49866646154 146 (N 49865335434 54 (L 49864811146 146) (L 49865339530 8)) (N 49866908298 18 (L 49866658442 8) E)) (N 49883423370 28 (N 49881588362 28 (L 49881326218 48) E) (N 49965212298 108 (L 49883685514 4) E))) (N 49967833738 36 (N 49967317642 76 (N 49965740682 76 (L 49965736586 156) (L 49967309450 252)) (N 49967579786 13 (L 49967571594 150) E)) (N 49969439370 76 (N 49969410698 76 (L 49969406602 156) E) (N 49969668746 36 (L 49969443466 13) E)))) (N 50016068234 36 (N 49998766730 48 (N 49982513802 24 (N 49969963658 8 (L 49969934986 8) (L 49981989514 72)) (N 49986708106 2 (L 49986183818 24) E)) (N 50001126026 4 (N 50000863882 28 (L 49999028874 28) E) (N 50015806090 66 (L 50015543946 96) E))) (N 50019738250 36 (N 50017649290 5 (N 50017641098 66 (L 50016072330 5) E) (N 50018165386 2 (L 50017903242 8) E)) (N 50020000394 2 (N 50019771018 5 (L 50019742346 5) E) (N 976235569802 81 (L 50020262538 2) E)))))) (N 2364701975178 257 (N 1944784773770 117 (N 1809492517514 36 (N 1525991121546 27 (N 1320923734666 257 (N 1320906433162 256 (L 1319832691338 320) (L 1320923210378 192)) (N 1458345386634 36 (L 1389642687114 48) E)) (N 1807328256650 320 (N 1806272078474 81 (L 1801959809674 81) E) (N 1807345820298 257 (L 1807345033866 256) E))) (N 1943693468298 240 (N 1939364946570 192 (N 1870679024266 48 (L 1810549482122 27) (L 1938291204746 240)) (N 1939398763146 186 (L 1939398501002 96) E)) (N 1944716878474 400 (N 1943711031946 186 (L 1943710245514 192) E) (N 1944783987338 416 (L 1944767210122 512) E)))) (N 2082206163594 67 (N 2013436355210 96 (N 1947988435594 46 (N 1946931470986 52 (L 1946864362122 72) (L 1947938103946 48)) (N 2012429722250 36 (L 2008084423306 36) E)) (N 2075730158218 27 (N 2016657580682 9 (L 2013503464074 78) E) (N 2082155831946 64 (L 2081132421770 27) E))) (N 2357101372042 257 (N 2356027630218 81 (N 2351698846346 81 (L 2084303315594 9) E) (N 2357100847754 192 (L 2357067293322 320) E)) (N 2364617302666 81 (N 2360288518794 27 (L 2358174589578 48) E) (N 2364700926602 320 (L 2364685197962 81) E))))) (N 2557857014410 72 (N 2368995893898 67 (N 2366832681610 186 (N 2366764524170 96 (N 2365690782346 48 (L 2364751258250 27) (L 2366714192522 240)) (N 2366831633034 240 (L 2366764786314 186) E)) (N 2366898741898 46 (N 2366849458826 117 (L 2366848410250 512) E) (N 2368979116682 27 (L 2368861676170 27) E))) (N 2493466059402 36 (N 2435484000906 52 (N 2433336517258 36 (L 2420418060938 36) (L 2435416892042 72)) (N 2489120760458 36 (L 2437564375690 9) E)) (N 2497693917834 9 (N 2494539801226 78 (L 2494472692362 96) E) (N 2557840237194 108 (L 2555692753546 180) E)))) (N 2570725139082 180 (N 2563259277962 234 (N 2562186060426 135 (N 2562151981706 180 (L 2557857276554 135) (L 2562185536138 108)) (N 2563225723530 398 (L 2563192169098 240) E)) (N 2564333019786 52 (N 2564265910922 69 (L 2563259802250 88) E) (N 2566446949002 33 (L 2566413394570 27) E))) (N 2570860405386 88 (N 2570842579594 180 (N 2570775732874 135 (L 2570775470730 72) E) (N 2570859356810 398 (L 2570843628170 135) E)) (N 2571849212554 52 (N 2571782103690 69 (L 2570909688458 33) E) (N 2572872622730 284 (L 2572855845514 120) E))))))) (N 3060351410826 27 (N 2923047199370 257 (N 2906823107210 256 (N 2631911645834 48 (N 2575003329162 18 (N 2573006840458 136 (N 2572990063242 284 (L 2572923216522 59) (L 2572991111818 59)) (N 2573057172106 14 (L 2573007889034 8) E)) (N 2575154324106 22 (N 2575137546890 35 (L 2575020106378 35) E) (N 2630871458442 27 (L 2624412230282 27) E))) (N 2641575322250 24 (N 2639562056330 27 (N 2632985387658 12 (L 2631945200266 69) (L 2639444615818 27)) (N 2640501580426 12 (L 2639578833546 69) E)) (N 2641726317194 30 (N 2641709539978 50 (L 2641592099466 50) E) (N 2905766666890 81 (L 2900380918410 81) E)))) (N 2916503822986 186 (N 2914456740490 256 (N 2908970590858 36 (N 2906840408714 257 (L 2906839884426 192) (L 2907913626250 48)) (N 2914440749706 81 (L 2914356339338 81) E)) (N 2915429819018 48 (N 2914490294922 36 (L 2914457526922 257) E) (N 2916503560842 96 (L 2916470006410 192) E))) (N 2917543748234 36 (N 2916604224138 416 (N 2916588233354 186 (L 2916587446922 192) E) (N 2916637778570 52 (L 2916605010570 117) E)) (N 2922929496714 81 (N 2917677965962 78 (L 2917661188746 36) E) (N 2923046675082 192 (L 2923030422154 81) E))))) (N 2926387438218 135 (N 2925059941002 36 (N 2923197932170 186 (N 2923166474890 257 (N 2923164377738 81 (L 2923063452298 48) (L 2923166212746 81)) (N 2923197670026 96 (L 2923180892810 48) E)) (N 2924002976394 36 (N 2923200029322 117 (L 2923199767178 186) E) (N 2924271411850 52 (L 2924237857418 36) E))) (N 2926251647626 135 (N 2926150460042 72 (N 2925194158730 78 (L 2925177381514 36) (L 2926133682826 108)) (N 2926251123338 108 (L 2926150722186 135) E)) (N 2926284677770 52 (N 2926268424842 88 (L 2926267900554 234) E) (N 2926385603210 135 (L 2926385341066 72) E)))) (N 2991883592330 27 (N 2969100133002 27 (N 2926419157642 59 (N 2926402118282 52 (L 2926387700362 88) (L 2926418895498 104)) (N 2926421254794 8 (L 2926420992650 59) E)) (N 2985223037578 46 (N 2985172705930 48 (L 2983075553930 27) E) (N 2991648711306 27 (L 2986246447754 9) E))) (N 2995138372234 14 (N 2994836382346 27 (N 2993762640522 9 (L 2991917146762 46) E) (N 2995104817802 33 (L 2994869936778 33) E)) (N 3044228506250 64 (N 3043205096074 27 (L 3037802832522 27) E) (N 3046375989898 9 (L 3044278837898 67) E)))))) (N 3191466140298 50 (N 3180644049546 81 (N 3120480952970 27 (N 3063706854026 22 (N 3063555859082 18 (N 3060485628554 67 (L 3060468851338 27) (L 3061408375434 9)) (N 3063690076810 35 (L 3063572636298 35) E)) (N 3112947982986 48 (N 3111907795594 27 (L 3105448567434 27) E) (N 3114021724810 12 (L 3112981537418 69) E))) (N 3122762654346 30 (N 3122611659402 24 (N 3120615170698 69 (L 3120598393482 27) (L 3121537917578 12)) (N 3122745877130 50 (L 3122628436618 50) E)) (N 3175258563210 54 (N 3175241785994 81 (L 3174168044170 108) E) (N 3180627272330 108 (L 3175258825354 105) E)))) (N 3189317870218 108 (N 3182791533194 42 (N 3181717791370 189 (N 3181667459722 144 (L 3180644573834 105) (L 3181701014154 261)) (N 3182741201546 45 (L 3181718315658 74) E)) (N 3189200429706 108 (N 3183848497802 30 (L 3183814943370 27) E) (N 3189234246282 105 (L 3189233984138 54) E))) (N 3190307725962 42 (N 3189335433866 74 (N 3189334647434 261 (L 3189318656650 105) E) (N 3190257394314 45 (L 3189368201866 30) E)) (N 3191381467786 84 (N 3191347913354 186 (L 3191331136138 72) E) (N 3191465353866 186 (L 3191381729930 50) E))))) (N 3198847328906 27 (N 3197924582026 189 (N 3192555872906 20 (N 3192404877962 18 (N 3191482917514 7 (L 3191482131082 98) (L 3191515685514 12)) (N 3192539095690 33 (L 3192421655178 33) E)) (N 3197807403658 105 (N 3197807141514 54 (L 3197790364298 81) E) (N 3197908329098 105 (L 3197907804810 81) E))) (N 3198044381834 74 (N 3198042022538 54 (N 3197941359242 42 (L 3197925106314 74) E) (N 3198044119690 105 (L 3198042284682 105) E)) (N 3198075839114 50 (N 3198075576970 84 (L 3198058799754 42) E) (N 3198077936266 7 (L 3198077674122 50) E)))) (N 3201129554570 34 (N 3200072065674 20 (N 3199921070730 18 (N 3199115764362 30 (L 3198880883338 30) (L 3199149318794 12)) (N 3200055288458 33 (L 3199937847946 33) E)) (N 3201028366986 60 (N 3201011589770 96 (L 3200994812554 36) E) (N 3201129030282 96 (L 3201028629130 34) E))) (N 3201265345162 34 (N 3201162584714 12 (N 3201146331786 5 (L 3201145807498 50) E) (N 3201263510154 34 (L 3201263248010 60) E)) (N 3201296802442 18 (N 3201280025226 12 (L 3201265607306 5) E) (N 3201298899594 3 (L 3201297064586 3) E))))))))
private def t4_11 : DistTree := N 728289930 63 (N 11092810 10 q4_11_0 q4_11_1) (N 47868060298 52 q4_11_2 q4_11_3)
private def q4_12_0 : DistTree := (N 119498 493 (N 2707 16 (N 1683 20 (N 844 308 (N 34 156 (N 20 10 (N 13 156 (N 11 448 (L 10 4056) (L 12 244)) (N 18 448 (L 14 120) E)) (N 27 10 (N 22 7 (L 21 7) (L 26 244)) (N 30 3 (L 29 3) E))) (N 45 2 (N 42 120 (N 36 3 (L 35 7) (L 38 2)) (N 44 3 (L 43 7) E)) (N 779 776 (N 714 14612 (L 650 37824) (L 778 9260)) (N 843 576 (L 842 6396) E)))) (N 1293 9 (N 1165 576 (N 909 172 (N 907 488 (L 906 4868) (L 908 264)) (N 1164 776 (L 1162 14612) E)) (N 1229 16 (N 1226 1144 (L 1166 488) (L 1228 20)) (N 1290 816 (L 1230 16) E))) (N 1421 7 (N 1358 7 (N 1354 584 (L 1294 9) (L 1356 10)) (N 1420 10 (L 1418 488) E)) (N 1677 308 (N 1675 776 (L 1674 9260) E) (N 1682 776 (L 1678 264) E))))) (N 2203 9 (N 1874 10 (N 1803 12 (N 1741 9 (N 1686 10 (L 1685 10) (L 1738 816)) (N 1802 408 (L 1742 9) E)) (N 1866 324 (N 1806 4 (L 1805 4) (L 1810 12)) (N 1870 3 (L 1867 10) E))) (N 2188 308 (N 1938 10 (N 1931 10 (L 1930 268) (L 1933 3)) (N 2187 576 (L 2186 6396) E)) (N 2196 9 (N 2194 576 (L 2190 172) (L 2195 16)) (N 2202 308 (L 2198 7) E)))) (N 2382 2 (N 2314 324 (N 2252 10 (N 2206 3 (L 2204 4) (L 2250 584)) (N 2266 10 (L 2254 7) E)) (N 2378 208 (N 2318 3 (L 2315 10) (L 2322 10)) (N 2380 3 (L 2379 7) E))) (N 2458 3 (N 2443 7 (N 2394 3 (L 2386 7) (L 2442 172)) (N 2450 7 (L 2444 3) E)) (N 2700 264 (N 2699 488 (L 2698 4868) E) (N 2706 488 (L 2701 172) E)))))) (N 78474 18816 (N 2956 3 (N 2778 10 (N 2722 172 (N 2715 9 (N 2709 7 (L 2708 9) (L 2714 264)) (N 2717 3 (L 2716 4) E)) (N 2762 488 (N 2724 3 (L 2723 7) (L 2725 2)) (N 2765 7 (L 2764 10) E))) (N 2890 172 (N 2829 3 (N 2826 268 (L 2786 7) (L 2827 10)) (N 2850 3 (L 2834 10) E)) (N 2906 3 (N 2892 3 (L 2891 7) (L 2898 7)) (N 2955 7 (L 2954 136) E)))) (N 58058 8436 (N 49802 43728 (N 2978 2 (N 2962 7 (L 2957 2) (L 2970 3)) (N 45706 63648 (L 41610 62694) E)) (N 54026 6472 (N 53898 31392 (L 49866 13616) (L 53962 10376)) (N 57994 23712 (L 54027 467) E))) (N 74506 13616 (N 58187 308 (N 58123 413 (L 58122 5308) (L 58186 3684)) (N 74378 63648 (L 58188 164) E)) (N 74634 8436 (N 74572 467 (L 74570 10376) E) (N 74637 308 (L 74636 413) E))))) (N 107661 467 (N 86924 5 (N 82570 7446 (N 78730 1220 (N 78666 1396 (L 78602 1796) (L 78668 20)) (N 78733 16 (L 78732 20) E)) (N 86666 5230 (N 82826 451 (L 82762 501) (L 82829 4)) (N 86922 316 (L 86794 469) E))) (N 107338 6472 (N 90956 5 (N 90890 411 (L 90762 4160) (L 90954 308)) (N 107210 13616 (L 107146 43728) E)) (N 107403 413 (N 107402 5308 (L 107339 467) E) (N 107658 13616 (L 107405 164) E)))) (N 115402 1192 (N 107914 411 (N 107726 20 (N 107722 1796 (L 107662 413) (L 107725 20)) (N 107854 5 (L 107850 469) E)) (N 111498 451 (N 111242 7446 (L 107917 5) (L 111434 501)) (N 115338 8416 (L 111501 4) E))) (N 115853 12 (N 115595 12 (N 115531 12 (L 115530 500) (L 115594 436)) (N 115850 1192 (L 115597 4) E)) (N 116042 12 (N 115914 24 (L 115854 12) E) (N 119434 3446 (L 116106 12) E))))))) (N 173322 451 (N 148106 3446 (N 140554 501 (N 124234 5 (N 123530 2688 (N 119950 5 (N 119691 5 (L 119690 180) (L 119946 493)) (N 120202 5 (L 120010 20) E)) (N 124042 419 (N 123722 168 (L 123594 419) (L 123723 5)) (N 124106 20 (L 124045 5) E))) (N 140172 164 (N 140043 467 (N 139978 10376 (L 139914 31392) (L 140042 6472)) (N 140171 308 (L 140170 3684) E)) (N 140490 1396 (N 140428 467 (L 140426 10376) (L 140430 308)) (N 140494 16 (L 140492 20) E)))) (N 141070 4 (N 140946 467 (N 140938 6472 (N 140682 308 (L 140558 4) (L 140684 5)) (N 140942 164 (L 140939 467) E)) (N 141006 4 (N 140950 5 (L 140947 20) (L 141002 501)) (N 141067 12 (L 141066 500) E))) (N 144266 316 (N 141202 5 (N 141194 168 (L 141074 12) (L 141195 5)) (N 144138 469 (L 144010 5230) E)) (N 145038 5 (N 145034 469 (L 144268 5) E) (N 145290 5 (L 145162 12) E))))) (N 153482 3 (N 152460 3 (N 148874 5 (N 148618 493 (N 148362 180 (L 148170 493) (L 148363 5)) (N 148682 20 (L 148622 5) E)) (N 152331 10 (N 152266 712 (L 152202 4528) (L 152330 388)) (N 152459 7 (L 152458 224) E))) (N 153226 388 (N 152778 16 (N 152716 10 (L 152714 712) (L 152718 7)) (N 152970 7 (L 152842 9) E)) (N 153234 10 (N 153230 3 (L 153227 10) E) (N 153354 4 (L 153290 9) E)))) (N 172682 23712 (N 156874 16 (N 156427 5 (N 156362 308 (L 156298 1880) (L 156426 164)) (N 156812 5 (L 156810 308) E)) (N 157330 5 (N 157322 164 (L 156938 4) (L 157323 5)) (N 157450 4 (L 157386 4) E))) (N 173194 8436 (N 172874 3684 (N 172810 5308 (L 172746 8436) (L 172811 413)) (N 172876 164 (L 172875 308) E)) (N 173258 1220 (N 173197 308 (L 173196 413) E) (N 173261 16 (L 173260 20) E)))))) (N 181067 5 (N 174282 316 (N 173837 4 (N 173714 413 (N 173706 5308 (N 173386 316 (L 173325 4) (L 173388 5)) (N 173709 164 (L 173707 413) E)) (N 173773 4 (N 173717 5 (L 173715 20) (L 173770 451)) (N 173835 12 (L 173834 436) E))) (N 174220 164 (N 173906 5 (N 173898 180 (L 173842 12) (L 173899 5)) (N 174219 308 (L 174218 3684) E)) (N 174234 164 (N 174227 16 (L 174226 308) (L 174228 4)) (N 174236 4 (L 174235 4) E)))) (N 176972 5 (N 174411 7 (N 174347 5 (N 174298 5 (L 174284 5) (L 174346 180)) (N 174410 224 (L 174354 5) E)) (N 176778 4160 (N 174418 7 (L 174412 3) (L 174426 3)) (N 176970 308 (L 176906 411) E))) (N 178330 5 (N 177994 5 (N 177805 5 (L 177802 411) (L 177930 12)) (N 178316 5 (L 178314 308) E)) (N 180874 2688 (N 178506 7 (L 178442 5) E) (N 181066 168 (L 180938 419) E))))) (N 189258 188 (N 185482 308 (N 182418 5 (N 181578 5 (N 181389 5 (L 181386 419) (L 181450 20)) (N 182411 5 (L 182410 168) E)) (N 185034 308 (N 182602 3 (L 182474 5) (L 184970 1880)) (N 185099 5 (L 185098 164) E))) (N 186058 4 (N 185994 164 (N 185546 16 (L 185484 5) (L 185610 4)) (N 186002 5 (L 185995 5) E)) (N 189130 528 (N 189066 2840 (L 186122 4) E) (N 189195 10 (L 189194 288) E)))) (N 190218 4 (N 189706 9 (N 189580 10 (N 189260 3 (L 189259 7) (L 189578 528)) (N 189642 16 (L 189581 7) E)) (N 190093 3 (N 190090 288 (L 189770 7) (L 190091 10)) (N 190154 9 (L 190098 10) E))) (N 190666 7 (N 190604 3 (N 190602 188 (L 190282 3) (L 190603 7)) (N 190618 3 (L 190610 7) E)) (N 2663050 20736 (N 190794 2 (L 190730 3) E) (N 3187338 48357 (L 2925194 66663) E))))))))
private def q4_12_1 : DistTree := (N 11059850 17382 (N 8971019 164 (N 6894474 942 (N 5038924 10 (N 4768394 40662 (N 3719818 17382 (N 3457738 5985 (N 3453578 31617 (L 3449482 35721) (L 3457674 21510)) (N 3715722 25425 (L 3711626 26973) E)) (N 3724042 2413 (N 3723914 12492 (L 3719882 5089) (L 3723978 3889)) (N 4760202 66663 (L 3724043 164) E))) (N 5022346 53784 (N 4776714 5089 (N 4772618 5985 (L 4772490 31617) (L 4776586 25425)) (N 4776780 164 (L 4776778 3889) E)) (N 5038730 10545 (N 5034634 12561 (L 5030538 16062) (L 5034762 1042)) (N 5038922 736 (L 5038858 942) E)))) (N 6861450 40662 (N 5563018 1969 (N 5301066 180 (N 5296778 3363 (L 5284490 16584) (L 5300874 2889)) (N 5554826 3001 (L 5546634 11476) E)) (N 5821066 1911 (N 5808778 8628 (L 5563146 165) (L 5816970 2501)) (N 6857354 48357 (L 5821194 163) E))) (N 6890122 40662 (N 6873802 5089 (N 6869706 5985 (L 6869642 21510) (L 6873738 17382)) (N 6873931 164 (L 6873930 2413) E)) (N 6890381 164 (N 6890378 5089 (L 6890314 5985) E) (N 6894410 1042 (L 6894218 16062) E))))) (N 7430794 312 (N 7398026 4720 (N 7131786 3363 (N 6906506 2501 (N 6902410 3001 (L 6894477 10) (L 6902666 165)) (N 7119498 16584 (L 6906698 163) E)) (N 7385738 11430 (N 7136074 180 (L 7135882 2889) (L 7381642 27540)) (N 7393994 700 (L 7393930 5626) E))) (N 7414669 6 (N 7414410 11430 (N 7398218 264 (L 7398090 628) (L 7398219 6)) (N 7414666 628 (L 7414602 700) E)) (N 7418762 24 (N 7418698 24 (L 7418506 1260) E) (N 7426954 6 (L 7426698 348) E)))) (N 7918282 167 (N 7676810 177 (N 7660170 1319 (N 7643786 8199 (L 7430986 6) (L 7647882 3216)) (N 7676554 3216 (L 7660234 177) E)) (N 7905930 6063 (N 7680906 10 (L 7680650 539) (L 7692938 88)) (N 7918218 1227 (L 7910026 2586) E))) (N 8958602 31617 (N 7942986 10 (N 7938890 167 (L 7938698 2586) (L 7942794 475)) (N 8954506 35721 (L 7950986 84) E)) (N 8970890 12492 (N 8962762 5985 (L 8962698 21510) E) (N 8971018 2413 (L 8970954 3889) E)))))) (N 9745034 6904 (N 9028746 700 (N 9020106 5985 (N 8991626 736 (N 8987532 164 (N 8987402 5985 (L 8987274 31617) (L 8987530 3889)) (N 8991498 1042 (L 8991370 12561) E)) (N 9003658 1911 (N 8995466 3363 (L 8991628 10) (L 8995722 180)) (N 9020042 21510 (L 9003786 163) E))) (N 9020810 163 (N 9020558 164 (N 9020299 164 (L 9020298 2413) (L 9020554 5985)) (N 9020622 10 (L 9020618 1042) E)) (N 9028298 700 (N 9024394 180 (L 9024138 3363) (L 9028234 5626)) (N 9028491 6 (L 9028490 264) E)))) (N 9290378 348 (N 9037002 10 (N 9036426 1227 (N 9028810 24 (L 9028750 6) (L 9029002 6)) (N 9036938 167 (L 9036490 167) E)) (N 9233162 165 (N 9224842 3001 (L 9216650 11476) (L 9233034 1969)) (N 9282442 165 (L 9282186 3001) E))) (N 9511562 3216 (N 9482890 3216 (N 9298570 84 (L 9290634 6) (L 9478794 8199)) (N 9495242 177 (L 9495178 1319) E)) (N 9515914 10 (N 9515658 539 (L 9511818 177) E) (N 9740938 15480 (L 9527946 88) E))))) (N 9810826 4 (N 9781898 294 (N 9773706 6904 (N 9757386 376 (N 9749194 560 (L 9749130 4362) (L 9757322 2566)) (N 9757451 5 (L 9757450 204) E)) (N 9777802 824 (N 9773962 376 (L 9773834 560) (L 9773964 5)) (N 9778058 16 (L 9777930 20) E))) (N 9806731 5 (N 9806474 4362 (N 9790090 188 (L 9782154 4) (L 9790218 5)) (N 9806730 204 (L 9806538 560) E)) (N 9807050 20 (N 9806990 5 (L 9806986 560) E) (N 9810570 294 (L 9807242 5) E)))) (N 10039946 368 (N 9823370 5 (N 9815178 12 (N 9814730 12 (L 9814666 296) (L 9814922 4)) (N 9822922 5 (L 9822858 104) E)) (N 10011338 164 (N 10007178 1985 (L 10003082 4440) (L 10011274 1233)) (N 10035978 164 (L 10035850 1985) E))) (N 10072714 90 (N 10068682 164 (N 10044042 90 (L 10040074 10) (L 10068618 1233)) (N 10069194 10 (L 10069130 164) E)) (N 10077322 6 (N 10076874 6 (L 10076810 132) E) (N 11055754 25425 (L 11051658 26973) E))))))) (N 11678346 84 (N 11151114 264 (N 11121482 180 (N 11092618 2889 (N 11084554 5089 (N 11064074 2413 (N 11063946 12492 (L 11059914 5089) (L 11064010 3889)) (N 11084426 25425 (L 11064075 164) E)) (N 11088650 942 (N 11084620 164 (L 11084618 3889) (L 11088522 10545)) (N 11088716 10 (L 11088714 736) E))) (N 11117387 164 (N 11117194 17382 (N 11096714 1969 (L 11092810 180) (L 11096842 165)) (N 11117386 2413 (L 11117258 5089) E)) (N 11117773 10 (N 11117709 164 (L 11117706 5089) (L 11117770 942)) (N 11121290 2889 (L 11117898 165) E)))) (N 11150026 3889 (N 11125962 24 (N 11125579 6 (N 11125450 628 (L 11125386 4720) (L 11125578 264)) (N 11125901 6 (L 11125898 628) E)) (N 11129994 177 (N 11129482 1319 (L 11126090 6) (L 11129546 177)) (N 11149962 12492 (L 11130058 10) E))) (N 11150602 180 (N 11150476 164 (N 11150091 164 (L 11150090 2413) (L 11150474 3889)) (N 11150540 10 (L 11150538 736) E)) (N 11150994 164 (N 11150987 164 (L 11150986 2413) E) (N 11151050 180 (L 11150995 10) E))))) (N 11326218 163 (N 11162379 5 (N 11158154 1319 (N 11154186 165 (N 11151122 6 (L 11151115 6) (L 11154058 1969)) (N 11155210 6 (L 11155082 165) E)) (N 11162250 2566 (N 11158666 177 (L 11158218 177) (L 11158730 10)) (N 11162378 204 (L 11162314 376) E))) (N 11163282 5 (N 11162890 4 (N 11162764 5 (L 11162762 376) (L 11162826 16)) (N 11163275 5 (L 11163274 204) E)) (N 11313802 8628 (N 11163402 4 (L 11163338 4) E) (N 11326090 1911 (L 11321994 2501) E)))) (N 11575946 6063 (N 11412234 163 (N 11387722 6 (N 11379530 163 (L 11379338 2501) (L 11387530 312)) (N 11412106 1911 (L 11391626 88) E)) (N 11424394 188 (N 11413258 6 (L 11413130 163) (L 11420298 88)) (N 11425418 5 (L 11424522 5) E))) (N 11613002 10 (N 11608714 2586 (N 11588234 1227 (L 11580042 2586) (L 11588298 167)) (N 11612810 475 (L 11608906 167) E)) (N 11674314 167 (N 11674250 1227 (L 11621002 84) E) (N 11674826 10 (L 11674762 167) E)))))) (N 12178122 5 (N 12112651 5 (N 11903690 164 (N 11846346 164 (N 11838090 4440 (N 11686602 5 (L 11686538 104) (L 11687050 5)) (N 11846282 1233 (L 11842186 1985) E)) (N 11875082 10 (N 11870986 164 (L 11870858 1985) (L 11874954 368)) (N 11903626 1233 (L 11879050 90) E))) (N 12100234 9504 (N 11911818 132 (N 11904202 10 (L 11904138 164) (L 11907722 90)) (N 11912330 6 (L 11911882 6) E)) (N 12112522 2104 (N 12108426 3010 (L 12104330 4754) (L 12108490 440)) (N 12112650 176 (L 12112586 328) E)))) (N 12165962 176 (N 12137290 16 (N 12133196 5 (N 12133130 440 (L 12133002 4754) (L 12133194 328)) (N 12137226 20 (L 12137098 648) E)) (N 12145418 5 (N 12141386 4 (L 12141194 238) (L 12145290 168)) (N 12165834 440 (L 12165770 3010) E))) (N 12170058 4 (N 12166346 20 (N 12166282 440 (L 12165963 5) (L 12166285 5)) (N 12169866 238 (L 12166474 5) E)) (N 12174154 4 (N 12174026 12 (L 12173962 232) E) (N 12178058 96 (L 12174474 12) E))))) (N 203989642 12288 (N 12199690 4 (N 12199052 5 (N 12198666 176 (N 12198538 2104 (L 12178570 5) (L 12198602 328)) (N 12199050 328 (L 12198667 5) E)) (N 12199563 5 (N 12199178 4 (L 12199114 16) (L 12199562 176)) (N 12199626 4 (L 12199570 5) E))) (N 12210826 120 (N 12206730 96 (N 12202762 5 (L 12202634 168) (L 12203658 5)) (N 12207242 5 (L 12206794 5) E)) (N 12211338 7 (N 12210954 3 (L 12210890 7) E) (N 187212426 16384 (L 12211850 3) E)))) (N 304652938 16384 (N 237806218 20493 (N 221291146 18468 (N 220766858 9216 (L 204251786 32400) (L 221029002 25596)) (N 237544074 6912 (L 221295242 14074) E)) (N 238334602 9181 (N 238072458 11802 (L 238068362 14823) (L 238330506 10935)) (N 238338762 1649 (L 238338698 6222) E))) (N 305713930 1649 (N 305701514 20493 (N 305439370 25596 (L 305177226 32400) (L 305447562 14074)) (N 305713802 9181 (L 305709706 11802) E)) (N 322216586 25549 (N 321954442 32403 (L 321430154 41472) E) (N 322478730 20976 (L 322224778 6765) E))))))))
private def q4_12_2 : DistTree := (N 710189706 3391 (N 577811082 4869 (N 475308682 1617 (N 441242250 6765 (N 372556426 808 (N 354984586 7761 (N 338993802 5935 (N 322491146 362 (L 322491018 4611) (L 338207370 11282)) (N 339268234 956 (L 339255946 5052) E)) (N 371761802 5535 (N 356033162 3391 (L 355508874 5096) (L 356041354 828)) (N 372548234 3107 (L 372286090 3993) E))) (N 439931530 6222 (N 439661194 14074 (N 439132810 32400 (L 438870666 12288) (L 439657098 18468)) (N 439923338 11802 (L 439919242 14823) E)) (N 440984202 11802 (N 440967818 32400 (L 439931594 1649) (L 440980106 14074)) (N 441229962 32403 (L 440984394 1649) E)))) (N 473215626 4869 (N 455647882 11282 (N 441770634 828 (N 441246538 362 (L 441246346 5880) (L 441754250 5096)) (N 442028682 808 (L 442016394 3993) E)) (N 472425098 23328 (N 456696458 5052 (L 456434314 5935) (L 456708746 956)) (N 473211530 13093 (L 472687242 24248) E))) (N 474538634 4206 (N 473486026 244 (N 473477770 4206 (L 473473674 10746) (L 473485962 2066)) (N 474534538 4869 (L 474522250 24248) E)) (N 474796682 720 (N 474784394 8202 (L 474538826 244) E) (N 474800970 12 (L 474800778 657) E))))) (N 574141066 9181 (N 506241674 4125 (N 490254986 903 (N 489202314 5769 (N 475570826 1381 (L 475325066 121) (L 475583114 121)) (N 490250890 2442 (L 489464458 5398) E)) (N 491577994 190 (N 491315850 903 (L 491299466 5398) (L 491561610 2377)) (N 505979530 4077 (L 492348042 295) E))) (N 508863114 281 (N 508088970 840 (N 506770058 840 (L 506765962 2175) (L 508076682 4125)) (N 508351114 183 (L 508338826 1983) E)) (N 573612682 18468 (N 573350538 25596 (L 573088394 9216) E) (N 574136970 10935 (L 573616778 14074) E)))) (N 576242314 808 (N 575447690 25549 (N 575193738 14074 (N 574145226 1649 (L 574145162 6222) (L 575185546 25596)) (N 575202058 1649 (L 575201930 9181) E)) (N 575709834 5935 (N 575464074 4611 (L 575455882 6765) (L 575464202 362)) (N 576234122 3107 (L 575726218 956) E))) (N 577319562 6765 (N 577299146 1649 (N 577286794 14074 (L 577282698 18468) (L 577299082 6222)) (N 577315722 1649 (L 577315466 14074) E)) (N 577544842 5935 (N 577331850 808 (L 577319818 362) E) (N 577806986 13093 (L 577561226 956) E)))))) (N 627647370 195 (N 609018506 190 (N 590914186 3391 (N 577856138 121 (N 577840010 244 (N 577823434 244 (L 577823370 2066) (L 577839754 4869)) (N 577844106 12 (L 577843850 720) E)) (N 578368138 183 (N 578335370 840 (L 578331274 2175) (L 578364042 840)) (N 590389898 5096 (L 589865610 7761) E))) (N 606642826 5769 (N 594584202 1617 (N 594059914 5096 (L 590922378 828) (L 594076298 828)) (N 595108490 281 (L 594600586 121) E)) (N 608739978 5398 (N 607691402 2442 (L 606904970 5398) (L 607695498 903)) (N 609002122 2377 (L 608756362 903) E)))) (N 625779338 5328 (N 624472714 2558 (N 623944330 10242 (N 623420042 13608 (L 609788554 295) (L 623682186 14931)) (N 624468618 6084 (L 623948426 3858) E)) (N 625525386 3858 (N 624476874 195 (L 624476810 1608) (L 625517194 14931)) (N 625533706 195 (L 625533578 2558) E))) (N 626573962 97 (N 626041482 1425 (N 625795722 431 (L 625787530 602) (L 625795850 10)) (N 626565770 840 (L 626057866 104) E)) (N 627630730 1608 (N 627618442 3858 (L 627614346 10242) E) (N 627647114 3858 (L 627630794 195) E))))) (N 644391562 2211 (N 628662922 544 (N 628142730 401 (N 627876490 1425 (N 627651466 10 (L 627651210 602) (L 627663498 97)) (N 628138634 2388 (L 627892874 104) E)) (N 628171658 6 (N 628155082 6 (L 628155018 155) (L 628171402 401)) (N 628187786 3 (L 628175498 12) E))) (N 640725642 842 (N 640197258 3078 (N 628695690 99 (L 628667018 99) (L 628699786 5)) (N 640721546 2211 (L 640459402 3258) E)) (N 642556554 1560 (N 642302602 842 (L 642294410 3258) E) (N 642818698 324 (L 642564746 181) E)))) (N 708096650 9181 (N 644948618 122 (N 644653706 324 (N 644424330 842 (L 644395658 842) (L 644428426 181)) (N 644919946 122 (L 644915850 700) E)) (N 707830410 14823 (N 707306122 6912 (L 644952714 6) (L 707568266 20493)) (N 708092554 10935 (L 707834506 11802) E))) (N 709665418 20976 (N 709411466 11802 (N 708100810 1649 (L 708100746 6222) (L 709403274 20493)) (N 709415690 1649 (L 709415562 9181) E)) (N 709677834 362 (N 709677706 4611 (L 709673610 5880) E) (N 709939850 956 (L 709927562 5052) E))))))) (N 759734922 3258 (N 714392266 195 (N 713605770 6222 (N 712028810 4206 (N 711533386 1649 (N 711512714 6222 (N 711500426 14823 (L 710197898 828) (L 711504522 11802)) (N 711533194 11802 (L 711512778 1649) E)) (N 711762570 5052 (N 711537482 362 (L 711537290 5880) (L 711545482 828)) (N 712024714 10746 (L 711774858 956) E))) (N 712069770 121 (N 712057674 244 (N 712037066 244 (L 712037002 2066) (L 712057482 4206)) (N 712061770 12 (L 712061578 657) E)) (N 712323722 190 (N 712290954 903 (L 712286858 2442) (L 712319626 903)) (N 713601674 9181 (L 713597578 10935) E)))) (N 713671818 244 (N 713663114 6222 (N 713634442 4611 (N 713630346 9181 (L 713605834 1649) (L 713630474 1649)) (N 713638538 956 (L 713634570 362) E)) (N 713667210 956 (N 713663626 1649 (L 713663178 1649) (L 713663690 362)) (N 713671370 244 (L 713671306 2066) E))) (N 714125962 903 (N 713925258 828 (N 713859722 3391 (L 713671882 12) (L 713867914 828)) (N 714121866 2442 (L 713933450 121) E)) (N 714384010 6084 (N 714158730 190 (L 714154634 903) E) (N 714392202 1608 (L 714388106 2558) E))))) (N 730899082 295 (N 724083338 5535 (N 714449610 195 (N 714421002 10 (N 714416906 195 (L 714416778 2558) (L 714420874 431)) (N 714449546 1608 (L 714424970 104) E)) (N 714457738 155 (N 714450122 10 (L 714450058 195) (L 714453642 104)) (N 714458250 6 (L 714457802 6) E))) (N 728814218 121 (N 728277642 3993 (N 724869770 3107 (L 724607626 3993) (L 724877962 808)) (N 728801930 1381 (L 728289930 808) E)) (N 730382986 808 (N 730374794 3107 (L 729064074 295) E) (N 730448522 121 (L 730440330 808) E)))) (N 747152010 2175 (N 741646986 2175 (N 731234954 3 (N 731169418 97 (L 731161226 840) (L 731226762 97)) (N 741122698 4125 (L 740860554 4077) E)) (N 743219850 1983 (N 742957706 4125 (L 741651082 840) (L 742969994 840)) (N 743744138 281 (L 743232138 183) E))) (N 747971210 99 (N 747414154 281 (N 747184778 840 (L 747156106 840) (L 747188874 183)) (N 747942538 99 (L 747938442 544) E)) (N 757899914 3258 (N 757637770 3078 (L 747975306 5) E) (N 758166154 842 (L 758162058 2211) E)))))) (N 779428490 93 (N 776786570 387 (N 774414986 8262 (N 761864842 842 (N 760259210 324 (N 759997066 1560 (L 759743114 842) (L 760005258 181)) (N 761836170 842 (L 761832074 2211) E)) (N 762360458 122 (N 762094218 324 (L 761868938 181) (L 762356362 700)) (N 762393226 6 (L 762389130 122) E))) (N 775209674 173 (N 775201418 4932 (N 774939274 6819 (L 774677130 9929) (L 774943370 2819)) (N 775209610 1350 (L 775205514 2162) E)) (N 776524554 173 (N 776520330 2819 (L 776512138 9929) (L 776524426 2162)) (N 776782474 495 (L 776774282 3894) E)))) (N 778654346 87 (N 778613386 2819 (N 777298570 730 (N 777036426 1063 (L 776786698 10) (L 777048714 94)) (N 778609290 6819 (L 777306762 87) E)) (N 778642250 173 (N 778621642 173 (L 778621578 1350) (L 778642058 2819)) (N 778646346 10 (L 778646154 495) E))) (N 779166346 329 (N 779137674 329 (N 778883722 94 (L 778871434 1063) (L 779133578 1744)) (N 779145930 6 (L 779145866 139) E)) (N 779178634 3 (N 779170442 12 (L 779166538 6) E) (N 779399818 93 (L 779395722 490) E))))) (N 781492874 956 (N 780772554 10 (N 780739338 173 (N 780714634 1350 (N 780706442 4932 (L 779432586 5) (L 780710538 2162)) (N 780739210 2162 (L 780714698 173) E)) (N 780771978 1350 (N 780743434 10 (L 780743306 387) (L 780747402 94)) (N 780772490 173 (L 780772042 173) E))) (N 781034122 87 (N 780780682 6 (N 780780170 139 (L 780776074 94) (L 780780234 6)) (N 780976778 87 (L 780968586 730) E)) (N 781234826 93 (N 781230730 490 (L 781042314 3) E) (N 781267594 5 (L 781263498 93) E)))) (N 14145856138 5120 (N 781533834 2 (N 781525642 198 (N 781501066 108 (L 781496970 198) (L 781501130 5)) (N 781529738 8 (L 781525770 5) E)) (N 781562506 2 (N 781558474 5 (L 781558410 108) (L 781558922 5)) (N 13072114314 6400 (L 781566602 2) E))) (N 15253414538 6075 (N 15236375178 3072 (N 14162895498 9234 (L 14162633354 3840) (L 15219597962 4096)) (N 15253152394 2304 (L 15236637322 7695) E)) (N 19531342474 6400 (N 15253680778 3199 (L 15253676682 4374) E) (N 19548643978 9234 (L 19548119690 5120) E))))))))
private def q4_12_3 : DistTree := (N 45402604170 3199 (N 36948206218 3199 (N 30369424010 15128 (N 28155093642 7695 (N 21712380554 2839 (N 20622385802 10844 (N 20571529866 8000 (N 19565683338 6075 (L 19565421194 7695) (L 19565691530 3199)) (N 20621861514 15488 (L 20605084298 19472) E)) (N 20639433354 1835 (N 20639163018 9233 (L 20638638730 12544) (L 20639425162 7287)) (N 21695603338 3350 (L 21645271690 2240) E))) (N 23826309770 2081 (N 22786122378 1896 (N 22719013514 1536 (L 21713166986 1406) (L 22752567946 2814)) (N 23792755338 1024 (L 22786646666 1172) E)) (N 28138054282 3840 (N 23843611274 1079 (L 23843086986 1641) (L 28104499850 6400)) (N 28154831498 3072 (L 28138316426 9234) E)))) (N 28289835658 1079 (N 28238717578 19472 (N 28222726794 9234 (N 28155622026 3199 (L 28155617930 4374) (L 28221940362 6400)) (N 28223001226 3199 (L 28222988938 7695) E)) (N 28272272010 2814 (N 28239766154 9233 (L 28239504010 10844) (L 28239778442 1835)) (N 28289049226 2081 (L 28273320586 1172) E))) (N 30285537930 8712 (N 29229359754 1406 (N 29211796106 3350 (L 29161464458 2240) (L 29228573322 2839)) (N 30251983498 15128 (L 30235206282 4800) E)) (N 30302577290 6936 (N 30302315146 7056 (L 30285800074 8176) E) (N 30303105674 1326 (L 30303101578 3735) E))))) (N 32533684874 2395 (N 31376056970 1413 (N 30387262090 249 (N 30386201226 13120 (N 30370472586 6936 (L 30370210442 8176) (L 30370484874 1326)) (N 30387249802 2971 (L 30386987658 3379) E)) (N 30437319306 434 (N 30420804234 440 (L 30419755658 2174) (L 30436532874 1752)) (N 31325725322 2918 (L 31308948106 1152) E))) (N 32382689930 768 (N 31459943050 3025 (N 31443165834 2918 (L 31376319114 1254) (L 31444214410 1254)) (N 31510274698 317 (L 31460991626 654) E)) (N 32433283722 1119 (N 32433021578 1206 (L 32399467146 2129) E) (N 32517694090 1119 (L 32516907658 2129) E)))) (N 36828652170 15488 (N 36745028234 6075 (N 36711211658 3840 (N 32567239306 307 (L 32534471306 620) (L 36694434442 5120)) (N 36744766090 2304 (L 36711473802 9234) E)) (N 36812399242 9234 (N 36745294474 3199 (L 36745290378 4374) (L 36811874954 5120)) (N 36812931722 3199 (L 36812923530 6075) E))) (N 36879508106 1079 (N 36845429386 3350 (N 36829700746 7287 (L 36829176458 10844) (L 36829708938 1835)) (N 36878983818 1641 (L 36846477962 1406) E)) (N 36947141258 4374 (N 36946354826 9234 (L 36946092682 3840) E) (N 36948189834 9234 (L 36947145354 3199) E)))))) (N 40100209290 1084 (N 38825140874 1152 (N 36982792842 434 (N 36979909258 8176 (N 36962869898 3350 (N 36948468362 1835 (L 36948451978 10844) (L 36949238410 1079)) (N 36979647114 8712 (L 36963918474 1406) E)) (N 36981760650 1326 (N 36980699786 1326 (L 36980695690 3735) (L 36981744266 8176)) (N 36982022794 249 (L 36982006410 3379) E))) (N 37818507914 1896 (N 37015560842 620 (N 37013463690 1119 (L 37013201546 1206) (L 37015298698 1119)) (N 37784953482 2814 (L 37751399050 1536) E)) (N 38053388938 2174 (N 38019834506 2814 (L 37819032202 1172) (L 38020883082 1172)) (N 38086943370 307 (L 38054437514 440) E)))) (N 39966253706 4293 (N 38977184394 654 (N 38959358602 2918 (N 38892249738 1413 (L 38841918090 2918) (L 38892511882 1254)) (N 38976135818 3025 (L 38960407178 1254) E)) (N 39932437130 6885 (N 39898882698 2880 (L 39026467466 317) (L 39915659914 9504)) (N 39965991562 4131 (L 39932699274 6480) E))) (N 40049877642 8568 (N 40033624714 6480 (N 39966519946 1054 (L 39966515850 2934) (L 40033100426 9504)) (N 40034157194 1054 (L 40034149002 4293) E)) (N 40050934410 208 (N 40050926218 1940 (L 40050401930 2801) E) (N 40067703434 400 (L 40066654858 1994) E))))) (N 40989401738 1713 (N 40201134730 1999 (N 40169431690 1054 (N 40168366730 2934 (N 40167318154 6885 (L 40100733578 345) (L 40167580298 6480)) (N 40169415306 6480 (L 40168370826 1054) E)) (N 40184095370 1994 (N 40169693834 208 (L 40169677450 2801) (L 40170463882 345)) (N 40200872586 4392 (L 40185143946 400) E))) (N 40204018314 46 (N 40202986122 139 (N 40201925258 139 (L 40201921162 870) (L 40202969738 1999)) (N 40203248266 6 (L 40203231882 270) E)) (N 40236524170 357 (N 40234689162 357 (L 40234427018 762) E) (N 40972624522 576 (L 40236786314 70) E)))) (N 41274876554 449 (N 41140396682 371 (N 41107366538 1134 (N 41006441098 1134 (L 41006178954 1233) (L 41106842250 1713)) (N 41124143754 621 (L 41123619466 1911) E)) (N 41243419274 621 (N 41241322122 1134 (L 41241059978 1233) (L 41243157130 1134)) (N 41274614410 981 (L 41257837194 371) E))) (N 45318185610 6075 (N 45301146250 3072 (N 41276973706 83 (L 41276711562 449) (L 45284369034 4096)) (N 45317923466 2304 (L 45301408394 7695) E)) (N 45401809546 4096 (N 45318451850 3199 (L 45318447754 4374) E) (N 45402595978 6075 (L 45402333834 7695) E))))))) (N 47868060298 762 (N 45703799434 1413 (N 45572465290 440 (N 45538136714 3199 (N 45452141194 1896 (N 45419381386 1835 (N 45419111050 9233 (L 45418586762 12544) (L 45419373194 7287)) (N 45436150410 1406 (L 45435363978 2839) E)) (N 45536813706 4374 (N 45536027274 3072 (L 45452665482 1172) (L 45536289418 7695)) (N 45538124426 7695 (L 45536817802 3199) E))) (N 45569843850 6936 (N 45552804490 2839 (N 45538398858 1835 (L 45538386570 9233) (L 45538910858 1172)) (N 45569581706 7056 (L 45553590922 1406) E)) (N 45571691146 1326 (N 45570372234 1326 (L 45570368138 3735) (L 45571678858 6936)) (N 45571953290 249 (L 45571941002 2971) E)))) (N 45674439306 4374 (N 45670769290 4374 (N 45588718218 654 (N 45586621066 1254 (L 45586358922 1413) (L 45588456074 1254)) (N 45670507146 6075 (L 45670245002 2304) E)) (N 45672604298 7287 (N 45672342154 6075 (L 45670773386 3199) (L 45672350346 3199)) (N 45672866442 1406 (L 45672612490 1835) E))) (N 45674996362 1326 (N 45674701450 1406 (N 45674472074 3199 (L 45674443402 3199) (L 45674476170 1835)) (N 45674967690 1326 (L 45674963594 3735) E)) (N 45687546506 1172 (N 45687022218 1896 (L 45675000458 249) E) (N 45691740810 440 (L 45691216522 1172) E))))) (N 46610555530 1079 (N 45724775050 1054 (N 45721105034 1054 (N 45720576650 4131 (N 45705896586 1254 (L 45704061578 1254) (L 45706158730 654)) (N 45721100938 2934 (L 45720838794 4293) E)) (N 45722944138 208 (N 45722681994 1054 (L 45722673802 4293) (L 45722935946 1940)) (N 45724770954 2934 (L 45723198090 400) E))) (N 45725332106 6 (N 45725295242 870 (N 45724807818 208 (L 45724803722 1054) (L 45725033098 400)) (N 45725328010 139 (L 45725299338 139) E)) (N 46391665290 1641 (N 46374888074 2081 (L 46341333642 1024) E) (N 46609769098 2081 (L 46392189578 1079) E)))) (N 47431852682 2129 (N 46748705418 434 (N 46743986826 1641 (N 46644109962 434 (L 46643323530 1752) (L 46660100746 317)) (N 46748181130 1079 (L 46744511114 1079) E)) (N 46798512778 345 (N 46794318474 1084 (L 46777541258 317) (L 46794842762 345)) (N 47415075466 768 (L 46799037066 46) E))) (N 47599624842 307 (N 47550079626 1119 (N 47465669258 1119 (L 47465407114 1206) (L 47549293194 2129)) (N 47566856842 620 (L 47566070410 2395) E)) (N 47819825802 1119 (N 47817990794 1119 (L 47817728650 1206) E) (N 47834505866 307 (L 47820087946 620) E)))))) (N 49865335434 756 (N 49613415050 2415 (N 48757514890 1134 (N 48522633866 1134 (N 48488817290 576 (N 47870157450 357 (L 47868322442 357) (L 47870419594 70)) (N 48522371722 1233 (L 48505594506 1713) E)) (N 48640336522 621 (N 48623559306 1134 (L 48623035018 1713) (L 48639812234 1911)) (N 48757252746 1233 (L 48656589450 371) E))) (N 48793166474 83 (N 48790807178 981 (N 48759612042 621 (L 48759349898 1134) (L 48774029962 371)) (N 48792904330 449 (L 48791069322 449) E)) (N 49596375690 4542 (N 49579336330 6183 (L 49562559114 1728) (L 49596113546 4482)) (N 49613152906 3547 (L 49612890762 3321) E)))) (N 49830994570 4482 (N 49714078346 2143 (N 49697563274 3547 (N 49696776842 6183 (L 49613419146 905) (L 49697301130 4542)) (N 49713554058 6006 (L 49697571466 905) E)) (N 49731117706 348 (N 49714348682 189 (L 49714340490 1686) (L 49730331274 1442)) (N 49747632778 303 (L 49747108490 974) E))) (N 49833366154 189 (N 49833091722 4542 (N 49831781002 2415 (L 49831256714 4542) (L 49831785098 905)) (N 49833353866 2143 (L 49833104010 905) E)) (N 49848558218 348 (N 49847771786 1442 (L 49833878154 303) E) (N 49864811146 1527 (L 49864549002 3078) E))))) (N 49969963658 127 (N 49965740682 905 (N 49881326218 702 (N 49866908298 228 (N 49866646154 1527 (L 49865339530 127) (L 49866658442 127)) (N 49867432586 42 (L 49866920586 6) E)) (N 49965212298 3321 (N 49883423370 329 (L 49881588362 329) (L 49883685514 66)) (N 49965736586 2415 (L 49965474442 3547) E))) (N 49969410698 905 (N 49967579786 189 (N 49967317642 905 (L 49967309450 3547) (L 49967571594 1686)) (N 49969406602 2415 (L 49967833738 348) E)) (N 49969668746 348 (N 49969443466 189 (L 49969439370 905) E) (N 49969934986 127 (L 49969930890 756) E)))) (N 50017641098 934 (N 49999028874 329 (N 49986183818 303 (N 49981989514 974 (L 49969967754 6) (L 49982513802 303)) (N 49998766730 702 (L 49986708106 42) E)) (N 50015806090 934 (N 50001126026 66 (L 50000863882 329) (L 50015543946 1752)) (N 50016072330 102 (L 50016068234 590) E))) (N 50019771018 102 (N 50018165386 36 (N 50017903242 150 (L 50017649290 102) (L 50017911434 5)) (N 50019742346 102 (L 50019738250 590) E)) (N 50020262538 54 (N 50020000394 36 (L 50019775114 5) E) (N 50020295306 3 (L 50020266634 3) E))))))))
private def t4_12 : DistTree := N 322486922 5880 (N 3191434 40662 q4_12_0 q4_12_1) (N 19564896906 4096 q4_12_2 q4_12_3)
private def q4_13_0 : DistTree := (N 115786 408 (N 2370 143 (N 1619 4 (N 834 5844 (N 35 264 (N 17 244 (N 9 4504 (N 4 156 (N 3 244 (L 2 4504) E) (L 5 120)) (N 12 6972 (N 11 10036 (L 10 104872) E) (L 13 5356))) (N 26 6972 (N 21 264 (N 20 308 (L 18 10036) E) (L 25 156)) (N 33 120 (N 29 172 (L 27 308) E) (L 34 5356)))) (N 709 273 (N 645 5860 (N 643 10832 (N 642 120628 (L 36 172) E) (L 644 7564)) (N 706 10852 (N 650 922980 (L 649 120628) E) (L 708 317))) (N 773 179 (N 770 7556 (N 714 259680 (L 713 10852) E) (L 771 318)) (N 778 189304 (L 777 7556) (L 779 14848))))) (N 1221 4 (N 1154 10852 (N 843 12304 (N 841 5844 (N 836 179 (L 835 274) E) (L 842 146568)) (N 1100 318 (N 1098 10832 (L 844 8608) E) (L 1101 274))) (N 1164 14848 (N 1161 10852 (N 1157 273 (L 1156 317) E) (L 1162 259680)) (N 1218 420 (L 1165 12304) (L 1220 4)))) (N 1346 278 (N 1282 334 (N 1228 512 (N 1226 19216 (L 1225 420) E) (L 1229 448)) (N 1290 15304 (N 1289 334 (L 1285 3) E) (L 1293 354))) (N 1610 7564 (N 1354 12368 (N 1353 278 (L 1348 3) E) (L 1356 342)) (N 1613 179 (L 1611 317) (L 1618 317)))))) (N 2124 179 (N 1795 3 (N 1682 14848 (N 1673 7556 (N 1667 318 (N 1666 7556 (L 1621 3) E) (L 1669 179)) (N 1677 8608 (N 1675 14848 (L 1674 189304) E) (L 1681 318))) (N 1737 334 (N 1730 334 (N 1685 342 (L 1683 512) E) (L 1733 3)) (N 1741 354 (L 1738 15304) (L 1794 215)))) (N 1859 3 (N 1805 231 (N 1802 10480 (N 1801 215 (L 1797 2) E) (L 1803 398)) (N 1813 3 (N 1810 398 (L 1809 3) E) (L 1858 179))) (N 1874 337 (N 1867 337 (N 1866 8692 (L 1865 179) E) (L 1873 3)) (N 2122 5860 (L 1875 4) (L 2123 273))))) (N 2202 8608 (N 2185 5844 (N 2139 3 (N 2132 3 (N 2131 4 (L 2130 273) E) (L 2138 179)) (N 2179 274 (N 2178 5844 (L 2140 2) E) (L 2180 179))) (N 2194 12304 (N 2188 8608 (N 2187 12304 (L 2186 146568) E) (L 2193 274)) (N 2196 354 (L 2195 448) (L 2201 179)))) (N 2268 3 (N 2249 278 (N 2242 278 (N 2204 231 (L 2203 354) E) (L 2244 3)) (N 2265 3 (N 2252 342 (L 2250 12368) E) (L 2266 342))) (N 2315 337 (N 2313 179 (N 2307 3 (L 2306 179) E) (L 2314 8692)) (N 2322 337 (L 2321 3) (L 2323 4))))))) (N 78665 460 (N 53954 6583 (N 45698 144992 (N 2393 2 (N 2379 298 (N 2377 143 (N 2372 2 (L 2371 3) E) (L 2378 6736)) (N 2386 298 (N 2385 3 (L 2380 195) E) (L 2388 3))) (N 41604 53540 (N 41602 543954 (N 2395 3 (L 2394 195) E) (L 41603 72756)) (N 41609 543954 (L 41605 41804) (L 41610 1771470)))) (N 49858 7909 (N 49794 105768 (N 45705 144992 (N 45701 6605 (L 45700 7927) E) (L 45706 1127571)) (N 49801 105768 (N 49797 4632 (L 49795 7895) E) (L 49802 851610))) (N 53891 6565 (N 49866 204480 (N 49865 7909 (L 49861 173) E) (L 53890 82272)) (N 53897 82272 (L 53892 4624) (L 53898 667230))))) (N 74501 173 (N 70410 7895 (N 54019 174 (N 53962 168448 (N 53961 6583 (L 53956 173) E) (L 54018 4616)) (N 54027 8747 (N 54026 123056 (L 54025 4616) E) (L 70282 72756))) (N 74373 6605 (N 74370 144992 (N 70476 174 (L 70474 6565) E) (L 74372 7927)) (N 74378 1127571 (L 74377 144992) (L 74498 7909)))) (N 78469 460 (N 74569 6583 (N 74562 6583 (N 74506 204480 (L 74505 7909) E) (L 74564 173)) (N 78466 20432 (N 74572 8747 (L 74570 168448) E) (L 78468 524))) (N 78601 524 (N 78594 524 (N 78474 259200 (L 78473 20432) E) (L 78597 4)) (N 78658 460 (L 78602 26724) (L 78660 4)))))) (N 107338 123056 (N 103242 4624 (N 86658 6653 (N 82569 8391 (N 82562 8391 (N 78668 552 (L 78666 22668) E) (L 82565 190)) (N 82761 190 (N 82754 190 (L 82570 110522) E) (L 82762 9261))) (N 86793 178 (N 86666 86518 (N 86665 6653 (L 86660 178) E) (L 86786 178)) (N 103050 53540 (L 86794 8837) (L 103114 7927)))) (N 107145 105768 (N 103629 4 (N 103565 173 (N 103562 7927 (L 103243 173) E) (L 103626 524)) (N 107139 7895 (N 107138 105768 (L 103754 178) E) (L 107141 4632))) (N 107210 204480 (N 107205 173 (N 107202 7909 (L 107146 851610) E) (L 107209 7909)) (N 107331 174 (L 107330 4616) (L 107337 4616))))) (N 111241 8391 (N 107717 4 (N 107653 173 (N 107597 174 (N 107594 7895 (L 107339 8747) E) (L 107650 7909)) (N 107661 8747 (N 107658 204480 (L 107657 7909) E) (L 107714 524))) (N 107849 178 (N 107725 552 (N 107722 26724 (L 107721 524) E) (L 107842 178)) (N 111234 8391 (L 107850 8837) (L 111237 190)))) (N 115394 407 (N 115330 11208 (N 111433 190 (N 111426 190 (L 111242 110522) E) (L 111434 9261)) (N 115337 11208 (N 115333 238 (L 115331 408) E) (L 115338 149760))) (N 115523 3 (N 115402 20856 (N 115401 407 (L 115397 3) E) (L 115522 238)) (N 115530 12536 (L 115529 238) (L 115531 427)))))))) (N 153162 202 (N 140883 4 (N 136850 173 (N 119498 8873 (N 115917 4 (N 115850 20856 (N 115845 3 (N 115842 407 (L 115789 3) E) (L 115849 407)) (N 115913 4 (N 115906 4 (L 115853 427) E) (L 115914 616))) (N 119427 174 (N 116042 432 (N 116041 3 (L 116034 3) E) (L 119426 4700)) (N 119490 173 (N 119434 64262 (L 119433 4700) E) (L 119497 173)))) (N 135946 4632 (N 120002 4 (N 119945 173 (N 119938 173 (L 119882 174) E) (L 119946 8873)) (N 135818 41804 (N 120010 552 (L 120009 4) E) (L 135882 6605))) (N 136396 4 (N 136332 173 (N 136330 6605 (L 135947 173) E) (L 136394 460)) (N 136842 4632 (L 136458 190) (L 136843 173))))) (N 140043 8747 (N 139914 667230 (N 136978 3 (N 136970 238 (N 136906 190 (L 136851 4) E) (L 136971 3)) (N 139908 4624 (N 139907 6565 (L 139906 82272) E) (L 139913 82272))) (N 140034 4616 (N 139977 6583 (N 139972 173 (L 139970 6583) E) (L 139978 168448)) (N 140041 4616 (L 140035 174) (L 140042 123056)))) (N 140489 460 (N 140425 6583 (N 140418 6583 (N 140364 174 (L 140362 6565) E) (L 140420 173)) (N 140482 460 (N 140428 8747 (L 140426 168448) E) (L 140484 4))) (N 140554 9261 (N 140546 190 (N 140492 552 (L 140490 22668) E) (L 140553 190)) (N 140875 173 (L 140874 4624) (L 140882 173)))))) (N 148162 173 (N 141075 4 (N 141001 190 (N 140939 8747 (N 140937 4616 (N 140931 174 (L 140930 4616) E) (L 140938 123056)) (N 140947 552 (N 140946 8747 (L 140945 174) E) (L 140994 190))) (N 141066 12536 (N 141059 3 (N 141058 238 (L 141002 9261) E) (L 141065 238)) (N 141073 3 (L 141067 427) (L 141074 427)))) (N 145033 178 (N 144130 178 (N 144009 6653 (N 144004 178 (L 144002 6653) E) (L 144010 86518)) (N 144970 178 (N 144138 8837 (L 144137 178) E) (L 145026 178))) (N 148098 4700 (N 145161 3 (N 145154 3 (L 145034 8837) E) (L 145162 432)) (N 148105 4700 (L 148099 174) (L 148106 64262))))) (N 152322 202 (N 152194 7280 (N 148617 173 (N 148554 174 (N 148170 8873 (L 148169 173) E) (L 148610 173)) (N 148681 4 (N 148674 4 (L 148618 8873) E) (L 148682 552))) (N 152258 307 (N 152201 7280 (N 152196 202 (L 152195 308) E) (L 152202 96352)) (N 152265 307 (L 152260 3) (L 152266 14736)))) (N 152714 14736 (N 152650 308 (N 152330 10408 (N 152329 202 (L 152323 3) E) (L 152331 371)) (N 152708 3 (N 152706 307 (L 152652 3) E) (L 152713 307))) (N 152780 4 (N 152777 4 (N 152770 4 (L 152716 371) E) (L 152778 488)) (N 152841 3 (L 152834 3) (L 152842 388))))))) (N 5022340 7050 (N 3191434 614817 (N 2663042 710937 (N 153235 4 (N 153225 202 (N 153218 202 (N 153170 3 (L 153163 3) E) (L 153219 3)) (N 153233 3 (N 153227 371 (L 153226 10408) E) (L 153234 371))) (N 153353 2 (N 153290 388 (N 153289 3 (L 153282 3) E) (L 153346 2)) (N 153355 3 (L 153354 254) (L 153362 3)))) (N 2925194 1433619 (N 2663050 1021952 (N 2663045 88368 (N 2663044 111516 (L 2663043 145743) E) (L 2663049 710937)) (N 2925189 31391 (N 2925188 37885 (L 2925186 430257) E) (L 2925193 430257))) (N 3187338 1110429 (N 3187333 22975 (N 3187331 37523 (L 3187330 324798) E) (L 3187337 324798)) (N 3191429 3096 (L 3191426 74745) (L 3191433 74745))))) (N 4510346 31003 (N 3457666 45147 (N 3449482 878121 (N 3449476 22917 (N 3449475 31003 (L 3449474 255018) E) (L 3449481 255018)) (N 3453577 61753 (N 3453572 3094 (L 3453570 61753) E) (L 3453578 506997))) (N 3457737 3085 (N 3457674 382626 (N 3457673 45147 (L 3457667 3079) E) (L 3457730 3085)) (N 4498058 145743 (L 3457738 84553) (L 4506250 37523)))) (N 4768394 614817 (N 4760201 430257 (N 4760196 37885 (N 4760194 430257 (L 4510474 3079) E) (L 4760197 31391)) (N 4768389 3096 (N 4768386 74745 (L 4760202 1433619) E) (L 4768393 74745))) (N 4772610 3085 (N 4772489 61753 (N 4772484 3094 (L 4772482 61753) E) (L 4772490 506997)) (N 4772618 84553 (L 4772617 3085) (L 5022338 142290)))))) (N 6857346 324798 (N 5296770 3355 (N 5034633 11972 (N 5030533 282 (N 5022346 765612 (N 5022345 142290 (L 5022341 6000) E) (L 5030530 14072)) (N 5034626 11972 (N 5030538 193716 (L 5030537 14072) E) (L 5034628 282))) (N 5284482 41755 (N 5034761 282 (N 5034754 282 (L 5034634 162306) E) (L 5034762 15340)) (N 5284489 41755 (L 5284485 1683) (L 5284490 234035)))) (N 6595210 111516 (N 5546633 32069 (N 5546626 32069 (N 5296778 46937 (L 5296777 3355) E) (L 5546628 1571)) (N 5554825 3133 (N 5554818 3133 (L 5546634 179379) E) (L 5554826 43623))) (N 6628170 3094 (N 6607562 3094 (N 6607498 22917 (L 6599306 37885) E) (L 6627978 37885)) (N 6632266 282 (L 6632074 7050) (L 6640266 1571))))) (N 6890117 3096 (N 6869635 3079 (N 6861442 74745 (N 6857353 324798 (N 6857349 22975 (L 6857347 37523) E) (L 6857354 1110429)) (N 6861450 614817 (N 6861449 74745 (L 6861445 3096) E) (L 6869634 45147))) (N 6869706 84553 (N 6869698 3085 (N 6869642 382626 (L 6869641 45147) E) (L 6869705 3085)) (N 6886218 3079 (L 6886026 37523) (L 6890114 74745)))) (N 6894402 282 (N 6890314 84553 (N 6890306 3085 (N 6890122 614817 (L 6890121 74745) E) (L 6890313 3085)) (N 6894217 14072 (N 6894213 282 (L 6894210 14072) E) (L 6894218 193716))) (N 6902410 43623 (N 6902402 3133 (N 6894410 15340 (L 6894409 282) E) (L 6902409 3133)) (N 7119493 1683 (L 7119490 41755) (L 7119497 41755)))))))))
private def q4_13_1 : DistTree := (N 322216586 334059 (N 9290377 223 (N 8958596 3094 (N 7643778 23981 (N 7410314 5502 (N 7385733 218 (N 7381635 5502 (N 7131786 46937 (N 7131785 3355 (L 7131778 3355) E) (L 7381634 82608)) (N 7381642 464022 (N 7381641 82608 (L 7381637 3334) E) (L 7385730 11012))) (N 7393929 6652 (N 7393922 6652 (N 7385738 153290 (L 7385737 11012) E) (L 7393923 219)) (N 7393993 218 (N 7393986 218 (L 7393930 94774) E) (L 7393994 12032)))) (N 7418501 4 (N 7414410 153290 (N 7414405 218 (N 7414402 11012 (L 7410506 219) E) (L 7414409 11012)) (N 7414602 12032 (N 7414601 218 (L 7414594 218) E) (L 7418498 628))) (N 7418698 656 (N 7418690 4 (N 7418506 17560 (L 7418505 628) E) (L 7418697 4)) (N 7426697 223 (L 7426690 223) (L 7426698 6074))))) (N 8725258 3096 (N 7676554 44351 (N 7647881 3148 (N 7643786 138848 (N 7643785 23981 (L 7643779 1571) E) (L 7647874 3148)) (N 7676546 3148 (N 7672458 1571 (L 7647882 44351) E) (L 7676553 3148))) (N 8696458 31391 (N 7680650 7754 (N 7680649 282 (L 7680642 282) E) (L 8692362 88368)) (N 8700618 3096 (L 8700554 22975) (L 8725130 31391)))) (N 8766154 218 (N 8757962 3096 (N 8733322 1683 (N 8729354 282 (L 8729226 6000) E) (L 8757898 22975)) (N 8761994 1683 (N 8758474 282 (L 8758410 3096) E) (L 8766090 3334))) (N 8954500 22917 (N 8954498 255018 (N 8766666 4 (L 8766602 218) E) (L 8954499 31003)) (N 8954506 878121 (L 8954505 255018) (L 8958594 61753)))))) (N 9020105 3085 (N 8991362 11972 (N 8983178 31003 (N 8962697 45147 (N 8962690 45147 (N 8958602 506997 (L 8958601 61753) E) (L 8962691 3079)) (N 8962761 3085 (N 8962754 3085 (L 8962698 382626) E) (L 8962762 84553))) (N 8987274 506997 (N 8987268 3094 (N 8987266 61753 (L 8983306 3079) E) (L 8987273 61753)) (N 8987401 3085 (L 8987394 3085) (L 8987402 84553)))) (N 9015946 22917 (N 8991497 282 (N 8991370 162306 (N 8991369 11972 (L 8991364 282) E) (L 8991490 282)) (N 8995465 3355 (N 8995458 3355 (L 8991498 15340) E) (L 8995466 46937))) (N 9020035 3079 (N 9016522 282 (N 9016458 3094 (L 9016010 3094) E) (L 9020034 45147)) (N 9020042 382626 (L 9020041 45147) (L 9020098 3085))))) (N 9028682 219 (N 9024137 3355 (N 9020554 84553 (N 9020546 3085 (N 9020490 3079 (L 9020106 84553) E) (L 9020553 3085)) (N 9020618 15340 (N 9020617 282 (L 9020610 282) E) (L 9024130 3355))) (N 9028234 94774 (N 9028227 219 (N 9028226 6652 (L 9024138 46937) E) (L 9028233 6652)) (N 9028297 218 (L 9028290 218) (L 9028298 12032)))) (N 9216650 179379 (N 9028809 4 (N 9028746 12032 (N 9028745 218 (L 9028738 218) E) (L 9028802 4)) (N 9216644 1571 (N 9216642 32069 (L 9028810 656) E) (L 9216649 32069))) (N 9282178 3133 (N 9224842 43623 (N 9224841 3133 (L 9224834 3133) E) (L 9278090 1571)) (N 9282186 43623 (L 9282185 3133) (L 9290370 223))))))) (N 9814722 3 (N 9773826 190 (N 9740937 53578 (N 9511554 3148 (N 9478794 138848 (N 9478787 1571 (N 9478786 23981 (L 9290378 6074) E) (L 9478793 23981)) (N 9482890 44351 (N 9482889 3148 (L 9482882 3148) E) (L 9507466 1571))) (N 9515658 7754 (N 9515650 282 (N 9511562 44351 (L 9511561 3148) E) (L 9515657 282)) (N 9740931 3910 (L 9740930 53578) (L 9740932 2776)))) (N 9749186 190 (N 9745034 106376 (N 9745028 190 (N 9745026 7836 (L 9740938 301230) E) (L 9745033 7836)) (N 9749129 5544 (N 9749123 191 (L 9749122 5544) E) (L 9749130 78422))) (N 9773698 7836 (N 9769610 3910 (N 9749194 10228 (L 9749193 190) E) (L 9769738 191)) (N 9773705 7836 (L 9773700 190) (L 9773706 106376))))) (N 9806473 5544 (N 9781890 207 (N 9777801 500 (N 9777794 500 (N 9773834 10228 (L 9773833 190) E) (L 9777796 4)) (N 9777929 4 (N 9777922 4 (L 9777802 13120) E) (L 9777930 592))) (N 9802890 190 (N 9802378 2776 (N 9781898 5400 (L 9781897 207) E) (L 9802442 190)) (N 9806466 5544 (L 9802954 4) (L 9806467 191)))) (N 9807049 4 (N 9806922 191 (N 9806537 190 (N 9806530 190 (L 9806474 78422) E) (L 9806538 10228)) (N 9806986 10228 (N 9806985 190 (L 9806978 190) E) (L 9807042 4))) (N 9814658 261 (N 9810569 207 (N 9810562 207 (L 9807050 592) E) (L 9810570 5400)) (N 9814665 261 (L 9814659 3) (L 9814666 7336)))))) (N 221291139 11518 (N 203989634 323727 (N 170435204 85957 (N 9815177 3 (N 9815114 3 (N 9814730 461 (L 9814729 3) E) (L 9815170 3)) (N 170435202 313344 (N 9815242 4 (L 9815178 461) E) (L 170435203 109491))) (N 187212420 59316 (N 170435210 160000 (N 170435209 313344 (L 170435205 68874) E) (L 187212418 418289)) (N 187212425 418289 (L 187212421 49359) (L 187212426 618752)))) (N 220766851 48300 (N 204251778 172397 (N 203989641 323727 (N 203989637 37299 (L 203989635 58477) E) (L 203989642 488448)) (N 204251786 601040 (N 204251785 172397 (L 204251781 11666) E) (L 220766850 256167))) (N 221028996 11646 (N 220766858 389120 (N 220766857 256167 (L 220766852 37015) E) (L 221028994 142374)) (N 221029002 497196 (L 221029001 142374) (L 221291138 107426))))) (N 305439362 142374 (N 304652930 418289 (N 221295242 197751 (N 221295234 22937 (N 221291146 384516 (L 221291145 107426) E) (L 221295241 22937)) (N 288662154 48300 (N 288400010 58477 (L 287875722 109491) E) (L 288670346 11518))) (N 305177218 172397 (N 304652937 418289 (N 304652933 49359 (L 304652932 59316) E) (L 304652938 618752)) (N 305177225 172397 (L 305177221 11666) (L 305177226 601040)))) (N 321430153 287654 (N 305447561 22937 (N 305439370 497196 (N 305439369 142374 (L 305439364 11646) E) (L 305447554 22937)) (N 321430148 23551 (N 321430146 287654 (L 305447562 197751) E) (L 321430149 19815))) (N 321954442 400291 (N 321954437 2687 (N 321954434 69915 (L 321430154 737536) E) (L 321954441 69915)) (N 322216580 2687 (L 322216578 58725) (L 322216585 58725)))))))) (N 574923402 48300 (N 472687241 55495 (N 439657097 107426 (N 422355594 59316 (N 338993802 77334 (N 338207365 4438 (N 322224778 78048 (N 322224777 5360 (L 322224770 5360) E) (L 338207362 67993)) (N 338993794 13106 (N 338207370 185868 (L 338207369 67993) E) (L 338993801 13106))) (N 355508866 11934 (N 354984585 51132 (N 354984580 4038 (L 354984578 51132) E) (L 354984586 139923)) (N 355508874 70314 (L 355508873 11934) (L 422093450 85957)))) (N 438870661 37299 (N 424452746 23551 (N 424190602 59316 (N 422883978 11646 (L 422879882 37015) E) (L 424202890 11646)) (N 438870658 323727 (N 424977034 4038 (L 424465034 2687) E) (L 438870659 58477))) (N 439132809 172397 (N 439132802 172397 (N 438870666 488448 (L 438870665 323727) E) (L 439132805 11666)) (N 439657090 107426 (L 439132810 601040) (L 439657091 11518))))) (N 441242249 5360 (N 440967818 601040 (N 440705674 58477 (N 439661193 22937 (N 439661186 22937 (L 439657098 384516) E) (L 439661194 197751)) (N 440967813 11666 (N 440967810 172397 (L 440717962 11518) E) (L 440967817 172397))) (N 441229957 2687 (N 440980106 197751 (N 440980105 22937 (L 440980098 22937) E) (L 441229954 69915)) (N 441229962 400291 (L 441229961 69915) (L 441242242 5360)))) (N 456434313 13106 (N 455647874 67993 (N 441754249 11934 (N 441754242 11934 (L 441242250 78048) E) (L 441754250 70314)) (N 455647882 185868 (N 455647881 67993 (L 455647877 4438) E) (L 456434306 13106))) (N 472425097 174933 (N 472425091 18560 (N 472425090 174933 (L 456434314 77334) E) (L 472425093 11631)) (N 472687234 55495 (L 472425098 464544) (L 472687237 2112)))))) (N 491299466 72132 (N 474784389 167 (N 474272394 2105 (N 473211530 203889 (N 473211523 2105 (N 473211522 34424 (L 472687242 321297) E) (L 473211529 34424)) (N 473215626 62133 (N 473215625 4213 (L 473215618 4213) E) (L 474260106 18560))) (N 474534530 4213 (N 474522249 55495 (N 474522245 2112 (L 474522242 55495) E) (L 474522250 321297)) (N 474534538 62133 (L 474534537 4213) (L 474784386 9193)))) (N 489202307 4076 (N 474796682 9937 (N 474796674 334 (N 474784394 90306 (L 474784393 9193) E) (L 474796681 334)) (N 475308682 21240 (N 475308681 2137 (L 475308674 2137) E) (L 489202306 39798))) (N 489464458 72132 (N 489464450 12177 (N 489202314 111009 (L 489202313 39798) E) (L 489464457 12177)) (N 491299458 12177 (L 491037322 4076) (L 491299465 12177))))) (N 561033866 2112 (N 558670474 19815 (N 556573322 49359 (N 491561610 26988 (N 491561609 2722 (L 491561602 2722) E) (L 556311178 68874)) (N 558408330 49359 (N 556839562 11666 (L 556835466 37299) E) (L 558416522 11666))) (N 560538250 11666 (N 560505482 37299 (N 558932618 4438 (L 558678666 2687) E) (L 560509578 11666)) (N 560767626 4438 (L 560542346 2687) (L 561029770 11631)))) (N 573350537 142374 (N 573088388 37015 (N 573088386 256167 (N 561066634 167 (L 561062538 2112) E) (L 573088387 48300)) (N 573350530 142374 (N 573088394 389120 (L 573088393 256167) E) (L 573350532 11646))) (N 573612682 384516 (N 573612675 11518 (N 573612674 107426 (L 573350538 497196) E) (L 573612681 107426)) (N 573616777 22937 (L 573616770 22937) (L 573616778 197751))))))) (N 608739970 12177 (N 577544841 13106 (N 577020554 37015 (N 575447684 2687 (N 575185546 497196 (N 575185540 11646 (N 575185538 142374 (L 574931594 11518) E) (L 575185545 142374)) (N 575193738 197751 (N 575193737 22937 (L 575193730 22937) E) (L 575447682 58725))) (N 575455882 78048 (N 575455874 5360 (N 575447690 334059 (L 575447689 58725) E) (L 575455881 5360)) (N 575709833 13106 (L 575709826 13106) (L 575709834 77334)))) (N 577286794 197751 (N 577282691 11518 (N 577057418 2687 (N 577053322 11646 (L 577024650 11646) E) (L 577282690 107426)) (N 577286786 22937 (N 577282698 384516 (L 577282697 107426) E) (L 577286793 22937))) (N 577319554 5360 (N 577315465 22937 (N 577315458 22937 (L 577311370 11518) E) (L 577315466 197751)) (N 577319562 78048 (L 577319561 5360) (L 577544834 13106))))) (N 589865610 139923 (N 577839746 4213 (N 577806986 203889 (N 577806979 2105 (N 577806978 34424 (L 577544842 77334) E) (L 577806985 34424)) (N 577811082 62133 (N 577811081 4213 (L 577811074 4213) E) (L 577835658 2105))) (N 577843850 9937 (N 577843842 334 (N 577839754 62133 (L 577839753 4213) E) (L 577843849 334)) (N 589865604 4038 (L 589865602 51132) (L 589865609 51132)))) (N 594584202 21240 (N 594059906 11934 (N 590389898 70314 (N 590389897 11934 (L 590389890 11934) E) (L 593797770 4038)) (N 594584194 2137 (N 594059914 70314 (L 594059913 11934) E) (L 594584201 2137))) (N 606904962 12177 (N 606642825 39798 (N 606642819 4076 (L 606642818 39798) E) (L 606642826 111009)) (N 606904970 72132 (L 606904969 12177) (L 608477834 4076)))))) (N 626041474 1945 (N 623948418 3591 (N 623420042 304488 (N 609002122 26988 (N 609002114 2722 (N 608739978 72132 (L 608739977 12177) E) (L 609002121 2722)) (N 623420036 9643 (N 623420035 12952 (L 623420034 114233) E) (L 623420041 114233))) (N 623944322 28570 (N 623682185 38731 (N 623682180 1800 (L 623682178 38731) E) (L 623682186 221853)) (N 623944329 28570 (L 623944323 1793) (L 623944330 168673)))) (N 625525385 3591 (N 625517186 38731 (N 625255050 12952 (N 623948426 52263 (L 623948425 3591) E) (L 625263242 1793)) (N 625517194 221853 (N 625517193 38731 (L 625517188 1800) E) (L 625525378 3591))) (N 625779338 65790 (N 625779332 151 (N 625779330 6901 (L 625525386 52263) E) (L 625779337 6901)) (N 625787529 302 (L 625787522 302) (L 625787530 8731))))) (N 627651209 302 (N 627614346 168673 (N 627384970 1800 (N 627352202 9643 (N 626041482 19156 (L 626041481 1945) E) (L 627356298 1800)) (N 627614339 1793 (N 627614338 28570 (L 627389066 151) E) (L 627614345 28570))) (N 627647106 3591 (N 627618442 52263 (N 627618441 3591 (L 627618434 3591) E) (L 627643018 1793)) (N 627647114 52263 (L 627647113 3591) (L 627651202 302)))) (N 628142729 235 (N 628138626 3874 (N 627876489 1945 (N 627876482 1945 (L 627651210 8731) E) (L 627876490 19156)) (N 628138634 38736 (N 628138633 3874 (L 628138627 118) E) (L 628142722 235))) (N 628171402 6872 (N 628171394 235 (N 628167306 118 (L 628142730 6872) E) (L 628171401 235)) (N 628175497 4 (L 628175490 4) (L 628175498 348)))))))))
private def t4_13 : DistTree := N 7119498 234035 q4_13_0 q4_13_1
private def t4_14 : DistTree := (N 107209 313731 (N 1803 10779 (N 1154 463096 (N 643 464556 (N 18 204152 (N 10 2365320 (N 4 11200 (N 3 14528 (L 2 246388) E) (L 9 246388)) (N 12 158872 (L 11 204152) (L 17 14528))) (N 578 284624 (N 26 158872 (N 25 11200 (L 20 8608) E) (L 27 8608)) (N 580 12251 (L 579 15755) (L 642 5710936)))) (N 771 18541 (N 708 18573 (N 650 20167788 (N 649 5710936 (L 644 364340) E) (L 706 463096)) (N 714 4676608 (L 713 463096) (L 770 362168))) (N 1090 15755 (N 778 3706864 (L 777 362168) (L 779 281704)) (N 1098 464556 (L 1092 358) (L 1100 18541))))) (N 1618 18573 (N 1228 12963 (N 1218 22493 (N 1162 4676608 (N 1161 463096 (L 1156 18573) E) (L 1164 281704)) (N 1225 22493 (L 1220 469) (L 1226 341232))) (N 1602 12251 (N 1289 18692 (L 1282 18692) (L 1290 287372)) (N 1610 364340 (L 1603 358) (L 1611 18573)))) (N 1683 12963 (N 1674 3706864 (N 1667 18541 (N 1666 362168 (L 1619 469) E) (L 1673 362168)) (N 1681 18541 (L 1675 281704) (L 1682 281704))) (N 1794 14621 (N 1737 18692 (L 1730 18692) (L 1738 287372)) (N 1801 14621 (L 1795 397) (L 1802 222176)))))) (N 74377 5456432 (N 49731 9943 (N 41609 24906057 (N 41540 206346 (N 41538 3377656 (N 1810 10779 (L 1809 397) E) (L 41539 261390)) (N 41603 2761930 (L 41602 24906057) (L 41604 2210626))) (N 45700 316345 (N 45636 9975 (N 45634 259926 (L 41610 42662238) E) (L 45698 5456432)) (N 45706 20165556 (L 45705 5456432) (L 49730 204146)))) (N 70276 9956 (N 49858 313731 (N 49801 4335872 (N 49795 315233 (L 49794 4335872) E) (L 49802 16219548)) (N 49866 3365100 (L 49865 313731) (L 70274 261390))) (N 74306 259926 (N 70402 9943 (L 70282 2761930) (L 70410 315233)) (N 74370 5456432 (L 74308 9975) (L 74372 316345))))) (N 82570 1770476 (N 78473 759828 (N 78402 24046 (N 74505 313731 (N 74498 313731 (L 74378 20165556) E) (L 74506 3365100)) (N 78466 759828 (L 78404 482) (L 78468 27590))) (N 78602 452060 (N 78594 27577 (L 78474 4045572) (L 78601 27577)) (N 82562 325461 (L 82498 10094) (L 82569 325461)))) (N 103626 27590 (N 103114 316345 (N 103050 2210626 (N 103043 9956 (L 103042 206346) E) (L 103106 9975)) (N 103562 316345 (L 103554 9975) (L 103618 482))) (N 107139 315233 (N 107075 9943 (L 107074 204146) (L 107138 4335872)) (N 107146 16219548 (L 107145 4335872) (L 107202 313731))))))) (N 4768394 9970830 (N 2663043 5512693 (N 115337 499212 (N 107722 452060 (N 107657 313731 (N 107594 315233 (N 107586 9943 (L 107210 3365100) E) (L 107650 313731)) (N 107714 27577 (L 107658 3365100) (L 107721 27577))) (N 115266 15790 (N 111241 325461 (N 111234 325461 (L 111170 10094) E) (L 111242 1770476)) (N 115330 499212 (L 115267 410) (L 115331 23014)))) (N 115850 376220 (N 115778 410 (N 115401 23033 (N 115394 23033 (L 115338 2684628) E) (L 115402 376220)) (N 115842 23033 (L 115786 23014) (L 115849 23033))) (N 2662978 10011810 (N 115913 521 (L 115906 521) (L 115914 15594)) (N 2662980 855558 (L 2662979 1063956) (L 2663042 35793484))))) (N 3191426 2562514 (N 2925194 28674203 (N 2925124 116919 (N 2663050 31850496 (N 2663049 35793484 (L 2663044 4487901) E) (L 2925122 2092918)) (N 2925188 1310500 (L 2925186 16040499) (L 2925193 16040499))) (N 3187331 1300798 (N 3187267 116351 (L 3187266 1666822) (L 3187330 12916071)) (N 3187338 23341427 (L 3187337 12916071) (L 3191362 115598)))) (N 4760132 116919 (N 4498058 5512693 (N 4498050 1063956 (N 3191434 9970830 (L 3191433 2562514) E) (L 4498052 58836)) (N 4506250 1300798 (L 4506242 116351) (L 4760130 2092918))) (N 4760202 28674203 (N 4760196 1310500 (L 4760194 16040499) (L 4760201 16040499)) (N 4768386 2562514 (L 4768322 115598) (L 4768393 2562514)))))) (N 6886018 116351 (N 6595210 4487901 (N 5030537 496332 (N 5022345 4637600 (N 5022338 4637600 (N 5022276 14637 (L 5022274 419768) E) (L 5022340 249694)) (N 5030466 14624 (L 5022346 11899710) (L 5030530 496332))) (N 5284489 1375812 (N 5284418 121660 (L 5030538 2809918) (L 5284482 1375812)) (N 6595202 855558 (L 5284490 3650478) (L 6595203 58836)))) (N 6857346 12916071 (N 6632066 14637 (N 6627970 116919 (N 6599306 1310500 (L 6599298 116919) E) (L 6627978 1310500)) (N 6857282 1666822 (L 6632074 249694) (L 6857283 116351))) (N 6861378 115598 (N 6857353 12916071 (L 6857347 1300798) (L 6857354 23341427)) (N 6861449 2562514 (L 6861442 2562514) (L 6861450 9970830))))) (N 7381635 208084 (N 6894218 2809918 (N 6890122 9970830 (N 6890114 2562514 (N 6890050 115598 (L 6886026 1300798) E) (L 6890121 2562514)) (N 6894210 496332 (L 6894146 14624) (L 6894217 496332))) (N 7119498 3650478 (N 7119490 1375812 (L 7119426 121660) (L 7119497 1375812)) (N 7381571 12245 (L 7381570 277968) (L 7381634 3098726)))) (N 7414338 12264 (N 7385737 414624 (N 7385666 12264 (N 7381642 8041950 (L 7381641 3098726) E) (L 7385730 414624)) (N 7410306 12245 (L 7385738 2347336) (L 7410314 208084))) (N 7418434 534 (N 7414409 414624 (L 7414402 414624) (L 7414410 2347336)) (N 7418505 32970 (L 7418498 32970) (L 7418506 288088))))))))
private def t4_15 : DistTree := (N 1225 755200 (N 649 187896708 (N 17 521040 (N 9 8743504 (N 3 521040 (L 2 8743504) E) (N 11 3988568 (L 10 49688792) E)) (N 579 1194032 (N 578 21075120 (L 18 3988568) E) (N 643 14328088 (L 642 187896708) E))) (N 1098 14328088 (N 713 14215840 (N 706 14215840 (L 650 425389020) E) (N 1090 1194032 (L 714 85696704) E)) (N 1162 85696704 (N 1161 14215840 (L 1154 14215840) E) (L 1218 755200)))) (N 45706 372836173 (N 41609 819200039 (N 41539 16872150 (N 41538 231095584 (L 1226 6121696) E) (N 41603 79850033 (L 41602 819200039) E)) (N 45698 156223050 (N 45634 16636578 (L 41610 969739866) E) (L 45705 156223050))) (N 74378 372836173 (N 74306 16636578 (N 70282 79850033 (L 70274 16872150) E) (N 74377 156223050 (L 74370 156223050) E)) (N 78473 21430672 (N 78466 21430672 (L 78402 1695472) E) (L 78474 67606564)))))
private def t4_16 : DistTree := (N 578 962089896 (N 9 255789908 (L 2 255789908) (L 10 1022171448)) (N 649 5353035992 (L 642 5353035992) (L 650 8936341708)))

private def p4_10_0 : DistTree := (N 11379530 9 (N 4760202 2187 (N 115850 76 (N 2890 3 (N 1674 408 (N 843 24 (N 34 3 (N 13 3 (N 11 16 (L 10 104) (L 12 7)) (N 18 16 (L 14 2) (L 26 7))) (N 778 408 (N 650 1280 (L 42 2) (L 714 748)) (N 842 220 (L 779 40) E))) (N 1164 40 (N 908 7 (N 906 140 (L 844 10) (L 907 16)) (N 1162 748 (L 909 3) E)) (N 1290 40 (N 1166 16 (L 1165 24) (L 1226 64)) (N 1418 16 (L 1354 20) E)))) (N 2202 10 (N 1866 9 (N 1682 40 (N 1677 10 (L 1675 40) (L 1678 7)) (N 1802 16 (L 1738 40) E)) (N 2188 10 (N 2186 220 (L 1930 7) (L 2187 24)) (N 2194 24 (L 2190 3) E))) (N 2700 7 (N 2442 3 (N 2314 9 (L 2250 20) (L 2378 4)) (N 2699 16 (L 2698 140) E)) (N 2722 3 (N 2706 16 (L 2701 3) (L 2714 7)) (N 2826 7 (L 2762 16) E))))) (N 82762 29 (N 58187 12 (N 54026 336 (N 49802 2144 (N 41610 1296 (L 2954 2) (L 45706 3408)) (N 53898 1344 (L 49866 944) (L 53962 632))) (N 58122 248 (N 57994 896 (L 54027 27) (L 58058 460)) (N 58186 132 (L 58123 20) E))) (N 74636 20 (N 74570 632 (N 74378 3408 (L 58188 5) (L 74506 944)) (N 74634 460 (L 74572 27) E)) (N 78666 80 (N 78474 1392 (L 74637 12) (L 78602 128)) (N 82570 594 (L 78730 64) E)))) (N 107405 5 (N 90954 12 (N 86922 8 (N 86666 322 (L 82826 20) (L 86794 21)) (N 90890 20 (L 90762 224) E)) (N 107339 27 (N 107210 944 (L 107146 2144) (L 107338 336)) (N 107403 20 (L 107402 248) E))) (N 111242 594 (N 107722 128 (N 107661 27 (L 107658 944) (L 107662 20)) (N 107914 20 (L 107850 21) E)) (N 115402 76 (N 111498 20 (L 111434 29) (L 115338 496)) (N 115594 16 (L 115530 20) E)))))) (N 173197 12 (N 144010 322 (N 140172 5 (N 124042 20 (N 119946 25 (N 119498 25 (L 119434 188) (L 119690 4)) (N 123594 20 (L 123530 128) (L 123722 5))) (N 140043 27 (N 139978 632 (L 139914 1344) (L 140042 336)) (N 140171 12 (L 140170 132) E))) (N 140938 336 (N 140490 80 (N 140428 27 (L 140426 632) (L 140430 12)) (N 140682 12 (L 140554 29) E)) (N 141002 29 (N 140942 5 (L 140939 27) (L 140946 27)) (N 141194 5 (L 141066 20) E)))) (N 156298 72 (N 148618 25 (N 148106 188 (N 144266 8 (L 144138 21) (L 145034 21)) (N 148362 4 (L 148170 25) E)) (N 152458 4 (N 152266 28 (L 152202 176) (L 152330 12)) (N 153226 12 (L 152714 28) E))) (N 172810 248 (N 157322 5 (N 156426 5 (L 156362 12) (L 156810 12)) (N 172746 460 (L 172682 896) E)) (N 172876 5 (N 172874 132 (L 172811 20) (L 172875 12)) (N 173196 20 (L 173194 460) E))))) (N 182410 5 (N 174226 12 (N 173714 20 (N 173706 248 (N 173322 20 (L 173258 64) (L 173386 8)) (N 173709 5 (L 173707 20) E)) (N 174218 132 (N 173834 16 (L 173770 20) (L 173898 4)) (N 174220 5 (L 174219 12) E))) (N 176970 12 (N 174410 4 (N 174282 8 (L 174234 5) (L 174346 4)) (N 176906 20 (L 176778 224) E)) (N 180938 20 (N 178314 12 (L 177802 20) (L 180874 128)) (N 181386 20 (L 181066 5) E)))) (N 3187338 1458 (N 189130 16 (N 185482 12 (N 185034 12 (L 184970 72) (L 185098 5)) (N 189066 88 (L 185994 5) E)) (N 190090 7 (N 189258 3 (L 189194 7) (L 189578 16)) (N 2925194 2187 (L 190602 3) E))) (N 3715722 1488 (N 3457674 1248 (N 3449482 972 (L 3191434 2808) (L 3453578 2016)) (N 3711626 648 (L 3457738 471) E)) (N 3723978 247 (N 3719882 371 (L 3719818 928) (L 3723914 576)) (N 3724043 9 (L 3724042 130) E))))))) (N 9036938 9 (N 7414410 1029 (N 6869642 1248 (N 5284490 1301 (N 5022346 3888 (N 4776586 1488 (N 4772490 2016 (L 4768394 2808) (L 4772618 471)) (N 4776778 247 (L 4776714 371) (L 4776780 9))) (N 5038730 816 (N 5034634 1059 (L 5030538 1554) (L 5034762 78)) (N 5038922 40 (L 5038858 64) E))) (N 5563146 6 (N 5546634 756 (N 5300874 251 (L 5296778 318) (L 5301066 10)) (N 5563018 123 (L 5554826 233) E)) (N 5821194 9 (N 5816970 177 (L 5808778 492) (L 5821066 117)) (N 6861450 2808 (L 6857354 1458) E)))) (N 6902666 6 (N 6890314 471 (N 6873930 130 (N 6873738 928 (L 6869706 471) (L 6873802 371)) (N 6890122 2808 (L 6873931 9) E)) (N 6894410 78 (N 6890381 9 (L 6890378 371) (L 6894218 1554)) (N 6902410 233 (L 6894474 64) E))) (N 7381642 1728 (N 7131786 318 (N 6906698 9 (L 6906506 177) (L 7119498 1301)) (N 7136074 10 (L 7135882 251) E)) (N 7398026 292 (N 7393930 379 (L 7385738 1029) (L 7393994 48)) (N 7398218 10 (L 7398090 38) E))))) (N 8971019 9 (N 7910026 189 (N 7660170 74 (N 7426698 20 (N 7414666 38 (L 7414602 48) (L 7418506 108)) (N 7643786 500 (L 7430794 19) (L 7647882 263))) (N 7680650 37 (N 7676554 263 (L 7660234 8) (L 7676810 8)) (N 7905930 320 (L 7692938 4) E))) (N 8954506 972 (N 7938890 9 (N 7918282 9 (L 7918218 66) (L 7938698 189)) (N 7950986 3 (L 7942794 32) E)) (N 8970890 576 (N 8962698 1248 (L 8958602 2016) (L 8962762 471)) (N 8971018 130 (L 8970954 247) E)))) (N 9020298 130 (N 8991626 40 (N 8987532 9 (N 8987402 471 (L 8987274 2016) (L 8987530 247)) (N 8991498 78 (L 8991370 1059) E)) (N 9003786 9 (N 8995722 10 (L 8995466 318) (L 9003658 117)) (N 9020106 471 (L 9020042 1248) E))) (N 9024394 10 (N 9020618 78 (N 9020554 471 (L 9020299 9) (L 9020558 9)) (N 9024138 318 (L 9020810 9) E)) (N 9028746 48 (N 9028298 48 (L 9028234 379) (L 9028490 10)) (N 9036490 9 (L 9036426 66) E)))))) (N 11084554 371 (N 9790090 7 (N 9515658 37 (N 9298570 3 (N 9233162 6 (N 9224842 233 (L 9216650 756) (L 9233034 123)) (N 9282442 6 (L 9282186 233) (L 9290378 20))) (N 9495242 8 (N 9482890 263 (L 9478794 500) (L 9495178 74)) (N 9511818 8 (L 9511562 263) E))) (N 9757386 14 (N 9749130 252 (N 9740938 768 (L 9527946 4) (L 9745034 464)) (N 9757322 104 (L 9749194 30) E)) (N 9773962 14 (N 9773706 464 (L 9757450 6) (L 9773834 30)) (N 9781898 17 (L 9777802 48) E)))) (N 10068618 70 (N 10007178 131 (N 9810570 5 (N 9806538 30 (L 9806474 228) (L 9806730 6)) (N 10003082 208 (L 9822858 3) E)) (N 10035978 9 (N 10011338 9 (L 10011274 70) (L 10035850 131)) (N 10044042 5 (L 10039946 20) E))) (N 11059850 928 (N 10076810 5 (N 10069130 9 (L 10068682 9) (L 10072714 5)) (N 11055754 1488 (L 11051658 648) E)) (N 11064074 130 (N 11063946 576 (L 11059914 371) (L 11064010 247)) (N 11084426 1488 (L 11064075 9) E))))) (N 11150026 247 (N 11117706 371 (N 11092810 10 (N 11088650 64 (N 11084620 9 (L 11084618 247) (L 11088522 816)) (N 11092618 251 (L 11088714 40) E)) (N 11117258 371 (N 11096842 6 (L 11096714 123) (L 11117194 928)) (N 11117387 9 (L 11117386 130) E))) (N 11125450 38 (N 11121290 251 (N 11117770 64 (L 11117709 9) (L 11117898 6)) (N 11125386 292 (L 11121482 10) E)) (N 11129546 8 (N 11125898 38 (L 11125578 10) (L 11129482 74)) (N 11149962 576 (L 11129994 8) E)))) (N 11155082 6 (N 11150986 130 (N 11150476 9 (N 11150091 9 (L 11150090 130) (L 11150474 247)) (N 11150602 10 (L 11150538 40) E)) (N 11151114 10 (N 11150994 9 (L 11150987 9) (L 11151050 10)) (N 11154186 6 (L 11154058 123) E))) (N 11162762 14 (N 11162250 104 (N 11158218 8 (L 11158154 74) (L 11158666 8)) (N 11162378 6 (L 11162314 14) E)) (N 11326090 117 (N 11313802 492 (L 11163274 6) (L 11321994 177)) (N 11379338 177 (L 11326218 9) E)))))))) (N 712290954 76 (N 506241674 307 (N 12199050 12 (N 11903626 70 (N 11621002 3 (N 11575946 320 (N 11412234 9 (N 11391626 4 (L 11387530 19) (L 11412106 117)) (N 11420298 4 (L 11413130 9) (L 11424394 7))) (N 11608714 189 (N 11588234 66 (L 11580042 189) (L 11588298 9)) (N 11612810 32 (L 11608906 9) E))) (N 11842186 131 (N 11678346 3 (N 11674314 9 (L 11674250 66) (L 11674762 9)) (N 11838090 208 (L 11686538 3) E)) (N 11870986 9 (N 11846346 9 (L 11846282 70) (L 11870858 131)) (N 11879050 5 (L 11874954 20) E)))) (N 12133194 12 (N 12108426 148 (N 11911818 5 (N 11904138 9 (L 11903690 9) (L 11907722 5)) (N 12104330 270 (L 12100234 384) E)) (N 12112650 5 (N 12112522 80 (L 12108490 20) (L 12112586 12)) (N 12133130 20 (L 12133002 270) E))) (N 12166282 20 (N 12165770 148 (N 12141194 10 (L 12137098 32) (L 12145290 4)) (N 12165962 5 (L 12165834 20) E)) (N 12198538 80 (N 12173962 8 (L 12169866 10) (L 12178058 2)) (N 12198666 5 (L 12198602 12) E))))) (N 439923338 872 (N 305713930 135 (N 238330506 324 (N 12210826 2 (N 12202634 4 (L 12199562 5) (L 12206730 2)) (N 238068362 486 (L 237806218 729) (L 238072458 872))) (N 305701514 729 (N 238338698 384 (L 238334602 624) (L 238338762 135)) (N 305713802 624 (L 305709706 872) E))) (N 356033162 240 (N 322491146 26 (N 322486922 588 (L 322478730 1620) (L 322491018 399)) (N 339268234 97 (L 339255946 440) E)) (N 372548234 204 (N 371761802 243 (L 356041354 65) (L 372286090 289)) (N 439919242 486 (L 372556426 63) E)))) (N 473485962 143 (N 441770634 65 (N 440984394 135 (N 439931594 135 (L 439931530 384) (L 440984202 872)) (N 441246538 26 (L 441246346 588) E)) (N 456708746 97 (N 442028682 63 (L 442016394 289) (L 456696458 440)) (N 473477770 393 (L 473473674 720) E))) (N 475583114 8 (N 474800778 54 (N 474538634 393 (L 473486026 16) (L 474538826 16)) (N 475570826 126 (L 475325066 6) E)) (N 491577994 12 (N 490254986 76 (L 490250890 160) (L 491315850 76)) (N 505979530 162 (L 492348042 24) E)))))) (N 640197258 108 (N 578331274 132 (N 575464202 26 (N 574136970 324 (N 508088970 68 (N 506770058 68 (L 506765962 132) (L 508076682 307)) (N 508351114 13 (L 508338826 198) (L 508863114 22))) (N 575201930 624 (N 574145162 384 (L 574141066 624) (L 574145226 135)) (N 575464074 399 (L 575202058 135) E))) (N 577319818 26 (N 577299082 384 (N 576234122 204 (L 575726218 97) (L 576242314 63)) (N 577315722 135 (L 577299146 135) E)) (N 577823434 16 (N 577561226 97 (L 577331850 63) (L 577823370 143)) (N 577856138 8 (L 577840010 16) E)))) (N 624468618 320 (N 594600586 6 (N 590914186 240 (N 578364042 68 (L 578335370 68) (L 578368138 13)) (N 594076298 65 (L 590922378 65) E)) (N 608756362 76 (N 607691402 160 (L 595108490 22) (L 607695498 76)) (N 609788554 24 (L 609018506 12) E))) (N 626057866 6 (N 625533578 178 (N 624476810 96 (L 624472714 178) (L 624476874 10)) (N 625795722 24 (L 625533706 10) E)) (N 627630794 10 (N 626573962 5 (L 626565770 56) (L 627630730 84)) (N 628667018 5 (L 628662922 32) E))))) (N 709665418 1620 (N 644915850 50 (N 642564746 13 (N 642294410 228 (N 640721546 140 (L 640459402 228) (L 640725642 71)) (N 642556554 138 (L 642302602 71) E)) (N 644424330 71 (N 644391562 140 (L 642818698 34) (L 644395658 71)) (N 644653706 34 (L 644428426 13) E))) (N 708096650 624 (N 707830410 486 (N 644948618 8 (L 644919946 8) (L 707568266 729)) (N 708092554 324 (L 707834506 872) E)) (N 709411466 872 (N 708100810 135 (L 708100746 384) (L 709403274 729)) (N 709415690 135 (L 709415562 624) E)))) (N 711537290 588 (N 710197898 65 (N 709927562 440 (N 709677706 399 (L 709673610 588) (L 709677834 26)) (N 710189706 240 (L 709939850 97) E)) (N 711512778 135 (N 711504522 872 (L 711500426 486) (L 711512714 384)) (N 711533386 135 (L 711533194 872) E))) (N 712037002 143 (N 711774858 97 (N 711545482 65 (L 711537482 26) (L 711762570 440)) (N 712028810 393 (L 712024714 720) E)) (N 712061578 54 (N 712057482 393 (L 712037066 16) (L 712057674 16)) (N 712286858 160 (L 712069770 6) E))))))) (N 778642250 9 (N 741646986 132 (N 714388106 178 (N 713663690 26 (N 713630474 135 (N 713601674 624 (N 712323722 12 (L 712319626 76) (L 713597578 324)) (N 713605834 135 (L 713605770 384) (L 713630346 624))) (N 713663114 384 (N 713634570 26 (L 713634442 399) (L 713638538 97)) (N 713663626 135 (L 713663178 135) E))) (N 713925258 65 (N 713671818 16 (N 713671306 143 (L 713667210 97) (L 713671370 16)) (N 713867914 65 (L 713859722 240) E)) (N 714154634 76 (N 714121866 160 (L 713933450 6) (L 714125962 76)) (N 714384010 320 (L 714158730 12) E)))) (N 728289930 63 (N 714449546 84 (N 714416906 10 (N 714392266 10 (L 714392202 96) (L 714416778 178)) (N 714424970 6 (L 714420874 24) E)) (N 724869770 204 (N 724083338 243 (L 714449610 10) (L 724607626 289)) (N 728277642 289 (L 724877962 63) E))) (N 730448522 8 (N 730374794 204 (N 728814218 8 (L 728801930 126) (L 729064074 24)) (N 730440330 63 (L 730382986 63) E)) (N 731226762 5 (N 731161226 56 (L 730899082 24) (L 731169418 5)) (N 741122698 307 (L 740860554 162) E))))) (N 762094218 34 (N 747971210 5 (N 747152010 132 (N 743219850 198 (N 742957706 307 (L 741651082 68) (L 742969994 68)) (N 743744138 22 (L 743232138 13) E)) (N 747414154 22 (N 747184778 68 (L 747156106 68) (L 747188874 13)) (N 747942538 5 (L 747938442 32) E))) (N 759997066 138 (N 758166154 71 (N 757899914 228 (L 757637770 108) (L 758162058 140)) (N 759743114 71 (L 759734922 228) E)) (N 761836170 71 (N 760259210 34 (L 760005258 13) (L 761832074 140)) (N 761868938 13 (L 761864842 71) E)))) (N 776524426 142 (N 774943370 212 (N 774414986 216 (N 762360458 8 (L 762356362 50) (L 762389130 8)) (N 774939274 384 (L 774677130 612) E)) (N 775209674 9 (N 775205514 142 (L 775201418 240) (L 775209610 76)) (N 776520330 212 (L 776512138 612) E))) (N 777298570 46 (N 776786570 20 (N 776774282 312 (L 776524554 9) (L 776782474 32)) (N 777048714 5 (L 777036426 94) E)) (N 778621578 76 (N 778609290 384 (L 777306762 3) (L 778613386 212)) (N 778642058 212 (L 778621642 9) E)))))) (N 49831781002 156 (N 781234826 4 (N 780714698 9 (N 779166346 19 (N 778883722 5 (N 778654346 3 (L 778646154 32) (L 778871434 94)) (N 779137674 19 (L 779133578 112) (L 779145866 5))) (N 780706442 240 (N 779399818 4 (L 779395722 28) (L 779428490 4)) (N 780714634 76 (L 780710538 142) E))) (N 780772490 9 (N 780747402 5 (N 780739338 9 (L 780739210 142) (L 780743306 20)) (N 780772042 9 (L 780771978 76) E)) (N 780976778 3 (N 780780170 5 (L 780776074 5) (L 780968586 46)) (N 781230730 28 (L 781034122 3) E)))) (N 49696776842 243 (N 49579336330 243 (N 781501066 3 (N 781492874 40 (L 781263498 4) (L 781496970 7)) (N 781558410 3 (L 781525642 7) E)) (N 49613152906 252 (N 49596375690 351 (L 49596113546 162) (L 49612890762 108)) (N 49613419146 76 (L 49613415050 156) E))) (N 49714348682 13 (N 49713554058 486 (N 49697563274 252 (L 49697301130 351) (L 49697571466 76)) (N 49714340490 150 (L 49714078346 220) E)) (N 49747632778 24 (N 49731117706 36 (L 49730331274 132) (L 49747108490 72)) (N 49831256714 351 (L 49830994570 162) E))))) (N 49967579786 13 (N 49866658442 8 (N 49847771786 132 (N 49833353866 220 (N 49833091722 351 (L 49831785098 76) (L 49833104010 76)) (N 49833878154 24 (L 49833366154 13) E)) (N 49865335434 54 (N 49864549002 216 (L 49848558218 36) (L 49864811146 146)) (N 49866646154 146 (L 49865339530 8) E))) (N 49965212298 108 (N 49881588362 28 (N 49867432586 2 (L 49866908298 18) (L 49881326218 48)) (N 49883685514 4 (L 49883423370 28) E)) (N 49967309450 252 (N 49965736586 156 (L 49965474442 252) (L 49965740682 76)) (N 49967571594 150 (L 49967317642 76) E)))) (N 49998766730 48 (N 49969930890 54 (N 49969439370 76 (N 49969406602 156 (L 49967833738 36) (L 49969410698 76)) (N 49969668746 36 (L 49969443466 13) E)) (N 49982513802 24 (N 49969963658 8 (L 49969934986 8) (L 49981989514 72)) (N 49986708106 2 (L 49986183818 24) E))) (N 50016072330 5 (N 50015543946 96 (N 50000863882 28 (L 49999028874 28) (L 50001126026 4)) (N 50016068234 36 (L 50015806090 66) E)) (N 50018165386 2 (N 50017649290 5 (L 50017641098 66) (L 50017903242 8)) (N 50019742346 5 (L 50019738250 32) E)))))))))
private def p4_10_1 : DistTree := (N 45725299338 9 (N 36829700746 639 (N 714449546 12 (N 575185546 972 (N 440967818 1296 (N 321430154 1728 (N 221029002 972 (N 9810570 12 (N 9806986 30 (L 9806474 24) E) (N 204251786 1296 (L 9814666 12) E)) (N 305177226 1296 (N 221295242 1104 (L 221291146 648) E) (N 305447562 1104 (L 305439370 972) E))) (N 354984586 405 (N 322224778 720 (N 322216586 2133 (L 321954442 2943) E) (N 338993802 549 (L 338207370 648) E)) (N 439657098 648 (N 439132810 1296 (L 355508874 417) E) (L 439661194 1104)))) (N 474534538 486 (N 456434314 549 (N 441242250 720 (N 441229962 2943 (L 440980106 1104) E) (N 455647882 648 (L 441754250 417) E)) (N 473211530 948 (N 472687242 2094 (L 472425098 864) E) (N 474522250 2094 (L 473215626 486) E))) (N 491299466 456 (N 475308682 160 (N 474796682 63 (L 474784394 954) E) (N 489464458 456 (L 489202314 270) E)) (N 573612682 648 (N 573350538 972 (L 491561610 260) E) (L 573616778 1104))))) (N 623682186 1080 (N 577839754 486 (N 577286794 1104 (N 575455882 720 (N 575447690 2133 (L 575193738 1104) E) (N 577282698 648 (L 575709834 549) E)) (N 577544842 549 (N 577319562 720 (L 577315466 1104) E) (N 577811082 486 (L 577806986 948) E))) (N 606642826 270 (N 590389898 417 (N 589865610 405 (L 577843850 63) E) (N 594584202 160 (L 594059914 417) E)) (N 609002122 260 (N 608739978 456 (L 606904970 456) E) (L 623420042 432)))) (N 627647114 330 (N 625787530 45 (N 625517194 1080 (N 623948426 330 (L 623944330 676) E) (N 625779338 486 (L 625525386 330) E)) (N 627618442 330 (N 627614346 676 (L 626041482 146) E) (L 627630730 12))) (N 628138634 174 (N 627663498 5 (N 627651210 45 (L 627647370 10) E) (N 627892874 6 (L 627876490 146) E)) (N 628171402 27 (N 628155018 6 (L 628142730 27) E) (L 628695690 5)))))) (N 29229359754 142 (N 22752567946 171 (N 19565691530 264 (N 15253414538 243 (N 714457738 6 (N 714453642 6 (L 714450058 10) E) (N 15236637322 324 (L 14162895498 405) E)) (N 19548643978 405 (N 15253680778 264 (L 15253676682 162) E) (N 19565683338 243 (L 19565421194 324) E))) (N 20639425162 639 (N 20622385802 1100 (N 20621861514 768 (L 20605084298 1024) E) (N 20639163018 885 (L 20638638730 576) E)) (N 21712380554 180 (N 21695603338 219 (L 20639433354 200) E) (L 21713166986 142)))) (N 28223001226 264 (N 28138316426 405 (N 23826309770 108 (N 22786646666 102 (L 22786122378 108) E) (N 23843611274 87 (L 23843086986 81) E)) (N 28155622026 264 (N 28155617930 162 (L 28155093642 324) E) (N 28222988938 324 (L 28222726794 405) E))) (N 28273320586 102 (N 28239766154 885 (N 28239504010 1100 (L 28238717578 1024) E) (N 28272272010 171 (L 28239778442 200) E)) (N 29211796106 219 (N 28289835658 87 (L 28289049226 108) E) (L 29228573322 180))))) (N 31443165834 171 (N 30386201226 1408 (N 30303101578 284 (N 30285800074 792 (N 30285537930 384 (L 30251983498 768) E) (N 30302577290 634 (L 30302315146 288) E)) (N 30370210442 792 (N 30369424010 768 (L 30303105674 136) E) (N 30370484874 136 (L 30370472586 634) E))) (N 30436532874 158 (N 30387262090 21 (N 30387249802 355 (L 30386987658 427) E) (N 30420804234 44 (L 30419755658 218) E)) (N 31376056970 72 (N 31325725322 171 (L 30437319306 43) E) (L 31376319114 113)))) (N 32534471306 67 (N 32433021578 54 (N 31460991626 73 (N 31459943050 325 (L 31444214410 113) E) (N 32399467146 108 (L 31510274698 27) E)) (N 32517694090 93 (N 32516907658 108 (L 32433283722 93) E) (L 32533684874 231))) (N 36812399242 405 (N 36745028234 243 (N 36711473802 405 (L 32567239306 26) E) (N 36745294474 264 (L 36745290378 162) E)) (N 36828652170 768 (N 36812931722 264 (L 36812923530 243) E) (L 36829176458 1100))))))) (N 41107366538 97 (N 39932437130 288 (N 36982022794 21 (N 36948468362 200 (N 36946354826 405 (N 36846477962 142 (N 36845429386 219 (L 36829708938 200) E) (N 36879508106 87 (L 36878983818 81) E)) (N 36948189834 405 (N 36947145354 264 (L 36947141258 162) E) (N 36948451978 1100 (L 36948206218 264) E))) (N 36980695690 284 (N 36963918474 142 (N 36962869898 219 (L 36949238410 87) E) (N 36979909258 792 (L 36979647114 384) E)) (N 36981760650 136 (N 36981744266 792 (L 36980699786 136) E) (L 36982006410 427)))) (N 38054437514 44 (N 37784953482 171 (N 37013463690 93 (N 37013201546 54 (L 36982792842 43) E) (N 37015560842 67 (L 37015298698 93) E)) (N 38019834506 171 (N 37819032202 102 (L 37818507914 108) E) (N 38053388938 218 (L 38020883082 102) E))) (N 38960407178 113 (N 38892249738 72 (N 38841918090 171 (L 38086943370 26) E) (N 38959358602 171 (L 38892511882 113) E)) (N 39026467466 27 (N 38977184394 73 (L 38976135818 325) E) (L 39915659914 432))))) (N 40169431690 93 (N 40050926218 181 (N 40033100426 432 (N 39966253706 328 (N 39965991562 144 (L 39932699274 572) E) (N 39966519946 93 (L 39966515850 204) E)) (N 40034157194 93 (N 40034149002 328 (L 40033624714 572) E) (N 40050401930 320 (L 40049877642 792) E))) (N 40167318154 288 (N 40067703434 44 (N 40066654858 205 (L 40050934410 15) E) (N 40100733578 29 (L 40100209290 80) E)) (N 40168370826 93 (N 40168366730 204 (L 40167580298 572) E) (L 40169415306 572)))) (N 40202986122 9 (N 40200872586 352 (N 40170463882 29 (N 40169693834 15 (L 40169677450 320) E) (N 40185143946 44 (L 40184095370 205) E)) (N 40201925258 9 (N 40201921162 65 (L 40201134730 213) E) (L 40202969738 213))) (N 40236786314 5 (N 40234427018 52 (N 40204018314 3 (L 40203231882 24) E) (N 40236524170 31 (L 40234689162 31) E)) (N 41006441098 97 (N 41006178954 54 (L 40989401738 81) E) (L 41106842250 81)))))) (N 45572465290 44 (N 45419381386 200 (N 41276973706 7 (N 41243157130 97 (N 41140396682 38 (N 41124143754 69 (L 41123619466 171) E) (N 41241322122 97 (L 41241059978 54) E)) (N 41274614410 76 (N 41257837194 38 (L 41243419274 69) E) (N 41276711562 47 (L 41274876554 47) E))) (N 45402595978 243 (N 45318447754 162 (N 45318185610 243 (L 45301408394 324) E) (N 45402333834 324 (L 45318451850 264) E)) (N 45419111050 885 (N 45418586762 576 (L 45402604170 264) E) (L 45419373194 639)))) (N 45538910858 102 (N 45536813706 162 (N 45452141194 108 (N 45436150410 142 (L 45435363978 180) E) (N 45536289418 324 (L 45452665482 102) E)) (N 45538136714 264 (N 45538124426 324 (L 45536817802 264) E) (N 45538398858 200 (L 45538386570 885) E))) (N 45570372234 136 (N 45569581706 288 (N 45553590922 142 (L 45552804490 180) E) (N 45570368138 284 (L 45569843850 634) E)) (N 45571941002 355 (N 45571691146 136 (L 45571678858 634) E) (L 45571953290 21))))) (N 45687546506 102 (N 45672866442 142 (N 45670769290 162 (N 45588456074 113 (N 45586621066 113 (L 45586358922 72) E) (N 45670507146 243 (L 45588718218 73) E)) (N 45672350346 264 (N 45672342154 243 (L 45670773386 264) E) (N 45672612490 200 (L 45672604298 639) E))) (N 45674963594 284 (N 45674472074 264 (N 45674443402 264 (L 45674439306 162) E) (N 45674701450 142 (L 45674476170 200) E)) (N 45675000458 21 (N 45674996362 136 (L 45674967690 136) E) (L 45687022218 108)))) (N 45722673802 328 (N 45706158730 73 (N 45703799434 72 (N 45691740810 44 (L 45691216522 102) E) (N 45705896586 113 (L 45704061578 113) E)) (N 45721100938 204 (N 45720838794 328 (L 45720576650 144) E) (L 45721105034 93))) (N 45724775050 93 (N 45722944138 15 (N 45722935946 181 (L 45722681994 93) E) (N 45724770954 204 (L 45723198090 44) E)) (N 45725033098 44 (N 45724807818 15 (L 45724803722 93) E) (L 45725295242 65)))))))) (N 2641709539978 50 (N 2013436355210 96 (N 48759349898 97 (N 47550079626 93 (N 46748181130 87 (N 46610555530 87 (N 46391665290 81 (N 46374888074 108 (L 45725328010 9) E) (N 46609769098 108 (L 46392189578 87) E)) (N 46660100746 27 (N 46644109962 43 (L 46643323530 158) E) (N 46744511114 87 (L 46743986826 81) E))) (N 46799037066 3 (N 46794318474 80 (N 46777541258 27 (L 46748705418 43) E) (N 46798512778 29 (L 46794842762 29) E)) (N 47465669258 93 (N 47465407114 54 (L 47431852682 108) E) (L 47549293194 108)))) (N 47870419594 5 (N 47819825802 93 (N 47599624842 26 (N 47566856842 67 (L 47566070410 231) E) (N 47817990794 93 (L 47817728650 54) E)) (N 47868060298 52 (N 47834505866 26 (L 47820087946 67) E) (N 47870157450 31 (L 47868322442 31) E))) (N 48639812234 171 (N 48522633866 97 (N 48522371722 54 (L 48505594506 81) E) (N 48623559306 97 (L 48623035018 81) E)) (N 48757252746 54 (N 48656589450 38 (L 48640336522 69) E) (L 48757514890 97))))) (N 1807345033866 256 (N 1252204257930 81 (N 48793166474 7 (N 48790807178 76 (N 48774029962 38 (L 48759612042 69) E) (N 48792904330 47 (L 48791069322 47) E)) (N 50020000394 2 (N 50019771018 5 (L 50019738250 4) E) (N 976235569802 81 (L 50020262538 2) E))) (N 1458345386634 36 (N 1320923210378 192 (N 1320906433162 256 (L 1319832691338 320) E) (N 1389642687114 48 (L 1320923734666 257) E)) (N 1806272078474 81 (N 1801959809674 81 (L 1525991121546 27) E) (L 1807328256650 320)))) (N 1943711031946 186 (N 1939364946570 192 (N 1810549482122 27 (N 1809492517514 36 (L 1807345820298 257) E) (N 1938291204746 240 (L 1870679024266 48) E)) (N 1943693468298 240 (N 1939398763146 186 (L 1939398501002 96) E) (L 1943710245514 192))) (N 1946931470986 52 (N 1944783987338 416 (N 1944767210122 512 (L 1944716878474 400) E) (N 1946864362122 72 (L 1944784773770 117) E)) (N 2008084423306 36 (N 1947988435594 46 (L 1947938103946 48) E) (L 2012429722250 36)))))) (N 2562151981706 180 (N 2366764786314 186 (N 2357101372042 257 (N 2082206163594 67 (N 2075730158218 27 (N 2016657580682 9 (L 2013503464074 78) E) (N 2082155831946 64 (L 2081132421770 27) E)) (N 2356027630218 81 (N 2351698846346 81 (L 2084303315594 9) E) (N 2357100847754 192 (L 2357067293322 320) E))) (N 2364701975178 257 (N 2364617302666 81 (N 2360288518794 27 (L 2358174589578 48) E) (N 2364700926602 320 (L 2364685197962 81) E)) (N 2366714192522 240 (N 2365690782346 48 (L 2364751258250 27) E) (L 2366764524170 96)))) (N 2435484000906 52 (N 2368861676170 27 (N 2366848410250 512 (N 2366832681610 186 (L 2366831633034 240) E) (N 2366898741898 46 (L 2366849458826 117) E)) (N 2420418060938 36 (N 2368995893898 67 (L 2368979116682 27) E) (N 2435416892042 72 (L 2433336517258 36) E))) (N 2497693917834 9 (N 2493466059402 36 (N 2489120760458 36 (L 2437564375690 9) E) (N 2494539801226 78 (L 2494472692362 96) E)) (N 2557857014410 72 (N 2557840237194 108 (L 2555692753546 180) E) (L 2557857276554 135))))) (N 2572922954378 104 (N 2570775470730 72 (N 2563259802250 88 (N 2563192169098 240 (N 2562186060426 135 (L 2562185536138 108) E) (N 2563259277962 234 (L 2563225723530 398) E)) (N 2566413394570 27 (N 2564333019786 52 (L 2564265910922 69) E) (N 2570725139082 180 (L 2566446949002 33) E))) (N 2570909688458 33 (N 2570843628170 135 (N 2570842579594 180 (L 2570775732874 135) E) (N 2570860405386 88 (L 2570859356810 398) E)) (N 2572855845514 120 (N 2571849212554 52 (L 2571782103690 69) E) (L 2572872622730 284)))) (N 2624412230282 27 (N 2573057172106 14 (N 2572991111818 59 (N 2572990063242 284 (L 2572923216522 59) E) (N 2573007889034 8 (L 2573006840458 136) E)) (N 2575137546890 35 (N 2575020106378 35 (L 2575003329162 18) E) (L 2575154324106 22))) (N 2639562056330 27 (N 2631945200266 69 (N 2631911645834 48 (L 2630871458442 27) E) (N 2639444615818 27 (L 2632985387658 12) E)) (N 2641575322250 24 (N 2640501580426 12 (L 2639578833546 69) E) (L 2641592099466 50))))))) (N 3112981537418 69 (N 2926150460042 72 (N 2917543748234 36 (N 2914457526922 257 (N 2906840408714 257 (N 2905766666890 81 (N 2900380918410 81 (L 2641726317194 30) E) (N 2906839884426 192 (L 2906823107210 256) E)) (N 2914356339338 81 (N 2908970590858 36 (L 2907913626250 48) E) (N 2914456740490 256 (L 2914440749706 81) E))) (N 2916587446922 192 (N 2916470006410 192 (N 2915429819018 48 (L 2914490294922 36) E) (N 2916503822986 186 (L 2916503560842 96) E)) (N 2916605010570 117 (N 2916604224138 416 (L 2916588233354 186) E) (L 2916637778570 52)))) (N 2923197670026 96 (N 2923047199370 257 (N 2922929496714 81 (N 2917677965962 78 (L 2917661188746 36) E) (N 2923046675082 192 (L 2923030422154 81) E)) (N 2923166212746 81 (N 2923164377738 81 (L 2923063452298 48) E) (N 2923180892810 48 (L 2923166474890 257) E))) (N 2924271411850 52 (N 2923200029322 117 (N 2923199767178 186 (L 2923197932170 186) E) (N 2924237857418 36 (L 2924002976394 36) E)) (N 2925194158730 78 (N 2925177381514 36 (L 2925059941002 36) E) (L 2926133682826 108))))) (N 2991917146762 46 (N 2926418895498 104 (N 2926284677770 52 (N 2926251647626 135 (N 2926251123338 108 (L 2926150722186 135) E) (N 2926268424842 88 (L 2926267900554 234) E)) (N 2926387438218 135 (N 2926385603210 135 (L 2926385341066 72) E) (N 2926402118282 52 (L 2926387700362 88) E))) (N 2985172705930 48 (N 2926421254794 8 (N 2926420992650 59 (L 2926419157642 59) E) (N 2983075553930 27 (L 2969100133002 27) E)) (N 2991648711306 27 (N 2986246447754 9 (L 2985223037578 46) E) (L 2991883592330 27)))) (N 3060351410826 27 (N 3037802832522 27 (N 2994869936778 33 (N 2994836382346 27 (L 2993762640522 9) E) (N 2995138372234 14 (L 2995104817802 33) E)) (N 3044278837898 67 (N 3044228506250 64 (L 3043205096074 27) E) (L 3046375989898 9))) (N 3063690076810 35 (N 3061408375434 9 (N 3060485628554 67 (L 3060468851338 27) E) (N 3063572636298 35 (L 3063555859082 18) E)) (N 3111907795594 27 (N 3105448567434 27 (L 3063706854026 22) E) (L 3112947982986 48)))))) (N 3192421655178 33 (N 3183814943370 27 (N 3175258563210 54 (N 3122611659402 24 (N 3120598393482 27 (N 3120480952970 27 (L 3114021724810 12) E) (N 3121537917578 12 (L 3120615170698 69) E)) (N 3122762654346 30 (N 3122745877130 50 (L 3122628436618 50) E) (N 3175241785994 81 (L 3174168044170 108) E))) (N 3181701014154 261 (N 3180644049546 81 (N 3180627272330 108 (L 3175258825354 105) E) (N 3181667459722 144 (L 3180644573834 105) E)) (N 3182741201546 45 (N 3181718315658 74 (L 3181717791370 189) E) (L 3182791533194 42)))) (N 3190307725962 42 (N 3189318656650 105 (N 3189233984138 54 (N 3189200429706 108 (L 3183848497802 30) E) (N 3189317870218 108 (L 3189234246282 105) E)) (N 3189368201866 30 (N 3189335433866 74 (L 3189334647434 261) E) (L 3190257394314 45))) (N 3191466140298 50 (N 3191381467786 84 (N 3191347913354 186 (L 3191331136138 72) E) (N 3191465353866 186 (L 3191381729930 50) E)) (N 3191515685514 12 (N 3191482917514 7 (L 3191482131082 98) E) (L 3192404877962 18))))) (N 3199149318794 12 (N 3198042284682 105 (N 3197907804810 81 (N 3197790364298 81 (N 3192555872906 20 (L 3192539095690 33) E) (N 3197807403658 105 (L 3197807141514 54) E)) (N 3197925106314 74 (N 3197924582026 189 (L 3197908329098 105) E) (N 3198042022538 54 (L 3197941359242 42) E))) (N 3198077674122 50 (N 3198058799754 42 (N 3198044381834 74 (L 3198044119690 105) E) (N 3198075839114 50 (L 3198075576970 84) E)) (N 3198880883338 30 (N 3198847328906 27 (L 3198077936266 7) E) (L 3199115764362 30)))) (N 3201145807498 50 (N 3201011589770 96 (N 3200055288458 33 (N 3199937847946 33 (L 3199921070730 18) E) (N 3200994812554 36 (L 3200072065674 20) E)) (N 3201129030282 96 (N 3201028629130 34 (L 3201028366986 60) E) (L 3201129554570 34))) (N 3201265607306 5 (N 3201263248010 60 (N 3201162584714 12 (L 3201146331786 5) E) (N 3201265345162 34 (L 3201263510154 34) E)) (N 3201297064586 3 (N 3201296802442 18 (L 3201280025226 12) E) (L 3201298899594 3)))))))))
private def p4_11_0 : DistTree := (N 176906 411 (N 78730 1220 (N 2206 3 (N 1294 9 (N 650 37824 (N 27 10 (N 18 448 (N 12 244 (N 11 448 (L 10 4056) E) (N 14 120 (L 13 156) E)) (N 22 7 (N 21 7 (L 20 10) E) (L 26 244))) (N 38 2 (N 34 156 (N 30 3 (L 29 3) E) (N 36 3 (L 35 7) E)) (N 44 3 (N 43 7 (L 42 120) E) (L 45 2)))) (N 1162 14612 (N 844 308 (N 779 776 (N 778 9260 (L 714 14612) E) (N 843 576 (L 842 6396) E)) (N 908 264 (N 907 488 (L 906 4868) E) (L 909 172))) (N 1228 20 (N 1166 488 (N 1165 576 (L 1164 776) E) (L 1226 1144)) (N 1290 816 (N 1230 16 (L 1229 16) E) (L 1293 9))))) (N 1806 4 (N 1682 776 (N 1421 7 (N 1358 7 (N 1356 10 (L 1354 584) E) (N 1420 10 (L 1418 488) E)) (N 1677 308 (N 1675 776 (L 1674 9260) E) (L 1678 264))) (N 1741 9 (N 1686 10 (N 1685 10 (L 1683 20) E) (L 1738 816)) (N 1803 12 (N 1802 408 (L 1742 9) E) (L 1805 4)))) (N 2187 576 (N 1930 268 (N 1867 10 (N 1866 324 (L 1810 12) E) (N 1874 10 (L 1870 3) E)) (N 1938 10 (N 1933 3 (L 1931 10) E) (L 2186 6396))) (N 2196 9 (N 2194 576 (N 2190 172 (L 2188 308) E) (L 2195 16)) (N 2203 9 (N 2202 308 (L 2198 7) E) (L 2204 4)))))) (N 2827 10 (N 2699 488 (N 2380 3 (N 2315 10 (N 2254 7 (N 2252 10 (L 2250 584) E) (N 2314 324 (L 2266 10) E)) (N 2378 208 (N 2322 10 (L 2318 3) E) (L 2379 7))) (N 2443 7 (N 2394 3 (N 2386 7 (L 2382 2) E) (L 2442 172)) (N 2458 3 (N 2450 7 (L 2444 3) E) (L 2698 4868)))) (N 2722 172 (N 2709 7 (N 2706 488 (N 2701 172 (L 2700 264) E) (N 2708 9 (L 2707 16) E)) (N 2716 4 (N 2715 9 (L 2714 264) E) (L 2717 3))) (N 2764 10 (N 2725 2 (N 2724 3 (L 2723 7) E) (L 2762 488)) (N 2786 7 (N 2778 10 (L 2765 7) E) (L 2826 268))))) (N 53962 10376 (N 2956 3 (N 2892 3 (N 2850 3 (N 2834 10 (L 2829 3) E) (N 2891 7 (L 2890 172) E)) (N 2954 136 (N 2906 3 (L 2898 7) E) (L 2955 7))) (N 41610 62694 (N 2970 3 (N 2962 7 (L 2957 2) E) (L 2978 2)) (N 49866 13616 (N 49802 43728 (L 45706 63648) E) (L 53898 31392)))) (N 74506 13616 (N 58123 413 (N 57994 23712 (N 54027 467 (L 54026 6472) E) (N 58122 5308 (L 58058 8436) E)) (N 58188 164 (N 58187 308 (L 58186 3684) E) (L 74378 63648))) (N 74637 308 (N 74634 8436 (N 74572 467 (L 74570 10376) E) (L 74636 413)) (N 78666 1396 (N 78602 1796 (L 78474 18816) E) (L 78668 20))))))) (N 144138 148 (N 115850 1192 (N 107658 13616 (N 90762 4160 (N 82829 4 (N 82570 7446 (N 78733 16 (L 78732 20) E) (N 82826 451 (L 82762 501) E)) (N 86922 316 (N 86794 469 (L 86666 5230) E) (L 86924 5))) (N 107338 6472 (N 90956 5 (N 90954 308 (L 90890 411) E) (N 107210 13616 (L 107146 43728) E)) (N 107403 413 (N 107402 5308 (L 107339 467) E) (L 107405 164)))) (N 111434 501 (N 107850 469 (N 107722 1796 (N 107662 413 (L 107661 467) E) (N 107726 20 (L 107725 20) E)) (N 107917 5 (N 107914 411 (L 107854 5) E) (L 111242 7446))) (N 115530 500 (N 115338 8416 (N 111501 4 (L 111498 451) E) (L 115402 1192)) (N 115595 12 (N 115594 436 (L 115531 12) E) (L 115597 4))))) (N 124234 5 (N 119950 5 (N 119434 3446 (N 115914 24 (N 115854 12 (L 115853 12) E) (N 116106 12 (L 116042 12) E)) (N 119691 5 (N 119690 180 (L 119498 493) E) (L 119946 493))) (N 123722 168 (N 123530 2688 (N 120202 5 (L 120010 20) E) (L 123594 419)) (N 124045 5 (N 124042 419 (L 123723 5) E) (L 124106 20)))) (N 140682 308 (N 140171 308 (N 140042 5512 (N 139978 9668 (L 139914 28440) E) (N 140170 3684 (L 140043 437) E)) (N 140494 16 (N 140430 308 (L 140172 164) E) (L 140558 4))) (N 141070 4 (N 140950 5 (N 140942 164 (L 140684 5) E) (L 141006 4)) (N 141202 5 (N 141195 5 (L 141194 168) E) (L 144010 1734)))))) (N 173260 20 (N 156427 5 (N 152458 224 (N 148170 158 (N 145038 5 (N 144268 5 (L 144266 316) E) (N 148106 1110 (L 145290 5) E)) (N 148622 5 (N 148363 5 (L 148362 180) E) (L 148874 5))) (N 153230 3 (N 152718 7 (N 152460 3 (L 152459 7) E) (L 152970 7)) (N 156362 308 (N 156298 1880 (L 153482 3) E) (L 156426 164)))) (N 172746 8436 (N 157323 5 (N 156874 16 (N 156812 5 (L 156810 308) E) (N 157322 164 (L 156938 4) E)) (N 157450 4 (N 157386 4 (L 157330 5) E) (L 172682 23712))) (N 172876 164 (N 172874 3684 (N 172811 413 (L 172810 5308) E) (L 172875 308)) (N 173197 308 (N 173196 413 (L 173194 8436) E) (L 173258 1220))))) (N 174218 3684 (N 173717 5 (N 173706 5308 (N 173325 4 (N 173322 451 (L 173261 16) E) (N 173388 5 (L 173386 316) E)) (N 173714 413 (N 173709 164 (L 173707 413) E) (L 173715 20))) (N 173837 4 (N 173834 436 (N 173773 4 (L 173770 451) E) (L 173835 12)) (N 173899 5 (N 173898 180 (L 173842 12) E) (L 173906 5)))) (N 174298 5 (N 174234 164 (N 174226 308 (N 174220 164 (L 174219 308) E) (N 174228 4 (L 174227 16) E)) (N 174282 316 (N 174236 4 (L 174235 4) E) (L 174284 5))) (N 174411 7 (N 174354 5 (N 174347 5 (L 174346 180) E) (L 174410 224)) (N 174426 3 (N 174418 7 (L 174412 3) E) (L 176778 4160)))))))) (N 11125450 628 (N 5563146 165 (N 189259 7 (N 182418 5 (N 178506 7 (N 177994 5 (N 177802 411 (N 176972 5 (L 176970 308) E) (N 177930 12 (L 177805 5) E)) (N 178330 5 (N 178316 5 (L 178314 308) E) (L 178442 5))) (N 181389 5 (N 181066 168 (N 180938 419 (L 180874 2688) E) (N 181386 419 (L 181067 5) E)) (N 182410 168 (N 181578 5 (L 181450 20) E) (L 182411 5)))) (N 185994 164 (N 185099 5 (N 184970 1880 (N 182602 3 (L 182474 5) E) (N 185098 164 (L 185034 308) E)) (N 185546 16 (N 185484 5 (L 185482 308) E) (L 185610 4))) (N 189066 2840 (N 186058 4 (N 186002 5 (L 185995 5) E) (L 186122 4)) (N 189195 10 (N 189194 288 (L 189130 528) E) (L 189258 188))))) (N 190730 3 (N 190098 10 (N 189706 9 (N 189580 10 (N 189578 528 (L 189260 3) E) (N 189642 16 (L 189581 7) E)) (N 190091 10 (N 190090 288 (L 189770 7) E) (L 190093 3))) (N 190603 7 (N 190282 3 (N 190218 4 (L 190154 9) E) (L 190602 188)) (N 190618 3 (N 190610 7 (L 190604 3) E) (L 190666 7)))) (N 4776714 5089 (N 3723914 12492 (N 3715722 25425 (N 3711626 26973 (L 190794 2) E) (N 3719882 5089 (L 3719818 17382) E)) (N 3724043 164 (N 3724042 2413 (L 3723978 3889) E) (L 4776586 25425))) (N 5038922 736 (N 5038730 10545 (N 4776780 164 (L 4776778 3889) E) (L 5038858 942)) (N 5301066 180 (N 5300874 2889 (L 5038924 10) E) (L 5563018 1969)))))) (N 8970890 11016 (N 7398219 6 (N 6894474 942 (N 6873802 5089 (N 5821066 1911 (N 5816970 2501 (L 5808778 8628) E) (N 6873738 17382 (L 5821194 163) E)) (N 6890378 5089 (N 6873931 164 (L 6873930 2413) E) (L 6890381 164))) (N 7135882 2889 (N 6906506 2501 (N 6902666 165 (L 6894477 10) E) (L 6906698 163)) (N 7398090 628 (N 7398026 4720 (L 7136074 180) E) (L 7398218 264)))) (N 7692938 88 (N 7430986 6 (N 7418762 24 (N 7414669 6 (L 7414666 628) E) (N 7430794 312 (L 7426954 6) E)) (N 7676810 177 (N 7660234 177 (L 7660170 1319) E) (L 7680906 10))) (N 7938698 2586 (N 7918218 1227 (N 7910026 2586 (L 7905930 6063) E) (L 7918282 167)) (N 7942986 10 (N 7942794 475 (L 7938890 167) E) (L 7950986 84))))) (N 11084620 164 (N 11055754 25425 (N 10003082 4440 (N 8971019 149 (N 8971018 1933 (L 8970954 3535) E) (N 8995466 63 (L 8987402 378) E)) (N 10011338 158 (N 10011274 1110 (L 10007178 1985) E) (L 11051658 26973))) (N 11064074 2413 (N 11063946 12492 (N 11059914 5089 (L 11059850 17382) E) (L 11064010 3889)) (N 11084554 5089 (N 11084426 25425 (L 11064075 164) E) (L 11084618 3889)))) (N 11117386 2413 (N 11092810 180 (N 11088714 736 (N 11088650 942 (L 11088522 10545) E) (N 11092618 2889 (L 11088716 10) E)) (N 11117194 17382 (N 11096842 165 (L 11096714 1969) E) (L 11117258 5089))) (N 11117773 10 (N 11117709 164 (N 11117706 5089 (L 11117387 164) E) (L 11117770 942)) (N 11121482 180 (N 11121290 2889 (L 11117898 165) E) (L 11125386 4720))))))) (N 12174154 4 (N 11874954 368 (N 11387722 6 (N 11149962 11016 (N 11126090 6 (N 11125898 628 (N 11125579 6 (L 11125578 264) E) (N 11125962 24 (L 11125901 6) E)) (N 11129994 177 (N 11129546 177 (L 11129482 1319) E) (L 11130058 10))) (N 11326090 1911 (N 11150091 149 (N 11150090 1933 (L 11150026 3535) E) (N 11321994 2501 (L 11313802 8628) E)) (N 11379530 163 (N 11379338 2501 (L 11326218 163) E) (L 11387530 312)))) (N 11613002 10 (N 11588234 1227 (N 11412234 148 (N 11412106 1734 (L 11391626 88) E) (N 11580042 2586 (L 11575946 6063) E)) (N 11608906 167 (N 11608714 2586 (L 11588298 167) E) (L 11612810 475))) (N 11842186 1985 (N 11674314 158 (N 11674250 1110 (L 11621002 84) E) (L 11838090 4440)) (N 11870858 1985 (N 11846346 164 (L 11846282 1233) E) (L 11870986 164))))) (N 12133194 328 (N 12100234 9504 (N 11904202 10 (N 11903626 1233 (N 11879050 90 (L 11875082 10) E) (N 11904138 164 (L 11903690 164) E)) (N 11911882 6 (N 11911818 132 (L 11907722 90) E) (L 11912330 6))) (N 12112586 328 (N 12108490 440 (N 12108426 3010 (L 12104330 4754) E) (L 12112522 2104)) (N 12133002 4754 (N 12112651 5 (L 12112650 176) E) (L 12133130 440)))) (N 12165962 176 (N 12141386 4 (N 12137226 20 (N 12137098 648 (L 12133196 5) E) (N 12141194 238 (L 12137290 16) E)) (N 12165770 3010 (N 12145418 5 (L 12145290 168) E) (L 12165834 440))) (N 12166474 5 (N 12166285 5 (N 12166282 440 (L 12165963 5) E) (L 12166346 20)) (N 12173962 232 (N 12170058 4 (L 12169866 238) E) (L 12174026 12)))))) (N 776512138 9929 (N 12206730 96 (N 12199114 16 (N 12198602 328 (N 12178122 5 (N 12178058 96 (L 12174474 12) E) (N 12198538 2104 (L 12178570 5) E)) (N 12199050 328 (N 12198667 5 (L 12198666 176) E) (L 12199052 5))) (N 12199626 4 (N 12199563 5 (N 12199562 176 (L 12199178 4) E) (L 12199570 5)) (N 12202762 5 (N 12202634 168 (L 12199690 4) E) (L 12203658 5)))) (N 713630474 126 (N 12211338 7 (N 12210826 120 (N 12207242 5 (L 12206794 5) E) (N 12210954 3 (L 12210890 7) E)) (N 576242314 63 (N 575202058 126 (L 12211850 3) E) (L 594584202 624))) (N 774943370 2819 (N 774677130 9929 (N 774414986 8262 (L 747184778 63) E) (L 774939274 6819)) (N 775209610 1350 (N 775205514 2162 (L 775201418 4932) E) (L 775209674 173))))) (N 778871434 1063 (N 777306762 87 (N 776786570 387 (N 776524554 173 (N 776524426 2162 (L 776520330 2819) E) (N 776782474 495 (L 776774282 3894) E)) (N 777048714 94 (N 777036426 1063 (L 776786698 10) E) (L 777298570 730))) (N 778642058 2819 (N 778621578 1350 (N 778613386 2819 (L 778609290 6819) E) (L 778621642 173)) (N 778646346 10 (N 778646154 495 (L 778642250 173) E) (L 778654346 87)))) (N 779399818 93 (N 779166346 329 (N 779137674 329 (N 779133578 1744 (L 778883722 94) E) (N 779145930 6 (L 779145866 139) E)) (N 779178634 3 (N 779170442 12 (L 779166538 6) E) (L 779395722 490))) (N 780714634 1110 (N 780706442 4440 (N 779432586 5 (L 779428490 93) E) (L 780710538 1985)) (N 45691740810 208 (N 38054437514 208 (L 780714698 158) E) (L 49967317642 63)))))))))
private def p4_11_1 : DistTree := (N 473486026 244 (N 9482890 777 (N 7119498 16584 (N 153226 388 (N 141074 12 (N 140554 501 (N 140426 10376 (N 140042 960 (N 139978 708 (L 139914 2952) E) (L 140043 30)) (N 140490 1396 (L 140428 467) (L 140492 20))) (N 140947 20 (N 140939 467 (L 140938 6472) (L 140946 467)) (N 141066 500 (L 141002 501) (L 141067 12)))) (N 152202 4528 (N 148106 2336 (N 145034 469 (N 144138 321 (L 144010 3496) E) (L 145162 12)) (N 148618 493 (L 148170 335) (L 148682 20))) (N 152714 712 (N 152330 388 (L 152266 712) (L 152331 10)) (N 152778 16 (L 152716 10) (L 152842 9))))) (N 5022346 53784 (N 3449482 35721 (N 2663050 20736 (N 153290 9 (N 153234 10 (L 153227 10) E) (L 153354 4)) (N 3187338 48357 (L 2925194 66663) (L 3191434 40662))) (N 4760202 66663 (N 3457674 21510 (L 3453578 31617) (L 3457738 5985)) (N 4772490 31617 (L 4768394 40662) (L 4772618 5985)))) (N 6861450 40662 (N 5296778 3363 (N 5034762 1042 (N 5034634 12561 (L 5030538 16062) E) (L 5284490 16584)) (N 5554826 3001 (L 5546634 11476) (L 6857354 48357))) (N 6890314 5985 (N 6869706 5985 (L 6869642 21510) (L 6890122 40662)) (N 6894410 1042 (L 6894218 16062) (L 6902410 3001)))))) (N 9003786 163 (N 8962698 21510 (N 7418698 24 (N 7393994 700 (N 7385738 11430 (N 7381642 27540 (L 7131786 3363) E) (L 7393930 5626)) (N 7414602 700 (L 7414410 11430) (L 7418506 1260))) (N 7676554 3216 (N 7643786 8199 (L 7426698 348) (L 7647882 3216)) (N 8954506 35721 (L 7680650 539) (L 8958602 31617)))) (N 8987532 164 (N 8971019 15 (N 8970954 354 (N 8970890 1476 (L 8962762 5985) E) (L 8971018 480)) (N 8987402 5607 (L 8987274 31617) (L 8987530 3889))) (N 8991628 10 (N 8991498 1010 (L 8991370 11805) (L 8991626 736)) (N 8995722 180 (L 8995466 3156) (L 9003658 1911))))) (N 9028750 6 (N 9020810 163 (N 9020554 5607 (N 9020298 2413 (N 9020106 5607 (L 9020042 19674) E) (L 9020299 164)) (N 9020618 1010 (L 9020558 164) (L 9020622 10))) (N 9028298 680 (N 9024394 180 (L 9024138 3156) (L 9028234 5290)) (N 9028491 6 (L 9028490 264) (L 9028746 680)))) (N 9233034 1969 (N 9036938 167 (N 9036426 1227 (N 9029002 6 (L 9028810 24) E) (L 9036490 167)) (N 9216650 2818 (L 9037002 10) (L 9224842 745))) (N 9290378 116 (N 9282186 745 (L 9233162 165) (L 9282442 165)) (N 9298570 84 (L 9290634 6) (L 9478794 1971))))))) (N 11162314 376 (N 10068618 1233 (N 9790218 5 (N 9757386 376 (N 9515658 175 (N 9511562 777 (N 9495242 177 (L 9495178 1319) E) (L 9511818 177)) (N 9527946 88 (L 9515914 10) (L 9757322 2566))) (N 9773964 5 (N 9757451 5 (L 9757450 204) (L 9773962 376)) (N 9782154 4 (L 9778058 16) (L 9790090 188)))) (N 9823370 5 (N 9810826 4 (N 9806990 5 (N 9806731 5 (L 9806730 204) E) (L 9807242 5)) (N 9822858 104 (L 9814922 4) (L 9822922 5))) (N 10035978 164 (N 10011338 6 (L 10011274 123) (L 10035850 1985)) (N 10040074 10 (L 10039946 368) (L 10044042 90))))) (N 11150986 2413 (N 11150026 354 (N 10076810 132 (N 10069194 10 (N 10069130 164 (L 10068682 164) E) (L 10072714 90)) (N 10077322 6 (L 10076874 6) (L 11149962 1476))) (N 11150476 164 (N 11150091 15 (L 11150090 480) (L 11150474 3889)) (N 11150540 10 (L 11150538 736) (L 11150602 180)))) (N 11154186 165 (N 11151114 264 (N 11150995 10 (N 11150994 164 (L 11150987 164) E) (L 11151050 180)) (N 11151122 6 (L 11151115 6) (L 11154058 1969))) (N 11158218 177 (N 11155210 6 (L 11155082 165) (L 11158154 1319)) (N 11158730 10 (L 11158666 177) (L 11162250 2566)))))) (N 238338698 6222 (N 11424394 188 (N 11163282 5 (N 11162826 16 (N 11162762 376 (N 11162379 5 (L 11162378 204) E) (L 11162764 5)) (N 11163274 204 (L 11162890 4) (L 11163275 5))) (N 11412234 15 (N 11163402 4 (L 11163338 4) (L 11412106 177)) (N 11413258 6 (L 11413130 163) (L 11420298 88)))) (N 11686602 5 (N 11674762 167 (N 11674250 117 (N 11425418 5 (L 11424522 5) E) (L 11674314 9)) (N 11678346 84 (L 11674826 10) (L 11686538 104))) (N 238068362 14823 (N 237544074 6912 (L 11687050 5) (L 237806218 20493)) (N 238330506 10935 (L 238072458 11802) (L 238334602 9181))))) (N 372556426 808 (N 322491146 362 (N 305713930 1649 (N 305709706 11802 (N 305701514 20493 (L 238338762 1649) E) (L 305713802 9181)) (N 322486922 5880 (L 322478730 20976) (L 322491018 4611))) (N 356041354 828 (N 339268234 956 (L 339255946 5052) (L 356033162 3391)) (N 372286090 3993 (L 371761802 5535) (L 372548234 3107)))) (N 441770634 828 (N 440984202 11802 (N 439931530 6222 (N 439923338 11802 (L 439919242 14823) E) (L 439931594 1649)) (N 441246346 5880 (L 440984394 1649) (L 441246538 362))) (N 456708746 956 (N 442028682 808 (L 442016394 3993) (L 456696458 5052)) (N 473477770 4206 (L 473473674 10746) (L 473485962 2066)))))))) (N 729064074 295 (N 707830410 14823 (N 577299146 1523 (N 508076682 4125 (N 490254986 903 (N 475325066 121 (N 474800778 657 (N 474538826 244 (L 474538634 4206) E) (L 474800970 12)) (N 475583114 121 (L 475570826 1381) (L 490250890 2442))) (N 505979530 4077 (N 491577994 190 (L 491315850 903) (L 492348042 295)) (N 506765962 2175 (L 506241674 4125) (L 506770058 840)))) (N 575201930 9181 (N 574136970 10935 (N 508351114 183 (N 508338826 1983 (L 508088970 840) E) (L 508863114 281)) (N 574145162 6222 (L 574141066 9181) (L 574145226 1649))) (N 575726218 884 (N 575464074 4233 (L 575202058 1523) (L 575464202 346)) (N 576242314 745 (L 576234122 3107) (L 577299082 5610))))) (N 640725642 842 (N 577856138 116 (N 577823370 1898 (N 577331850 745 (N 577319818 346 (L 577315722 1523) E) (L 577561226 884)) (N 577840010 234 (L 577823434 234) (L 577844106 12))) (N 578368138 175 (N 578335370 777 (L 578331274 1971) (L 578364042 777)) (N 640459402 3258 (L 640197258 3078) (L 640721546 2211)))) (N 644428426 181 (N 642818698 324 (N 642556554 1560 (N 642302602 842 (L 642294410 3258) E) (L 642564746 181)) (N 644395658 842 (L 644391562 2211) (L 644424330 842))) (N 644948618 122 (N 644915850 700 (L 644653706 324) (L 644919946 122)) (N 707306122 6912 (L 644952714 6) (L 707568266 20493)))))) (N 712057674 244 (N 710197898 828 (N 709415690 1649 (N 708100810 1649 (N 708096650 9181 (N 708092554 10935 (L 707834506 11802) E) (L 708100746 6222)) (N 709411466 11802 (L 709403274 20493) (L 709415562 9181))) (N 709677834 362 (N 709673610 5880 (L 709665418 20976) (L 709677706 4611)) (N 709939850 956 (L 709927562 5052) (L 710189706 3391)))) (N 711545482 828 (N 711533194 11802 (N 711512714 6222 (N 711504522 11802 (L 711500426 14823) E) (L 711512778 1649)) (N 711537290 5880 (L 711533386 1649) (L 711537482 362))) (N 712028810 4206 (N 711774858 956 (L 711762570 5052) (L 712024714 10746)) (N 712037066 244 (L 712037002 2066) (L 712057482 4206))))) (N 713663114 5610 (N 713601674 9181 (N 712290954 903 (N 712069770 121 (N 712061770 12 (L 712061578 657) E) (L 712286858 2442)) (N 712323722 190 (L 712319626 903) (L 713597578 10935))) (N 713630474 1523 (N 713605834 1649 (L 713605770 6222) (L 713630346 9181)) (N 713634570 346 (L 713634442 4233) (L 713638538 884)))) (N 724083338 5535 (N 713671306 1898 (N 713663690 346 (N 713663626 1523 (L 713663178 1523) E) (L 713667210 884)) (N 713671818 234 (L 713671370 234) (L 713671882 12))) (N 728277642 3993 (N 724869770 3107 (L 724607626 3993) (L 724877962 808)) (N 728801930 1381 (L 728289930 808) (L 728814218 121))))))) (N 781533834 2 (N 762389130 122 (N 747188874 175 (N 742957706 4125 (N 740860554 4077 (N 730440330 745 (N 730382986 808 (L 730374794 3107) E) (L 730448522 116)) (N 741646986 2175 (L 741122698 4125) (L 741651082 840))) (N 743744138 281 (N 743219850 1983 (L 742969994 840) (L 743232138 183)) (N 747156106 840 (L 747152010 2175) (L 747184778 777)))) (N 760259210 324 (N 759734922 3258 (N 758162058 2211 (N 757899914 3258 (L 757637770 3078) E) (L 758166154 842)) (N 759997066 1560 (L 759743114 842) (L 760005258 181))) (N 761868938 181 (N 761836170 842 (L 761832074 2211) (L 761864842 842)) (N 762356362 700 (L 762094218 324) (L 762360458 122))))) (N 780780234 6 (N 780743434 10 (N 780714698 15 (N 780710538 177 (N 780706442 492 (L 762393226 6) E) (L 780714634 240)) (N 780739338 173 (L 780739210 2162) (L 780743306 387))) (N 780772490 173 (N 780771978 1350 (L 780747402 94) (L 780772042 173)) (N 780776074 94 (L 780772554 10) (L 780780170 139)))) (N 781267594 5 (N 781042314 3 (N 780976778 87 (N 780968586 730 (L 780780682 6) E) (L 781034122 87)) (N 781234826 93 (L 781230730 490) (L 781263498 93))) (N 781501130 5 (N 781496970 198 (L 781492874 956) (L 781501066 108)) (N 781525770 5 (L 781525642 198) (L 781529738 8)))))) (N 49833878154 303 (N 49697571466 905 (N 49596375690 4542 (N 781566602 2 (N 781558922 5 (N 781558474 5 (L 781558410 108) E) (L 781562506 2)) (N 49579336330 6183 (L 49562559114 1728) (L 49596113546 4482))) (N 49613419146 905 (N 49613152906 3547 (L 49612890762 3321) (L 49613415050 2415)) (N 49697301130 4542 (L 49696776842 6183) (L 49697563274 3547)))) (N 49830994570 4482 (N 49730331274 1442 (N 49714340490 1686 (N 49714078346 2143 (L 49713554058 6006) E) (L 49714348682 189)) (N 49747108490 974 (L 49731117706 348) (L 49747632778 303))) (N 49833091722 4542 (N 49831781002 2415 (L 49831256714 4542) (L 49831785098 905)) (N 49833353866 2143 (L 49833104010 905) (L 49833366154 189))))) (N 49965474442 3547 (N 49866908298 228 (N 49865335434 756 (N 49864549002 3078 (N 49848558218 348 (L 49847771786 1442) E) (L 49864811146 1527)) (N 49866646154 1527 (L 49865339530 127) (L 49866658442 127))) (N 49881588362 329 (N 49867432586 42 (L 49866920586 6) (L 49881326218 702)) (N 49883685514 66 (L 49883423370 329) (L 49965212298 3321)))) (N 49969410698 842 (N 49967571594 1560 (N 49967309450 3547 (N 49965740682 905 (L 49965736586 2415) E) (L 49967317642 842)) (N 49967833738 324 (L 49967579786 181) (L 49969406602 2211))) (N 49969930890 700 (N 49969443466 181 (L 49969439370 842) (L 49969668746 324)) (N 49969963658 122 (L 49969934986 122) (L 49969967754 6)))))))))
private def p4_11_2 : DistTree := (N 28155093642 7695 (N 590389898 5096 (N 439657098 18468 (N 9806474 4362 (N 9290378 232 (N 9024138 207 (N 9020042 1836 (N 8991498 32 (L 8991370 756) (L 8995466 144)) (N 9020554 378 (L 9020106 378) (L 9020618 32))) (N 9216650 8658 (N 9028298 20 (L 9028234 336) (L 9028746 20)) (N 9282186 2256 (L 9224842 2256) E))) (N 9749130 4362 (N 9515658 364 (N 9482890 2439 (L 9478794 6228) (L 9511562 2439)) (N 9745034 6904 (L 9740938 15480) E)) (N 9777802 824 (N 9773706 6904 (L 9749194 560) (L 9773834 560)) (N 9781898 294 (L 9777930 20) E)))) (N 304652938 16384 (N 187212426 16384 (N 9810570 294 (N 9806986 560 (L 9806538 560) (L 9807050 20)) (N 9814730 12 (L 9814666 296) (L 9815178 12))) (N 221029002 25596 (N 204251786 32400 (L 203989642 12288) (L 220766858 9216)) (N 221295242 14074 (L 221291146 18468) E))) (N 322224778 6765 (N 321430154 41472 (N 305439370 25596 (L 305177226 32400) (L 305447562 14074)) (N 322216586 25549 (L 321954442 32403) E)) (N 355508874 5096 (N 338993802 5935 (L 338207370 11282) (L 354984586 7761)) (N 439132810 32400 (L 438870666 12288) E))))) (N 575455882 6765 (N 474784394 8202 (N 456434314 5935 (N 441229962 32403 (N 440967818 32400 (L 439661194 14074) (L 440980106 14074)) (N 441754250 5096 (L 441242250 6765) (L 455647882 11282))) (N 473215626 4869 (N 472687242 24248 (L 472425098 23328) (L 473211530 13093)) (N 474534538 4869 (L 474522250 24248) E))) (N 573088394 9216 (N 489464458 5398 (N 475308682 1617 (L 474796682 720) (L 489202314 5769)) (N 491561610 2377 (L 491299466 5398) E)) (N 575185546 25596 (N 573612682 18468 (L 573350538 25596) (L 573616778 14074)) (N 575447690 25549 (L 575193738 14074) E)))) (N 577561226 72 (N 577299146 126 (N 575726218 72 (N 575464202 16 (L 575464074 378) (L 575709834 5935)) (N 577286794 14074 (L 577282698 18468) (L 577299082 612))) (N 577319818 16 (N 577315722 126 (L 577315466 14074) (L 577319562 6765)) (N 577544842 5935 (L 577331850 63) E))) (N 577843850 720 (N 577823434 10 (N 577811082 4869 (L 577806986 13093) (L 577823370 168)) (N 577840010 10 (L 577839754 4869) E)) (N 578364042 63 (N 578331274 204 (L 577856138 5) (L 578335370 63)) (N 589865610 7761 (L 578368138 8) E)))))) (N 714125962 903 (N 627630794 195 (N 609018506 190 (N 606642826 1125 (N 594076298 828 (N 590922378 828 (L 590914186 3391) (L 594059914 5096)) (N 594600586 121 (L 594584202 405) (L 595108490 281))) (N 608739978 1032 (N 607691402 2442 (L 606904970 1032) (L 607695498 903)) (N 609002122 577 (L 608756362 903) E))) (N 625533706 195 (N 624476810 1608 (N 624468618 6084 (L 609788554 295) (L 624472714 2558)) (N 625533578 2558 (L 624476874 195) E)) (N 626565770 840 (N 625795850 10 (L 625795722 431) (L 626057866 104)) (N 627630730 1608 (L 626573962 97) E)))) (N 713638538 72 (N 628187786 3 (N 627892874 104 (N 627651466 10 (L 627647370 195) (L 627663498 97)) (N 628155082 6 (L 628155018 155) (L 628171658 6))) (N 628699786 5 (N 628667018 99 (L 628662922 544) (L 628695690 99)) (N 713634570 16 (L 713634442 378) E))) (N 713671370 10 (N 713663690 16 (N 713663178 126 (L 713663114 612) (L 713663626 126)) (N 713671306 168 (L 713667210 72) E)) (N 713925258 828 (N 713859722 3391 (L 713671818 10) (L 713867914 828)) (N 714121866 2442 (L 713933450 121) E))))) (N 747938442 544 (N 714450122 10 (N 714416906 195 (N 714388106 2558 (N 714158730 190 (L 714154634 903) (L 714384010 6084)) (N 714392266 195 (L 714392202 1608) (L 714416778 2558))) (N 714449546 1608 (N 714421002 10 (L 714420874 431) (L 714424970 104)) (N 714450058 195 (L 714449610 195) E))) (N 730899082 295 (N 714458250 6 (N 714457738 155 (L 714453642 104) (L 714457802 6)) (N 730448522 5 (L 730440330 63) E)) (N 731234954 3 (N 731169418 97 (L 731161226 840) (L 731226762 97)) (N 747414154 281 (L 747188874 8) E)))) (N 19565691530 3199 (N 15253152394 2304 (N 15219597962 4096 (N 747971210 99 (L 747942538 99) (L 747975306 5)) (N 15236637322 7695 (L 15236375178 3072) E)) (N 19564896906 4096 (N 15253676682 4374 (L 15253414538 6075) (L 15253680778 3199)) (N 19565683338 6075 (L 19565421194 7695) E))) (N 22786122378 1896 (N 20639433354 1835 (N 20639163018 9233 (L 20638638730 12544) (L 20639425162 7287)) (N 21713166986 1406 (L 21712380554 2839) E)) (N 23843086986 1641 (N 23792755338 1024 (L 22786646666 1172) (L 23826309770 2081)) (N 28154831498 3072 (L 23843611274 1079) E))))))) (N 45569581706 7056 (N 36982792842 434 (N 32399467146 2129 (N 30303105674 1326 (N 28289049226 2081 (N 28223001226 3199 (N 28155622026 3199 (L 28155617930 4374) (L 28222988938 7695)) (N 28239778442 1835 (L 28239766154 9233) (L 28273320586 1172))) (N 30302315146 7056 (N 29228573322 2839 (L 28289835658 1079) (L 29229359754 1406)) (N 30303101578 3735 (L 30302577290 6936) E))) (N 30437319306 434 (N 30387262090 249 (N 30370484874 1326 (L 30370472586 6936) (L 30387249802 2971)) (N 30436532874 1752 (L 30420804234 440) E)) (N 31460991626 654 (N 31376319114 1254 (L 31376056970 1413) (L 31444214410 1254)) (N 32382689930 768 (L 31510274698 317) E)))) (N 36829708938 1835 (N 36744766090 2304 (N 32517694090 1119 (N 32433283722 1119 (L 32433021578 1206) (L 32516907658 2129)) (N 32534471306 620 (L 32533684874 2395) (L 32567239306 307))) (N 36812923530 6075 (N 36745290378 4374 (L 36745028234 6075) (L 36745294474 3199)) (N 36829700746 7287 (L 36812931722 3199) E))) (N 36948468362 1835 (N 36947141258 4374 (N 36878983818 1641 (L 36846477962 1406) (L 36879508106 1079)) (N 36948206218 3199 (L 36947145354 3199) E)) (N 36980699786 1326 (N 36963918474 1406 (L 36949238410 1079) (L 36980695690 3735)) (N 36982022794 249 (L 36981760650 1326) E))))) (N 45301408394 7695 (N 41123619466 1911 (N 38086943370 307 (N 37015560842 620 (N 37013463690 1119 (L 37013201546 1206) (L 37015298698 1119)) (N 37819032202 1172 (L 37818507914 1896) (L 38020883082 1172))) (N 41006441098 1134 (N 40989401738 1713 (L 40972624522 576) (L 41006178954 1233)) (N 41107366538 1134 (L 41106842250 1713) E))) (N 41257837194 371 (N 41241322122 1134 (N 41140396682 371 (L 41124143754 621) (L 41241059978 1233)) (N 41243419274 621 (L 41243157130 1134) E)) (N 41276973706 83 (N 41274876554 449 (L 41274614410 981) (L 41276711562 449)) (N 45301146250 3072 (L 45284369034 4096) E)))) (N 45436150410 1406 (N 45402595978 6075 (N 45318451850 3199 (N 45318185610 6075 (L 45317923466 2304) (L 45318447754 4374)) (N 45402333834 7695 (L 45401809546 4096) E)) (N 45419373194 7287 (N 45418586762 12544 (L 45402604170 3199) (L 45419111050 9233)) (N 45435363978 2839 (L 45419381386 1835) E))) (N 45538124426 7695 (N 45536289418 7695 (N 45452665482 1172 (L 45452141194 1896) (L 45536027274 3072)) (N 45536817802 3199 (L 45536813706 4374) E)) (N 45538910858 1172 (N 45538386570 9233 (L 45538136714 3199) (L 45538398858 1835)) (N 45553590922 1406 (L 45552804490 2839) E)))))) (N 47819825802 1119 (N 45674996362 1326 (N 45670769290 4374 (N 45572465290 440 (N 45571678858 6936 (N 45570368138 3735 (L 45569843850 6936) (L 45570372234 1326)) (N 45571941002 2971 (L 45571691146 1326) (L 45571953290 249))) (N 45588718218 654 (N 45586621066 1254 (L 45586358922 1413) (L 45588456074 1254)) (N 45670507146 6075 (L 45670245002 2304) E))) (N 45674439306 4374 (N 45672604298 7287 (N 45672342154 6075 (L 45670773386 3199) (L 45672350346 3199)) (N 45672866442 1406 (L 45672612490 1835) E)) (N 45674701450 1406 (N 45674472074 3199 (L 45674443402 3199) (L 45674476170 1835)) (N 45674967690 1326 (L 45674963594 3735) E)))) (N 46744511114 1079 (N 46392189578 1079 (N 45691216522 1172 (N 45687022218 1896 (L 45675000458 249) (L 45687546506 1172)) (N 46374888074 2081 (L 46341333642 1024) (L 46391665290 1641))) (N 46644109962 434 (N 46610555530 1079 (L 46609769098 2081) (L 46643323530 1752)) (N 46743986826 1641 (L 46660100746 317) E))) (N 47549293194 2129 (N 47431852682 2129 (N 46748705418 434 (L 46748181130 1079) (L 47415075466 768)) (N 47465669258 1119 (L 47465407114 1206) E)) (N 47599624842 307 (N 47566070410 2395 (L 47550079626 1119) (L 47566856842 620)) (N 47817990794 1119 (L 47817728650 1206) E))))) (N 49969930890 56 (N 48759612042 621 (N 48623559306 1134 (N 48505594506 1713 (N 47834505866 307 (L 47820087946 620) (L 48488817290 576)) (N 48522633866 1134 (L 48522371722 1233) (L 48623035018 1713))) (N 48757252746 1233 (N 48640336522 621 (L 48639812234 1911) (L 48656589450 371)) (N 48759349898 1134 (L 48757514890 1134) E))) (N 49967579786 8 (N 48792904330 449 (N 48790807178 981 (L 48774029962 371) (L 48791069322 449)) (N 49967571594 126 (L 48793166474 83) E)) (N 49969439370 63 (N 49969406602 204 (L 49967833738 24) (L 49969410698 63)) (N 49969668746 24 (L 49969443466 8) E)))) (N 50016072330 102 (N 49998766730 702 (N 49982513802 303 (N 49969963658 5 (L 49969934986 5) (L 49981989514 974)) (N 49986708106 42 (L 49986183818 303) E)) (N 50015543946 1752 (N 50000863882 329 (L 49999028874 329) (L 50001126026 66)) (N 50016068234 590 (L 50015806090 934) E))) (N 50019742346 102 (N 50017911434 5 (N 50017649290 102 (L 50017641098 934) (L 50017903242 150)) (N 50019738250 590 (L 50018165386 36) E)) (N 50020262538 54 (N 50019775114 5 (L 50019771018 102) (L 50020000394 36)) (N 50020295306 3 (L 50020266634 3) E))))))))
private def p4_11_3 : DistTree := (N 38841918090 2918 (N 28222726794 9234 (N 628171402 401 (N 625525386 3858 (N 623420042 13608 (N 606904970 4366 (N 606642826 4644 (L 594584202 588) E) (N 609002122 1800 (L 608739978 4366) E)) (N 623948426 3858 (N 623944330 10242 (L 623682186 14931) E) (L 625517194 14931))) (N 627647114 3858 (N 626041482 1425 (N 625787530 602 (L 625779338 5328) E) (N 627618442 3858 (L 627614346 10242) E)) (N 628138634 2388 (N 627876490 1425 (L 627651210 602) E) (L 628142730 401)))) (N 20621861514 15488 (N 19531342474 6400 (N 14145856138 5120 (N 13072114314 6400 (L 628175498 12) E) (N 14162895498 9234 (L 14162633354 3840) E)) (N 20571529866 8000 (N 19548643978 9234 (L 19548119690 5120) E) (L 20605084298 19472))) (N 22752567946 2814 (N 21695603338 3350 (N 21645271690 2240 (L 20622385802 10844) E) (L 22719013514 1536)) (N 28138316426 9234 (N 28138054282 3840 (L 28104499850 6400) E) (L 28221940362 6400))))) (N 36711473802 9234 (N 30370210442 8176 (N 30235206282 4800 (N 28272272010 2814 (N 28239504010 10844 (L 28238717578 19472) E) (N 29211796106 3350 (L 29161464458 2240) E)) (N 30285800074 8176 (N 30285537930 8712 (L 30251983498 15128) E) (L 30369424010 15128))) (N 31325725322 2918 (N 30419755658 2174 (N 30386987658 3379 (L 30386201226 13120) E) (L 31308948106 1152)) (N 36694434442 5120 (N 31459943050 3025 (L 31443165834 2918) E) (L 36711211658 3840)))) (N 36979647114 8712 (N 36946092682 3840 (N 36828652170 15488 (N 36812399242 9234 (L 36811874954 5120) E) (N 36845429386 3350 (L 36829176458 10844) E)) (N 36948451978 10844 (N 36948189834 9234 (L 36946354826 9234) E) (L 36962869898 3350))) (N 37784953482 2814 (N 36982006410 3379 (N 36981744266 8176 (L 36979909258 8176) E) (L 37751399050 1536)) (N 38054437514 232 (N 38053388938 2174 (L 38019834506 2814) E) (L 38825140874 1152)))))) (N 40201925258 139 (N 40050401930 2801 (N 39932699274 6480 (N 38977184394 654 (N 38959358602 2918 (N 38892511882 1254 (L 38892249738 1413) E) (N 38976135818 3025 (L 38960407178 1254) E)) (N 39915659914 9504 (N 39898882698 2880 (L 39026467466 317) E) (L 39932437130 6885))) (N 40033100426 9504 (N 39966515850 2934 (N 39966253706 4293 (L 39965991562 4131) E) (L 39966519946 1054)) (N 40034157194 1054 (N 40034149002 4293 (L 40033624714 6480) E) (L 40049877642 8568)))) (N 40169415306 6480 (N 40100733578 345 (N 40066654858 1994 (N 40050934410 208 (L 40050926218 1940) E) (N 40100209290 1084 (L 40067703434 400) E)) (N 40168366730 2934 (N 40167580298 6480 (L 40167318154 6885) E) (L 40168370826 1054))) (N 40184095370 1994 (N 40169693834 208 (N 40169677450 2801 (L 40169431690 1054) E) (L 40170463882 345)) (N 40201134730 1999 (N 40200872586 4392 (L 40185143946 400) E) (L 40201921162 870))))) (N 45722935946 1940 (N 45703799434 1413 (N 40234427018 762 (N 40203231882 270 (N 40202986122 139 (L 40202969738 1999) E) (N 40204018314 46 (L 40203248266 6) E)) (N 40236786314 70 (N 40236524170 357 (L 40234689162 357) E) (L 45691740810 232))) (N 45720838794 4293 (N 45706158730 654 (N 45705896586 1254 (L 45704061578 1254) E) (L 45720576650 4131)) (N 45722673802 4293 (N 45721105034 1054 (L 45721100938 2934) E) (L 45722681994 1054)))) (N 45725332106 6 (N 45724807818 208 (N 45724770954 2934 (N 45723198090 400 (L 45722944138 208) E) (N 45724803722 1054 (L 45724775050 1054) E)) (N 45725299338 139 (N 45725295242 870 (L 45725033098 400) E) (L 45725328010 139))) (N 46799037066 46 (N 46794842762 345 (N 46794318474 1084 (L 46777541258 317) E) (L 46798512778 345)) (N 47870157450 357 (N 47868322442 357 (L 47868060298 762) E) (L 47870419594 70)))))))
private def p4_12_0 : DistTree := (N 74498 7909 (N 1805 231 (N 1157 273 (N 649 120628 (N 21 264 (N 11 10036 (N 5 120 (N 3 244 (L 2 4504) (L 4 156)) (N 10 104872 (L 9 4504) E)) (N 17 244 (N 13 5356 (L 12 6972) E) (N 20 308 (L 18 10036) E))) (N 35 264 (N 29 172 (N 26 6972 (L 25 156) (L 27 308)) (N 34 5356 (L 33 120) E)) (N 643 10832 (N 642 120628 (L 36 172) E) (N 645 5860 (L 644 7564) E)))) (N 834 5844 (N 770 7556 (N 709 273 (N 706 10852 (L 650 922980) (L 708 317)) (N 714 259680 (L 713 10852) E)) (N 777 7556 (N 773 179 (L 771 318) E) (N 779 14848 (L 778 189304) E))) (N 844 8608 (N 841 5844 (N 836 179 (L 835 274) E) (N 843 12304 (L 842 146568) E)) (N 1101 274 (N 1100 318 (L 1098 10832) E) (N 1156 317 (L 1154 10852) E))))) (N 1618 317 (N 1285 3 (N 1221 4 (N 1165 12304 (N 1162 259680 (L 1161 10852) (L 1164 14848)) (N 1220 4 (L 1218 420) E)) (N 1228 512 (N 1226 19216 (L 1225 420) E) (N 1282 334 (L 1229 448) E))) (N 1353 278 (N 1293 354 (N 1290 15304 (L 1289 334) E) (N 1348 3 (L 1346 278) E)) (N 1610 7564 (N 1356 342 (L 1354 12368) E) (N 1613 179 (L 1611 317) E)))) (N 1685 342 (N 1674 189304 (N 1667 318 (N 1621 3 (L 1619 4) (L 1666 7556)) (N 1673 7556 (L 1669 179) E)) (N 1681 318 (N 1677 8608 (L 1675 14848) E) (N 1683 512 (L 1682 14848) E))) (N 1794 215 (N 1737 334 (N 1733 3 (L 1730 334) E) (N 1741 354 (L 1738 15304) E)) (N 1801 215 (N 1797 2 (L 1795 3) E) (N 1803 398 (L 1802 10480) E)))))) (N 2323 4 (N 2187 12304 (N 2123 273 (N 1866 8692 (N 1858 179 (N 1810 398 (L 1809 3) (L 1813 3)) (N 1865 179 (L 1859 3) E)) (N 1874 337 (N 1873 3 (L 1867 337) E) (N 2122 5860 (L 1875 4) E))) (N 2140 2 (N 2132 3 (N 2130 273 (L 2124 179) (L 2131 4)) (N 2139 3 (L 2138 179) E)) (N 2180 179 (N 2179 274 (L 2178 5844) E) (N 2186 146568 (L 2185 5844) E)))) (N 2250 12368 (N 2202 8608 (N 2195 448 (N 2193 274 (L 2188 8608) (L 2194 12304)) (N 2201 179 (L 2196 354) E)) (N 2242 278 (N 2204 231 (L 2203 354) E) (N 2249 278 (L 2244 3) E))) (N 2307 3 (N 2266 342 (N 2265 3 (L 2252 342) E) (N 2306 179 (L 2268 3) E)) (N 2315 337 (N 2314 8692 (L 2313 179) E) (N 2322 337 (L 2321 3) E))))) (N 49794 105768 (N 2395 3 (N 2380 195 (N 2377 143 (N 2371 3 (L 2370 143) (L 2372 2)) (N 2379 298 (L 2378 6736) E)) (N 2388 3 (N 2386 298 (L 2385 3) E) (N 2394 195 (L 2393 2) E))) (N 41610 848799 (N 41604 53540 (N 41603 72756 (L 41602 543954) E) (N 41609 543954 (L 41605 41804) E)) (N 45701 6605 (N 45700 7927 (L 45698 144992) E) (N 45706 679185 (L 45705 144992) E)))) (N 53961 6583 (N 53890 82272 (N 49858 7909 (N 49797 4632 (L 49795 7895) (L 49801 105768)) (N 49865 7909 (L 49861 173) E)) (N 53897 82272 (N 53892 4624 (L 53891 6565) E) (N 53956 173 (L 53954 6583) E))) (N 70474 6565 (N 54025 4616 (N 54019 174 (L 54018 4616) E) (N 70410 7895 (L 70282 72756) E)) (N 74372 7927 (N 74370 144992 (L 70476 174) E) (N 74377 144992 (L 74373 6605) E))))))) (N 136851 4 (N 107717 4 (N 103050 53540 (N 78658 460 (N 78468 524 (N 74564 173 (N 74505 7909 (L 74501 173) (L 74562 6583)) (N 78466 20432 (L 74569 6583) E)) (N 78594 524 (N 78473 20432 (L 78469 460) E) (N 78601 524 (L 78597 4) E))) (N 82761 190 (N 82565 190 (N 78665 460 (L 78660 4) (L 82562 8391)) (N 82754 190 (L 82569 8391) E)) (N 86665 6653 (N 86660 178 (L 86658 6653) E) (N 86793 178 (L 86786 178) E)))) (N 107202 7909 (N 103629 4 (N 103562 7927 (N 103242 4624 (L 103114 7927) (L 103243 173)) (N 103626 524 (L 103565 173) E)) (N 107139 7895 (N 107138 105768 (L 103754 178) E) (N 107145 105768 (L 107141 4632) E))) (N 107594 7895 (N 107330 4616 (N 107209 7909 (L 107205 173) E) (N 107337 4616 (L 107331 174) E)) (N 107653 173 (N 107650 7909 (L 107597 174) E) (N 107714 524 (L 107657 7909) E))))) (N 115913 4 (N 115394 407 (N 111426 190 (N 111234 8391 (N 107842 178 (L 107721 524) (L 107849 178)) (N 111241 8391 (L 111237 190) E)) (N 115331 408 (N 115330 11208 (L 111433 190) E) (N 115337 11208 (L 115333 238) E))) (N 115786 408 (N 115522 238 (N 115401 407 (L 115397 3) E) (N 115529 238 (L 115523 3) E)) (N 115845 3 (N 115842 407 (L 115789 3) E) (N 115906 4 (L 115849 407) E)))) (N 135818 41804 (N 119497 173 (N 119427 174 (N 116041 3 (L 116034 3) (L 119426 4700)) (N 119490 173 (L 119433 4700) E)) (N 119945 173 (N 119938 173 (L 119882 174) E) (N 120009 4 (L 120002 4) E))) (N 136394 460 (N 135947 173 (N 135946 4632 (L 135882 6605) E) (N 136332 173 (L 136330 6605) E)) (N 136842 4632 (N 136458 190 (L 136396 4) E) (N 136850 173 (L 136843 173) E)))))) (N 148099 174 (N 140874 4624 (N 140035 174 (N 139908 4624 (N 136978 3 (N 136970 238 (L 136906 190) (L 136971 3)) (N 139907 6565 (L 139906 82272) E)) (N 139972 173 (N 139970 6583 (L 139913 82272) E) (N 140034 4616 (L 139977 6583) E))) (N 140425 6583 (N 140364 174 (N 140362 6565 (L 140041 4616) E) (N 140420 173 (L 140418 6583) E)) (N 140489 460 (N 140484 4 (L 140482 460) E) (N 140553 190 (L 140546 190) E)))) (N 141073 3 (N 140945 174 (N 140930 4616 (N 140882 173 (L 140875 173) (L 140883 4)) (N 140937 4616 (L 140931 174) E)) (N 141058 238 (N 141001 190 (L 140994 190) E) (N 141065 238 (L 141059 3) E))) (N 144970 178 (N 144009 6653 (N 144004 178 (L 144002 6653) E) (N 144137 178 (L 144130 178) E)) (N 145154 3 (N 145033 178 (L 145026 178) E) (N 148098 4700 (L 145161 3) E))))) (N 152777 4 (N 152258 307 (N 148674 4 (N 148554 174 (N 148162 173 (L 148105 4700) (L 148169 173)) (N 148617 173 (L 148610 173) E)) (N 152195 308 (N 152194 7280 (L 148681 4) E) (N 152201 7280 (L 152196 202) E))) (N 152650 308 (N 152322 202 (N 152265 307 (L 152260 3) E) (N 152329 202 (L 152323 3) E)) (N 152708 3 (N 152706 307 (L 152652 3) E) (N 152770 4 (L 152713 307) E)))) (N 153353 2 (N 153219 3 (N 153163 3 (N 152841 3 (L 152834 3) (L 153162 202)) (N 153218 202 (L 153170 3) E)) (N 153282 3 (N 153233 3 (L 153225 202) E) (N 153346 2 (L 153289 3) E))) (N 3453578 35280 (N 2663049 282933 (N 2663043 89019 (L 2663042 349596) E) (N 2925193 226395 (L 2925186 267057) E)) (N 220766858 86016 (N 220766851 5880 (L 187212421 5880) E) (N 221029001 11760 (L 221028994 11760) E))))))))
private def p4_12_1 : DistTree := (N 7381635 5502 (N 3187337 324798 (N 140490 22668 (N 107661 8747 (N 78474 259200 (N 54026 123056 (N 49866 204480 (N 45706 448386 (L 41610 922671) (L 49802 851610)) (N 53962 168448 (L 53898 667230) E)) (N 74506 204480 (N 74378 1127571 (L 54027 8747) E) (N 74572 8747 (L 74570 168448) E))) (N 86794 8837 (N 82570 110522 (N 78666 22668 (L 78602 26724) (L 78668 552)) (N 86666 86518 (L 82762 9261) E)) (N 107338 123056 (N 107210 204480 (L 107146 851610) E) (N 107658 204480 (L 107339 8747) E)))) (N 115917 4 (N 115402 20856 (N 111242 110522 (N 107725 552 (L 107722 26724) (L 107850 8837)) (N 115338 149760 (L 111434 9261) E)) (N 115850 20856 (N 115531 427 (L 115530 12536) E) (N 115914 616 (L 115853 427) E))) (N 139914 667230 (N 119498 8873 (N 119434 64262 (L 116042 432) E) (N 120010 552 (L 119946 8873) E)) (N 140043 8747 (N 140042 123056 (L 139978 168448) E) (N 140428 8747 (L 140426 168448) E))))) (N 152778 488 (N 144138 8837 (N 141002 9261 (N 140939 8747 (N 140554 9261 (L 140492 552) (L 140938 123056)) (N 140947 552 (L 140946 8747) E)) (N 141074 427 (N 141067 427 (L 141066 12536) E) (N 144010 86518 (L 141075 4) E))) (N 152202 96352 (N 148170 8873 (N 145162 432 (L 145034 8837) (L 148106 64262)) (N 148682 552 (L 148618 8873) E)) (N 152331 371 (N 152330 10408 (L 152266 14736) E) (N 152716 371 (L 152714 14736) E)))) (N 2663044 111516 (N 153290 388 (N 153227 371 (N 152842 388 (L 152780 4) (L 153226 10408)) (N 153235 4 (L 153234 371) E)) (N 153362 3 (N 153355 3 (L 153354 254) E) (N 2663043 56724 (L 2663042 361341) E))) (N 2925189 31391 (N 2663050 1021952 (N 2663049 428004 (L 2663045 88368) E) (N 2925188 37885 (L 2925186 163200) E)) (N 3187330 324798 (N 2925194 1298235 (L 2925193 203862) E) (N 3187333 22975 (L 3187331 37523) E)))))) (N 5284485 1683 (N 4760194 430257 (N 3453577 61753 (N 3449475 31003 (N 3191433 74745 (N 3191426 74745 (L 3187338 1017297) (L 3191429 3096)) (N 3449474 255018 (L 3191434 515538) E)) (N 3449482 811701 (N 3449481 255018 (L 3449476 22917) E) (N 3453572 3094 (L 3453570 61753) E))) (N 3457737 3085 (N 3457673 45147 (N 3457666 45147 (L 3453578 390312) (L 3457667 3079)) (N 3457730 3085 (L 3457674 296478) E)) (N 4506250 37523 (N 4498058 145743 (L 3457738 67915) E) (N 4510474 3079 (L 4510346 31003) E)))) (N 5022340 7050 (N 4772482 61753 (N 4768386 74745 (N 4760197 31391 (L 4760196 37885) (L 4760201 430257)) (N 4768393 74745 (L 4768389 3096) E)) (N 4772610 3085 (N 4772489 61753 (L 4772484 3094) E) (N 5022338 142290 (L 4772617 3085) E))) (N 5034626 11972 (N 5030530 14072 (N 5022345 142290 (L 5022341 6000) E) (N 5030537 14072 (L 5030533 282) E)) (N 5034754 282 (N 5034633 11972 (L 5034628 282) E) (N 5284482 41755 (L 5034761 282) E))))) (N 6869634 45147 (N 6627978 37885 (N 5554818 3133 (N 5546626 32069 (N 5296770 3355 (L 5284489 41755) (L 5296777 3355)) (N 5546633 32069 (L 5546628 1571) E)) (N 6599306 37885 (N 6595210 111516 (L 5554825 3133) E) (N 6607562 3094 (L 6607498 22917) E))) (N 6857347 37523 (N 6632266 282 (N 6632074 7050 (L 6628170 3094) E) (N 6857346 324798 (L 6640266 1571) E)) (N 6861442 74745 (N 6857353 324798 (L 6857349 22975) E) (N 6861449 74745 (L 6861445 3096) E)))) (N 6894213 282 (N 6890114 74745 (N 6869705 3085 (N 6869641 45147 (L 6869635 3079) (L 6869698 3085)) (N 6886218 3079 (L 6886026 37523) E)) (N 6890306 3085 (N 6890121 74745 (L 6890117 3096) E) (N 6894210 14072 (L 6890313 3085) E))) (N 7119490 41755 (N 6894409 282 (N 6894402 282 (L 6894217 14072) E) (N 6902409 3133 (L 6902402 3133) E)) (N 7131778 3355 (N 7119497 41755 (L 7119493 1683) E) (N 7381634 82608 (L 7131785 3355) E))))))) (N 9028745 218 (N 8766602 218 (N 7643779 1571 (N 7414402 11012 (N 7393923 219 (N 7385733 218 (N 7381641 82608 (L 7381637 3334) (L 7385730 11012)) (N 7393922 6652 (L 7385737 11012) E)) (N 7393993 218 (N 7393986 218 (L 7393929 6652) E) (N 7410506 219 (L 7410314 5502) E))) (N 7418505 628 (N 7414601 218 (N 7414409 11012 (L 7414405 218) (L 7414594 218)) (N 7418501 4 (L 7418498 628) E)) (N 7426690 223 (N 7418697 4 (L 7418690 4) E) (N 7643778 23981 (L 7426697 223) E)))) (N 8725130 31391 (N 7680642 282 (N 7672458 1571 (N 7647874 3148 (L 7643785 23981) (L 7647881 3148)) (N 7676553 3148 (L 7676546 3148) E)) (N 8696458 31391 (N 8692362 88368 (L 7680649 282) E) (N 8700618 3096 (L 8700554 22975) E))) (N 8757962 3096 (N 8729354 282 (N 8729226 6000 (L 8725258 3096) E) (N 8757898 22975 (L 8733322 1683) E)) (N 8761994 1683 (N 8758474 282 (L 8758410 3096) E) (N 8766154 218 (L 8766090 3334) E))))) (N 8995458 3355 (N 8962761 3085 (N 8958596 3094 (N 8954500 22917 (N 8954498 255018 (L 8766666 4) (L 8954499 31003)) (N 8958594 61753 (L 8954505 255018) E)) (N 8962691 3079 (N 8962690 45147 (L 8958601 61753) E) (N 8962754 3085 (L 8962697 45147) E))) (N 8987401 3085 (N 8987268 3094 (N 8983306 3079 (L 8983178 31003) (L 8987266 61753)) (N 8987394 3085 (L 8987273 61753) E)) (N 8991369 11972 (N 8991364 282 (L 8991362 11972) E) (N 8991497 282 (L 8991490 282) E)))) (N 9020553 3085 (N 9020035 3079 (N 9016458 3094 (N 9015946 22917 (L 8995465 3355) (L 9016010 3094)) (N 9020034 45147 (L 9016522 282) E)) (N 9020105 3085 (N 9020098 3085 (L 9020041 45147) E) (N 9020546 3085 (L 9020490 3079) E))) (N 9028227 219 (N 9024130 3355 (N 9020617 282 (L 9020610 282) E) (N 9028226 6652 (L 9024137 3355) E)) (N 9028297 218 (N 9028290 218 (L 9028233 6652) E) (N 9028738 218 (L 9028682 219) E)))))) (N 9802890 190 (N 9740937 53578 (N 9478786 23981 (N 9224841 3133 (N 9216644 1571 (N 9028809 4 (L 9028802 4) (L 9216642 32069)) (N 9224834 3133 (L 9216649 32069) E)) (N 9282185 3133 (N 9282178 3133 (L 9278090 1571) E) (N 9290377 223 (L 9290370 223) E))) (N 9511561 3148 (N 9482889 3148 (N 9478793 23981 (L 9478787 1571) (L 9482882 3148)) (N 9511554 3148 (L 9507466 1571) E)) (N 9740930 53578 (N 9515657 282 (L 9515650 282) E) (N 9740932 2776 (L 9740931 3910) E)))) (N 9773705 7836 (N 9749186 190 (N 9749122 5544 (N 9745028 190 (L 9745026 7836) (L 9745033 7836)) (N 9749129 5544 (L 9749123 191) E)) (N 9769738 191 (N 9769610 3910 (L 9749193 190) E) (N 9773700 190 (L 9773698 7836) E))) (N 9777922 4 (N 9777794 500 (N 9773833 190 (L 9773826 190) E) (N 9777801 500 (L 9777796 4) E)) (N 9781897 207 (N 9781890 207 (L 9777929 4) E) (N 9802442 190 (L 9802378 2776) E))))) (N 170435205 68874 (N 9810569 207 (N 9806922 191 (N 9806473 5544 (N 9806466 5544 (L 9802954 4) (L 9806467 191)) (N 9806537 190 (L 9806530 190) E)) (N 9807042 4 (N 9806985 190 (L 9806978 190) E) (N 9810562 207 (L 9807049 4) E))) (N 9815114 3 (N 9814665 261 (N 9814659 3 (L 9814658 261) E) (N 9814729 3 (L 9814722 3) E)) (N 170435202 313344 (N 9815177 3 (L 9815170 3) E) (N 170435204 85957 (L 170435203 109491) E)))) (N 220766850 234027 (N 203989635 53381 (N 187212421 38427 (N 187212418 373161 (L 170435209 313344) (L 187212420 53381)) (N 203989634 292683 (L 187212425 373161) E)) (N 204251778 139304 (N 203989641 292683 (L 203989637 29297) E) (N 204251785 139304 (L 204251781 9520) E))) (N 221029001 103479 (N 220766857 234027 (N 220766852 29297 (L 220766851 38427) E) (N 221028996 9520 (L 221028994 103479) E)) (N 221291145 78710 (N 221291139 9520 (L 221291138 78710) E) (N 221295241 17391 (L 221295234 17391) E))))))))
private def p4_12_2 : DistTree := (N 441242242 5360 (N 203989635 5096 (N 8962762 84553 (N 6890122 614817 (N 5022346 765612 (N 3457674 86148 (N 3191434 99279 (N 3187338 93132 (L 2925194 135384) E) (N 3453578 81405 (L 3449482 66420) E)) (N 4768394 614817 (N 4760202 1433619 (L 3457738 16638) E) (N 4772618 84553 (L 4772490 506997) E))) (N 5546634 179379 (N 5034762 15340 (N 5034634 162306 (L 5030538 193716) E) (N 5296778 46937 (L 5284490 234035) E)) (N 6861450 614817 (N 6857354 1110429 (L 5554826 43623) E) (N 6869706 84553 (L 6869642 382626) E)))) (N 7414602 12032 (N 7131786 46937 (N 6894410 15340 (N 6894218 193716 (L 6890314 84553) E) (N 7119498 234035 (L 6902410 43623) E)) (N 7393930 94774 (N 7385738 153290 (L 7381642 464022) E) (N 7414410 153290 (L 7393994 12032) E))) (N 7676554 44351 (N 7426698 6074 (N 7418698 656 (L 7418506 17560) E) (N 7647882 44351 (L 7643786 138848) E)) (N 8958602 506997 (N 8954506 878121 (L 7680650 7754) E) (L 8962698 382626))))) (N 9745034 106376 (N 9028298 12032 (N 9020042 382626 (N 8991370 162306 (N 8987402 84553 (L 8987274 506997) E) (N 8995466 46937 (L 8991498 15340) E)) (N 9020618 15340 (N 9020554 84553 (L 9020106 84553) E) (N 9028234 94774 (L 9024138 46937) E))) (N 9290378 6074 (N 9216650 179379 (N 9028810 656 (L 9028746 12032) E) (N 9282186 43623 (L 9224842 43623) E)) (N 9511562 44351 (N 9482890 44351 (L 9478794 138848) E) (N 9740938 301230 (L 9515658 7754) E)))) (N 9810570 5400 (N 9777930 592 (N 9773706 106376 (N 9749194 10228 (L 9749130 78422) E) (N 9777802 13120 (L 9773834 10228) E)) (N 9806538 10228 (N 9806474 78422 (L 9781898 5400) E) (N 9807050 592 (L 9806986 10228) E))) (N 187212420 5935 (N 9815178 461 (N 9814730 461 (L 9814666 7336) E) (N 187212418 45128 (L 9815242 4) E)) (N 187212426 262400 (N 187212425 45128 (L 187212421 5052) E) (L 203989634 31044)))))) (N 322216578 58725 (N 287875722 109491 (N 220766858 81920 (N 204251785 33093 (N 203989642 209920 (N 203989641 31044 (L 203989637 8002) E) (N 204251781 2146 (L 204251778 33093) E)) (N 220766851 3993 (N 220766850 22140 (L 204251786 372288) E) (N 220766857 22140 (L 220766852 7718) E))) (N 221291139 1998 (N 221029001 27135 (N 221028996 2126 (L 221028994 27135) E) (N 221291138 28716 (L 221029002 176865) E)) (N 221295234 5546 (N 221291146 137205 (L 221291145 28716) E) (N 221295242 97600 (L 221295241 5546) E)))) (N 305439364 11646 (N 304652933 49359 (N 288670346 11518 (N 288662154 48300 (L 288400010 58477) E) (N 304652932 59316 (L 304652930 418289) E)) (N 305177221 11666 (N 305177218 172397 (L 304652937 418289) E) (N 305439362 142374 (L 305177225 172397) E))) (N 321430149 19815 (N 305447561 22937 (N 305447554 22937 (L 305439369 142374) E) (N 321430148 23551 (L 321430146 287654) E)) (N 321954437 2687 (N 321954434 69915 (L 321430153 287654) E) (L 321954441 69915))))) (N 424977034 4038 (N 354984585 51132 (N 338207365 4438 (N 322224770 5360 (N 322216585 58725 (L 322216580 2687) E) (N 338207362 67993 (L 322224777 5360) E)) (N 338993801 13106 (N 338993794 13106 (L 338207369 67993) E) (N 354984580 4038 (L 354984578 51132) E))) (N 422883978 11646 (N 422093450 85957 (N 355508873 11934 (L 355508866 11934) E) (N 422879882 37015 (L 422355594 59316) E)) (N 424452746 23551 (N 424202890 11646 (L 424190602 59316) E) (L 424465034 2687)))) (N 439661193 22937 (N 439132805 11666 (N 438870661 37299 (N 438870659 58477 (L 438870658 323727) E) (N 439132802 172397 (L 438870665 323727) E)) (N 439657091 11518 (N 439657090 107426 (L 439132809 172397) E) (N 439661186 22937 (L 439657097 107426) E))) (N 440980098 22937 (N 440967810 172397 (N 440717962 11518 (L 440705674 58477) E) (N 440967817 172397 (L 440967813 11666) E)) (N 441229957 2687 (N 441229954 69915 (L 440980105 22937) E) (L 441229961 69915))))))) (N 577282691 11518 (N 556835466 37299 (N 474522245 2112 (N 472425097 174933 (N 455647881 67993 (N 441754249 11934 (N 441754242 11934 (L 441242249 5360) E) (N 455647877 4438 (L 455647874 67993) E)) (N 472425090 174933 (N 456434313 13106 (L 456434306 13106) E) (N 472425093 11631 (L 472425091 18560) E))) (N 473211529 34424 (N 472687241 55495 (N 472687237 2112 (L 472687234 55495) E) (N 473211523 2105 (L 473211522 34424) E)) (N 474260106 18560 (N 473215625 4213 (L 473215618 4213) E) (N 474522242 55495 (L 474272394 2105) E)))) (N 489202307 4076 (N 474784393 9193 (N 474534537 4213 (N 474534530 4213 (L 474522249 55495) E) (N 474784389 167 (L 474784386 9193) E)) (N 475308674 2137 (N 474796681 334 (L 474796674 334) E) (N 489202306 39798 (L 475308681 2137) E))) (N 491299465 12177 (N 489464457 12177 (N 489464450 12177 (L 489202313 39798) E) (N 491299458 12177 (L 491037322 4076) E)) (N 556311178 68874 (N 491561609 2722 (L 491561602 2722) E) (L 556573322 49359))))) (N 573612675 11518 (N 561029770 11631 (N 558932618 4438 (N 558416522 11666 (N 558408330 49359 (L 556839562 11666) E) (N 558678666 2687 (L 558670474 19815) E)) (N 560538250 11666 (N 560509578 11666 (L 560505482 37299) E) (N 560767626 4438 (L 560542346 2687) E))) (N 573088388 37015 (N 561066634 167 (N 561062538 2112 (L 561033866 2112) E) (N 573088387 48300 (L 573088386 256167) E)) (N 573350532 11646 (N 573350530 142374 (L 573088393 256167) E) (N 573612674 107426 (L 573350537 142374) E)))) (N 575447684 2687 (N 575185538 142374 (N 573616777 22937 (N 573616770 22937 (L 573612681 107426) E) (N 574931594 11518 (L 574923402 48300) E)) (N 575193730 22937 (N 575185545 142374 (L 575185540 11646) E) (N 575447682 58725 (L 575193737 22937) E))) (N 577020554 37015 (N 575455881 5360 (N 575455874 5360 (L 575447689 58725) E) (N 575709833 13106 (L 575709826 13106) E)) (N 577057418 2687 (N 577053322 11646 (L 577024650 11646) E) (L 577282690 107426)))))) (N 623682185 38731 (N 590389890 11934 (N 577806979 2105 (N 577315465 22937 (N 577286793 22937 (N 577286786 22937 (L 577282697 107426) E) (N 577315458 22937 (L 577311370 11518) E)) (N 577544834 13106 (N 577319561 5360 (L 577319554 5360) E) (N 577806978 34424 (L 577544841 13106) E))) (N 577839753 4213 (N 577811081 4213 (N 577811074 4213 (L 577806985 34424) E) (N 577839746 4213 (L 577835658 2105) E)) (N 589865602 51132 (N 577843849 334 (L 577843842 334) E) (N 589865609 51132 (L 589865604 4038) E)))) (N 608477834 4076 (N 594584201 2137 (N 594059906 11934 (N 593797770 4038 (L 590389897 11934) E) (N 594584194 2137 (L 594059913 11934) E)) (N 606642825 39798 (N 606642819 4076 (L 606642818 39798) E) (N 606904969 12177 (L 606904962 12177) E))) (N 623420035 12952 (N 609002114 2722 (N 608739977 12177 (L 608739970 12177) E) (N 623420034 114233 (L 609002121 2722) E)) (N 623682178 38731 (N 623420041 114233 (L 623420036 9643) E) (L 623682180 1800))))) (N 627389066 151 (N 625525385 3591 (N 625255050 12952 (N 623944329 28570 (N 623944323 1793 (L 623944322 28570) E) (N 623948425 3591 (L 623948418 3591) E)) (N 625517188 1800 (N 625517186 38731 (L 625263242 1793) E) (N 625525378 3591 (L 625517193 38731) E))) (N 626041474 1945 (N 625779337 6901 (N 625779332 151 (L 625779330 6901) E) (N 625787529 302 (L 625787522 302) E)) (N 627356298 1800 (N 627352202 9643 (L 626041481 1945) E) (L 627384970 1800)))) (N 627876489 1945 (N 627643018 1793 (N 627614345 28570 (N 627614339 1793 (L 627614338 28570) E) (N 627618441 3591 (L 627618434 3591) E)) (N 627651202 302 (N 627647113 3591 (L 627647106 3591) E) (N 627876482 1945 (L 627651209 302) E))) (N 628167306 118 (N 628138633 3874 (N 628138627 118 (L 628138626 3874) E) (N 628142729 235 (L 628142722 235) E)) (N 628175490 4 (N 628171401 235 (L 628171394 235) E) (L 628175497 4))))))))
private def p4_12_3 : DistTree := (N 573088394 389120 (N 439657098 384516 (N 305447562 197751 (N 221029002 320331 (N 203989642 278528 (N 187212426 356352 (L 170435210 160000) E) (N 220766858 221184 (L 204251786 228752) E)) (N 304652938 618752 (N 221295242 100151 (L 221291146 247311) E) (N 305439370 497196 (L 305177226 601040) E))) (N 338993802 77334 (N 322216586 334059 (N 321954442 400291 (L 321430154 737536) E) (N 338207370 185868 (L 322224778 78048) E)) (N 438870666 488448 (N 355508874 70314 (L 354984586 139923) E) (L 439132810 601040)))) (N 473211530 203889 (N 441754250 70314 (N 440980106 197751 (N 440967818 601040 (L 439661194 197751) E) (N 441242250 78048 (L 441229962 400291) E)) (N 472425098 464544 (N 456434314 77334 (L 455647882 185868) E) (L 472687242 321297))) (N 475308682 21240 (N 474534538 62133 (N 474522250 321297 (L 473215626 62133) E) (N 474796682 9937 (L 474784394 90306) E)) (N 491299466 72132 (N 489464458 72132 (L 489202314 111009) E) (L 491561610 26988))))) (N 606642826 111009 (N 577315466 197751 (N 575447690 334059 (N 573616778 197751 (N 573612682 384516 (L 573350538 497196) E) (N 575193738 197751 (L 575185546 497196) E)) (N 577282698 384516 (N 575709834 77334 (L 575455882 78048) E) (L 577286794 197751))) (N 577843850 9937 (N 577806986 203889 (N 577544842 77334 (L 577319562 78048) E) (N 577839754 62133 (L 577811082 62133) E)) (N 594059914 70314 (N 590389898 70314 (L 589865610 139923) E) (L 594584202 21240)))) (N 625787530 8731 (N 623944330 168673 (N 609002122 26988 (N 608739978 72132 (L 606904970 72132) E) (N 623682186 221853 (L 623420042 304488) E)) (N 625525386 52263 (N 625517194 221853 (L 623948426 52263) E) (L 625779338 65790))) (N 627876490 19156 (N 627618442 52263 (N 627614346 168673 (L 626041482 19156) E) (N 627651210 8731 (L 627647114 52263) E)) (N 628171402 6872 (N 628142730 6872 (L 628138634 38736) E) (L 628175498 348))))))
private def p4_13_0 : DistTree := (N 70276 9956 (N 1602 12251 (N 713 463096 (N 26 158872 (N 11 204152 (N 4 11200 (N 3 14528 (L 2 246388) E) (N 10 2365320 (L 9 246388) E)) (N 18 204152 (N 17 14528 (L 12 158872) E) (N 25 11200 (L 20 8608) E))) (N 643 464556 (N 579 15755 (N 578 284624 (L 27 8608) E) (N 642 5710936 (L 580 12251) E)) (N 650 20167788 (N 649 5710936 (L 644 364340) E) (N 708 18573 (L 706 463096) E)))) (N 1156 18573 (N 779 281704 (N 771 18541 (N 770 362168 (L 714 4676608) E) (N 778 3706864 (L 777 362168) E)) (N 1098 464556 (N 1092 358 (L 1090 15755) E) (N 1154 463096 (L 1100 18541) E))) (N 1225 22493 (N 1164 281704 (N 1162 4676608 (L 1161 463096) E) (N 1220 469 (L 1218 22493) E)) (N 1282 18692 (N 1228 12963 (L 1226 341232) E) (N 1290 287372 (L 1289 18692) E))))) (N 41538 3377656 (N 1682 281704 (N 1666 362168 (N 1611 18573 (N 1610 364340 (L 1603 358) E) (N 1619 469 (L 1618 18573) E)) (N 1674 3706864 (N 1673 362168 (L 1667 18541) E) (N 1681 18541 (L 1675 281704) E))) (N 1795 397 (N 1737 18692 (N 1730 18692 (L 1683 12963) E) (N 1794 14621 (L 1738 287372) E)) (N 1803 10779 (N 1802 222176 (L 1801 14621) E) (N 1810 10779 (L 1809 397) E)))) (N 45705 5456432 (N 41609 24906057 (N 41602 24906057 (N 41540 206346 (L 41539 261390) E) (N 41604 2210626 (L 41603 2761930) E)) (N 45636 9975 (N 45634 259926 (L 41610 42662238) E) (N 45700 316345 (L 45698 5456432) E))) (N 49801 4335872 (N 49731 9943 (N 49730 204146 (L 45706 20165556) E) (N 49795 315233 (L 49794 4335872) E)) (N 49865 313731 (N 49858 313731 (L 49802 16219548) E) (N 70274 261390 (L 49866 3365100) E)))))) (N 111241 155695 (N 103042 206346 (N 74506 3177352 (N 74370 5456432 (N 70410 315233 (N 70402 9943 (L 70282 2761930) E) (N 74308 9975 (L 74306 259926) E)) (N 74378 20165556 (N 74377 5456432 (L 74372 312990) E) (N 74505 307021 (L 74498 307021) E))) (N 78594 13395 (N 78466 362704 (N 78404 482 (L 78402 24046) E) (N 78473 362704 (L 78468 13394) E)) (N 82562 210373 (N 82498 10094 (L 78601 13395) E) (N 82570 567072 (L 82569 210373) E)))) (N 107139 149939 (N 103562 150363 (N 103106 9975 (N 103050 1026794 (L 103043 9956) E) (N 103554 9975 (L 103114 150363) E)) (N 107074 204146 (N 103626 13394 (L 103618 482) E) (N 107138 2035508 (L 107075 9943) E))) (N 107650 149901 (N 107209 149901 (N 107202 149901 (L 107145 2035508) E) (N 107594 149939 (L 107586 9943) E)) (N 107721 13395 (N 107714 13395 (L 107657 149901) E) (N 111234 155695 (L 111170 10094) E))))) (N 2925188 614009 (N 115906 257 (N 115394 11167 (N 115330 237400 (N 115267 410 (L 115266 15790) E) (N 115337 237400 (L 115331 11154) E)) (N 115786 11154 (N 115778 410 (L 115401 11167) E) (N 115849 11167 (L 115842 11167) E))) (N 2663043 2533779 (N 2662979 1063956 (N 2662978 10011810 (L 115913 257) E) (N 2663042 16419977 (L 2662980 855558) E)) (N 2925122 2092918 (N 2663049 16419977 (L 2663044 2054421) E) (N 2925186 7494909 (L 2925124 116919) E)))) (N 4498058 2533779 (N 3187337 6032097 (N 3187267 116351 (N 3187266 1666822 (L 2925193 7494909) E) (N 3187331 610695 (L 3187330 6032097) E)) (N 3191433 1215371 (N 3191426 1215371 (L 3191362 115598) E) (N 4498052 58836 (L 4498050 1063956) E))) (N 4760196 567072 (N 4760130 2092918 (N 4506250 610695 (L 4506242 116351) E) (N 4760194 7494909 (L 4760132 113564) E)) (N 4768386 1121497 (N 4768322 108888 (L 4760201 7494909) E) (L 4768393 1121497)))))))
private def p4_13_1 : DistTree := (N 4760202 28674203 (N 115330 261812 (N 103626 14196 (N 78594 14182 (N 78466 397124 (N 74505 6710 (N 74498 6710 (L 74372 3355) E) (L 74506 187748)) (N 78473 397124 (L 78468 14196) (L 78474 4045572))) (N 82570 1203404 (N 82562 115088 (N 78602 452060 (L 78601 14182) E) (L 82569 115088)) (N 103114 165982 (L 103050 1183832) (L 103562 165982)))) (N 107650 163830 (N 107202 163830 (N 107145 2300364 (N 107139 165294 (L 107138 2300364) E) (L 107146 16219548)) (N 107210 3365100 (L 107209 163830) (L 107594 165294))) (N 107722 452060 (N 107714 14182 (N 107658 3365100 (L 107657 163830) E) (L 107721 14182)) (N 111241 169766 (L 111234 169766) (L 111242 1770476))))) (N 2663050 31850496 (N 115849 11866 (N 115401 11866 (N 115338 2684628 (N 115337 261812 (L 115331 11860) E) (L 115394 11866)) (N 115786 11860 (L 115402 376220) (L 115842 11866))) (N 2663042 19373507 (N 115913 264 (N 115906 264 (L 115850 376220) E) (L 115914 15594)) (N 2663044 2433480 (L 2663043 2978914) (L 2663049 19373507)))) (N 3191426 1347143 (N 3187330 6883974 (N 2925193 8545590 (N 2925188 696491 (L 2925186 8545590) E) (L 2925194 28674203)) (N 3187337 6883974 (L 3187331 690103) (L 3187338 23341427))) (N 4760132 3355 (N 4498058 2978914 (N 3191434 9970830 (L 3191433 1347143) E) (L 4506250 690103)) (N 4760196 743428 (L 4760194 8545590) (L 4760201 8545590)))))) (N 6861449 2562514 (N 5284490 3650478 (N 5022345 4637600 (N 5022274 419768 (N 4768393 1441017 (N 4768386 1441017 (L 4768322 6710) E) (L 4768394 9970830)) (N 5022338 4637600 (L 5022276 14637) (L 5022340 249694))) (N 5030538 2809918 (N 5030530 496332 (N 5030466 14624 (L 5022346 11899710) E) (L 5030537 496332)) (N 5284482 1375812 (L 5284418 121660) (L 5284489 1375812)))) (N 6632074 249694 (N 6599306 1310500 (N 6595210 4487901 (N 6595203 58836 (L 6595202 855558) E) (L 6599298 116919)) (N 6627978 1310500 (L 6627970 116919) (L 6632066 14637))) (N 6857353 12916071 (N 6857346 12916071 (N 6857283 116351 (L 6857282 1666822) E) (L 6857347 1300798)) (N 6861378 115598 (L 6857354 23341427) (L 6861442 2562514))))) (N 7381634 3098726 (N 6894210 496332 (N 6890114 2562514 (N 6886026 1300798 (N 6886018 116351 (L 6861450 9970830) E) (L 6890050 115598)) (N 6890122 9970830 (L 6890121 2562514) (L 6894146 14624))) (N 7119497 1375812 (N 7119426 121660 (N 6894218 2809918 (L 6894217 496332) E) (L 7119490 1375812)) (N 7381570 277968 (L 7119498 3650478) (L 7381571 12245)))) (N 7410314 208084 (N 7385730 414624 (N 7381642 8041950 (N 7381641 3098726 (L 7381635 208084) E) (L 7385666 12264)) (N 7385738 2347336 (L 7385737 414624) (L 7410306 12245))) (N 7418434 534 (N 7414409 414624 (N 7414402 414624 (L 7414338 12264) E) (L 7414410 2347336)) (N 7418505 32970 (L 7418498 32970) (L 7418506 288088)))))))

private def chk4_0 : PLift (treeStepCheckK 4 0 0 (L 0 1) t4_1 = true) := ⟨by decide +kernel⟩
private def chk4_1 : PLift (treeStepCheckK 4 1 0 t4_1 t4_2 = true) := ⟨by decide +kernel⟩
private def chk4_2 : PLift (treeStepCheckK 4 2 0 t4_2 t4_3 = true) := ⟨by decide +kernel⟩
private def chk4_3 : PLift (treeStepCheckK 4 3 0 t4_3 t4_4 = true) := ⟨by decide +kernel⟩
private def chk4_4 : PLift (treeStepCheckK 4 4 0 t4_4 t4_5 = true) := ⟨by decide +kernel⟩
private def chk4_5 : PLift (treeStepCheckK 4 5 0 t4_5 t4_6 = true) := ⟨by decide +kernel⟩
private def chk4_6 : PLift (treeStepCheckK 4 6 0 t4_6 t4_7 = true) := ⟨by decide +kernel⟩
private def chk4_7 : PLift (treeStepCheckK 4 7 0 t4_7 t4_8 = true) := ⟨by decide +kernel⟩
private def chk4_8 : PLift (treeStepCheckK 4 8 0 t4_8 t4_9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_9 : PLift (treeStepCheckK 4 9 0 t4_9 t4_10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_10_0 : PLift (treeStepCheckK 4 10 1 (N 780739210 12 q4_10_0 E) p4_10_0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_10_1 : PLift (treeStepCheckK 4 10 1 q4_10_1 p4_10_1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_10_m : PLift (sumTrees2Check 2 p4_10_0 p4_10_1 t4_11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_11_0 : PLift (treeStepCheckK 4 11 1 (N 728289930 63 (N 11092810 10 q4_11_0 E) (L 47868060298 52)) p4_11_0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_11_1 : PLift (treeStepCheckK 4 11 1 q4_11_1 p4_11_1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_11_2 : PLift (treeStepCheckK 4 11 1 q4_11_2 p4_11_2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_11_3 : PLift (treeStepCheckK 4 11 1 q4_11_3 p4_11_3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_11_m : PLift (sumTrees4Check 2 p4_11_0 p4_11_1 p4_11_2 p4_11_3 t4_12 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_12_0 : PLift (treeStepCheckK 4 12 1 (N 322486922 5880 (N 3191434 40662 q4_12_0 E) (L 19564896906 4096)) p4_12_0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_12_1 : PLift (treeStepCheckK 4 12 1 q4_12_1 p4_12_1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_12_2 : PLift (treeStepCheckK 4 12 1 q4_12_2 p4_12_2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_12_3 : PLift (treeStepCheckK 4 12 1 q4_12_3 p4_12_3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_12_m : PLift (sumTrees4Check 2 p4_12_0 p4_12_1 p4_12_2 p4_12_3 t4_13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_13_0 : PLift (treeStepCheckK 4 13 1 (N 7119498 234035 q4_13_0 E) p4_13_0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_13_1 : PLift (treeStepCheckK 4 13 1 q4_13_1 p4_13_1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 400000 in
private def chk4_13_m : PLift (sumTrees2Check 2 p4_13_0 p4_13_1 t4_14 = true) := ⟨by decide +kernel⟩
private def chk4_14 : PLift (treeStepCheckK 4 14 0 t4_14 t4_15 = true) := ⟨by decide +kernel⟩
private def chk4_15 : PLift (treeStepCheckK 4 15 0 t4_15 t4_16 = true) := ⟨by decide +kernel⟩
private def chk4_16 : PLift (treeStepCheckK 4 16 0 t4_16 (L 1 32096768008) = true) := ⟨by decide +kernel⟩

theorem a_4 : OMA.S_oeis_a179967.a 4 = 32096768008 := by
  have h0 := evalTree_init 4
  have h1 := evalTree_of_treeStepCheckK 4 0 0 (L 0 1) t4_1 h0 chk4_0.down
  have h2 := evalTree_of_treeStepCheckK 4 1 0 t4_1 t4_2 h1 chk4_1.down
  have h3 := evalTree_of_treeStepCheckK 4 2 0 t4_2 t4_3 h2 chk4_2.down
  have h4 := evalTree_of_treeStepCheckK 4 3 0 t4_3 t4_4 h3 chk4_3.down
  have h5 := evalTree_of_treeStepCheckK 4 4 0 t4_4 t4_5 h4 chk4_4.down
  have h6 := evalTree_of_treeStepCheckK 4 5 0 t4_5 t4_6 h5 chk4_5.down
  have h7 := evalTree_of_treeStepCheckK 4 6 0 t4_6 t4_7 h6 chk4_6.down
  have h8 := evalTree_of_treeStepCheckK 4 7 0 t4_7 t4_8 h7 chk4_7.down
  have h9 := evalTree_of_treeStepCheckK 4 8 0 t4_8 t4_9 h8 chk4_8.down
  have h10 := evalTree_of_treeStepCheckK 4 9 0 t4_9 t4_10 h9 chk4_9.down
  have h11 := evalTree_of_split2 4 10 1 2 780739210 12 q4_10_0 q4_10_1 p4_10_0 p4_10_1 t4_11 h10 chk4_10_0.down chk4_10_1.down chk4_10_m.down
  have h12 := evalTree_of_split4 4 11 1 2 728289930 63 11092810 10 47868060298 52 q4_11_0 q4_11_1 q4_11_2 q4_11_3 p4_11_0 p4_11_1 p4_11_2 p4_11_3 t4_12 h11 chk4_11_0.down chk4_11_1.down chk4_11_2.down chk4_11_3.down chk4_11_m.down
  have h13 := evalTree_of_split4 4 12 1 2 322486922 5880 3191434 40662 19564896906 4096 q4_12_0 q4_12_1 q4_12_2 q4_12_3 p4_12_0 p4_12_1 p4_12_2 p4_12_3 t4_13 h12 chk4_12_0.down chk4_12_1.down chk4_12_2.down chk4_12_3.down chk4_12_m.down
  have h14 := evalTree_of_split2 4 13 1 2 7119498 234035 q4_13_0 q4_13_1 p4_13_0 p4_13_1 t4_14 h13 chk4_13_0.down chk4_13_1.down chk4_13_m.down
  have h15 := evalTree_of_treeStepCheckK 4 14 0 t4_14 t4_15 h14 chk4_14.down
  have h16 := evalTree_of_treeStepCheckK 4 15 0 t4_15 t4_16 h15 chk4_15.down
  have h17 := evalTree_of_treeStepCheckK 4 16 0 t4_16 (L 1 32096768008) h16 chk4_16.down
  exact a_eq_of_final_tree 4 32096768008 h17

end CaseN4
end A179967TreeDP

theorem OMA.solution : OMA.R_oeis_a179967_R2.H2 :=
  A179967TreeDP.a_4
