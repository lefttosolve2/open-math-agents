import OMAStatements.S_oeis_a180632
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Disproof of OEIS A180632 Superpermutation Conjecture

Robin Houston (2014, arXiv:1408.5108) disproved the conjecture that the minimum length of a
superpermutation on `n` symbols equals `A007489(n) = sum_{k=1}^n k!` by constructing an
explicit superpermutation of length `872 < 873 = A007489(6)` on `6` symbols.

We encode Houston's length-872 superpermutation `wList : List (Fin 6)` as nine chunks of length
at most 100, extract all length-6 windows as base-6 keys into a binary search tree, verify by
kernel reduction that the tree is a valid BST of size `720 = 6!` containing only permutation keys,
and conclude `IsSuperperm 6 wList` with `wList.length = 872 < 873 = a007489 6`.
-/

namespace OMA.S_oeis_a180632

private def key (a b c d e f : Fin 6) : ℕ :=
  a.val * 7776 + b.val * 1296 + c.val * 216 + d.val * 36 + e.val * 6 + f.val

private def permKey (σ : Equiv.Perm (Fin 6)) : ℕ :=
  key (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5)

private def digit (k : ℕ) : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨(k / 7776) % 6, Nat.mod_lt _ (by omega)⟩
  | ⟨1, _⟩ => ⟨(k / 1296) % 6, Nat.mod_lt _ (by omega)⟩
  | ⟨2, _⟩ => ⟨(k / 216) % 6, Nat.mod_lt _ (by omega)⟩
  | ⟨3, _⟩ => ⟨(k / 36) % 6, Nat.mod_lt _ (by omega)⟩
  | ⟨4, _⟩ => ⟨(k / 6) % 6, Nat.mod_lt _ (by omega)⟩
  | ⟨5, _⟩ => ⟨k % 6, Nat.mod_lt _ (by omega)⟩

private def isPermKey (k : ℕ) : Bool :=
  let d0 := (k / 7776) % 6
  let d1 := (k / 1296) % 6
  let d2 := (k / 216) % 6
  let d3 := (k / 36) % 6
  let d4 := (k / 6) % 6
  let d5 := k % 6
  k < 46656 &&
  d0 != d1 && d0 != d2 && d0 != d3 && d0 != d4 && d0 != d5 &&
  d1 != d2 && d1 != d3 && d1 != d4 && d1 != d5 &&
  d2 != d3 && d2 != d4 && d2 != d5 &&
  d3 != d4 && d3 != d5 &&
  d4 != d5

private def windowKeys : List (Fin 6) → List ℕ
  | a :: b :: c :: d :: e :: f :: rest =>
      key a b c d e f :: windowKeys (b :: c :: d :: e :: f :: rest)
  | _ => []

private inductive Tree
  | leaf
  | node (v : ℕ) (l r : Tree)

private def Tree.add (x : ℕ) : Tree → Tree
  | .leaf => .node x .leaf .leaf
  | .node v l r =>
      if x < v then .node v (l.add x) r
      else if v < x then .node v l (r.add x)
      else .node v l r

private def Tree.size : Tree → ℕ
  | .leaf => 0
  | .node _ l r => l.size + 1 + r.size

private def Tree.isBST (lo hi : ℕ) : Tree → Bool
  | .leaf => true
  | .node v l r =>
      decide (lo ≤ v) && decide (v < hi) && l.isBST lo v && r.isBST (v + 1) hi

private def Tree.toFinset : Tree → Finset ℕ
  | .leaf => ∅
  | .node v l r => insert v (l.toFinset ∪ r.toFinset)

private def buildTree : List ℕ → Tree → Tree
  | [], t => t
  | x :: xs, t => buildTree xs (if isPermKey x then t.add x else t)

private def buildAll (a0 a1 a2 a3 a4 a5 a6 a7 a8 : List (Fin 6)) : Tree :=
  let t0 := buildTree (windowKeys a0) .leaf
  let t1 := buildTree (windowKeys a1) t0
  let t2 := buildTree (windowKeys a2) t1
  let t3 := buildTree (windowKeys a3) t2
  let t4 := buildTree (windowKeys a4) t3
  let t5 := buildTree (windowKeys a5) t4
  let t6 := buildTree (windowKeys a6) t5
  let t7 := buildTree (windowKeys a7) t6
  buildTree (windowKeys a8) t7

private lemma key_inj {a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : Fin 6}
    (h : key a₁ b₁ c₁ d₁ e₁ f₁ = key a₂ b₂ c₂ d₂ e₂ f₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ ∧ f₁ = f₂ := by
  have ha₁ := a₁.isLt; have hb₁ := b₁.isLt; have hc₁ := c₁.isLt
  have hd₁ := d₁.isLt; have he₁ := e₁.isLt; have hf₁ := f₁.isLt
  have ha₂ := a₂.isLt; have hb₂ := b₂.isLt; have hc₂ := c₂.isLt
  have hd₂ := d₂.isLt; have he₂ := e₂.isLt; have hf₂ := f₂.isLt
  unfold key at h
  refine ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega),
          Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma mem_windowKeys_imp {l : List (Fin 6)} {σ : Equiv.Perm (Fin 6)}
    (h : permKey σ ∈ windowKeys l) :
    ∃ i : ℕ, i + 6 ≤ l.length ∧ ∀ j : Fin 6, l[i + j.val]? = some (σ j) := by
  induction l with
  | nil => simp [windowKeys] at h
  | cons a rest ih =>
    match rest with
    | b :: c :: d :: e :: f :: tail =>
      simp only [windowKeys, List.mem_cons] at h
      rcases h with heq | htail
      · refine ⟨0, by simp, ?_⟩
        obtain ⟨ha, hb, hc, hd, he, hf⟩ := key_inj heq
        intro j
        match j with
        | ⟨0, _⟩ => simp [ha]
        | ⟨1, _⟩ => simp [hb]
        | ⟨2, _⟩ => simp [hc]
        | ⟨3, _⟩ => simp [hd]
        | ⟨4, _⟩ => simp [he]
        | ⟨5, _⟩ => simp [hf]
      · obtain ⟨i, hi, hget⟩ := ih htail
        refine ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, ?_⟩
        intro j
        have hidx : i + 1 + j.val = (i + j.val) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact hget j
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
      simp [windowKeys] at h

private lemma mem_windowKeys_infix {sub l : List (Fin 6)} {σ : Equiv.Perm (Fin 6)}
    (hinf : sub <:+: l) (h : permKey σ ∈ windowKeys sub) :
    ∃ i : ℕ, i + 6 ≤ l.length ∧ ∀ j : Fin 6, l[i + j.val]? = some (σ j) := by
  obtain ⟨s, t, rfl⟩ := hinf
  obtain ⟨i, hi, hget⟩ := mem_windowKeys_imp h
  refine ⟨s.length + i, by simp only [List.length_append]; omega, ?_⟩
  intro j
  have h1 : s.length + i + j.val = s.length + (i + j.val) := by omega
  rw [h1, List.append_assoc, List.getElem?_append_right (by omega)]
  have h2 : s.length + (i + j.val) - s.length = i + j.val := by omega
  rw [h2, List.getElem?_append_left (by omega)]
  exact hget j

private lemma mem_tree_add {x y : ℕ} :
    ∀ {t : Tree}, y ∈ (t.add x).toFinset → y = x ∨ y ∈ t.toFinset
  | .leaf, h => by
    simp [Tree.add, Tree.toFinset] at h
    exact Or.inl h
  | .node v l r, h => by
    simp only [Tree.add] at h
    split at h
    · simp only [Tree.toFinset, Finset.mem_insert, Finset.mem_union] at h ⊢
      rcases h with rfl | hl | hr
      · exact Or.inr (Or.inl rfl)
      · rcases mem_tree_add hl with rfl | hl'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hl'))
      · exact Or.inr (Or.inr (Or.inr hr))
    · split at h
      · simp only [Tree.toFinset, Finset.mem_insert, Finset.mem_union] at h ⊢
        rcases h with rfl | hl | hr
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hl))
        · rcases mem_tree_add hr with rfl | hr'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hr'))
      · exact Or.inr h

private lemma mem_buildTree :
    ∀ {l : List ℕ} {t : Tree} {y : ℕ},
      y ∈ (buildTree l t).toFinset → (y ∈ l ∧ isPermKey y = true) ∨ y ∈ t.toFinset
  | [], t, _, h => Or.inr h
  | x :: xs, t, y, h => by
    simp only [buildTree] at h
    rcases mem_buildTree h with ⟨hmem, hpk⟩ | ht
    · exact Or.inl ⟨List.mem_cons_of_mem _ hmem, hpk⟩
    · split at ht
      · rcases mem_tree_add ht with rfl | ht'
        · exact Or.inl ⟨List.mem_cons_self, ‹_›⟩
        · exact Or.inr ht'
      · exact Or.inr ht

private lemma mem_buildAll {a0 a1 a2 a3 a4 a5 a6 a7 a8 : List (Fin 6)} {k : ℕ}
    (hk : k ∈ (buildAll a0 a1 a2 a3 a4 a5 a6 a7 a8).toFinset) :
    isPermKey k = true ∧
    (k ∈ windowKeys a0 ∨ k ∈ windowKeys a1 ∨ k ∈ windowKeys a2 ∨
     k ∈ windowKeys a3 ∨ k ∈ windowKeys a4 ∨ k ∈ windowKeys a5 ∨
     k ∈ windowKeys a6 ∨ k ∈ windowKeys a7 ∨ k ∈ windowKeys a8) := by
  unfold buildAll at hk
  rcases mem_buildTree hk with ⟨h8, hp⟩ | hk7
  · exact ⟨hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8)))))))⟩
  rcases mem_buildTree hk7 with ⟨h7, hp⟩ | hk6
  · exact ⟨hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))⟩
  rcases mem_buildTree hk6 with ⟨h6, hp⟩ | hk5
  · exact ⟨hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))⟩
  rcases mem_buildTree hk5 with ⟨h5, hp⟩ | hk4
  · exact ⟨hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))⟩
  rcases mem_buildTree hk4 with ⟨h4, hp⟩ | hk3
  · exact ⟨hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))⟩
  rcases mem_buildTree hk3 with ⟨h3, hp⟩ | hk2
  · exact ⟨hp, Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩
  rcases mem_buildTree hk2 with ⟨h2, hp⟩ | hk1
  · exact ⟨hp, Or.inr (Or.inr (Or.inl h2))⟩
  rcases mem_buildTree hk1 with ⟨h1, hp⟩ | hk0
  · exact ⟨hp, Or.inr (Or.inl h1)⟩
  rcases mem_buildTree hk0 with ⟨h0, hp⟩ | hleaf
  · exact ⟨hp, Or.inl h0⟩
  simp [Tree.toFinset] at hleaf

private lemma isBST_bounds_and_card :
    ∀ {t : Tree} {lo hi : ℕ}, t.isBST lo hi = true →
      (∀ x ∈ t.toFinset, lo ≤ x ∧ x < hi) ∧ t.toFinset.card = t.size
  | .leaf, lo, hi, _ => ⟨fun _ hx => by simp [Tree.toFinset] at hx, rfl⟩
  | .node v l r, lo, hi, h => by
    simp only [Tree.isBST, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hlov, hvhi⟩, hlbst⟩, hrbst⟩
    obtain ⟨hlb, hlc⟩ := isBST_bounds_and_card hlbst
    obtain ⟨hrb, hrc⟩ := isBST_bounds_and_card hrbst
    have hdisj : Disjoint l.toFinset r.toFinset := by
      rw [Finset.disjoint_left]
      intro x hxl hxr
      have h1 := (hlb x hxl).2
      have h2 := (hrb x hxr).1
      omega
    have hvnotmem : v ∉ l.toFinset ∪ r.toFinset := by
      rw [Finset.mem_union]
      rintro (hvl | hvr)
      · exact Nat.lt_irrefl v (hlb v hvl).2
      · have := (hrb v hvr).1; omega
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Tree.toFinset, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hxl | hxr
      · exact ⟨hlov, hvhi⟩
      · have := hlb x hxl; omega
      · have := hrb x hxr; omega
    · simp only [Tree.toFinset, Tree.size, Finset.card_insert_of_notMem hvnotmem,
        Finset.card_union_of_disjoint hdisj, hlc, hrc]
      omega

private lemma isPermKey_imp_exists_perm {k : ℕ} (hk : isPermKey k = true) :
    ∃ σ : Equiv.Perm (Fin 6), permKey σ = k := by
  simp only [isPermKey, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hk
  rcases hk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_lt, h01⟩, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩,
    h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
  have hinj : Function.Injective (digit k) := by
    intro a b hab
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩
    | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => simp [digit] at hab; exact absurd hab h01
    | ⟨0, _⟩, ⟨2, _⟩ => simp [digit] at hab; exact absurd hab h02
    | ⟨0, _⟩, ⟨3, _⟩ => simp [digit] at hab; exact absurd hab h03
    | ⟨0, _⟩, ⟨4, _⟩ => simp [digit] at hab; exact absurd hab h04
    | ⟨0, _⟩, ⟨5, _⟩ => simp [digit] at hab; exact absurd hab h05
    | ⟨1, _⟩, ⟨0, _⟩ => simp [digit] at hab; exact absurd hab.symm h01
    | ⟨1, _⟩, ⟨2, _⟩ => simp [digit] at hab; exact absurd hab h12
    | ⟨1, _⟩, ⟨3, _⟩ => simp [digit] at hab; exact absurd hab h13
    | ⟨1, _⟩, ⟨4, _⟩ => simp [digit] at hab; exact absurd hab h14
    | ⟨1, _⟩, ⟨5, _⟩ => simp [digit] at hab; exact absurd hab h15
    | ⟨2, _⟩, ⟨0, _⟩ => simp [digit] at hab; exact absurd hab.symm h02
    | ⟨2, _⟩, ⟨1, _⟩ => simp [digit] at hab; exact absurd hab.symm h12
    | ⟨2, _⟩, ⟨3, _⟩ => simp [digit] at hab; exact absurd hab h23
    | ⟨2, _⟩, ⟨4, _⟩ => simp [digit] at hab; exact absurd hab h24
    | ⟨2, _⟩, ⟨5, _⟩ => simp [digit] at hab; exact absurd hab h25
    | ⟨3, _⟩, ⟨0, _⟩ => simp [digit] at hab; exact absurd hab.symm h03
    | ⟨3, _⟩, ⟨1, _⟩ => simp [digit] at hab; exact absurd hab.symm h13
    | ⟨3, _⟩, ⟨2, _⟩ => simp [digit] at hab; exact absurd hab.symm h23
    | ⟨3, _⟩, ⟨4, _⟩ => simp [digit] at hab; exact absurd hab h34
    | ⟨3, _⟩, ⟨5, _⟩ => simp [digit] at hab; exact absurd hab h35
    | ⟨4, _⟩, ⟨0, _⟩ => simp [digit] at hab; exact absurd hab.symm h04
    | ⟨4, _⟩, ⟨1, _⟩ => simp [digit] at hab; exact absurd hab.symm h14
    | ⟨4, _⟩, ⟨2, _⟩ => simp [digit] at hab; exact absurd hab.symm h24
    | ⟨4, _⟩, ⟨3, _⟩ => simp [digit] at hab; exact absurd hab.symm h34
    | ⟨4, _⟩, ⟨5, _⟩ => simp [digit] at hab; exact absurd hab h45
    | ⟨5, _⟩, ⟨0, _⟩ => simp [digit] at hab; exact absurd hab.symm h05
    | ⟨5, _⟩, ⟨1, _⟩ => simp [digit] at hab; exact absurd hab.symm h15
    | ⟨5, _⟩, ⟨2, _⟩ => simp [digit] at hab; exact absurd hab.symm h25
    | ⟨5, _⟩, ⟨3, _⟩ => simp [digit] at hab; exact absurd hab.symm h35
    | ⟨5, _⟩, ⟨4, _⟩ => simp [digit] at hab; exact absurd hab.symm h45
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective (digit k) (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, ?_⟩
  simp only [permKey, key, σ, Equiv.ofBijective_apply, digit]
  omega

private def w0 : List (Fin 6) := [
   0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 5, 1, 2, 3, 4, 0, 1, 5, 2, 3, 4, 0, 1,
   2, 5, 3, 4, 0, 2, 1, 5, 3, 4, 0, 2, 5, 1, 3, 4, 0, 2, 5, 3, 1, 4, 0, 2, 5,
   3, 4, 1, 0, 2, 5, 3, 4, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 0, 4, 5, 1, 2, 3, 0,
   4, 1, 5, 2, 3, 0, 4, 1, 2, 5, 3, 0, 4, 1, 2, 3, 5, 0, 4, 1, 2, 3, 0, 5, 4
  ]

private def w1 : List (Fin 6) := [
   1, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 4, 2, 5, 3, 0, 1, 4, 2, 3, 5, 0, 1, 4, 2,
   3, 0, 5, 1, 4, 2, 3, 0, 1, 5, 4, 2, 3, 0, 1, 2, 4, 5, 3, 0, 1, 2, 4, 3, 5,
   0, 1, 2, 4, 3, 0, 5, 1, 2, 4, 3, 0, 1, 5, 2, 4, 3, 0, 1, 2, 5, 4, 3, 0, 2,
   1, 5, 4, 3, 2, 0, 1, 5, 3, 4, 2, 0, 5, 1, 3, 2, 4, 0, 5, 1, 3, 2, 0, 4, 5
  ]

private def w2 : List (Fin 6) := [
   1, 3, 2, 0, 5, 4, 1, 3, 2, 0, 5, 1, 4, 3, 2, 0, 5, 1, 3, 4, 2, 0, 5, 3, 1,
   4, 2, 0, 3, 5, 1, 4, 2, 0, 3, 1, 5, 4, 2, 0, 3, 1, 4, 5, 2, 0, 3, 1, 4, 2,
   5, 0, 3, 1, 4, 2, 0, 5, 3, 4, 1, 2, 0, 3, 5, 4, 1, 2, 0, 3, 4, 5, 1, 2, 0,
   3, 4, 1, 5, 2, 0, 3, 4, 1, 2, 5, 0, 3, 4, 1, 2, 0, 5, 3, 4, 2, 1, 0, 5, 3
  ]

private def w3 : List (Fin 6) := [
   4, 2, 0, 1, 5, 3, 2, 4, 0, 1, 5, 3, 2, 0, 4, 1, 5, 3, 2, 0, 1, 4, 5, 3, 2,
   1, 0, 4, 5, 3, 1, 2, 0, 4, 3, 5, 1, 2, 0, 4, 3, 1, 5, 2, 0, 4, 3, 1, 2, 5,
   0, 4, 3, 1, 2, 0, 5, 4, 3, 1, 2, 0, 4, 5, 3, 1, 0, 2, 4, 5, 3, 1, 0, 4, 2,
   5, 1, 3, 0, 4, 2, 5, 1, 0, 3, 4, 2, 5, 1, 0, 4, 3, 2, 5, 1, 0, 4, 2, 3, 5
  ]

private def w4 : List (Fin 6) := [
   1, 0, 2, 4, 3, 5, 1, 0, 2, 3, 4, 5, 1, 0, 2, 3, 5, 4, 1, 0, 2, 3, 5, 1, 4,
   0, 2, 3, 5, 1, 0, 4, 2, 5, 3, 1, 0, 4, 5, 2, 3, 1, 0, 5, 4, 2, 3, 1, 0, 5,
   2, 4, 3, 1, 0, 5, 2, 3, 4, 1, 0, 5, 2, 3, 1, 4, 0, 5, 2, 3, 1, 0, 4, 5, 3,
   2, 1, 4, 0, 5, 3, 2, 1, 4, 5, 0, 3, 2, 1, 4, 5, 3, 0, 2, 1, 4, 5, 3, 2, 0
  ]

private def w5 : List (Fin 6) := [
   1, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 5, 0, 4, 2, 3, 1, 5, 0, 2, 4, 3, 1, 5,
   0, 2, 3, 4, 1, 5, 0, 2, 3, 1, 4, 5, 0, 2, 3, 1, 5, 4, 0, 2, 3, 1, 5, 0, 4,
   2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4, 2, 0, 1, 3, 5, 2, 4, 0, 1, 3, 5, 2, 0, 4,
   1, 3, 5, 2, 0, 1, 4, 3, 5, 2, 1, 0, 4, 3, 5, 2, 1, 4, 0, 3, 5, 2, 1, 4, 3
  ]

private def w6 : List (Fin 6) := [
   0, 5, 2, 1, 4, 3, 5, 0, 2, 1, 4, 3, 5, 2, 0, 1, 3, 4, 5, 2, 1, 0, 3, 4, 5,
   2, 1, 3, 0, 4, 5, 2, 1, 3, 4, 0, 5, 2, 1, 3, 4, 5, 0, 2, 1, 3, 4, 5, 2, 0,
   1, 3, 5, 4, 2, 1, 0, 3, 5, 4, 2, 1, 3, 0, 5, 4, 2, 1, 3, 5, 0, 4, 2, 1, 5,
   3, 0, 4, 2, 1, 5, 0, 3, 4, 2, 1, 5, 0, 4, 3, 2, 1, 5, 4, 0, 3, 2, 5, 1, 4
  ]

private def w7 : List (Fin 6) := [
   0, 3, 2, 5, 4, 1, 0, 3, 2, 4, 5, 1, 0, 3, 2, 4, 1, 5, 0, 3, 2, 4, 1, 0, 5,
   3, 2, 4, 1, 0, 3, 5, 2, 4, 1, 0, 3, 2, 5, 4, 0, 1, 3, 2, 5, 0, 4, 1, 3, 2,
   5, 0, 1, 4, 3, 2, 5, 0, 1, 3, 4, 2, 5, 0, 1, 3, 2, 4, 5, 0, 1, 3, 2, 5, 4,
   0, 3, 1, 2, 4, 5, 0, 3, 1, 2, 4, 0, 5, 3, 1, 2, 4, 0, 3, 5, 1, 2, 4, 0, 3
  ]

private def w8 : List (Fin 6) := [
   1, 5, 2, 4, 0, 3, 1, 2, 5, 4, 0, 3, 2, 1, 5, 4, 3, 0, 2, 5, 1, 4, 3, 0, 2,
   5, 4, 1, 3, 0, 2, 4, 5, 1, 3, 0, 2, 4, 1, 5, 3, 0, 2, 4, 1, 3, 5, 0, 2, 4,
   1, 3, 0, 5, 2, 4, 1, 3, 0, 2, 5, 4, 3, 1, 0, 2, 5, 4, 3, 0, 1, 2
  ]

private def wList : List (Fin 6) :=
  w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8

private def s0 : List (Fin 6) := w0
private def s1 : List (Fin 6) := w0.drop 95 ++ w1
private def s2 : List (Fin 6) := w1.drop 95 ++ w2
private def s3 : List (Fin 6) := w2.drop 95 ++ w3
private def s4 : List (Fin 6) := w3.drop 95 ++ w4
private def s5 : List (Fin 6) := w4.drop 95 ++ w5
private def s6 : List (Fin 6) := w5.drop 95 ++ w6
private def s7 : List (Fin 6) := w6.drop 95 ++ w7
private def s8 : List (Fin 6) := w7.drop 95 ++ w8

private def permTree : Tree :=
  buildAll s0 s1 s2 s3 s4 s5 s6 s7 s8

set_option maxRecDepth 4096 in
private lemma permTree_size : permTree.size = 720 := by decide

set_option maxRecDepth 4096 in
private lemma permTree_isBST : permTree.isBST 0 46656 = true := by decide

private lemma wList_length : wList.length = 872 := by
  simp only [wList, List.length_append]
  have h0 : w0.length = 100 := by decide
  have h1 : w1.length = 100 := by decide
  have h2 : w2.length = 100 := by decide
  have h3 : w3.length = 100 := by decide
  have h4 : w4.length = 100 := by decide
  have h5 : w5.length = 100 := by decide
  have h6 : w6.length = 100 := by decide
  have h7 : w7.length = 100 := by decide
  have h8 : w8.length = 72 := by decide
  omega

private lemma infix_step {a b c d : List (Fin 6)} (n : ℕ) :
    (b.drop n ++ c) <:+: (a ++ b ++ c ++ d) := by
  refine ⟨a ++ b.take n, d, ?_⟩
  simp only [List.append_assoc]
  rw [← List.append_assoc (b.take n) (b.drop n), List.take_append_drop]

private lemma s0_infix : s0 <:+: wList :=
  ⟨[], w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8, by simp [s0, wList, List.append_assoc]⟩

private lemma s1_infix : s1 <:+: wList := by
  have h := infix_step (a := []) (b := w0) (c := w1) (d := w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8) 95
  simpa [s1, wList, List.append_assoc] using h

private lemma s2_infix : s2 <:+: wList := by
  have h := infix_step (a := w0) (b := w1) (c := w2) (d := w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8) 95
  simpa [s2, wList, List.append_assoc] using h

private lemma s3_infix : s3 <:+: wList := by
  have h := infix_step (a := w0 ++ w1) (b := w2) (c := w3) (d := w4 ++ w5 ++ w6 ++ w7 ++ w8) 95
  simpa [s3, wList, List.append_assoc] using h

private lemma s4_infix : s4 <:+: wList := by
  have h := infix_step (a := w0 ++ w1 ++ w2) (b := w3) (c := w4) (d := w5 ++ w6 ++ w7 ++ w8) 95
  simpa [s4, wList, List.append_assoc] using h

private lemma s5_infix : s5 <:+: wList := by
  have h := infix_step (a := w0 ++ w1 ++ w2 ++ w3) (b := w4) (c := w5) (d := w6 ++ w7 ++ w8) 95
  simpa [s5, wList, List.append_assoc] using h

private lemma s6_infix : s6 <:+: wList := by
  have h := infix_step (a := w0 ++ w1 ++ w2 ++ w3 ++ w4) (b := w5) (c := w6) (d := w7 ++ w8) 95
  simpa [s6, wList, List.append_assoc] using h

private lemma s7_infix : s7 <:+: wList := by
  have h := infix_step (a := w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5) (b := w6) (c := w7) (d := w8) 95
  simpa [s7, wList, List.append_assoc] using h

private lemma s8_infix : s8 <:+: wList := by
  have h := infix_step (a := w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6) (b := w7) (c := w8) (d := []) 95
  simpa [s8, wList, List.append_assoc] using h

private lemma isSuperperm_of_buildAll {l a0 a1 a2 a3 a4 a5 a6 a7 a8 : List (Fin 6)}
    (hsize : (buildAll a0 a1 a2 a3 a4 a5 a6 a7 a8).size = 720)
    (hbst : (buildAll a0 a1 a2 a3 a4 a5 a6 a7 a8).isBST 0 46656 = true)
    (hi0 : a0 <:+: l) (hi1 : a1 <:+: l) (hi2 : a2 <:+: l)
    (hi3 : a3 <:+: l) (hi4 : a4 <:+: l) (hi5 : a5 <:+: l)
    (hi6 : a6 <:+: l) (hi7 : a7 <:+: l) (hi8 : a8 <:+: l) :
    IsSuperperm 6 l := by
  let S : Finset ℕ := (buildAll a0 a1 a2 a3 a4 a5 a6 a7 a8).toFinset
  have hScard : S.card = 720 := by
    rw [(isBST_bounds_and_card hbst).2, hsize]
  have hsub : S ⊆ Finset.univ.image permKey := by
    intro k hk
    have hpk : isPermKey k = true := (mem_buildAll hk).1
    obtain ⟨σ, rfl⟩ := isPermKey_imp_exists_perm hpk
    exact Finset.mem_image_of_mem permKey (Finset.mem_univ σ)
  have hcard_le : (Finset.univ.image permKey).card ≤ S.card := by
    calc (Finset.univ.image permKey).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin 6))).card := Finset.card_image_le
      _ = Fintype.card (Equiv.Perm (Fin 6)) := Finset.card_univ
      _ = Nat.factorial 6 := Fintype.card_perm
      _ = 720 := by decide
      _ = S.card := hScard.symm
  have hSeq : S = Finset.univ.image permKey :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  intro σ
  have hmemS : permKey σ ∈ S := by
    rw [hSeq]
    exact Finset.mem_image_of_mem permKey (Finset.mem_univ σ)
  rcases (mem_buildAll hmemS).2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact mem_windowKeys_infix hi0 h0
  · exact mem_windowKeys_infix hi1 h1
  · exact mem_windowKeys_infix hi2 h2
  · exact mem_windowKeys_infix hi3 h3
  · exact mem_windowKeys_infix hi4 h4
  · exact mem_windowKeys_infix hi5 h5
  · exact mem_windowKeys_infix hi6 h6
  · exact mem_windowKeys_infix hi7 h7
  · exact mem_windowKeys_infix hi8 h8

private lemma wList_isSuperperm : IsSuperperm 6 wList :=
  isSuperperm_of_buildAll permTree_size permTree_isBST
    s0_infix s1_infix s2_infix s3_infix s4_infix s5_infix s6_infix s7_infix s8_infix

private lemma a007489_six : a007489 6 = 873 := by decide

end OMA.S_oeis_a180632

/-- Disproof of the OEIS A180632 conjecture: at `n = 6`, there exists a superpermutation
of length `872 < 873 = A007489(6)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a180632.main) := by
  intro h
  have hle := (h 6 (by omega)).2 OMA.S_oeis_a180632.wList OMA.S_oeis_a180632.wList_isSuperperm
  rw [OMA.S_oeis_a180632.a007489_six, OMA.S_oeis_a180632.wList_length] at hle
  omega
