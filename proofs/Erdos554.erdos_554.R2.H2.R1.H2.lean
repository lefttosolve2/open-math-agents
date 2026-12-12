import OMAReductions.R_Erdos554_erdos_554_R2_H2_R1

-- Credit: @billylubanski

/-
# Supermultiplicativity of the maximum order of a colouring without a monochromatic triangle

Only the finite Ramsey existence argument is adapted from @Genbox (open-math-agents
PR #633), via the credited wiki declarations below. The product construction uses
disjoint palettes for edges between and within fibres.
-/

open SimpleGraph Finset

namespace OMA.TriangleBlock554
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos554.erdos_554.variants.jenssen_skokan.R1.H2.lean#L13-L41 (via LTS Wiki)
private theorem finiteMulticolorClique (t k : ℕ) : ∃ N : ℕ,
    ∀ {m : ℕ} (c : Finset (Fin m) → Fin (k + 1)) (V : Finset (Fin m)), N ≤ V.card →
      ∃ i : Fin (k + 1), ∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 2 → c e = i := by
  classical
  induction k with
  | zero =>
    refine ⟨t, fun c V hV ↦ ?_⟩
    obtain ⟨S, hSV, hS⟩ := Finset.exists_subset_card_eq hV
    refine ⟨0, S, hSV, hS, fun e he hcard ↦ Fin.ext ?_⟩
    have := (c e).isLt
    change (c e).val = 0
    omega
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨(N + t).choose N, fun c V hV ↦ ?_⟩
    let isLast (e : Finset _) := decide ((c e).val = k + 1)
    rcases Combinatorics.Diagonal.hasRamseyProperty_choose N t isLast V hV with
      ⟨U, hUV, hU, hu⟩ | ⟨S, hSV, hS, hs⟩
    · let lowColor (e : Finset _) : Fin (k + 1) :=
        if h : (c e).val < k + 1 then ⟨(c e).val, h⟩ else 0
      obtain ⟨i, S, hSU, hS, hs⟩ := hN lowColor U hU.ge
      refine ⟨i.castSucc, S, hSU.trans hUV, hS, fun e he hcard ↦ ?_⟩
      have hlast : (c e).val ≠ k + 1 := of_decide_eq_false (hu e (he.trans hSU) hcard)
      have hlt := (c e).isLt
      have hlow : (c e).val < k + 1 := by omega
      apply Fin.ext
      simpa only [lowColor, dif_pos hlow, Fin.val_castSucc] using congrArg Fin.val (hs e he hcard)
    · refine ⟨Fin.last (k + 1), S, hSV, hS, fun e he hcard ↦ Fin.ext ?_⟩
      exact of_decide_eq_true (hs e he hcard)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos554.erdos_554.variants.jenssen_skokan.R1.H2.lean#L43-L47 (via LTS Wiki)
private noncomputable def cliqueEdgeColor {m k : ℕ} (C : TopEdgeLabeling (Fin m) (Fin (k + 1)))
    (s : Finset (Fin m)) : Fin (k + 1) :=
  if hs : s.Nonempty then
    if h : s.min' hs ≠ s.max' hs then C.get (s.min' hs) (s.max' hs) h else 0
  else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos554.erdos_554.variants.jenssen_skokan.R1.H2.lean#L49-L58 (via LTS Wiki)
private theorem cliqueEdgeColor_pair {m k : ℕ} (C : TopEdgeLabeling (Fin m) (Fin (k + 1)))
    {x y : Fin m} (h : x ≠ y) : cliqueEdgeColor C {x, y} = C.get x y h := by
  classical
  unfold cliqueEdgeColor
  rw [dif_pos (Finset.insert_nonempty _ _)]
  by_cases hxy : x ≤ y
  · simp [min_eq_left hxy, max_eq_right hxy, h]
  · have hyx : y ≤ x := le_of_not_ge hxy
    simpa [Finset.min'_pair, Finset.max'_pair, min_eq_right hyx, max_eq_left hyx, h.symm] using
      (EdgeLabeling.get_comm (C := C) x y h.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos554.erdos_554.variants.jenssen_skokan.R1.H2.lean#L60-L76 (via LTS Wiki)
private theorem triangleRamseyFinite (k : ℕ) :
    {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin (k + 1)),
      ∃ i, (completeGraph (Fin 3)).IsContained (C.labelGraph i)}.Nonempty := by
  obtain ⟨N, hN⟩ := finiteMulticolorClique 3 k
  refine ⟨N, fun C ↦ ?_⟩
  obtain ⟨i, S, _, hS, hs⟩ := hN (cliqueEdgeColor C) Finset.univ (by simp)
  let f : Fin 3 ≃ S := Fintype.equivOfCardEq (by simpa using hS.symm)
  refine ⟨i, (isContained_iff_exists_le_comap).mpr ⟨f.toEmbedding.trans
    (Function.Embedding.subtype _), fun v w hvw ↦ ?_⟩⟩
  rw [comap_adj, TopEdgeLabeling.labelGraph_adj]
  change ∃ h : (f v).val ≠ (f w).val, C.get (f v).val (f w).val h = i
  have hne : (f v).val ≠ (f w).val :=
    fun h ↦ hvw.ne (f.injective (Subtype.ext h))
  refine ⟨hne, ?_⟩
  rw [← cliqueEdgeColor_pair C hne]
  exact hs _ (Finset.insert_subset (f v).property (Finset.singleton_subset_iff.mpr (f w).property))
    (Finset.card_pair hne)

private abbrev Tri := completeGraph (Fin 3)

private def Free {V K : Type} (C : TopEdgeLabeling V K) : Prop :=
  ∀ i : K, ∀ x y z : V, (C.labelGraph i).Adj x y →
    (C.labelGraph i).Adj x z → (C.labelGraph i).Adj y z → False

private theorem below {k m : ℕ} (hk : 1 ≤ k) (C : TopEdgeLabeling (Fin m) (Fin k))
    (hC : Free C) : m < multicolourGraphRamsey k Tri := by
  obtain ⟨k, rfl⟩ : ∃ a : ℕ, k = a + 1 := ⟨k - 1, by omega⟩
  by_contra! h
  let e := Fin.castLEEmb h
  obtain ⟨i, hi⟩ := Nat.sInf_mem (triangleRamseyFinite k) (C.pullback e)
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hi
  have edge (a b : Fin 3) (hab : a ≠ b) : (C.labelGraph i).Adj (e (f a)) (e (f b)) := by
    have he : ((C.pullback e).labelGraph i).Adj (f a) (f b) := hf hab
    obtain ⟨hne, heq⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp he
    exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨e.injective.ne hne, heq⟩
  exact hC i _ _ _ (edge 0 1 (by decide)) (edge 0 2 (by decide)) (edge 1 2 (by decide))

private theorem two_le (k : ℕ) (hk : 1 ≤ k) : 2 ≤ multicolourGraphRamsey k Tri := by
  apply below hk (m := 1) (fun _ => ⟨0, hk⟩)
  intro i x y z h
  exact (h.ne (Subsingleton.elim _ _)).elim

private theorem extremal (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin (multicolourGraphRamsey k Tri - 1)) (Fin k), Free C := by
  have hlt : multicolourGraphRamsey k Tri - 1 < multicolourGraphRamsey k Tri := by
    have := two_le k hk
    omega
  by_contra! hC
  apply (not_le_of_gt hlt)
  apply Nat.sInf_le
  intro C
  have hc := hC C
  unfold Free at hc
  push Not at hc
  obtain ⟨i,x,y,z,hxy,hxz,hyz,_⟩ := hc
  exact ⟨i, (not_cliqueFree_iff_top_isContained 3).mp
    (fun h => h {x,y,z} (is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩))⟩

private theorem product {m n d j : ℕ}
    (A : TopEdgeLabeling (Fin m) (Fin d)) (B : TopEdgeLabeling (Fin n) (Fin j))
    (ha : Free A) (hb : Free B) :
    ∃ C : TopEdgeLabeling (Fin (m*n)) (Fin (d+j)), Free C := by
  let f : Fin (m*n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let g : Fin d ⊕ Fin j ≃ Fin (d+j) := finSumFinEquiv
  let color (x y : Fin (m*n)) (h : x ≠ y) :=
    if h₁ : (f x).1 = (f y).1 then
      Sum.inr (B.get (f x).2 (f y).2 (fun he => h (f.injective (Prod.ext h₁ he))))
    else Sum.inl (A.get (f x).1 (f y).1 h₁)
  have hs (x y : Fin (m*n)) (h : x ≠ y) : color y x h.symm = color x y h := by
    by_cases he : (f x).1 = (f y).1
    · simp only [color, dif_pos he, dif_pos he.symm]
      exact congrArg Sum.inr (EdgeLabeling.get_comm _ _ _)
    · simp only [color, dif_neg he, dif_neg (Ne.symm he)]
      exact congrArg Sum.inl (EdgeLabeling.get_comm _ _ _)
  let C : TopEdgeLabeling (Fin (m*n)) (Fin (d+j)) :=
    EdgeLabeling.mk (fun x y h => g (color x y h)) (fun x y h => congrArg g (hs x y h))
  refine ⟨C, ?_⟩
  intro i x y z hxy hxz hyz
  obtain ⟨c, rfl⟩ := g.surjective i
  have hh (u v : Fin (m*n)) (h : (C.labelGraph (g c)).Adj u v) :
      ∃ hne : u ≠ v, color u v hne = c := by
    obtain ⟨hne, he⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp h
    exact ⟨hne, g.injective he⟩
  cases c with
  | inl a =>
    have project (u v : Fin (m*n)) (h : (C.labelGraph (g (.inl a))).Adj u v) :
        (A.labelGraph a).Adj (f u).1 (f v).1 := by
      obtain ⟨hne, he⟩ := hh u v h
      unfold color at he
      split at he
      · contradiction
      · exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨by assumption, Sum.inl.inj he⟩
    exact ha a _ _ _ (project x y hxy) (project x z hxz) (project y z hyz)
  | inr b =>
    have project (u v : Fin (m*n)) (h : (C.labelGraph (g (.inr b))).Adj u v) :
        (B.labelGraph b).Adj (f u).2 (f v).2 := by
      obtain ⟨hne, he⟩ := hh u v h
      unfold color at he
      split at he
      · rename_i h₁
        exact (TopEdgeLabeling.labelGraph_adj _ _).mpr
          ⟨fun h₂ => hne (f.injective (Prod.ext h₁ h₂)), Sum.inr.inj he⟩
      · contradiction
    exact hb b _ _ _ (project x y hxy) (project x z hxz) (project y z hyz)

theorem blocks : OMA.R_Erdos554_erdos_554_R2_H2_R1.H2 := by
  intro d j hd hj
  obtain ⟨A, ha⟩ := extremal d hd
  obtain ⟨B, hb⟩ := extremal j hj
  obtain ⟨C, hc⟩ := product A B ha hb
  exact ⟨two_le d hd, Nat.le_sub_of_add_le (below (by omega) C hc)⟩

end OMA.TriangleBlock554

theorem OMA.solution : OMA.R_Erdos554_erdos_554_R2_H2_R1.H2 := OMA.TriangleBlock554.blocks
