import OMAStatements.S_opg_extremal_problem_on_the_number_of_tree_endomorphism
import Mathlib

-- Credit: @carterleffen

/-!
# Extremal problem on the number of tree endomorphisms

Proof of Zhicong Lin's conjecture (proved by P. Csikvari and Z. Lin,
Graph homomorphisms between trees, Electron. J. Combin. 21(4), 2014, P4.9):
among all trees on `n` vertices, the path `pathGraph n` minimizes the number
of endomorphisms and the star `starGraph n` maximizes it.

Architecture:
1. Section 0: Small cases (`n <= 2`), rooted homomorphism counts `homAt`,
   and exact formulas for homomorphisms from `starGraph`.
2. Section 1: Tree structural utilities, degree/leaf identities, branch
   extraction `branchSet`, and path/spider graph classifications.
3. Section 2: Inductive rooted tree type `RTree` and its bridge to `SimpleGraph.IsTree`.
4. Section 3: Upper bound `Hom(T, T) <= Hom(S_n, T) <= Hom(S_n, S_n)` via a
   Young-inequality induction on `RTree` (Sidorenko's theorem) and a binomial degree bound.
5. Section 4: Lower bound part 1 `Hom(P_n, P_n) <= Hom(T, P_n)` via symmetric unimodality
   and dominance on even paths, reverse Kelmans-Csikvari leaf induction, and the
   path average identity for odd `n`.
6. Section 5: Lower bound part 2 `Hom(T, P_n) <= Hom(T, T)` via a symmetric-flux
   Markov chain entropy lower bound on `RTree` (handling all trees with at least 4 leaves
   in two clean cases) and unified walk domination for 3-leaf spiders.
7. Section 6: Final assembly proving the main theorem.
-/

namespace TreeEndoProof

open SimpleGraph Finset

abbrev starG (n : ℕ) : SimpleGraph (Fin n) :=
  OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.starGraph n

-- === Section 0: Small cases, homAt, starG, and pathGraph basics ===

lemma adj_symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u :=
  (G.adj_comm u v).mp h

lemma finite_hom {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Finite (G →g H) :=
  Finite.of_injective (fun f => (f : V → W)) DFunLike.coe_injective

noncomputable def homAt {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) : ℕ :=
  Nat.card { f : G →g H // f r = w }

lemma card_hom_eq_sum_homAt {V W : Type*} [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : V) :
    Nat.card (G →g H) = ∑ w : W, homAt G H r w := by
  have : Finite (G →g H) := finite_hom G H
  let e : (G →g H) ≃ Σ w : W, { f : G →g H // f r = w } :=
    { toFun := fun f => ⟨f r, ⟨f, rfl⟩⟩
      invFun := fun ⟨_, ⟨f, _⟩⟩ => f
      left_inv := fun _ => rfl
      right_inv := fun ⟨w, ⟨f, hf⟩⟩ => by subst hf; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rfl

lemma card_hom_congr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    Nat.card (G₁ →g H₁) = Nat.card (G₂ →g H₂) := by
  let e : (G₁ →g H₁) ≃ (G₂ →g H₂) :=
    { toFun := fun f => (e₂.toHom.comp f).comp e₁.symm.toHom
      invFun := fun g => (e₂.symm.toHom.comp g).comp e₁.toHom
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  exact Nat.card_congr e

lemma homAt_congr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) (r : V₁) (w : W₁) :
    homAt G₁ H₁ r w = homAt G₂ H₂ (e₁ r) (e₂ w) := by
  let e : { f : G₁ →g H₁ // f r = w } ≃ { g : G₂ →g H₂ // g (e₁ r) = e₂ w } :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨(e₂.toHom.comp f).comp e₁.symm.toHom, by simp [hf]⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨(e₂.symm.toHom.comp g).comp e₁.toHom, by simp [hg]⟩
      left_inv := fun ⟨f, _⟩ => by ext x; simp
      right_inv := fun ⟨g, _⟩ => by ext x; simp }
  exact Nat.card_congr e

lemma starG_adj_iff (n : ℕ) (x y : Fin n) :
    (starG n).Adj x y ↔ x ≠ y ∧ ((x : ℕ) = 0 ∨ (y : ℕ) = 0) := by
  simp only [starG, OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.starGraph,
    SimpleGraph.fromRel_adj]
  tauto

lemma starG_degree_zero (n : ℕ) (hn : 1 ≤ n) [DecidableRel (starG n).Adj] :
    (starG n).degree ⟨0, hn⟩ = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (starG n).neighborFinset ⟨0, hn⟩ = Finset.univ.erase ⟨0, hn⟩ := by
    ext x
    simp only [mem_neighborFinset, starG_adj_iff, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨hne, _⟩; exact hne.symm
    · intro hne; exact ⟨hne.symm, Or.inl trivial⟩
  rw [hsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

lemma starG_degree_pos (n : ℕ) {x : Fin n} (hx : 0 < (x : ℕ))
    [DecidableRel (starG n).Adj] :
    (starG n).degree x = 1 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (starG n).neighborFinset x = {⟨0, hn⟩} := by
    ext y
    simp only [mem_neighborFinset, starG_adj_iff, mem_singleton]
    constructor
    · rintro ⟨_, h0⟩
      rcases h0 with hx0 | hy0
      · omega
      · exact Fin.ext hy0
    · rintro rfl
      refine ⟨?_, Or.inr rfl⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
  rw [hsub, card_singleton]

lemma card_hom_starG {W : Type*} [Fintype W]
    (n : ℕ) (hn : 1 ≤ n) (H : SimpleGraph W) [DecidableRel H.Adj] :
    Nat.card (starG n →g H) = ∑ w : W, (H.degree w) ^ (n - 1) := by
  let z : Fin n := ⟨0, hn⟩
  let e : (starG n →g H) ≃ Σ w : W, ({ x : Fin n // x ≠ z } → { u : W // H.Adj w u }) :=
    { toFun := fun f => ⟨f z, fun ⟨x, hx⟩ =>
        ⟨f x, f.map_rel ((starG_adj_iff n z x).2 ⟨hx.symm, Or.inl rfl⟩)⟩⟩
      invFun := fun ⟨w, g⟩ =>
        { toFun := fun x => if hx : x = z then w else (g ⟨x, hx⟩).1
          map_rel' := by
            intro x y hxy
            rw [starG_adj_iff] at hxy
            rcases hxy with ⟨hne, hx0 | hy0⟩
            · have hxz : x = z := Fin.ext hx0
              have hyz : y ≠ z := fun h => hne (hxz.trans h.symm)
              simp only [hxz, ↓reduceDIte, hyz]
              exact (g ⟨y, hyz⟩).2
            · have hyz : y = z := Fin.ext hy0
              have hxz : x ≠ z := fun h => hne (h.trans hyz.symm)
              simp only [hxz, ↓reduceDIte, hyz]
              exact adj_symm (g ⟨x, hxz⟩).2 }
      left_inv := fun f => by
        ext x
        by_cases hx : x = z
        · subst hx; simp
        · simp [hx]
      right_inv := fun ⟨w, g⟩ => by
        ext
        · simp
        · apply heq_of_eq
          ext ⟨x, hx⟩
          simp [hx] }
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Nat.card_fun]
  have h1 : Nat.card { u : W // H.Adj w u } = H.degree w := by
    rw [Nat.card_eq_fintype_card]
    exact SimpleGraph.card_neighborSet_eq_degree (G := H) (v := w)
  have h2 : Nat.card { x : Fin n // x ≠ z } = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  rw [h1, h2]

lemma card_hom_starG_starG (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (starG n →g starG n) = (n - 1) ^ (n - 1) + (n - 1) := by
  classical
  rw [card_hom_starG n (by omega) (starG n)]
  let z : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ z)]
  rw [starG_degree_zero n (by omega)]
  have hsum : ∑ w ∈ Finset.univ.erase z, ((starG n).degree w) ^ (n - 1) = n - 1 := by
    have hconst : ∀ w ∈ Finset.univ.erase z, ((starG n).degree w) ^ (n - 1) = 1 := by
      intro w hw
      have hne : w ≠ z := (mem_erase.mp hw).1
      have hpos : 0 < (w : ℕ) := by
        by_contra h0
        apply hne
        apply Fin.ext
        dsimp [z]
        omega
      rw [starG_degree_pos n hpos, one_pow]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
      card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
  rw [hsum]

lemma pathGraph_degree_zero (n : ℕ) (hn : 2 ≤ n) [DecidableRel (pathGraph n).Adj] :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff]
    omega
  rw [hsub, card_singleton]

lemma pathGraph_degree_last (n : ℕ) (hn : 2 ≤ n) [DecidableRel (pathGraph n).Adj] :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff]
    omega
  rw [hsub, card_singleton]

lemma pathGraph_degree_mid (n : ℕ) {i : Fin n} (h0 : 0 < (i : ℕ)) (h1 : (i : ℕ) + 1 < n)
    [DecidableRel (pathGraph n).Adj] :
    (pathGraph n).degree i = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : Fin n := ⟨i.1 - 1, by omega⟩
  let b : Fin n := ⟨i.1 + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hsub : (pathGraph n).neighborFinset i = {a, b} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, mem_insert, mem_singleton, Fin.ext_iff, a, b]
    omega
  rw [hsub, card_pair hab]

lemma card_hom_starG_pathGraph (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Nat.card (starG m →g pathGraph n) = (n - 2) * 2 ^ (m - 1) + 2 := by
  classical
  rw [card_hom_starG m (by omega) (pathGraph n)]
  let z : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hzl : z ≠ l := by intro h; have := congrArg Fin.val h; dsimp [z, l] at this; omega
  rw [← Finset.add_sum_erase _ _ (mem_univ z)]
  have hl_mem : l ∈ Finset.univ.erase z := mem_erase.mpr ⟨hzl.symm, mem_univ l⟩
  rw [← Finset.add_sum_erase _ _ hl_mem]
  rw [pathGraph_degree_zero n hn, pathGraph_degree_last n hn, one_pow]
  have hmid : ∑ w ∈ (Finset.univ.erase z).erase l, ((pathGraph n).degree w) ^ (m - 1) =
      (n - 2) * 2 ^ (m - 1) := by
    have hconst : ∀ w ∈ (Finset.univ.erase z).erase l,
        ((pathGraph n).degree w) ^ (m - 1) = 2 ^ (m - 1) := by
      intro w hw
      have hwl : w ≠ l := (mem_erase.mp hw).1
      have hwz : w ≠ z := (mem_erase.mp (mem_erase.mp hw).2).1
      have h0 : 0 < (w : ℕ) := by
        by_contra h
        apply hwz
        apply Fin.ext
        dsimp [z]
        omega
      have h1 : (w : ℕ) + 1 < n := by
        by_contra h
        apply hwl
        apply Fin.ext
        dsimp [l]
        omega
      rw [pathGraph_degree_mid n h0 h1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      card_erase_of_mem hl_mem, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
    have : n - 1 - 1 = n - 2 := by omega
    rw [this]
  rw [hmid]
  ring

lemma main_of_le_two (n : ℕ) (hn : n ≤ 2) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    Nat.card (pathGraph n →g pathGraph n) ≤ Nat.card (T →g T) ∧
      Nat.card (T →g T) ≤ Nat.card (starG n →g starG n) := by
  match n with
  | 0 =>
    exact Fin.elim0 hT.connected.nonempty.some
  | 1 =>
    have hTp : T = pathGraph 1 := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
    have hTs : T = starG 1 := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
    constructor
    · rw [hTp]
    · rw [hTs]
  | 2 =>
    have hadj01 : T.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      obtain ⟨p⟩ := hT.connected ⟨0, by omega⟩ ⟨1, by omega⟩
      cases p with
      | @cons _ u _ h _ =>
        have hu : u = ⟨1, by omega⟩ := by
          have hne : (⟨0, by omega⟩ : Fin 2) ≠ u := T.ne_of_adj h
          have hval : u.1 ≠ 0 := fun hv => hne (Fin.ext hv.symm)
          have hlt := u.2
          exact Fin.ext (by dsimp; omega)
        rwa [hu] at h
    have hTp : T = pathGraph 2 := by
      ext x y
      simp only [pathGraph_adj]
      fin_cases x <;> fin_cases y
      · simp
      · simpa using hadj01
      · simpa using adj_symm hadj01
      · simp
    have hTs : T = starG 2 := by
      ext x y
      simp only [starG_adj_iff]
      fin_cases x <;> fin_cases y
      · simp
      · simpa using hadj01
      · simpa using adj_symm hadj01
      · simp
    constructor
    · rw [hTp]
    · rw [hTs]

-- === Section 1: Tree structural utilities ===

lemma tree_sum_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := by
    have := hT.card_edgeFinset
    omega
  omega

lemma tree_pos_degree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) (v : V) : 1 ≤ T.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ h _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr h⟩

lemma tree_leaf_count_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) :
    (Finset.univ.filter fun v => T.degree v = 1).card =
      2 + ∑ v ∈ Finset.univ.filter (fun v => 3 ≤ T.degree v), (T.degree v - 2) := by
  have hpt : ∀ v : V,
      T.degree v + (if T.degree v = 1 then 1 else 0) =
        2 + (if 3 ≤ T.degree v then T.degree v - 2 else 0) := by
    intro v
    have h1 := tree_pos_degree T hT hn v
    split_ifs <;> omega
  have hsum : ∑ v : V, (T.degree v + (if T.degree v = 1 then 1 else 0)) =
      ∑ v : V, (2 + (if 3 ≤ T.degree v then T.degree v - 2 else 0)) :=
    Finset.sum_congr rfl (fun v _ => hpt v)
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ] at hsum
  rw [tree_sum_degrees T hT] at hsum
  omega

noncomputable def treePath {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    T.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma treePath_isPath {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    (treePath T hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma eq_treePath_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p = treePath T hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

lemma tree_not_all_neighbors_leaves {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    {v : V} (hv : T.degree v + 2 ≤ Fintype.card V) :
    (T.neighborFinset v |>.filter fun u => T.degree u = 1).card + 1 ≤ T.degree v := by
  by_contra hlt
  have hall : ∀ u ∈ T.neighborFinset v, T.degree u = 1 := by
    have hle : (T.neighborFinset v |>.filter fun u => T.degree u = 1).card ≤
        (T.neighborFinset v).card := Finset.card_filter_le _ _
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have heq : (T.neighborFinset v |>.filter fun u => T.degree u = 1).card =
        (T.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    have hsub : (T.neighborFinset v).filter (fun u => T.degree u = 1) = T.neighborFinset v :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq heq.symm)
    intro u hu
    rw [← hsub] at hu
    exact (Finset.mem_filter.mp hu).2
  have hcard_ins : (insert v (T.neighborFinset v)).card < Fintype.card V := by
    have : (insert v (T.neighborFinset v)).card ≤ (T.neighborFinset v).card + 1 :=
      Finset.card_insert_le _ _
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  have hne_univ : insert v (T.neighborFinset v) ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hcard_ins
    omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ insert v (T.neighborFinset v) := by
    by_contra h
    push Not at h
    apply hne_univ
    ext x; simp [h x]
  have hwv : w ≠ v := fun h => by subst h; exact hw (Finset.mem_insert_self _ _)
  have hwN : w ∉ T.neighborFinset v := fun h => hw (Finset.mem_insert_of_mem h)
  let p := treePath T hT v w
  have hp : p.IsPath := treePath_isPath T hT v w
  cases hpeq : p with
  | nil => exact hwv rfl
  | @cons _ u _ h1 q =>
    have huN : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr h1
    have hwu : w ≠ u := fun h => hwN (h ▸ huN)
    cases hqeq : q with
    | nil => exact hwu rfl
    | @cons _ y _ h2 q' =>
      have hdu : T.degree u = 1 := hall u huN
      have hy_eq : y = v := by
        have hvN : v ∈ T.neighborFinset u := (T.mem_neighborFinset u v).mpr (adj_symm h1)
        have hyN : y ∈ T.neighborFinset u := (T.mem_neighborFinset u y).mpr h2
        have hcard1 : (T.neighborFinset u).card = 1 := by
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        rw [ha, Finset.mem_singleton] at hvN hyN
        exact hyN.trans hvN.symm
      subst hy_eq
      rw [hpeq, hqeq] at hp
      have hnodup := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
      exact hnodup.1 (Or.inr (Walk.start_mem_support q'))

lemma tree_no_adj_leaves {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) {u v : V} (h : T.Adj u v) (hu : T.degree u = 1) :
    T.degree v ≠ 1 := by
  intro hv
  have hle := tree_not_all_neighbors_leaves T hT (v := u) (by omega)
  have hmem : v ∈ (T.neighborFinset u).filter (fun w => T.degree w = 1) :=
    Finset.mem_filter.mpr ⟨(T.mem_neighborFinset u v).mpr h, hv⟩
  have hpos : 1 ≤ ((T.neighborFinset u).filter (fun w => T.degree w = 1)).card :=
    Finset.card_pos.mpr ⟨v, hmem⟩
  omega

lemma tree_degree_two_le_one_leaf_nbr {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 4 ≤ Fintype.card V) {v : V} (hv : T.degree v = 2) :
    (T.neighborFinset v |>.filter fun u => T.degree u = 1).card ≤ 1 := by
  have := tree_not_all_neighbors_leaves T hT (v := v) (by omega)
  omega

lemma tree_degree_three_le_two_leaf_nbr {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 5 ≤ Fintype.card V) {v : V} (hv : T.degree v = 3) :
    (T.neighborFinset v |>.filter fun u => T.degree u = 1).card ≤ 2 := by
  have := tree_not_all_neighbors_leaves T hT (v := v) (by omega)
  omega

-- --- Branch extraction on trees ---

noncomputable def branchSet {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r c : V) : Finset V :=
  Finset.univ.filter fun v => c ∈ (treePath T hT r v).support

lemma mem_branchSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r c v : V) :
    v ∈ branchSet T hT r c ↔ c ∈ (treePath T hT r v).support := by
  simp [branchSet]

lemma mem_branchSet_iff_not_mem_path {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) (v : V) :
    v ∈ branchSet T hT r c ↔ r ∉ (treePath T hT c v).support := by
  rw [mem_branchSet_iff]
  constructor
  · intro hc
    let p := treePath T hT r v
    have hp : p.IsPath := treePath_isPath T hT r v
    let q := p.dropUntil c hc
    have hq_path : q.IsPath := hp.dropUntil hc
    have hq_eq : q = treePath T hT c v := eq_treePath_of_isPath hT hq_path
    rw [← hq_eq]
    intro hr
    have hrc_ne : r ≠ c := T.ne_of_adj hrc
    have hspec := SimpleGraph.Walk.take_spec p hc
    have hnodup := hp.support_nodup
    rw [← hspec, SimpleGraph.Walk.support_append] at hnodup
    have hr_take : r ∈ (p.takeUntil c hc).support := Walk.start_mem_support _
    have hr_tail : r ∈ (p.dropUntil c hc).support.tail := by
      have hcons : c :: q.support.tail = q.support := Walk.cons_tail_support q
      rw [← hcons, List.mem_cons] at hr
      rcases hr with rfl | htail
      · exact absurd rfl hrc_ne
      · exact htail
    exact (List.disjoint_of_nodup_append hnodup) hr_take hr_tail
  · intro hr
    have hcons_path : (Walk.cons hrc (treePath T hT c v)).IsPath :=
      (treePath_isPath T hT c v).cons hr
    have heq : Walk.cons hrc (treePath T hT c v) = treePath T hT r v :=
      eq_treePath_of_isPath hT hcons_path
    rw [← heq]
    simp [Walk.support_cons, Walk.start_mem_support]

lemma treePath_of_mem_branchSet {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) {v : V}
    (hv : v ∈ branchSet T hT r c) :
    treePath T hT r v = Walk.cons hrc (treePath T hT c v) := by
  have hr : r ∉ (treePath T hT c v).support :=
    (mem_branchSet_iff_not_mem_path T hT hrc v).mp hv
  exact (eq_treePath_of_isPath hT ((treePath_isPath T hT c v).cons hr)).symm

lemma self_mem_branchSet {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} :
    c ∈ branchSet T hT r c := by
  rw [mem_branchSet_iff]
  exact Walk.end_mem_support _

lemma root_not_mem_branchSet {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) :
    r ∉ branchSet T hT r c := by
  rw [mem_branchSet_iff_not_mem_path T hT hrc]
  push Not
  exact Walk.end_mem_support _

lemma mem_branchSet_compl_iff {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) (v : V) :
    v ∈ branchSet T hT c r ↔ v ∉ branchSet T hT r c := by
  rw [mem_branchSet_iff_not_mem_path T hT (adj_symm hrc), mem_branchSet_iff]

lemma mem_branchSet_of_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) {v x : V}
    (hv : v ∈ branchSet T hT r c) (hx : x ∈ (treePath T hT c v).support) :
    x ∈ branchSet T hT r c := by
  rw [mem_branchSet_iff_not_mem_path T hT hrc] at hv ⊢
  let p := treePath T hT c v
  have hp : p.IsPath := treePath_isPath T hT c v
  have htake_eq : p.takeUntil x hx = treePath T hT c x :=
    eq_treePath_of_isPath hT (hp.takeUntil hx)
  rw [← htake_eq]
  intro hr
  exact hv (SimpleGraph.Walk.support_takeUntil_subset_support p hx hr)

lemma branchSet_path_subset {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) {u v : V}
    (hu : u ∈ branchSet T hT r c) (hv : v ∈ branchSet T hT r c) :
    ∀ x ∈ (treePath T hT u v).support, x ∈ branchSet T hT r c := by
  let w : T.Walk u v := (treePath T hT c u).reverse.append (treePath T hT c v)
  have hpeq : w.toPath.val = treePath T hT u v :=
    eq_treePath_of_isPath hT w.toPath.property
  intro x hx
  rw [← hpeq] at hx
  have hxw : x ∈ w.support := SimpleGraph.Walk.support_toPath_subset_support w hx
  simp only [w, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxw
  rcases hxw with hxu | hxv
  · exact mem_branchSet_of_mem_support T hT hrc hu hxu
  · exact mem_branchSet_of_mem_support T hT hrc hv hxv

lemma branchSet_induce_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) :
    (T.induce (branchSet T hT r c : Set V)).IsTree := by
  have : Nonempty { x // x ∈ (branchSet T hT r c : Set V) } :=
    ⟨⟨c, self_mem_branchSet T hT⟩⟩
  refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩, ?_⟩
  · have hsub : ∀ x ∈ (treePath T hT u v).support, x ∈ (branchSet T hT r c : Set V) :=
      fun x hx => branchSet_path_subset T hT hrc hu hv x hx
    exact ⟨(treePath T hT u v).induce (branchSet T hT r c : Set V) hsub⟩
  · intro ⟨u, hu⟩ p hp
    have hmap : (p.map (SimpleGraph.Embedding.induce (G := T)
        (branchSet T hT r c : Set V)).toHom).IsCycle :=
      hp.map (SimpleGraph.Embedding.induce (G := T) (branchSet T hT r c : Set V)).injective
    exact hT.isAcyclic _ hmap

lemma branchSet_no_cross_edges {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) {u v : V}
    (huv : T.Adj u v) (hu : u ∈ branchSet T hT r c) (hv : v ∉ branchSet T hT r c) :
    u = c ∧ v = r := by
  have hu' : r ∉ (treePath T hT c u).support :=
    (mem_branchSet_iff_not_mem_path T hT hrc u).mp hu
  have hv' : r ∈ (treePath T hT c v).support := by
    by_contra h
    exact hv ((mem_branchSet_iff_not_mem_path T hT hrc v).mpr h)
  have hv_not : v ∉ (treePath T hT c u).support := fun h =>
    hv (mem_branchSet_of_mem_support T hT hrc hu h)
  have hconcat_path : ((treePath T hT c u).concat huv).IsPath :=
    (treePath_isPath T hT c u).concat hv_not huv
  have heq : (treePath T hT c u).concat huv = treePath T hT c v :=
    eq_treePath_of_isPath hT hconcat_path
  rw [← heq, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv'
  have hvr : v = r := by
    rcases hv' with h | h
    · exact absurd h hu'
    · exact h.symm
  subst hvr
  have hru_path : (Walk.cons (adj_symm huv) Walk.nil).IsPath := by
    simp [Walk.isPath_def, T.ne_of_adj (adj_symm huv)]
  have hru_eq : Walk.cons (adj_symm huv) Walk.nil = treePath T hT v u :=
    eq_treePath_of_isPath hT hru_path
  have hc_mem : c ∈ (treePath T hT v u).support := (mem_branchSet_iff T hT v c u).mp hu
  rw [← hru_eq, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hc_mem
  rcases hc_mem with hcv | hcu
  · exact absurd hcv.symm (T.ne_of_adj hrc)
  · exact ⟨hcu.symm, rfl⟩

lemma branchSet_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c₁ c₂ : V}
    (hc₁ : T.Adj r c₁) (hc₂ : T.Adj r c₂) (hne : c₁ ≠ c₂) :
    Disjoint (branchSet T hT r c₁) (branchSet T hT r c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have h1 := treePath_of_mem_branchSet T hT hc₁ hv₁
  have h2 := treePath_of_mem_branchSet T hT hc₂ hv₂
  have hget := congrArg (fun p => p.getVert 1) (h1.symm.trans h2)
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hget
  exact hne hget

lemma exists_unique_branchSet {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    ∃! c ∈ T.neighborFinset r, v ∈ branchSet T hT r c := by
  cases hp : treePath T hT r v with
  | nil => exact absurd rfl hv
  | @cons _ c _ hrc q =>
    refine ⟨c, ⟨(T.mem_neighborFinset r c).mpr hrc, ?_⟩, ?_⟩
    · rw [mem_branchSet_iff, hp]
      simp [Walk.support_cons, Walk.start_mem_support]
    · intro c' ⟨hc'N, hvc'⟩
      by_contra hne
      have hdisj := branchSet_disjoint T hT ((T.mem_neighborFinset r c').mp hc'N) hrc hne
      have hv_in : v ∈ branchSet T hT r c := by
        rw [mem_branchSet_iff, hp]
        simp [Walk.support_cons, Walk.start_mem_support]
      exact Finset.disjoint_left.mp hdisj hvc' hv_in

lemma card_eq_one_add_sum_branchSet {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    Fintype.card V = 1 + ∑ c ∈ T.neighborFinset r, (branchSet T hT r c).card := by
  have huniv : Finset.univ = insert r ((T.neighborFinset r).biUnion (fun c => branchSet T hT r c)) := by
    ext v
    simp only [mem_univ, mem_insert, mem_biUnion, true_iff]
    by_cases hvr : v = r
    · exact Or.inl hvr
    · obtain ⟨c, ⟨hcN, hvc⟩, _⟩ := exists_unique_branchSet T hT hvr
      exact Or.inr ⟨c, hcN, hvc⟩
  have hnotmem : r ∉ (T.neighborFinset r).biUnion (fun c => branchSet T hT r c) := by
    simp only [mem_biUnion, not_exists, not_and]
    intro c hc
    exact root_not_mem_branchSet T hT ((T.mem_neighborFinset r c).mp hc)
  have hdisj : Set.PairwiseDisjoint (T.neighborFinset r : Set V) (fun c => branchSet T hT r c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact branchSet_disjoint T hT ((T.mem_neighborFinset r c₁).mp hc₁)
      ((T.mem_neighborFinset r c₂).mp hc₂) hne
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hnotmem,
    Finset.card_biUnion hdisj]
  omega

lemma branchSet_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {r c : V} (hrc : T.Adj r c) :
    (branchSet T hT r c).card < Fintype.card V := by
  calc (branchSet T hT r c).card
      < (insert r (branchSet T hT r c)).card := by
        rw [Finset.card_insert_of_notMem (root_not_mem_branchSet T hT hrc)]; omega
    _ ≤ Fintype.card V := Finset.card_le_univ _

lemma branchSet_degree_child {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    {r c : V} (hrc : T.Adj r c)
    [DecidableRel (T.induce (branchSet T hT r c : Set V)).Adj] :
    (T.induce (branchSet T hT r c : Set V)).degree ⟨c, self_mem_branchSet T hT⟩ + 1 =
      T.degree c := by
  let B := branchSet T hT r c
  let cB : { x // x ∈ (B : Set V) } := ⟨c, self_mem_branchSet T hT⟩
  have hbij : ((T.induce (B : Set V)).neighborFinset cB).card =
      ((T.neighborFinset c).erase r).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [mem_neighborFinset] at hx
      rw [mem_erase, mem_neighborFinset]
      refine ⟨?_, hx⟩
      intro hxr
      have hxB : x.1 ∈ branchSet T hT r c := x.2
      exact root_not_mem_branchSet T hT hrc (hxr ▸ hxB)
    · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
    · intro u hu
      rw [mem_erase, mem_neighborFinset] at hu
      have huB : u ∈ B := by
        by_contra hu_not
        have ⟨_, hur⟩ := branchSet_no_cross_edges T hT hrc hu.2 (self_mem_branchSet T hT) hu_not
        exact hu.1 hur
      exact ⟨⟨u, huB⟩, ((T.induce (B : Set V)).mem_neighborFinset cB ⟨u, huB⟩).mpr hu.2, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
    Finset.card_erase_of_mem ((T.mem_neighborFinset c r).mpr (adj_symm hrc)),
    SimpleGraph.card_neighborFinset_eq_degree]
  have hpos : 1 ≤ T.degree c := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨r, (T.mem_neighborFinset c r).mpr (adj_symm hrc)⟩
  omega

lemma branchSet_degree_nonchild {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    {r c : V} (hrc : T.Adj r c) {v : { x // x ∈ (branchSet T hT r c : Set V) }}
    (hv : v.1 ≠ c)
    [DecidableRel (T.induce (branchSet T hT r c : Set V)).Adj] :
    (T.induce (branchSet T hT r c : Set V)).degree v = T.degree v.1 := by
  let B := branchSet T hT r c
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    exact (T.mem_neighborFinset v.1 x.1).mpr (((T.induce (B : Set V)).mem_neighborFinset v x).mp hx)
  · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
  · intro u hu
    have huv : T.Adj v.1 u := (T.mem_neighborFinset v.1 u).mp hu
    have huB : u ∈ B := by
      by_contra hu_not
      have ⟨hvc, _⟩ := branchSet_no_cross_edges T hT hrc huv v.2 hu_not
      exact hv hvc
    exact ⟨⟨u, huB⟩, ((T.induce (B : Set V)).mem_neighborFinset v ⟨u, huB⟩).mpr huv, rfl⟩

lemma branchSet_eq_singleton_iff {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    {r c : V} (hrc : T.Adj r c) :
    (branchSet T hT r c).card = 1 ↔ T.degree c = 1 := by
  classical
  have hTB : (T.induce (branchSet T hT r c : Set V)).IsTree := branchSet_induce_isTree T hT hrc
  have hdeg : (T.induce (branchSet T hT r c : Set V)).degree ⟨c, self_mem_branchSet T hT⟩ + 1 =
      T.degree c :=
    branchSet_degree_child T hT hrc
  have hcard_eq : Fintype.card { x // x ∈ (branchSet T hT r c : Set V) } =
      (branchSet T hT r c).card :=
    Fintype.card_ofFinset (branchSet T hT r c) (fun _ => Iff.rfl)
  constructor
  · intro h1
    have hsub : Subsingleton { x // x ∈ (branchSet T hT r c : Set V) } :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h0 : (T.induce (branchSet T hT r c : Set V)).degree ⟨c, self_mem_branchSet T hT⟩ = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext x
      simp only [mem_neighborFinset, notMem_empty, iff_false]
      rw [Subsingleton.elim x ⟨c, self_mem_branchSet T hT⟩]
      exact (T.induce (branchSet T hT r c : Set V)).loopless.irrefl _
    omega
  · intro hd
    have h0 : (T.induce (branchSet T hT r c : Set V)).degree ⟨c, self_mem_branchSet T hT⟩ = 0 := by
      omega
    by_contra hne
    have hpos : 1 ≤ (branchSet T hT r c).card := Finset.card_pos.mpr ⟨c, self_mem_branchSet T hT⟩
    have hge2 : 2 ≤ Fintype.card { x // x ∈ (branchSet T hT r c : Set V) } := by omega
    have := tree_pos_degree (T.induce (branchSet T hT r c : Set V)) hTB hge2
      ⟨c, self_mem_branchSet T hT⟩
    omega

lemma homAt_eq_prod_neighbors {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : V) (w : W) :
    homAt T H r w =
      ∏ c ∈ T.neighborFinset r,
        ∑ w' ∈ H.neighborFinset w,
          homAt (T.induce (branchSet T hT r c : Set V)) H
            ⟨c, self_mem_branchSet T hT⟩ w' := by
  classical
  have : Finite (T →g H) := finite_hom T H
  let α (c : T.neighborFinset r) :=
    { g : T.induce (branchSet T hT r c.1 : Set V) →g H // H.Adj w (g ⟨c.1, self_mem_branchSet T hT⟩) }
  have hRHS_item : ∀ c : T.neighborFinset r,
      ∑ w' ∈ H.neighborFinset w,
        homAt (T.induce (branchSet T hT r c.1 : Set V)) H ⟨c.1, self_mem_branchSet T hT⟩ w' =
      Nat.card (α c) := by
    intro c
    have : Finite (T.induce (branchSet T hT r c.1 : Set V) →g H) := finite_hom _ H
    let e_c : α c ≃ Σ w' : H.neighborFinset w,
        { g : T.induce (branchSet T hT r c.1 : Set V) →g H //
            g ⟨c.1, self_mem_branchSet T hT⟩ = w'.1 } :=
      { toFun := fun ⟨g, hg⟩ =>
          ⟨⟨g ⟨c.1, self_mem_branchSet T hT⟩, (H.mem_neighborFinset w _).mpr hg⟩, ⟨g, rfl⟩⟩
        invFun := fun ⟨w', ⟨g, hg⟩⟩ =>
          ⟨g, by rw [hg]; exact (H.mem_neighborFinset w w'.1).mp w'.2⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨w', ⟨g, hg⟩⟩ => by
          cases w' with
          | mk u hu =>
            dsimp at hg
            subst hg
            rfl }
    rw [Nat.card_congr e_c, Nat.card_sigma]
    simpa [homAt] using (Finset.sum_attach (H.neighborFinset w) (fun w' =>
      homAt (T.induce (branchSet T hT r c.1 : Set V)) H ⟨c.1, self_mem_branchSet T hT⟩ w')).symm
  have hRHS : (∏ c ∈ T.neighborFinset r,
      ∑ w' ∈ H.neighborFinset w,
        homAt (T.induce (branchSet T hT r c : Set V)) H ⟨c, self_mem_branchSet T hT⟩ w') =
      Nat.card (∀ c : T.neighborFinset r, α c) := by
    rw [← Finset.prod_attach (T.neighborFinset r)]
    have : ∀ c : T.neighborFinset r, Finite (α c) := fun c => by
      have : Finite (T.induce (branchSet T hT r c.1 : Set V) →g H) := finite_hom _ H
      infer_instance
    rw [Nat.card_pi]
    simpa using Finset.prod_congr rfl fun c _ => hRHS_item c
  rw [hRHS]
  let branchOf (v : V) (hv : v ≠ r) : T.neighborFinset r :=
    ⟨(exists_unique_branchSet T hT hv).choose,
      (exists_unique_branchSet T hT hv).choose_spec.1.1⟩
  have hbranchOf_mem : ∀ (v : V) (hv : v ≠ r),
      v ∈ branchSet T hT r (branchOf v hv).1 := fun v hv =>
    (exists_unique_branchSet T hT hv).choose_spec.1.2
  have hbranchOf_eq : ∀ {v : V} (hv : v ≠ r) (c : T.neighborFinset r),
      v ∈ branchSet T hT r c.1 → branchOf v hv = c := fun hv c hvc =>
    Subtype.ext ((exists_unique_branchSet T hT hv).choose_spec.2 c.1 ⟨c.2, hvc⟩).symm
  have hG_congr : ∀ (G : ∀ c : T.neighborFinset r, α c) {c₁ c₂ : T.neighborFinset r}
      (heq : c₁ = c₂) {v : V} (hv₁ : v ∈ branchSet T hT r c₁.1)
      (hv₂ : v ∈ branchSet T hT r c₂.1),
      (G c₁).1 ⟨v, hv₁⟩ = (G c₂).1 ⟨v, hv₂⟩ := by
    rintro G c₁ _ rfl v hv₁ hv₂; rfl
  let e : { f : T →g H // f r = w } ≃ (∀ c : T.neighborFinset r, α c) :=
    { toFun := fun ⟨f, hf⟩ c =>
        ⟨f.comp (SimpleGraph.Embedding.induce (G := T) (branchSet T hT r c.1 : Set V)).toHom, by
          have hadj : T.Adj r c.1 := (T.mem_neighborFinset r c.1).mp c.2
          simpa [hf] using f.map_rel hadj⟩
      invFun := fun G =>
        ⟨{ toFun := fun v =>
            if hv : v = r then w
            else (G (branchOf v hv)).1 ⟨v, hbranchOf_mem v hv⟩
           map_rel' := by
            intro u v huv
            by_cases hur : u = r
            · subst hur
              have hvr : v ≠ u := (T.ne_of_adj huv).symm
              have hvN : v ∈ T.neighborFinset u := (T.mem_neighborFinset u v).mpr huv
              have hb : branchOf v hvr = ⟨v, hvN⟩ :=
                hbranchOf_eq hvr ⟨v, hvN⟩ (self_mem_branchSet T hT)
              simp only [↓reduceDIte, hvr]
              rw [hG_congr G hb (hbranchOf_mem v hvr) (self_mem_branchSet T hT)]
              exact (G ⟨v, hvN⟩).2
            · by_cases hvr : v = r
              · subst hvr
                have huN : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr (adj_symm huv)
                have hb : branchOf u hur = ⟨u, huN⟩ :=
                  hbranchOf_eq hur ⟨u, huN⟩ (self_mem_branchSet T hT)
                simp only [hur, ↓reduceDIte]
                rw [hG_congr G hb (hbranchOf_mem u hur) (self_mem_branchSet T hT)]
                exact adj_symm (G ⟨u, huN⟩).2
              · simp only [hur, hvr, ↓reduceDIte]
                have hcu : T.Adj r (branchOf u hur).1 :=
                  (T.mem_neighborFinset r _).mp (branchOf u hur).2
                have hv_in : v ∈ branchSet T hT r (branchOf u hur).1 := by
                  by_contra hv_not
                  have ⟨_, hvr'⟩ := branchSet_no_cross_edges T hT hcu huv (hbranchOf_mem u hur) hv_not
                  exact hvr hvr'
                have hb : branchOf v hvr = branchOf u hur :=
                  hbranchOf_eq hvr (branchOf u hur) hv_in
                rw [hG_congr G hb (hbranchOf_mem v hvr) hv_in]
                exact (G (branchOf u hur)).1.map_rel huv },
         by simp⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        ext v
        by_cases hvr : v = r
        · subst hvr; simp [hf]
        · simp [hvr]
      right_inv := fun G => by
        funext c
        apply Subtype.ext
        ext ⟨v, hv⟩
        have hvr : v ≠ r := fun h =>
          root_not_mem_branchSet T hT ((T.mem_neighborFinset r c.1).mp c.2) (h ▸ hv)
        have hb : branchOf v hvr = c := hbranchOf_eq hvr c hv
        change (if h : v = r then w else (G (branchOf v h)).1 ⟨v, hbranchOf_mem v h⟩) =
          (G c).1 ⟨v, hv⟩
        simp only [hvr, ↓reduceDIte]
        exact hG_congr G hb (hbranchOf_mem v hvr) hv }
  exact Nat.card_congr e

-- --- Path and spider classifications ---

lemma exists_pathGraph_iso_from_endpoint :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
      Fintype.card V = m → ∀ (r : V),
      T.degree r ≤ 1 → (∀ v : V, T.degree v ≤ 2) →
      ∃ e : T ≃g pathGraph m, (e r : ℕ) = 0 := by
  intro m
  induction m with
  | zero =>
    intro V _ _ T _ hT hm
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | succ k ih =>
    intro V _ _ T _ hT hm r hr hdeg
    by_cases hk0 : k = 0
    · subst hk0
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let e : V ≃ Fin 1 :=
        { toFun := fun _ => ⟨0, by omega⟩
          invFun := fun _ => r
          left_inv := fun x => Subsingleton.elim r x
          right_inv := fun x => Subsingleton.elim _ x }
      refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, rfl⟩
      intro u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp
    · have hge2 : 2 ≤ Fintype.card V := by omega
      have hr1 : T.degree r = 1 := by
        have := tree_pos_degree T hT hge2 r
        omega
      have hcardN : (T.neighborFinset r).card = 1 := by
        rwa [SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcardN
      have hrc : T.Adj r c := (T.mem_neighborFinset r c).mp (by rw [hc_eq]; simp)
      have hTB : (T.induce (branchSet T hT r c : Set V)).IsTree :=
        branchSet_induce_isTree T hT hrc
      have hB_card : (branchSet T hT r c).card = k := by
        have hsum := card_eq_one_add_sum_branchSet T hT r
        rw [hc_eq, Finset.sum_singleton] at hsum
        omega
      have hB_fcard : Fintype.card { x // x ∈ (branchSet T hT r c : Set V) } = k :=
        (Fintype.card_ofFinset (branchSet T hT r c) (fun _ => Iff.rfl)).trans hB_card
      have hc_deg : (T.induce (branchSet T hT r c : Set V)).degree
          ⟨c, self_mem_branchSet T hT⟩ ≤ 1 := by
        have h1 := branchSet_degree_child T hT hrc
        have h2 := hdeg c
        omega
      have hB_deg : ∀ v : { x // x ∈ (branchSet T hT r c : Set V) },
          (T.induce (branchSet T hT r c : Set V)).degree v ≤ 2 := by
        intro v
        by_cases hvc : v.1 = c
        · have hv_eq : v = ⟨c, self_mem_branchSet T hT⟩ := Subtype.ext hvc
          rw [hv_eq]; omega
        · rw [branchSet_degree_nonchild T hT hrc hvc]; exact hdeg v.1
      obtain ⟨e', he'c⟩ := ih (T.induce (branchSet T hT r c : Set V)) hTB hB_fcard
        ⟨c, self_mem_branchSet T hT⟩ hc_deg hB_deg
      have hmemB : ∀ {v : V}, v ≠ r → v ∈ branchSet T hT r c := by
        intro v hvr
        obtain ⟨c', ⟨hc'N, hvc'⟩, _⟩ := exists_unique_branchSet T hT hvr
        rw [hc_eq, Finset.mem_singleton] at hc'N
        rwa [hc'N] at hvc'
      have hnotB : r ∉ branchSet T hT r c := root_not_mem_branchSet T hT hrc
      let eFun : V → Fin (k + 1) := fun v =>
        if hv : v = r then ⟨0, by omega⟩
        else (e' ⟨v, hmemB hv⟩).succ
      let invFun : Fin (k + 1) → V := fun i =>
        if hi : i.1 = 0 then r
        else (e'.symm ⟨i.1 - 1, by omega⟩).1
      let eEq : V ≃ Fin (k + 1) :=
        { toFun := eFun
          invFun := invFun
          left_inv := fun v => by
            dsimp [eFun, invFun]
            by_cases hv : v = r
            · subst hv; simp
            · simp [hv]
          right_inv := fun i => by
            dsimp [eFun, invFun]
            split_ifs with h1 h2 h3
            · exact Fin.ext h1.symm
            · exact absurd rfl h2
            · exfalso
              have hm := (e'.symm ⟨i.1 - 1, by omega⟩).2
              rw [h3] at hm
              exact hnotB hm
            · have heq : (⟨(e'.symm ⟨i.1 - 1, by omega⟩).1, hmemB h3⟩ :
                  { x // x ∈ (branchSet T hT r c : Set V) }) = e'.symm ⟨i.1 - 1, by omega⟩ := rfl
              rw [heq, RelIso.apply_symm_apply]
              apply Fin.ext
              simp only [Fin.val_succ]
              omega }
      refine ⟨{ toEquiv := eEq, map_rel_iff' := ?_ }, by simp [eEq, eFun]⟩
      intro u v
      change (pathGraph (k + 1)).Adj (eFun u) (eFun v) ↔ T.Adj u v
      by_cases hur : u = r
      · subst hur
        by_cases hvr : v = u
        · subst hvr; simp [eFun]
        · simp only [eFun, ↓reduceDIte, hvr, pathGraph_adj, Fin.val_succ]
          constructor
          · intro h
            have h0 : (e' ⟨v, hmemB hvr⟩ : ℕ) = 0 := by omega
            have heq : e' ⟨v, hmemB hvr⟩ = e' ⟨c, self_mem_branchSet T hT⟩ :=
              Fin.ext (by omega)
            have hvc : v = c := congrArg Subtype.val (e'.injective heq)
            rwa [hvc]
          · intro huv
            have hvN : v ∈ T.neighborFinset u := (T.mem_neighborFinset u v).mpr huv
            rw [hc_eq, Finset.mem_singleton] at hvN
            have hv_eq : (⟨v, hmemB hvr⟩ : { x // x ∈ (branchSet T hT u c : Set V) }) =
                ⟨c, self_mem_branchSet T hT⟩ := Subtype.ext hvN
            rw [hv_eq, he'c]
            omega
      · by_cases hvr : v = r
        · subst hvr
          simp only [eFun, hur, ↓reduceDIte, pathGraph_adj, Fin.val_succ]
          constructor
          · intro h
            have h0 : (e' ⟨u, hmemB hur⟩ : ℕ) = 0 := by omega
            have heq : e' ⟨u, hmemB hur⟩ = e' ⟨c, self_mem_branchSet T hT⟩ :=
              Fin.ext (by omega)
            have huc : u = c := congrArg Subtype.val (e'.injective heq)
            rw [huc]; exact adj_symm hrc
          · intro huv
            have huN : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr (adj_symm huv)
            rw [hc_eq, Finset.mem_singleton] at huN
            have hu_eq : (⟨u, hmemB hur⟩ : { x // x ∈ (branchSet T hT v c : Set V) }) =
                ⟨c, self_mem_branchSet T hT⟩ := Subtype.ext huN
            rw [hu_eq, he'c]
            omega
        · simp only [eFun, hur, hvr, ↓reduceDIte]
          have hsucc : (pathGraph (k + 1)).Adj (e' ⟨u, hmemB hur⟩).succ (e' ⟨v, hmemB hvr⟩).succ ↔
              (pathGraph k).Adj (e' ⟨u, hmemB hur⟩) (e' ⟨v, hmemB hvr⟩) := by
            simp only [pathGraph_adj, Fin.val_succ]
            omega
          rw [hsucc, e'.map_rel_iff]
          rfl

lemma isTree_iso_pathGraph_of_deg_le_two (n : ℕ) (hn : 1 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ v, T.degree v ≤ 2) :
    Nonempty (T ≃g pathGraph n) := by
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : T.degree ⟨0, by omega⟩ ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : (T.neighborFinset ⟨0, by omega⟩).card ≤ Fintype.card (Fin 1) :=
        Finset.card_le_univ _
      simp only [Fintype.card_fin] at this
      exact this
    obtain ⟨e, _⟩ := exists_pathGraph_iso_from_endpoint 1 T hT (Fintype.card_fin 1) ⟨0, by omega⟩ h0 hdeg
    exact ⟨e⟩
  · have hleaf := tree_leaf_count_eq T hT (by rw [Fintype.card_fin]; omega)
    have hpos : 0 < (Finset.univ.filter fun v => T.degree v = 1).card := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    have hrd : T.degree r = 1 := (Finset.mem_filter.mp hr).2
    obtain ⟨e, _⟩ := exists_pathGraph_iso_from_endpoint n T hT (Fintype.card_fin n) r (by omega) hdeg
    exact ⟨e⟩

/-- The 3-leaf spider graph on `a + b + c + 1` vertices, obtained from `pathGraph (a + b + c + 1)`
by replacing the edge `(a + b) ~ (a + b + 1)` with `a ~ (a + b + 1)`. -/
def spiderGraph (a b c : ℕ) : SimpleGraph (Fin (a + b + c + 1)) :=
  SimpleGraph.fromRel fun x y : Fin (a + b + c + 1) =>
    ((x.1 + 1 = y.1) ∧ x.1 ≠ a + b) ∨ (x.1 = a ∧ y.1 = a + b + 1)

lemma spiderGraph_adj_iff (a b c : ℕ) (x y : Fin (a + b + c + 1)) :
    (spiderGraph a b c).Adj x y ↔
      ((x.1 + 1 = y.1 ∧ x.1 ≠ a + b) ∨ (y.1 + 1 = x.1 ∧ y.1 ≠ a + b)) ∨
      ((x.1 = a ∧ y.1 = a + b + 1) ∨ (y.1 = a ∧ x.1 = a + b + 1)) := by
  simp only [spiderGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h⟩; tauto
  · intro h
    refine ⟨?_, ?_⟩
    · intro hxy
      subst hxy
      rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · tauto

lemma isTree_iso_spiderGraph_of_unique_deg_three (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ v, T.degree v ≤ 3)
    (h3 : (Finset.univ.filter fun v => T.degree v = 3).card = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c + 1 = n ∧
      Nonempty (T ≃g spiderGraph a b c) := by
  classical
  obtain ⟨v₀, hv₀_set⟩ := Finset.card_eq_one.mp h3
  have hv₀_deg : T.degree v₀ = 3 := by
    have : v₀ ∈ Finset.univ.filter (fun v => T.degree v = 3) := by rw [hv₀_set]; simp
    exact (Finset.mem_filter.mp this).2
  have hother_deg : ∀ v : Fin n, v ≠ v₀ → T.degree v ≤ 2 := by
    intro v hv
    have hv_not3 : T.degree v ≠ 3 := by
      intro h3v
      have : v ∈ Finset.univ.filter (fun v => T.degree v = 3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3v⟩
      rw [hv₀_set, Finset.mem_singleton] at this
      exact hv this
    have := hdeg v
    omega
  have hcardN : (T.neighborFinset v₀).card = 3 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hN_eq⟩ := Finset.card_eq_three.mp hcardN
  have hu₁ : T.Adj v₀ u₁ := (T.mem_neighborFinset v₀ u₁).mp (by rw [hN_eq]; simp)
  have hu₂ : T.Adj v₀ u₂ := (T.mem_neighborFinset v₀ u₂).mp (by rw [hN_eq]; simp)
  have hu₃ : T.Adj v₀ u₃ := (T.mem_neighborFinset v₀ u₃).mp (by rw [hN_eq]; simp)
  set B₁ := branchSet T hT v₀ u₁
  set B₂ := branchSet T hT v₀ u₂
  set B₃ := branchSet T hT v₀ u₃
  set a := B₁.card
  set b := B₂.card
  set c := B₃.card
  have ha : 1 ≤ a := Finset.card_pos.mpr ⟨u₁, self_mem_branchSet T hT⟩
  have hb : 1 ≤ b := Finset.card_pos.mpr ⟨u₂, self_mem_branchSet T hT⟩
  have hc : 1 ≤ c := Finset.card_pos.mpr ⟨u₃, self_mem_branchSet T hT⟩
  have hsum : a + b + c + 1 = n := by
    have hcard := card_eq_one_add_sum_branchSet T hT v₀
    rw [Fintype.card_fin, hN_eq] at hcard
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton] at hcard
    change (branchSet T hT v₀ u₁).card + (branchSet T hT v₀ u₂).card +
      (branchSet T hT v₀ u₃).card + 1 = n
    omega
  have mkBranchIso : ∀ (u : Fin n) (hu : T.Adj v₀ u),
      ∃ e : T.induce (branchSet T hT v₀ u : Set (Fin n)) ≃g pathGraph (branchSet T hT v₀ u).card,
        (e ⟨u, self_mem_branchSet T hT⟩ : ℕ) = 0 := by
    intro u hu
    have hTB : (T.induce (branchSet T hT v₀ u : Set (Fin n))).IsTree :=
      branchSet_induce_isTree T hT hu
    have hfc : Fintype.card { x // x ∈ (branchSet T hT v₀ u : Set (Fin n)) } =
        (branchSet T hT v₀ u).card :=
      Fintype.card_ofFinset (branchSet T hT v₀ u) (fun _ => Iff.rfl)
    have hu_ne : u ≠ v₀ := (T.ne_of_adj hu).symm
    have hu_deg : (T.induce (branchSet T hT v₀ u : Set (Fin n))).degree
        ⟨u, self_mem_branchSet T hT⟩ ≤ 1 := by
      have h1 := branchSet_degree_child T hT hu
      have h2 := hother_deg u hu_ne
      omega
    have hB_deg : ∀ x : { x // x ∈ (branchSet T hT v₀ u : Set (Fin n)) },
        (T.induce (branchSet T hT v₀ u : Set (Fin n))).degree x ≤ 2 := by
      intro x
      by_cases hxu : x.1 = u
      · have : x = ⟨u, self_mem_branchSet T hT⟩ := Subtype.ext hxu
        rw [this]; omega
      · rw [branchSet_degree_nonchild T hT hu hxu]
        have hx_ne : x.1 ≠ v₀ := fun h => by
          have hxB : x.1 ∈ branchSet T hT v₀ u := x.2
          rw [h] at hxB
          exact root_not_mem_branchSet T hT hu hxB
        exact hother_deg x.1 hx_ne
    exact exists_pathGraph_iso_from_endpoint (branchSet T hT v₀ u).card
      (T.induce (branchSet T hT v₀ u : Set (Fin n))) hTB hfc
      ⟨u, self_mem_branchSet T hT⟩ hu_deg hB_deg
  obtain ⟨e₁, he₁⟩ : ∃ e : T.induce (B₁ : Set (Fin n)) ≃g pathGraph a,
      (e ⟨u₁, self_mem_branchSet T hT⟩ : ℕ) = 0 := mkBranchIso u₁ hu₁
  obtain ⟨e₂, he₂⟩ : ∃ e : T.induce (B₂ : Set (Fin n)) ≃g pathGraph b,
      (e ⟨u₂, self_mem_branchSet T hT⟩ : ℕ) = 0 := mkBranchIso u₂ hu₂
  obtain ⟨e₃, he₃⟩ : ∃ e : T.induce (B₃ : Set (Fin n)) ≃g pathGraph c,
      (e ⟨u₃, self_mem_branchSet T hT⟩ : ℕ) = 0 := mkBranchIso u₃ hu₃
  have hdisj12 : Disjoint B₁ B₂ := branchSet_disjoint T hT hu₁ hu₂ h12
  have hdisj13 : Disjoint B₁ B₃ := branchSet_disjoint T hT hu₁ hu₃ h13
  have hdisj23 : Disjoint B₂ B₃ := branchSet_disjoint T hT hu₂ hu₃ h23
  have hv₀_not1 : v₀ ∉ B₁ := root_not_mem_branchSet T hT hu₁
  have hv₀_not2 : v₀ ∉ B₂ := root_not_mem_branchSet T hT hu₂
  have hv₀_not3 : v₀ ∉ B₃ := root_not_mem_branchSet T hT hu₃
  have hpart : ∀ v : Fin n, v = v₀ ∨ v ∈ B₁ ∨ v ∈ B₂ ∨ v ∈ B₃ := by
    intro v
    by_cases hv : v = v₀
    · exact Or.inl hv
    · obtain ⟨u, ⟨huN, hvu⟩, _⟩ := exists_unique_branchSet T hT hv
      rw [hN_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with rfl | rfl | rfl
      · exact Or.inr (Or.inl hvu)
      · exact Or.inr (Or.inr (Or.inl hvu))
      · exact Or.inr (Or.inr (Or.inr hvu))
  let toF : Fin n → Fin (a + b + c + 1) := fun v =>
    if h1 : v ∈ B₁ then ⟨a - 1 - (e₁ ⟨v, h1⟩).1, by have := (e₁ ⟨v, h1⟩).2; omega⟩
    else if h2 : v ∈ B₂ then ⟨a + 1 + (e₂ ⟨v, h2⟩).1, by have := (e₂ ⟨v, h2⟩).2; omega⟩
    else if h3 : v ∈ B₃ then ⟨a + b + 1 + (e₃ ⟨v, h3⟩).1, by have := (e₃ ⟨v, h3⟩).2; omega⟩
    else ⟨a, by omega⟩
  let invF : Fin (a + b + c + 1) → Fin n := fun i =>
    if h1 : i.1 < a then (e₁.symm ⟨a - 1 - i.1, by omega⟩).1
    else if h0 : i.1 = a then v₀
    else if h2 : i.1 ≤ a + b then (e₂.symm ⟨i.1 - (a + 1), by omega⟩).1
    else (e₃.symm ⟨i.1 - (a + b + 1), by have := i.2; omega⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro v
    by_cases h1 : v ∈ B₁
    · have hto : toF v = ⟨a - 1 - (e₁ ⟨v, h1⟩).1, by have := (e₁ ⟨v, h1⟩).2; omega⟩ := by
        simp [toF, h1]
      have hk : (e₁ ⟨v, h1⟩).1 < a := (e₁ ⟨v, h1⟩).2
      rw [hto]
      simp only [invF]
      rw [dif_pos (by dsimp; omega)]
      have heq : (⟨a - 1 - (a - 1 - (e₁ ⟨v, h1⟩).1), by omega⟩ : Fin a) = e₁ ⟨v, h1⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq, RelIso.symm_apply_apply]
    · by_cases h2 : v ∈ B₂
      · have hto : toF v = ⟨a + 1 + (e₂ ⟨v, h2⟩).1, by have := (e₂ ⟨v, h2⟩).2; omega⟩ := by
          simp [toF, h1, h2]
        have hk : (e₂ ⟨v, h2⟩).1 < b := (e₂ ⟨v, h2⟩).2
        rw [hto]
        simp only [invF]
        rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
        have heq : (⟨a + 1 + (e₂ ⟨v, h2⟩).1 - (a + 1), by omega⟩ : Fin b) = e₂ ⟨v, h2⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, RelIso.symm_apply_apply]
      · by_cases h3 : v ∈ B₃
        · have hto : toF v = ⟨a + b + 1 + (e₃ ⟨v, h3⟩).1, by have := (e₃ ⟨v, h3⟩).2; omega⟩ := by
            simp [toF, h1, h2, h3]
          have hk : (e₃ ⟨v, h3⟩).1 < c := (e₃ ⟨v, h3⟩).2
          rw [hto]
          simp only [invF]
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          have heq : (⟨a + b + 1 + (e₃ ⟨v, h3⟩).1 - (a + b + 1), by omega⟩ : Fin c) = e₃ ⟨v, h3⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq, RelIso.symm_apply_apply]
        · have hto : toF v = ⟨a, by omega⟩ := by simp [toF, h1, h2, h3]
          rw [hto]
          simp only [invF]
          rw [dif_neg (by omega), dif_pos trivial]
          rcases hpart v with rfl | h | h | h
          · rfl
          · exact absurd h h1
          · exact absurd h h2
          · exact absurd h h3
  have hright : Function.RightInverse invF toF := by
    intro i
    by_cases h1 : i.1 < a
    · have hinv : invF i = (e₁.symm ⟨a - 1 - i.1, by omega⟩).1 := by
        simp only [invF]; rw [dif_pos h1]
      rw [hinv]
      have hmem : (e₁.symm ⟨a - 1 - i.1, by omega⟩).1 ∈ B₁ :=
        (e₁.symm ⟨a - 1 - i.1, by omega⟩).2
      simp only [toF]; rw [dif_pos hmem]
      apply Fin.ext
      dsimp only
      have hsub : (⟨(e₁.symm ⟨a - 1 - i.1, by omega⟩).1, hmem⟩ :
          { x // x ∈ (B₁ : Set (Fin n)) }) = e₁.symm ⟨a - 1 - i.1, by omega⟩ := rfl
      rw [hsub, RelIso.apply_symm_apply]
      dsimp; omega
    · by_cases h0 : i.1 = a
      · have hinv : invF i = v₀ := by simp only [invF]; rw [dif_neg h1, dif_pos h0]
        rw [hinv]
        simp only [toF]; rw [dif_neg hv₀_not1, dif_neg hv₀_not2, dif_neg hv₀_not3]
        exact Fin.ext h0.symm
      · by_cases h2 : i.1 ≤ a + b
        · have hinv : invF i = (e₂.symm ⟨i.1 - (a + 1), by omega⟩).1 := by
            simp only [invF]; rw [dif_neg h1, dif_neg h0, dif_pos h2]
          rw [hinv]
          have hmem : (e₂.symm ⟨i.1 - (a + 1), by omega⟩).1 ∈ B₂ :=
            (e₂.symm ⟨i.1 - (a + 1), by omega⟩).2
          have hnot1 : (e₂.symm ⟨i.1 - (a + 1), by omega⟩).1 ∉ B₁ :=
            Finset.disjoint_right.mp hdisj12 hmem
          simp only [toF]; rw [dif_neg hnot1, dif_pos hmem]
          apply Fin.ext
          dsimp only
          have hsub : (⟨(e₂.symm ⟨i.1 - (a + 1), by omega⟩).1, hmem⟩ :
              { x // x ∈ (B₂ : Set (Fin n)) }) = e₂.symm ⟨i.1 - (a + 1), by omega⟩ := rfl
          rw [hsub, RelIso.apply_symm_apply]
          dsimp; omega
        · have hinv : invF i = (e₃.symm ⟨i.1 - (a + b + 1), by have := i.2; omega⟩).1 := by
            simp only [invF]; rw [dif_neg h1, dif_neg h0, dif_neg h2]
          rw [hinv]
          have hmem : (e₃.symm ⟨i.1 - (a + b + 1), by have := i.2; omega⟩).1 ∈ B₃ :=
            (e₃.symm ⟨i.1 - (a + b + 1), by have := i.2; omega⟩).2
          have hnot1 : (e₃.symm ⟨i.1 - (a + b + 1), by have := i.2; omega⟩).1 ∉ B₁ :=
            Finset.disjoint_right.mp hdisj13 hmem
          have hnot2 : (e₃.symm ⟨i.1 - (a + b + 1), by have := i.2; omega⟩).1 ∉ B₂ :=
            Finset.disjoint_right.mp hdisj23 hmem
          simp only [toF]; rw [dif_neg hnot1, dif_neg hnot2, dif_pos hmem]
          apply Fin.ext
          dsimp only
          have hsub : (⟨(e₃.symm ⟨i.1 - (a + b + 1), by have := i.2; omega⟩).1, hmem⟩ :
              { x // x ∈ (B₃ : Set (Fin n)) }) = e₃.symm ⟨i.1 - (a + b + 1), by have := i.2; omega⟩ := rfl
          rw [hsub, RelIso.apply_symm_apply]
          dsimp; omega
  refine ⟨a, b, c, ha, hb, hc, hsum, ⟨{ toEquiv := ⟨toF, invF, hleft, hright⟩, map_rel_iff' := ?_ }⟩⟩
  intro x y
  change (spiderGraph a b c).Adj (toF x) (toF y) ↔ T.Adj x y
  have hno12 : ∀ {p q : Fin n}, p ∈ B₁ → q ∈ B₂ → ¬T.Adj p q := fun hp hq hpq => by
    have ⟨_, hqv⟩ := branchSet_no_cross_edges T hT hu₁ hpq hp (Finset.disjoint_right.mp hdisj12 hq)
    exact hv₀_not2 (hqv ▸ hq)
  have hno13 : ∀ {p q : Fin n}, p ∈ B₁ → q ∈ B₃ → ¬T.Adj p q := fun hp hq hpq => by
    have ⟨_, hqv⟩ := branchSet_no_cross_edges T hT hu₁ hpq hp (Finset.disjoint_right.mp hdisj13 hq)
    exact hv₀_not3 (hqv ▸ hq)
  have hno23 : ∀ {p q : Fin n}, p ∈ B₂ → q ∈ B₃ → ¬T.Adj p q := fun hp hq hpq => by
    have ⟨_, hqv⟩ := branchSet_no_cross_edges T hT hu₂ hpq hp (Finset.disjoint_right.mp hdisj23 hq)
    exact hv₀_not3 (hqv ▸ hq)
  have hadj_v0_1 : ∀ {p : Fin n} (hp : p ∈ B₁), T.Adj p v₀ ↔ (e₁ ⟨p, hp⟩).1 = 0 := by
    intro p hp
    constructor
    · intro hpv
      have ⟨hpu, _⟩ := branchSet_no_cross_edges T hT hu₁ hpv hp hv₀_not1
      have : (⟨p, hp⟩ : { z // z ∈ (B₁ : Set (Fin n)) }) = ⟨u₁, self_mem_branchSet T hT⟩ :=
        Subtype.ext hpu
      rw [this, he₁]
    · intro h0
      have heq : e₁ ⟨p, hp⟩ = e₁ ⟨u₁, self_mem_branchSet T hT⟩ := Fin.ext (by omega)
      have hpu : p = u₁ := congrArg Subtype.val (e₁.injective heq)
      rw [hpu]; exact adj_symm hu₁
  have hadj_v0_2 : ∀ {p : Fin n} (hp : p ∈ B₂), T.Adj p v₀ ↔ (e₂ ⟨p, hp⟩).1 = 0 := by
    intro p hp
    constructor
    · intro hpv
      have ⟨hpu, _⟩ := branchSet_no_cross_edges T hT hu₂ hpv hp hv₀_not2
      have : (⟨p, hp⟩ : { z // z ∈ (B₂ : Set (Fin n)) }) = ⟨u₂, self_mem_branchSet T hT⟩ :=
        Subtype.ext hpu
      rw [this, he₂]
    · intro h0
      have heq : e₂ ⟨p, hp⟩ = e₂ ⟨u₂, self_mem_branchSet T hT⟩ := Fin.ext (by omega)
      have hpu : p = u₂ := congrArg Subtype.val (e₂.injective heq)
      rw [hpu]; exact adj_symm hu₂
  have hadj_v0_3 : ∀ {p : Fin n} (hp : p ∈ B₃), T.Adj p v₀ ↔ (e₃ ⟨p, hp⟩).1 = 0 := by
    intro p hp
    constructor
    · intro hpv
      have ⟨hpu, _⟩ := branchSet_no_cross_edges T hT hu₃ hpv hp hv₀_not3
      have : (⟨p, hp⟩ : { z // z ∈ (B₃ : Set (Fin n)) }) = ⟨u₃, self_mem_branchSet T hT⟩ :=
        Subtype.ext hpu
      rw [this, he₃]
    · intro h0
      have heq : e₃ ⟨p, hp⟩ = e₃ ⟨u₃, self_mem_branchSet T hT⟩ := Fin.ext (by omega)
      have hpu : p = u₃ := congrArg Subtype.val (e₃.injective heq)
      rw [hpu]; exact adj_symm hu₃
  rcases hpart x with rfl | hx1 | hx2 | hx3 <;> rcases hpart y with rfl | hy1 | hy2 | hy3
  · simp [toF, hv₀_not1, hv₀_not2, hv₀_not3]
  · have hlt : (e₁ ⟨y, hy1⟩).1 < a := (e₁ ⟨y, hy1⟩).2
    simp only [toF, hv₀_not1, hv₀_not2, hv₀_not3, hy1, ↓reduceDIte, spiderGraph_adj_iff]
    rw [T.adj_comm, hadj_v0_1 hy1]; omega
  · have hlt : (e₂ ⟨y, hy2⟩).1 < b := (e₂ ⟨y, hy2⟩).2
    have hy1 : y ∉ B₁ := Finset.disjoint_right.mp hdisj12 hy2
    simp only [toF, hv₀_not1, hv₀_not2, hv₀_not3, hy1, hy2, ↓reduceDIte, spiderGraph_adj_iff]
    rw [T.adj_comm, hadj_v0_2 hy2]; omega
  · have hlt : (e₃ ⟨y, hy3⟩).1 < c := (e₃ ⟨y, hy3⟩).2
    have hy1 : y ∉ B₁ := Finset.disjoint_right.mp hdisj13 hy3
    have hy2 : y ∉ B₂ := Finset.disjoint_right.mp hdisj23 hy3
    simp only [toF, hv₀_not1, hv₀_not2, hv₀_not3, hy1, hy2, hy3, ↓reduceDIte, spiderGraph_adj_iff]
    rw [T.adj_comm, hadj_v0_3 hy3]
    constructor
    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨h1, _⟩)) <;> omega
    · intro h0; exact Or.inr (Or.inl ⟨trivial, by omega⟩)
  · have hlt : (e₁ ⟨x, hx1⟩).1 < a := (e₁ ⟨x, hx1⟩).2
    simp only [toF, hv₀_not1, hv₀_not2, hv₀_not3, hx1, ↓reduceDIte, spiderGraph_adj_iff]
    rw [hadj_v0_1 hx1]; omega
  · have hlt1 : (e₁ ⟨x, hx1⟩).1 < a := (e₁ ⟨x, hx1⟩).2
    have hlt2 : (e₁ ⟨y, hy1⟩).1 < a := (e₁ ⟨y, hy1⟩).2
    simp only [toF, hx1, hy1, ↓reduceDIte, spiderGraph_adj_iff]
    have hiff : T.Adj x y ↔ (pathGraph a).Adj (e₁ ⟨x, hx1⟩) (e₁ ⟨y, hy1⟩) :=
      (e₁.map_rel_iff (a := ⟨x, hx1⟩) (b := ⟨y, hy1⟩)).symm
    rw [hiff, pathGraph_adj]; omega
  · have hlt1 : (e₁ ⟨x, hx1⟩).1 < a := (e₁ ⟨x, hx1⟩).2
    have hlt2 : (e₂ ⟨y, hy2⟩).1 < b := (e₂ ⟨y, hy2⟩).2
    have hy1 : y ∉ B₁ := Finset.disjoint_right.mp hdisj12 hy2
    simp only [toF, hx1, hy1, hy2, ↓reduceDIte, spiderGraph_adj_iff]
    constructor
    · intro h; omega
    · exact fun h => absurd h (hno12 hx1 hy2)
  · have hlt1 : (e₁ ⟨x, hx1⟩).1 < a := (e₁ ⟨x, hx1⟩).2
    have hlt2 : (e₃ ⟨y, hy3⟩).1 < c := (e₃ ⟨y, hy3⟩).2
    have hy1 : y ∉ B₁ := Finset.disjoint_right.mp hdisj13 hy3
    have hy2 : y ∉ B₂ := Finset.disjoint_right.mp hdisj23 hy3
    simp only [toF, hx1, hy1, hy2, hy3, ↓reduceDIte, spiderGraph_adj_iff]
    constructor
    · intro h; omega
    · exact fun h => absurd h (hno13 hx1 hy3)
  · have hlt : (e₂ ⟨x, hx2⟩).1 < b := (e₂ ⟨x, hx2⟩).2
    have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj12 hx2
    simp only [toF, hv₀_not1, hv₀_not2, hv₀_not3, hx1, hx2, ↓reduceDIte, spiderGraph_adj_iff]
    rw [hadj_v0_2 hx2]; omega
  · have hlt1 : (e₂ ⟨x, hx2⟩).1 < b := (e₂ ⟨x, hx2⟩).2
    have hlt2 : (e₁ ⟨y, hy1⟩).1 < a := (e₁ ⟨y, hy1⟩).2
    have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj12 hx2
    simp only [toF, hx1, hx2, hy1, ↓reduceDIte, spiderGraph_adj_iff]
    constructor
    · intro h; omega
    · exact fun h => absurd (adj_symm h) (hno12 hy1 hx2)
  · have hlt1 : (e₂ ⟨x, hx2⟩).1 < b := (e₂ ⟨x, hx2⟩).2
    have hlt2 : (e₂ ⟨y, hy2⟩).1 < b := (e₂ ⟨y, hy2⟩).2
    have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj12 hx2
    have hy1 : y ∉ B₁ := Finset.disjoint_right.mp hdisj12 hy2
    simp only [toF, hx1, hx2, hy1, hy2, ↓reduceDIte, spiderGraph_adj_iff]
    have hiff : T.Adj x y ↔ (pathGraph b).Adj (e₂ ⟨x, hx2⟩) (e₂ ⟨y, hy2⟩) :=
      (e₂.map_rel_iff (a := ⟨x, hx2⟩) (b := ⟨y, hy2⟩)).symm
    rw [hiff, pathGraph_adj]; omega
  · have hlt1 : (e₂ ⟨x, hx2⟩).1 < b := (e₂ ⟨x, hx2⟩).2
    have hlt2 : (e₃ ⟨y, hy3⟩).1 < c := (e₃ ⟨y, hy3⟩).2
    have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj12 hx2
    have hy1 : y ∉ B₁ := Finset.disjoint_right.mp hdisj13 hy3
    have hy2 : y ∉ B₂ := Finset.disjoint_right.mp hdisj23 hy3
    simp only [toF, hx1, hx2, hy1, hy2, hy3, ↓reduceDIte, spiderGraph_adj_iff]
    constructor
    · intro h; omega
    · exact fun h => absurd h (hno23 hx2 hy3)
  · have hlt : (e₃ ⟨x, hx3⟩).1 < c := (e₃ ⟨x, hx3⟩).2
    have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj13 hx3
    have hx2 : x ∉ B₂ := Finset.disjoint_right.mp hdisj23 hx3
    simp only [toF, hv₀_not1, hv₀_not2, hv₀_not3, hx1, hx2, hx3, ↓reduceDIte, spiderGraph_adj_iff]
    rw [hadj_v0_3 hx3]
    constructor
    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)) <;> omega
    · intro h0; exact Or.inr (Or.inr ⟨trivial, by omega⟩)
  · have hlt1 : (e₃ ⟨x, hx3⟩).1 < c := (e₃ ⟨x, hx3⟩).2
    have hlt2 : (e₁ ⟨y, hy1⟩).1 < a := (e₁ ⟨y, hy1⟩).2
    have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj13 hx3
    have hx2 : x ∉ B₂ := Finset.disjoint_right.mp hdisj23 hx3
    simp only [toF, hx1, hx2, hx3, hy1, ↓reduceDIte, spiderGraph_adj_iff]
    constructor
    · intro h; omega
    · exact fun h => absurd (adj_symm h) (hno13 hy1 hx3)
  · have hlt1 : (e₃ ⟨x, hx3⟩).1 < c := (e₃ ⟨x, hx3⟩).2
    have hlt2 : (e₂ ⟨y, hy2⟩).1 < b := (e₂ ⟨y, hy2⟩).2
    have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj13 hx3
    have hx2 : x ∉ B₂ := Finset.disjoint_right.mp hdisj23 hx3
    have hy1 : y ∉ B₁ := Finset.disjoint_right.mp hdisj12 hy2
    simp only [toF, hx1, hx2, hx3, hy1, hy2, ↓reduceDIte, spiderGraph_adj_iff]
    constructor
    · intro h; omega
    · exact fun h => absurd (adj_symm h) (hno23 hy2 hx3)
  · have hlt1 : (e₃ ⟨x, hx3⟩).1 < c := (e₃ ⟨x, hx3⟩).2
    have hlt2 : (e₃ ⟨y, hy3⟩).1 < c := (e₃ ⟨y, hy3⟩).2
    have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj13 hx3
    have hx2 : x ∉ B₂ := Finset.disjoint_right.mp hdisj23 hx3
    have hy1 : y ∉ B₁ := Finset.disjoint_right.mp hdisj13 hy3
    have hy2 : y ∉ B₂ := Finset.disjoint_right.mp hdisj23 hy3
    simp only [toF, hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceDIte, spiderGraph_adj_iff]
    have hiff : T.Adj x y ↔ (pathGraph c).Adj (e₃ ⟨x, hx3⟩) (e₃ ⟨y, hy3⟩) :=
      (e₃.map_rel_iff (a := ⟨x, hx3⟩) (b := ⟨y, hy3⟩)).symm
    rw [hiff, pathGraph_adj]; omega

-- === Section 2: The RTree inductive bridge ===

inductive RTree : Type
  | node : List RTree → RTree

def RTree.size : RTree → ℕ
  | .node cs => 1 + (cs.map RTree.size).sum

lemma RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t with
  | node cs => simp [RTree.size]

def RTree.edges (t : RTree) : ℕ := t.size - 1

def RTree.leavesNotRoot : RTree → ℕ
  | .node cs => (cs.map fun c => match c with | .node [] => 1 | _ => c.leavesNotRoot).sum

lemma RTree.leavesNotRoot_le_edges : ∀ t : RTree, t.leavesNotRoot ≤ t.edges
  | .node [] => by simp [RTree.leavesNotRoot, RTree.edges, RTree.size]
  | .node (c :: cs) => by
    have ih_c := RTree.leavesNotRoot_le_edges c
    have ih_cs := RTree.leavesNotRoot_le_edges (.node cs)
    simp only [RTree.leavesNotRoot, RTree.edges, RTree.size, List.map_cons, List.sum_cons,
      Nat.add_sub_cancel_left] at ih_cs ⊢
    cases c with
    | node ds =>
      cases ds with
      | nil =>
        simp only [RTree.size, List.map_nil, List.sum_nil, add_zero]
        omega
      | cons d ds' =>
        have hsz : 1 ≤ (RTree.node (d :: ds')).size := RTree.size_pos _
        simp only [RTree.edges] at ih_c
        dsimp only
        omega

def RTree.homVec {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    RTree → W → ℕ
  | .node cs => fun w => (cs.map fun c => ∑ w' ∈ H.neighborFinset w, c.homVec H w').prod

lemma RTree.homVec_node_nil {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (w : W) : (RTree.node []).homVec H w = 1 := by
  simp [RTree.homVec]

lemma RTree.homVec_node_cons {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (c : RTree) (cs : List RTree) (w : W) :
    (RTree.node (c :: cs)).homVec H w =
      (∑ w' ∈ H.neighborFinset w, c.homVec H w') * (RTree.node cs).homVec H w := by
  simp [RTree.homVec]

lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

lemma list_prod_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

lemma exists_rtree_of_isTree :
    ∀ (m : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
      Fintype.card V ≤ m → ∀ (r : V),
      ∃ t : RTree,
        t.size = Fintype.card V ∧
        t.leavesNotRoot = (Finset.univ.filter fun v => v ≠ r ∧ T.degree v = 1).card ∧
        ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W),
          t.homVec H w = homAt T H r w := by
  intro m
  induction m with
  | zero =>
    intro V _ _ T _ hT hm
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | succ k ih =>
    intro V _ _ T _ hT hm r
    classical
    let N := T.neighborFinset r
    have hchild : ∀ c : N, ∃ t : RTree,
        t.size = (branchSet T hT r c.1).card ∧
        t.leavesNotRoot =
          (Finset.univ.filter fun v : { x // x ∈ (branchSet T hT r c.1 : Set V) } =>
            v ≠ ⟨c.1, self_mem_branchSet T hT⟩ ∧
            (T.induce (branchSet T hT r c.1 : Set V)).degree v = 1).card ∧
        ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W),
          t.homVec H w =
            homAt (T.induce (branchSet T hT r c.1 : Set V)) H ⟨c.1, self_mem_branchSet T hT⟩ w := by
      intro c
      have hrc : T.Adj r c.1 := (T.mem_neighborFinset r c.1).mp c.2
      have hTB := branchSet_induce_isTree T hT hrc
      have hfc : Fintype.card { x // x ∈ (branchSet T hT r c.1 : Set V) } =
          (branchSet T hT r c.1).card :=
        Fintype.card_ofFinset (branchSet T hT r c.1) (fun _ => Iff.rfl)
      have hlt : Fintype.card { x // x ∈ (branchSet T hT r c.1 : Set V) } ≤ k := by
        have := branchSet_card_lt T hT hrc
        omega
      obtain ⟨t, hsz, hlf, hhom⟩ :=
        ih (T.induce (branchSet T hT r c.1 : Set V)) hTB hlt ⟨c.1, self_mem_branchSet T hT⟩
      exact ⟨t, by rw [hsz, hfc], hlf, hhom⟩
    let f : N → RTree := fun c => (hchild c).choose
    have hf_sz : ∀ c : N, (f c).size = (branchSet T hT r c.1).card :=
      fun c => (hchild c).choose_spec.1
    have hf_lf : ∀ c : N, (f c).leavesNotRoot =
        (Finset.univ.filter fun v : { x // x ∈ (branchSet T hT r c.1 : Set V) } =>
          v ≠ ⟨c.1, self_mem_branchSet T hT⟩ ∧
          (T.induce (branchSet T hT r c.1 : Set V)).degree v = 1).card :=
      fun c => (hchild c).choose_spec.2.1
    have hf_hom : ∀ (c : N) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W),
        (f c).homVec H w =
          homAt (T.induce (branchSet T hT r c.1 : Set V)) H ⟨c.1, self_mem_branchSet T hT⟩ w :=
      fun c => (hchild c).choose_spec.2.2
    let cs : List RTree := N.attach.toList.map f
    refine ⟨RTree.node cs, ?_, ?_, ?_⟩
    · simp only [RTree.size, cs, List.map_map]
      rw [list_sum_map_toList]
      change 1 + ∑ c ∈ N.attach, (f c).size = Fintype.card V
      have hsum_eq : ∑ c ∈ N.attach, (f c).size = ∑ c ∈ N, (branchSet T hT r c).card := by
        trans (∑ c ∈ N.attach, (branchSet T hT r c.1).card)
        · exact Finset.sum_congr rfl fun c _ => hf_sz c
        · exact Finset.sum_attach N (fun c => (branchSet T hT r c).card)
      rw [hsum_eq, ← card_eq_one_add_sum_branchSet T hT r]
    · simp only [RTree.leavesNotRoot, cs, List.map_map]
      let g : N → ℕ := fun c => match f c with | .node [] => 1 | _ => (f c).leavesNotRoot
      change (N.attach.toList.map g).sum = _
      rw [list_sum_map_toList]
      have hg_eq : ∀ c : N,
          g c = ((branchSet T hT r c.1).filter fun v => T.degree v = 1).card := by
        intro c
        have hrc : T.Adj r c.1 := (T.mem_neighborFinset r c.1).mp c.2
        cases hfc_eq : f c with
        | node ds =>
          cases ds with
          | nil =>
            dsimp [g]
            rw [hfc_eq]
            have hsz1 : (branchSet T hT r c.1).card = 1 := by
              have := hf_sz c
              rw [hfc_eq] at this
              simpa [RTree.size] using this.symm
            have hdegc : T.degree c.1 = 1 := (branchSet_eq_singleton_iff T hT hrc).mp hsz1
            have hB_eq : branchSet T hT r c.1 = {c.1} := by
              obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsz1
              have hc_mem : c.1 ∈ branchSet T hT r c.1 := self_mem_branchSet T hT
              rw [hx, Finset.mem_singleton] at hc_mem
              subst hc_mem
              exact hx
            rw [hB_eq, Finset.filter_singleton, if_pos hdegc, Finset.card_singleton]
          | cons d ds' =>
            dsimp [g]
            rw [hfc_eq]
            dsimp only
            rw [← hfc_eq, hf_lf c]
            have hsz_ge2 : 2 ≤ (branchSet T hT r c.1).card := by
              have := hf_sz c
              rw [hfc_eq] at this
              have hd_pos : 1 ≤ d.size := RTree.size_pos d
              simp only [RTree.size, List.map_cons, List.sum_cons] at this
              omega
            have hdegc_ne1 : T.degree c.1 ≠ 1 := by
              intro h1
              have := (branchSet_eq_singleton_iff T hT hrc).mpr h1
              omega
            refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
            · intro v hv
              rw [Finset.mem_filter] at hv
              have hvc : v.1 ≠ c.1 := fun h => hv.2.1 (Subtype.ext h)
              rw [Finset.mem_filter]
              refine ⟨v.2, ?_⟩
              rw [← branchSet_degree_nonchild T hT hrc hvc]
              exact hv.2.2
            · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
            · intro v hv
              rw [Finset.mem_filter] at hv
              have hvc : v ≠ c.1 := fun h => hdegc_ne1 (h ▸ hv.2)
              refine ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
              · intro heq; exact hvc (congrArg Subtype.val heq)
              · rw [branchSet_degree_nonchild T hT hrc hvc]; exact hv.2
      have hsum_g : ∑ c ∈ N.attach, g c =
          ∑ c ∈ N, ((branchSet T hT r c).filter fun v => T.degree v = 1).card := by
        trans (∑ c ∈ N.attach, ((branchSet T hT r c.1).filter fun v => T.degree v = 1).card)
        · exact Finset.sum_congr rfl fun c _ => hg_eq c
        · exact Finset.sum_attach N (fun c => ((branchSet T hT r c).filter fun v => T.degree v = 1).card)
      rw [hsum_g]
      have hdisj : Set.PairwiseDisjoint (N : Set V)
          (fun c => (branchSet T hT r c).filter fun v => T.degree v = 1) := by
        intro c₁ hc₁ c₂ hc₂ hne
        exact Finset.disjoint_filter_filter
          (branchSet_disjoint T hT ((T.mem_neighborFinset r c₁).mp hc₁)
            ((T.mem_neighborFinset r c₂).mp hc₂) hne)
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hcN, hvB, hdv⟩
        have hvr : v ≠ r := fun h =>
          root_not_mem_branchSet T hT ((T.mem_neighborFinset r c).mp hcN) (h ▸ hvB)
        exact ⟨hvr, hdv⟩
      · rintro ⟨hvr, hdv⟩
        obtain ⟨c, ⟨hcN, hvB⟩, _⟩ := exists_unique_branchSet T hT hvr
        exact ⟨c, hcN, hvB, hdv⟩
    · intro W _ H _ w
      simp only [RTree.homVec, cs, List.map_map]
      change (N.attach.toList.map
          (fun c => ∑ w' ∈ H.neighborFinset w, (f c).homVec H w')).prod = _
      rw [list_prod_map_toList]
      rw [homAt_eq_prod_neighbors T hT H r w]
      rw [← Finset.prod_attach N]
      refine Finset.prod_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun w' _ => hf_hom c W H w'

-- === Section 3: Right inequality Hom(T, T) ≤ Hom(S_n, T) ≤ Hom(S_n, S_n) ===

lemma sum_neighborFinset_eq_sum_deg_mul_nat {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (g : W → ℕ) :
    ∑ w : W, ∑ w' ∈ H.neighborFinset w, g w' = ∑ w' : W, H.degree w' * g w' := by
  calc ∑ w : W, ∑ w' ∈ H.neighborFinset w, g w'
      = ∑ w : W, ∑ w' : W, (if H.Adj w w' then g w' else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext w'; simp [mem_neighborFinset]
    _ = ∑ w' : W, ∑ w : W, (if H.Adj w w' then g w' else 0) := Finset.sum_comm
    _ = ∑ w' : W, ∑ w ∈ H.neighborFinset w', g w' := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext w; simp [mem_neighborFinset, H.adj_comm]
    _ = ∑ w' : W, H.degree w' * g w' := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

lemma sum_neighborFinset_eq_sum_deg_mul_real {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (g : W → ℝ) :
    ∑ w : W, ∑ w' ∈ H.neighborFinset w, g w' = ∑ w' : W, (H.degree w' : ℝ) * g w' := by
  calc ∑ w : W, ∑ w' ∈ H.neighborFinset w, g w'
      = ∑ w : W, ∑ w' : W, (if H.Adj w w' then g w' else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext w'; simp [mem_neighborFinset]
    _ = ∑ w' : W, ∑ w : W, (if H.Adj w w' then g w' else 0) := Finset.sum_comm
    _ = ∑ w' : W, ∑ w ∈ H.neighborFinset w', g w' := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext w; simp [mem_neighborFinset, H.adj_comm]
    _ = ∑ w' : W, (H.degree w' : ℝ) * g w' := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

lemma deg_mul_sum_rpow_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → ℝ) (hf : ∀ w, 0 ≤ f w)
    (w : W) {s : ℝ} (hs : 1 ≤ s) :
    (H.degree w : ℝ) * (∑ w' ∈ H.neighborFinset w, f w') ^ s ≤
      (H.degree w : ℝ) ^ s * ∑ w' ∈ H.neighborFinset w, (f w') ^ s := by
  by_cases hd0 : H.degree w = 0
  · have hemp : H.neighborFinset w = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree]; exact hd0
    simp [hd0, hemp]
  · have hd_pos : (0 : ℝ) < H.degree w := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hcard : ((H.neighborFinset w).card : ℝ) = H.degree w := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
    have hsum_w : ∑ _w' ∈ H.neighborFinset w, (1 / (H.degree w : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp
    have hjensen := (convexOn_rpow hs).map_sum_le
      (t := H.neighborFinset w) (w := fun _ => (1 / (H.degree w : ℝ)))
      (p := f)
      (fun _ _ => by positivity) hsum_w (fun w' _ => hf w')
    simp only [smul_eq_mul] at hjensen
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hjensen
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun w' _ => hf w')] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen (show 0 ≤ (H.degree w : ℝ) * (H.degree w : ℝ) ^ s by positivity)
    have hinv : (H.degree w : ℝ) ^ s * (1 / (H.degree w : ℝ)) ^ s = 1 := by
      rw [← Real.mul_rpow (le_of_lt hd_pos) (by positivity)]
      have : (H.degree w : ℝ) * (1 / (H.degree w : ℝ)) = 1 := by field_simp
      rw [this, Real.one_rpow]
    have hL : (H.degree w : ℝ) * (H.degree w : ℝ) ^ s *
        ((1 / (H.degree w : ℝ)) ^ s * (∑ w' ∈ H.neighborFinset w, f w') ^ s) =
        (H.degree w : ℝ) * (∑ w' ∈ H.neighborFinset w, f w') ^ s := by
      calc (H.degree w : ℝ) * (H.degree w : ℝ) ^ s *
            ((1 / (H.degree w : ℝ)) ^ s * (∑ w' ∈ H.neighborFinset w, f w') ^ s)
          = (H.degree w : ℝ) * ((H.degree w : ℝ) ^ s * (1 / (H.degree w : ℝ)) ^ s) *
              (∑ w' ∈ H.neighborFinset w, f w') ^ s := by ring
        _ = (H.degree w : ℝ) * (∑ w' ∈ H.neighborFinset w, f w') ^ s := by rw [hinv, mul_one]
    have hR : (H.degree w : ℝ) * (H.degree w : ℝ) ^ s *
        (1 / (H.degree w : ℝ) * ∑ w' ∈ H.neighborFinset w, (f w') ^ s) =
        (H.degree w : ℝ) ^ s * ∑ w' ∈ H.neighborFinset w, (f w') ^ s := by
      have hd_ne : (H.degree w : ℝ) ≠ 0 := ne_of_gt hd_pos
      field_simp [hd_ne]
    linarith

lemma rpow_one_add_mul_eq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x * x ^ y = x ^ (1 + y) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_mul, Real.zero_rpow (by linarith)]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [Real.rpow_add hxp, Real.rpow_one]

lemma rtree_young_bound_aux {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    ∀ (sz : ℕ) (t : RTree), t.size ≤ sz → ∀ s : ℝ, 1 ≤ s →
      ∑ w : W, (H.degree w : ℝ) * (t.homVec H w : ℝ) ^ s ≤
        ∑ w : W, (H.degree w : ℝ) ^ (1 + (t.edges : ℝ) * s) := by
  intro sz
  induction sz with
  | zero =>
    intro t ht
    have := t.size_pos
    omega
  | succ k ih =>
    intro t ht s hs
    cases t with
    | node cs =>
      cases cs with
      | nil =>
        refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
        simp [RTree.homVec, RTree.edges, RTree.size]
      | cons c cs' =>
        cases cs' with
        | nil =>
          -- Single child: t = node [c]
          by_cases hm0 : c.edges = 0
          · -- c = node []
            have hc_eq : c = RTree.node [] := by
              cases c with
              | node ds =>
                cases ds with
                | nil => rfl
                | cons d ds' =>
                  have hd := d.size_pos
                  simp only [RTree.edges, RTree.size, List.map_cons, List.sum_cons] at hm0
                  omega
            subst hc_eq
            refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
            have hhom : (RTree.node [RTree.node []]).homVec H w = H.degree w := by
              simp [RTree.homVec, SimpleGraph.card_neighborFinset_eq_degree]
            have hed : (RTree.node [RTree.node []]).edges = 1 := by
              simp [RTree.edges, RTree.size]
            rw [hhom, hed]
            simp only [Nat.cast_one, one_mul]
            exact rpow_one_add_mul_eq _ s (Nat.cast_nonneg _) (by linarith)
          · -- c.edges = m ≥ 1
            let m : ℕ := c.edges
            have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
            have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
            have hsz_c : c.size ≤ k := by
              simp only [RTree.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero] at ht
              omega
            have hed_t : (RTree.node [c]).edges = m + 1 := by
              have hcp := c.size_pos
              simp only [m, RTree.edges, RTree.size, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, add_zero]
              omega
            have hhom_t : ∀ w : W, ((RTree.node [c]).homVec H w : ℝ) =
                ∑ w' ∈ H.neighborFinset w, (c.homVec H w' : ℝ) := by
              intro w
              simp [RTree.homVec]
            let p : ℝ := 1 / ((m : ℝ) + 1)
            let q : ℝ := (m : ℝ) / ((m : ℝ) + 1)
            have hp0 : 0 ≤ p := by dsimp [p]; positivity
            have hq0 : 0 ≤ q := by dsimp [q]; positivity
            have hpq : p + q = 1 := by dsimp [p, q]; field_simp; ring
            let s' : ℝ := s * ((m : ℝ) + 1) / (m : ℝ)
            have hs' : 1 ≤ s' := by
              dsimp [s']
              rw [le_div_iff₀ hm_real]
              nlinarith
            have hstep1 : ∑ w : W, (H.degree w : ℝ) * ((RTree.node [c]).homVec H w : ℝ) ^ s ≤
                ∑ w : W, ∑ w' ∈ H.neighborFinset w,
                  (H.degree w : ℝ) ^ s * (c.homVec H w' : ℝ) ^ s := by
              refine Finset.sum_le_sum fun w _ => ?_
              rw [hhom_t w, ← Finset.mul_sum]
              exact deg_mul_sum_rpow_le H (fun w' => (c.homVec H w' : ℝ))
                (fun w' => Nat.cast_nonneg _) w hs
            have hstep2 : ∀ w w' : W,
                (H.degree w : ℝ) ^ s * (c.homVec H w' : ℝ) ^ s ≤
                  p * (H.degree w : ℝ) ^ (s * ((m : ℝ) + 1)) +
                    q * (c.homVec H w' : ℝ) ^ s' := by
              intro w w'
              have hgm := Real.geom_mean_le_arith_mean2_weighted hp0 hq0
                (show 0 ≤ (H.degree w : ℝ) ^ (s * ((m : ℝ) + 1)) by positivity)
                (show 0 ≤ (c.homVec H w' : ℝ) ^ s' by positivity) hpq
              have ha : ((H.degree w : ℝ) ^ (s * ((m : ℝ) + 1))) ^ p = (H.degree w : ℝ) ^ s := by
                rw [← Real.rpow_mul (Nat.cast_nonneg _)]
                congr 1; dsimp [p]; field_simp
              have hb : ((c.homVec H w' : ℝ) ^ s') ^ q = (c.homVec H w' : ℝ) ^ s := by
                rw [← Real.rpow_mul (Nat.cast_nonneg _)]
                congr 1; dsimp [s', q]; field_simp
              rwa [ha, hb] at hgm
            have hsum_step2 :
                ∑ w : W, ∑ w' ∈ H.neighborFinset w,
                  (H.degree w : ℝ) ^ s * (c.homVec H w' : ℝ) ^ s ≤
                p * (∑ w : W, (H.degree w : ℝ) ^ (1 + ((m : ℝ) + 1) * s)) +
                q * (∑ w' : W, (H.degree w' : ℝ) * (c.homVec H w' : ℝ) ^ s') := by
              calc ∑ w : W, ∑ w' ∈ H.neighborFinset w,
                      (H.degree w : ℝ) ^ s * (c.homVec H w' : ℝ) ^ s
                  ≤ ∑ w : W, ∑ w' ∈ H.neighborFinset w,
                      (p * (H.degree w : ℝ) ^ (s * ((m : ℝ) + 1)) +
                        q * (c.homVec H w' : ℝ) ^ s') :=
                    Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => hstep2 w w'
                _ = (∑ w : W, ∑ _w' ∈ H.neighborFinset w,
                      p * (H.degree w : ℝ) ^ (s * ((m : ℝ) + 1))) +
                    (∑ w : W, ∑ w' ∈ H.neighborFinset w,
                      q * (c.homVec H w' : ℝ) ^ s') := by
                    simp only [Finset.sum_add_distrib]
                _ = p * (∑ w : W, (H.degree w : ℝ) ^ (1 + ((m : ℝ) + 1) * s)) +
                    q * (∑ w' : W, (H.degree w' : ℝ) * (c.homVec H w' : ℝ) ^ s') := by
                    congr 1
                    · rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun w _ => ?_
                      rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
                      have hpow : (H.degree w : ℝ) * (H.degree w : ℝ) ^ (s * ((m : ℝ) + 1)) =
                          (H.degree w : ℝ) ^ (1 + ((m : ℝ) + 1) * s) := by
                        rw [mul_comm s ((m : ℝ) + 1)]
                        exact rpow_one_add_mul_eq _ _ (Nat.cast_nonneg _) (by positivity)
                      rw [← mul_left_comm, hpow]
                    · rw [sum_neighborFinset_eq_sum_deg_mul_real H (fun w' => q * (c.homVec H w' : ℝ) ^ s'),
                        Finset.mul_sum]
                      refine Finset.sum_congr rfl fun w' _ => by ring
            have hih_c := ih c hsz_c s' hs'
            have hexp_c : 1 + (c.edges : ℝ) * s' = 1 + ((m : ℝ) + 1) * s := by
              dsimp [m, s']
              field_simp
            rw [hexp_c] at hih_c
            have hed_cast : ((RTree.node [c]).edges : ℝ) = (m : ℝ) + 1 := by
              rw [hed_t]; push_cast; rfl
            rw [hed_cast]
            calc ∑ w : W, (H.degree w : ℝ) * ((RTree.node [c]).homVec H w : ℝ) ^ s
                ≤ ∑ w : W, ∑ w' ∈ H.neighborFinset w,
                    (H.degree w : ℝ) ^ s * (c.homVec H w' : ℝ) ^ s := hstep1
              _ ≤ p * (∑ w : W, (H.degree w : ℝ) ^ (1 + ((m : ℝ) + 1) * s)) +
                  q * (∑ w' : W, (H.degree w' : ℝ) * (c.homVec H w' : ℝ) ^ s') := hsum_step2
              _ ≤ p * (∑ w : W, (H.degree w : ℝ) ^ (1 + ((m : ℝ) + 1) * s)) +
                  q * (∑ w : W, (H.degree w : ℝ) ^ (1 + ((m : ℝ) + 1) * s)) := by
                  gcongr
              _ = ∑ w : W, (H.degree w : ℝ) ^ (1 + ((m : ℝ) + 1) * s) := by
                  rw [← add_mul, hpq, one_mul]
        | cons c' cs'' =>
          -- Multiple children: split t = node (c :: c' :: cs'') into t₁ = node [c] and t₂ = node (c' :: cs'')
          let t₁ : RTree := RTree.node [c]
          let t₂ : RTree := RTree.node (c' :: cs'')
          have hc_pos : 1 ≤ c.size := c.size_pos
          have hc'_pos : 1 ≤ c'.size := c'.size_pos
          have hsz1 : t₁.size ≤ k := by
            simp only [t₁, RTree.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero] at ht ⊢
            omega
          have hsz2 : t₂.size ≤ k := by
            simp only [t₂, RTree.size, List.map_cons, List.sum_cons] at ht ⊢
            omega
          let m₁ : ℕ := t₁.edges
          let m₂ : ℕ := t₂.edges
          have hm1_pos : 1 ≤ m₁ := by
            simp only [m₁, t₁, RTree.edges, RTree.size, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]
            omega
          have hm2_pos : 1 ≤ m₂ := by
            simp only [m₂, t₂, RTree.edges, RTree.size, List.map_cons, List.sum_cons]
            omega
          have hm1_real : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm1_pos
          have hm2_real : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm2_pos
          have hm_sum : (RTree.node (c :: c' :: cs'')).edges = m₁ + m₂ := by
            simp only [m₁, m₂, t₁, t₂, RTree.edges, RTree.size, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]
            omega
          let p : ℝ := (m₁ : ℝ) / ((m₁ : ℝ) + (m₂ : ℝ))
          let q : ℝ := (m₂ : ℝ) / ((m₁ : ℝ) + (m₂ : ℝ))
          have hp0 : 0 ≤ p := by dsimp [p]; positivity
          have hq0 : 0 ≤ q := by dsimp [q]; positivity
          have hpq : p + q = 1 := by dsimp [p, q]; field_simp
          let s₁ : ℝ := s * ((m₁ : ℝ) + (m₂ : ℝ)) / (m₁ : ℝ)
          let s₂ : ℝ := s * ((m₁ : ℝ) + (m₂ : ℝ)) / (m₂ : ℝ)
          have hs₁ : 1 ≤ s₁ := by dsimp [s₁]; rw [le_div_iff₀ hm1_real]; nlinarith
          have hs₂ : 1 ≤ s₂ := by dsimp [s₂]; rw [le_div_iff₀ hm2_real]; nlinarith
          have hhom_split : ∀ w : W,
              ((RTree.node (c :: c' :: cs'')).homVec H w : ℝ) =
                (t₁.homVec H w : ℝ) * (t₂.homVec H w : ℝ) := by
            intro w
            simp [t₁, t₂, RTree.homVec]
          have hpt : ∀ w : W,
              (H.degree w : ℝ) * ((RTree.node (c :: c' :: cs'')).homVec H w : ℝ) ^ s ≤
                p * ((H.degree w : ℝ) * (t₁.homVec H w : ℝ) ^ s₁) +
                q * ((H.degree w : ℝ) * (t₂.homVec H w : ℝ) ^ s₂) := by
            intro w
            rw [hhom_split w, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            have hgm := Real.geom_mean_le_arith_mean2_weighted hp0 hq0
              (show 0 ≤ (t₁.homVec H w : ℝ) ^ s₁ by positivity)
              (show 0 ≤ (t₂.homVec H w : ℝ) ^ s₂ by positivity) hpq
            have ha : ((t₁.homVec H w : ℝ) ^ s₁) ^ p = (t₁.homVec H w : ℝ) ^ s := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _)]
              congr 1; dsimp [s₁, p]; field_simp
            have hb : ((t₂.homVec H w : ℝ) ^ s₂) ^ q = (t₂.homVec H w : ℝ) ^ s := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _)]
              congr 1; dsimp [s₂, q]; field_simp
            rw [ha, hb] at hgm
            have hmul := mul_le_mul_of_nonneg_left hgm (Nat.cast_nonneg (H.degree w))
            linarith
          have hih1 := ih t₁ hsz1 s₁ hs₁
          have hih2 := ih t₂ hsz2 s₂ hs₂
          have hexp1 : 1 + (t₁.edges : ℝ) * s₁ = 1 + ((m₁ : ℝ) + (m₂ : ℝ)) * s := by
            change 1 + (m₁ : ℝ) * (s * ((m₁ : ℝ) + (m₂ : ℝ)) / (m₁ : ℝ)) = _
            field_simp
          have hexp2 : 1 + (t₂.edges : ℝ) * s₂ = 1 + ((m₁ : ℝ) + (m₂ : ℝ)) * s := by
            change 1 + (m₂ : ℝ) * (s * ((m₁ : ℝ) + (m₂ : ℝ)) / (m₂ : ℝ)) = _
            field_simp
          rw [hexp1] at hih1
          rw [hexp2] at hih2
          have hed_cast : ((RTree.node (c :: c' :: cs'')).edges : ℝ) = (m₁ : ℝ) + (m₂ : ℝ) := by
            rw [hm_sum]; push_cast; rfl
          rw [hed_cast]
          calc ∑ w : W, (H.degree w : ℝ) * ((RTree.node (c :: c' :: cs'')).homVec H w : ℝ) ^ s
              ≤ ∑ w : W, (p * ((H.degree w : ℝ) * (t₁.homVec H w : ℝ) ^ s₁) +
                  q * ((H.degree w : ℝ) * (t₂.homVec H w : ℝ) ^ s₂)) :=
                Finset.sum_le_sum fun w _ => hpt w
            _ = p * (∑ w : W, (H.degree w : ℝ) * (t₁.homVec H w : ℝ) ^ s₁) +
                q * (∑ w : W, (H.degree w : ℝ) * (t₂.homVec H w : ℝ) ^ s₂) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ p * (∑ w : W, (H.degree w : ℝ) ^ (1 + ((m₁ : ℝ) + (m₂ : ℝ)) * s)) +
                q * (∑ w : W, (H.degree w : ℝ) ^ (1 + ((m₁ : ℝ) + (m₂ : ℝ)) * s)) := by
                gcongr
            _ = ∑ w : W, (H.degree w : ℝ) ^ (1 + ((m₁ : ℝ) + (m₂ : ℝ)) * s) := by
                rw [← add_mul, hpq, one_mul]

lemma rtree_young_bound {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (t : RTree) (s : ℝ) (hs : 1 ≤ s) :
    ∑ w : W, (H.degree w : ℝ) * (t.homVec H w : ℝ) ^ s ≤
      ∑ w : W, (H.degree w : ℝ) ^ (1 + (t.edges : ℝ) * s) :=
  rtree_young_bound_aux H t.size t le_rfl s hs

theorem hom_le_starG {W : Type} [Fintype W] (n : ℕ) (hn : 2 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    Nat.card (T →g H) ≤ Nat.card (starG n →g H) := by
  classical
  have hleaf := tree_leaf_count_eq T hT (by rw [Fintype.card_fin]; omega)
  have hpos : 0 < (Finset.univ.filter fun v => T.degree v = 1).card := by omega
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp hpos
  have hℓ_deg : T.degree ℓ = 1 := (Finset.mem_filter.mp hℓ).2
  have hcardN : (T.neighborFinset ℓ).card = 1 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcardN
  have hℓr : T.Adj ℓ r := (T.mem_neighborFinset ℓ r).mp (by rw [hr_eq]; simp)
  have hTB : (T.induce (branchSet T hT ℓ r : Set (Fin n))).IsTree :=
    branchSet_induce_isTree T hT hℓr
  have hB_card : (branchSet T hT ℓ r).card = n - 1 := by
    have hsum := card_eq_one_add_sum_branchSet T hT ℓ
    rw [Fintype.card_fin, hr_eq, Finset.sum_singleton] at hsum
    omega
  have hB_fcard : Fintype.card { x // x ∈ (branchSet T hT ℓ r : Set (Fin n)) } = n - 1 :=
    (Fintype.card_ofFinset (branchSet T hT ℓ r) (fun _ => Iff.rfl)).trans hB_card
  obtain ⟨t, ht_sz, _, ht_hom⟩ := exists_rtree_of_isTree (n - 1)
    (T.induce (branchSet T hT ℓ r : Set (Fin n))) hTB (le_of_eq hB_fcard)
    ⟨r, self_mem_branchSet T hT⟩
  have hhom_T : Nat.card (T →g H) = ∑ w : W, H.degree w * t.homVec H w := by
    rw [card_hom_eq_sum_homAt T H ℓ]
    have h1 : ∀ w : W, homAt T H ℓ w = ∑ w' ∈ H.neighborFinset w, t.homVec H w' := by
      intro w
      rw [homAt_eq_prod_neighbors T hT H ℓ w, hr_eq, Finset.prod_singleton]
      refine Finset.sum_congr rfl fun w' _ => (ht_hom W H w').symm
    simp_rw [h1]
    exact sum_neighborFinset_eq_sum_deg_mul_nat H (fun w' => t.homVec H w')
  rw [hhom_T, card_hom_starG n (by omega) H]
  rw [← @Nat.cast_le ℝ]
  push_cast
  have hy := rtree_young_bound H t 1 le_rfl
  have hed : t.edges = n - 2 := by
    simp only [RTree.edges, ht_sz, hB_fcard]
    omega
  have hexp : 1 + (t.edges : ℝ) * 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [hed, mul_one]
    have : 1 + (n - 2) = n - 1 := by omega
    rw [← this]
    push_cast
    ring
  simpa only [Real.rpow_one, hexp, Real.rpow_natCast] using hy

lemma pow_add_pow_le (a b k : ℕ) :
    (a + 1) ^ k + (b + 1) ^ k ≤ (a + b + 1) ^ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ (a + 1) ^ k := Nat.one_le_pow k (a + 1) (by omega)
    have h2 : 1 ≤ (b + 1) ^ k := Nat.one_le_pow k (b + 1) (by omega)
    have h3 : (a + 1) ^ (k + 1) = (a + 1) * (a + 1) ^ k := by ring
    have h4 : (b + 1) ^ (k + 1) = (b + 1) * (b + 1) ^ k := by ring
    have h5 : (a + b + 1) ^ (k + 1) = (a + b + 1) * (a + b + 1) ^ k := by ring
    nlinarith

lemma sum_pow_le_star {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ) (k : ℕ)
    (hs : s.Nonempty) (hd : ∀ i ∈ s, 1 ≤ d i) :
    ∑ i ∈ s, (d i) ^ k ≤ (∑ i ∈ s, d i - (s.card - 1)) ^ k + (s.card - 1) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x s hx ih =>
    by_cases hse : s.Nonempty
    · have hdx : 1 ≤ d x := hd x (Finset.mem_insert_self x s)
      have hds : ∀ i ∈ s, 1 ≤ d i := fun i hi => hd i (Finset.mem_insert_of_mem hi)
      have hih := ih hse hds
      have hsc : 1 ≤ s.card := Finset.card_pos.mpr hse
      have hsum_ge : s.card ≤ ∑ i ∈ s, d i := by
        calc s.card = ∑ _i ∈ s, 1 := by simp
          _ ≤ ∑ i ∈ s, d i := Finset.sum_le_sum fun i hi => hds i hi
      let a := d x - 1
      let b := ∑ i ∈ s, d i - (s.card - 1) - 1
      have ha : d x = a + 1 := by omega
      have hb : ∑ i ∈ s, d i - (s.card - 1) = b + 1 := by omega
      have hcomb : ∑ i ∈ insert x s, d i - ((insert x s).card - 1) = a + b + 1 := by
        rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
        omega
      rw [Finset.sum_insert hx, hcomb, Finset.card_insert_of_notMem hx, Nat.add_sub_cancel]
      have hpow := pow_add_pow_le a b k
      rw [ha]
      rw [hb] at hih
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      simp

theorem main_right (n : ℕ) (hn : 2 ≤ n) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    Nat.card (T →g T) ≤ Nat.card (starG n →g starG n) := by
  classical
  calc Nat.card (T →g T)
      ≤ Nat.card (starG n →g T) := hom_le_starG n hn T hT T
    _ = ∑ v : Fin n, (T.degree v) ^ (n - 1) := card_hom_starG n (by omega) T
    _ ≤ (∑ v : Fin n, T.degree v - (Finset.univ.card - 1)) ^ (n - 1) +
          (Finset.univ.card - 1) := by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        exact sum_pow_le_star Finset.univ (fun v => T.degree v) (n - 1) hne
          (fun v _ => tree_pos_degree T hT (by rw [Fintype.card_fin]; omega) v)
    _ = (n - 1) ^ (n - 1) + (n - 1) := by
        rw [tree_sum_degrees T hT, Finset.card_univ, Fintype.card_fin]
        have : 2 * (n - 1) - (n - 1) = n - 1 := by omega
        rw [this]
    _ = Nat.card (starG n →g starG n) := (card_hom_starG_starG n hn).symm

-- === Section 4: Left inequality part 1 Hom(P_n, P_n) ≤ Hom(T, P_n) ===

-- --- 4A. Symmetric unimodality and dominance on even paths ---

def IsSym {r : ℕ} (f : Fin (2 * r) → ℕ) : Prop :=
  ∀ i : Fin (2 * r), f i = f i.rev

def IsSymUnimodal {r : ℕ} (f : Fin (2 * r) → ℕ) : Prop :=
  IsSym f ∧ ∀ i j : Fin (2 * r), i.1 ≤ j.1 → j.1 < r → f i ≤ f j

def symIcc (r k : ℕ) : Finset (Fin (2 * r)) :=
  Finset.univ.filter fun i : Fin (2 * r) => k ≤ i.1 ∧ i.1 < 2 * r - k

def DomLe {r : ℕ} (a b : Fin (2 * r) → ℕ) : Prop :=
  ∀ k ≤ r, ∑ i ∈ symIcc r k, a i ≤ ∑ i ∈ symIcc r k, b i

lemma isSymUnimodal_const {r : ℕ} (c : ℕ) : IsSymUnimodal (r := r) (fun _ => c) :=
  ⟨fun _ => rfl, fun _ _ _ _ => le_rfl⟩

lemma isSymUnimodal_mul {r : ℕ} {f g : Fin (2 * r) → ℕ}
    (hf : IsSymUnimodal f) (hg : IsSymUnimodal g) :
    IsSymUnimodal (fun i => f i * g i) :=
  ⟨fun i => by dsimp only; rw [hf.1 i, hg.1 i],
   fun i j hij hj => Nat.mul_le_mul (hf.2 i j hij hj) (hg.2 i j hij hj)⟩

lemma pathGraph_adj_rev {m : ℕ} (i j : Fin m) :
    (pathGraph m).Adj i.rev j.rev ↔ (pathGraph m).Adj i j := by
  simp only [pathGraph_adj, Fin.val_rev]
  omega

lemma pathGraph_step_eq {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℕ) (i : Fin m)
    [DecidableRel (pathGraph m).Adj] :
    (∑ j ∈ (pathGraph m).neighborFinset i, f j) =
      (if h0 : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) +
      (if h1 : i.1 + 1 < m then f ⟨i.1 + 1, h1⟩ else 0) := by
  by_cases h0 : 0 < i.1
  · by_cases h1 : i.1 + 1 < m
    · let a : Fin m := ⟨i.1 - 1, by omega⟩
      let b : Fin m := ⟨i.1 + 1, h1⟩
      have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hN : (pathGraph m).neighborFinset i = {a, b} := by
        ext x
        simp only [mem_neighborFinset, pathGraph_adj, mem_insert, mem_singleton, Fin.ext_iff, a, b]
        omega
      rw [hN, Finset.sum_pair hab, dif_pos h0, dif_pos h1]
    · have hN : (pathGraph m).neighborFinset i = {⟨i.1 - 1, by omega⟩} := by
        ext x
        simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff]
        omega
      rw [hN, Finset.sum_singleton, dif_pos h0, dif_neg h1, add_zero]
  · have h1 : i.1 + 1 < m := by omega
    have hN : (pathGraph m).neighborFinset i = {⟨i.1 + 1, h1⟩} := by
      ext x
      simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff]
      omega
    rw [hN, Finset.sum_singleton, dif_neg h0, dif_pos h1, zero_add]

lemma pathStep_isSymUnimodal {r : ℕ} (hr : 1 ≤ r) {f : Fin (2 * r) → ℕ}
    [DecidableRel (pathGraph (2 * r)).Adj] (hf : IsSymUnimodal f) :
    IsSymUnimodal (fun i => ∑ j ∈ (pathGraph (2 * r)).neighborFinset i, f j) := by
  constructor
  · intro i
    refine Finset.sum_bij (fun j _ => j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_neighborFinset] at hj ⊢
      exact (pathGraph_adj_rev i j).mpr hj
    · intro j₁ _ j₂ _ h; exact Fin.rev_injective h
    · intro j hj
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      rw [mem_neighborFinset] at hj ⊢
      rw [← pathGraph_adj_rev, Fin.rev_rev]
      exact hj
    · intro j _; exact hf.1 j
  · have hstep : ∀ t : ℕ, (ht : t + 1 < r) →
        (∑ j ∈ (pathGraph (2 * r)).neighborFinset ⟨t, by omega⟩, f j) ≤
        (∑ j ∈ (pathGraph (2 * r)).neighborFinset ⟨t + 1, by omega⟩, f j) := by
      intro t ht
      rw [pathGraph_step_eq (by omega), pathGraph_step_eq (by omega)]
      have hsucc : f ⟨t + 1, by omega⟩ ≤ f ⟨t + 2, by omega⟩ := by
        by_cases hlt : t + 2 < r
        · exact hf.2 ⟨t + 1, by omega⟩ ⟨t + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · have hrev : (⟨t + 1, by omega⟩ : Fin (2 * r)).rev = ⟨t + 2, by omega⟩ := by
            apply Fin.ext; simp only [Fin.val_rev]; omega
          rw [← hrev, ← hf.1]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [Nat.lt_irrefl, ↓reduceDIte, zero_add, Nat.zero_lt_succ]
        rw [dif_pos (by omega), dif_pos (by omega)]
        have hle : f ⟨1, by omega⟩ ≤ f ⟨1 + 1, by omega⟩ := by
          convert hsucc using 2
        omega
      · rw [dif_pos (by dsimp; omega), dif_pos (by dsimp; omega),
            dif_pos (by dsimp; omega), dif_pos (by dsimp; omega)]
        have hprev : f ⟨t - 1, by omega⟩ ≤ f ⟨t, by omega⟩ :=
          hf.2 ⟨t - 1, by omega⟩ ⟨t, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        refine Nat.add_le_add ?_ ?_
        · convert hprev using 2
          ext; dsimp
        · convert hsucc using 2
    intro i j hij hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have heq : i = j := Fin.ext (by omega)
      subst heq; exact le_rfl
    | succ d ih =>
      have hj' : i.1 + d < r := by omega
      have h1 := ih ⟨i.1 + d, by omega⟩ (by dsimp; omega) hj' rfl
      have h2 := hstep (i.1 + d) (by omega)
      have hj_eq : (⟨i.1 + d + 1, by omega⟩ : Fin (2 * r)) = j := Fin.ext (by dsimp; omega)
      rw [hj_eq] at h2
      exact le_trans h1 h2

lemma rtree_homVec_even_path_isSymUnimodal {r : ℕ} (hr : 1 ≤ r)
    [DecidableRel (pathGraph (2 * r)).Adj] :
    ∀ t : RTree, IsSymUnimodal (t.homVec (pathGraph (2 * r)))
  | .node [] => by
      simpa [RTree.homVec] using isSymUnimodal_const (r := r) 1
  | .node (c :: cs) => by
      have ih_c := rtree_homVec_even_path_isSymUnimodal hr c
      have ih_cs := rtree_homVec_even_path_isSymUnimodal hr (.node cs)
      have h2 := isSymUnimodal_mul (pathStep_isSymUnimodal hr ih_c) ih_cs
      exact ⟨fun i => by rw [RTree.homVec_node_cons, RTree.homVec_node_cons]; exact h2.1 i,
        fun i j hij hj => by rw [RTree.homVec_node_cons, RTree.homVec_node_cons]; exact h2.2 i j hij hj⟩

lemma sum_symIcc_eq_two_mul_half {r : ℕ} {f : Fin (2 * r) → ℕ}
    (hf : IsSym f) (k : ℕ) (hk : k ≤ r) :
    ∑ i ∈ symIcc r k, f i =
      2 * ∑ j ∈ Finset.Ico k r, (if hj : j < 2 * r then f ⟨j, hj⟩ else 0) := by
  let L : Finset (Fin (2 * r)) := Finset.univ.filter fun i => k ≤ i.1 ∧ i.1 < r
  let R : Finset (Fin (2 * r)) := Finset.univ.filter fun i => r ≤ i.1 ∧ i.1 < 2 * r - k
  have hpart : symIcc r k = L ∪ R := by
    ext i
    simp only [symIcc, L, R, mem_union, mem_filter, mem_univ, true_and]
    omega
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hL hR
    simp only [L, R, mem_filter, mem_univ, true_and] at hL hR
    omega
  have hL_eq : ∑ i ∈ L, f i =
      ∑ j ∈ Finset.Ico k r, (if hj : j < 2 * r then f ⟨j, hj⟩ else 0) := by
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [L, mem_filter, mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp only [L, mem_filter, mem_univ, true_and]; exact hj'
    · intro i _
      simp [i.2]
  have hR_eq : ∑ i ∈ R, f i = ∑ i ∈ L, f i := by
    refine Finset.sum_bij (fun i _ => i.rev) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [R, L, mem_filter, mem_univ, true_and, Fin.val_rev] at hi ⊢
      omega
    · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
    · intro i hi
      simp only [L, mem_filter, mem_univ, true_and] at hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      simp only [R, mem_filter, mem_univ, true_and, Fin.val_rev]
      omega
    · intro i _; exact hf i
  rw [hpart, Finset.sum_union hdisj, hR_eq, hL_eq]
  omega

lemma abel_dom_nat (A B : ℕ → ℕ) (r : ℕ)
    (hdom : ∀ k ≤ r, ∑ j ∈ Finset.Ico k r, A j ≤ ∑ j ∈ Finset.Ico k r, B j) :
    ∀ (d : ℕ), d ≤ r → ∀ (C : ℕ → ℕ),
      (∀ i j, r - d ≤ i → i ≤ j → j < r → C i ≤ C j) →
      ∑ j ∈ Finset.Ico (r - d) r, A j * C j ≤ ∑ j ∈ Finset.Ico (r - d) r, B j * C j := by
  intro d
  induction d with
  | zero =>
    intro _ C _
    simp
  | succ d ih =>
    intro hd C hC
    let k := r - (d + 1)
    have hk_lt : k < r := by omega
    have hk1 : k + 1 = r - d := by omega
    let C' : ℕ → ℕ := fun j => C j - C k
    have hC' : ∀ i j, r - d ≤ i → i ≤ j → j < r → C' i ≤ C' j := by
      intro i j hi hij hj
      exact Nat.sub_le_sub_right (hC i j (by omega) hij hj) (C k)
    have hih := ih (by omega) C' hC'
    have hsplit : ∀ F : ℕ → ℕ,
        ∑ j ∈ Finset.Ico k r, F j * C j =
          (∑ j ∈ Finset.Ico k r, F j) * C k + ∑ j ∈ Finset.Ico (r - d) r, F j * C' j := by
      intro F
      rw [Finset.sum_mul]
      have hdecomp : ∑ j ∈ Finset.Ico k r, F j * C j =
          ∑ j ∈ Finset.Ico k r, (F j * C k + F j * C' j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Ico.mp hj
        have hle : C k ≤ C j := hC k j le_rfl hj'.1 hj'.2
        dsimp [C']
        rw [← Nat.mul_add, Nat.add_sub_of_le hle]
      rw [hdecomp, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_sum_Ico_succ_bot hk_lt]
      simp [C', hk1]
    change ∑ j ∈ Finset.Ico k r, A j * C j ≤ ∑ j ∈ Finset.Ico k r, B j * C j
    rw [hsplit A, hsplit B]
    have hbase := Nat.mul_le_mul_right (C k) (hdom k (by omega))
    omega

lemma domLe_mul_right {r : ℕ} {a b c : Fin (2 * r) → ℕ}
    (ha : IsSym a) (hb : IsSym b) (hc : IsSymUnimodal c) (hdom : DomLe a b) :
    DomLe (fun i => a i * c i) (fun i => b i * c i) := by
  intro k hk
  have hac : IsSym (fun i => a i * c i) := fun i => by dsimp only; rw [ha i, hc.1 i]
  have hbc : IsSym (fun i => b i * c i) := fun i => by dsimp only; rw [hb i, hc.1 i]
  rw [sum_symIcc_eq_two_mul_half hac k hk, sum_symIcc_eq_two_mul_half hbc k hk]
  refine Nat.mul_le_mul_left 2 ?_
  let A : ℕ → ℕ := fun j => if hj : j < 2 * r then a ⟨j, hj⟩ else 0
  let B : ℕ → ℕ := fun j => if hj : j < 2 * r then b ⟨j, hj⟩ else 0
  let C : ℕ → ℕ := fun j => if hj : j < 2 * r then c ⟨j, hj⟩ else 0
  have hdom' : ∀ m ≤ r, ∑ j ∈ Finset.Ico m r, A j ≤ ∑ j ∈ Finset.Ico m r, B j := by
    intro m hm
    have h := hdom m hm
    rw [sum_symIcc_eq_two_mul_half ha m hm, sum_symIcc_eq_two_mul_half hb m hm] at h
    dsimp only [A, B]
    omega
  have hC : ∀ i j, r - (r - k) ≤ i → i ≤ j → j < r → C i ≤ C j := by
    intro i j _ hij hj
    simp only [C, show i < 2 * r by omega, show j < 2 * r by omega, ↓reduceDIte]
    exact hc.2 ⟨i, by omega⟩ ⟨j, by omega⟩ hij hj
  have habel := abel_dom_nat A B r hdom' (r - k) (Nat.sub_le r k) C hC
  have hrk : r - (r - k) = k := Nat.sub_sub_self hk
  rw [hrk] at habel
  have hL : ∑ j ∈ Finset.Ico k r, A j * C j =
      ∑ j ∈ Finset.Ico k r, (if hj : j < 2 * r then a ⟨j, hj⟩ * c ⟨j, hj⟩ else 0) :=
    Finset.sum_congr rfl fun j hj => by
      have := (Finset.mem_Ico.mp hj).2
      simp only [A, C, show j < 2 * r by omega, ↓reduceDIte]
  have hR : ∑ j ∈ Finset.Ico k r, B j * C j =
      ∑ j ∈ Finset.Ico k r, (if hj : j < 2 * r then b ⟨j, hj⟩ * c ⟨j, hj⟩ else 0) :=
    Finset.sum_congr rfl fun j hj => by
      have := (Finset.mem_Ico.mp hj).2
      simp only [B, C, show j < 2 * r by omega, ↓reduceDIte]
  rwa [hL, hR] at habel

lemma domLe_sym_matrix_mul {r : ℕ} {a : Fin (2 * r) → ℕ}
    (ha : IsSymUnimodal a) (M : Fin (2 * r) → Fin (2 * r) → ℕ)
    (hM : ∀ i j, M i j = M j i) :
    DomLe (fun j => ∑ i, a i * M i j) (fun j => a j * ∑ i, M i j) := by
  intro k hk
  let I := symIcc r k
  have hle_out : ∀ {i j : Fin (2 * r)}, i ∉ I → j ∈ I → a i ≤ a j := by
    intro i j hi hj
    simp only [I, symIcc, mem_filter, mem_univ, true_and] at hi hj
    let di := min i.1 (2 * r - 1 - i.1)
    let dj := min j.1 (2 * r - 1 - j.1)
    have hdi_eq : a i = a ⟨di, by omega⟩ := by
      by_cases hlt : i.1 < r
      · congr 1; apply Fin.ext; dsimp [di]; omega
      · rw [ha.1 i]; congr 1; apply Fin.ext; simp only [Fin.val_rev]; dsimp [di]; omega
    have hdj_eq : a j = a ⟨dj, by omega⟩ := by
      by_cases hlt : j.1 < r
      · congr 1; apply Fin.ext; dsimp [dj]; omega
      · rw [ha.1 j]; congr 1; apply Fin.ext; simp only [Fin.val_rev]; dsimp [dj]; omega
    rw [hdi_eq, hdj_eq]
    exact ha.2 ⟨di, by omega⟩ ⟨dj, by omega⟩ (by dsimp [di, dj]; omega) (by dsimp [dj]; omega)
  have hL : ∑ j ∈ I, ∑ i : Fin (2 * r), a i * M i j =
      (∑ j ∈ I, ∑ i ∈ I, a i * M i j) + ∑ j ∈ I, ∑ i ∈ Iᶜ, a i * M i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Finset.sum_add_sum_compl I (fun i => a i * M i j)).symm
  have hR : ∑ j ∈ I, a j * ∑ i : Fin (2 * r), M i j =
      (∑ j ∈ I, ∑ i ∈ I, a j * M i j) + ∑ j ∈ I, ∑ i ∈ Iᶜ, a j * M i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_add_sum_compl I (fun i => a j * M i j)).symm
  have hdiag : ∑ j ∈ I, ∑ i ∈ I, a i * M i j = ∑ j ∈ I, ∑ i ∈ I, a j * M i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hM j i]
  have hoff : ∑ j ∈ I, ∑ i ∈ Iᶜ, a i * M i j ≤ ∑ j ∈ I, ∑ i ∈ Iᶜ, a j * M i j := by
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_
    exact Nat.mul_le_mul_right _ (hle_out (Finset.mem_compl.mp hi) hj)
  change ∑ j ∈ I, ∑ i : Fin (2 * r), a i * M i j ≤ ∑ j ∈ I, a j * ∑ i : Fin (2 * r), M i j
  rw [hL, hR, hdiag]
  omega

def pathWalks (m : ℕ) [DecidableRel (pathGraph m).Adj] : ℕ → Fin m → Fin m → ℕ
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => ∑ u ∈ (pathGraph m).neighborFinset i, pathWalks m k u j

lemma pathWalks_succ_right (m : ℕ) [DecidableRel (pathGraph m).Adj] :
    ∀ k (i j : Fin m),
      pathWalks m (k + 1) i j = ∑ v ∈ (pathGraph m).neighborFinset j, pathWalks m k i v := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pathWalks]
    have hL : ∑ u ∈ (pathGraph m).neighborFinset i, (if u = j then 1 else 0) =
        if j ∈ (pathGraph m).neighborFinset i then 1 else 0 := by simp
    have hR : ∑ v ∈ (pathGraph m).neighborFinset j, (if i = v then 1 else 0) =
        if i ∈ (pathGraph m).neighborFinset j then 1 else 0 := by simp
    rw [hL, hR]
    by_cases hij : (pathGraph m).Adj i j
    · simp [mem_neighborFinset, hij, adj_symm hij]
    · have hji : ¬(pathGraph m).Adj j i := fun h => hij (adj_symm h)
      simp [mem_neighborFinset, hij, hji]
  | succ k ih =>
    intro i j
    calc pathWalks m (k + 2) i j
        = ∑ u ∈ (pathGraph m).neighborFinset i, pathWalks m (k + 1) u j := rfl
      _ = ∑ u ∈ (pathGraph m).neighborFinset i,
            ∑ v ∈ (pathGraph m).neighborFinset j, pathWalks m k u v := by
          refine Finset.sum_congr rfl fun u _ => ih u j
      _ = ∑ v ∈ (pathGraph m).neighborFinset j,
            ∑ u ∈ (pathGraph m).neighborFinset i, pathWalks m k u v := Finset.sum_comm
      _ = ∑ v ∈ (pathGraph m).neighborFinset j, pathWalks m (k + 1) i v := rfl

lemma pathWalks_symm (m : ℕ) [DecidableRel (pathGraph m).Adj] :
    ∀ k (i j : Fin m), pathWalks m k i j = pathWalks m k j i := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pathWalks, eq_comm]
  | succ k ih =>
    intro i j
    rw [pathWalks_succ_right m k j i]
    exact Finset.sum_congr rfl fun u _ => ih u j

lemma pathWalks_rev (m : ℕ) [DecidableRel (pathGraph m).Adj] :
    ∀ k (i j : Fin m), pathWalks m k i.rev j.rev = pathWalks m k i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pathWalks, Fin.rev_inj]
  | succ k ih =>
    intro i j
    simp only [pathWalks]
    refine Finset.sum_bij (fun u _ => u.rev) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_neighborFinset] at hu ⊢
      rw [← pathGraph_adj_rev, Fin.rev_rev]
      exact hu
    · intro u₁ _ u₂ _ h; exact Fin.rev_injective h
    · intro u hu
      refine ⟨u.rev, ?_, Fin.rev_rev u⟩
      rw [mem_neighborFinset] at hu ⊢
      exact (pathGraph_adj_rev i u).mpr hu
    · intro u _
      have := ih u.rev j
      rwa [Fin.rev_rev] at this

-- --- 4B. Walk helpers and Reverse-KC leaf-count induction into even paths ---

lemma walk_map_induce {V : Type*} {G : SimpleGraph V} (s : Set V) {u v : V}
    (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ s) :
    (w.induce s hw).map (SimpleGraph.Embedding.induce (G := G) s).toHom = w := by
  induction w with
  | nil => rfl
  | cons h w' ih =>
    simp only [Walk.induce_cons, Walk.map_cons]
    congr 1
    exact ih _

lemma walk_getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.IsPath) {i j : ℕ}
    (hi : i ≤ w.length) (hj : j ≤ w.length) (heq : w.getVert i = w.getVert j) :
    i = j := by
  induction w generalizing i j with
  | nil => simp at hi hj; omega
  | @cons a b c h w' ih =>
    have hnodup := hw.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    have hw' : w'.IsPath := Walk.IsPath.of_cons hw
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at heq
        exact absurd (heq ▸ Walk.getVert_mem_support w' (by simp at hj; omega)) hnodup.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at heq
        exact absurd (heq.symm ▸ Walk.getVert_mem_support w' (by simp at hi; omega)) hnodup.1
      | succ j' =>
        simp only [Walk.getVert_cons_succ] at heq
        have := ih hw' (by simp at hi; omega) (by simp at hj; omega) heq
        omega

lemma walk_getElem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {i : ℕ} (hi : i < w.length) :
    w.edges[i]'(by rw [Walk.length_edges]; exact hi) = s(w.getVert i, w.getVert (i + 1)) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons a b c h w' ih =>
    cases i with
    | zero => simp [Walk.edges_cons]
    | succ i' =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih (by simp at hi; omega)

lemma isTree_join_two_trees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V)
    (hpart : ∀ v : V, v ∈ A ↔ v ∉ B)
    (hA : (G.induce (A : Set V)).IsTree) (hB : (G.induce (B : Set V)).IsTree)
    {a₀ b₀ : V} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hab : G.Adj a₀ b₀)
    (hunique : ∀ {a b : V}, a ∈ A → b ∈ B → G.Adj a b → a = a₀ ∧ b = b₀) :
    G.IsTree := by
  have : Nonempty V := ⟨a₀⟩
  have hreachA : ∀ {u v : V}, u ∈ A → v ∈ A → G.Reachable u v := by
    intro u v hu hv
    obtain ⟨w⟩ := hA.connected ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨w.map (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom⟩
  have hreachB : ∀ {u v : V}, u ∈ B → v ∈ B → G.Reachable u v := by
    intro u v hu hv
    obtain ⟨w⟩ := hB.connected ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨w.map (SimpleGraph.Embedding.induce (G := G) (B : Set V)).toHom⟩
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact hreachA hu hv
    · have hvB : v ∈ B := by by_contra h; exact hv ((hpart v).mpr h)
      exact (hreachA hu ha₀).trans ((SimpleGraph.Adj.reachable hab).trans (hreachB hb₀ hvB))
    · have huB : u ∈ B := by by_contra h; exact hu ((hpart u).mpr h)
      exact (hreachB huB hb₀).trans ((SimpleGraph.Adj.reachable (adj_symm hab)).trans (hreachA ha₀ hv))
    · have huB : u ∈ B := by by_contra h; exact hu ((hpart u).mpr h)
      have hvB : v ∈ B := by by_contra h; exact hv ((hpart v).mpr h)
      exact hreachB huB hvB
  · intro v c hc
    by_cases hallA : ∀ x ∈ c.support, x ∈ A
    · have hvA : v ∈ A := hallA v (Walk.start_mem_support c)
      let cA : (G.induce (A : Set V)).Walk ⟨v, hvA⟩ ⟨v, hvA⟩ := c.induce (A : Set V) hallA
      have hcA : cA.IsCycle := by
        have hmap := walk_map_induce (G := G) (A : Set V) c hallA
        rw [← hmap] at hc
        exact hc.of_map
      exact hA.isAcyclic _ hcA
    · by_cases hallB : ∀ x ∈ c.support, x ∈ B
      · have hvB : v ∈ B := hallB v (Walk.start_mem_support c)
        let cB : (G.induce (B : Set V)).Walk ⟨v, hvB⟩ ⟨v, hvB⟩ := c.induce (B : Set V) hallB
        have hcB : cB.IsCycle := by
          have hmap := walk_map_induce (G := G) (B : Set V) c hallB
          rw [← hmap] at hc
          exact hc.of_map
        exact hB.isAcyclic _ hcB
      · push Not at hallA hallB
        obtain ⟨xB, hxB_mem, hxB_notA⟩ := hallA
        obtain ⟨xA, hxA_mem, hxA_notB⟩ := hallB
        have hxA : xA ∈ A := (hpart xA).mpr hxA_notB
        have hxB : xB ∈ B := by by_contra h; exact hxB_notA ((hpart xB).mpr h)
        have hstep_AB : ∃ i < c.length, c.getVert i ∈ A ∧ c.getVert (i + 1) ∈ B := by
          by_contra hno
          push Not at hno
          have hstay : ∀ i, c.getVert i ∈ A → ∀ d, i + d ≤ c.length → c.getVert (i + d) ∈ A := by
            intro i hi d
            induction d with
            | zero => intro _; simpa using hi
            | succ d ihd =>
              intro hle
              have hcur : c.getVert (i + d) ∈ A := ihd (by omega)
              have hnotB := hno (i + d) (by omega) hcur
              exact (hpart _).mpr hnotB
          obtain ⟨iA, hiA_eq, hiA_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxA_mem
          obtain ⟨iB, hiB_eq, hiB_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxB_mem
          have hvA : c.getVert c.length ∈ A := by
            have := hstay iA (hiA_eq.symm ▸ hxA) (c.length - iA) (by omega)
            rwa [Nat.add_sub_of_le hiA_le] at this
          rw [Walk.getVert_length, ← Walk.getVert_zero c] at hvA
          have hB_in_A : c.getVert iB ∈ A := by
            simpa using hstay 0 hvA iB (by omega)
          rw [hiB_eq] at hB_in_A
          exact (hpart xB).mp hB_in_A hxB
        have hstep_BA : ∃ j < c.length, c.getVert j ∈ B ∧ c.getVert (j + 1) ∈ A := by
          by_contra hno
          push Not at hno
          have hstay : ∀ i, c.getVert i ∈ B → ∀ d, i + d ≤ c.length → c.getVert (i + d) ∈ B := by
            intro i hi d
            induction d with
            | zero => intro _; simpa using hi
            | succ d ihd =>
              intro hle
              have hcur : c.getVert (i + d) ∈ B := ihd (by omega)
              have hnotA := hno (i + d) (by omega) hcur
              by_contra hnotB
              exact hnotA ((hpart _).mpr hnotB)
          obtain ⟨iA, hiA_eq, hiA_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxA_mem
          obtain ⟨iB, hiB_eq, hiB_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxB_mem
          have hvB : c.getVert c.length ∈ B := by
            have := hstay iB (hiB_eq.symm ▸ hxB) (c.length - iB) (by omega)
            rwa [Nat.add_sub_of_le hiB_le] at this
          rw [Walk.getVert_length, ← Walk.getVert_zero c] at hvB
          have hA_in_B : c.getVert iA ∈ B := by
            simpa using hstay 0 hvB iA (by omega)
          rw [hiA_eq] at hA_in_B
          exact (hpart xA).mp hxA hA_in_B
        obtain ⟨i, hi_lt, hiA, hi1B⟩ := hstep_AB
        obtain ⟨j, hj_lt, hjB, hj1A⟩ := hstep_BA
        have hij : i ≠ j := fun h => by subst h; exact (hpart _).mp hiA hjB
        have hadj_i : G.Adj (c.getVert i) (c.getVert (i + 1)) := c.adj_getVert_succ hi_lt
        have hadj_j : G.Adj (c.getVert j) (c.getVert (j + 1)) := c.adj_getVert_succ hj_lt
        have ⟨hi_eq, hi1_eq⟩ := hunique hiA hi1B hadj_i
        have ⟨hj1_eq, hj_eq⟩ := hunique hj1A hjB (adj_symm hadj_j)
        have hed_i : c.edges[i]'(by rw [Walk.length_edges]; exact hi_lt) = s(a₀, b₀) := by
          rw [walk_getElem_edges c hi_lt, hi_eq, hi1_eq]
        have hed_j : c.edges[j]'(by rw [Walk.length_edges]; exact hj_lt) = s(a₀, b₀) := by
          rw [walk_getElem_edges c hj_lt, hj_eq, hj1_eq, Sym2.eq_swap]
        have hnodup := hc.edges_nodup
        rw [List.nodup_iff_injective_getElem] at hnodup
        have hfin := hnodup (a₁ := ⟨i, by rw [Walk.length_edges]; exact hi_lt⟩)
          (a₂ := ⟨j, by rw [Walk.length_edges]; exact hj_lt⟩) (hed_i.trans hed_j.symm)
        exact hij (congrArg Fin.val hfin)

lemma card_hom_split_bridge {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : Finset V) (hpart : ∀ v : V, v ∈ A ↔ v ∉ B)
    {a₀ b₀ : V} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hab : G.Adj a₀ b₀)
    (hunique : ∀ {a b : V}, a ∈ A → b ∈ B → G.Adj a b → a = a₀ ∧ b = b₀) :
    Nat.card (G →g H) =
      ∑ w : W, homAt (G.induce (A : Set V)) H ⟨a₀, ha₀⟩ w *
        ∑ w' ∈ H.neighborFinset w, homAt (G.induce (B : Set V)) H ⟨b₀, hb₀⟩ w' := by
  classical
  have : Finite (G →g H) := finite_hom G H
  have : Finite (G.induce (A : Set V) →g H) := finite_hom _ H
  have : Finite (G.induce (B : Set V) →g H) := finite_hom _ H
  let α (w : W) := { fA : G.induce (A : Set V) →g H // fA ⟨a₀, ha₀⟩ = w } ×
    { fB : G.induce (B : Set V) →g H // H.Adj w (fB ⟨b₀, hb₀⟩) }
  have hRHS_item : ∀ w : W,
      homAt (G.induce (A : Set V)) H ⟨a₀, ha₀⟩ w *
        ∑ w' ∈ H.neighborFinset w, homAt (G.induce (B : Set V)) H ⟨b₀, hb₀⟩ w' =
      Nat.card (α w) := by
    intro w
    rw [Nat.card_prod]
    congr 1
    let eB : { fB : G.induce (B : Set V) →g H // H.Adj w (fB ⟨b₀, hb₀⟩) } ≃
        Σ w' : H.neighborFinset w,
          { fB : G.induce (B : Set V) →g H // fB ⟨b₀, hb₀⟩ = w'.1 } :=
      { toFun := fun ⟨fB, hfB⟩ =>
          ⟨⟨fB ⟨b₀, hb₀⟩, (H.mem_neighborFinset w _).mpr hfB⟩, ⟨fB, rfl⟩⟩
        invFun := fun ⟨w', ⟨fB, hfB⟩⟩ =>
          ⟨fB, by rw [hfB]; exact (H.mem_neighborFinset w w'.1).mp w'.2⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨w', ⟨fB, hfB⟩⟩ => by
          cases w' with
          | mk u hu => dsimp at hfB; subst hfB; rfl }
    rw [Nat.card_congr eB, Nat.card_sigma]
    simpa [homAt] using (Finset.sum_attach (H.neighborFinset w) (fun w' =>
      homAt (G.induce (B : Set V)) H ⟨b₀, hb₀⟩ w')).symm
  have hRHS : (∑ w : W, homAt (G.induce (A : Set V)) H ⟨a₀, ha₀⟩ w *
      ∑ w' ∈ H.neighborFinset w, homAt (G.induce (B : Set V)) H ⟨b₀, hb₀⟩ w') =
      Nat.card (Σ w : W, α w) := by
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun w _ => hRHS_item w
  rw [hRHS]
  have hmemB : ∀ {v : V}, v ∉ A → v ∈ B := by
    intro v hv; by_contra h; exact hv ((hpart v).mpr h)
  let e1 : (G →g H) ≃
      { p : (G.induce (A : Set V) →g H) × (G.induce (B : Set V) →g H) //
          H.Adj (p.1 ⟨a₀, ha₀⟩) (p.2 ⟨b₀, hb₀⟩) } :=
    { toFun := fun f =>
        ⟨(f.comp (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom,
          f.comp (SimpleGraph.Embedding.induce (G := G) (B : Set V)).toHom),
         f.map_rel hab⟩
      invFun := fun ⟨(fA, fB), hAB⟩ =>
        { toFun := fun v => if hv : v ∈ A then fA ⟨v, hv⟩ else fB ⟨v, hmemB hv⟩
          map_rel' := by
            intro u v huv
            by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
            · simp only [hu, hv, ↓reduceDIte]
              exact fA.map_rel (show (G.induce (A : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
            · simp only [hu, hv, ↓reduceDIte]
              have ⟨hua, hvb⟩ := hunique hu (hmemB hv) huv
              have hu_eq : (⟨u, hu⟩ : { x // x ∈ (A : Set V) }) = ⟨a₀, ha₀⟩ := Subtype.ext hua
              have hv_eq : (⟨v, hmemB hv⟩ : { x // x ∈ (B : Set V) }) = ⟨b₀, hb₀⟩ := Subtype.ext hvb
              rw [hu_eq, hv_eq]; exact hAB
            · simp only [hu, hv, ↓reduceDIte]
              have ⟨hva, hub⟩ := hunique hv (hmemB hu) (adj_symm huv)
              have hv_eq : (⟨v, hv⟩ : { x // x ∈ (A : Set V) }) = ⟨a₀, ha₀⟩ := Subtype.ext hva
              have hu_eq : (⟨u, hmemB hu⟩ : { x // x ∈ (B : Set V) }) = ⟨b₀, hb₀⟩ := Subtype.ext hub
              rw [hu_eq, hv_eq]; exact adj_symm hAB
            · simp only [hu, hv, ↓reduceDIte]
              exact fB.map_rel (show (G.induce (B : Set V)).Adj ⟨u, hmemB hu⟩ ⟨v, hmemB hv⟩ from huv) }
      left_inv := fun f => by
        ext v
        by_cases hv : v ∈ A
        · exact dif_pos hv
        · exact dif_neg hv
      right_inv := fun ⟨(fA, fB), _⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · ext ⟨v, hv⟩; exact dif_pos hv
        · ext ⟨v, hv⟩
          have hnotA : v ∉ A := fun h => (hpart v).mp h hv
          exact dif_neg hnotA }
  let e2 : { p : (G.induce (A : Set V) →g H) × (G.induce (B : Set V) →g H) //
          H.Adj (p.1 ⟨a₀, ha₀⟩) (p.2 ⟨b₀, hb₀⟩) } ≃ Σ w : W, α w :=
    { toFun := fun ⟨(fA, fB), hAB⟩ => ⟨fA ⟨a₀, ha₀⟩, ⟨fA, rfl⟩, ⟨fB, hAB⟩⟩
      invFun := fun ⟨_, ⟨fA, hfA⟩, ⟨fB, hfB⟩⟩ => ⟨(fA, fB), hfA.symm ▸ hfB⟩
      left_inv := fun ⟨(_, _), _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, hfA⟩, ⟨_, _⟩⟩ => by subst hfA; rfl }
  exact Nat.card_congr (e1.trans e2)

noncomputable def homAt2 {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (x y : V) (w w' : W) : ℕ :=
  Nat.card { f : G →g H // f x = w ∧ f y = w' }

lemma homAt_eq_sum_homAt2_right {V W : Type*} [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (x y : V) (w : W) :
    homAt G H x w = ∑ w' : W, homAt2 G H x y w w' := by
  have : Finite (G →g H) := finite_hom G H
  let e : { f : G →g H // f x = w } ≃ Σ w' : W, { f : G →g H // f x = w ∧ f y = w' } :=
    { toFun := fun ⟨f, hf⟩ => ⟨f y, ⟨f, hf, rfl⟩⟩
      invFun := fun ⟨_, ⟨f, hf, _⟩⟩ => ⟨f, hf⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨w', ⟨f, hf, hfy⟩⟩ => by subst hfy; rfl }
  rw [homAt, Nat.card_congr e, Nat.card_sigma]
  rfl

lemma homAt_eq_sum_homAt2_left {V W : Type*} [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (x y : V) (w' : W) :
    homAt G H y w' = ∑ w : W, homAt2 G H x y w w' := by
  have : Finite (G →g H) := finite_hom G H
  let e : { f : G →g H // f y = w' } ≃ Σ w : W, { f : G →g H // f x = w ∧ f y = w' } :=
    { toFun := fun ⟨f, hf⟩ => ⟨f x, ⟨f, rfl, hf⟩⟩
      invFun := fun ⟨_, ⟨f, _, hf⟩⟩ => ⟨f, hf⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨w, ⟨f, hfx, hf⟩⟩ => by subst hfx; rfl }
  rw [homAt, Nat.card_congr e, Nat.card_sigma]
  rfl

lemma homAt2_bare_path (m : ℕ) [DecidableRel (pathGraph m).Adj] :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
        (x y : V),
        (treePath G hG x y).length = k →
        G.degree y = 1 →
        (∀ i, 0 < i → i < k → G.degree ((treePath G hG x y).getVert i) = 2) →
        ∀ (w w' : Fin m),
          homAt2 G (pathGraph m) x y w w' =
            homAt (G.induce (branchSet G hG ((treePath G hG x y).getVert 1) x : Set V))
              (pathGraph m) ⟨x, self_mem_branchSet G hG⟩ w *
            pathWalks m k w w' := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ V _ _ G _ hG x y hlen hdy hdeg w w'
    classical
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.zero_add] at hlen
      have hv1 : (treePath G hG x y).getVert 1 = y := by
        rw [← hlen]; exact Walk.getVert_length _
      have hxy : G.Adj x y := by
        have h := (treePath G hG x y).adj_getVert_succ (i := 0) (by omega)
        rw [Walk.getVert_zero, Nat.zero_add, hv1] at h
        exact h
      rw [hv1]
      have hpw1 : pathWalks m 1 w w' = if (pathGraph m).Adj w w' then 1 else 0 := by
        simp [pathWalks, mem_neighborFinset]
      rw [hpw1]
      have hy_not : y ∉ branchSet G hG y x := root_not_mem_branchSet G hG (adj_symm hxy)
      have hall_ne_y : ∀ {v : V}, v ≠ y → v ∈ branchSet G hG y x := by
        intro v hvy
        rw [mem_branchSet_compl_iff G hG hxy]
        intro hv_in
        have hcard1 : (branchSet G hG x y).card = 1 :=
          (branchSet_eq_singleton_iff G hG hxy).mpr hdy
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have hy_in : y ∈ branchSet G hG x y := self_mem_branchSet G hG
        rw [ha, Finset.mem_singleton] at hv_in hy_in
        exact hvy (hv_in.trans hy_in.symm)
      by_cases hadj : (pathGraph m).Adj w w'
      · rw [if_pos hadj, mul_one]
        let e : { f : G →g pathGraph m // f x = w ∧ f y = w' } ≃
            { g : G.induce (branchSet G hG y x : Set V) →g pathGraph m //
                g ⟨x, self_mem_branchSet G hG⟩ = w } :=
          { toFun := fun ⟨f, hfx, _⟩ =>
              ⟨f.comp (SimpleGraph.Embedding.induce (G := G) (branchSet G hG y x : Set V)).toHom,
                by simpa using hfx⟩
            invFun := fun ⟨g, hgx⟩ =>
              ⟨{ toFun := fun v => if hv : v = y then w' else g ⟨v, hall_ne_y hv⟩
                 map_rel' := by
                  intro u v huv
                  by_cases huy : u = y
                  · subst huy
                    have hvy : v ≠ u := (G.ne_of_adj huv).symm
                    have hvx : v = x := by
                      have hcardN : (G.neighborFinset u).card = 1 := by
                        rwa [SimpleGraph.card_neighborFinset_eq_degree]
                      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcardN
                      have hxN : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr (adj_symm hxy)
                      have hvN : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
                      rw [ha, Finset.mem_singleton] at hxN hvN
                      exact hvN.trans hxN.symm
                    simp only [↓reduceDIte, hvy]
                    have hv_eq : (⟨v, hall_ne_y hvy⟩ : { z // z ∈ (branchSet G hG u x : Set V) }) =
                        ⟨x, self_mem_branchSet G hG⟩ := Subtype.ext hvx
                    rw [hv_eq, hgx]
                    exact adj_symm hadj
                  · by_cases hvy : v = y
                    · subst hvy
                      have hux : u = x := by
                        have hcardN : (G.neighborFinset v).card = 1 := by
                          rwa [SimpleGraph.card_neighborFinset_eq_degree]
                        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcardN
                        have hxN : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr (adj_symm hxy)
                        have huN : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr (adj_symm huv)
                        rw [ha, Finset.mem_singleton] at hxN huN
                        exact huN.trans hxN.symm
                      simp only [huy, ↓reduceDIte]
                      have hu_eq : (⟨u, hall_ne_y huy⟩ : { z // z ∈ (branchSet G hG v x : Set V) }) =
                          ⟨x, self_mem_branchSet G hG⟩ := Subtype.ext hux
                      rw [hu_eq, hgx]
                      exact hadj
                    · simp only [huy, hvy, ↓reduceDIte]
                      exact g.map_rel (show (G.induce (branchSet G hG y x : Set V)).Adj
                        ⟨u, hall_ne_y huy⟩ ⟨v, hall_ne_y hvy⟩ from huv) },
               by
                have hxy_ne : x ≠ y := G.ne_of_adj hxy
                exact ⟨by change (if hv : x = y then w' else g ⟨x, hall_ne_y hv⟩) = w
                          rw [dif_neg hxy_ne]; exact hgx,
                       by change (if hv : y = y then w' else g ⟨y, hall_ne_y hv⟩) = w'
                          rw [dif_pos rfl]⟩⟩
            left_inv := fun ⟨f, _, hfy⟩ => by
              apply Subtype.ext; ext v
              by_cases hv : v = y
              · subst hv; simp [hfy]
              · simp [hv]
            right_inv := fun ⟨g, _⟩ => by
              apply Subtype.ext; ext ⟨v, hv⟩
              have hvy : v ≠ y := fun h => by rw [h] at hv; exact hy_not hv
              exact congrArg Fin.val (dif_neg hvy) }
        exact Nat.card_congr e
      · rw [if_neg hadj, mul_zero]
        have : IsEmpty { f : G →g pathGraph m // f x = w ∧ f y = w' } :=
          ⟨fun ⟨f, hfx, hfy⟩ => hadj (hfx ▸ hfy ▸ f.map_rel hxy)⟩
        exact Nat.card_of_isEmpty
    · have hk1 : 1 ≤ k := by omega
      set p := treePath G hG x y
      set y' := p.getVert k
      have hy'y : G.Adj y' y := by
        have h := p.adj_getVert_succ (i := k) (by omega)
        have hlen' : p.getVert (k + 1) = y := by rw [← hlen]; exact Walk.getVert_length p
        rwa [hlen'] at h
      have hcardNy : (G.neighborFinset y).card = 1 := by
        rwa [SimpleGraph.card_neighborFinset_eq_degree]
      have hNy_eq : G.neighborFinset y = {y'} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcardNy
        have hy'N : y' ∈ G.neighborFinset y := (G.mem_neighborFinset y y').mpr (adj_symm hy'y)
        rw [ha, Finset.mem_singleton] at hy'N
        rwa [← hy'N] at ha
      set B' := branchSet G hG y y'
      set G' := G.induce (B' : Set V)
      have hG' : G'.IsTree := branchSet_induce_isTree G hG (adj_symm hy'y)
      have hy_notB' : y ∉ B' := root_not_mem_branchSet G hG (adj_symm hy'y)
      have hall_B' : ∀ {v : V}, v ≠ y → v ∈ B' := by
        intro v hvy
        rw [show B' = branchSet G hG y y' from rfl, mem_branchSet_compl_iff G hG hy'y]
        intro hv_in
        have hcard1 : (branchSet G hG y' y).card = 1 :=
          (branchSet_eq_singleton_iff G hG hy'y).mpr hdy
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have hy_in : y ∈ branchSet G hG y' y := self_mem_branchSet G hG
        rw [ha, Finset.mem_singleton] at hv_in hy_in
        exact hvy (hv_in.trans hy_in.symm)
      have hxy_ne : x ≠ y := by
        intro h
        have h0 : p.getVert 0 = x := Walk.getVert_zero p
        have hL : p.getVert (k + 1) = y := by rw [← hlen]; exact Walk.getVert_length p
        have := walk_getVert_inj_of_isPath p (treePath_isPath G hG x y) (by omega) (by omega)
          (h0.trans (h.trans hL.symm))
        omega
      let x' : { z // z ∈ (B' : Set V) } := ⟨x, hall_B' hxy_ne⟩
      let y'' : { z // z ∈ (B' : Set V) } := ⟨y', self_mem_branchSet G hG⟩
      have hpeel : homAt2 G (pathGraph m) x y w w' =
          ∑ u ∈ (pathGraph m).neighborFinset w', homAt2 G' (pathGraph m) x' y'' w u := by
        have : Finite (G →g pathGraph m) := finite_hom G (pathGraph m)
        have : Finite (G' →g pathGraph m) := finite_hom G' (pathGraph m)
        let e1 : { f : G →g pathGraph m // f x = w ∧ f y = w' } ≃
            { g : G' →g pathGraph m // g x' = w ∧ (pathGraph m).Adj w' (g y'') } :=
          { toFun := fun ⟨f, hfx, hfy⟩ =>
              ⟨f.comp (SimpleGraph.Embedding.induce (G := G) (B' : Set V)).toHom,
               by simpa [x'] using hfx,
               by simpa [y'', hfy] using f.map_rel (adj_symm hy'y)⟩
            invFun := fun ⟨g, hgx, hgy⟩ =>
              ⟨{ toFun := fun v => if hv : v = y then w' else g ⟨v, hall_B' hv⟩
                 map_rel' := by
                  intro a b hab
                  by_cases hay : a = y
                  · subst hay
                    have hby : b ≠ a := (G.ne_of_adj hab).symm
                    have hby' : b = y' := by
                      have hbN : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
                      rw [hNy_eq, Finset.mem_singleton] at hbN; exact hbN
                    simp only [↓reduceDIte, hby]
                    have hb_eq : (⟨b, hall_B' hby⟩ : { z // z ∈ (B' : Set V) }) = y'' :=
                      Subtype.ext hby'
                    rw [hb_eq]; exact hgy
                  · by_cases hby : b = y
                    · subst hby
                      have hay' : a = y' := by
                        have haN : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr (adj_symm hab)
                        rw [hNy_eq, Finset.mem_singleton] at haN; exact haN
                      simp only [hay, ↓reduceDIte]
                      have ha_eq : (⟨a, hall_B' hay⟩ : { z // z ∈ (B' : Set V) }) = y'' :=
                        Subtype.ext hay'
                      rw [ha_eq]; exact adj_symm hgy
                    · simp only [hay, hby, ↓reduceDIte]
                      exact g.map_rel (show G'.Adj ⟨a, hall_B' hay⟩ ⟨b, hall_B' hby⟩ from hab) },
               ⟨by change (if hv : x = y then w' else g ⟨x, hall_B' hv⟩) = w
                   rw [dif_neg hxy_ne]; exact hgx,
                by change (if hv : y = y then w' else g ⟨y, hall_B' hv⟩) = w'
                   rw [dif_pos rfl]⟩⟩
            left_inv := fun ⟨f, _, hfy⟩ => by
              apply Subtype.ext; ext v
              by_cases hv : v = y
              · subst hv; simp [hfy]
              · simp [hv]
            right_inv := fun ⟨g, _, _⟩ => by
              apply Subtype.ext; ext ⟨v, hv⟩
              have hvy : v ≠ y := fun h => by rw [h] at hv; exact hy_notB' hv
              exact congrArg Fin.val (dif_neg hvy) }
        let e2 : { g : G' →g pathGraph m // g x' = w ∧ (pathGraph m).Adj w' (g y'') } ≃
            Σ u : (pathGraph m).neighborFinset w',
              { g : G' →g pathGraph m // g x' = w ∧ g y'' = u.1 } :=
          { toFun := fun ⟨g, hgx, hgy⟩ =>
              ⟨⟨g y'', ((pathGraph m).mem_neighborFinset w' _).mpr hgy⟩, ⟨g, hgx, rfl⟩⟩
            invFun := fun ⟨u, ⟨g, hgx, hgy⟩⟩ =>
              ⟨g, hgx, hgy ▸ ((pathGraph m).mem_neighborFinset w' u.1).mp u.2⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _, hgy⟩⟩ => by dsimp at hgy; subst hgy; rfl }
        rw [homAt2, Nat.card_congr (e1.trans e2), Nat.card_sigma]
        exact Finset.sum_attach ((pathGraph m).neighborFinset w') (fun u =>
          homAt2 G' (pathGraph m) x' y'' w u)
      have hp_memB' : ∀ i ≤ k, p.getVert i ∈ B' := by
        intro i hi
        apply hall_B'
        intro heq
        have hL : p.getVert (k + 1) = y := by rw [← hlen]; exact Walk.getVert_length p
        have := walk_getVert_inj_of_isPath p (treePath_isPath G hG x y) (by omega) (by omega)
          (heq.trans hL.symm)
        omega
      have hy'_mem_p : y' ∈ p.support := SimpleGraph.Walk.getVert_mem_support p (by omega)
      have htake_len : (p.takeUntil y' hy'_mem_p).length = k := by
        have hspec := Walk.take_spec p hy'_mem_p
        have hlen_add := congrArg Walk.length hspec
        rw [Walk.length_append, hlen] at hlen_add
        have hdrop_eq : p.dropUntil y' hy'_mem_p = Walk.cons hy'y Walk.nil := by
          have h1 : (p.dropUntil y' hy'_mem_p).IsPath := (treePath_isPath G hG x y).dropUntil hy'_mem_p
          have h2 : (Walk.cons hy'y Walk.nil).IsPath := by
            simp [Walk.isPath_def, G.ne_of_adj hy'y]
          exact (eq_treePath_of_isPath hG h1).trans (eq_treePath_of_isPath hG h2).symm
        rw [hdrop_eq, Walk.length_cons, Walk.length_nil] at hlen_add
        omega
      have htake_gv : ∀ i ≤ k, (p.takeUntil y' hy'_mem_p).getVert i = p.getVert i := by
        intro i hi
        by_cases hik : i < k
        · have hspec := Walk.take_spec p hy'_mem_p
          have h1 := congrArg (fun q => q.getVert i) hspec
          rw [Walk.getVert_append, if_pos (by omega)] at h1
          exact h1
        · have hik_eq : i = k := by omega
          subst hik_eq
          conv_lhs => rw [← htake_len]
          rw [Walk.getVert_length]
      have htake_sub : ∀ z ∈ (p.takeUntil y' hy'_mem_p).support, z ∈ (B' : Set V) := by
        intro z hz
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        rw [← hi_eq, htake_gv i (by omega)]
        exact hp_memB' i (by omega)
      let p' : G'.Walk x' y'' := (p.takeUntil y' hy'_mem_p).induce (B' : Set V) htake_sub
      have hp'_path : p'.IsPath := by
        have hmap := walk_map_induce (G := G) (B' : Set V) (p.takeUntil y' hy'_mem_p) htake_sub
        have htake_path : (p.takeUntil y' hy'_mem_p).IsPath :=
          (treePath_isPath G hG x y).takeUntil hy'_mem_p
        rw [← hmap] at htake_path
        exact htake_path.of_map
      have hp'_eq : p' = treePath G' hG' x' y'' := eq_treePath_of_isPath hG' hp'_path
      have hlen' : (treePath G' hG' x' y'').length = k := by
        rw [← hp'_eq]
        have h1 := congrArg Walk.length (walk_map_induce (G := G) (B' : Set V) (p.takeUntil y' hy'_mem_p) htake_sub)
        rw [Walk.length_map] at h1
        exact h1.trans htake_len
      have hgv' : ∀ i ≤ k, ((treePath G' hG' x' y'').getVert i).1 = p.getVert i := by
        intro i hi
        rw [← hp'_eq]
        have h1 : (p'.getVert i).1 =
            (p'.map (SimpleGraph.Embedding.induce (G := G) (B' : Set V)).toHom).getVert i := by
          rw [Walk.getVert_map]; rfl
        have hmap := walk_map_induce (G := G) (B' : Set V) (p.takeUntil y' hy'_mem_p) htake_sub
        have h2 := congrArg (fun q => q.getVert i) hmap
        exact h1.trans (h2.trans (htake_gv i hi))
      have hdy' : G'.degree y'' = 1 := by
        have h1 := branchSet_degree_child G hG (adj_symm hy'y)
        have h2 : G.degree y' = 2 := hdeg k hk1 (by omega)
        change G'.degree y'' + 1 = G.degree y' at h1
        omega
      have hdeg' : ∀ i, 0 < i → i < k → G'.degree ((treePath G' hG' x' y'').getVert i) = 2 := by
        intro i hi0 hik
        have hne : ((treePath G' hG' x' y'').getVert i).1 ≠ y' := by
          rw [hgv' i (by omega)]
          intro heq
          have := walk_getVert_inj_of_isPath p (treePath_isPath G hG x y) (by omega) (by omega) heq
          omega
        rw [branchSet_degree_nonchild G hG (adj_symm hy'y) hne, hgv' i (by omega)]
        exact hdeg i hi0 (by omega)
      have hv1_eq : ((treePath G' hG' x' y'').getVert 1).1 = p.getVert 1 := hgv' 1 hk1
      have hA_iso : homAt (G'.induce (branchSet G' hG' ((treePath G' hG' x' y'').getVert 1) x' : Set { z // z ∈ (B' : Set V) }))
          (pathGraph m) ⟨x', self_mem_branchSet G' hG'⟩ w =
          homAt (G.induce (branchSet G hG (p.getVert 1) x : Set V))
            (pathGraph m) ⟨x, self_mem_branchSet G hG⟩ w := by
        let v1G := p.getVert 1
        let v1G' := (treePath G' hG' x' y'').getVert 1
        have hxv1 : G.Adj x v1G := by
          have := p.adj_getVert_succ (i := 0) (by omega)
          rwa [Walk.getVert_zero] at this
        have hxv1' : G'.Adj x' v1G' := by
          change G.Adj x v1G'.1
          rwa [hv1_eq]
        have hy_notA : y ∉ branchSet G hG v1G x := by
          rw [mem_branchSet_iff_not_mem_path G hG (adj_symm hxv1)]
          push Not
          exact Walk.getVert_mem_support p 1
        have hmem_iff : ∀ z : { t // t ∈ (B' : Set V) },
            z ∈ branchSet G' hG' v1G' x' ↔ z.1 ∈ branchSet G hG v1G x := by
          intro z
          rw [mem_branchSet_iff_not_mem_path G' hG' (adj_symm hxv1'),
              mem_branchSet_iff_not_mem_path G hG (adj_symm hxv1)]
          let q' := treePath G' hG' x' z
          let q_map := q'.map (SimpleGraph.Embedding.induce (G := G) (B' : Set V)).toHom
          have hq_path : q_map.IsPath :=
            (treePath_isPath G' hG' x' z).map (SimpleGraph.Embedding.induce (G := G) (B' : Set V)).injective
          have hq_eq : q_map = treePath G hG x z.1 := eq_treePath_of_isPath hG hq_path
          rw [← hq_eq]
          have hsupp : q_map.support = q'.support.map Subtype.val := by
            simpa [q_map] using Walk.support_map (SimpleGraph.Embedding.induce (G := G) (B' : Set V)).toHom q'
          change v1G' ∉ q'.support ↔ v1G ∉ q_map.support
          rw [hsupp, List.mem_map]
          constructor
          · rintro hnot ⟨t, ht, htv⟩
            apply hnot
            have : t = v1G' := Subtype.ext (htv.trans hv1_eq.symm)
            rwa [← this]
          · intro hnot hv1_in
            exact hnot ⟨v1G', hv1_in, hv1_eq⟩
        let eA : G'.induce (branchSet G' hG' v1G' x' : Set { t // t ∈ (B' : Set V) }) ≃g
            G.induce (branchSet G hG v1G x : Set V) :=
          { toFun := fun z => ⟨z.1.1, (hmem_iff z.1).mp z.2⟩
            invFun := fun z =>
              have hzB' : z.1 ∈ B' := hall_B' (fun h => by
                have hz := z.2; rw [h] at hz; exact hy_notA hz)
              ⟨⟨z.1, hzB'⟩, (hmem_iff ⟨z.1, hzB'⟩).mpr z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := fun {_ _} => Iff.rfl }
        simpa [eA] using homAt_congr eA (SimpleGraph.Iso.refl) ⟨x', self_mem_branchSet G' hG'⟩ w
      rw [hpeel]
      have hterm : ∀ u ∈ (pathGraph m).neighborFinset w',
          homAt2 G' (pathGraph m) x' y'' w u =
            homAt (G.induce (branchSet G hG (p.getVert 1) x : Set V))
              (pathGraph m) ⟨x, self_mem_branchSet G hG⟩ w *
            pathWalks m k w u := by
        intro u _
        rw [ih hk1 G' hG' x' y'' hlen' hdy' hdeg' w u, hA_iso]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← pathWalks_succ_right]

def swapEdge {V : Type*} [DecidableEq V] (T : SimpleGraph V) (x y u : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b =>
    (T.Adj a b ∧ ¬((a = x ∧ b = u) ∨ (a = u ∧ b = x))) ∨ (a = y ∧ b = u)

lemma swapEdge_adj_iff {V : Type*} [DecidableEq V] (T : SimpleGraph V) {x y u : V}
    (hyu : y ≠ u) (a b : V) :
    (swapEdge T x y u).Adj a b ↔
      (T.Adj a b ∧ ¬((a = x ∧ b = u) ∨ (a = u ∧ b = x))) ∨
      ((a = y ∧ b = u) ∨ (a = u ∧ b = y)) := by
  simp only [swapEdge, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h⟩
    rcases h with (⟨hab, hne⟩ | ⟨rfl, rfl⟩) | (⟨hba, hne⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hab, hne⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨adj_symm hba, by tauto⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · intro h
    refine ⟨?_, ?_⟩
    · intro hab; subst hab
      rcases h with ⟨hT, _⟩ | (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
      · exact T.loopless.irrefl _ hT
      · exact hyu h2
      · exact hyu h2.symm
    · rcases h with ⟨hab, hne⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨hab, hne⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

lemma reverse_kc_step (n r : ℕ) (hr : 1 ≤ r)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnonpath : ∃ v : Fin n, 3 ≤ T.degree v) :
    ∃ (T' : SimpleGraph (Fin n)), T'.IsTree ∧
      (letI := Classical.decRel T'.Adj
       (Finset.univ.filter fun v => T'.degree v = 1).card + 1 =
         (Finset.univ.filter fun v => T.degree v = 1).card) ∧
      Nat.card (T' →g pathGraph (2 * r)) ≤ Nat.card (T →g pathGraph (2 * r)) := by
  classical
  have hn2 : 2 ≤ n := by
    obtain ⟨v, hv⟩ := hnonpath
    have hle : T.degree v ≤ n := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    omega
  have hleaf_eq := tree_leaf_count_eq T hT (by rw [Fintype.card_fin]; omega)
  let Shigh : Finset (Fin n) := Finset.univ.filter fun v => 3 ≤ T.degree v
  let Sleaf : Finset (Fin n) := Finset.univ.filter fun v => T.degree v = 1
  have hShigh_ne : Shigh.Nonempty := by
    obtain ⟨v, hv⟩ := hnonpath
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hSleaf_ne : Sleaf.Nonempty := Finset.card_pos.mp (by dsimp [Sleaf]; omega)
  let pairs : Finset (Fin n × Fin n) := Shigh ×ˢ Sleaf
  have hpairs_ne : pairs.Nonempty := Finset.Nonempty.product hShigh_ne hSleaf_ne
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_min⟩ :=
    Finset.exists_min_image pairs (fun p => (treePath T hT p.1 p.2).length) hpairs_ne
  have hx_deg : 3 ≤ T.degree x := (Finset.mem_filter.mp (Finset.mem_product.mp hxy_mem).1).2
  have hy_deg : T.degree y = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hxy_mem).2).2
  have hxy_ne : x ≠ y := fun h => by subst h; omega
  set P := treePath T hT x y
  set k := P.length
  have hk_pos : 1 ≤ k := by
    cases hP : P with
    | nil => exact absurd rfl hxy_ne
    | cons _ _ => simp [k, hP]
  have hP_int_deg : ∀ i, 0 < i → i < k → T.degree (P.getVert i) = 2 := by
    intro i hi0 hik
    have hge2 : 2 ≤ T.degree (P.getVert i) := by
      have hadj1 : T.Adj (P.getVert i) (P.getVert (i - 1)) := by
        have := P.adj_getVert_succ (i := i - 1) (by omega)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub] at this
        exact adj_symm this
      have hadj2 : T.Adj (P.getVert i) (P.getVert (i + 1)) := P.adj_getVert_succ hik
      have hne12 : P.getVert (i - 1) ≠ P.getVert (i + 1) := by
        intro heq
        have := walk_getVert_inj_of_isPath P (treePath_isPath T hT x y) (by omega) (by omega) heq
        omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({P.getVert (i - 1), P.getVert (i + 1)} : Finset (Fin n)) ⊆
          T.neighborFinset (P.getVert i) := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (T.mem_neighborFinset _ _).mpr hadj1
        · exact (T.mem_neighborFinset _ _).mpr hadj2
      calc 2 = ({P.getVert (i - 1), P.getVert (i + 1)} : Finset (Fin n)).card :=
            (Finset.card_pair hne12).symm
        _ ≤ (T.neighborFinset (P.getVert i)).card := Finset.card_le_card hsub
    have hlt3 : T.degree (P.getVert i) < 3 := by
      by_contra hge3
      push Not at hge3
      have hmem : (P.getVert i, y) ∈ pairs :=
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3⟩,
          (Finset.mem_product.mp hxy_mem).2⟩
      have hmin := hxy_min (P.getVert i, y) hmem
      have hvi_mem : P.getVert i ∈ P.support := Walk.getVert_mem_support P (by omega)
      have hdrop_eq : P.dropUntil (P.getVert i) hvi_mem = treePath T hT (P.getVert i) y :=
        eq_treePath_of_isPath hT ((treePath_isPath T hT x y).dropUntil hvi_mem)
      have hspec := Walk.take_spec P hvi_mem
      have hlen_add := congrArg Walk.length hspec
      rw [Walk.length_append, hdrop_eq] at hlen_add
      have htake_pos : 0 < (P.takeUntil (P.getVert i) hvi_mem).length := by
        have hne : x ≠ P.getVert i := by
          intro heq
          have h0 : P.getVert 0 = x := Walk.getVert_zero P
          have := walk_getVert_inj_of_isPath P (treePath_isPath T hT x y) (by omega) (by omega)
            (h0.trans heq)
          omega
        by_contra h0
        have hlen0 : (P.takeUntil (P.getVert i) hvi_mem).length = 0 := by omega
        exact hne (Walk.eq_of_length_eq_zero hlen0)
      dsimp at hmin
      omega
    omega
  let v₁ := P.getVert 1
  have hxv₁ : T.Adj x v₁ := by
    have := P.adj_getVert_succ (i := 0) hk_pos
    rwa [Walk.getVert_zero] at this
  have hcard_erase : 0 < ((T.neighborFinset x).erase v₁).card := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset x v₁).mpr hxv₁),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hcard_erase
  have huv₁ : u ≠ v₁ := (Finset.mem_erase.mp hu_mem).1
  have hxu : T.Adj x u := (T.mem_neighborFinset x u).mp (Finset.mem_erase.mp hu_mem).2
  let Cx := branchSet T hT u x
  let Cu := branchSet T hT x u
  have hpart : ∀ v : Fin n, v ∈ Cx ↔ v ∉ Cu := fun v => mem_branchSet_compl_iff T hT hxu v
  have hx_Cx : x ∈ Cx := self_mem_branchSet T hT
  have hu_Cu : u ∈ Cu := self_mem_branchSet T hT
  have hy_Cx : y ∈ Cx := by
    rw [hpart]
    have hy_v1 : y ∈ branchSet T hT x v₁ := by
      rw [mem_branchSet_iff]
      exact Walk.getVert_mem_support P 1
    exact Finset.disjoint_left.mp (branchSet_disjoint T hT hxv₁ hxu huv₁.symm) hy_v1
  have hyu : y ≠ u := fun h => by rw [h] at hy_Cx; exact (hpart u).mp hy_Cx hu_Cu
  have hno_yu : ¬T.Adj y u := fun h => by
    have ⟨_, hxy⟩ := branchSet_no_cross_edges T hT hxu (adj_symm h) hu_Cu
      (fun hy_in => (hpart y).mp hy_Cx hy_in)
    exact hxy_ne hxy.symm
  let T' := swapEdge T x y u
  have hind_Cx : T'.induce (Cx : Set (Fin n)) = T.induce (Cx : Set (Fin n)) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    change (swapEdge T x y u).Adj a b ↔ T.Adj a b
    rw [swapEdge_adj_iff T hyu]
    have ha_ne_u : a ≠ u := fun h => (hpart a).mp ha (h ▸ hu_Cu)
    have hb_ne_u : b ≠ u := fun h => (hpart b).mp hb (h ▸ hu_Cu)
    tauto
  have hind_Cu : T'.induce (Cu : Set (Fin n)) = T.induce (Cu : Set (Fin n)) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    change (swapEdge T x y u).Adj a b ↔ T.Adj a b
    rw [swapEdge_adj_iff T hyu]
    have ha_ne_x : a ≠ x := fun h => (hpart x).mp hx_Cx (h ▸ ha)
    have hb_ne_x : b ≠ x := fun h => (hpart x).mp hx_Cx (h ▸ hb)
    have ha_ne_y : a ≠ y := fun h => (hpart y).mp hy_Cx (h ▸ ha)
    have hb_ne_y : b ≠ y := fun h => (hpart y).mp hy_Cx (h ▸ hb)
    tauto
  have hT'_yu : T'.Adj y u := (swapEdge_adj_iff T hyu y u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hT'_unique : ∀ {a b : Fin n}, a ∈ Cx → b ∈ Cu → T'.Adj a b → a = y ∧ b = u := by
    intro a b ha hb hab
    rw [swapEdge_adj_iff T hyu] at hab
    rcases hab with ⟨hTab, hne⟩ | (⟨hay, hbu⟩ | ⟨hau, _⟩)
    · have ⟨hbu, hax⟩ := branchSet_no_cross_edges T hT hxu (adj_symm hTab) hb
        (fun h => (hpart a).mp ha h)
      exact absurd (Or.inl ⟨hax, hbu⟩) hne
    · exact ⟨hay, hbu⟩
    · rw [hau] at ha
      exact absurd hu_Cu ((hpart u).mp ha)
  have hT'_tree : T'.IsTree := by
    refine isTree_join_two_trees T' Cx Cu hpart ?_ ?_ hy_Cx hu_Cu hT'_yu hT'_unique
    · rw [hind_Cx]; exact branchSet_induce_isTree T hT (adj_symm hxu)
    · rw [hind_Cu]; exact branchSet_induce_isTree T hT hxu
  have hdeg_T'_x : T'.degree x + 1 = T.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hN : T'.neighborFinset x = (T.neighborFinset x).erase u := by
      ext z
      simp only [T', mem_neighborFinset, mem_erase, swapEdge_adj_iff T hyu]
      constructor
      · rintro (⟨hxz, hne⟩ | (⟨hxy', _⟩ | ⟨hxu', _⟩))
        · exact ⟨fun h => hne (Or.inl ⟨trivial, h⟩), hxz⟩
        · exact absurd hxy' hxy_ne
        · exact absurd hxu' (T.ne_of_adj hxu)
      · rintro ⟨hzu, hxz⟩
        exact Or.inl ⟨hxz, by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hzu h; exact T.ne_of_adj hxu h⟩
    rw [hN, Finset.card_erase_of_mem ((T.mem_neighborFinset x u).mpr hxu)]
    have hpos : 1 ≤ (T.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    omega
  have hdeg_T'_y : T'.degree y = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hN : T'.neighborFinset y = insert u (T.neighborFinset y) := by
      ext z
      simp only [T', mem_neighborFinset, mem_insert, swapEdge_adj_iff T hyu]
      constructor
      · rintro (⟨hyz, _⟩ | (⟨_, rfl⟩ | ⟨hyu', _⟩))
        · exact Or.inr hyz
        · exact Or.inl rfl
        · exact absurd hyu' hyu
      · rintro (rfl | hyz)
        · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
        · refine Or.inl ⟨hyz, ?_⟩
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hxy_ne h.symm
          · exact hyu h
    rw [hN, Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact hno_yu),
      SimpleGraph.card_neighborFinset_eq_degree, hy_deg]
  have hdeg_T'_u : T'.degree u = T.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hN : T'.neighborFinset u = insert y ((T.neighborFinset u).erase x) := by
      ext z
      simp only [T', mem_neighborFinset, mem_insert, mem_erase, swapEdge_adj_iff T hyu]
      constructor
      · rintro (⟨huz, hne⟩ | (⟨huy', _⟩ | ⟨_, rfl⟩))
        · exact Or.inr ⟨fun h => hne (Or.inr ⟨trivial, h⟩), huz⟩
        · exact absurd huy' hyu.symm
        · exact Or.inl rfl
      · rintro (rfl | ⟨hzx, huz⟩)
        · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
        · refine Or.inl ⟨huz, ?_⟩
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact T.ne_of_adj hxu h.symm
          · exact hzx h
    have hy_notN : y ∉ (T.neighborFinset u).erase x := by
      rw [mem_erase, mem_neighborFinset]
      rintro ⟨_, huy⟩
      exact hno_yu (adj_symm huy)
    have hx_inN : x ∈ T.neighborFinset u := (T.mem_neighborFinset u x).mpr (adj_symm hxu)
    rw [hN, Finset.card_insert_of_notMem hy_notN, Finset.card_erase_of_mem hx_inN]
    have hpos : 1 ≤ (T.neighborFinset u).card := Finset.card_pos.mpr ⟨x, hx_inN⟩
    omega
  have hdeg_T'_other : ∀ v : Fin n, v ≠ x → v ≠ y → v ≠ u → T'.degree v = T.degree v := by
    intro v hvx hvy hvu
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [T', mem_neighborFinset, swapEdge_adj_iff T hyu]
    constructor
    · rintro (⟨hvz, _⟩ | (⟨h1, _⟩ | ⟨h1, _⟩))
      · exact hvz
      · exact absurd h1 hvy
      · exact absurd h1 hvu
    · intro hvz
      refine Or.inl ⟨hvz, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hvx h1
      · exact hvu h1
  have hleaf_drop : (Finset.univ.filter fun v => T'.degree v = 1).card + 1 =
      (Finset.univ.filter fun v => T.degree v = 1).card := by
    have hset : (Finset.univ.filter fun v => T'.degree v = 1) =
        (Finset.univ.filter fun v => T.degree v = 1).erase y := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases hvx : v = x
      · subst hvx; omega
      · by_cases hvy : v = y
        · subst hvy; simp [hdeg_T'_y]
        · by_cases hvu : v = u
          · subst hvu; simp [hvy, hdeg_T'_u]
          · simp [hvy, hdeg_T'_other v hvx hvy hvu]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_deg⟩)]
    have hpos : 1 ≤ (Finset.univ.filter fun v => T.degree v = 1).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_deg⟩⟩
    omega
  let H := pathGraph (2 * r)
  let Tx := T.induce (Cx : Set (Fin n))
  let Tu := T.induce (Cu : Set (Fin n))
  have hTx : Tx.IsTree := branchSet_induce_isTree T hT (adj_symm hxu)
  have hTu : Tu.IsTree := branchSet_induce_isTree T hT hxu
  let hB : Fin (2 * r) → ℕ := fun w =>
    ∑ w' ∈ H.neighborFinset w, homAt Tu H ⟨u, hu_Cu⟩ w'
  have hB_uni : IsSymUnimodal hB := by
    obtain ⟨tu, _, _, htu⟩ := exists_rtree_of_isTree (Fintype.card { z // z ∈ (Cu : Set (Fin n)) })
      Tu hTu le_rfl ⟨u, hu_Cu⟩
    have hEq : hB = fun w => ∑ w' ∈ H.neighborFinset w, tu.homVec H w' := by
      funext w
      exact Finset.sum_congr rfl fun w' _ => (htu (Fin (2 * r)) H w').symm
    rw [hEq]
    exact pathStep_isSymUnimodal hr (rtree_homVec_even_path_isSymUnimodal hr tu)
  have hT_unique : ∀ {a b : Fin n}, a ∈ Cx → b ∈ Cu → T.Adj a b → a = x ∧ b = u := by
    intro a b ha hb hab
    have ⟨hbu, hax⟩ := branchSet_no_cross_edges T hT hxu (adj_symm hab) hb
      (fun h => (hpart a).mp ha h)
    exact ⟨hax, hbu⟩
  have hHom_T : Nat.card (T →g H) = ∑ w : Fin (2 * r), homAt Tx H ⟨x, hx_Cx⟩ w * hB w :=
    card_hom_split_bridge T H Cx Cu hpart hx_Cx hu_Cu hxu hT_unique
  have hHom_T' : Nat.card (T' →g H) = ∑ w : Fin (2 * r), homAt Tx H ⟨y, hy_Cx⟩ w * hB w := by
    have h := card_hom_split_bridge T' H Cx Cu hpart hy_Cx hu_Cu hT'_yu hT'_unique
    rw [hind_Cx, hind_Cu] at h
    exact h
  have hP_sub_Cx : ∀ z ∈ P.support, z ∈ (Cx : Set (Fin n)) :=
    branchSet_path_subset T hT (adj_symm hxu) hx_Cx hy_Cx
  let Px : Tx.Walk ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩ := P.induce (Cx : Set (Fin n)) hP_sub_Cx
  have hPx_path : Px.IsPath := by
    have hmap := walk_map_induce (G := T) (Cx : Set (Fin n)) P hP_sub_Cx
    have hPp : P.IsPath := treePath_isPath T hT x y
    rw [← hmap] at hPp
    exact hPp.of_map
  have hPx_eq : Px = treePath Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩ := eq_treePath_of_isPath hTx hPx_path
  have hPx_len : (treePath Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩).length = k := by
    rw [← hPx_eq]
    have h1 := congrArg Walk.length (walk_map_induce (G := T) (Cx : Set (Fin n)) P hP_sub_Cx)
    rw [Walk.length_map] at h1
    exact h1
  have hTx_dy : Tx.degree ⟨y, hy_Cx⟩ = 1 := by
    rw [branchSet_degree_nonchild T hT (adj_symm hxu) hxy_ne.symm, hy_deg]
  have hTx_deg : ∀ i, 0 < i → i < k →
      Tx.degree ((treePath Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩).getVert i) = 2 := by
    intro i hi0 hik
    have hgv : ((treePath Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩).getVert i).1 = P.getVert i := by
      rw [← hPx_eq]
      have h1 : (Px.getVert i).1 =
          (Px.map (SimpleGraph.Embedding.induce (G := T) (Cx : Set (Fin n))).toHom).getVert i := by
        rw [Walk.getVert_map]; rfl
      have hmap := walk_map_induce (G := T) (Cx : Set (Fin n)) P hP_sub_Cx
      exact h1.trans (congrArg (fun q => q.getVert i) hmap)
    have hne : ((treePath Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩).getVert i).1 ≠ x := by
      rw [hgv]
      intro heq
      have h0 : P.getVert 0 = x := Walk.getVert_zero P
      have := walk_getVert_inj_of_isPath P (treePath_isPath T hT x y) (by omega) (by omega)
        (h0.trans heq.symm)
      omega
    rw [branchSet_degree_nonchild T hT (adj_symm hxu) hne, hgv]
    exact hP_int_deg i hi0 hik
  let v1x := (treePath Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩).getVert 1
  have hxv1x : Tx.Adj ⟨x, hx_Cx⟩ v1x := by
    have := (treePath Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩).adj_getVert_succ (i := 0) (by omega)
    rwa [Walk.getVert_zero] at this
  let TA := Tx.induce (branchSet Tx hTx v1x ⟨x, hx_Cx⟩ : Set { z // z ∈ (Cx : Set (Fin n)) })
  have hTA : TA.IsTree := branchSet_induce_isTree Tx hTx (adj_symm hxv1x)
  let hA : Fin (2 * r) → ℕ := fun w => homAt TA H ⟨⟨x, hx_Cx⟩, self_mem_branchSet Tx hTx⟩ w
  have hA_uni : IsSymUnimodal hA := by
    obtain ⟨ta, _, _, hta⟩ := exists_rtree_of_isTree
      (Fintype.card { z // z ∈ (branchSet Tx hTx v1x ⟨x, hx_Cx⟩ : Set { t // t ∈ (Cx : Set (Fin n)) }) })
      TA hTA le_rfl ⟨⟨x, hx_Cx⟩, self_mem_branchSet Tx hTx⟩
    have hEq : hA = ta.homVec H := by
      funext w; exact (hta (Fin (2 * r)) H w).symm
    rw [hEq]
    exact rtree_homVec_even_path_isSymUnimodal hr ta
  let M : Fin (2 * r) → Fin (2 * r) → ℕ := pathWalks (2 * r) k
  have hhom_x : ∀ w : Fin (2 * r), homAt Tx H ⟨x, hx_Cx⟩ w = hA w * ∑ w', M w' w := by
    intro w
    rw [homAt_eq_sum_homAt2_right Tx H ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩ w]
    have h1 : ∀ w', homAt2 Tx H ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩ w w' = hA w * M w' w := by
      intro w'
      rw [homAt2_bare_path (2 * r) k hk_pos Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩ hPx_len hTx_dy hTx_deg w w',
        pathWalks_symm (2 * r) k w w']
    rw [Finset.sum_congr rfl fun w' _ => h1 w', ← Finset.mul_sum]
  have hhom_y : ∀ w' : Fin (2 * r), homAt Tx H ⟨y, hy_Cx⟩ w' = ∑ w, hA w * M w w' := by
    intro w'
    rw [homAt_eq_sum_homAt2_left Tx H ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩ w']
    refine Finset.sum_congr rfl fun w _ => ?_
    exact homAt2_bare_path (2 * r) k hk_pos Tx hTx ⟨x, hx_Cx⟩ ⟨y, hy_Cx⟩ hPx_len hTx_dy hTx_deg w w'
  have hdom1 : DomLe (fun w' => ∑ w, hA w * M w w') (fun w' => hA w' * ∑ w, M w w') :=
    domLe_sym_matrix_mul hA_uni M (pathWalks_symm (2 * r) k)
  have hsymL : IsSym (fun w' => ∑ w, hA w * M w w') := by
    intro w'
    refine Finset.sum_bij (fun w _ => w.rev) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h) (fun w _ => ⟨w.rev, Finset.mem_univ _, Fin.rev_rev w⟩) ?_
    intro w _
    dsimp only [M]
    rw [hA_uni.1 w, ← pathWalks_rev]
  have hsymR : IsSym (fun w' => hA w' * ∑ w, M w w') := by
    intro w'
    dsimp only
    rw [hA_uni.1 w']
    congr 1
    refine Finset.sum_bij (fun w _ => w.rev) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h) (fun w _ => ⟨w.rev, Finset.mem_univ _, Fin.rev_rev w⟩) ?_
    intro w _
    exact (pathWalks_rev (2 * r) k w w').symm
  have hdom2 := domLe_mul_right hsymL hsymR hB_uni hdom1
  have hle_hom : Nat.card (T' →g H) ≤ Nat.card (T →g H) := by
    have h0 := hdom2 0 (Nat.zero_le r)
    have huniv : symIcc r 0 = Finset.univ := by
      ext i; simp [symIcc]
    rw [huniv] at h0
    rw [hHom_T', hHom_T]
    simpa only [hhom_y, hhom_x] using h0
  exact ⟨T', hT'_tree, hleaf_drop, hle_hom⟩

theorem hom_path_le_tree_even_path (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∀ (L : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
      (Finset.univ.filter fun v => T.degree v = 1).card ≤ L →
      Nat.card (pathGraph n →g pathGraph (2 * r)) ≤ Nat.card (T →g pathGraph (2 * r)) := by
  intro L
  induction L with
  | zero =>
    intro T _ hT hL
    by_cases hnonpath : ∃ v : Fin n, 3 ≤ T.degree v
    · obtain ⟨T', _, hdrop, _⟩ := reverse_kc_step n r hr T hT hnonpath
      omega
    · push Not at hnonpath
      have hdeg2 : ∀ v : Fin n, T.degree v ≤ 2 := fun v => by have := hnonpath v; omega
      obtain ⟨e⟩ := isTree_iso_pathGraph_of_deg_le_two n hn T hT hdeg2
      exact (card_hom_congr e (SimpleGraph.Iso.refl)).symm.le
  | succ L ih =>
    intro T _ hT hL
    by_cases hnonpath : ∃ v : Fin n, 3 ≤ T.degree v
    · obtain ⟨T', hT', hdrop, hle⟩ := reverse_kc_step n r hr T hT hnonpath
      have hih := @ih T' (Classical.decRel T'.Adj) hT' (by omega)
      exact le_trans hih hle
    · push Not at hnonpath
      have hdeg2 : ∀ v : Fin n, T.degree v ≤ 2 := fun v => by have := hnonpath v; omega
      obtain ⟨e⟩ := isTree_iso_pathGraph_of_deg_le_two n hn T hT hdeg2
      exact (card_hom_congr e (SimpleGraph.Iso.refl)).symm.le

-- --- 4C. Average lemma and odd-n dispatch ---

lemma pathGraph_isTree : ∀ (n : ℕ), 1 ≤ n → (pathGraph n).IsTree := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0
      have : Nonempty (Fin (0 + 1)) := ⟨⟨0, by omega⟩⟩
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      refine ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, ?_⟩
      intro u c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h _ => exact (pathGraph (0 + 1)).ne_of_adj h (Subsingleton.elim _ _)
    · have hih := ih (by omega)
      let A : Finset (Fin (n + 1)) := Finset.univ.filter fun i => i.1 < n
      let B : Finset (Fin (n + 1)) := {⟨n, by omega⟩}
      have hpart : ∀ v : Fin (n + 1), v ∈ A ↔ v ∉ B := by
        intro v
        simp only [A, B, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
        have := v.2; omega
      let eA : (pathGraph (n + 1)).induce (A : Set (Fin (n + 1))) ≃g pathGraph n :=
        { toFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
          invFun := fun i => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
          left_inv := fun _ => Subtype.ext (Fin.ext rfl)
          right_inv := fun _ => Fin.ext rfl
          map_rel_iff' := by
            intro a b
            change (pathGraph n).Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔ (pathGraph (n + 1)).Adj a.1 b.1
            simp only [pathGraph_adj] }
      have hA : ((pathGraph (n + 1)).induce (A : Set (Fin (n + 1)))).IsTree :=
        eA.isTree_iff.mpr hih
      have hB : ((pathGraph (n + 1)).induce (B : Set (Fin (n + 1)))).IsTree := by
        have : Nonempty { x // x ∈ (B : Set (Fin (n + 1))) } :=
          ⟨⟨⟨n, by omega⟩, Finset.mem_singleton_self _⟩⟩
        have hsub : Subsingleton { x // x ∈ (B : Set (Fin (n + 1))) } :=
          ⟨fun a b => Subtype.ext (by
            have ha := Finset.mem_singleton.mp a.2
            have hb := Finset.mem_singleton.mp b.2
            exact ha.trans hb.symm)⟩
        refine ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, ?_⟩
        intro u c hc
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons h _ => exact ((pathGraph (n + 1)).induce _).ne_of_adj h (Subsingleton.elim _ _)
      refine isTree_join_two_trees (pathGraph (n + 1)) A B hpart hA hB
        (a₀ := ⟨n - 1, by omega⟩) (b₀ := ⟨n, by omega⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (Finset.mem_singleton_self _)
        (by rw [pathGraph_adj]; dsimp; omega) ?_
      intro a b ha hb hab
      rw [Finset.mem_singleton] at hb
      have ha' : a.1 < n := (Finset.mem_filter.mp ha).2
      rw [pathGraph_adj, hb] at hab
      exact ⟨Fin.ext (by dsimp at hab ⊢; omega), hb⟩

lemma pathGraph_dist_le_walk_length {m : ℕ} {a b : Fin m} (w : (pathGraph m).Walk a b) :
    ((a.1 : ℤ) - (b.1 : ℤ) ≤ w.length) ∧ ((b.1 : ℤ) - (a.1 : ℤ) ≤ w.length) := by
  induction w with
  | nil => simp
  | @cons u v c h w' ih =>
    rw [pathGraph_adj] at h
    rw [Walk.length_cons]
    omega

lemma card_hom_pathGraph_split {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    Nat.card (G →g pathGraph (m + 1)) =
      Nat.card (G →g pathGraph m) +
      Nat.card { f : G →g pathGraph (m + 1) // ∃ v : V, (f v).1 = m } := by
  have : Finite (G →g pathGraph (m + 1)) := finite_hom G (pathGraph (m + 1))
  have : Finite (G →g pathGraph m) := finite_hom G (pathGraph m)
  let Avoid := { f : G →g pathGraph (m + 1) // ∀ v : V, (f v).1 ≠ m }
  let Hit := { f : G →g pathGraph (m + 1) // ∃ v : V, (f v).1 = m }
  let eSplit : (G →g pathGraph (m + 1)) ≃ Avoid ⊕ Hit :=
    { toFun := fun f =>
        if h : ∃ v : V, (f v).1 = m then Sum.inr ⟨f, h⟩
        else Sum.inl ⟨f, by push Not at h; exact h⟩
      invFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => x.1
      left_inv := fun f => by
        by_cases h : ∃ v : V, (f v).1 = m <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl x =>
          have hnot : ¬∃ v : V, (x.1 v).1 = m := by push Not; exact x.2
          simp [hnot]
        | inr x =>
          simp [x.2] }
  let eAvoid : Avoid ≃ (G →g pathGraph m) :=
    { toFun := fun ⟨f, hf⟩ =>
        { toFun := fun v => ⟨(f v).1, by have := (f v).2; have := hf v; omega⟩
          map_rel' := fun {u v} huv => by
            have := f.map_rel huv
            simp only [pathGraph_adj] at this ⊢
            exact this }
      invFun := fun g =>
        ⟨{ toFun := fun v => ⟨(g v).1, by have := (g v).2; omega⟩
           map_rel' := fun {u v} huv => by
             have := g.map_rel huv
             simp only [pathGraph_adj] at this ⊢
             exact this },
         fun v => by have := (g v).2; dsimp; omega⟩
      left_inv := fun ⟨_, _⟩ => by apply Subtype.ext; ext v; rfl
      right_inv := fun _ => by ext v; rfl }
  rw [Nat.card_congr eSplit, Nat.card_sum, Nat.card_congr eAvoid]

lemma card_hom_pathGraph_avg (n : ℕ) (hn : 2 ≤ n) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    2 * Nat.card (T →g pathGraph n) =
      Nat.card (T →g pathGraph (n - 1)) + Nat.card (T →g pathGraph (n + 1)) := by
  have h1 : Nat.card (T →g pathGraph n) =
      Nat.card (T →g pathGraph (n - 1)) +
      Nat.card { f : T →g pathGraph n // ∃ v : Fin n, (f v).1 = n - 1 } := by
    have hsplit := card_hom_pathGraph_split T (n - 1)
    have heq : n - 1 + 1 = n := by omega
    rw [heq] at hsplit
    exact hsplit
  have h2 : Nat.card (T →g pathGraph (n + 1)) =
      Nat.card (T →g pathGraph n) +
      Nat.card { f : T →g pathGraph (n + 1) // ∃ v : Fin n, (f v).1 = n } :=
    card_hom_pathGraph_split T n
  have hHit_avoid_zero : ∀ f : T →g pathGraph (n + 1),
      (∃ v : Fin n, (f v).1 = n) → ∀ u : Fin n, 1 ≤ (f u).1 := by
    rintro f ⟨v, hfv⟩ u
    by_contra h0
    have hfu : (f u).1 = 0 := by omega
    let p := treePath T hT u v
    have hp_len : p.length ≤ n - 1 := by
      have hnodup := (treePath_isPath T hT u v).support_nodup
      have hcard : p.support.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
      rw [Walk.length_support, Fintype.card_fin] at hcard
      omega
    have hdist := pathGraph_dist_le_walk_length (p.map f)
    rw [Walk.length_map] at hdist
    omega
  let eHit : { f : T →g pathGraph n // ∃ v : Fin n, (f v).1 = n - 1 } ≃
      { f : T →g pathGraph (n + 1) // ∃ v : Fin n, (f v).1 = n } :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨{ toFun := fun v => (f v).succ
           map_rel' := fun {u v} huv => by
             have := f.map_rel huv
             simp only [pathGraph_adj, Fin.val_succ] at this ⊢
             omega },
         by obtain ⟨v, hv⟩ := hf; exact ⟨v, by simp [hv]; omega⟩⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨{ toFun := fun v => ⟨(g v).1 - 1, by
              have hpos := hHit_avoid_zero g hg v
              have hlt := (g v).2
              omega⟩
           map_rel' := fun {u v} huv => by
             have := g.map_rel huv
             have hu := hHit_avoid_zero g hg u
             have hv := hHit_avoid_zero g hg v
             simp only [pathGraph_adj] at this ⊢
             omega },
         by obtain ⟨v, hv⟩ := hg; exact ⟨v, by dsimp; omega⟩⟩
      left_inv := fun ⟨_, _⟩ => by
        apply Subtype.ext; ext v; simp
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext; ext v
        have hpos := hHit_avoid_zero g hg v
        change ((g v).1 - 1) + 1 = (g v).1
        omega }
  have hHit_eq := Nat.card_congr eHit
  omega

theorem hom_path_le_tree_path (n : ℕ) (hn : 1 ≤ n) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    Nat.card (pathGraph n →g pathGraph n) ≤ Nat.card (T →g pathGraph n) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    have hTp : T = pathGraph 1 := by
      ext x y; rw [Subsingleton.elim x y]; simp
    rw [hTp]
  · rcases Nat.even_or_odd n with ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩
    · have hr : 1 ≤ r := by omega
      have hn_eq : n = 2 * r := by omega
      subst hn_eq
      exact hom_path_le_tree_even_path (2 * r) r (by omega) hr (2 * r) T hT
        ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]))
    · have hr : 1 ≤ r := by omega
      have havg_P := card_hom_pathGraph_avg n (by omega) (pathGraph n) (pathGraph_isTree n hn)
      have havg_T := card_hom_pathGraph_avg n (by omega) T hT
      have h_lo : Nat.card (pathGraph n →g pathGraph (2 * r)) ≤
          Nat.card (T →g pathGraph (2 * r)) :=
        hom_path_le_tree_even_path n r hn hr n T hT
          ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]))
      have h_hi : Nat.card (pathGraph n →g pathGraph (2 * (r + 1))) ≤
          Nat.card (T →g pathGraph (2 * (r + 1))) :=
        hom_path_le_tree_even_path n (r + 1) hn (by omega) n T hT
          ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]))
      have h1 : n - 1 = 2 * r := by omega
      have h2 : n + 1 = 2 * (r + 1) := by omega
      rw [h1, h2] at havg_P havg_T
      omega

-- === Section 5: Left inequality part 2 Hom(T, P_n) ≤ Hom(T, T) ===

-- --- 5A. Symmetric-flux Markov chain entropy theorem ---

lemma sum_mul_log_le_log_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∑ i ∈ s, a i = 1)
    (hb : ∀ i ∈ s, 0 < b i) :
    ∑ i ∈ s, a i * Real.log (b i) ≤ Real.log (∑ i ∈ s, a i * b i) := by
  have hM : 0 < ∑ i ∈ s, a i * b i := by
    obtain ⟨i₀, hi₀, ha_pos⟩ : ∃ i ∈ s, 0 < a i := by
      by_contra h
      push Not at h
      have h0 : ∑ i ∈ s, a i = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (ha0 i hi)
      linarith
    exact lt_of_lt_of_le (mul_pos ha_pos (hb i₀ hi₀))
      (Finset.single_le_sum (fun i hi => mul_nonneg (ha0 i hi) (le_of_lt (hb i hi))) hi₀)
  set M := ∑ i ∈ s, a i * b i
  have hstep : ∀ i ∈ s, a i * (Real.log (b i) - Real.log M) ≤ a i * (b i / M - 1) := by
    intro i hi
    have hlog : Real.log (b i) - Real.log M ≤ b i / M - 1 := by
      rw [← Real.log_div (ne_of_gt (hb i hi)) (ne_of_gt hM)]
      exact Real.log_le_sub_one_of_pos (div_pos (hb i hi) hM)
    exact mul_le_mul_of_nonneg_left hlog (ha0 i hi)
  have hsum := Finset.sum_le_sum hstep
  have hL : ∑ i ∈ s, a i * (Real.log (b i) - Real.log M) =
      (∑ i ∈ s, a i * Real.log (b i)) - Real.log M := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha1, one_mul]
  have hR : ∑ i ∈ s, a i * (b i / M - 1) = 0 := by
    have h1 : ∑ i ∈ s, a i * (b i / M - 1) = (∑ i ∈ s, a i * b i) / M - ∑ i ∈ s, a i := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
    rw [h1, ha1, div_self (ne_of_gt hM), sub_self]
  linarith

lemma rtree_homVec_pos {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ u : W, 1 ≤ H.degree u) :
    ∀ (t : RTree) (u : W), 1 ≤ t.homVec H u
  | .node [], _ => by simp [RTree.homVec]
  | .node (c :: cs), u => by
      rw [RTree.homVec_node_cons]
      have hcs : 1 ≤ (RTree.node cs).homVec H u := rtree_homVec_pos H hdeg (.node cs) u
      have hN : (H.neighborFinset u).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
        exact hdeg u
      obtain ⟨v, hv⟩ := hN
      have hsum : 1 ≤ ∑ w' ∈ H.neighborFinset u, c.homVec H w' :=
        le_trans (rtree_homVec_pos H hdeg c v)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv)
      exact Nat.mul_pos hsum hcs

section MarkovEntropy

variable {W : Type*} [Fintype W]
  (H : SimpleGraph W) [DecidableRel H.Adj]
  (f : W → W → ℝ)

noncomputable def fluxW (u : W) : ℝ := ∑ v ∈ H.neighborFinset u, f u v
noncomputable def fluxN : ℝ := ∑ u : W, fluxW H f u
noncomputable def fluxQ (u : W) : ℝ := fluxW H f u / fluxN H f
noncomputable def fluxP (u v : W) : ℝ := f u v / fluxW H f u
noncomputable def fluxHQ : ℝ := ∑ u : W, fluxQ H f u * Real.log (1 / fluxQ H f u)
noncomputable def fluxHDQ : ℝ := ∑ u : W, fluxQ H f u * Real.log (H.degree u : ℝ)
noncomputable def fluxHPQ : ℝ :=
  ∑ u : W, fluxQ H f u * ∑ v ∈ H.neighborFinset u, fluxP H f u v * Real.log (1 / fluxP H f u v)

lemma fluxW_pos (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) (u : W) : 0 < fluxW H f u := by
  have hne : (H.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
  exact Finset.sum_pos (fun v hv => hf_pos u v ((H.mem_neighborFinset u v).mp hv)) hne

lemma fluxN_pos [Nonempty W] (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) : 0 < fluxN H f :=
  Finset.sum_pos (fun u _ => fluxW_pos H f hdeg hf_pos u) Finset.univ_nonempty

lemma fluxQ_pos [Nonempty W] (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) (u : W) : 0 < fluxQ H f u :=
  div_pos (fluxW_pos H f hdeg hf_pos u) (fluxN_pos H f hdeg hf_pos)

lemma sum_fluxQ [Nonempty W] (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) : ∑ u : W, fluxQ H f u = 1 := by
  unfold fluxQ
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (fluxN_pos H f hdeg hf_pos))

lemma fluxP_pos (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) {u v : W} (huv : H.Adj u v) :
    0 < fluxP H f u v :=
  div_pos (hf_pos u v huv) (fluxW_pos H f hdeg hf_pos u)

lemma sum_fluxP (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) (u : W) :
    ∑ v ∈ H.neighborFinset u, fluxP H f u v = 1 := by
  unfold fluxP
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (fluxW_pos H f hdeg hf_pos u))

lemma flux_reversible (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_symm : ∀ u v, f u v = f v u) (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) (u v : W) :
    fluxQ H f u * fluxP H f u v = fluxQ H f v * fluxP H f v u := by
  unfold fluxQ fluxP
  have hwu : fluxW H f u ≠ 0 := ne_of_gt (fluxW_pos H f hdeg hf_pos u)
  have hwv : fluxW H f v ≠ 0 := ne_of_gt (fluxW_pos H f hdeg hf_pos v)
  rw [hf_symm u v]
  field_simp [hwu, hwv]

lemma sum_fluxQ_mul_sum_fluxP [Nonempty W] (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_symm : ∀ u v, f u v = f v u) (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) (g : W → ℝ) :
    ∑ u : W, fluxQ H f u * ∑ v ∈ H.neighborFinset u, fluxP H f u v * g v =
      ∑ v : W, fluxQ H f v * g v := by
  calc ∑ u : W, fluxQ H f u * ∑ v ∈ H.neighborFinset u, fluxP H f u v * g v
      = ∑ u : W, ∑ v ∈ H.neighborFinset u, (fluxQ H f u * fluxP H f u v) * g v := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ u : W, ∑ v : W, (if H.Adj u v then (fluxQ H f u * fluxP H f u v) * g v else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext v; simp [mem_neighborFinset]
    _ = ∑ v : W, ∑ u : W, (if H.Adj v u then (fluxQ H f v * fluxP H f v u) * g v else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        by_cases huv : H.Adj u v
        · simp [huv, adj_symm huv, flux_reversible H f hdeg hf_symm hf_pos u v]
        · have hvu : ¬H.Adj v u := fun h => huv (adj_symm h)
          simp [huv, hvu]
    _ = ∑ v : W, ∑ u ∈ H.neighborFinset v, (fluxQ H f v * fluxP H f v u) * g v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext u; simp [mem_neighborFinset]
    _ = ∑ v : W, fluxQ H f v * g v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have h1 : ∑ u ∈ H.neighborFinset v, (fluxQ H f v * fluxP H f v u) * g v =
            fluxQ H f v * g v * ∑ u ∈ H.neighborFinset v, fluxP H f v u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [h1, sum_fluxP H f hdeg hf_pos v, mul_one]

lemma rtree_markov_log_lower [Nonempty W] (hdeg : ∀ u : W, 1 ≤ H.degree u)
    (hf_symm : ∀ u v, f u v = f v u) (hf_pos : ∀ u v, H.Adj u v → 0 < f u v) :
    ∀ t : RTree,
      (t.leavesNotRoot : ℝ) * fluxHDQ H f +
        ((t.edges - t.leavesNotRoot : ℕ) : ℝ) * fluxHPQ H f ≤
      ∑ u : W, fluxQ H f u * Real.log (t.homVec H u : ℝ)
  | .node [] => by
      simp [RTree.leavesNotRoot, RTree.edges, RTree.size, RTree.homVec]
  | .node (c :: cs) => by
      have ih_c := rtree_markov_log_lower hdeg hf_symm hf_pos c
      have ih_cs := rtree_markov_log_lower hdeg hf_symm hf_pos (.node cs)
      have hsplit : ∑ u : W, fluxQ H f u * Real.log ((RTree.node (c :: cs)).homVec H u : ℝ) =
          (∑ u : W, fluxQ H f u * Real.log (∑ v ∈ H.neighborFinset u, (c.homVec H v : ℝ))) +
          (∑ u : W, fluxQ H f u * Real.log ((RTree.node cs).homVec H u : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [RTree.homVec_node_cons, Nat.cast_mul]
        have h1 : (0 : ℝ) < ∑ v ∈ H.neighborFinset u, (c.homVec H v : ℝ) := by
          have hne : (H.neighborFinset u).Nonempty := by
            rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
          exact Finset.sum_pos (fun v _ => Nat.cast_pos.mpr (rtree_homVec_pos H hdeg c v)) hne
        have h2 : (0 : ℝ) < ((RTree.node cs).homVec H u : ℝ) :=
          Nat.cast_pos.mpr (rtree_homVec_pos H hdeg (.node cs) u)
        rw [Nat.cast_sum, Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
        ring
      rw [hsplit]
      cases hc_eq : c with
      | node ds =>
        cases ds with
        | nil =>
          have hterm1 : ∑ u : W, fluxQ H f u *
              Real.log (∑ v ∈ H.neighborFinset u, ((RTree.node []).homVec H v : ℝ)) =
              fluxHDQ H f := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [RTree.homVec, SimpleGraph.card_neighborFinset_eq_degree]
          rw [hterm1]
          have hlf : (RTree.node (RTree.node [] :: cs)).leavesNotRoot =
              1 + (RTree.node cs).leavesNotRoot := by
            simp [RTree.leavesNotRoot]
          have hed : (RTree.node (RTree.node [] :: cs)).edges -
              (RTree.node (RTree.node [] :: cs)).leavesNotRoot =
              (RTree.node cs).edges - (RTree.node cs).leavesNotRoot := by
            have hle := RTree.leavesNotRoot_le_edges (.node cs)
            simp only [RTree.edges, RTree.size, RTree.leavesNotRoot, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hle ⊢
            omega
          rw [hed, hlf]
          push_cast
          linarith
        | cons d ds' =>
          have hq_nonneg : ∀ u : W, 0 ≤ fluxQ H f u :=
            fun u => le_of_lt (fluxQ_pos H f hdeg hf_pos u)
          have hstep : fluxHPQ H f + ∑ v : W, fluxQ H f v * Real.log (c.homVec H v : ℝ) ≤
              ∑ u : W, fluxQ H f u * Real.log (∑ v ∈ H.neighborFinset u, (c.homVec H v : ℝ)) := by
            have hpt : ∀ u : W,
                (∑ v ∈ H.neighborFinset u, fluxP H f u v * Real.log (1 / fluxP H f u v)) +
                (∑ v ∈ H.neighborFinset u, fluxP H f u v * Real.log (c.homVec H v : ℝ)) ≤
                Real.log (∑ v ∈ H.neighborFinset u, (c.homVec H v : ℝ)) := by
              intro u
              have hconc := sum_mul_log_le_log_sum (H.neighborFinset u)
                (fun v => fluxP H f u v)
                (fun v => (c.homVec H v : ℝ) / fluxP H f u v)
                (fun v hv => le_of_lt (fluxP_pos H f hdeg hf_pos ((H.mem_neighborFinset u v).mp hv)))
                (sum_fluxP H f hdeg hf_pos u)
                (fun v hv => div_pos
                  (Nat.cast_pos.mpr (rtree_homVec_pos H hdeg c v))
                  (fluxP_pos H f hdeg hf_pos ((H.mem_neighborFinset u v).mp hv)))
              have hRHS : ∑ v ∈ H.neighborFinset u,
                  fluxP H f u v * ((c.homVec H v : ℝ) / fluxP H f u v) =
                  ∑ v ∈ H.neighborFinset u, (c.homVec H v : ℝ) := by
                refine Finset.sum_congr rfl fun v hv => ?_
                have hp_ne : fluxP H f u v ≠ 0 :=
                  ne_of_gt (fluxP_pos H f hdeg hf_pos ((H.mem_neighborFinset u v).mp hv))
                field_simp [hp_ne]
              have hLHS : ∑ v ∈ H.neighborFinset u,
                  fluxP H f u v * Real.log ((c.homVec H v : ℝ) / fluxP H f u v) =
                  (∑ v ∈ H.neighborFinset u, fluxP H f u v * Real.log (1 / fluxP H f u v)) +
                  (∑ v ∈ H.neighborFinset u, fluxP H f u v * Real.log (c.homVec H v : ℝ)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun v hv => ?_
                have hp_pos := fluxP_pos H f hdeg hf_pos ((H.mem_neighborFinset u v).mp hv)
                have hh_pos : (0 : ℝ) < (c.homVec H v : ℝ) :=
                  Nat.cast_pos.mpr (rtree_homVec_pos H hdeg c v)
                rw [div_eq_mul_one_div, Real.log_mul (ne_of_gt hh_pos) (by positivity)]
                ring
              rwa [hRHS, hLHS] at hconc
            calc fluxHPQ H f + ∑ v : W, fluxQ H f v * Real.log (c.homVec H v : ℝ)
                = fluxHPQ H f + ∑ u : W, fluxQ H f u *
                    ∑ v ∈ H.neighborFinset u, fluxP H f u v * Real.log (c.homVec H v : ℝ) := by
                  rw [sum_fluxQ_mul_sum_fluxP H f hdeg hf_symm hf_pos
                    (fun v => Real.log (c.homVec H v : ℝ))]
              _ = ∑ u : W, fluxQ H f u *
                    ((∑ v ∈ H.neighborFinset u, fluxP H f u v * Real.log (1 / fluxP H f u v)) +
                     (∑ v ∈ H.neighborFinset u, fluxP H f u v * Real.log (c.homVec H v : ℝ))) := by
                  unfold fluxHPQ
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun u _ => by ring
              _ ≤ ∑ u : W, fluxQ H f u *
                    Real.log (∑ v ∈ H.neighborFinset u, (c.homVec H v : ℝ)) :=
                  Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt u) (hq_nonneg u)
          have hlf : (RTree.node (RTree.node (d :: ds') :: cs)).leavesNotRoot =
              (RTree.node (d :: ds')).leavesNotRoot + (RTree.node cs).leavesNotRoot := by
            simp [RTree.leavesNotRoot]
          have hed : (RTree.node (RTree.node (d :: ds') :: cs)).edges -
              (RTree.node (RTree.node (d :: ds') :: cs)).leavesNotRoot =
              1 + ((RTree.node (d :: ds')).edges - (RTree.node (d :: ds')).leavesNotRoot) +
                ((RTree.node cs).edges - (RTree.node cs).leavesNotRoot) := by
            have h1 := RTree.leavesNotRoot_le_edges (RTree.node (d :: ds'))
            have h2 := RTree.leavesNotRoot_le_edges (.node cs)
            have hsz := RTree.size_pos (RTree.node (d :: ds'))
            simp only [RTree.edges, RTree.size, RTree.leavesNotRoot, List.map_cons,
              List.sum_cons] at h1 h2 hsz ⊢
            omega
          rw [hc_eq] at hstep ih_c
          rw [hed, hlf]
          push_cast
          linarith

theorem tree_markov_entropy_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hdegH : ∀ u : W, 1 ≤ H.degree u)
    (f : W → W → ℝ) (hf_symm : ∀ u v, f u v = f v u) (hf_pos : ∀ u v, H.Adj u v → 0 < f u v)
    (n : ℕ) (hn : 3 ≤ n) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    fluxHQ H f +
      ((Finset.univ.filter fun v => T.degree v = 1).card : ℝ) * fluxHDQ H f +
      (((n - 1) - (Finset.univ.filter fun v => T.degree v = 1).card : ℕ) : ℝ) * fluxHPQ H f ≤
    Real.log (Nat.card (T →g H) : ℝ) := by
  -- Pick a non-leaf root r (exists since n ≥ 3)
  have hex_r : ∃ r : Fin n, 2 ≤ T.degree r := by
    by_contra hall
    push Not at hall
    have hsum : ∑ v : Fin n, T.degree v ≤ n := by
      calc ∑ v : Fin n, T.degree v ≤ ∑ _v : Fin n, 1 :=
            Finset.sum_le_sum fun v _ => by have := hall v; omega
        _ = n := by simp
    rw [tree_sum_degrees T hT, Fintype.card_fin] at hsum
    omega
  obtain ⟨r, hr⟩ := hex_r
  obtain ⟨t, ht_sz, ht_lf, ht_hom⟩ := exists_rtree_of_isTree n T hT (by rw [Fintype.card_fin]) r
  have hlf_eq : t.leavesNotRoot = (Finset.univ.filter fun v => T.degree v = 1).card := by
    rw [ht_lf]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hd hvr; subst hvr; omega
  have hed_eq : t.edges = n - 1 := by
    simp only [RTree.edges, ht_sz, Fintype.card_fin]
  have hcard_eq : (Nat.card (T →g H) : ℝ) = ∑ u : W, (t.homVec H u : ℝ) := by
    rw [card_hom_eq_sum_homAt T H r, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [ht_hom W H u]
  have hconc := sum_mul_log_le_log_sum Finset.univ
    (fun u => fluxQ H f u)
    (fun u => (t.homVec H u : ℝ) / fluxQ H f u)
    (fun u _ => le_of_lt (fluxQ_pos H f hdegH hf_pos u))
    (sum_fluxQ H f hdegH hf_pos)
    (fun u _ => div_pos
      (Nat.cast_pos.mpr (rtree_homVec_pos H hdegH t u))
      (fluxQ_pos H f hdegH hf_pos u))
  have hRHS : ∑ u : W, fluxQ H f u * ((t.homVec H u : ℝ) / fluxQ H f u) =
      (Nat.card (T →g H) : ℝ) := by
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hq_ne : fluxQ H f u ≠ 0 := ne_of_gt (fluxQ_pos H f hdegH hf_pos u)
    field_simp [hq_ne]
  have hLHS : ∑ u : W, fluxQ H f u * Real.log ((t.homVec H u : ℝ) / fluxQ H f u) =
      fluxHQ H f + ∑ u : W, fluxQ H f u * Real.log (t.homVec H u : ℝ) := by
    unfold fluxHQ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hq_pos := fluxQ_pos H f hdegH hf_pos u
    have hh_pos : (0 : ℝ) < (t.homVec H u : ℝ) :=
      Nat.cast_pos.mpr (rtree_homVec_pos H hdegH t u)
    rw [div_eq_mul_one_div, Real.log_mul (ne_of_gt hh_pos) (by positivity)]
    ring
  rw [hRHS, hLHS] at hconc
  have hlow := rtree_markov_log_lower H f hdegH hf_symm hf_pos t
  rw [hlf_eq, hed_eq] at hlow
  linarith

end MarkovEntropy

-- --- 5B. Case 1: max degree >= 4 or at least three degree-3 vertices ---

lemma nat_27_mul_4pow_le (d : ℕ) (hd : 3 ≤ d) : 27 * 4 ^ (d - 1) ≤ 16 * d ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 4 ^ (3 + (k + 1) - 1) = 4 * 4 ^ (3 + k - 1) := by
      have : 3 + (k + 1) - 1 = (3 + k - 1) + 1 := by omega
      rw [this, pow_succ']
    have h2 : 4 * (3 + k) ^ (3 + k) ≤ (3 + (k + 1)) ^ (3 + (k + 1)) := by
      calc 4 * (3 + k) ^ (3 + k)
          ≤ (3 + (k + 1)) * (3 + k) ^ (3 + k) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (3 + (k + 1)) * (3 + (k + 1)) ^ (3 + k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (3 + (k + 1)) ^ (3 + (k + 1)) := by rw [← pow_succ', Nat.add_assoc]
    have hih := ih (by omega)
    rw [h1]
    nlinarith

lemma prod_deg_pow_deg_ge (n : ℕ) (hn : 2 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hcase : (∃ v : Fin n, 4 ≤ T.degree v) ∨
      3 ≤ (Finset.univ.filter fun v => T.degree v = 3).card) :
    4 ^ (n - 1) ≤ ∏ v : Fin n, (T.degree v) ^ (T.degree v) := by
  let S1 := Finset.univ.filter fun v : Fin n => T.degree v = 1
  let S2 := Finset.univ.filter fun v : Fin n => T.degree v = 2
  let S3 := Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v
  have hpos : ∀ v : Fin n, 1 ≤ T.degree v :=
    fun v => tree_pos_degree T hT (by rw [Fintype.card_fin]; omega) v
  have hpart : S1.card + S2.card + S3.card = n := by
    have h1 : ∀ v : Fin n,
        (if T.degree v = 1 then 1 else 0) +
        (if T.degree v = 2 then 1 else 0) +
        (if 3 ≤ T.degree v then 1 else 0) = 1 := by
      intro v; have := hpos v; split_ifs <;> omega
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun v _ => h1 v)
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin] at hsum
    exact hsum
  have hleaf : S1.card = 2 + ∑ v ∈ S3, (T.degree v - 2) :=
    tree_leaf_count_eq T hT (by rw [Fintype.card_fin]; omega)
  have hnm1 : n - 1 = 1 + S2.card + ∑ v ∈ S3, (T.degree v - 1) := by
    have hS3 : ∑ v ∈ S3, (T.degree v - 1) = (∑ v ∈ S3, (T.degree v - 2)) + S3.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := (Finset.mem_filter.mp hv).2
      omega
    omega
  have hLHS : 4 ^ (n - 1) = 4 ^ S2.card * (4 * ∏ v ∈ S3, 4 ^ (T.degree v - 1)) := by
    rw [hnm1, pow_add, pow_add, pow_one, Finset.prod_pow_eq_pow_sum]
    ring
  have hRHS : ∏ v : Fin n, (T.degree v) ^ (T.degree v) =
      4 ^ S2.card * ∏ v ∈ S3, (T.degree v) ^ (T.degree v) := by
    have huniv : (Finset.univ : Finset (Fin n)) = S1 ∪ (S2 ∪ S3) := by
      ext v
      simp only [S1, S2, S3, mem_univ, mem_union, mem_filter, true_and, true_iff]
      have := hpos v; omega
    have hd1 : Disjoint S1 (S2 ∪ S3) := by
      rw [Finset.disjoint_left]; intro v h1 h23
      simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and] at h1 h23
      omega
    have hd2 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro v h2 h3
      simp only [S2, S3, mem_filter, mem_univ, true_and] at h2 h3
      omega
    rw [huniv, Finset.prod_union hd1, Finset.prod_union hd2]
    have hP1 : ∏ v ∈ S1, (T.degree v) ^ (T.degree v) = 1 :=
      Finset.prod_eq_one fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
    have hP2 : ∏ v ∈ S2, (T.degree v) ^ (T.degree v) = 4 ^ S2.card := by
      have : ∀ v ∈ S2, (T.degree v) ^ (T.degree v) = 4 := fun v hv => by
        rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    rw [hP1, hP2, one_mul]
  rw [hLHS, hRHS]
  refine Nat.mul_le_mul_left _ ?_
  have hterm : ∀ v ∈ S3, 4 ^ (T.degree v - 1) ≤ (T.degree v) ^ (T.degree v) := by
    intro v hv
    have := nat_27_mul_4pow_le (T.degree v) (Finset.mem_filter.mp hv).2
    omega
  rcases hcase with ⟨v₀, hv₀⟩ | h3
  · have hv₀_mem : v₀ ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by omega⟩
    rw [← Finset.mul_prod_erase S3 _ hv₀_mem, ← Finset.mul_prod_erase S3 _ hv₀_mem, ← mul_assoc]
    refine Nat.mul_le_mul ?_ (Finset.prod_le_prod' fun v hv => hterm v (Finset.mem_erase.mp hv).2)
    have hpow : 4 * 4 ^ (T.degree v₀ - 1) = 4 ^ (T.degree v₀) := by
      have : T.degree v₀ = (T.degree v₀ - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    rw [hpow]
    exact Nat.pow_le_pow_left hv₀ _
  · have hS3_ge3 : 3 ≤ S3.card := by
      refine le_trans h3 (Finset.card_le_card ?_)
      intro v hv
      simp only [S3, mem_filter, mem_univ, true_and] at hv ⊢
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S3.card)
    have hS3a : 2 ≤ (S3.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S3.erase a).card)
    have hS3ab : 1 ≤ ((S3.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S3.erase a).erase b).card)
    let R := ((S3.erase a).erase b).erase c
    have ha' : a ∈ S3 := ha
    have hb' : b ∈ S3 := (Finset.mem_erase.mp hb).2
    have hc' : c ∈ S3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hprod_split : ∀ g : Fin n → ℕ,
        ∏ v ∈ S3, g v = g a * g b * g c * ∏ v ∈ R, g v := by
      intro g
      rw [← Finset.mul_prod_erase S3 g ha, ← Finset.mul_prod_erase (S3.erase a) g hb,
        ← Finset.mul_prod_erase ((S3.erase a).erase b) g hc]
      ring
    rw [hprod_split, hprod_split, ← mul_assoc]
    have hR : ∏ v ∈ R, 4 ^ (T.degree v - 1) ≤ ∏ v ∈ R, (T.degree v) ^ (T.degree v) :=
      Finset.prod_le_prod' fun v hv => hterm v
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2
    have habc : 4 * (4 ^ (T.degree a - 1) * 4 ^ (T.degree b - 1) * 4 ^ (T.degree c - 1)) ≤
        (T.degree a) ^ (T.degree a) * (T.degree b) ^ (T.degree b) * (T.degree c) ^ (T.degree c) := by
      have ha_le := nat_27_mul_4pow_le (T.degree a) (Finset.mem_filter.mp ha').2
      have hb_le := nat_27_mul_4pow_le (T.degree b) (Finset.mem_filter.mp hb').2
      have hc_le := nat_27_mul_4pow_le (T.degree c) (Finset.mem_filter.mp hc').2
      have hmul3 : (27 * 4 ^ (T.degree a - 1)) * (27 * 4 ^ (T.degree b - 1)) *
          (27 * 4 ^ (T.degree c - 1)) ≤
          (16 * (T.degree a) ^ (T.degree a)) * (16 * (T.degree b) ^ (T.degree b)) *
          (16 * (T.degree c) ^ (T.degree c)) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha_le hb_le) hc_le
      set P := 4 ^ (T.degree a - 1) * 4 ^ (T.degree b - 1) * 4 ^ (T.degree c - 1)
      set Q := (T.degree a) ^ (T.degree a) * (T.degree b) ^ (T.degree b) * (T.degree c) ^ (T.degree c)
      have h1 : 19683 * P ≤ 4096 * Q := by
        have hL : (27 * 4 ^ (T.degree a - 1)) * (27 * 4 ^ (T.degree b - 1)) *
            (27 * 4 ^ (T.degree c - 1)) = 19683 * P := by dsimp [P]; ring
        have hR : (16 * (T.degree a) ^ (T.degree a)) * (16 * (T.degree b) ^ (T.degree b)) *
            (16 * (T.degree c) ^ (T.degree c)) = 4096 * Q := by dsimp [Q]; ring
        omega
      omega
    calc 4 * (4 ^ (T.degree a - 1) * 4 ^ (T.degree b - 1) * 4 ^ (T.degree c - 1)) *
            ∏ v ∈ R, 4 ^ (T.degree v - 1)
        ≤ ((T.degree a) ^ (T.degree a) * (T.degree b) ^ (T.degree b) * (T.degree c) ^ (T.degree c)) *
            ∏ v ∈ R, (T.degree v) ^ (T.degree v) := Nat.mul_le_mul habc hR

theorem case1_hom_ge (n : ℕ) (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hcase : (∃ v : Fin n, 4 ≤ T.degree v) ∨
      3 ≤ (Finset.univ.filter fun v => T.degree v = 3).card) :
    Nat.card (T →g pathGraph n) ≤ Nat.card (T →g T) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdegT : ∀ u : Fin n, 1 ≤ T.degree u :=
    fun u => tree_pos_degree T hT (by rw [Fintype.card_fin]; omega) u
  let f : Fin n → Fin n → ℝ := fun _ _ => 1
  have hf_symm : ∀ u v, f u v = f v u := fun _ _ => rfl
  have hf_pos : ∀ u v, T.Adj u v → 0 < f u v := fun _ _ _ => zero_lt_one
  have hW : ∀ u : Fin n, fluxW T f u = (T.degree u : ℝ) := fun u => by
    simp [fluxW, f, SimpleGraph.card_neighborFinset_eq_degree]
  have hN : fluxN T f = 2 * ((n - 1 : ℕ) : ℝ) := by
    unfold fluxN
    simp_rw [hW]
    rw [← Nat.cast_sum, tree_sum_degrees T hT, Fintype.card_fin]
    push_cast; rfl
  have hN_pos : 0 < fluxN T f := fluxN_pos T f hdegT hf_pos
  have hHPQ_eq : fluxHPQ T f = fluxHDQ T f := by
    unfold fluxHPQ fluxHDQ
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have hd_pos : (0 : ℝ) < (T.degree u : ℝ) := Nat.cast_pos.mpr (hdegT u)
    have hP : ∀ v ∈ T.neighborFinset u, fluxP T f u v = 1 / (T.degree u : ℝ) := fun v _ => by
      simp [fluxP, f, hW u]
    have hterm : ∀ v ∈ T.neighborFinset u,
        fluxP T f u v * Real.log (1 / fluxP T f u v) =
          (1 / (T.degree u : ℝ)) * Real.log (T.degree u : ℝ) := fun v hv => by
      rw [hP v hv, one_div_one_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree]
    field_simp [ne_of_gt hd_pos]
  have hHQ_add : fluxHQ T f + fluxHDQ T f = Real.log (fluxN T f) := by
    unfold fluxHQ fluxHDQ
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ u : Fin n,
        fluxQ T f u * Real.log (1 / fluxQ T f u) + fluxQ T f u * Real.log (T.degree u : ℝ) =
          fluxQ T f u * Real.log (fluxN T f) := by
      intro u
      have hd_pos : (0 : ℝ) < (T.degree u : ℝ) := Nat.cast_pos.mpr (hdegT u)
      have hq_eq : 1 / fluxQ T f u = fluxN T f / (T.degree u : ℝ) := by
        simp [fluxQ, hW u]
      rw [hq_eq, Real.log_div (ne_of_gt hN_pos) (ne_of_gt hd_pos)]
      ring
    rw [Finset.sum_congr rfl fun u _ => hpt u, ← Finset.sum_mul,
      sum_fluxQ T f hdegT hf_pos, one_mul]
  have hHDQ_ge : Real.log 2 ≤ fluxHDQ T f := by
    have hprod := prod_deg_pow_deg_ge n (by omega) T hT hcase
    have hprod_r : ((4 ^ (n - 1) : ℕ) : ℝ) ≤ ((∏ v : Fin n, (T.degree v) ^ (T.degree v) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hprod
    have hposL : (0 : ℝ) < ((4 ^ (n - 1) : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log hposL hprod_r
    have hlogL : Real.log ((4 ^ (n - 1) : ℕ) : ℝ) = fluxN T f * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow, hN]
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    have hlogR : Real.log ((∏ v : Fin n, (T.degree v) ^ (T.degree v) : ℕ) : ℝ) =
        fluxN T f * fluxHDQ T f := by
      rw [Nat.cast_prod, Real.log_prod (fun v _ => by
        have hpos : 0 < (T.degree v) ^ (T.degree v) := Nat.pow_pos (hdegT v)
        exact ne_of_gt (Nat.cast_pos.mpr hpos))]
      unfold fluxHDQ fluxQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Nat.cast_pow, Real.log_pow, hW v]
      field_simp [ne_of_gt hN_pos]
    rw [hlogL, hlogR] at hlog
    exact le_of_mul_le_mul_left hlog hN_pos
  have hent := tree_markov_entropy_bound T hdegT f hf_symm hf_pos n hn T hT
  have hL_le : (Finset.univ.filter fun v => T.degree v = 1).card ≤ n - 1 := by
    have hex_r : ∃ r : Fin n, 2 ≤ T.degree r := by
      by_contra hall; push Not at hall
      have hsum : ∑ v : Fin n, T.degree v ≤ n := by
        calc ∑ v : Fin n, T.degree v ≤ ∑ _v : Fin n, 1 :=
              Finset.sum_le_sum fun v _ => by have := hall v; omega
          _ = n := by simp
      rw [tree_sum_degrees T hT, Fintype.card_fin] at hsum; omega
    obtain ⟨r, hr⟩ := hex_r
    have hsub : (Finset.univ.filter fun v => T.degree v = 1) ⊆ Finset.univ.erase r := by
      intro v hv
      rw [mem_erase]
      exact ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, mem_univ v⟩
    calc (Finset.univ.filter fun v => T.degree v = 1).card
        ≤ (Finset.univ.erase r).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
  rw [hHPQ_eq] at hent
  have hcomb : fluxHQ T f +
      ((Finset.univ.filter fun v => T.degree v = 1).card : ℝ) * fluxHDQ T f +
      (((n - 1) - (Finset.univ.filter fun v => T.degree v = 1).card : ℕ) : ℝ) * fluxHDQ T f =
      (fluxHQ T f + fluxHDQ T f) + ((n - 2 : ℕ) : ℝ) * fluxHDQ T f := by
    have h1 : (((Finset.univ.filter fun v => T.degree v = 1).card : ℕ) : ℝ) +
        (((n - 1) - (Finset.univ.filter fun v => T.degree v = 1).card : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hL_le]
    have h2 : ((n - 1 : ℕ) : ℝ) = 1 + ((n - 2 : ℕ) : ℝ) := by
      have : n - 1 = 1 + (n - 2) := by omega
      rw [this]; push_cast; rfl
    calc fluxHQ T f +
          ((Finset.univ.filter fun v => T.degree v = 1).card : ℝ) * fluxHDQ T f +
          (((n - 1) - (Finset.univ.filter fun v => T.degree v = 1).card : ℕ) : ℝ) * fluxHDQ T f
        = fluxHQ T f + ((((Finset.univ.filter fun v => T.degree v = 1).card : ℕ) : ℝ) +
            (((n - 1) - (Finset.univ.filter fun v => T.degree v = 1).card : ℕ) : ℝ)) * fluxHDQ T f := by ring
      _ = fluxHQ T f + (1 + ((n - 2 : ℕ) : ℝ)) * fluxHDQ T f := by rw [h1, h2]
      _ = (fluxHQ T f + fluxHDQ T f) + ((n - 2 : ℕ) : ℝ) * fluxHDQ T f := by ring
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge : Real.log (((n - 1) * 2 ^ (n - 1) : ℕ) : ℝ) ≤
      Real.log (Nat.card (T →g T) : ℝ) := by
    have hL : Real.log (((n - 1) * 2 ^ (n - 1) : ℕ) : ℝ) =
        Real.log (fluxN T f) + ((n - 2 : ℕ) : ℝ) * Real.log 2 := by
      rw [hN, Real.log_mul (by norm_num) (ne_of_gt hnm1_pos)]
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (ne_of_gt hnm1_pos) (by positivity), Real.log_pow]
      have h2 : ((n - 1 : ℕ) : ℝ) = 1 + ((n - 2 : ℕ) : ℝ) := by
        have : n - 1 = 1 + (n - 2) := by omega
        rw [this]; push_cast; rfl
      simp only [Nat.cast_ofNat]
      rw [h2]; ring
    rw [hL, ← hHQ_add]
    have hmul : ((n - 2 : ℕ) : ℝ) * Real.log 2 ≤ ((n - 2 : ℕ) : ℝ) * fluxHDQ T f :=
      mul_le_mul_of_nonneg_left hHDQ_ge (Nat.cast_nonneg _)
    linarith
  have hHom_TT_pos : 0 < Nat.card (T →g T) := by
    have : Nonempty (T →g T) := ⟨SimpleGraph.Hom.id⟩
    have : Finite (T →g T) := finite_hom T T
    exact Nat.card_pos
  have hnat_ge : (n - 1) * 2 ^ (n - 1) ≤ Nat.card (T →g T) := by
    rw [← @Nat.cast_le ℝ]
    have hpos_lhs : (0 : ℝ) < (((n - 1) * 2 ^ (n - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    exact (Real.log_le_log_iff hpos_lhs (Nat.cast_pos.mpr hHom_TT_pos)).mp hlog_ge
  have hpow2 : 2 ≤ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc Nat.card (T →g pathGraph n)
      ≤ Nat.card (starG n →g pathGraph n) := hom_le_starG n (by omega) T hT (pathGraph n)
    _ = (n - 2) * 2 ^ (n - 1) + 2 := card_hom_starG_pathGraph n n (by omega) (by omega)
    _ ≤ (n - 1) * 2 ^ (n - 1) := by
        have : (n - 1) * 2 ^ (n - 1) = (n - 2) * 2 ^ (n - 1) + 2 ^ (n - 1) := by
          have hsub : n - 1 = (n - 2) + 1 := by omega
          rw [hsub, add_mul, one_mul]
        omega
    _ ≤ Nat.card (T →g T) := hnat_ge

-- --- 5C. Case 2: max degree = 3 and exactly two degree-3 vertices (4-leaf double-spiders) ---

lemma log_three_div_two_ge : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
  have hinv : Real.log (2 / 3) = -Real.log (3 / 2) := by
    rw [← Real.log_inv]
    congr 1; norm_num
  linarith

lemma phi_nonneg_of_le_two (L : ℕ) (hL : L ≤ 2) :
    0 ≤ (6 - (L : ℝ)) * Real.log ((6 - (L : ℝ)) / 4) +
      (2 - (L : ℝ)) * (3 * Real.log (3 / 4)) := by
  interval_cases L
  · simp only [Nat.cast_zero]
    have h : (6 - (0 : ℝ)) * Real.log ((6 - (0 : ℝ)) / 4) +
        (2 - (0 : ℝ)) * (3 * Real.log (3 / 4)) =
        6 * Real.log (9 / 8) := by
      have hlog : Real.log ((6 - (0 : ℝ)) / 4) + Real.log (3 / 4) = Real.log (9 / 8) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        congr 1; norm_num
      linarith
    rw [h]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  · simp only [Nat.cast_one]
    have h : (6 - (1 : ℝ)) * Real.log ((6 - (1 : ℝ)) / 4) +
        (2 - (1 : ℝ)) * (3 * Real.log (3 / 4)) =
        Real.log (84375 / 65536) := by
      have h1 : (5 : ℝ) * Real.log (5 / 4) = Real.log ((5 / 4 : ℝ) ^ (5 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      have h2 : (3 : ℝ) * Real.log (3 / 4) = Real.log ((3 / 4 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      have h3 : Real.log ((5 / 4 : ℝ) ^ (5 : ℕ)) + Real.log ((3 / 4 : ℝ) ^ (3 : ℕ)) =
          Real.log (84375 / 65536) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; norm_num
      have h4 : (6 - (1 : ℝ)) = 5 := by norm_num
      have h5 : (2 - (1 : ℝ)) = 1 := by norm_num
      rw [h4, h5, one_mul, h1, h2, h3]
    rw [h]
    exact Real.log_nonneg (by norm_num)
  · -- L = 2: 4 * log(1) + 0 = 0
    norm_num

theorem case2_hom_ge (n : ℕ) (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg3 : ∀ v : Fin n, T.degree v ≤ 3)
    (hc3 : (Finset.univ.filter fun v => T.degree v = 3).card = 2) :
    Nat.card (T →g pathGraph n) ≤ Nat.card (T →g T) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdegT : ∀ u : Fin n, 1 ≤ T.degree u :=
    fun u => tree_pos_degree T hT (by rw [Fintype.card_fin]; omega) u
  let S1 := Finset.univ.filter fun v : Fin n => T.degree v = 1
  let S2 := Finset.univ.filter fun v : Fin n => T.degree v = 2
  let S3 := Finset.univ.filter fun v : Fin n => T.degree v = 3
  let S23 := Finset.univ.filter fun v : Fin n => 2 ≤ T.degree v
  obtain ⟨x, y, hxy, hS3_eq⟩ := Finset.card_eq_two.mp hc3
  have hx_deg : T.degree x = 3 := (Finset.mem_filter.mp (by rw [show S3 = {x, y} from hS3_eq]; simp : x ∈ S3)).2
  have hy_deg : T.degree y = 3 := (Finset.mem_filter.mp (by rw [show S3 = {x, y} from hS3_eq]; simp : y ∈ S3)).2
  have hS1_card : S1.card = 4 := by
    have hlf := tree_leaf_count_eq T hT (by rw [Fintype.card_fin]; omega)
    have hfilt : (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v) = S3 := by
      ext v; simp only [S3, mem_filter, mem_univ, true_and]; have := hdeg3 v; omega
    rw [hfilt, show S3 = {x, y} from hS3_eq, Finset.sum_pair hxy, hx_deg, hy_deg] at hlf
    exact hlf
  have hn6 : 6 ≤ n := by
    have hdisj : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro v h1 h3
      simp only [S1, S3, mem_filter, mem_univ, true_and] at h1 h3; omega
    have hle : (S1 ∪ S3).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S1 ∪ S3)
    rw [Finset.card_union_of_disjoint hdisj, hS1_card, hc3] at hle
    omega
  -- Define universal flux f(u, v) = 1 if leaf edge else 2
  let f : Fin n → Fin n → ℝ := fun u v => if T.degree u = 1 ∨ T.degree v = 1 then 1 else 2
  have hf_symm : ∀ u v, f u v = f v u := fun u v => by
    dsimp [f]; by_cases hu : T.degree u = 1 <;> by_cases hv : T.degree v = 1 <;> simp [hu, hv]
  have hf_pos : ∀ u v, T.Adj u v → 0 < f u v := fun u v _ => by
    dsimp [f]; split_ifs <;> norm_num
  let L (v : Fin n) : ℕ := ((T.neighborFinset v).filter fun u => T.degree u = 1).card
  have hW_S1 : ∀ v ∈ S1, fluxW T f v = 1 := by
    intro v hv
    have hdv : T.degree v = 1 := (Finset.mem_filter.mp hv).2
    unfold fluxW
    have hterm : ∀ u ∈ T.neighborFinset v, f v u = 1 := fun u _ => by simp [f, hdv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree, hdv, Nat.cast_one]
  have hW_S23 : ∀ v ∈ S23, fluxW T f v = 2 * (T.degree v : ℝ) - (L v : ℝ) := by
    intro v hv
    have hdv : 2 ≤ T.degree v := (Finset.mem_filter.mp hv).2
    have hdv1 : T.degree v ≠ 1 := by omega
    unfold fluxW
    have hterm : ∀ u ∈ T.neighborFinset v,
        f v u = 2 - (if T.degree u = 1 then (1 : ℝ) else 0) := fun u _ => by
      dsimp [f]; simp only [hdv1, false_or]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    dsimp [L]; ring
  have hsum_L : ∑ v ∈ S23, L v = 4 := by
    calc ∑ v ∈ S23, L v
        = ∑ v ∈ S23, ∑ u ∈ S1, (if T.Adj v u then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
          dsimp only [L]
          congr 1; ext u
          simp only [S1, mem_filter, mem_neighborFinset, mem_univ, true_and]
          tauto
      _ = ∑ u ∈ S1, ∑ v ∈ S23, (if T.Adj v u then 1 else 0) := Finset.sum_comm
      _ = ∑ u ∈ S1, 1 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hdu : T.degree u = 1 := (Finset.mem_filter.mp hu).2
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
          have hset : S23.filter (fun v => T.Adj v u) = T.neighborFinset u := by
            ext v
            simp only [S23, mem_filter, mem_univ, true_and, mem_neighborFinset]
            constructor
            · rintro ⟨_, hvu⟩; exact adj_symm hvu
            · intro huv
              have hne1 : T.degree v ≠ 1 :=
                tree_no_adj_leaves T hT (by rw [Fintype.card_fin]; omega) huv hdu
              have hge1 := hdegT v
              exact ⟨by omega, adj_symm huv⟩
          rw [hset, SimpleGraph.card_neighborFinset_eq_degree, hdu]
      _ = 4 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hS1_card]
  have huniv_123 : (Finset.univ : Finset (Fin n)) = S1 ∪ S23 := by
    ext v; simp only [S1, S23, mem_univ, mem_union, mem_filter, true_and, true_iff]
    have := hdegT v; omega
  have hdisj_123 : Disjoint S1 S23 := by
    rw [Finset.disjoint_left]; intro v h1 h23
    simp only [S1, S23, mem_filter, mem_univ, true_and] at h1 h23; omega
  have hS23_union : S23 = S2 ∪ S3 := by
    ext v; simp only [S23, S2, S3, mem_union, mem_filter, mem_univ, true_and]
    have := hdeg3 v; omega
  have hdisj_23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro v h2 h3
    simp only [S2, S3, mem_filter, mem_univ, true_and] at h2 h3; omega
  have hN_eq : fluxN T f = 4 * ((n : ℝ) - 3) := by
    have hdeg_S23 : ∑ v ∈ S23, T.degree v = 2 * n - 6 := by
      have htot := tree_sum_degrees T hT
      rw [Fintype.card_fin] at htot
      have hsp : ∑ v : Fin n, T.degree v = (∑ v ∈ S1, T.degree v) + ∑ v ∈ S23, T.degree v := by
        conv_lhs => rw [huniv_123]
        exact Finset.sum_union hdisj_123
      have hs1 : ∑ v ∈ S1, T.degree v = 4 := by
        have : ∀ v ∈ S1, T.degree v = 1 := fun v hv => (Finset.mem_filter.mp hv).2
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one, hS1_card]
      omega
    unfold fluxN
    rw [huniv_123, Finset.sum_union hdisj_123]
    have h1 : ∑ v ∈ S1, fluxW T f v = 4 := by
      rw [Finset.sum_congr rfl hW_S1, Finset.sum_const, nsmul_eq_mul, mul_one, hS1_card]
      norm_num
    have h2 : ∑ v ∈ S23, fluxW T f v = 2 * ((2 * n - 6 : ℕ) : ℝ) - 4 := by
      rw [Finset.sum_congr rfl hW_S23, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Nat.cast_sum, hdeg_S23, ← Nat.cast_sum, hsum_L]
      norm_num
    rw [h1, h2, Nat.cast_sub (by omega : 6 ≤ 2 * n)]
    push_cast; ring
  have hN_pos : 0 < fluxN T f := by rw [hN_eq]; have : (6 : ℝ) ≤ n := Nat.cast_le.mpr hn6; linarith
  have hN_ne : fluxN T f ≠ 0 := ne_of_gt hN_pos
  -- Compute ∑ v, ∑ u ∈ N(v), f v u * log (f v u) = (N - 8) * log 2
  have hsum_flogf : ∑ v : Fin n, ∑ u ∈ T.neighborFinset v, f v u * Real.log (f v u) =
      (fluxN T f - 8) * Real.log 2 := by
    have hpt : ∀ v u : Fin n,
        f v u * Real.log (f v u) =
          (f v u - (if T.degree v = 1 ∨ T.degree u = 1 then 1 else 0)) * Real.log 2 := by
      intro v u
      dsimp [f]
      split_ifs <;> simp
    simp_rw [hpt, ← Finset.sum_mul]
    congr 1
    simp_rw [Finset.sum_sub_distrib]
    have hfirst : ∑ v : Fin n, ∑ u ∈ T.neighborFinset v, f v u = fluxN T f := rfl
    rw [hfirst]
    congr 1
    rw [huniv_123, Finset.sum_union hdisj_123]
    have h1 : ∑ v ∈ S1, ∑ u ∈ T.neighborFinset v,
        (if T.degree v = 1 ∨ T.degree u = 1 then (1 : ℝ) else 0) = 4 := by
      have : ∀ v ∈ S1, ∑ u ∈ T.neighborFinset v,
          (if T.degree v = 1 ∨ T.degree u = 1 then (1 : ℝ) else 0) = 1 := by
        intro v hv
        have hdv : T.degree v = 1 := (Finset.mem_filter.mp hv).2
        simp [hdv, SimpleGraph.card_neighborFinset_eq_degree]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, hS1_card]; norm_num
    have h2 : ∑ v ∈ S23, ∑ u ∈ T.neighborFinset v,
        (if T.degree v = 1 ∨ T.degree u = 1 then (1 : ℝ) else 0) = 4 := by
      have : ∀ v ∈ S23, ∑ u ∈ T.neighborFinset v,
          (if T.degree v = 1 ∨ T.degree u = 1 then (1 : ℝ) else 0) = (L v : ℝ) := by
        intro v hv
        have hdv : T.degree v ≠ 1 := by have := (Finset.mem_filter.mp hv).2; omega
        simp only [hdv, false_or, Finset.sum_ite, Finset.sum_const,
          nsmul_eq_mul, mul_one, mul_zero, add_zero]
        rfl
      rw [Finset.sum_congr rfl this, ← Nat.cast_sum, hsum_L]; norm_num
    rw [h1, h2]; norm_num
  -- Identity 1: N * HQ = N * log N - ∑ w log w
  have hN_HQ : fluxN T f * fluxHQ T f =
      fluxN T f * Real.log (fluxN T f) - ∑ v : Fin n, fluxW T f v * Real.log (fluxW T f v) := by
    unfold fluxHQ fluxQ
    rw [Finset.mul_sum]
    have hpt : ∀ v : Fin n,
        fluxN T f * (fluxW T f v / fluxN T f * Real.log (1 / (fluxW T f v / fluxN T f))) =
          fluxW T f v * Real.log (fluxN T f) - fluxW T f v * Real.log (fluxW T f v) := by
      intro v
      have hwp := fluxW_pos T f hdegT hf_pos v
      have h1 : 1 / (fluxW T f v / fluxN T f) = fluxN T f / fluxW T f v := by field_simp [hN_ne, ne_of_gt hwp]
      rw [h1, Real.log_div hN_ne (ne_of_gt hwp)]
      field_simp [hN_ne]
    rw [Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  -- Identity 2: N * HPQ = ∑ w log w - (N - 8) * log 2
  have hN_HPQ : fluxN T f * fluxHPQ T f =
      (∑ v : Fin n, fluxW T f v * Real.log (fluxW T f v)) - (fluxN T f - 8) * Real.log 2 := by
    unfold fluxHPQ fluxQ fluxP
    rw [Finset.mul_sum]
    have hpt : ∀ v : Fin n,
        fluxN T f * (fluxW T f v / fluxN T f *
          ∑ u ∈ T.neighborFinset v, f v u / fluxW T f v * Real.log (1 / (f v u / fluxW T f v))) =
        fluxW T f v * Real.log (fluxW T f v) -
          ∑ u ∈ T.neighborFinset v, f v u * Real.log (f v u) := by
      intro v
      have hwp := fluxW_pos T f hdegT hf_pos v
      have hw_ne := ne_of_gt hwp
      have hstep : ∀ u ∈ T.neighborFinset v,
          fluxW T f v * (f v u / fluxW T f v * Real.log (1 / (f v u / fluxW T f v))) =
          f v u * Real.log (fluxW T f v) - f v u * Real.log (f v u) := by
        intro u hu
        have hfp := hf_pos v u ((T.mem_neighborFinset v u).mp hu)
        have h1 : 1 / (f v u / fluxW T f v) = fluxW T f v / f v u := by
          field_simp [hw_ne, ne_of_gt hfp]
        rw [h1, Real.log_div hw_ne (ne_of_gt hfp)]
        field_simp [hw_ne]
      have hcancel : fluxN T f * (fluxW T f v / fluxN T f *
          ∑ u ∈ T.neighborFinset v, f v u / fluxW T f v * Real.log (1 / (f v u / fluxW T f v))) =
          ∑ u ∈ T.neighborFinset v,
            fluxW T f v * (f v u / fluxW T f v * Real.log (1 / (f v u / fluxW T f v))) := by
        rw [← Finset.mul_sum]
        field_simp [hN_ne]
      rw [hcancel, Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    rw [Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_sub_distrib, hsum_flogf]
  -- Identity 3: log 2 ≤ HPQ via phi(Lx) + phi(Ly) ≥ 0
  have hLx_le : L x ≤ 2 := tree_degree_three_le_two_leaf_nbr T hT (by rw [Fintype.card_fin]; omega) hx_deg
  have hLy_le : L y ≤ 2 := tree_degree_three_le_two_leaf_nbr T hT (by rw [Fintype.card_fin]; omega) hy_deg
  have hHPQ_ge : Real.log 2 ≤ fluxHPQ T f := by
    have hdiff : fluxN T f * (fluxHPQ T f - Real.log 2) =
        ((6 - (L x : ℝ)) * Real.log ((6 - (L x : ℝ)) / 4) + (2 - (L x : ℝ)) * (3 * Real.log (3 / 4))) +
        ((6 - (L y : ℝ)) * Real.log ((6 - (L y : ℝ)) / 4) + (2 - (L y : ℝ)) * (3 * Real.log (3 / 4))) := by
      have h1 : fluxN T f * (fluxHPQ T f - Real.log 2) =
          (∑ v ∈ S23, fluxW T f v * Real.log (fluxW T f v / 4)) := by
        have hS1_zero : ∑ v ∈ S1, fluxW T f v * Real.log (fluxW T f v) = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [hW_S1 v hv, Real.log_one, mul_zero]
        have hsum_wS23 : ∑ v ∈ S23, fluxW T f v = fluxN T f - 4 := by
          have htot : fluxN T f = (∑ v ∈ S1, fluxW T f v) + ∑ v ∈ S23, fluxW T f v := by
            unfold fluxN; rw [huniv_123, Finset.sum_union hdisj_123]
          have hs1 : ∑ v ∈ S1, fluxW T f v = 4 := by
            rw [Finset.sum_congr rfl hW_S1, Finset.sum_const, nsmul_eq_mul, mul_one, hS1_card]; norm_num
          linarith
        have hS23_log : ∑ v ∈ S23, fluxW T f v * Real.log (fluxW T f v / 4) =
            (∑ v ∈ S23, fluxW T f v * Real.log (fluxW T f v)) -
              (fluxN T f - 4) * (2 * Real.log 2) := by
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
          have hpt : ∀ v ∈ S23,
              fluxW T f v * Real.log (fluxW T f v / 4) =
                fluxW T f v * Real.log (fluxW T f v) - fluxW T f v * (2 * Real.log 2) := fun v _ => by
            rw [Real.log_div (ne_of_gt (fluxW_pos T f hdegT hf_pos v)) (by norm_num), h4]; ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_wS23]
        have hsplit_all : ∑ v : Fin n, fluxW T f v * Real.log (fluxW T f v) =
            ∑ v ∈ S23, fluxW T f v * Real.log (fluxW T f v) := by
          rw [huniv_123, Finset.sum_union hdisj_123, hS1_zero, zero_add]
        rw [mul_sub, hN_HPQ, hsplit_all, hS23_log]
        ring
      rw [h1, hS23_union, Finset.sum_union hdisj_23]
      have hS2_sum : ∑ v ∈ S2, fluxW T f v * Real.log (fluxW T f v / 4) =
          ((∑ v ∈ S2, L v : ℕ) : ℝ) * (3 * Real.log (3 / 4)) := by
        have hpt : ∀ v ∈ S2,
            fluxW T f v * Real.log (fluxW T f v / 4) = (L v : ℝ) * (3 * Real.log (3 / 4)) := by
          intro v hv
          have hdv : T.degree v = 2 := (Finset.mem_filter.mp hv).2
          have hv23 : v ∈ S23 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
          have hLv : L v ≤ 1 := tree_degree_two_le_one_leaf_nbr T hT (by rw [Fintype.card_fin]; omega) hdv
          rw [hW_S23 v hv23, hdv]
          interval_cases (L v) <;> norm_num
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, Nat.cast_sum]
      have hL_S2 : ((∑ v ∈ S2, L v : ℕ) : ℝ) = (2 - (L x : ℝ)) + (2 - (L y : ℝ)) := by
        have hsp := hsum_L
        rw [hS23_union, Finset.sum_union hdisj_23, show S3 = {x, y} from hS3_eq,
          Finset.sum_pair hxy] at hsp
        have hcast : ((∑ v ∈ S2, L v : ℕ) : ℝ) + ((L x : ℝ) + (L y : ℝ)) = 4 := by
          exact_mod_cast hsp
        linarith
      have hx23 : x ∈ S23 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
      have hy23 : y ∈ S23 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
      have hWx : fluxW T f x = 6 - (L x : ℝ) := by rw [hW_S23 x hx23, hx_deg]; norm_num
      have hWy : fluxW T f y = 6 - (L y : ℝ) := by rw [hW_S23 y hy23, hy_deg]; norm_num
      rw [hS2_sum, hL_S2, show S3 = {x, y} from hS3_eq, Finset.sum_pair hxy, hWx, hWy]
      ring
    have hphi : 0 ≤ fluxN T f * (fluxHPQ T f - Real.log 2) := by
      rw [hdiff]
      exact add_nonneg (phi_nonneg_of_le_two (L x) hLx_le) (phi_nonneg_of_le_two (L y) hLy_le)
    have : 0 ≤ fluxHPQ T f - Real.log 2 := nonneg_of_mul_nonneg_right hphi hN_pos
    linarith
  -- Identity 4: N * HDQ = (N - 4) * log 2 + (w x + w y) * log (3/2)
  have hx23 : x ∈ S23 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
  have hy23 : y ∈ S23 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
  have hWx_ge : 4 ≤ fluxW T f x := by
    rw [hW_S23 x hx23, hx_deg]
    have : (L x : ℝ) ≤ 2 := by exact_mod_cast hLx_le
    simp only [Nat.cast_ofNat]; linarith
  have hWy_ge : 4 ≤ fluxW T f y := by
    rw [hW_S23 y hy23, hy_deg]
    have : (L y : ℝ) ≤ 2 := by exact_mod_cast hLy_le
    simp only [Nat.cast_ofNat]; linarith
  have hN_HDQ : fluxN T f * fluxHDQ T f =
      (fluxN T f - 4) * Real.log 2 + (fluxW T f x + fluxW T f y) * Real.log (3 / 2) := by
    unfold fluxHDQ fluxQ
    rw [Finset.mul_sum]
    have hcancel : ∀ v : Fin n,
        fluxN T f * (fluxW T f v / fluxN T f * Real.log (T.degree v : ℝ)) =
          fluxW T f v * Real.log (T.degree v : ℝ) := fun v => by field_simp [hN_ne]
    rw [Finset.sum_congr rfl fun v _ => hcancel v, huniv_123, Finset.sum_union hdisj_123]
    have hS1_z : ∑ v ∈ S1, fluxW T f v * Real.log (T.degree v : ℝ) = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [(Finset.mem_filter.mp hv).2]; simp
    rw [hS1_z, zero_add, hS23_union, Finset.sum_union hdisj_23]
    have hS2_eq : ∑ v ∈ S2, fluxW T f v * Real.log (T.degree v : ℝ) =
        (∑ v ∈ S2, fluxW T f v) * Real.log 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; norm_num
    have hlog3 : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num)]; ring
    have hS3_eq' : ∑ v ∈ S3, fluxW T f v * Real.log (T.degree v : ℝ) =
        (fluxW T f x + fluxW T f y) * Real.log 2 +
          (fluxW T f x + fluxW T f y) * Real.log (3 / 2) := by
      rw [show S3 = {x, y} from hS3_eq, Finset.sum_pair hxy, hx_deg, hy_deg]
      simp only [Nat.cast_ofNat, hlog3]; ring
    have hsum_wS2 : (∑ v ∈ S2, fluxW T f v) + (fluxW T f x + fluxW T f y) = fluxN T f - 4 := by
      have htot : fluxN T f = (∑ v ∈ S1, fluxW T f v) +
          ((∑ v ∈ S2, fluxW T f v) + (fluxW T f x + fluxW T f y)) := by
        unfold fluxN
        rw [huniv_123, Finset.sum_union hdisj_123, hS23_union, Finset.sum_union hdisj_23,
          show S3 = {x, y} from hS3_eq, Finset.sum_pair hxy]
      have hs1 : ∑ v ∈ S1, fluxW T f v = 4 := by
        rw [Finset.sum_congr rfl hW_S1, Finset.sum_const, nsmul_eq_mul, mul_one, hS1_card]; norm_num
      linarith
    rw [hS2_eq, hS3_eq', ← add_assoc, ← add_mul, hsum_wS2]
  have hHDQ_ge : Real.log 2 ≤ fluxHDQ T f := by
    have h98 : 0 ≤ 8 * Real.log (3 / 2) - 4 * Real.log 2 := by
      have : 8 * Real.log (3 / 2) - 4 * Real.log 2 = 4 * Real.log (9 / 8) := by
        have h1 : 2 * Real.log (3 / 2) = Real.log (9 / 4) := by
          rw [show (2 : ℝ) * Real.log (3 / 2) = ((2 : ℕ) : ℝ) * Real.log (3 / 2) by norm_num,
            ← Real.log_pow]
          congr 1; norm_num
        have h2 : Real.log (9 / 4) - Real.log 2 = Real.log (9 / 8) := by
          rw [← Real.log_div (by norm_num) (by norm_num)]
          congr 1; norm_num
        linarith
      rw [this]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    have hlog32_pos : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    have hmul : 0 ≤ fluxN T f * (fluxHDQ T f - Real.log 2) := by
      rw [mul_sub, hN_HDQ]
      nlinarith
    have : 0 ≤ fluxHDQ T f - Real.log 2 := nonneg_of_mul_nonneg_right hmul hN_pos
    linarith
  -- Combine into the final strict log inequality
  have hent := tree_markov_entropy_bound T hdegT f hf_symm hf_pos n hn T hT
  have hS1_eq_filt : (Finset.univ.filter fun v => T.degree v = 1).card = 4 := hS1_card
  rw [hS1_eq_filt] at hent
  have hNm3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (6 : ℝ) ≤ n := Nat.cast_le.mpr hn6; linarith
  have hblock : Real.log ((n : ℝ) - 3) + 3 * Real.log 2 + 4 * Real.log (3 / 2) / ((n : ℝ) - 3) ≤
      fluxHQ T f + fluxHPQ T f + 2 * fluxHDQ T f := by
    have hmul : fluxN T f * (fluxHQ T f + fluxHPQ T f + 2 * fluxHDQ T f) =
        fluxN T f * Real.log ((n : ℝ) - 3) + 3 * fluxN T f * Real.log 2 +
          2 * (fluxW T f x + fluxW T f y) * Real.log (3 / 2) := by
      have hlogN : Real.log (fluxN T f) = 2 * Real.log 2 + Real.log ((n : ℝ) - 3) := by
        rw [hN_eq, Real.log_mul (by norm_num) (ne_of_gt hNm3_pos)]
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      have h1 : fluxN T f * (fluxHQ T f + fluxHPQ T f) =
          fluxN T f * Real.log (fluxN T f) - (fluxN T f - 8) * Real.log 2 := by
        linarith [hN_HQ, hN_HPQ]
      rw [hlogN] at h1
      linarith [h1, hN_HDQ]
    have hlog32_nonneg : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    have hge_mul : fluxN T f * (Real.log ((n : ℝ) - 3) + 3 * Real.log 2 +
          4 * Real.log (3 / 2) / ((n : ℝ) - 3)) ≤
        fluxN T f * (fluxHQ T f + fluxHPQ T f + 2 * fluxHDQ T f) := by
      rw [hmul]
      have hsimp : fluxN T f * (Real.log ((n : ℝ) - 3) + 3 * Real.log 2 +
            4 * Real.log (3 / 2) / ((n : ℝ) - 3)) =
          fluxN T f * Real.log ((n : ℝ) - 3) + 3 * fluxN T f * Real.log 2 +
            16 * Real.log (3 / 2) := by
        rw [hN_eq]; field_simp [ne_of_gt hNm3_pos]; ring
      rw [hsimp]
      nlinarith
    exact le_of_mul_le_mul_left hge_mul hN_pos
  have hlog_strict : Real.log ((n : ℝ) - 2 + 1 / 8) <
      Real.log ((n : ℝ) - 3) + 4 * Real.log (3 / 2) / ((n : ℝ) - 3) := by
    have hpos_num : (0 : ℝ) < (n : ℝ) - 2 + 1 / 8 := by linarith
    have hratio := Real.log_le_sub_one_of_pos (div_pos hpos_num hNm3_pos)
    have hlog_split : Real.log ((n : ℝ) - 2 + 1 / 8) - Real.log ((n : ℝ) - 3) =
        Real.log (((n : ℝ) - 2 + 1 / 8) / ((n : ℝ) - 3)) :=
      (Real.log_div (ne_of_gt hpos_num) (ne_of_gt hNm3_pos)).symm
    have hsub : ((n : ℝ) - 2 + 1 / 8) / ((n : ℝ) - 3) - 1 = (9 / 8) / ((n : ℝ) - 3) := by
      field_simp [ne_of_gt hNm3_pos]; ring
    have hlt_num : (9 : ℝ) / 8 < 4 * Real.log (3 / 2) := by
      have := log_three_div_two_ge; linarith
    have hlt_div : (9 / 8 : ℝ) / ((n : ℝ) - 3) < 4 * Real.log (3 / 2) / ((n : ℝ) - 3) :=
      div_lt_div_of_pos_right hlt_num hNm3_pos
    linarith
  have hlog_tot : Real.log (((n : ℝ) - 2 + 1 / 8) * (2 : ℝ) ^ (n - 1)) <
      Real.log (Nat.card (T →g T) : ℝ) := by
    have hL : Real.log (((n : ℝ) - 2 + 1 / 8) * (2 : ℝ) ^ (n - 1)) =
        Real.log ((n : ℝ) - 2 + 1 / 8) + ((n - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have hsplit_n : (((n - 1) - 4 : ℕ) : ℝ) = 1 + ((n - 6 : ℕ) : ℝ) := by
      have : (n - 1) - 4 = 1 + (n - 6) := by omega
      rw [this]; push_cast; rfl
    have hnm1 : ((n - 1 : ℕ) : ℝ) = 5 + ((n - 6 : ℕ) : ℝ) := by
      have : n - 1 = 5 + (n - 6) := by omega
      rw [this]; push_cast; rfl
    have htail : ((n - 6 : ℕ) : ℝ) * Real.log 2 ≤ ((n - 6 : ℕ) : ℝ) * fluxHPQ T f :=
      mul_le_mul_of_nonneg_left hHPQ_ge (Nat.cast_nonneg _)
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hL, hnm1]
    rw [h4, hsplit_n] at hent
    linarith
  have hHom_TT_pos : 0 < Nat.card (T →g T) := by
    have : Nonempty (T →g T) := ⟨SimpleGraph.Hom.id⟩
    have : Finite (T →g T) := finite_hom T T
    exact Nat.card_pos
  have hpos_lhs : (0 : ℝ) < ((n : ℝ) - 2 + 1 / 8) * (2 : ℝ) ^ (n - 1) :=
    mul_pos (by linarith) (by positivity)
  have hreal_gt : ((n : ℝ) - 2 + 1 / 8) * (2 : ℝ) ^ (n - 1) < (Nat.card (T →g T) : ℝ) :=
    (Real.log_lt_log_iff hpos_lhs (Nat.cast_pos.mpr hHom_TT_pos)).mp hlog_tot
  have hpow_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have h5 : 5 ≤ n - 1 := by omega
    calc (16 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast Nat.pow_le_pow_right (by omega) h5
  have hnat_ge : (n - 2) * 2 ^ (n - 1) + 2 ≤ Nat.card (T →g T) := by
    rw [← @Nat.cast_le ℝ]
    have hcast : (((n - 2) * 2 ^ (n - 1) + 2 : ℕ) : ℝ) =
        ((n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) + 2 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_pow]
      norm_num
    rw [hcast]
    linarith
  calc Nat.card (T →g pathGraph n)
      ≤ Nat.card (starG n →g pathGraph n) := hom_le_starG n (by omega) T hT (pathGraph n)
    _ = (n - 2) * 2 ^ (n - 1) + 2 := card_hom_starG_pathGraph n n (by omega) (by omega)
    _ ≤ Nat.card (T →g T) := hnat_ge

-- --- 5D. Case 3: max degree = 3 and unique degree-3 vertex (3-leaf spiders) ---

def walkCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → V → ℕ
  | 0, _ => 1
  | r + 1, v => ∑ u ∈ G.neighborFinset v, walkCount G r u

lemma walkCount_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : ∀ r (v : V₁), walkCount G₁ r v = walkCount G₂ r (e v) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro v
    simp only [walkCount]
    refine Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_neighborFinset] at hu ⊢
      exact e.map_rel_iff.mpr hu
    · intro u₁ _ u₂ _ h; exact e.injective h
    · intro u hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      rw [mem_neighborFinset] at hu ⊢
      rw [← e.map_rel_iff, e.apply_symm_apply]
      exact hu
    · intro u _; exact ih u

lemma walkCount_mono {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    ∀ r (v : V), walkCount G r v ≤ walkCount G (r + 1) v := by
  intro r
  induction r with
  | zero =>
    intro v
    simp only [walkCount, Finset.sum_const, smul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v
  | succ r ih =>
    intro v
    simp only [walkCount]
    exact Finset.sum_le_sum fun u _ => ih u

lemma spiderGraph_pos_degree (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    [DecidableRel (spiderGraph a b c).Adj] (v : Fin (a + b + c + 1)) :
    1 ≤ (spiderGraph a b c).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Nat.succ_le_iff, Finset.card_pos]
  by_cases h0 : v.1 = 0
  · refine ⟨⟨1, by omega⟩, ((spiderGraph a b c).mem_neighborFinset v _).mpr ?_⟩
    rw [spiderGraph_adj_iff]; left; left; dsimp; omega
  · by_cases h1 : v.1 = a + b + 1
    · refine ⟨⟨a, by omega⟩, ((spiderGraph a b c).mem_neighborFinset v _).mpr ?_⟩
      rw [spiderGraph_adj_iff]; right; right; dsimp; omega
    · refine ⟨⟨v.1 - 1, by omega⟩, ((spiderGraph a b c).mem_neighborFinset v _).mpr ?_⟩
      rw [spiderGraph_adj_iff]; left; right; dsimp; omega

lemma card_pathWalk_eq_walkCount {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    ∀ (k : ℕ) (w : W),
      Nat.card { g : pathGraph (k + 1) →g H // g ⟨0, by omega⟩ = w } = walkCount H k w := by
  intro k
  induction k with
  | zero =>
    intro w
    let e : { g : pathGraph 1 →g H // g ⟨0, by omega⟩ = w } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ =>
          ⟨{ toFun := fun _ => w
             map_rel' := fun {u v} huv => by
               have := (pathGraph 1).ne_of_adj huv
               exact absurd (Subsingleton.elim u v) this }, rfl⟩
        left_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext; ext x
          dsimp
          rw [Subsingleton.elim x ⟨0, by omega⟩, hg]
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
    rfl
  | succ k ih =>
    intro w
    have : Finite (pathGraph (k + 1) →g H) := finite_hom _ H
    let e1 : { g : pathGraph (k + 2) →g H // g ⟨0, by omega⟩ = w } ≃
        { p : H.neighborFinset w × (pathGraph (k + 1) →g H) // p.2 ⟨0, by omega⟩ = p.1.1 } :=
      { toFun := fun ⟨g, hg⟩ =>
          ⟨(⟨g ⟨1, by omega⟩, (H.mem_neighborFinset w _).mpr
              (hg ▸ g.map_rel (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
                (by rw [pathGraph_adj]; left; rfl))⟩,
            { toFun := fun i => g i.succ
              map_rel' := fun {u v} huv => g.map_rel (by
                simp only [pathGraph_adj, Fin.val_succ] at huv ⊢; omega) }),
           rfl⟩
        invFun := fun ⟨(u, g'), hg'⟩ =>
          ⟨{ toFun := fun i => if hi : i.1 = 0 then w else g' ⟨i.1 - 1, by have := i.2; omega⟩
             map_rel' := fun {x y} hxy => by
               rw [pathGraph_adj] at hxy
               by_cases hx0 : x.1 = 0
               · have hy1 : y.1 = 1 := by omega
                 have hy0 : y.1 ≠ 0 := by omega
                 rw [dif_pos hx0, dif_neg hy0]
                 have hy_eq : (⟨y.1 - 1, by have := y.2; omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
                   Fin.ext (by dsimp; omega)
                 rw [hy_eq, hg']
                 exact (H.mem_neighborFinset w u.1).mp u.2
               · by_cases hy0 : y.1 = 0
                 · have hx1 : x.1 = 1 := by omega
                   rw [dif_neg hx0, dif_pos hy0]
                   have hx_eq : (⟨x.1 - 1, by have := x.2; omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
                     Fin.ext (by dsimp; omega)
                   rw [hx_eq, hg']
                   exact adj_symm ((H.mem_neighborFinset w u.1).mp u.2)
                 · rw [dif_neg hx0, dif_neg hy0]
                   exact g'.map_rel (by rw [pathGraph_adj]; dsimp; omega) },
           by simp⟩
        left_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext; ext i
          change (if hi : i.1 = 0 then w else g (⟨i.1 - 1, _⟩ : Fin (k + 1)).succ) = g i
          by_cases hi : i.1 = 0
          · rw [dif_pos hi, ← hg]; congr 1; exact Fin.ext hi.symm
          · rw [dif_neg hi]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
        right_inv := fun ⟨(⟨u_val, hu_mem⟩, g'), hg'⟩ => by
          apply Subtype.ext
          apply Prod.ext
          · apply Subtype.ext
            dsimp
            exact hg'
          · ext i
            dsimp
            congr 1 }
    let e2 : { p : H.neighborFinset w × (pathGraph (k + 1) →g H) // p.2 ⟨0, by omega⟩ = p.1.1 } ≃
        Σ u : H.neighborFinset w, { g' : pathGraph (k + 1) →g H // g' ⟨0, by omega⟩ = u.1 } :=
      { toFun := fun ⟨(u, g'), h⟩ => ⟨u, ⟨g', h⟩⟩
        invFun := fun ⟨u, ⟨g', h⟩⟩ => ⟨(u, g'), h⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Nat.card_congr (e1.trans e2), Nat.card_sigma]
    simp only [walkCount]
    rw [← Finset.sum_attach (H.neighborFinset w)]
    exact Finset.sum_congr rfl fun u _ => ih u.1

lemma card_hom_spiderGraph {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Nat.card (spiderGraph a b c →g H) =
      ∑ w : W, walkCount H a w * walkCount H b w * walkCount H c w := by
  have : Finite (pathGraph (a + 1) →g H) := finite_hom _ H
  have : Finite (pathGraph (b + 1) →g H) := finite_hom _ H
  have : Finite (pathGraph (c + 1) →g H) := finite_hom _ H
  let P (k : ℕ) (w : W) := { g : pathGraph (k + 1) →g H // g ⟨0, by omega⟩ = w }
  let e1 : (spiderGraph a b c →g H) ≃
      { q : (pathGraph (a + 1) →g H) × (pathGraph (b + 1) →g H) × (pathGraph (c + 1) →g H) //
        q.1 ⟨0, by omega⟩ = q.2.1 ⟨0, by omega⟩ ∧ q.1 ⟨0, by omega⟩ = q.2.2 ⟨0, by omega⟩ } :=
    { toFun := fun f =>
        ⟨({ toFun := fun i => f ⟨a - i.1, by have := i.2; omega⟩
            map_rel' := fun {i j} hij => by
              rw [pathGraph_adj] at hij
              exact f.map_rel (by
                rw [spiderGraph_adj_iff]; left; have := i.2; have := j.2; dsimp; omega) },
          { toFun := fun i => f ⟨a + i.1, by have := i.2; omega⟩
            map_rel' := fun {i j} hij => by
              rw [pathGraph_adj] at hij
              exact f.map_rel (by
                rw [spiderGraph_adj_iff]; left; have := i.2; have := j.2; dsimp; omega) },
          { toFun := fun i => if hi : i.1 = 0 then f ⟨a, by omega⟩
                              else f ⟨a + b + i.1, by have := i.2; omega⟩
            map_rel' := fun {i j} hij => by
              rw [pathGraph_adj] at hij
              have hi2 := i.2; have hj2 := j.2
              by_cases hi0 : i.1 = 0
              · have hj1 : j.1 = 1 := by omega
                rw [dif_pos hi0, dif_neg (by omega)]
                exact f.map_rel (by rw [spiderGraph_adj_iff]; right; left; dsimp; omega)
              · by_cases hj0 : j.1 = 0
                · have hi1 : i.1 = 1 := by omega
                  rw [dif_neg hi0, dif_pos hj0]
                  exact f.map_rel (by rw [spiderGraph_adj_iff]; right; right; dsimp; omega)
                · rw [dif_neg hi0, dif_neg hj0]
                  exact f.map_rel (by rw [spiderGraph_adj_iff]; left; dsimp; omega) }),
         ⟨by dsimp, by dsimp⟩⟩
      invFun := fun ⟨(g₁, g₂, g₃), h12, h13⟩ =>
        { toFun := fun x =>
            if h1 : x.1 < a then g₁ ⟨a - x.1, by omega⟩
            else if h2 : x.1 ≤ a + b then g₂ ⟨x.1 - a, by omega⟩
            else g₃ ⟨x.1 - (a + b), by have := x.2; omega⟩
          map_rel' := fun {x y} hxy => by
            rw [spiderGraph_adj_iff] at hxy
            have hx2 := x.2; have hy2 := y.2
            rcases hxy with (⟨h1, hne⟩ | ⟨h1, hne⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · -- x + 1 = y and x ≠ a + b
              by_cases hxa : x.1 < a
              · by_cases hya : y.1 < a
                · rw [dif_pos hxa, dif_pos hya]
                  exact g₁.map_rel (by rw [pathGraph_adj]; dsimp; omega)
                · have hya_eq : y.1 = a := by omega
                  rw [dif_pos hxa, dif_neg hya, dif_pos (by omega)]
                  have hy0 : (⟨y.1 - a, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hy0, ← h12]
                  exact g₁.map_rel (by rw [pathGraph_adj]; dsimp; omega)
              · by_cases hxb : x.1 ≤ a + b
                · have hyb : y.1 ≤ a + b := by omega
                  rw [dif_neg hxa, dif_pos hxb, dif_neg (by omega), dif_pos hyb]
                  exact g₂.map_rel (by rw [pathGraph_adj]; dsimp; omega)
                · rw [dif_neg hxa, dif_neg hxb, dif_neg (by omega), dif_neg (by omega)]
                  exact g₃.map_rel (by rw [pathGraph_adj]; dsimp; omega)
            · -- y + 1 = x and y ≠ a + b
              by_cases hya : y.1 < a
              · by_cases hxa : x.1 < a
                · rw [dif_pos hxa, dif_pos hya]
                  exact g₁.map_rel (by rw [pathGraph_adj]; dsimp; omega)
                · have hxa_eq : x.1 = a := by omega
                  rw [dif_neg hxa, dif_pos (by omega), dif_pos hya]
                  have hx0 : (⟨x.1 - a, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hx0, ← h12]
                  exact g₁.map_rel (by rw [pathGraph_adj]; dsimp; omega)
              · by_cases hyb : y.1 ≤ a + b
                · have hxb : x.1 ≤ a + b := by omega
                  rw [dif_neg (by omega), dif_pos hxb, dif_neg hya, dif_pos hyb]
                  exact g₂.map_rel (by rw [pathGraph_adj]; dsimp; omega)
                · rw [dif_neg (by omega), dif_neg (by omega), dif_neg hya, dif_neg hyb]
                  exact g₃.map_rel (by rw [pathGraph_adj]; dsimp; omega)
            · -- x = a and y = a + b + 1
              rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
              have hx0 : (⟨x.1 - a, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hx0, ← h12, h13]
              exact g₃.map_rel (by rw [pathGraph_adj]; dsimp; omega)
            · -- y = a and x = a + b + 1
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
              have hy0 : (⟨y.1 - a, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hy0, ← h12, h13]
              exact g₃.map_rel (by rw [pathGraph_adj]; dsimp; omega) }
      left_inv := fun f => by
        ext x
        change (if h1 : x.1 < a then f ⟨a - (a - x.1), _⟩
                else if h2 : x.1 ≤ a + b then f ⟨a + (x.1 - a), _⟩
                else if h3 : x.1 - (a + b) = 0 then f ⟨a, _⟩
                else f ⟨a + b + (x.1 - (a + b)), _⟩) = f x
        by_cases h1 : x.1 < a
        · rw [dif_pos h1]; congr 1; apply Fin.ext; dsimp; omega
        · by_cases h2 : x.1 ≤ a + b
          · rw [dif_neg h1, dif_pos h2]; congr 1; apply Fin.ext; dsimp; omega
          · rw [dif_neg h1, dif_neg h2, dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨(g₁, g₂, g₃), h12, h13⟩ => by
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i
          have hi2 := i.2
          change (if h1 : a - i.1 < a then g₁ ⟨a - (a - i.1), _⟩
                  else if h2 : a - i.1 ≤ a + b then g₂ ⟨a - i.1 - a, _⟩
                  else g₃ ⟨a - i.1 - (a + b), _⟩) = g₁ i
          by_cases hi0 : i.1 = 0
          · rw [dif_neg (by omega), dif_pos (by omega)]
            have h0 : (⟨a - i.1 - a, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h0, ← h12]; congr 1; exact Fin.ext hi0.symm
          · rw [dif_pos (by omega)]; congr 1; apply Fin.ext; dsimp; omega
        · ext i
          have hi2 := i.2
          change (if h1 : a + i.1 < a then g₁ _ else if h2 : a + i.1 ≤ a + b then g₂ ⟨a + i.1 - a, _⟩ else _) = g₂ i
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; dsimp; omega
        · ext i
          have hi2 := i.2
          by_cases hi0 : i.1 = 0
          · change (if h0 : i.1 = 0 then
              (if h1 : a < a then _ else if h2 : a ≤ a + b then g₂ ⟨a - a, _⟩ else _) else _) = g₃ i
            rw [dif_pos hi0, dif_neg (by omega), dif_pos (by omega)]
            have h0 : (⟨a - a, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h0, ← h12, h13]; congr 1; exact Fin.ext hi0.symm
          · change (if h0 : i.1 = 0 then _ else
              (if h1 : a + b + i.1 < a then _ else if h2 : a + b + i.1 ≤ a + b then _
               else g₃ ⟨a + b + i.1 - (a + b), _⟩)) = g₃ i
            rw [dif_neg hi0, dif_neg (by omega), dif_neg (by omega)]
            congr 1; apply Fin.ext; dsimp; omega }
  let e2 : { q : (pathGraph (a + 1) →g H) × (pathGraph (b + 1) →g H) × (pathGraph (c + 1) →g H) //
        q.1 ⟨0, by omega⟩ = q.2.1 ⟨0, by omega⟩ ∧ q.1 ⟨0, by omega⟩ = q.2.2 ⟨0, by omega⟩ } ≃
      Σ w : W, (P a w × P b w) × P c w :=
    { toFun := fun ⟨(g₁, g₂, g₃), h12, h13⟩ =>
        ⟨g₁ ⟨0, by omega⟩, (⟨g₁, rfl⟩, ⟨g₂, h12.symm⟩), ⟨g₃, h13.symm⟩⟩
      invFun := fun ⟨_, (⟨g₁, h1⟩, ⟨g₂, h2⟩), ⟨g₃, h3⟩⟩ =>
        ⟨(g₁, g₂, g₃), h1.trans h2.symm, h1.trans h3.symm⟩
      left_inv := fun ⟨(_, _, _), _, _⟩ => rfl
      right_inv := fun ⟨_, (⟨_, h1⟩, ⟨_, _⟩), ⟨_, _⟩⟩ => by subst h1; rfl }
  rw [Nat.card_congr (e1.trans e2), Nat.card_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Nat.card_prod, Nat.card_prod, card_pathWalk_eq_walkCount, card_pathWalk_eq_walkCount,
    card_pathWalk_eq_walkCount]

def pathGraphRevCastIso (a b c : ℕ) :
    pathGraph (a + b + c + 1) ≃g pathGraph (c + b + a + 1) where
  toFun i := ⟨a + b + c - i.1, by have := i.2; omega⟩
  invFun i := ⟨c + b + a - i.1, by have := i.2; omega⟩
  left_inv i := Fin.ext (by have := i.2; dsimp; omega)
  right_inv i := Fin.ext (by have := i.2; dsimp; omega)
  map_rel_iff' := by
    intro x y
    have hx := x.2; have hy := y.2
    simp only [pathGraph_adj]
    dsimp; omega

def spiderGraphSwapIso (a b c : ℕ) (hb : 1 ≤ b) :
    spiderGraph a b c ≃g spiderGraph c b a :=
  let toF (a b c : ℕ) (x : Fin (a + b + c + 1)) : Fin (c + b + a + 1) :=
    if h1 : x.1 < a then ⟨c + b + (a - x.1), by omega⟩
    else if h2 : x.1 ≤ a + b then ⟨c + (x.1 - a), by omega⟩
    else ⟨c + a + b - x.1, by have := x.2; omega⟩
  have hinv : ∀ (a b c : ℕ) (x : Fin (a + b + c + 1)), toF c b a (toF a b c x) = x := by
    intro a b c x
    have hx := x.2
    by_cases h1 : x.1 < a
    · have hto : toF a b c x = ⟨c + b + (a - x.1), by omega⟩ := dif_pos h1
      rw [hto]; dsimp [toF]
      rw [dif_neg (by omega), dif_neg (by omega)]
      exact Fin.ext (by dsimp; omega)
    · by_cases h2 : x.1 ≤ a + b
      · have hto : toF a b c x = ⟨c + (x.1 - a), by omega⟩ := by
          dsimp [toF]; rw [dif_neg h1, dif_pos h2]
        rw [hto]; dsimp [toF]
        rw [dif_neg (by omega), dif_pos (by omega)]
        exact Fin.ext (by dsimp; omega)
      · have hto : toF a b c x = ⟨c + a + b - x.1, by omega⟩ := by
          dsimp [toF]; rw [dif_neg h1, dif_neg h2]
        rw [hto]; dsimp [toF]
        rw [dif_pos (by omega)]
        exact Fin.ext (by dsimp; omega)
  have hmap : ∀ (a b c : ℕ), 1 ≤ b → ∀ (x y : Fin (a + b + c + 1)),
      (spiderGraph a b c).Adj x y → (spiderGraph c b a).Adj (toF a b c x) (toF a b c y) := by
    intro a b c hb x y hxy
    have hx := x.2; have hy := y.2
    rw [spiderGraph_adj_iff] at hxy ⊢
    dsimp [toF]
    split_ifs <;> rcases hxy with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;> dsimp <;> omega
  { toFun := toF a b c
    invFun := toF c b a
    left_inv := hinv a b c
    right_inv := hinv c b a
    map_rel_iff' := fun {x y} =>
      ⟨fun h => by
        have := hmap c b a hb (toF a b c x) (toF a b c y) h
        rwa [hinv a b c x, hinv a b c y] at this,
       hmap a b c hb x y⟩ }

-- Explicit step formulas for pathGraph and spiderGraph walkCount
lemma walkCount_path_zero (n : ℕ) (hn : 2 ≤ n) [DecidableRel (pathGraph n).Adj] (r : ℕ) :
    walkCount (pathGraph n) (r + 1) ⟨0, by omega⟩ = walkCount (pathGraph n) r ⟨1, by omega⟩ := by
  simp only [walkCount]
  rw [pathGraph_step_eq hn]
  simp [show 1 < n by omega]

lemma walkCount_path_mid (n : ℕ) [DecidableRel (pathGraph n).Adj] (r : ℕ)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < n) :
    walkCount (pathGraph n) (r + 1) ⟨k, by omega⟩ =
      walkCount (pathGraph n) r ⟨k - 1, by omega⟩ +
      walkCount (pathGraph n) r ⟨k + 1, hk1⟩ := by
  simp only [walkCount]
  rw [pathGraph_step_eq (by omega)]
  rw [dif_pos (by dsimp; omega), dif_pos (by dsimp; omega)]

lemma walkCount_spider_zero (a b c : ℕ) (ha : 1 ≤ a) [DecidableRel (spiderGraph a b c).Adj] (r : ℕ) :
    walkCount (spiderGraph a b c) (r + 1) ⟨0, by omega⟩ =
      walkCount (spiderGraph a b c) r ⟨1, by omega⟩ := by
  simp only [walkCount]
  have hN : (spiderGraph a b c).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext x
    simp only [mem_neighborFinset, spiderGraph_adj_iff, mem_singleton, Fin.ext_iff]
    dsimp; omega
  rw [hN, Finset.sum_singleton]

lemma walkCount_spider_mid (a b c : ℕ) [DecidableRel (spiderGraph a b c).Adj] (r : ℕ)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < a + b + c + 1)
    (hka : k ≠ a) (hkb : k ≠ a + b) (hkc : k ≠ a + b + 1) :
    walkCount (spiderGraph a b c) (r + 1) ⟨k, by omega⟩ =
      walkCount (spiderGraph a b c) r ⟨k - 1, by omega⟩ +
      walkCount (spiderGraph a b c) r ⟨k + 1, hk1⟩ := by
  simp only [walkCount]
  let u : Fin (a + b + c + 1) := ⟨k - 1, by omega⟩
  let v : Fin (a + b + c + 1) := ⟨k + 1, hk1⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hN : (spiderGraph a b c).neighborFinset ⟨k, by omega⟩ = {u, v} := by
    ext x
    simp only [mem_neighborFinset, spiderGraph_adj_iff, mem_insert, mem_singleton, Fin.ext_iff, u, v]
    dsimp; omega
  rw [hN, Finset.sum_pair huv]

lemma walkCount_spider_center (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    [DecidableRel (spiderGraph a b c).Adj] (r : ℕ) :
    walkCount (spiderGraph a b c) (r + 1) ⟨a, by omega⟩ =
      walkCount (spiderGraph a b c) r ⟨a - 1, by omega⟩ +
      walkCount (spiderGraph a b c) r ⟨a + 1, by omega⟩ +
      walkCount (spiderGraph a b c) r ⟨a + b + 1, by omega⟩ := by
  simp only [walkCount]
  let u1 : Fin (a + b + c + 1) := ⟨a - 1, by omega⟩
  let u2 : Fin (a + b + c + 1) := ⟨a + 1, by omega⟩
  let u3 : Fin (a + b + c + 1) := ⟨a + b + 1, by omega⟩
  have h12 : u1 ≠ u2 := by intro h; have := congrArg Fin.val h; dsimp [u1, u2] at this; omega
  have h13 : u1 ≠ u3 := by intro h; have := congrArg Fin.val h; dsimp [u1, u3] at this; omega
  have h23 : u2 ≠ u3 := by intro h; have := congrArg Fin.val h; dsimp [u2, u3] at this; omega
  have hN : (spiderGraph a b c).neighborFinset ⟨a, by omega⟩ = {u1, u2, u3} := by
    ext x
    simp only [mem_neighborFinset, spiderGraph_adj_iff, mem_insert, mem_singleton, Fin.ext_iff,
      true_and]
    change (a + 1 = x.1 ∧ a ≠ a + b ∨ x.1 + 1 = a ∧ x.1 ≠ a + b) ∨
        x.1 = a + b + 1 ∨ x.1 = a ∧ a = a + b + 1 ↔
      x.1 = a - 1 ∨ x.1 = a + 1 ∨ x.1 = a + b + 1
    omega
  rw [hN, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  ring

lemma walkCount_spider_tip (a b c : ℕ) (hb : 1 ≤ b) [DecidableRel (spiderGraph a b c).Adj] (r : ℕ) :
    walkCount (spiderGraph a b c) (r + 1) ⟨a + b, by omega⟩ =
      walkCount (spiderGraph a b c) r ⟨a + b - 1, by omega⟩ := by
  simp only [walkCount]
  have hN : (spiderGraph a b c).neighborFinset ⟨a + b, by omega⟩ = {⟨a + b - 1, by omega⟩} := by
    ext x
    simp only [mem_neighborFinset, spiderGraph_adj_iff, mem_singleton, Fin.ext_iff]
    dsimp; omega
  rw [hN, Finset.sum_singleton]

lemma walkCount_spider_c1_ge (a b c : ℕ) (hc : 1 ≤ c) [DecidableRel (spiderGraph a b c).Adj] (r : ℕ) :
    walkCount (spiderGraph a b c) r ⟨a, by omega⟩ ≤
      walkCount (spiderGraph a b c) (r + 1) ⟨a + b + 1, by omega⟩ := by
  simp only [walkCount]
  refine Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_
  rw [mem_neighborFinset, spiderGraph_adj_iff]
  right; right; exact ⟨rfl, rfl⟩

lemma walkCount_domination_strong :
    ∀ (r : ℕ), ∀ (s : ℕ), s ≤ r →
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ c →
        letI := Classical.decRel (pathGraph (a + b + c + 1)).Adj
        letI := Classical.decRel (spiderGraph a b c).Adj
        (∀ m (hm : m < a),
          walkCount (pathGraph (a + b + c + 1)) s ⟨m, by omega⟩ ≤
          walkCount (spiderGraph a b c) s ⟨m, by omega⟩) ∧
        (∀ i j (hij : i + j ≤ b),
          walkCount (pathGraph (a + b + c + 1)) s ⟨a + i, by omega⟩ +
          walkCount (pathGraph (a + b + c + 1)) s ⟨a + j, by omega⟩ ≤
          walkCount (spiderGraph a b c) s ⟨a + i, by omega⟩ +
          walkCount (spiderGraph a b c) s ⟨a + j, by omega⟩) := by
  classical
  intro r
  induction r with
  | zero =>
    intro s hs a b c _ _ _
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨fun _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  | succ r ih =>
    intro s hs a b c ha hb hc
    by_cases hsr : s ≤ r
    · exact ih s hsr a b c ha hb hc
    have hs_eq : s = r + 1 := by omega
    subst hs_eq
    -- Extract symmetry corollaries from IH at any t ≤ r
    have ihA : ∀ t ≤ r, ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ c →
        ∀ m (hm : m < a),
          walkCount (pathGraph (a + b + c + 1)) t ⟨m, by omega⟩ ≤
          walkCount (spiderGraph a b c) t ⟨m, by omega⟩ :=
      fun t ht a b c ha hb hc => (ih t ht a b c ha hb hc).1
    have ihB : ∀ t ≤ r, ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ c →
        ∀ i j (hij : i + j ≤ b),
          walkCount (pathGraph (a + b + c + 1)) t ⟨a + i, by omega⟩ +
          walkCount (pathGraph (a + b + c + 1)) t ⟨a + j, by omega⟩ ≤
          walkCount (spiderGraph a b c) t ⟨a + i, by omega⟩ +
          walkCount (spiderGraph a b c) t ⟨a + j, by omega⟩ :=
      fun t ht a b c ha hb hc => (ih t ht a b c ha hb hc).2
    have ihC : ∀ t ≤ r, ∀ m (hm : m < c),
        walkCount (pathGraph (a + b + c + 1)) t ⟨a + b + 1 + m, by omega⟩ ≤
        walkCount (spiderGraph a b c) t ⟨a + b + 1 + m, by omega⟩ := by
      intro t ht m hm
      have hswap := ihA t ht c b a hc hb ha (c - 1 - m) (by omega)
      have hP : walkCount (pathGraph (a + b + c + 1)) t ⟨a + b + 1 + m, by omega⟩ =
          walkCount (pathGraph (c + b + a + 1)) t ⟨c - 1 - m, by omega⟩ := by
        have := walkCount_congr (pathGraphRevCastIso a b c) t ⟨a + b + 1 + m, by omega⟩
        convert this using 2
        apply Fin.ext; dsimp [pathGraphRevCastIso]; omega
      have hY : walkCount (spiderGraph a b c) t ⟨a + b + 1 + m, by omega⟩ =
          walkCount (spiderGraph c b a) t ⟨c - 1 - m, by omega⟩ := by
        have := walkCount_congr (spiderGraphSwapIso a b c hb) t ⟨a + b + 1 + m, by omega⟩
        convert this using 2
        apply Fin.ext
        dsimp [spiderGraphSwapIso]
        rw [dif_neg (by omega), dif_neg (by omega)]
        dsimp; omega
      rw [hP, hY]; exact hswap
    have ha0_fin : (⟨a + 0, by omega⟩ : Fin (a + b + c + 1)) = ⟨a, by omega⟩ :=
      Fin.ext (Nat.add_zero a)
    have ihA0 : ∀ t ≤ r,
        walkCount (pathGraph (a + b + c + 1)) t ⟨a, by omega⟩ ≤
        walkCount (spiderGraph a b c) t ⟨a, by omega⟩ := by
      intro t ht
      have := ihB t ht a b c ha hb hc 0 0 (by omega)
      rw [ha0_fin] at this
      omega
    -- Part 1: ∀ m < a, wP (r + 1) m ≤ wY (r + 1) m
    have hpart1 : ∀ m (hm : m < a),
        walkCount (pathGraph (a + b + c + 1)) (r + 1) ⟨m, by omega⟩ ≤
        walkCount (spiderGraph a b c) (r + 1) ⟨m, by omega⟩ := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0
        rw [walkCount_path_zero _ (by omega), walkCount_spider_zero a b c ha]
        by_cases h1a : 1 < a
        · exact ihA r le_rfl a b c ha hb hc 1 h1a
        · have ha1 : a = 1 := by omega
          have := ihA0 r le_rfl
          convert this using 2 <;> (apply Fin.ext; dsimp; omega)
      · rw [walkCount_path_mid _ r (by omega) (by omega),
            walkCount_spider_mid a b c r (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hlo := ihA r le_rfl a b c ha hb hc (m - 1) (by omega)
        have hhi : walkCount (pathGraph (a + b + c + 1)) r ⟨m + 1, by omega⟩ ≤
            walkCount (spiderGraph a b c) r ⟨m + 1, by omega⟩ := by
          by_cases hlt : m + 1 < a
          · exact ihA r le_rfl a b c ha hb hc (m + 1) hlt
          · have heq : m + 1 = a := by omega
            have := ihA0 r le_rfl
            convert this using 2 <;> (apply Fin.ext; dsimp; omega)
        omega
    refine ⟨hpart1, ?_⟩
    -- Part 2: ∀ i j, i + j ≤ b → wP (r+1) (a+i) + wP (r+1) (a+j) ≤ wY (r+1) (a+i) + wY (r+1) (a+j)
    -- Reduce to i ≤ j by symmetry of +
    have hpart2_le : ∀ i j (hij_le : i ≤ j) (hij : i + j ≤ b),
        walkCount (pathGraph (a + b + c + 1)) (r + 1) ⟨a + i, by omega⟩ +
        walkCount (pathGraph (a + b + c + 1)) (r + 1) ⟨a + j, by omega⟩ ≤
        walkCount (spiderGraph a b c) (r + 1) ⟨a + i, by omega⟩ +
        walkCount (spiderGraph a b c) (r + 1) ⟨a + j, by omega⟩ := by
      intro i j hij_le hij
      -- First handle r = 0 directly (degrees!)
      cases r with
      | zero =>
        by_cases hi0 : i = 0
        · subst hi0
          rw [ha0_fin]
          rw [walkCount_path_mid _ 0 (by omega) (by omega),
              walkCount_spider_center a b c ha hb hc 0]
          by_cases hjb : j = b
          · subst j
            rw [walkCount_path_mid _ 0 (by omega) (by omega),
                walkCount_spider_tip a b c hb 0]
            simp [walkCount]
          · by_cases hj0 : j = 0
            · subst hj0
              rw [ha0_fin, walkCount_path_mid _ 0 (by omega) (by omega),
                  walkCount_spider_center a b c ha hb hc 0]
              simp [walkCount]
            · rw [walkCount_path_mid _ 0 (by omega) (by omega),
                  walkCount_spider_mid a b c 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
              simp [walkCount]
        · rw [walkCount_path_mid _ 0 (by omega) (by omega),
              walkCount_path_mid _ 0 (by omega) (by omega),
              walkCount_spider_mid a b c 0 (by omega) (by omega) (by omega) (by omega) (by omega),
              walkCount_spider_mid a b c 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
          simp [walkCount]
      | succ r' =>
        -- Step is r' + 2; both r' and r' + 1 are ≤ r' + 1!
        by_cases hi0 : 1 ≤ i
        · -- Subcase A: 1 ≤ i ≤ j, i + j ≤ b (so j ≤ b - 1)
          rw [walkCount_path_mid _ (r' + 1) (by omega) (by omega),
              walkCount_path_mid _ (r' + 1) (by omega) (by omega),
              walkCount_spider_mid a b c (r' + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
              walkCount_spider_mid a b c (r' + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
          have h1 := ihB (r' + 1) le_rfl a b c ha hb hc (i - 1) (j + 1) (by omega)
          have h2 := ihB (r' + 1) le_rfl a b c ha hb hc (i + 1) (j - 1) (by omega)
          have heq_im : (⟨a + i - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (i - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq_ip : (⟨a + i + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (i + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq_jm : (⟨a + j - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (j - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq_jp : (⟨a + j + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (j + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq_im, heq_ip, heq_jm, heq_jp]
          omega
        · -- i = 0
          have hi_eq : i = 0 := by omega
          subst hi_eq
          rw [ha0_fin]
          by_cases hj0 : j = 0
          · -- Subcase B: i = 0, j = 0
            subst hj0
            rw [ha0_fin]
            suffices hsingle :
                walkCount (pathGraph (a + b + c + 1)) (r' + 1 + 1) ⟨a, by omega⟩ ≤
                walkCount (spiderGraph a b c) (r' + 1 + 1) ⟨a, by omega⟩ by omega
            rw [walkCount_path_mid _ (r' + 1) (by omega) (by omega),
                walkCount_spider_center a b c ha hb hc (r' + 1)]
            have ham1 := ihA (r' + 1) le_rfl a b c ha hb hc (a - 1) (by omega)
            by_cases hb2 : 2 ≤ b
            · have h11 := ihB (r' + 1) le_rfl a b c ha hb hc 1 1 (by omega)
              omega
            · have hb1 : b = 1 := by omega
              subst hb1
              rw [walkCount_path_mid _ r' (k := a + 1) (by omega) (by omega),
                  walkCount_spider_tip a 1 c le_rfl r']
              have ha0 := ihA0 r' (by omega)
              have hc0 := ihC r' (by omega) 0 (by omega)
              have hmono := walkCount_mono (spiderGraph a 1 c)
                (spiderGraph_pos_degree a 1 c ha le_rfl hc) r' ⟨a + 1 + 1, by omega⟩
              have h1 : (⟨a + 1 - 1, by omega⟩ : Fin (a + 1 + c + 1)) = ⟨a, by omega⟩ :=
                Fin.ext rfl
              have h2 : (⟨a + 1 + 1, by omega⟩ : Fin (a + 1 + c + 1)) = ⟨a + 1 + 1 + 0, by omega⟩ :=
                Fin.ext rfl
              rw [h1]
              rw [h2] at hmono ⊢
              omega
          · by_cases hjb : j = b
            · -- Subcase C: i = 0, j = b (ALL b ≥ 1!)
              subst j
              rw [walkCount_path_mid _ (r' + 1) (by omega) (by omega),
                  walkCount_path_mid _ (r' + 1) (by omega) (by omega),
                  walkCount_spider_center a b c ha hb hc (r' + 1),
                  walkCount_spider_tip a b c hb (r' + 1)]
              have ham1 := ihA (r' + 1) le_rfl a b c ha hb hc (a - 1) (by omega)
              have hc0 := ihC (r' + 1) le_rfl 0 (by omega)
              have h1bm1 := ihB (r' + 1) le_rfl a b c ha hb hc 1 (b - 1) (by omega)
              have h1 : (⟨a + b - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (b - 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have h2 : (⟨a + b + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + b + 1 + 0, by omega⟩ :=
                Fin.ext rfl
              rw [h1, h2]
              omega
            · by_cases hj1 : j = 1
              · -- Subcase D: i = 0, j = 1, b ≥ 2
                subst hj1
                rw [walkCount_path_mid _ (r' + 1) (by omega) (by omega),
                    walkCount_path_mid _ (r' + 1) (by omega) (by omega),
                    walkCount_spider_center a b c ha hb hc (r' + 1),
                    walkCount_spider_mid a b c (r' + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
                have ham1 := ihA (r' + 1) le_rfl a b c ha hb hc (a - 1) (by omega)
                have h11 := ihB (r' + 1) le_rfl a b c ha hb hc 1 1 (by omega)
                have h02 := ihB (r' + 1) le_rfl a b c ha hb hc 0 2 (by omega)
                have h1 : (⟨a + 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + 0, by omega⟩ :=
                  Fin.ext rfl
                have h2 : (⟨a + 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + 2, by omega⟩ :=
                  Fin.ext rfl
                rw [h1, h2]
                omega
              · -- Now 2 ≤ j ≤ b - 1 (so b ≥ 3)
                -- First expand wP (r' + 1 + 1) a and wY (r' + 1 + 1) a to time r' (keeping wY (r'+1) (a+b+1))
                have hPa2 : walkCount (pathGraph (a + b + c + 1)) (r' + 1 + 1) ⟨a, by omega⟩ =
                    (if ha2 : 2 ≤ a then walkCount (pathGraph (a + b + c + 1)) r' ⟨a - 2, by omega⟩ else 0) +
                    2 * walkCount (pathGraph (a + b + c + 1)) r' ⟨a, by omega⟩ +
                    walkCount (pathGraph (a + b + c + 1)) r' ⟨a + 2, by omega⟩ := by
                  rw [walkCount_path_mid _ (r' + 1) (by omega) (by omega),
                      walkCount_path_mid _ r' (k := a + 1) (by omega) (by omega)]
                  have h1 : (⟨a + 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a, by omega⟩ :=
                    Fin.ext rfl
                  have h2 : (⟨a + 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + 2, by omega⟩ :=
                    Fin.ext rfl
                  rw [h1, h2]
                  by_cases ha2 : 2 ≤ a
                  · rw [dif_pos ha2, walkCount_path_mid _ r' (by omega) (by omega)]
                    have h3 : (⟨a - 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a - 2, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h4 : (⟨a - 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h3, h4]; ring
                  · have ha1 : a = 1 := by omega
                    rw [dif_neg ha2]
                    have h0 : (⟨a - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨0, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h1' : (⟨1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h0, walkCount_path_zero _ (by omega), h1']; ring
                have hYa2 : walkCount (spiderGraph a b c) (r' + 1 + 1) ⟨a, by omega⟩ =
                    (if ha2 : 2 ≤ a then walkCount (spiderGraph a b c) r' ⟨a - 2, by omega⟩ else 0) +
                    2 * walkCount (spiderGraph a b c) r' ⟨a, by omega⟩ +
                    walkCount (spiderGraph a b c) r' ⟨a + 2, by omega⟩ +
                    walkCount (spiderGraph a b c) (r' + 1) ⟨a + b + 1, by omega⟩ := by
                  rw [walkCount_spider_center a b c ha hb hc (r' + 1),
                      walkCount_spider_mid a b c r' (k := a + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
                  have h1 : (⟨a + 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a, by omega⟩ :=
                    Fin.ext rfl
                  have h2 : (⟨a + 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + 2, by omega⟩ :=
                    Fin.ext rfl
                  rw [h1, h2]
                  by_cases ha2 : 2 ≤ a
                  · rw [dif_pos ha2, walkCount_spider_mid a b c r' (by omega) (by omega) (by omega) (by omega) (by omega)]
                    have h3 : (⟨a - 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a - 2, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h4 : (⟨a - 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h3, h4]; ring
                  · have ha1 : a = 1 := by omega
                    rw [dif_neg ha2]
                    have h0 : (⟨a - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨0, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h1' : (⟨1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h0, walkCount_spider_zero a b c ha, h1']; ring
                have ham2 : (if ha2 : 2 ≤ a then walkCount (pathGraph (a + b + c + 1)) r' ⟨a - 2, by omega⟩ else 0) ≤
                    (if ha2 : 2 ≤ a then walkCount (spiderGraph a b c) r' ⟨a - 2, by omega⟩ else 0) := by
                  by_cases ha2 : 2 ≤ a
                  · rw [dif_pos ha2, dif_pos ha2]; exact ihA r' (by omega) a b c ha hb hc (a - 2) (by omega)
                  · rw [dif_neg ha2, dif_neg ha2]
                by_cases hjbm2 : j ≤ b - 2
                · -- Subcase E: i = 0, 2 ≤ j ≤ b - 2
                  have hPj2 : walkCount (pathGraph (a + b + c + 1)) (r' + 1 + 1) ⟨a + j, by omega⟩ =
                      walkCount (pathGraph (a + b + c + 1)) r' ⟨a + (j - 2), by omega⟩ +
                      2 * walkCount (pathGraph (a + b + c + 1)) r' ⟨a + j, by omega⟩ +
                      walkCount (pathGraph (a + b + c + 1)) r' ⟨a + (j + 2), by omega⟩ := by
                    rw [walkCount_path_mid _ (r' + 1) (by omega) (by omega),
                        walkCount_path_mid _ r' (by omega) (by omega),
                        walkCount_path_mid _ r' (by omega) (by omega)]
                    have h1 : (⟨a + j - 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (j - 2), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h2 : (⟨a + j - 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + j, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h3 : (⟨a + j + 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + j, by omega⟩ :=
                      Fin.ext rfl
                    have h4 : (⟨a + j + 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (j + 2), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h1, h2, h3, h4]; ring
                  have hYj2 : walkCount (spiderGraph a b c) (r' + 1 + 1) ⟨a + j, by omega⟩ =
                      walkCount (spiderGraph a b c) r' ⟨a + (j - 2), by omega⟩ +
                      2 * walkCount (spiderGraph a b c) r' ⟨a + j, by omega⟩ +
                      walkCount (spiderGraph a b c) r' ⟨a + (j + 2), by omega⟩ := by
                    rw [walkCount_spider_mid a b c (r' + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
                        walkCount_spider_mid a b c r' (by omega) (by omega) (by omega) (by omega) (by omega),
                        walkCount_spider_mid a b c r' (by omega) (by omega) (by omega) (by omega) (by omega)]
                    have h1 : (⟨a + j - 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (j - 2), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h2 : (⟨a + j - 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + j, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h3 : (⟨a + j + 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + j, by omega⟩ :=
                      Fin.ext rfl
                    have h4 : (⟨a + j + 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (j + 2), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h1, h2, h3, h4]; ring
                  have hc1_ge := walkCount_spider_c1_ge a b c hc r'
                  have h2jm2 := ihB r' (by omega) a b c ha hb hc 2 (j - 2) (by omega)
                  have h0j := ihB r' (by omega) a b c ha hb hc 0 j (by omega)
                  have h0jp2 := ihB r' (by omega) a b c ha hb hc 0 (j + 2) (by omega)
                  rw [ha0_fin] at h0j h0jp2
                  rw [hPa2, hPj2, hYa2, hYj2]
                  omega
                · -- Subcase F: i = 0, j = b - 1, b ≥ 3
                  have hj_eq : j = b - 1 := by omega
                  subst hj_eq
                  have hPj2 : walkCount (pathGraph (a + b + c + 1)) (r' + 1 + 1) ⟨a + (b - 1), by omega⟩ =
                      walkCount (pathGraph (a + b + c + 1)) r' ⟨a + (b - 3), by omega⟩ +
                      2 * walkCount (pathGraph (a + b + c + 1)) r' ⟨a + (b - 1), by omega⟩ +
                      walkCount (pathGraph (a + b + c + 1)) r' ⟨a + b + 1 + 0, by omega⟩ := by
                    rw [walkCount_path_mid _ (r' + 1) (by omega) (by omega),
                        walkCount_path_mid _ r' (by omega) (by omega),
                        walkCount_path_mid _ r' (by omega) (by omega)]
                    have h1 : (⟨a + (b - 1) - 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (b - 3), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h2 : (⟨a + (b - 1) - 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (b - 1), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h3 : (⟨a + (b - 1) + 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (b - 1), by omega⟩ :=
                      Fin.ext rfl
                    have h4 : (⟨a + (b - 1) + 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + b + 1 + 0, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h1, h2, h3, h4]; ring
                  have hYj2 : walkCount (spiderGraph a b c) (r' + 1 + 1) ⟨a + (b - 1), by omega⟩ =
                      walkCount (spiderGraph a b c) r' ⟨a + (b - 3), by omega⟩ +
                      2 * walkCount (spiderGraph a b c) r' ⟨a + (b - 1), by omega⟩ := by
                    rw [walkCount_spider_mid a b c (r' + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
                        walkCount_spider_mid a b c r' (by omega) (by omega) (by omega) (by omega) (by omega)]
                    have htip_eq : (⟨a + (b - 1) + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + b, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [htip_eq, walkCount_spider_tip a b c hb r']
                    have h1 : (⟨a + (b - 1) - 1 - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (b - 3), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h2 : (⟨a + (b - 1) - 1 + 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (b - 1), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h3 : (⟨a + b - 1, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + (b - 1), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h1, h2, h3]; ring
                  have h2bm3 := ihB r' (by omega) a b c ha hb hc 2 (b - 3) (by omega)
                  have h0bm1 := ihB r' (by omega) a b c ha hb hc 0 (b - 1) (by omega)
                  rw [ha0_fin] at h0bm1
                  have hc0 := ihC r' (by omega) 0 (by omega)
                  have hmono := walkCount_mono (spiderGraph a b c)
                    (spiderGraph_pos_degree a b c ha hb hc) r' ⟨a + b + 1, by omega⟩
                  have h0 : (⟨a + b + 1 + 0, by omega⟩ : Fin (a + b + c + 1)) = ⟨a + b + 1, by omega⟩ :=
                    Fin.ext rfl
                  rw [h0] at hc0 hPj2
                  rw [hPa2, hPj2, hYa2, hYj2]
                  omega
    intro i j hij
    by_cases hle : i ≤ j
    · exact hpart2_le i j hle hij
    · have := hpart2_le j i (by omega) (by omega)
      omega

lemma funny_nat {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ}
    (h1 : c₁ ≤ a₁) (h2 : d₁ ≤ a₁) (h3 : c₁ + d₁ ≤ a₁ + b₁)
    (h4 : c₂ ≤ a₂) (h5 : d₂ ≤ a₂) (h6 : c₂ + d₂ ≤ a₂ + b₂) :
    c₁ * c₂ ≤ a₁ * a₂ ∧ d₁ * d₂ ≤ a₁ * a₂ ∧ c₁ * c₂ + d₁ * d₂ ≤ a₁ * a₂ + b₁ * b₂ := by
  refine ⟨Nat.mul_le_mul h1 h4, Nat.mul_le_mul h2 h5, ?_⟩
  by_cases hA : c₁ + d₁ ≤ a₁
  · nlinarith
  · by_cases hB : c₂ + d₂ ≤ a₂
    · nlinarith
    · zify at h1 h2 h3 h4 h5 h6 hA hB ⊢
      have hm : ((c₁ : ℤ) + d₁ - a₁) * ((c₂ : ℤ) + d₂ - a₂) ≤ (b₁ : ℤ) * b₂ :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have hp1 : 0 ≤ ((a₁ : ℤ) - c₁) * ((a₂ : ℤ) - d₂) := mul_nonneg (by linarith) (by linarith)
      have hp2 : 0 ≤ ((a₁ : ℤ) - d₁) * ((a₂ : ℤ) - c₂) := mul_nonneg (by linarith) (by linarith)
      linarith

lemma spiderGraph_hom_le_endo (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Nat.card (spiderGraph a b c →g pathGraph (a + b + c + 1)) ≤
      Nat.card (spiderGraph a b c →g spiderGraph a b c) := by
  classical
  rw [card_hom_spiderGraph (pathGraph (a + b + c + 1)) a b c ha hb hc,
      card_hom_spiderGraph (spiderGraph a b c) a b c ha hb hc]
  let wP (r : ℕ) (v : Fin (a + b + c + 1)) := walkCount (pathGraph (a + b + c + 1)) r v
  let wY (r : ℕ) (v : Fin (a + b + c + 1)) := walkCount (spiderGraph a b c) r v
  have hdomA : ∀ r m (hm : m < a), wP r ⟨m, by omega⟩ ≤ wY r ⟨m, by omega⟩ :=
    fun r => (walkCount_domination_strong r r le_rfl a b c ha hb hc).1
  have hdomB : ∀ r i j (hij : i + j ≤ b),
      wP r ⟨a + i, by omega⟩ + wP r ⟨a + j, by omega⟩ ≤
      wY r ⟨a + i, by omega⟩ + wY r ⟨a + j, by omega⟩ :=
    fun r => (walkCount_domination_strong r r le_rfl a b c ha hb hc).2
  have hdomC : ∀ r m (hm : m < c), wP r ⟨a + b + 1 + m, by omega⟩ ≤ wY r ⟨a + b + 1 + m, by omega⟩ := by
    intro r m hm
    have hswap := (walkCount_domination_strong r r le_rfl c b a hc hb ha).1 (c - 1 - m) (by omega)
    have hP : wP r ⟨a + b + 1 + m, by omega⟩ =
        walkCount (pathGraph (c + b + a + 1)) r ⟨c - 1 - m, by omega⟩ := by
      have := walkCount_congr (pathGraphRevCastIso a b c) r ⟨a + b + 1 + m, by omega⟩
      convert this using 2; apply Fin.ext; dsimp [pathGraphRevCastIso]; omega
    have hY : wY r ⟨a + b + 1 + m, by omega⟩ =
        walkCount (spiderGraph c b a) r ⟨c - 1 - m, by omega⟩ := by
      have := walkCount_congr (spiderGraphSwapIso a b c hb) r ⟨a + b + 1 + m, by omega⟩
      convert this using 2; apply Fin.ext; dsimp [spiderGraphSwapIso]
      rw [dif_neg (by omega), dif_neg (by omega)]; dsimp; omega
    rw [hP, hY]; exact hswap
  have hdomRev : ∀ r i (hi : 2 * i ≤ b),
      wP r ⟨a + b - i, by omega⟩ ≤ wY r ⟨a + i, by omega⟩ := by
    intro r i hi
    have hswap := (walkCount_domination_strong r r le_rfl c b a hc hb ha).2 i i (by omega)
    have hP : wP r ⟨a + b - i, by omega⟩ =
        walkCount (pathGraph (c + b + a + 1)) r ⟨c + i, by omega⟩ := by
      have := walkCount_congr (pathGraphRevCastIso a b c) r ⟨a + b - i, by omega⟩
      convert this using 2; apply Fin.ext; dsimp [pathGraphRevCastIso]; omega
    have hY : wY r ⟨a + i, by omega⟩ =
        walkCount (spiderGraph c b a) r ⟨c + i, by omega⟩ := by
      have := walkCount_congr (spiderGraphSwapIso a b c hb) r ⟨a + i, by omega⟩
      convert this using 2; apply Fin.ext; dsimp [spiderGraphSwapIso]
      rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
    rw [hP, hY]; omega
  -- Define the pairing involution σ on Fin (a + b + c + 1):
  -- fixes A (< a), C (> a + b), and midpoint a + b/2 (if even b); swaps a + i ↔ a + b - i on B
  let F (G : SimpleGraph (Fin (a + b + c + 1))) [DecidableRel G.Adj]
      (v : Fin (a + b + c + 1)) : ℕ :=
    walkCount G a v * walkCount G b v * walkCount G c v
  -- Partition Fin (a + b + c + 1) into:
  -- S_out := {v | v.1 < a ∨ a + b < v.1}
  -- S_mid := if Even b then {⟨a + b / 2, _⟩} else ∅
  -- S_low := {v | a ≤ v.1 ∧ 2 * (v.1 - a) < b}
  -- S_hi  := {v | a + b - (b - 1) / 2 ≤ v.1 ∧ v.1 ≤ a + b ∧ ...} (image of S_low under a+i ↦ a+b-i)
  let S_out : Finset (Fin (a + b + c + 1)) := Finset.univ.filter fun v => v.1 < a ∨ a + b < v.1
  let S_low : Finset (Fin (a + b + c + 1)) :=
    Finset.univ.filter fun v => a ≤ v.1 ∧ 2 * (v.1 - a) < b
  let S_hi : Finset (Fin (a + b + c + 1)) :=
    Finset.univ.filter fun v => v.1 ≤ a + b ∧ a ≤ v.1 ∧ b < 2 * (v.1 - a)
  let S_mid : Finset (Fin (a + b + c + 1)) :=
    Finset.univ.filter fun v => a ≤ v.1 ∧ 2 * (v.1 - a) = b
  have hpart : ∀ G [DecidableRel G.Adj],
      ∑ v : Fin (a + b + c + 1), F G v =
        (∑ v ∈ S_out, F G v) + (∑ v ∈ S_mid, F G v) +
        (∑ v ∈ S_low, F G v) + (∑ v ∈ S_hi, F G v) := by
    intro G _
    have huniv : (Finset.univ : Finset (Fin (a + b + c + 1))) = S_out ∪ S_mid ∪ S_low ∪ S_hi := by
      ext v
      simp only [S_out, S_mid, S_low, S_hi, mem_univ, mem_union, mem_filter, true_and, true_iff]
      omega
    have hd1 : Disjoint S_out S_mid := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [S_out, S_mid, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hd2 : Disjoint (S_out ∪ S_mid) S_low := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [S_out, S_mid, S_low, mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hd3 : Disjoint (S_out ∪ S_mid ∪ S_low) S_hi := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [S_out, S_mid, S_low, S_hi, mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  let partner (v : Fin (a + b + c + 1)) : Fin (a + b + c + 1) :=
    if h : 2 * a + b - v.1 < a + b + c + 1 then ⟨2 * a + b - v.1, h⟩ else v
  have hpair_sum : ∀ G [DecidableRel G.Adj],
      (∑ v ∈ S_low, F G v) + (∑ v ∈ S_hi, F G v) =
        ∑ v ∈ S_low, (F G v + F G (partner v)) := by
    intro G _
    have hhi : ∑ v ∈ S_hi, F G v = ∑ v ∈ S_low, F G (partner v) := by
      refine Finset.sum_bij (fun v hv => ⟨2 * a + b - v.1, by
        simp only [S_hi, mem_filter, mem_univ, true_and] at hv; omega⟩) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [S_hi, S_low, mem_filter, mem_univ, true_and] at hv ⊢; omega
      · intro v₁ hv₁ v₂ hv₂ h
        simp only [S_hi, mem_filter, mem_univ, true_and] at hv₁ hv₂
        have := congrArg Fin.val h; dsimp at this
        exact Fin.ext (by omega)
      · intro u hu
        simp only [S_low, mem_filter, mem_univ, true_and] at hu
        refine ⟨⟨2 * a + b - u.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [S_hi, mem_filter, mem_univ, true_and]; omega
      · intro v hv
        simp only [S_hi, mem_filter, mem_univ, true_and] at hv
        congr 1
        dsimp [partner]
        rw [dif_pos (by omega)]
        exact Fin.ext (by dsimp; omega)
    rw [hhi, ← Finset.sum_add_distrib]
  change ∑ v : Fin (a + b + c + 1), F (pathGraph (a + b + c + 1)) v ≤
    ∑ v : Fin (a + b + c + 1), F (spiderGraph a b c) v
  rw [hpart, hpart]
  simp only [add_assoc]
  rw [hpair_sum, hpair_sum]
  have hOut : ∑ v ∈ S_out, F (pathGraph (a + b + c + 1)) v ≤
      ∑ v ∈ S_out, F (spiderGraph a b c) v := by
    refine Finset.sum_le_sum fun v hv => ?_
    simp only [S_out, mem_filter, mem_univ, true_and] at hv
    rcases hv with hva | hvc
    · have h1 : wP a v ≤ wY a v := hdomA a v.1 hva
      have h2 : wP b v ≤ wY b v := hdomA b v.1 hva
      have h3 : wP c v ≤ wY c v := hdomA c v.1 hva
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    · have hm : v.1 - (a + b + 1) < c := by have := v.2; omega
      have hv_eq : v = ⟨a + b + 1 + (v.1 - (a + b + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      have h1 : wP a v ≤ wY a v := by rw [hv_eq]; exact hdomC a _ hm
      have h2 : wP b v ≤ wY b v := by rw [hv_eq]; exact hdomC b _ hm
      have h3 : wP c v ≤ wY c v := by rw [hv_eq]; exact hdomC c _ hm
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hMid : ∑ v ∈ S_mid, F (pathGraph (a + b + c + 1)) v ≤
      ∑ v ∈ S_mid, F (spiderGraph a b c) v := by
    refine Finset.sum_le_sum fun v hv => ?_
    simp only [S_mid, mem_filter, mem_univ, true_and] at hv
    let i := v.1 - a
    have hv_eq : v = ⟨a + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    have h1 : wP a v ≤ wY a v := by have := hdomB a i i (by omega); rw [hv_eq]; omega
    have h2 : wP b v ≤ wY b v := by have := hdomB b i i (by omega); rw [hv_eq]; omega
    have h3 : wP c v ≤ wY c v := by have := hdomB c i i (by omega); rw [hv_eq]; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hPairs : ∑ v ∈ S_low,
        (F (pathGraph (a + b + c + 1)) v + F (pathGraph (a + b + c + 1)) (partner v)) ≤
      ∑ v ∈ S_low,
        (F (spiderGraph a b c) v + F (spiderGraph a b c) (partner v)) := by
    refine Finset.sum_le_sum fun v hv => ?_
    simp only [S_low, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, hi_def⟩ : ∃ i : ℕ, i = v.1 - a := ⟨v.1 - a, rfl⟩
    have hi_lt : 2 * i < b := by omega
    have hv_eq : v = ⟨a + i, by omega⟩ := Fin.ext (by dsimp; omega)
    have hlt_bi : a + b - i < a + b + c + 1 :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
    have hv'_eq : partner v = ⟨a + b - i, hlt_bi⟩ := by
      dsimp [partner]
      rw [dif_pos (by omega)]
      exact Fin.ext (by dsimp; omega)
    have hv''_eq : (⟨a + b - i, hlt_bi⟩ : Fin (a + b + c + 1)) =
        ⟨a + (b - i), Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le b i) a)
          (Nat.le_add_right _ _))⟩ := Fin.ext (by dsimp; omega)
    have htrip : ∀ r, wP r v ≤ wY r v ∧
        wP r (partner v) ≤ wY r v ∧
        wP r v + wP r (partner v) ≤ wY r v + wY r (partner v) := by
      intro r
      refine ⟨?_, ?_, ?_⟩
      · have := hdomB r i i (by omega); rw [hv_eq]; omega
      · rw [hv'_eq, hv_eq]; exact hdomRev r i (by omega)
      · rw [hv'_eq, hv_eq, hv''_eq]; exact hdomB r i (b - i) (by omega)
    obtain ⟨ha1, ha2, ha3⟩ := htrip a
    obtain ⟨hb1, hb2, hb3⟩ := htrip b
    obtain ⟨hc1, hc2, hc3⟩ := htrip c
    obtain ⟨hab1, hab2, hab3⟩ := funny_nat ha1 ha2 ha3 hb1 hb2 hb3
    obtain ⟨_, _, habc3⟩ := funny_nat hab1 hab2 hab3 hc1 hc2 hc3
    exact habc3
  omega

theorem case3_hom_ge (n : ℕ) (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg3 : ∀ v : Fin n, T.degree v ≤ 3)
    (hc3 : (Finset.univ.filter fun v => T.degree v = 3).card = 1) :
    Nat.card (T →g pathGraph n) ≤ Nat.card (T →g T) := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, ⟨e⟩⟩ :=
    isTree_iso_spiderGraph_of_unique_deg_three n T hT hdeg3 hc3
  subst hsum
  have hL : Nat.card (T →g pathGraph (a + b + c + 1)) =
      Nat.card (spiderGraph a b c →g pathGraph (a + b + c + 1)) :=
    card_hom_congr e SimpleGraph.Iso.refl
  have hR : Nat.card (T →g T) = Nat.card (spiderGraph a b c →g spiderGraph a b c) :=
    card_hom_congr e e
  rw [hL, hR]
  exact spiderGraph_hom_le_endo a b c ha hb hc

end TreeEndoProof

-- === Section 6: Final assembly ===

theorem OMA.solution :
    type_of% @OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.main := by
  intro n T hT
  classical
  by_cases hn2 : n ≤ 2
  · exact TreeEndoProof.main_of_le_two n hn2 T hT
  have hn3 : 3 ≤ n := by omega
  constructor
  · refine le_trans (TreeEndoProof.hom_path_le_tree_path n (by omega) T hT) ?_
    by_cases h4 : ∃ v : Fin n, 4 ≤ T.degree v
    · exact TreeEndoProof.case1_hom_ge n hn3 T hT (Or.inl h4)
    push Not at h4
    have hdeg3 : ∀ v : Fin n, T.degree v ≤ 3 := fun v => Nat.lt_succ_iff.mp (h4 v)
    set c3 := (Finset.univ.filter fun v : Fin n => T.degree v = 3).card with hc3_def
    by_cases hc3 : 3 ≤ c3
    · exact TreeEndoProof.case1_hom_ge n hn3 T hT (Or.inr hc3)
    interval_cases hc3_val : c3
    · have hdeg2 : ∀ v : Fin n, T.degree v ≤ 2 := by
        intro v
        have hne3 : T.degree v ≠ 3 := by
          intro h3
          have hmem : v ∈ Finset.univ.filter (fun u : Fin n => T.degree u = 3) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩
          have hpos : 0 < c3 := Finset.card_pos.mpr ⟨v, hmem⟩
          omega
        have := hdeg3 v; omega
      obtain ⟨e⟩ := TreeEndoProof.isTree_iso_pathGraph_of_deg_le_two n (by omega) T hT hdeg2
      exact (TreeEndoProof.card_hom_congr SimpleGraph.Iso.refl e).symm.le
    · exact TreeEndoProof.case3_hom_ge n hn3 T hT hdeg3 hc3_val
    · exact TreeEndoProof.case2_hom_ge n hn3 T hT hdeg3 hc3_val
  · exact TreeEndoProof.main_right n (by omega) T hT
