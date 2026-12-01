import OMAStatements.S_mo_253180

/- References:
Vivek Madan, Smallest group with large independent set (2016), https://mathoverflow.net/questions/253180
Melvyn B. Nathanson, The Caccetta–Häggkvist conjecture and additive number theory, Theorem 5 (2006), https://arxiv.org/abs/math/0603469
David Conlon and Jacob Fox, Graph removal lemmas (2013), https://arxiv.org/abs/1211.3487
-/

-- Problem: mo-253180 (statement written in this run, statements/mo-253180.lean)
-- Credit: @julianibarz

namespace Mo253180

namespace Kemperman

open Finset MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

private lemma good_subsets {p : Finset G × Finset G}
    (hp : 1 ∈ p.1 ∧ 1 ∈ p.2 ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, a * b = 1 → a = 1) :
    p.1 ⊆ p.1 * p.2 ∧ p.2 ⊆ p.1 * p.2 := by
  constructor
  · intro a ha
    simpa only [mul_one] using mul_mem_mul ha hp.2.1
  · intro b hb
    simpa only [one_mul] using mul_mem_mul hp.1 hb

private lemma good_left {A B : Finset G}
    (h : 1 ∈ A ∧ 1 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1)
    {x : G} (hxA : x ∈ A) (hxB : x ∈ B) (hx : x ≠ 1) :
    1 ∈ (mulETransformLeft x⁻¹ (A, B)).1 ∧
      1 ∈ (mulETransformLeft x⁻¹ (A, B)).2 ∧
      ∀ a ∈ (mulETransformLeft x⁻¹ (A, B)).1,
        ∀ b ∈ (mulETransformLeft x⁻¹ (A, B)).2, a * b = 1 → a = 1 := by
  have hA : 1 ∈ A := h.1
  have hB : 1 ∈ B := h.2.1
  change 1 ∈ A ∩ op x⁻¹ • A ∧ 1 ∈ B ∪ x⁻¹⁻¹ • B ∧ _
  refine ⟨mem_inter.mpr ⟨hA, ?_⟩, mem_union_left _ hB, ?_⟩
  · exact mem_smul_finset.mpr ⟨x, hxA, by simp⟩
  · intro a ha b hb hab
    obtain ⟨haA, haT⟩ := mem_inter.mp ha
    rcases mem_union.mp hb with hbB | hbT
    · exact h.2.2 a haA b hbB hab
    · obtain ⟨c, hcB, he⟩ := mem_smul_finset.mp hbT
      have hac : a * (x * c) = 1 := by simpa [← he] using hab
      obtain ⟨d, hdA, hda⟩ := mem_smul_finset.mp haT
      have haxA : a * x ∈ A := by simpa [← hda] using hdA
      have hax : a * x = 1 := h.2.2 (a * x) haxA c hcB (by simpa [mul_assoc] using hac)
      have ha1 : a = 1 := h.2.2 a haA x hxB hax
      exact (hx (by simpa [ha1] using hax)).elim

private lemma good_right {A B : Finset G}
    (h : 1 ∈ A ∧ 1 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1)
    {x : G} (hxA : x ∈ A) (hxB : x ∈ B) (hx : x ≠ 1) :
    1 ∈ (mulETransformRight x (A, B)).1 ∧
      1 ∈ (mulETransformRight x (A, B)).2 ∧
      ∀ a ∈ (mulETransformRight x (A, B)).1,
        ∀ b ∈ (mulETransformRight x (A, B)).2, a * b = 1 → a = 1 := by
  have hA : 1 ∈ A := h.1
  have hB : 1 ∈ B := h.2.1
  change 1 ∈ A ∪ op x • A ∧ 1 ∈ B ∩ x⁻¹ • B ∧ _
  refine ⟨mem_union_left _ hA, mem_inter.mpr ⟨hB, ?_⟩, ?_⟩
  · exact mem_smul_finset.mpr ⟨x, hxB, by simp⟩
  · intro a ha b hb hab
    obtain ⟨hbB, hbT⟩ := mem_inter.mp hb
    rcases mem_union.mp ha with haA | haT
    · exact h.2.2 a haA b hbB hab
    · obtain ⟨c, hcA, hca⟩ := mem_smul_finset.mp haT
      obtain ⟨d, hdB, hdb⟩ := mem_smul_finset.mp hbT
      have hxbB : x * b ∈ B := by simpa [← hdb] using hdB
      have hc : c * (x * b) = 1 := by simpa [← hca, mul_assoc] using hab
      have hc1 : c = 1 := h.2.2 c hcA (x * b) hxbB hc
      have hxb : x * b = 1 := by simpa [hc1] using hc
      exact (hx (h.2.2 x hxA b hbB hxb)).elim

private lemma transform_cards (A B : Finset G) (x : G) :
    (mulETransformLeft x⁻¹ (A, B)).1.card +
      (mulETransformLeft x⁻¹ (A, B)).2.card +
      ((mulETransformRight x (A, B)).1.card +
        (mulETransformRight x (A, B)).2.card) =
      A.card + B.card + (A.card + B.card) := by
  have ha : (A ∩ op x⁻¹ • A).card = (A ∩ op x • A).card := by
    rw [← card_smul_finset (op x) (A ∩ op x⁻¹ • A), smul_finset_inter]
    simp only [op_inv, smul_inv_smul, inter_comm]
  have hb : (B ∩ x⁻¹ • B).card = (B ∩ x • B).card := by
    rw [← card_smul_finset x (B ∩ x⁻¹ • B), smul_finset_inter, smul_inv_smul,
      inter_comm]
  change (A ∩ op x⁻¹ • A).card + (B ∪ x⁻¹⁻¹ • B).card +
    ((A ∪ op x • A).card + (B ∩ x⁻¹ • B).card) = _
  rw [inv_inv, ha, hb, add_add_add_comm, card_inter_add_card_union,
    card_union_add_card_inter, card_smul_finset, card_smul_finset]
  omega

private lemma left_card_lt {A B : Finset G}
    (h : 1 ∈ A ∧ 1 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1)
    {x : G} (hxB : x ∈ B) (hx : x ≠ 1) :
    (mulETransformLeft x⁻¹ (A, B)).1.card < A.card := by
  change (A ∩ op x⁻¹ • A).card < A.card
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
  intro he
  have hsub : A ⊆ op x⁻¹ • A := by
    exact he.symm.subset.trans inter_subset_right
  have hEq : A = op x⁻¹ • A := eq_of_subset_of_card_le hsub (by simp)
  have hxi : x⁻¹ ∈ A := by
    rw [hEq]
    exact mem_smul_finset.mpr ⟨1, h.1, by simp⟩
  have hi1 : x⁻¹ = 1 := h.2.2 _ hxi x hxB (inv_mul_cancel x)
  exact hx (inv_eq_one.mp hi1)

/-- **Scherk–Kemperman.** If the identity has a unique representation in
`A * B`, then the product set has at least `|A| + |B| - 1` elements.
The ambient group may be infinite and need not be commutative. -/
theorem card_mul_ge_of_unique_one (A B : Finset G) (hA : 1 ∈ A) (hB : 1 ∈ B)
    (hu : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1) :
    A.card + B.card ≤ (A * B).card + 1 := by
  classical
  let C := A * B
  let F : Finset (Finset G × Finset G) :=
    (C.powerset ×ˢ C.powerset).filter fun p =>
      (1 ∈ p.1 ∧ 1 ∈ p.2 ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, a * b = 1 → a = 1) ∧
        p.1 * p.2 ⊆ C
  have memF (p : Finset G × Finset G) :
      p ∈ F ↔
        (1 ∈ p.1 ∧ 1 ∈ p.2 ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, a * b = 1 → a = 1) ∧
          p.1 * p.2 ⊆ C := by
    constructor
    · intro hp
      exact (mem_filter.mp hp).2
    · intro hp
      have hs := good_subsets hp.1
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powerset.mpr (hs.1.trans hp.2), mem_powerset.mpr (hs.2.trans hp.2)⟩, hp⟩
  have hAB : (A, B) ∈ F := (memF (A, B)).mpr ⟨⟨hA, hB, hu⟩, Subset.rfl⟩
  obtain ⟨p, hpF, hpmax⟩ :=
    exists_max_image F (fun p => p.1.card + p.2.card) ⟨(A, B), hAB⟩
  let M := F.filter fun q => q.1.card + q.2.card = p.1.card + p.2.card
  have hpM : p ∈ M := mem_filter.mpr ⟨hpF, rfl⟩
  obtain ⟨q, hqM, hqmin⟩ := exists_min_image M (fun q => q.1.card) ⟨p, hpM⟩
  obtain ⟨hqF, hqsum⟩ := mem_filter.mp hqM
  obtain ⟨hqgood, hqC⟩ := (memF q).mp hqF
  have hmax (r : Finset G × Finset G)
      (hr : 1 ∈ r.1 ∧ 1 ∈ r.2 ∧ ∀ a ∈ r.1, ∀ b ∈ r.2, a * b = 1 → a = 1)
      (hrC : r.1 * r.2 ⊆ C) :
      r.1.card + r.2.card ≤ q.1.card + q.2.card := by
    rw [hqsum]
    exact hpmax r ((memF r).mpr ⟨hr, hrC⟩)
  have hstart : A.card + B.card ≤ q.1.card + q.2.card :=
    hmax (A, B) ⟨hA, hB, hu⟩ Subset.rfl
  by_cases hinter : q.1 ∩ q.2 ⊆ {1}
  · have hi : (q.1 ∩ q.2).card ≤ 1 := by simpa using card_le_card hinter
    have hsub := good_subsets hqgood
    have hunion : q.1 ∪ q.2 ⊆ C :=
      union_subset (hsub.1.trans hqC) (hsub.2.trans hqC)
    have huc := card_le_card hunion
    have hsum := card_union_add_card_inter q.1 q.2
    change A.card + B.card ≤ C.card + 1
    omega
  · obtain ⟨x, hxi, hxn⟩ := Finset.not_subset.mp hinter
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hxi
    have hx : x ≠ 1 := by simpa only [mem_singleton] using hxn
    let L := mulETransformLeft x⁻¹ q
    let R := mulETransformRight x q
    have hL : 1 ∈ L.1 ∧ 1 ∈ L.2 ∧ ∀ a ∈ L.1, ∀ b ∈ L.2, a * b = 1 → a = 1 :=
      good_left hqgood hxA hxB hx
    have hR : 1 ∈ R.1 ∧ 1 ∈ R.2 ∧ ∀ a ∈ R.1, ∀ b ∈ R.2, a * b = 1 → a = 1 :=
      good_right hqgood hxA hxB hx
    have hLC : L.1 * L.2 ⊆ C :=
      (mulETransformLeft.fst_mul_snd_subset x⁻¹ q).trans hqC
    have hRC : R.1 * R.2 ⊆ C :=
      (mulETransformRight.fst_mul_snd_subset x q).trans hqC
    have hLt := hmax L hL hLC
    have hRt := hmax R hR hRC
    have hcards : L.1.card + L.2.card + (R.1.card + R.2.card) =
        q.1.card + q.2.card + (q.1.card + q.2.card) :=
      transform_cards q.1 q.2 x
    have hLsum : L.1.card + L.2.card = q.1.card + q.2.card := by omega
    have hLM : L ∈ M := mem_filter.mpr
      ⟨(memF L).mpr ⟨hL, hLC⟩, hLsum.trans hqsum⟩
    have hmin := hqmin L hLM
    have hlt : L.1.card < q.1.card := left_card_lt hqgood hxB hx
    omega


end Kemperman

open OMA.S_mo_253180 Finset MulOpposite
open scoped Pointwise

private lemma eq_of_word {G : Type} [Group G] {k : ℕ} {s : Fin k → G}
    (hs : Indep s) (i : Fin k) (w : List (Fin k)) (hw : 1 ≤ w.length)
    (hk : w.length ≤ k) (he : s i ^ w.length = (w.map s).prod) :
    ∀ j ∈ w, j = i := by
  intro j hj
  by_contra hne
  let b : Fin w.length → Fin k := fun l => w.get l
  have hprod : (List.ofFn fun l => s (b l)).prod = (w.map s).prod := by
    change (List.ofFn (s ∘ w.get)).prod = (w.map s).prod
    rw [← List.map_ofFn, List.ofFn_get]
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp hj
  exact hs.2 i w.length hw hk b ⟨l, fun h => hne (hl.symm.trans h)⟩ (he.trans hprod.symm)

private def generators {G : Type} [DecidableEq G] {k : ℕ} (s : Fin k → G) : Finset G :=
  univ.image s

private lemma mem_generators {G : Type} [DecidableEq G] {k : ℕ} {s : Fin k → G} {x : G} :
    x ∈ generators s ↔ ∃ i, s i = x := by simp [generators]

private lemma mem_word {G : Type} [Group G] [DecidableEq G] {k : ℕ}
    {s : Fin k → G} {n : ℕ} {x : G} (hx : x ∈ generators s ^ n) :
    ∃ w : List (Fin k), w.length = n ∧ (w.map s).prod = x := by
  induction n generalizing x with
  | zero =>
    have he : x = 1 := by simpa using hx
    exact ⟨[], rfl, he.symm⟩
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hx
    obtain ⟨w, hw, rfl⟩ := ih ha
    obtain ⟨j, rfl⟩ := mem_generators.mp hb
    exact ⟨w ++ [j], by simp [hw], by simp⟩

private lemma pure_mem {G : Type} [Group G] [DecidableEq G] {k : ℕ}
    (s : Fin k → G) (i : Fin k) (n : ℕ) : s i ^ n ∈ generators s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_mem_mul ih (mem_generators.mpr ⟨i, rfl⟩)

private lemma prod_pure {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (i : Fin k) (w : List (Fin k)) (hw : ∀ j ∈ w, j = i) :
    (w.map s).prod = s i ^ w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    have hj : j = i := hw j (by simp)
    have ht : ∀ l ∈ w, l = i := fun l hl => hw l (by simp [hl])
    simp [hj, ih ht, pow_succ']

private lemma unique_product {G : Type} [Group G] [DecidableEq G] {k : ℕ}
    {s : Fin k → G} (hs : Indep s) (i : Fin k) {m n : ℕ}
    (hmn : m + n ≤ k) {a b : G}
    (ha : a ∈ generators s ^ m) (hb : b ∈ generators s ^ n)
    (he : a * b = s i ^ (m + n)) :
    a = s i ^ m ∧ b = s i ^ n := by
  obtain ⟨u, hu, rfl⟩ := mem_word ha
  obtain ⟨v, hv, rfl⟩ := mem_word hb
  have hlen : (u ++ v).length = m + n := by simp [hu, hv]
  have hall (j : Fin k) (hj : j ∈ u ++ v) : j = i := by
    apply eq_of_word hs i (u ++ v) ?_ (by omega) ?_ j hj
    · exact Nat.one_le_iff_ne_zero.mpr (fun h => by simp [List.length_eq_zero_iff.mp h] at hj)
    · simpa [hlen] using he.symm
  exact ⟨by simpa [hu] using prod_pure s i u (fun j hj => hall j (List.mem_append_left _ hj)),
    by simpa [hv] using prod_pure s i v (fun j hj => hall j (List.mem_append_right _ hj))⟩

private lemma card_mul_le_of_unique {G : Type} [Group G] [DecidableEq G]
    (A B : Finset G) (a b : G) (ha : a ∈ A) (hb : b ∈ B)
    (hu : ∀ x ∈ A, ∀ y ∈ B, x * y = a * b → x = a) :
    A.card + B.card ≤ (A * B).card + 1 := by
  let A' := a⁻¹ • A
  let B' := op (b⁻¹) • B
  have hA' : 1 ∈ A' := mem_smul_finset.mpr ⟨a, ha, by simp⟩
  have hB' : 1 ∈ B' := mem_smul_finset.mpr ⟨b, hb, by change b * b⁻¹ = 1; simp⟩
  have huniq : ∀ x ∈ A', ∀ y ∈ B', x * y = 1 → x = 1 := by
    intro x hx y hy hxy
    obtain ⟨u, huA, rfl⟩ := mem_smul_finset.mp hx
    obtain ⟨v, hvB, rfl⟩ := mem_smul_finset.mp hy
    change a⁻¹ * u * (v * b⁻¹) = 1 at hxy
    have hfact : u * v = a * b := by
      calc
        u * v = a * (a⁻¹ * u * (v * b⁻¹)) * b := by group
        _ = a * b := by simp [hxy]
    change a⁻¹ * u = 1
    rw [hu u huA v hvB hfact, inv_mul_cancel]
  have hsub : A' * B' ⊆ a⁻¹ • (op (b⁻¹) • (A * B)) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
    obtain ⟨u, huA, rfl⟩ := mem_smul_finset.mp hx
    obtain ⟨v, hvB, rfl⟩ := mem_smul_finset.mp hy
    refine mem_smul_finset.mpr ⟨(u * v) * b⁻¹, ?_, ?_⟩
    · exact mem_smul_finset.mpr ⟨u * v, mul_mem_mul huA hvB, rfl⟩
    · change a⁻¹ * (u * v * b⁻¹) = a⁻¹ * u * (v * b⁻¹)
      simp only [mul_assoc]
  have hc := Kemperman.card_mul_ge_of_unique_one A' B' hA' hB' huniq
  have hcard : (A' * B').card ≤ (A * B).card := by
    simpa only [card_smul_finset] using card_le_card hsub
  simpa only [A', B', card_smul_finset] using hc.trans (Nat.add_le_add_right hcard 1)

private lemma pow_growth {G : Type} [Group G] [DecidableEq G] {k : ℕ}
    {s : Fin k → G} (hs : Indep s) (i : Fin k) (m n : ℕ) (h : m * n ≤ k) :
    n * (generators s ^ m).card + 1 ≤ (generators s ^ (m * n)).card + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    have hprev := ih (by omega)
    have hnext := card_mul_le_of_unique (generators s ^ (m * n)) (generators s ^ m)
      (s i ^ (m * n)) (s i ^ m) (pure_mem s i _) (pure_mem s i _)
      (fun _ ha _ hb he => (unique_product hs i h ha hb (by simpa only [pow_add] using he)).1)
    rw [← pow_add] at hnext
    rw [Nat.succ_mul]
    omega

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Pointwise

private lemma small_tripling_obstruction {G : Type} [Group G] [DecidableEq G]
    (S : Finset G)
    (hu : ∀ x ∈ S, ∀ y ∈ S, ∀ d ∈ S, x * y = d * d → x = d ∧ y = d)
    (M : ℝ) (hM : 0 < M)
    (hv : ((S.card + (S ^ 2).card + (S ^ 3).card : ℕ) : ℝ) ≤ M * S.card)
    (hS : 0 < S.card) :
    (S.card : ℝ) * triangleRemovalBound (1 / M ^ 2) ≤ 1 := by
  classical
  let middle (x d : ↥S) : ↥(S ^ 2) :=
    ⟨(x : G) * (d : G), by rw [pow_two]; exact mul_mem_mul x.property d.property⟩
  let last (x d : ↥S) : ↥(S ^ 3) :=
    ⟨(x : G) * (d : G) * (d : G), by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
      exact mul_mem_mul (middle x d).property d.property⟩
  let e : (↥S × ↥S) ↪ (↥S × ↥(S ^ 2) × ↥(S ^ 3)) :=
    ⟨fun p => (p.1, middle p.1 p.2, last p.1 p.2), by
      rintro ⟨x, d⟩ ⟨x', d'⟩ he
      have hx : x = x' := congrArg Prod.fst he
      have hy : (x : G) * (d : G) = (x' : G) * (d' : G) :=
        congrArg (fun p => (p.2.1 : G)) he
      subst x'
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel hy))⟩
  let T := univ.map e
  have memT {a : ↥S} {b : ↥(S ^ 2)} {c : ↥(S ^ 3)} (h : (a, b, c) ∈ T) :
      ∃ d : ↥S, (b : G) = (a : G) * (d : G) ∧ (c : G) = (b : G) * (d : G) := by
    obtain ⟨⟨x, d⟩, -, he⟩ := mem_map.mp h
    have hx : x = a := congrArg Prod.fst he
    subst x
    have hb : (a : G) * (d : G) = (b : G) := congrArg (fun p => (p.2.1 : G)) he
    have hc : (a : G) * (d : G) * (d : G) = (c : G) := congrArg (fun p => (p.2.2 : G)) he
    exact ⟨d, hb.symm, by rw [← hb, hc]⟩
  let : ExplicitDisjoint T := by
    constructor
    · intro a b c a' h h'
      obtain ⟨d, hb, hc⟩ := memT h
      obtain ⟨d', hb', hc'⟩ := memT h'
      have hd : (d : G) = (d' : G) := mul_left_cancel (hc.symm.trans hc')
      exact Subtype.ext (mul_right_cancel (by rw [← hd] at hb'; exact hb.symm.trans hb'))
    · intro a b c b' h h'
      obtain ⟨d, hb, hc⟩ := memT h
      obtain ⟨d', hb', hc'⟩ := memT h'
      have he : (d : G) * (d : G) = (d' : G) * (d' : G) := by
        apply mul_left_cancel (a := (a : G))
        simp only [← mul_assoc, ← hb, ← hb', ← hc, ← hc']
      have hd := (hu _ d.property _ d.property _ d'.property he).1
      exact Subtype.ext (by rw [hb, hb', hd])
    · intro a b c c' h h'
      obtain ⟨d, hb, hc⟩ := memT h
      obtain ⟨d', hb', hc'⟩ := memT h'
      have hd : (d : G) = (d' : G) := mul_left_cancel (hb.symm.trans hb')
      exact Subtype.ext (by rw [hc, hc', hd])
  let : NoAccidental T := by
    constructor
    intro a a' b b' c c' h1 h2 h3
    obtain ⟨d1, hb1, hc1⟩ := memT h1
    obtain ⟨d2, hb2, hc2⟩ := memT h2
    obtain ⟨d3, hb3, _⟩ := memT h3
    have he : (d3 : G) * (d1 : G) = (d2 : G) * (d2 : G) := by
      apply mul_left_cancel (a := (a : G))
      simp only [← mul_assoc, ← hb3, ← hb2, ← hc1, ← hc2]
    have hh := hu _ d3.property _ d1.property _ d2.property he
    have hd : (d3 : G) = (d1 : G) := hh.1.trans hh.2.symm
    left
    apply Subtype.ext
    exact mul_right_cancel (by rw [hd] at hb3; exact hb3.symm.trans hb1)
  let v : ℕ := S.card + (S ^ 2).card + (S ^ 3).card
  let ε : ℝ := 1 / M ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have ht : T.card = S.card ^ 2 := by simp [T, Fintype.card_prod, pow_two]
  have hv' : 0 ≤ (v : ℝ) := by positivity
  have hcount : ε * ((v ^ 2 : ℕ) : ℝ) ≤ T.card := by
    simp only [ht, Nat.cast_pow]
    calc
      ε * (v : ℝ) ^ 2 ≤ ε * (M * (S.card : ℝ)) ^ 2 := by gcongr
      _ = (S.card : ℝ) ^ 2 := by
        dsimp [ε]
        field_simp
  have htri := (farFromTriangleFree T (by simpa [v] using hcount)).le_card_cliqueFinset
  rw [card_triangles, ht] at htri
  have htri' : triangleRemovalBound ε * (v : ℝ) ^ 3 ≤ (S.card : ℝ) ^ 2 := by
    simpa [v, Fintype.card_sum, Nat.cast_add, Nat.cast_pow, add_assoc] using htri
  have hlow : (S.card : ℝ) ≤ v := by exact_mod_cast (show S.card ≤ v by dsimp [v]; omega)
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hbound : (S.card : ℝ) * triangleRemovalBound ε * (S.card : ℝ) ^ 2 ≤
      1 * (S.card : ℝ) ^ 2 := by
    rw [one_mul]
    calc
      _ = triangleRemovalBound ε * (S.card : ℝ) ^ 3 := by ring
      _ ≤ triangleRemovalBound ε * (v : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (by gcongr) (triangleRemovalBound_pos hε).le
      _ ≤ _ := htri'
  exact le_of_mul_le_mul_right hbound (pow_pos hpos 2)

end Mo253180
open Mo253180 OMA.S_mo_253180 Finset SimpleGraph
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253180.main) := by
  classical
  rintro ⟨C, hC⟩
  let D : ℝ := max 1 C
  let M : ℝ := 6 * D + 3
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left 1 C)
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := triangleRemovalBound (1 / M ^ 2)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (1 / δ))
  have hmR : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hmR
  have hmN : 0 < m := by exact_mod_cast hm0
  let k : ℕ := 3 * m
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hkR : (k : ℝ) = 3 * (m : ℝ) := by norm_num [k]
  have hk1 : (1 : ℝ) ≤ k := by rw [hkR]; linarith
  obtain ⟨G, groupG, fintypeG, s, hs, hG⟩ := hC k (by omega)
  let : Group G := groupG
  let : Fintype G := fintypeG
  let S := generators s
  let i : Fin k := ⟨0, by omega⟩
  have hcS : S.card = k := by
    change (univ.image s).card = k
    rw [card_image_of_injective _ hs.1]
    simp
  have hcard : (Fintype.card G : ℝ) ≤ D * (k : ℝ) ^ 2 :=
    hG.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (sq_nonneg _))
  have hpower := pow_growth hs i 3 m (show 3 * m ≤ k by rfl)
  change m * (S ^ 3).card + 1 ≤ (S ^ k).card + m at hpower
  have hpR : (m : ℝ) * ((S ^ 3).card : ℝ) + 1 ≤ ((S ^ k).card : ℝ) + m := by
    exact_mod_cast hpower
  have hpk : ((S ^ k).card : ℝ) ≤ D * (k : ℝ) ^ 2 := by
    exact (by exact_mod_cast card_le_univ (S ^ k) :
      ((S ^ k).card : ℝ) ≤ Fintype.card G).trans hcard
  have h3 : ((S ^ 3).card : ℝ) ≤ (3 * D + 1) * (k : ℝ) := by
    apply le_of_mul_le_mul_left _ hm0
    calc
      (m : ℝ) * ((S ^ 3).card : ℝ) ≤ D * (k : ℝ) ^ 2 + m := by linarith
      _ = (m : ℝ) * (3 * D * (k : ℝ) + 1) := by rw [hkR]; ring
      _ ≤ (m : ℝ) * ((3 * D + 1) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have h23 : (S ^ 2).card ≤ (S ^ 3).card := by
    let f (x : ↥(S ^ 2)) : ↥(S ^ 3) :=
      ⟨(x : G) * s i, by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
        exact mul_mem_mul x.property (mem_generators.mpr ⟨i, rfl⟩)⟩
    have hf : Function.Injective f := by
      intro x y h
      have he : (f x : G) = (f y : G) := congrArg Subtype.val h
      change (x : G) * s i = (y : G) * s i at he
      exact Subtype.ext (mul_right_cancel he)
    simpa using Fintype.card_le_of_injective f hf
  have h23R : ((S ^ 2).card : ℝ) ≤ ((S ^ 3).card : ℝ) := by exact_mod_cast h23
  have hv : ((S.card + (S ^ 2).card + (S ^ 3).card : ℕ) : ℝ) ≤ M * S.card := by
    push_cast
    rw [hcS]
    dsimp [M]
    linarith
  have hu : ∀ x ∈ S, ∀ y ∈ S, ∀ d ∈ S, x * y = d * d → x = d ∧ y = d := by
    intro x hx y hy d hd he
    obtain ⟨j, rfl⟩ := mem_generators.mp hd
    have hxy := unique_product hs j (m := 1) (n := 1) hk2
      (by simpa only [pow_one] using hx) (by simpa only [pow_one] using hy)
      (by simpa only [show 1 + 1 = (2 : ℕ) by rfl, pow_two] using he)
    simpa only [pow_one] using hxy
  have hbound := small_tripling_obstruction S hu M hM hv (by rw [hcS]; omega)
  have hle : (k : ℝ) ≤ 1 / δ :=
    (le_div_iff₀ hδ).2 (by simpa only [δ, hcS] using hbound)
  have hgt : 1 / δ < (m : ℝ) := (le_max_right _ _).trans_lt hm
  rw [hkR] at hle
  linarith
