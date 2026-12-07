import OMAReductions.R_opg_universal_steiner_triple_systems_R1

/-!
# Lower Bound on Universal Steiner Triple Systems

Proves `OMA.R_opg_universal_steiner_triple_systems_R1.H2`: every universal
Steiner triple system has order at least `13`.

The proof proceeds in three stages:
1. Counting on any Steiner triple system of order `n` yields `2 ∣ n - 1`
   and `6 ∣ n * (n - 1)`, while `IsUniversal` on `K_4` forces `3 ≤ n`.
   Hence any order `n < 13` satisfies `n ∈ {3, 7, 9}`.
2. We construct a 14-vertex cubic simple graph `G14` formed from two copies of
   `K_{3,3} - e` joined via a bridge `(6, 7)`.
3. Using the seven vertices `0..6` on one side of `(6, 7)`, a single `ZMod 2`
   parity argument rules out `n = 3` and `n = 7`, and a `ZMod 3` parallel-class
   invariant rules out `n = 9`.
-/

namespace OMA.P_opg_universal_steiner_triple_systems_R1_H2

open OMA.S_opg_universal_steiner_triple_systems

section Counting

private lemma sts_uniq {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) {x y : Fin n} (hxy : x ≠ y)
    {b₁ b₂ : Finset (Fin n)} (hb₁ : b₁ ∈ blocks) (hx₁ : x ∈ b₁) (hy₁ : y ∈ b₁)
    (hb₂ : b₂ ∈ blocks) (hx₂ : x ∈ b₂) (hy₂ : y ∈ b₂) : b₁ = b₂ := by
  obtain ⟨_, _, huniq⟩ := hsts.2 x y hxy
  exact (huniq b₁ ⟨hb₁, hx₁, hy₁⟩).trans (huniq b₂ ⟨hb₂, hx₂, hy₂⟩).symm

private lemma sts_inter_le_one {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) {b₁ b₂ : Finset (Fin n)}
    (hb₁ : b₁ ∈ blocks) (hb₂ : b₂ ∈ blocks) (hne : b₁ ≠ b₂) :
    (b₁ ∩ b₂).card ≤ 1 := by
  by_contra hgt
  have h1lt : 1 < (b₁ ∩ b₂).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_inter] at hx hy
  exact hne (sts_uniq hsts hxy hb₁ hx.1 hy.1 hb₂ hx.2 hy.2)

lemma sts_deg {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) (x : Fin n) :
    2 * (blocks.filter (fun b => x ∈ b)).card = n - 1 := by
  classical
  let s : Finset (Fin n) := Finset.univ.erase x
  let t : Finset (Finset (Fin n)) := blocks.filter (fun b => x ∈ b)
  let f : Fin n → Finset (Fin n) := fun y =>
    if h : y = x then ∅ else (hsts.2 x y (Ne.symm h)).choose
  have hf_mem : ∀ y ∈ s, f y ∈ t := by
    intro y hy
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hspec := (hsts.2 x y (Ne.symm hyx)).choose_spec.1
    simp only [f, dif_neg hyx, t, Finset.mem_filter]
    exact ⟨hspec.1, hspec.2.1⟩
  have hfib : ∀ b ∈ t, s.filter (fun y => f y = b) = b.erase x := by
    intro b hb
    rw [Finset.mem_filter] at hb
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, s, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hyx, rfl⟩
      have hspec := (hsts.2 x y (Ne.symm hyx)).choose_spec.1
      simp only [f, dif_neg hyx]
      exact ⟨hyx, hspec.2.2⟩
    · rintro ⟨hyx, hyb⟩
      refine ⟨hyx, ?_⟩
      have hspec := (hsts.2 x y (Ne.symm hyx)).choose_spec.1
      simp only [f, dif_neg hyx]
      exact sts_uniq hsts (Ne.symm hyx) hspec.1 hspec.2.1 hspec.2.2 hb.1 hb.2 hyb
  have hsum : s.card = ∑ b ∈ t, (s.filter (fun y => f y = b)).card :=
    Finset.card_eq_sum_card_fiberwise hf_mem
  have hcard_each : ∀ b ∈ t, (s.filter (fun y => f y = b)).card = 2 := by
    intro b hb
    rw [hfib b hb]
    have hbmem := (Finset.mem_filter.mp hb).1
    have hxmem := (Finset.mem_filter.mp hb).2
    rw [Finset.card_erase_of_mem hxmem, hsts.1 b hbmem]
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  have hs_card : s.card = n - 1 := by
    simp [s, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  dsimp only [t] at hsum
  omega

lemma sts_total_blocks {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) :
    6 * blocks.card = n * (n - 1) := by
  classical
  let s : Finset (Fin n × Fin n) := Finset.univ.offDiag
  let f : Fin n × Fin n → Finset (Fin n) := fun p =>
    if h : p.1 = p.2 then ∅ else (hsts.2 p.1 p.2 h).choose
  have hf_mem : ∀ p ∈ s, f p ∈ blocks := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hspec := (hsts.2 p.1 p.2 hne).choose_spec.1
    simp only [f, dif_neg hne]
    exact hspec.1
  have hfib : ∀ b ∈ blocks, s.filter (fun p => f p = b) = b.offDiag := by
    intro b hb
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, s, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxy, rfl⟩
      have hspec := (hsts.2 x y hxy).choose_spec.1
      simp only [f, dif_neg hxy]
      exact ⟨hspec.2.1, hspec.2.2, hxy⟩
    · rintro ⟨hx, hy, hxy⟩
      refine ⟨hxy, ?_⟩
      have hspec := (hsts.2 x y hxy).choose_spec.1
      simp only [f, dif_neg hxy]
      exact sts_uniq hsts hxy hspec.1 hspec.2.1 hspec.2.2 hb hx hy
  have hsum : s.card = ∑ b ∈ blocks, (s.filter (fun p => f p = b)).card :=
    Finset.card_eq_sum_card_fiberwise hf_mem
  have hcard_each : ∀ b ∈ blocks, (s.filter (fun p => f p = b)).card = 6 := by
    intro b hb
    rw [hfib b hb, Finset.offDiag_card, hsts.1 b hb]
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  have hs_card : s.card = n * (n - 1) := by
    simp only [s, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases n with
    | zero => rfl
    | succ m =>
        rw [Nat.add_sub_cancel]
        ring_nf
        omega
  omega

private lemma sts_touch_card {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks) {B : Finset (Fin n)} (hB : B ∈ blocks)
    (k : ℕ) (hdeg : ∀ x : Fin n, (blocks.filter (fun L => x ∈ L)).card = k) :
    ((blocks.erase B).filter (fun L => (L ∩ B).Nonempty)).card = 3 * (k - 1) := by
  classical
  have heq : (blocks.erase B).filter (fun L => (L ∩ B).Nonempty) =
      B.biUnion (fun x => (blocks.erase B).filter (fun L => x ∈ L)) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨hLB, x, hxL, hxB⟩
      exact ⟨x, hxB, hLB, hxL⟩
    · rintro ⟨x, hxB, hLB, hxL⟩
      exact ⟨hLB, x, hxL, hxB⟩
  have hdisj : Set.PairwiseDisjoint (↑B : Set (Fin n))
      (fun x => (blocks.erase B).filter (fun L => x ∈ L)) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro L hLx hLy
    rw [Finset.mem_filter, Finset.mem_erase] at hLx hLy
    exact hLx.1.1 (sts_uniq hsts hxy hLx.1.2 hLx.2 hLy.2 hB hx hy)
  rw [heq, Finset.card_biUnion hdisj]
  have hterm : ∀ x ∈ B, ((blocks.erase B).filter (fun L => x ∈ L)).card = k - 1 := by
    intro x hx
    have hfeq : (blocks.erase B).filter (fun L => x ∈ L) =
        (blocks.filter (fun L => x ∈ L)).erase B := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hB, hx⟩), hdeg x]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hsts.1 B hB, smul_eq_mul]

end Counting

section GraphG14

/-- Edge list of a 14-vertex cubic graph consisting of two `K_{3,3} - e` gadgets
joined via a bridge `(6, 7)`. -/
def edges14 : List (ℕ × ℕ) :=
  [ (0, 4), (0, 5), (0, 6),
    (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5),
    (3, 6),
    (6, 7),
    (7, 8), (7, 11),
    (8, 12), (8, 13),
    (9, 11), (9, 12), (9, 13),
    (10, 11), (10, 12), (10, 13) ]

/-- Adjacency predicate on `Fin 14`. -/
def adj14 (u v : Fin 14) : Bool :=
  (u.val, v.val) ∈ edges14 || (v.val, u.val) ∈ edges14

private lemma adj14_symm : ∀ u v : Fin 14, adj14 u v = true → adj14 v u = true := by
  decide

private lemma adj14_irrefl : ∀ v : Fin 14, adj14 v v ≠ true := by
  decide

/-- The 14-vertex cubic simple graph `G14`. -/
def G14 : SimpleGraph (Fin 14) where
  Adj u v := adj14 u v = true
  symm := ⟨adj14_symm⟩
  loopless := ⟨adj14_irrefl⟩

private instance : DecidableRel G14.Adj :=
  fun u v => inferInstanceAs (Decidable (adj14 u v = true))

private lemma G14_deg_filter :
    ∀ v : Fin 14, (Finset.univ.filter (fun w => adj14 v w = true)).card = 3 := by
  decide

private lemma G14_cubic : ∀ v : Fin 14, (G14.neighborSet v).ncard = 3 := by
  intro v
  have hset : G14.neighborSet v = ↑(Finset.univ.filter (fun w => adj14 v w = true)) := by
    ext w
    simp [G14]
  rw [hset, Set.ncard_coe_finset]
  exact G14_deg_filter v

private lemma G14_vertex_block {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks)
    (color : G14.edgeSet → Fin n)
    (hcol : ∀ v : Fin 14, ∃ b ∈ blocks,
      color '' {e : G14.edgeSet | (e : Sym2 (Fin 14)) ∈ G14.incidenceSet v} = (↑b : Set (Fin n)))
    {v w₁ w₂ w₃ : Fin 14}
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (ha₁ : G14.Adj v w₁) (ha₂ : G14.Adj v w₂) (ha₃ : G14.Adj v w₃)
    (hnb : ∀ w : Fin 14, G14.Adj v w → w = w₁ ∨ w = w₂ ∨ w = w₃) :
    let e₁ : G14.edgeSet := ⟨s(v, w₁), G14.mem_edgeSet.mpr ha₁⟩
    let e₂ : G14.edgeSet := ⟨s(v, w₂), G14.mem_edgeSet.mpr ha₂⟩
    let e₃ : G14.edgeSet := ⟨s(v, w₃), G14.mem_edgeSet.mpr ha₃⟩
    color e₁ ≠ color e₂ ∧ color e₁ ≠ color e₃ ∧ color e₂ ≠ color e₃ ∧
      ({color e₁, color e₂, color e₃} : Finset (Fin n)) ∈ blocks := by
  classical
  intro e₁ e₂ e₃
  let S : Finset G14.edgeSet := {e₁, e₂, e₃}
  have edge_ne : ∀ {x y : Fin 14} (hx : G14.Adj v x) (hy : G14.Adj v y),
      x ≠ y → (⟨s(v, x), G14.mem_edgeSet.mpr hx⟩ : G14.edgeSet) ≠
        ⟨s(v, y), G14.mem_edgeSet.mpr hy⟩ := by
    intro x y hx hy hxy heq
    have hs : s(v, x) = s(v, y) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hxy h
    · exact G14.ne_of_adj hy h1
  have he₁₂ : e₁ ≠ e₂ := edge_ne ha₁ ha₂ hw₁₂
  have he₁₃ : e₁ ≠ e₃ := edge_ne ha₁ ha₃ hw₁₃
  have he₂₃ : e₂ ≠ e₃ := edge_ne ha₂ ha₃ hw₂₃
  have hS_card : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using he₂₃
    · simp [he₁₂, he₁₃]
  have hS_set : (↑S : Set G14.edgeSet) =
      {e : G14.edgeSet | (e : Sym2 (Fin 14)) ∈ G14.incidenceSet v} := by
    ext ⟨s, hs⟩
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h | h)
      · have hs' : s = s(v, w₁) := congrArg Subtype.val h
        rw [hs']
        exact ⟨G14.mem_edgeSet.mpr ha₁, Sym2.mem_mk_left _ _⟩
      · have hs' : s = s(v, w₂) := congrArg Subtype.val h
        rw [hs']
        exact ⟨G14.mem_edgeSet.mpr ha₂, Sym2.mem_mk_left _ _⟩
      · have hs' : s = s(v, w₃) := congrArg Subtype.val h
        rw [hs']
        exact ⟨G14.mem_edgeSet.mpr ha₃, Sym2.mem_mk_left _ _⟩
    · intro hvs
      have hvs' : v ∈ s := hvs.2
      induction s using Sym2.ind with
      | _ x y =>
          have hadj : G14.Adj x y := G14.mem_edgeSet.mp hs
          rw [Sym2.mem_iff] at hvs'
          rcases hvs' with rfl | rfl
          · rcases hnb y hadj with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rcases hnb x hadj.symm with rfl | rfl | rfl
            · exact Or.inl (Subtype.ext Sym2.eq_swap)
            · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
            · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
  obtain ⟨b, hb, him⟩ := hcol v
  have him_fin : S.image color = b := by
    apply Finset.coe_injective
    rw [Finset.coe_image, hS_set, him]
  have hinj : Set.InjOn color S := by
    apply Finset.card_image_iff.mp
    rw [him_fin, hsts.1 b hb, hS_card]
  have hc₁₂ : color e₁ ≠ color e₂ := hinj.ne (by simp [S]) (by simp [S]) he₁₂
  have hc₁₃ : color e₁ ≠ color e₃ := hinj.ne (by simp [S]) (by simp [S]) he₁₃
  have hc₂₃ : color e₂ ≠ color e₃ := hinj.ne (by simp [S]) (by simp [S]) he₂₃
  refine ⟨hc₁₂, hc₁₃, hc₂₃, ?_⟩
  have him_eq : ({color e₁, color e₂, color e₃} : Finset (Fin n)) = b := by
    rw [← him_fin]
    simp [S, Finset.image_insert]
  rwa [him_eq]

private def K4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private lemma G14_k4_deg : ∀ v : Fin 4, (K4.neighborSet v).ncard = 3 := by
  intro v
  have hset : K4.neighborSet v = ↑(Finset.univ.erase v) := by
    ext w
    simp [K4, ne_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

private lemma G14_edge_symm {n : ℕ} (color : G14.edgeSet → Fin n)
    {u v : Fin 14} (huv : G14.Adj u v) (hvu : G14.Adj v u) :
    color ⟨s(u, v), G14.mem_edgeSet.mpr huv⟩ =
      color ⟨s(v, u), G14.mem_edgeSet.mpr hvu⟩ :=
  congrArg color (Subtype.ext Sym2.eq_swap)

private lemma odd_cut_contradiction {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hsts : IsSteinerTripleSystem blocks)
    (color : G14.edgeSet → Fin n)
    (hcol : ∀ v : Fin 14, ∃ b ∈ blocks,
      color '' {e : G14.edgeSet | (e : Sym2 (Fin 14)) ∈ G14.incidenceSet v} = (↑b : Set (Fin n)))
    (P : Fin n → Bool)
    (hbridge : P (color ⟨s(6, 7), G14.mem_edgeSet.mpr (by decide)⟩) = false)
    (hblock : ∀ b ∈ blocks, (∑ x ∈ b, if P x then (1 : ZMod 2) else 0) = 1) :
    False := by
  let f : Fin n → ZMod 2 := fun x => if P x then 1 else 0
  have hv_sum : ∀ {v w₁ w₂ w₃ : Fin 14}
      (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
      (ha₁ : G14.Adj v w₁) (ha₂ : G14.Adj v w₂) (ha₃ : G14.Adj v w₃)
      (hnb : ∀ w : Fin 14, G14.Adj v w → w = w₁ ∨ w = w₂ ∨ w = w₃),
      f (color ⟨s(v, w₁), G14.mem_edgeSet.mpr ha₁⟩) +
        f (color ⟨s(v, w₂), G14.mem_edgeSet.mpr ha₂⟩) +
        f (color ⟨s(v, w₃), G14.mem_edgeSet.mpr ha₃⟩) = 1 := by
    intro v w₁ w₂ w₃ hw₁₂ hw₁₃ hw₂₃ ha₁ ha₂ ha₃ hnb
    obtain ⟨hc12, hc13, hc23, hb⟩ :=
      G14_vertex_block hsts color hcol hw₁₂ hw₁₃ hw₂₃ ha₁ ha₂ ha₃ hnb
    have hs := hblock _ hb
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hs
    · simpa [f, add_assoc] using hs
    · simpa using hc23
    · simp [hc12, hc13]
  have e0 : f (color ⟨s(0, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(0, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(0, 6), G14.mem_edgeSet.mpr (by decide)⟩) = 1 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 : f (color ⟨s(1, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(1, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(1, 5), G14.mem_edgeSet.mpr (by decide)⟩) = 1 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 : f (color ⟨s(2, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(2, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(2, 5), G14.mem_edgeSet.mpr (by decide)⟩) = 1 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 : f (color ⟨s(3, 1), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(3, 2), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(3, 6), G14.mem_edgeSet.mpr (by decide)⟩) = 1 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e4 : f (color ⟨s(4, 0), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(4, 1), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(4, 2), G14.mem_edgeSet.mpr (by decide)⟩) = 1 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5 : f (color ⟨s(5, 0), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(5, 1), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(5, 2), G14.mem_edgeSet.mpr (by decide)⟩) = 1 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e6 : f (color ⟨s(6, 0), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(6, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
      f (color ⟨s(6, 7), G14.mem_edgeSet.mpr (by decide)⟩) = 1 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf67 : f (color ⟨s(6, 7), G14.mem_edgeSet.mpr (by decide)⟩) = 0 := by
    simp [f, hbridge]
  rw [G14_edge_symm color (by decide : G14.Adj 3 1) (by decide)] at e3
  rw [G14_edge_symm color (by decide : G14.Adj 3 2) (by decide)] at e3
  rw [G14_edge_symm color (by decide : G14.Adj 4 0) (by decide)] at e4
  rw [G14_edge_symm color (by decide : G14.Adj 4 1) (by decide)] at e4
  rw [G14_edge_symm color (by decide : G14.Adj 4 2) (by decide)] at e4
  rw [G14_edge_symm color (by decide : G14.Adj 5 0) (by decide)] at e5
  rw [G14_edge_symm color (by decide : G14.Adj 5 1) (by decide)] at e5
  rw [G14_edge_symm color (by decide : G14.Adj 5 2) (by decide)] at e5
  rw [G14_edge_symm color (by decide : G14.Adj 6 0) (by decide)] at e6
  rw [G14_edge_symm color (by decide : G14.Adj 6 3) (by decide)] at e6
  rw [hf67, add_zero] at e6
  have hsum : (0 : ZMod 2) = 1 := by
    calc
      (0 : ZMod 2) = 2 * (f (color ⟨s(0, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(0, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(0, 6), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(1, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(1, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(1, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(2, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(2, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(2, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
          f (color ⟨s(3, 6), G14.mem_edgeSet.mpr (by decide)⟩)) := by
            rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      _ = (f (color ⟨s(0, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(0, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(0, 6), G14.mem_edgeSet.mpr (by decide)⟩)) +
          (f (color ⟨s(1, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(1, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(1, 5), G14.mem_edgeSet.mpr (by decide)⟩)) +
          (f (color ⟨s(2, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(2, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(2, 5), G14.mem_edgeSet.mpr (by decide)⟩)) +
          (f (color ⟨s(1, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(2, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(3, 6), G14.mem_edgeSet.mpr (by decide)⟩)) +
          (f (color ⟨s(0, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(1, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(2, 4), G14.mem_edgeSet.mpr (by decide)⟩)) +
          (f (color ⟨s(0, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(1, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(2, 5), G14.mem_edgeSet.mpr (by decide)⟩)) +
          (f (color ⟨s(0, 6), G14.mem_edgeSet.mpr (by decide)⟩) +
            f (color ⟨s(3, 6), G14.mem_edgeSet.mpr (by decide)⟩)) := by ring
      _ = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by rw [e0, e1, e2, e3, e4, e5, e6]
      _ = 1 := by decide
  exact absurd hsum (by decide)

end GraphG14

section Cases

lemma three_le_of_universal {n : ℕ} (h : HasUniversalSystem n) : 3 ≤ n := by
  obtain ⟨blocks, hsts, huniv⟩ := h
  obtain ⟨_, hcol⟩ := huniv 4 K4 G14_k4_deg
  obtain ⟨b, hb, _⟩ := hcol 0
  have hcard : b.card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ b
  have hb3 := hsts.1 b hb
  omega

lemma not_universal_3 (h : HasUniversalSystem 3) : False := by
  obtain ⟨blocks, hsts, huniv⟩ := h
  obtain ⟨color, hcol⟩ := huniv 14 G14 G14_cubic
  let cbr : Fin 3 := color ⟨s(6, 7), G14.mem_edgeSet.mpr (by decide)⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : Fin 3, c0 ≠ cbr := by
    rcases eq_or_ne cbr 0 with hc | hc
    · exact ⟨1, by rw [hc]; decide⟩
    · exact ⟨0, hc.symm⟩
  refine odd_cut_contradiction hsts color hcol (fun c => decide (c = c0))
    (by simpa [cbr] using hc0.symm) ?_
  intro b hb
  have huniv_b : b = Finset.univ := Finset.eq_univ_of_card b (by rw [hsts.1 b hb]; rfl)
  rw [huniv_b]
  have hmem : c0 ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ c0
  rw [Finset.sum_eq_single c0]
  · simp
  · intro y _ hy
    simp [hy]
  · intro habs
    exact False.elim (habs hmem)

lemma not_universal_7 (h : HasUniversalSystem 7) : False := by
  obtain ⟨blocks, hsts, huniv⟩ := h
  obtain ⟨color, hcol⟩ := huniv 14 G14 G14_cubic
  let cbr : Fin 7 := color ⟨s(6, 7), G14.mem_edgeSet.mpr (by decide)⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Fin 7, y₁ ≠ cbr := by
    rcases eq_or_ne cbr 0 with hc | hc
    · exact ⟨1, by rw [hc]; decide⟩
    · exact ⟨0, hc.symm⟩
  obtain ⟨L₁, hL₁, hcbr_L₁, hy₁_L₁⟩ := (hsts.2 cbr y₁ hy₁.symm).exists
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : Fin 7, y₂ ∉ L₁ := by
    by_contra hall
    push Not at hall
    have hcard : (Finset.univ : Finset (Fin 7)).card ≤ L₁.card :=
      Finset.card_le_card (fun x _ => hall x)
    rw [Finset.card_univ, Fintype.card_fin, hsts.1 L₁ hL₁] at hcard
    omega
  have hy₁₂ : y₁ ≠ y₂ := fun heq => hy₂ (heq ▸ hy₁_L₁)
  obtain ⟨B, hB, hy₁_B, hy₂_B⟩ := (hsts.2 y₁ y₂ hy₁₂).exists
  have hcbr_B : cbr ∉ B := by
    intro hmem
    have heq : B = L₁ := sts_uniq hsts hy₁.symm hB hmem hy₁_B hL₁ hcbr_L₁ hy₁_L₁
    exact hy₂ (heq ▸ hy₂_B)
  have hdeg : ∀ x : Fin 7, (blocks.filter (fun L => x ∈ L)).card = 3 := by
    intro x
    have := sts_deg hsts x
    omega
  have htot : blocks.card = 7 := by
    have := sts_total_blocks hsts
    omega
  have htouch : ((blocks.erase B).filter (fun L => (L ∩ B).Nonempty)).card = 6 := by
    simpa using sts_touch_card hsts hB 3 hdeg
  have hsub_eq : (blocks.erase B).filter (fun L => (L ∩ B).Nonempty) = blocks.erase B := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [htouch, Finset.card_erase_of_mem hB, htot]
  refine odd_cut_contradiction hsts color hcol (fun c => decide (c ∈ B))
    (by simpa [cbr] using hcbr_B) ?_
  intro b hb
  have hsum_eq : (∑ x ∈ b, if decide (x ∈ B) then (1 : ZMod 2) else 0) =
      ((b ∩ B).card : ZMod 2) := by
    have h1 : ∀ x ∈ b, (if decide (x ∈ B) then (1 : ZMod 2) else 0) =
        if x ∈ B then 1 else 0 := fun x _ => by by_cases hx : x ∈ B <;> simp [hx]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter]
  rw [hsum_eq]
  by_cases hbe : b = B
  · subst hbe
    rw [Finset.inter_self, hsts.1 b hb]
    decide
  · have hmem_er : b ∈ blocks.erase B := Finset.mem_erase.mpr ⟨hbe, hb⟩
    rw [← hsub_eq] at hmem_er
    have hne : (b ∩ B).Nonempty := (Finset.mem_filter.mp hmem_er).2
    have hle : (b ∩ B).card ≤ 1 := sts_inter_le_one hsts hb hB hbe
    have hge : 1 ≤ (b ∩ B).card := Finset.card_pos.mpr hne
    have hcard1 : (b ∩ B).card = 1 := by omega
    rw [hcard1]
    decide

lemma not_universal_9 (h : HasUniversalSystem 9) : False := by
  obtain ⟨blocks, hsts, huniv⟩ := h
  obtain ⟨color, hcol⟩ := huniv 14 G14 G14_cubic
  obtain ⟨_, _, _, hb0⟩ := G14_vertex_block hsts color hcol
    (v := 0) (w₁ := 4) (w₂ := 5) (w₃ := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, _, hb1⟩ := G14_vertex_block hsts color hcol
    (v := 1) (w₁ := 3) (w₂ := 4) (w₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, _, hb2⟩ := G14_vertex_block hsts color hcol
    (v := 2) (w₁ := 3) (w₂ := 4) (w₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, _, hb3⟩ := G14_vertex_block hsts color hcol
    (v := 3) (w₁ := 1) (w₂ := 2) (w₃ := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, _, hb4⟩ := G14_vertex_block hsts color hcol
    (v := 4) (w₁ := 0) (w₂ := 1) (w₃ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, _, hb5⟩ := G14_vertex_block hsts color hcol
    (v := 5) (w₁ := 0) (w₂ := 1) (w₃ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hc03, _, _, _⟩ := G14_vertex_block hsts color hcol
    (v := 6) (w₁ := 0) (w₂ := 3) (w₃ := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c₁ : Fin 9 := color ⟨s(0, 6), G14.mem_edgeSet.mpr (by decide)⟩
  let c₂ : Fin 9 := color ⟨s(3, 6), G14.mem_edgeSet.mpr (by decide)⟩
  have hc12 : c₁ ≠ c₂ := by
    simpa [c₁, c₂, G14_edge_symm color (by decide : G14.Adj 0 6) (by decide),
      G14_edge_symm color (by decide : G14.Adj 3 6) (by decide)] using hc03
  obtain ⟨L₀, hL₀, hc1_L₀, hc2_L₀⟩ := (hsts.2 c₁ c₂ hc12).exists
  obtain ⟨w, hw⟩ : ∃ w : Fin 9, w ∉ L₀ := by
    by_contra hall
    push Not at hall
    have hcard : (Finset.univ : Finset (Fin 9)).card ≤ L₀.card :=
      Finset.card_le_card (fun x _ => hall x)
    rw [Finset.card_univ, Fintype.card_fin, hsts.1 L₀ hL₀] at hcard
    omega
  have hcw : c₁ ≠ w := fun heq => hw (heq ▸ hc1_L₀)
  obtain ⟨B₀, hB₀, hc1_B₀, hw_B₀⟩ := (hsts.2 c₁ w hcw).exists
  have hc2_B₀ : c₂ ∉ B₀ := by
    intro hmem
    have heq : B₀ = L₀ := sts_uniq hsts hc12 hB₀ hc1_B₀ hmem hL₀ hc1_L₀ hc2_L₀
    exact hw (heq ▸ hw_B₀)
  have hdeg : ∀ x : Fin 9, (blocks.filter (fun L => x ∈ L)).card = 4 := by
    intro x
    have := sts_deg hsts x
    omega
  have htot : blocks.card = 12 := by
    have := sts_total_blocks hsts
    omega
  have htouch : ((blocks.erase B₀).filter (fun L => (L ∩ B₀).Nonempty)).card = 9 := by
    simpa using sts_touch_card hsts hB₀ 4 hdeg
  let touchB₀ : Finset (Finset (Fin 9)) :=
    (blocks.erase B₀).filter (fun L => (L ∩ B₀).Nonempty)
  let disj : Finset (Finset (Fin 9)) := (blocks.erase B₀) \ touchB₀
  have hdisj_sub : touchB₀ ⊆ blocks.erase B₀ := Finset.filter_subset _ _
  have hdisj_card : disj.card = 2 := by
    dsimp [disj]
    rw [Finset.card_sdiff_of_subset hdisj_sub, Finset.card_erase_of_mem hB₀, htot, htouch]
  obtain ⟨B₁, B₂, hB12, hdisj_eq⟩ := Finset.card_eq_two.mp hdisj_card
  have hB₁_mem : B₁ ∈ blocks ∧ B₁ ≠ B₀ ∧ ¬ (B₁ ∩ B₀).Nonempty := by
    have hm : B₁ ∈ disj := hdisj_eq ▸ Finset.mem_insert_self B₁ {B₂}
    simp only [disj, touchB₀, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hm
    exact ⟨hm.1.2, hm.1.1, fun hne => hm.2 ⟨hm.1, hne⟩⟩
  have hB₂_mem : B₂ ∈ blocks ∧ B₂ ≠ B₀ ∧ ¬ (B₂ ∩ B₀).Nonempty := by
    have hm : B₂ ∈ disj := hdisj_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂)
    simp only [disj, touchB₀, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hm
    exact ⟨hm.1.2, hm.1.1, fun hne => hm.2 ⟨hm.1, hne⟩⟩
  have hB12_disj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx0 : x ∉ B₀ := fun hx0 => hB₁_mem.2.2 ⟨x, Finset.mem_inter.mpr ⟨hx1, hx0⟩⟩
    let through_x := blocks.filter (fun L => x ∈ L)
    -- Map each y ∈ B₀ to the unique block through x and y; all lie in through_x and outside {B₁, B₂}.
    let f : Fin 9 → Finset (Fin 9) := fun y =>
      if h : x = y then ∅ else (hsts.2 x y h).choose
    have hf_inj : Set.InjOn f B₀ := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hne1 : x ≠ y₁ := fun h => hx0 (h ▸ hy₁)
      have hne2 : x ≠ y₂ := fun h => hx0 (h ▸ hy₂)
      have hs1 := (hsts.2 x y₁ hne1).choose_spec.1
      have hs2 := (hsts.2 x y₂ hne2).choose_spec.1
      have hf1 : f y₁ = (hsts.2 x y₁ hne1).choose := dif_neg hne1
      have hf2 : f y₂ = (hsts.2 x y₂ hne2).choose := dif_neg hne2
      simp only [f, dif_neg hne1, dif_neg hne2] at heq
      by_contra hy12
      have hB0_eq : f y₁ = B₀ := by
        rw [hf1]
        apply sts_uniq hsts hy12 hs1.1 hs1.2.2 _ hB₀ hy₁ hy₂
        rw [heq]
        exact hs2.2.2
      exact hx0 (hB0_eq ▸ (hf1 ▸ hs1.2.1))
    have hf_sub : B₀.image f ⊆ (through_x.erase B₁).erase B₂ := by
      intro L hL
      obtain ⟨y, hyB₀, rfl⟩ := Finset.mem_image.mp hL
      have hne : x ≠ y := fun h => hx0 (h ▸ hyB₀)
      have hs := (hsts.2 x y hne).choose_spec.1
      have hfy_mem : f y ∈ through_x := by
        simp only [f, dif_neg hne, through_x, Finset.mem_filter]
        exact ⟨hs.1, hs.2.1⟩
      have hy_fy : y ∈ f y := by
        simp only [f, dif_neg hne]
        exact hs.2.2
      have hne1 : f y ≠ B₁ := fun h => hB₁_mem.2.2 ⟨y, Finset.mem_inter.mpr ⟨h ▸ hy_fy, hyB₀⟩⟩
      have hne2 : f y ≠ B₂ := fun h => hB₂_mem.2.2 ⟨y, Finset.mem_inter.mpr ⟨h ▸ hy_fy, hyB₀⟩⟩
      exact Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hfy_mem⟩⟩
    have hcard_le := Finset.card_le_card hf_sub
    rw [Finset.card_image_of_injOn hf_inj, hsts.1 B₀ hB₀,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hB12.symm, Finset.mem_filter.mpr ⟨hB₂_mem.1, hx2⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hB₁_mem.1, hx1⟩), hdeg x] at hcard_le
    omega
  have hB01_disj : Disjoint B₀ B₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    exact hB₁_mem.2.2 ⟨x, Finset.mem_inter.mpr ⟨hx1, hx0⟩⟩
  have hB02_disj : Disjoint B₀ B₂ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx2
    exact hB₂_mem.2.2 ⟨x, Finset.mem_inter.mpr ⟨hx2, hx0⟩⟩
  have hunion : B₀ ∪ B₁ ∪ B₂ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hB02_disj, hB12_disj⟩),
      Finset.card_union_of_disjoint hB01_disj,
      hsts.1 B₀ hB₀, hsts.1 B₁ hB₁_mem.1, hsts.1 B₂ hB₂_mem.1, Fintype.card_fin]
  let π : Fin 9 → ZMod 3 := fun x => if x ∈ B₀ then 0 else if x ∈ B₁ then 1 else 2
  have hsum_pi : ∀ L ∈ blocks, ∑ x ∈ L, π x = 0 := by
    intro L hL
    by_cases hL0 : L = B₀
    · rw [hL0]
      have hzero : ∀ x ∈ B₀, π x = 0 := fun x hx => by simp [π, hx]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    · by_cases hL1 : L = B₁
      · rw [hL1]
        have hone : ∀ x ∈ B₁, π x = 1 := fun x hx => by
          have hx0 : x ∉ B₀ := Finset.disjoint_right.mp hB01_disj hx
          simp [π, hx0, hx]
        rw [Finset.sum_congr rfl hone, Finset.sum_const, hsts.1 B₁ hB₁_mem.1]
        decide
      · by_cases hL2 : L = B₂
        · rw [hL2]
          have htwo : ∀ x ∈ B₂, π x = 2 := fun x hx => by
            have hx0 : x ∉ B₀ := Finset.disjoint_right.mp hB02_disj hx
            have hx1 : x ∉ B₁ := Finset.disjoint_right.mp hB12_disj hx
            simp [π, hx0, hx1]
          rw [Finset.sum_congr rfl htwo, Finset.sum_const, hsts.1 B₂ hB₂_mem.1]
          decide
        · have hl0 : (L ∩ B₀).card ≤ 1 := sts_inter_le_one hsts hL hB₀ hL0
          have hl1 : (L ∩ B₁).card ≤ 1 := sts_inter_le_one hsts hL hB₁_mem.1 hL1
          have hl2 : (L ∩ B₂).card ≤ 1 := sts_inter_le_one hsts hL hB₂_mem.1 hL2
          have hpart : L = (L ∩ B₀) ∪ (L ∩ B₁) ∪ (L ∩ B₂) := by
            ext x
            have hxuniv : x ∈ B₀ ∪ B₁ ∪ B₂ := hunion ▸ Finset.mem_univ x
            simp only [Finset.mem_union, Finset.mem_inter] at hxuniv ⊢
            tauto
          have hcard_le : L.card ≤ (L ∩ B₀).card + (L ∩ B₁).card + (L ∩ B₂).card := by
            calc
              L.card = ((L ∩ B₀) ∪ (L ∩ B₁) ∪ (L ∩ B₂)).card := by rw [← hpart]
              _ ≤ ((L ∩ B₀) ∪ (L ∩ B₁)).card + (L ∩ B₂).card := Finset.card_union_le _ _
              _ ≤ (L ∩ B₀).card + (L ∩ B₁).card + (L ∩ B₂).card :=
                  Nat.add_le_add_right (Finset.card_union_le _ _) _
          have hcard_eq : (L ∩ B₀).card = 1 ∧ (L ∩ B₁).card = 1 ∧ (L ∩ B₂).card = 1 := by
            rw [hsts.1 L hL] at hcard_le
            omega
          obtain ⟨x₀, hx0⟩ := Finset.card_eq_one.mp hcard_eq.1
          obtain ⟨x₁, hx1⟩ := Finset.card_eq_one.mp hcard_eq.2.1
          obtain ⟨x₂, hx2⟩ := Finset.card_eq_one.mp hcard_eq.2.2
          have hx0m : x₀ ∈ L ∧ x₀ ∈ B₀ :=
            Finset.mem_inter.mp (hx0 ▸ Finset.mem_singleton_self x₀)
          have hx1m : x₁ ∈ L ∧ x₁ ∈ B₁ :=
            Finset.mem_inter.mp (hx1 ▸ Finset.mem_singleton_self x₁)
          have hx2m : x₂ ∈ L ∧ x₂ ∈ B₂ :=
            Finset.mem_inter.mp (hx2 ▸ Finset.mem_singleton_self x₂)
          have hx01 : x₀ ≠ x₁ := fun h => Finset.disjoint_left.mp hB01_disj hx0m.2 (h ▸ hx1m.2)
          have hx02 : x₀ ≠ x₂ := fun h => Finset.disjoint_left.mp hB02_disj hx0m.2 (h ▸ hx2m.2)
          have hx12 : x₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hB12_disj hx1m.2 (h ▸ hx2m.2)
          have hL_eq : L = {x₀, x₁, x₂} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hx0m.1
              · exact hx1m.1
              · exact hx2m.1
            · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
                hsts.1 L hL]
              · simpa using hx12
              · simp [hx01, hx02]
          rw [hL_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · have h0 : π x₀ = 0 := by simp [π, hx0m.2]
            have h1 : π x₁ = 1 := by
              simp [π, Finset.disjoint_right.mp hB01_disj hx1m.2, hx1m.2]
            have h2 : π x₂ = 2 := by
              simp [π, Finset.disjoint_right.mp hB02_disj hx2m.2,
                Finset.disjoint_right.mp hB12_disj hx2m.2]
            rw [h0, h1, h2]
            decide
          · simpa using hx12
          · simp [hx01, hx02]
  have hv_sum : ∀ {v w₁ w₂ w₃ : Fin 14}
      (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
      (ha₁ : G14.Adj v w₁) (ha₂ : G14.Adj v w₂) (ha₃ : G14.Adj v w₃)
      (hnb : ∀ w : Fin 14, G14.Adj v w → w = w₁ ∨ w = w₂ ∨ w = w₃),
      π (color ⟨s(v, w₁), G14.mem_edgeSet.mpr ha₁⟩) +
        π (color ⟨s(v, w₂), G14.mem_edgeSet.mpr ha₂⟩) +
        π (color ⟨s(v, w₃), G14.mem_edgeSet.mpr ha₃⟩) = 0 := by
    intro v w₁ w₂ w₃ hw₁₂ hw₁₃ hw₂₃ ha₁ ha₂ ha₃ hnb
    obtain ⟨hc12, hc13, hc23, hb⟩ :=
      G14_vertex_block hsts color hcol hw₁₂ hw₁₃ hw₂₃ ha₁ ha₂ ha₃ hnb
    have hs := hsum_pi _ hb
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hs
    · simpa [add_assoc] using hs
    · simpa using hc23
    · simp [hc12, hc13]
  have e0 : π (color ⟨s(0, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(0, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(0, 6), G14.mem_edgeSet.mpr (by decide)⟩) = 0 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 : π (color ⟨s(1, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(1, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(1, 5), G14.mem_edgeSet.mpr (by decide)⟩) = 0 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 : π (color ⟨s(2, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(2, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(2, 5), G14.mem_edgeSet.mpr (by decide)⟩) = 0 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 : π (color ⟨s(3, 1), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(3, 2), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(3, 6), G14.mem_edgeSet.mpr (by decide)⟩) = 0 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e4 : π (color ⟨s(4, 0), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(4, 1), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(4, 2), G14.mem_edgeSet.mpr (by decide)⟩) = 0 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5 : π (color ⟨s(5, 0), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(5, 1), G14.mem_edgeSet.mpr (by decide)⟩) +
      π (color ⟨s(5, 2), G14.mem_edgeSet.mpr (by decide)⟩) = 0 :=
    hv_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [G14_edge_symm color (by decide : G14.Adj 3 1) (by decide)] at e3
  rw [G14_edge_symm color (by decide : G14.Adj 3 2) (by decide)] at e3
  rw [G14_edge_symm color (by decide : G14.Adj 4 0) (by decide)] at e4
  rw [G14_edge_symm color (by decide : G14.Adj 4 1) (by decide)] at e4
  rw [G14_edge_symm color (by decide : G14.Adj 4 2) (by decide)] at e4
  rw [G14_edge_symm color (by decide : G14.Adj 5 0) (by decide)] at e5
  rw [G14_edge_symm color (by decide : G14.Adj 5 1) (by decide)] at e5
  rw [G14_edge_symm color (by decide : G14.Adj 5 2) (by decide)] at e5
  have hpi_eq : π c₁ = π c₂ := by
    have hdiff : π c₁ - π c₂ = 0 := by
      calc
        π c₁ - π c₂ =
          (π (color ⟨s(0, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(0, 5), G14.mem_edgeSet.mpr (by decide)⟩) + π c₁) +
          (π (color ⟨s(1, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(1, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(1, 5), G14.mem_edgeSet.mpr (by decide)⟩)) +
          (π (color ⟨s(2, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(2, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(2, 5), G14.mem_edgeSet.mpr (by decide)⟩)) -
          (π (color ⟨s(1, 3), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(2, 3), G14.mem_edgeSet.mpr (by decide)⟩) + π c₂) -
          (π (color ⟨s(0, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(1, 4), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(2, 4), G14.mem_edgeSet.mpr (by decide)⟩)) -
          (π (color ⟨s(0, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(1, 5), G14.mem_edgeSet.mpr (by decide)⟩) +
            π (color ⟨s(2, 5), G14.mem_edgeSet.mpr (by decide)⟩)) := by ring
        _ = 0 + 0 + 0 - 0 - 0 - 0 := by rw [e0, e1, e2, e3, e4, e5]
        _ = 0 := by decide
    exact sub_eq_zero.mp hdiff
  have hpi1 : π c₁ = 0 := by simp [π, hc1_B₀]
  have hpi2 : π c₂ ≠ 0 := by
    by_cases hc21 : c₂ ∈ B₁
    · simp [π, hc2_B₀, hc21]
    · simp [π, hc2_B₀, hc21]
      decide
  exact hpi2 (hpi_eq.symm.trans hpi1)

end Cases

end OMA.P_opg_universal_steiner_triple_systems_R1_H2

theorem OMA.solution : OMA.R_opg_universal_steiner_triple_systems_R1.H2 := by
  intro n hn
  by_contra! hlt
  have hge3 : 3 ≤ n := OMA.P_opg_universal_steiner_triple_systems_R1_H2.three_le_of_universal hn
  have hn' := hn
  obtain ⟨blocks, hsts, _⟩ := hn'
  have h2 : 2 ∣ n - 1 :=
    ⟨(blocks.filter (fun b => (⟨0, by omega⟩ : Fin n) ∈ b)).card,
      (OMA.P_opg_universal_steiner_triple_systems_R1_H2.sts_deg hsts ⟨0, by omega⟩).symm⟩
  have h6 : 6 ∣ n * (n - 1) :=
    ⟨blocks.card, (OMA.P_opg_universal_steiner_triple_systems_R1_H2.sts_total_blocks hsts).symm⟩
  interval_cases n
  · exact OMA.P_opg_universal_steiner_triple_systems_R1_H2.not_universal_3 hn
  · omega
  · omega
  · omega
  · exact OMA.P_opg_universal_steiner_triple_systems_R1_H2.not_universal_7 hn
  · omega
  · exact OMA.P_opg_universal_steiner_triple_systems_R1_H2.not_universal_9 hn
  · omega
  · omega
  · omega
