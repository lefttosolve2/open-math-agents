import OMAStatements.S_mo_299707
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A complete proof of the existence part of MO299707.
Gerhard Paseman's source answer299731 (2018) already gives the mathematical
construction and the two-pivot replacement argument; this formalization follows
that proof, with an explicit straight-line embedding and all boundary cases.
It does not claim the minimum number of rewiring moves or a new research result.

An arbitrary present-edge/absent-edge replacement needs at most two legal
pivots. If the edges are disjoint, a cross-edge is either absent (insert it as
an intermediate edge) or present (move it first and restore it second).
Induction on the number of edges outside the target connects any two graphs
of the same size. The target is a subset of the graph consisting of a path,
two vertices joined to every path vertex, and the edge between those two.
For n>=3 it has exactly3n-6 edges.

The actual plane drawing sends0 to(-1,0),1 to(1,0),and k>=2 to(0,k).
The proof verifies injectivity, absence of other vertices on closed edges,
and that distinct closed edges meet only at shared endpoints. Thus it directly
supplies planarity. Fáry's classical straight-line equivalence (1948,
https://acta.bibl.u-szeged.hu/13574/) is background only, not a proof dependency.

Related Lean code inspected: cslib-community/cslib-frontier commit
fa379452fd88e95a99c8af5a695903000e5e3ea1,
CslibFrontier/Computability/Complexity/Problems/NCL/Planar/Planarize.lean,
planarizes constraint-logic diagrams by adding gadgets and vertices; it is a
different theorem and is not imported or reused. Keyword matches in
weklund/mimetic-lab (fixed-graph majority dynamics) and YijunYuan/jh-lean
(path pivot vertices and Menger separators) likewise address different targets.
No first-ever Lean planarization claim is made.
-/

namespace OMA.S_mo_299707

private def edge {n : ℕ} (a b : Fin n) (h : a ≠ b) : Edge n :=
  ⟨s(a, b), by simpa only [Sym2.mk_isDiag_iff] using h⟩

private lemma edge_eq {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    edge a b hab = edge c d hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp [edge, Subtype.ext_iff]

private lemma edge_exists {n : ℕ} (e : Edge n) :
    ∃ a b : Fin n, ∃ h : a ≠ b, e = edge a b h := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using he
    exact ⟨a, b, hab, rfl⟩

private lemma swap_reachable {n : ℕ} (G : Graph n) (e f : Edge n) (he : e ∈ G) (hf : f ∉ G) :
    Relation.ReflTransGen Rewire G (insert f (G.erase e)) := by
  by_cases hshare : ∃ v, v ∈ e.val ∧ v ∈ f.val
  · exact Relation.ReflTransGen.single ⟨e, he, f, hf, hshare, rfl⟩
  rcases edge_exists e with ⟨a, b, hab, rfl⟩
  rcases edge_exists f with ⟨c, d, hcd, rfl⟩
  have hac : a ≠ c := by
    intro h
    apply hshare
    subst c
    exact ⟨a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have hcb : c ≠ b := by
    intro h
    apply hshare
    subst c
    exact ⟨b, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have had : a ≠ d := by
    intro h
    apply hshare
    subst d
    exact ⟨a, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  let k := edge a c hac
  have hke : k ≠ edge a b hab := by
    intro h
    rcases (edge_eq a c a b hac hab).mp h with h | h
    · exact hcb h.2
    · exact hab h.1
  have hkf : k ≠ edge c d hcd := by
    intro h
    rcases (edge_eq a c c d hac hcd).mp h with h | h
    · exact hac h.1
    · exact had h.1
  have hfe : edge c d hcd ≠ edge a b hab := by
    intro h
    exact hf (h ▸ he)
  by_cases hk : k ∈ G
  · have hfirst : Rewire G (insert (edge c d hcd) (G.erase k)) :=
      ⟨k, hk, edge c d hcd, hf,
        ⟨c, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩, rfl⟩
    have he' : edge a b hab ∈ insert (edge c d hcd) (G.erase k) := by
      simp [he, Ne.symm hke]
    have hk' : k ∉ insert (edge c d hcd) (G.erase k) := by simp [hkf]
    have hsecond : Rewire (insert (edge c d hcd) (G.erase k))
        (insert k ((insert (edge c d hcd) (G.erase k)).erase (edge a b hab))) :=
      ⟨edge a b hab, he', k, hk',
        ⟨a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, rfl⟩
    have heq : insert k ((insert (edge c d hcd) (G.erase k)).erase (edge a b hab)) =
        insert (edge c d hcd) (G.erase (edge a b hab)) := by
      apply Finset.ext
      intro z
      by_cases hzk : z = k
      · subst z
        simp [hke, hk]
      by_cases hzf : z = edge c d hcd
      · subst z
        simp [hfe]
      simp [hzk, hzf]
    rw [← heq]
    exact (Relation.ReflTransGen.single hfirst).tail hsecond
  · have hfirst : Rewire G (insert k (G.erase (edge a b hab))) :=
      ⟨edge a b hab, he, k, hk,
        ⟨a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, rfl⟩
    have hf' : edge c d hcd ∉ insert k (G.erase (edge a b hab)) := by
      simp [hf, Ne.symm hkf]
    have hsecond : Rewire (insert k (G.erase (edge a b hab)))
        (insert (edge c d hcd) ((insert k (G.erase (edge a b hab))).erase k)) :=
      ⟨k, Finset.mem_insert_self _ _, edge c d hcd, hf',
        ⟨c, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩, rfl⟩
    have heq : insert (edge c d hcd) ((insert k (G.erase (edge a b hab))).erase k) =
        insert (edge c d hcd) (G.erase (edge a b hab)) := by
      congr 1
      exact Finset.erase_insert (by simp [hk])
    rw [← heq]
    exact (Relation.ReflTransGen.single hfirst).tail hsecond


private abbrev FanIndex (m : ℕ) := Unit ⊕ (Fin (m+1) ⊕ (Fin (m+1) ⊕ Fin m))

private def fanPair (m : ℕ) : FanIndex m → Fin (m+3) × Fin (m+3)
  | .inl _ => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | .inr (.inl i) => (⟨0, by omega⟩, ⟨i.val + 2, by omega⟩)
  | .inr (.inr (.inl i)) => (⟨1, by omega⟩, ⟨i.val + 2, by omega⟩)
  | .inr (.inr (.inr i)) =>
      (⟨i.val + 2, by omega⟩, ⟨i.val + 3, by omega⟩)

private lemma fanPair_lt (m : ℕ) (i : FanIndex m) : (fanPair m i).1 < (fanPair m i).2 := by
  rcases i with _ | i | i | i <;> simp only [fanPair, Fin.lt_def] <;> omega

private lemma fanPair_injective (m : ℕ) : Function.Injective (fanPair m) := by
  intro i j h
  rcases i with _ | i | i | i <;> rcases j with _ | j | j | j
  all_goals simp only [fanPair, Prod.mk.injEq, Fin.mk.injEq] at h
  all_goals try simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff]
  all_goals first | exact Subsingleton.elim _ _ | omega

private def fanEdge (m : ℕ) (i : FanIndex m) : Edge (m+3) :=
  edge (fanPair m i).1 (fanPair m i).2 (ne_of_lt (fanPair_lt m i))

private lemma fanEdge_injective (m : ℕ) : Function.Injective (fanEdge m) := by
  intro i j hij
  rcases (edge_eq _ _ _ _ _ _).mp hij with h | h
  · apply fanPair_injective m
    exact Prod.ext h.1 h.2
  · have hi := fanPair_lt m i
    rw [h.1, h.2] at hi
    exact (lt_asymm hi (fanPair_lt m j)).elim

private def fan (m : ℕ) : Graph (m+3) := Finset.univ.image (fanEdge m)

private lemma fan_card (m : ℕ) : (fan m).card = 3 * m + 3 := by
  rw [fan, Finset.card_image_of_injective _ (fanEdge_injective m)]
  simp [FanIndex]
  omega


private theorem equal_card_reachable {E : Type*} [DecidableEq E]
    (Step : Finset E → Finset E → Prop)
    (swapReach : ∀ (A : Finset E) (e f : E), e ∈ A → f ∉ A →
      Relation.ReflTransGen Step A (insert f (A.erase e)))
    (A B : Finset E) (hcard : A.card = B.card) :
    Relation.ReflTransGen Step A B := by
  have aux : ∀ k : ℕ, ∀ A B : Finset E,
      (A \ B).card = k → A.card = B.card → Relation.ReflTransGen Step A B := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A B hk hcard
      by_cases hAB : A = B
      · subst B
        exact Relation.ReflTransGen.refl
      have hnotAB : ¬ A ⊆ B := fun hs =>
        hAB (Finset.eq_of_subset_of_card_le hs hcard.ge)
      have hnotBA : ¬ B ⊆ A := fun hs =>
        hAB (Finset.eq_of_subset_of_card_le hs hcard.le).symm
      obtain ⟨e, heA, heB⟩ := Finset.not_subset.mp hnotAB
      obtain ⟨f, hfB, hfA⟩ := Finset.not_subset.mp hnotBA
      let C := insert f (A.erase e)
      have hfErase : f ∉ A.erase e := fun hf => hfA (Finset.mem_of_mem_erase hf)
      have hcardC : C.card = B.card := by
        dsimp only [C]
        rw [Finset.card_insert_of_notMem hfErase, Finset.card_erase_add_one heA, hcard]
      have hdiff : C \ B = (A \ B).erase e := by
        ext z
        simp only [C, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hz | hz, hzB⟩
          · subst z
            exact False.elim (hzB hfB)
          · exact ⟨hz.1, hz.2, hzB⟩
        · rintro ⟨hze, hzA, hzB⟩
          exact ⟨Or.inr ⟨hze, hzA⟩, hzB⟩
      have hsmall : (C \ B).card < k := by
        rw [hdiff, ← hk]
        exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨heA, heB⟩)
      exact (swapReach A e f heA hfA).trans (ih _ hsmall C B rfl hcardC)
  exact aux _ A B rfl hcard


private lemma cardinal_reachable {n : ℕ} (G H : Graph n) (h : G.card = H.card) :
    Relation.ReflTransGen Rewire G H :=
  equal_card_reachable Rewire (fun A e f he hf => swap_reachable A e f he hf) G H h

private lemma drawing_mono {n : ℕ} {G H : Graph n} {p : Fin n → ℝ × ℝ}
    (hsub : H ⊆ G) (hp : ProperDrawing G p) : ProperDrawing H p := by
  have hadj : ∀ a b, Adjacent H a b → Adjacent G a b := by
    rintro a b ⟨e, he, hab⟩
    exact ⟨e, hsub he, hab⟩
  exact ⟨hp.1, fun a b h => hp.2.1 a b (hadj a b h),
    fun a b c d h1 h2 => hp.2.2 a b c d (hadj a b h1) (hadj c d h2)⟩

private lemma empty_drawing (n : ℕ) : ∃ p : Fin n → ℝ × ℝ, ProperDrawing (∅ : Graph n) p := by
  refine ⟨fun i => ((i.val : ℝ), 0), ?_, ?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    have h := congrArg Prod.fst hab
    dsimp at h
    exact_mod_cast h
  · rintro a b ⟨e, he, _⟩
    simp at he
  · rintro a b c d ⟨e, he, _⟩
    simp at he

private lemma fan_subset_card (m k : ℕ) (hk : k ≤ 3 * m + 3) :
    ∃ H : Graph (m+3), H ⊆ fan m ∧ H.card = k := by
  apply Finset.exists_subset_card_eq
  rwa [fan_card]


namespace Geometry


private def position (a : ℕ) : ℝ × ℝ :=
  if a = 0 then (-1, 0) else if a = 1 then (1, 0) else (0, (a : ℝ))

private def fanAdj (a b : ℕ) : Prop :=
  (a < b ∧ (a = 0 ∨ a = 1 ∨ b = a + 1)) ∨
    (b < a ∧ (b = 0 ∨ b = 1 ∨ a = b + 1))

private lemma position_zero : position 0 = (-1, 0) := by simp [position]
private lemma position_one : position 1 = (1, 0) := by simp [position]
private lemma position_large {a : ℕ} (ha : 2 ≤ a) : position a = (0, (a : ℝ)) := by
  simp [position, show a ≠ 0 by omega, show a ≠ 1 by omega]

private lemma position_injective : Function.Injective position := by
  intro a b h
  by_cases ha0 : a = 0
  · subst a
    by_cases hb0 : b = 0
    · exact hb0.symm
    by_cases hb1 : b = 1
    · subst b; norm_num [position] at h
    · have hb : 2 ≤ b := by omega
      rw [position_zero, position_large hb] at h
      have := congrArg Prod.fst h
      norm_num at this
  by_cases ha1 : a = 1
  · subst a
    by_cases hb0 : b = 0
    · subst b; norm_num [position] at h
    by_cases hb1 : b = 1
    · exact hb1.symm
    · have hb : 2 ≤ b := by omega
      rw [position_one, position_large hb] at h
      have := congrArg Prod.fst h
      norm_num at this
  have ha : 2 ≤ a := by omega
  by_cases hb0 : b = 0
  · subst b
    rw [position_large ha, position_zero] at h
    have := congrArg Prod.fst h
    norm_num at this
  by_cases hb1 : b = 1
  · subst b
    rw [position_large ha, position_one] at h
    have := congrArg Prod.fst h
    norm_num at this
  have hb : 2 ≤ b := by omega
  rw [position_large ha, position_large hb] at h
  have heq : (a : ℝ) = b := congrArg Prod.snd h
  exact_mod_cast heq

private lemma segment_coordinates {p q x : ℝ × ℝ} (h : x ∈ segment ℝ p q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      x.1 = (1 - t) * p.1 + t * q.1 ∧
      x.2 = (1 - t) * p.2 + t * q.2 := by
  rw [segment_eq_image] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.1, ht.2, by simp, by simp⟩

private def BaseData (x : ℝ × ℝ) : Prop := -1 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.2 = 0
private def LeftData (k : ℕ) (x : ℝ × ℝ) : Prop :=
  -1 ≤ x.1 ∧ x.1 ≤ 0 ∧ x.2 = (x.1 + 1) * (k : ℝ)
private def RightData (k : ℕ) (x : ℝ × ℝ) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.2 = (1 - x.1) * (k : ℝ)
private def SpineData (k : ℕ) (x : ℝ × ℝ) : Prop :=
  x.1 = 0 ∧ (k : ℝ) ≤ x.2 ∧ x.2 ≤ (k : ℝ) + 1

private lemma base_data {x : ℝ × ℝ} (h : x ∈ segment ℝ (position 0) (position 1)) :
    BaseData x := by
  obtain ⟨t, ht0, ht1, hx, hy⟩ := segment_coordinates h
  simp only [position_zero, position_one] at hx hy
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma left_data {k : ℕ} (hk : 2 ≤ k) {x : ℝ × ℝ}
    (h : x ∈ segment ℝ (position 0) (position k)) : LeftData k x := by
  obtain ⟨t, ht0, ht1, hx, hy⟩ := segment_coordinates h
  rw [position_zero, position_large hk] at hx hy
  dsimp at hx hy
  exact ⟨by linarith, by linarith, by nlinarith⟩

private lemma right_data {k : ℕ} (hk : 2 ≤ k) {x : ℝ × ℝ}
    (h : x ∈ segment ℝ (position 1) (position k)) : RightData k x := by
  obtain ⟨t, ht0, ht1, hx, hy⟩ := segment_coordinates h
  rw [position_one, position_large hk] at hx hy
  dsimp at hx hy
  exact ⟨by linarith, by linarith, by nlinarith⟩

private lemma spine_data {k : ℕ} (hk : 2 ≤ k) {x : ℝ × ℝ}
    (h : x ∈ segment ℝ (position k) (position (k + 1))) : SpineData k x := by
  obtain ⟨t, ht0, ht1, hx, hy⟩ := segment_coordinates h
  rw [position_large hk, position_large (show 2 ≤ k + 1 by omega)] at hx hy
  dsimp at hx hy
  push_cast at hy
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

private lemma vertex_base {v : ℕ} (h : BaseData (position v)) : v = 0 ∨ v = 1 := by
  by_cases h0 : v = 0
  · exact Or.inl h0
  by_cases h1 : v = 1
  · exact Or.inr h1
  have hv : 2 ≤ v := by omega
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  rw [position_large hv] at h
  dsimp [BaseData] at h
  linarith [h.2.2]

private lemma vertex_left {k v : ℕ} (_hk : 2 ≤ k) (h : LeftData k (position v)) :
    v = 0 ∨ v = k := by
  by_cases h0 : v = 0
  · exact Or.inl h0
  by_cases h1 : v = 1
  · subst v
    rw [position_one] at h
    norm_num [LeftData] at h
  have hv : 2 ≤ v := by omega
  rw [position_large hv] at h
  have heq : (v : ℝ) = k := by simpa [LeftData] using h.2.2
  right
  exact_mod_cast heq

private lemma vertex_right {k v : ℕ} (_hk : 2 ≤ k) (h : RightData k (position v)) :
    v = 1 ∨ v = k := by
  by_cases h1 : v = 1
  · exact Or.inl h1
  by_cases h0 : v = 0
  · subst v
    rw [position_zero] at h
    norm_num [RightData] at h
  have hv : 2 ≤ v := by omega
  rw [position_large hv] at h
  have heq : (v : ℝ) = k := by simpa [RightData] using h.2.2
  right
  exact_mod_cast heq

private lemma vertex_spine {k v : ℕ} (_hk : 2 ≤ k) (h : SpineData k (position v)) :
    v = k ∨ v = k + 1 := by
  by_cases h0 : v = 0
  · subst v
    rw [position_zero] at h
    norm_num [SpineData] at h
  by_cases h1 : v = 1
  · subst v
    rw [position_one] at h
    norm_num [SpineData] at h
  have hv : 2 ≤ v := by omega
  rw [position_large hv] at h
  have hleR : (k : ℝ) ≤ v := h.2.1
  have hgeR : (v : ℝ) ≤ (k : ℝ) + 1 := h.2.2
  have hle : k ≤ v := by exact_mod_cast hleR
  have hge : v ≤ k + 1 := by exact_mod_cast hgeR
  omega

private lemma ascending_cases {a b : ℕ} (h : a < b ∧ (a = 0 ∨ a = 1 ∨ b = a + 1)) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ 2 ≤ b) ∨
      (a = 1 ∧ 2 ≤ b) ∨ (2 ≤ a ∧ b = a + 1) := by omega

private lemma vertex_ascending {a b v : ℕ}
    (h : a < b ∧ (a = 0 ∨ a = 1 ∨ b = a + 1))
    (hx : position v ∈ segment ℝ (position a) (position b)) : v = a ∨ v = b := by
  rcases ascending_cases h with ⟨rfl, rfl⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨hk, rfl⟩
  · exact vertex_base (base_data hx)
  · exact vertex_left hk (left_data hk hx)
  · exact vertex_right hk (right_data hk hx)
  · exact vertex_spine hk (spine_data hk hx)

private lemma vertex_on_segment {a b : ℕ} (hab : fanAdj a b) (v : ℕ)
    (hx : position v ∈ segment ℝ (position a) (position b)) : v = a ∨ v = b := by
  rcases hab with hab | hba
  · exact vertex_ascending hab hx
  · exact (vertex_ascending hba (by simpa only [segment_symm] using hx)).symm


private lemma base_left {k : ℕ} (hk : 2 ≤ k) {x : ℝ × ℝ}
    (hb : BaseData x) (hl : LeftData k x) : x = position 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hm : (x.1 + 1) * (k : ℝ) = 0 := hl.2.2.symm.trans hb.2.2
  have hx : x.1 = -1 := by
    have := (mul_eq_zero.mp hm).resolve_right hk0
    linarith
  rw [position_zero]
  exact Prod.ext hx hb.2.2

private lemma base_right {k : ℕ} (hk : 2 ≤ k) {x : ℝ × ℝ}
    (hb : BaseData x) (hr : RightData k x) : x = position 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hm : (1 - x.1) * (k : ℝ) = 0 := hr.2.2.symm.trans hb.2.2
  have hx : x.1 = 1 := by
    have := (mul_eq_zero.mp hm).resolve_right hk0
    linarith
  rw [position_one]
  exact Prod.ext hx hb.2.2

private lemma base_spine {k : ℕ} (hk : 2 ≤ k) {x : ℝ × ℝ}
    (hb : BaseData x) (hs : SpineData k x) : False := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [hb.2.2, hs.2.1]

private lemma left_left {k l : ℕ} {x : ℝ × ℝ}
    (hk : LeftData k x) (hl : LeftData l x) : k = l ∨ x = position 0 := by
  have hm : (x.1 + 1) * ((k : ℝ) - l) = 0 := by nlinarith [hk.2.2, hl.2.2]
  rcases mul_eq_zero.mp hm with hx | hkl
  · right
    rw [position_zero]
    exact Prod.ext (by linarith) (by rw [hk.2.2, hx, zero_mul])
  · left
    have heq : (k : ℝ) = l := sub_eq_zero.mp hkl
    exact_mod_cast heq

private lemma right_right {k l : ℕ} {x : ℝ × ℝ}
    (hk : RightData k x) (hl : RightData l x) : k = l ∨ x = position 1 := by
  have hm : (1 - x.1) * ((k : ℝ) - l) = 0 := by nlinarith [hk.2.2, hl.2.2]
  rcases mul_eq_zero.mp hm with hx | hkl
  · right
    rw [position_one]
    exact Prod.ext (by linarith) (by rw [hk.2.2, hx, zero_mul])
  · left
    have heq : (k : ℝ) = l := sub_eq_zero.mp hkl
    exact_mod_cast heq

private lemma left_right {k l : ℕ} (hk : 2 ≤ k) {x : ℝ × ℝ}
    (hleft : LeftData k x) (hright : RightData l x) : k = l ∧ x = position k := by
  have hx : x.1 = 0 := le_antisymm hleft.2.1 hright.1
  have hy : x.2 = k := by simpa only [hx, zero_add, one_mul] using hleft.2.2
  have hy' : x.2 = l := by simpa only [hx, sub_zero, one_mul] using hright.2.2
  constructor
  · have heq : (k : ℝ) = l := hy.symm.trans hy'
    exact_mod_cast heq
  · rw [position_large hk]
    exact Prod.ext hx hy

private lemma left_spine {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {x : ℝ × ℝ}
    (hleft : LeftData k x) (hspine : SpineData l x) :
    (k = l ∨ k = l + 1) ∧ x = position k := by
  have hx : x.1 = 0 := hspine.1
  have hy : x.2 = k := by simpa only [hx, zero_add, one_mul] using hleft.2.2
  have heq : x = position k := by rw [position_large hk]; exact Prod.ext hx hy
  exact ⟨vertex_spine hl (heq ▸ hspine), heq⟩

private lemma right_spine {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {x : ℝ × ℝ}
    (hright : RightData k x) (hspine : SpineData l x) :
    (k = l ∨ k = l + 1) ∧ x = position k := by
  have hx : x.1 = 0 := hspine.1
  have hy : x.2 = k := by simpa only [hx, sub_zero, one_mul] using hright.2.2
  have heq : x = position k := by rw [position_large hk]; exact Prod.ext hx hy
  exact ⟨vertex_spine hl (heq ▸ hspine), heq⟩

private lemma spine_spine {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {x : ℝ × ℝ}
    (hfirst : SpineData k x) (hsecond : SpineData l x) :
    k = l ∨ (k + 1 = l ∧ x = position l) ∨ (l + 1 = k ∧ x = position k) := by
  rcases lt_trichotomy k l with hlt | heq | hgt
  · have hle : (k : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt hlt
    have heq : (k : ℝ) + 1 = l := by linarith [hfirst.2.2, hsecond.2.1]
    right; left
    refine ⟨by exact_mod_cast heq, ?_⟩
    rw [position_large hl]
    exact Prod.ext hfirst.1 (by linarith [hfirst.2.2, hsecond.2.1])
  · exact Or.inl heq
  · have hle : (l : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hgt
    have heq : (l : ℝ) + 1 = k := by linarith [hfirst.2.1, hsecond.2.2]
    right; right
    refine ⟨by exact_mod_cast heq, ?_⟩
    rw [position_large hk]
    exact Prod.ext hfirst.1 (by linarith [hfirst.2.1, hsecond.2.2])

private lemma intersection_ascending {a b c d : ℕ}
    (hab : a < b ∧ (a = 0 ∨ a = 1 ∨ b = a + 1))
    (hcd : c < d ∧ (c = 0 ∨ c = 1 ∨ d = c + 1))
    (hne : s(a, b) ≠ s(c, d)) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (position a) (position b))
    (hy : x ∈ segment ℝ (position c) (position d)) :
    ∃ v : ℕ, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = position v := by
  rcases ascending_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;>
    rcases ascending_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨hc, rfl⟩
  · exact (hne rfl).elim
  · exact ⟨0, Or.inl rfl, Or.inl rfl, base_left hd (base_data hx) (left_data hd hy)⟩
  · exact ⟨1, Or.inr rfl, Or.inl rfl, base_right hd (base_data hx) (right_data hd hy)⟩
  · exact (base_spine hc (base_data hx) (spine_data hc hy)).elim
  · exact ⟨0, Or.inl rfl, Or.inl rfl, base_left hb (base_data hy) (left_data hb hx)⟩
  · rcases left_left (left_data hb hx) (left_data hd hy) with hbd | hx0
    · subst d; exact (hne rfl).elim
    · exact ⟨0, Or.inl rfl, Or.inl rfl, hx0⟩
  · obtain ⟨hbd, hxb⟩ := left_right hb (left_data hb hx) (right_data hd hy)
    exact ⟨b, Or.inr rfl, Or.inr hbd, hxb⟩
  · obtain ⟨hbc, hxb⟩ := left_spine hb hc (left_data hb hx) (spine_data hc hy)
    exact ⟨b, Or.inr rfl, hbc, hxb⟩
  · exact ⟨1, Or.inl rfl, Or.inr rfl, base_right hb (base_data hy) (right_data hb hx)⟩
  · obtain ⟨hdb, hxd⟩ := left_right hd (left_data hd hy) (right_data hb hx)
    exact ⟨d, Or.inr hdb, Or.inr rfl, hxd⟩
  · rcases right_right (right_data hb hx) (right_data hd hy) with hbd | hx1
    · subst d; exact (hne rfl).elim
    · exact ⟨1, Or.inl rfl, Or.inl rfl, hx1⟩
  · obtain ⟨hbc, hxb⟩ := right_spine hb hc (right_data hb hx) (spine_data hc hy)
    exact ⟨b, Or.inr rfl, hbc, hxb⟩
  · exact (base_spine ha (base_data hy) (spine_data ha hx)).elim
  · obtain ⟨hda, hxd⟩ := left_spine hd ha (left_data hd hy) (spine_data ha hx)
    exact ⟨d, hda, Or.inr rfl, hxd⟩
  · obtain ⟨hda, hxd⟩ := right_spine hd ha (right_data hd hy) (spine_data ha hx)
    exact ⟨d, hda, Or.inr rfl, hxd⟩
  · rcases spine_spine ha hc (spine_data ha hx) (spine_data hc hy) with hac | ⟨hac, hxc⟩ | ⟨hca, hxa⟩
    · subst c; exact (hne rfl).elim
    · exact ⟨c, Or.inr hac.symm, Or.inl rfl, hxc⟩
    · exact ⟨a, Or.inl rfl, Or.inr hca.symm, hxa⟩

private lemma segments_intersect {a b c d : ℕ}
    (hab : fanAdj a b) (hcd : fanAdj c d) (hne : s(a, b) ≠ s(c, d))
    (x : ℝ × ℝ) (hx : x ∈ segment ℝ (position a) (position b))
    (hy : x ∈ segment ℝ (position c) (position d)) :
    ∃ v : ℕ, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = position v := by
  rcases hab with hab | hba <;> rcases hcd with hcd | hdc
  · exact intersection_ascending hab hcd hne hx hy
  · have hne' : s(a, b) ≠ s(d, c) := fun h => hne (h.trans Sym2.eq_swap)
    obtain ⟨v, hvab, hvdc, hxv⟩ := intersection_ascending hab hdc hne' hx
      (by simpa only [segment_symm] using hy)
    exact ⟨v, hvab, hvdc.symm, hxv⟩
  · have hne' : s(b, a) ≠ s(c, d) := fun h => hne (Sym2.eq_swap.trans h)
    obtain ⟨v, hvba, hvcd, hxv⟩ := intersection_ascending hba hcd hne'
      (by simpa only [segment_symm] using hx) hy
    exact ⟨v, hvba.symm, hvcd, hxv⟩
  · have hne' : s(b, a) ≠ s(d, c) := fun h => hne (Sym2.eq_swap.trans (h.trans Sym2.eq_swap))
    obtain ⟨v, hvba, hvdc, hxv⟩ := intersection_ascending hba hdc hne'
      (by simpa only [segment_symm] using hx) (by simpa only [segment_symm] using hy)
    exact ⟨v, hvba.symm, hvdc.symm, hxv⟩


end Geometry

private lemma fan_adjacent (m : ℕ) {a b : Fin (m+3)} (h : Adjacent (fan m) a b) :
    Geometry.fanAdj a.val b.val := by
  rcases h with ⟨e, he, hab⟩
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  have hcan : (fanPair m i).1.val < (fanPair m i).2.val ∧
      ((fanPair m i).1.val = 0 ∨ (fanPair m i).1.val = 1 ∨
        (fanPair m i).2.val = (fanPair m i).1.val + 1) := by
    refine ⟨fanPair_lt m i, ?_⟩
    rcases i with _ | i | i | i
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  change s((fanPair m i).1, (fanPair m i).2) = s(a, b) at hab
  rcases Sym2.eq_iff.mp hab with hab | hba
  · rw [hab.1, hab.2] at hcan
    exact Or.inl hcan
  · rw [hba.1, hba.2] at hcan
    exact Or.inr hcan

private lemma fan_drawing (m : ℕ) :
    ProperDrawing (fan m) (fun v => Geometry.position v.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    exact Fin.ext (Geometry.position_injective h)
  · intro a b hab v hv
    rcases Geometry.vertex_on_segment (fan_adjacent m hab) v.val hv with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · intro a b c d hab hcd hne x hx hy
    have hneNat : s(a.val, b.val) ≠ s(c.val, d.val) := by
      intro h
      apply hne
      exact (Sym2.map.injective Fin.val_injective) h
    obtain ⟨v, hvab, hvcd, hxv⟩ :=
      Geometry.segments_intersect (fan_adjacent m hab) (fan_adjacent m hcd) hneNat x hx hy
    have hvlt : v < m+3 := by rcases hvab with h | h <;> subst v <;> omega
    refine ⟨⟨v, hvlt⟩, ?_, ?_, hxv⟩
    · exact hvab.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
    · exact hvcd.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))

private lemma planarization : ∀ (n : ℕ) (G : Graph n), G.card + 6 ≤ 3 * n →
    ∃ H : Graph n, H.card = G.card ∧ Relation.ReflTransGen Rewire G H ∧
      ∃ p : Fin n → ℝ × ℝ, ProperDrawing H p := by
  intro n G hcard
  by_cases hn : n ≤ 2
  · have hG : G = ∅ := Finset.card_eq_zero.mp (by omega)
    subst G
    exact ⟨∅, rfl, Relation.ReflTransGen.refl, empty_drawing n⟩
  have hn3 : 3 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n-3, by omega⟩
  have hk : G.card ≤ 3 * m + 3 := by omega
  obtain ⟨H, hsub, hH⟩ := fan_subset_card m G.card hk
  exact ⟨H, hH, cardinal_reachable G H hH.symm,
    fun v => Geometry.position v.val, drawing_mono hsub (fan_drawing m)⟩

end OMA.S_mo_299707

theorem OMA.solution : type_of% @OMA.S_mo_299707.main :=
  OMA.S_mo_299707.planarization
