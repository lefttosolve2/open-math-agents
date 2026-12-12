import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-
# An even edge cover for pentagon-heptagon factors

Credit: @chaselario

A heptagon has more vertices than the pentagon, so the perfect matching
has an internal heptagon edge. Triangle-freeness forces that chord to have
cyclic distance three, and forbids any pentagon chord. After rotating the
heptagon to put the chord at zero and three, the five other indices must
match the pentagon bijectively. Rotate and reflect the pentagon to obtain
one of twelve normalized permutations.

For each layout, two explicit even rows cover the eighteen edges with
total cost twenty-four. We use the finite certificate checker and transport
lemma from the ancestor reduction, padding the last two rows by empty sets.
-/

open private edgePairs cycleEdges CheckedRows EvenCover transportRows from
  OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

open Finset SimpleGraph

namespace HeptagonCover

variable {V : Type} {F : SimpleGraph V}

lemma indexCycle {n : ℕ} [NeZero n] {x : V} {p : F.Walk x x}
    (hp : p.IsCycle) (hl : p.length = n) :
    ∃ u : Fin n → V, Function.Injective u ∧
      (∀ i, F.Adj (u i) (u (i+1))) ∧ Set.range u = p.toSubgraph.verts := by
  let u : Fin n → V := fun i => p.getVert i.val
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length - 1 by omega)
      (show j.val ≤ p.length - 1 by omega) hij)
  · intro i
    have ha := p.adj_getVert_succ (i := i.val) (by omega)
    change F.Adj (p.getVert i.val) (p.getVert (i+1).val)
    rcases lt_or_eq_of_le (show i.val+1 ≤ n by omega) with h | h
    · rw [Fin.val_add_one_of_lt' h]
      exact ha
    · have ht : (i+1).val = 0 := by simp [Fin.add_def, h]
      rw [ht, p.getVert_zero]
      rw [h.trans hl.symm, p.getVert_length] at ha
      exact ha
  · ext v
    rw [p.mem_verts_toSubgraph]
    constructor
    · rintro ⟨i, rfl⟩
      exact p.getVert_mem_support _
    · intro hv
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rcases hk.eq_or_lt with rfl | h
      · exact ⟨0, by simp [u]⟩
      · exact ⟨⟨k, by omega⟩, rfl⟩

/-- A matching within a cycle cannot join vertices at distances zero,
one, or two. This excludes pentagon chords, and pins down the possible
heptagon chords up to a rotation. -/
lemma far [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3) (hFG : F ≤ G)
    {n : ℕ} [NeZero n] {u : Fin n → V} (ha : ∀ i, F.Adj (u i) (u (i+1)))
    {i j : Fin n} (hg : G.Adj (u i) (u j)) (hf : ¬F.Adj (u i) (u j)) :
    ¬ (i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i) := by
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact hg.ne rfl
  · exact hf (ha i)
  · exact hf (ha j).symm
  · exact htri _ (is3Clique_triple_iff.mpr ⟨hFG (ha i), hg, hFG (ha (i+1))⟩)
  · exact htri _ (is3Clique_triple_iff.mpr ⟨hFG (ha j), hg.symm, hFG (ha (j+1))⟩)

def free : Fin 5 → Fin 7 := ![1,2,4,5,6]

/-- Seven mates cannot all lie on a pentagon. Normalize an internal
chord of the heptagon to the edge from zero to three. -/
lemma rotate [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    (mate : V → V) (hinv : Function.Involutive mate)
    (hnon : ∀ x, ¬F.Adj x (mate x)) (hG : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a=b)
    (u : Fin 5 → V) (v : Fin 7 → V) (hv : Function.Injective v)
    (hav : ∀ i, F.Adj (v i) (v (i+1))) (hparts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) :
    ∃ w : Fin 7 → V, Function.Injective w ∧ (∀ i, F.Adj (w i) (w (i+1))) ∧
      Set.range w = Set.range v ∧ mate (w 0) = w 3 := by
  have hex : ∃ i j, mate (v i) = v j := by
    by_contra! hn
    have hh (i : Fin 7) : ∃ j, u j = mate (v i) := by
      rcases hparts (mate (v i)) with hl | ⟨j, hj⟩
      · exact hl
      · exact (hn i j hj.symm).elim
    choose f hf using hh
    have hi : Function.Injective f := by
      intro i j e
      apply hv
      apply hinv.injective
      rw [← hf, ← hf, e]
    have h := Fintype.card_le_of_injective f hi
    simp at h
  obtain ⟨i, j, he⟩ := hex
  have hf := hnon (v i)
  rw [he] at hf
  have hFG : F ≤ G := fun _ _ h => (hG _ _).mpr (.inl h)
  have sep := far htri hFG hav ((hG _ _).mpr (.inr he)) hf
  have step : ∀ i j : Fin 7,
      ¬ (i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i) →
      i+3 = j ∨ j+3 = i := by decide
  have chord : ∃ a, mate (v a) = v (a+3) := by
    rcases step i j sep with h | h
    · exact ⟨i, by rw [h, he]⟩
    · exact ⟨j, by rw [h, ← he, hinv]⟩
  obtain ⟨a, ha⟩ := chord
  refine ⟨fun i => v (a+i), fun _ _ e => add_left_cancel (hv e), ?_, ?_, ?_⟩
  · intro i
    simpa only [add_assoc] using hav (a+i)
  · ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k-a, by simp⟩
  · simpa using ha

/-- Every pentagon vertex goes to one of the five remaining slots.
The resulting injection is a bijection, so all five slots go back. -/
lemma slots [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    (mate : V → V) (hinv : Function.Involutive mate)
    (hnon : ∀ x, ¬F.Adj x (mate x)) (hG : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a=b)
    (u : Fin 5 → V) (v : Fin 7 → V) (hu : Function.Injective u)
    (hau : ∀ i, F.Adj (u i) (u (i+1))) (hparts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (hd : Disjoint (Set.range u) (Set.range v)) (hc : mate (v 0) = v 3) :
    ∀ i, ∃ j, mate (v (free i)) = u j := by
  have hFG : F ≤ G := fun _ _ h => (hG _ _).mpr (.inl h)
  have hex (i : Fin 5) : ∃ j, mate (u i) = v (free j) := by
    rcases hparts (mate (u i)) with ⟨j,hj⟩ | ⟨j,hj⟩
    · have hf := hnon (u i)
      rw [← hj] at hf
      have h := far htri hFG hau ((hG _ _).mpr (.inr hj.symm)) hf
      have step : ∀ i j : Fin 5, i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i := by decide
      exact (h (step i j)).elim
    · have neq (t : Fin 7) (e : mate (v t) = v j) : False :=
        Set.disjoint_left.mp hd ⟨i, hinv.injective (hj.symm.trans e.symm)⟩ ⟨t,rfl⟩
      have slots7 : ∀ j : Fin 7, j = 0 ∨ j = 3 ∨ ∃ k, free k = j := by decide
      rcases slots7 j with rfl | rfl | ⟨k,rfl⟩
      · exact (neq 3 (by rw [← hc, hinv])).elim
      · exact (neq 0 hc).elim
      · exact ⟨k,hj.symm⟩
  choose f hf using hex
  have hi : Function.Injective f := by
    intro i j e
    exact hu (hinv.injective (by rw [hf, hf, e]))
  intro i
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hi i
  exact ⟨j, by rw [← hf, hinv]⟩

lemma align (u v : Fin 5 → V) (mate : V → V)
    (hcross : ∀ i, ∃ j, mate (u i) = v j)
    (hv : Function.Injective v) (he : ∀ i, F.Adj (v i) (v (i+1))) :
    ∃ w : Fin 5 → V, Function.Injective w ∧ (∀ i, F.Adj (w i) (w (i+1))) ∧
      Set.range w = Set.range v ∧ ∃ σ : Fin 5 → Fin 5, σ 0 = 0 ∧
        σ 1 ≤ 2 ∧ ∀ i, mate (u i) = w (σ i) := by
  choose f hf using hcross
  let a := f 0
  by_cases h : f 1 - a ≤ 2
  · refine ⟨fun i => v (a+i), fun _ _ e => add_left_cancel (hv e), ?_, ?_,
      fun i => f i - a, sub_self _, h, ?_⟩
    · intro i
      simp only [← add_assoc]
      exact he _
    · ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i-a, by simp⟩
    · intro i
      simp [hf]
  · have h' : ∀ x y : Fin 5, ¬x-y ≤ 2 → y-x ≤ 2 := by decide
    refine ⟨fun i => v (a-i), fun _ _ e => sub_right_injective (hv e), ?_, ?_,
      fun i => a - f i, sub_self _, h' _ _ h, ?_⟩
    · intro i
      have h1 := he (a-(i+1))
      rw [← sub_sub, sub_add_cancel] at h1
      simpa only [← sub_sub] using h1.symm
    · ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨a-i, by simp⟩
    · intro i
      simp [hf]

lemma normalize [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    (mate : V → V) (hinv : Function.Involutive mate)
    (hnon : ∀ x, ¬F.Adj x (mate x)) (hG : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a=b)
    (rs : List (Σ a : V, F.Walk a a))
    (hcyc : ∀ p ∈ rs, p.2.IsCycle)
    (hdis : rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts))
    (hspan : ∀ x, ∃ p ∈ rs, x ∈ p.2.toSubgraph.verts)
    (hrs : rs.map (fun p => p.2.length) = [5,7]) :
    ∃ (u : Fin 5 → V) (v : Fin 7 → V) (σ : Fin 5 → Fin 5),
      Function.Bijective (Fin.append u v) ∧ Function.Injective σ ∧ σ 0 = 0 ∧ σ 1 ≤ 2 ∧
      (∀ i, G.Adj (u i) (u (i+1))) ∧ (∀ i, G.Adj (v i) (v (i+1))) ∧
      G.Adj (v 0) (v 3) ∧ (∀ i, G.Adj (v (free i)) (u (σ i))) := by
  obtain ⟨p, q, rfl⟩ : ∃ p q, rs = [p,q] := by
    obtain _ | ⟨p, _ | ⟨q, _ | ⟨r,t⟩⟩⟩ := rs <;> simp_all
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrs
  obtain ⟨u, hu, hau, hru⟩ := indexCycle (n := 5) (hcyc p (by simp)) hrs.1
  obtain ⟨v, hv, hav, hrv⟩ := indexCycle (n := 7) (hcyc q (by simp)) hrs.2
  have hFG : F ≤ G := fun _ _ h => (hG _ _).mpr (.inl h)
  have hparts (x : V) : x ∈ Set.range u ∨ x ∈ Set.range v := by
    rw [hru, hrv]
    obtain ⟨r, hr, hx⟩ := hspan x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  obtain ⟨w, hw, haw, hrw, hc⟩ := rotate htri mate hinv hnon hG u v hv hav hparts
  have hd : Disjoint (Set.range u) (Set.range w) := by
    rw [hru, hrw, hrv]
    exact (List.pairwise_cons.mp hdis).1 q (by simp)
  rw [← hrw] at hparts
  have hs := slots htri mate hinv hnon hG u w hu hau hparts hd hc
  obtain ⟨z, hz, haz, hrz, σ, h0, h1, hσ⟩ := align (w ∘ free) u mate hs hu hau
  rw [← hrz] at hparts hd
  refine ⟨z, w, σ, ⟨Fin.append_injective_iff.mpr ⟨hz, hw, ?_⟩, ?_⟩, ?_, h0, h1,
    fun i => hFG (haz i), fun i => hFG (haw i), (hG _ _).mpr (.inr hc),
    fun i => (hG _ _).mpr (.inr (hσ i))⟩
  · intro i j e
    exact Set.disjoint_left.mp hd ⟨i, e⟩ ⟨j,rfl⟩
  · intro x
    rcases hparts x with ⟨i, rfl⟩ | ⟨j,rfl⟩
    · exact ⟨Fin.castAdd 7 i, Fin.append_left ..⟩
    · exact ⟨Fin.natAdd 5 j, Fin.append_right ..⟩
  · have hi : ∀ i j, free i = free j → i = j := by decide
    intro i j e
    apply hi
    apply hw
    apply hinv.injective
    change mate ((w ∘ free) i) = mate ((w ∘ free) j)
    rw [hσ,hσ,e]

def layout (σ : Fin 5 → Fin 5) : Finset (Sym2 (Fin 12)) :=
  edgePairs ((Fin.natAdd 5 (0 : Fin 7), Fin.natAdd 5 (3 : Fin 7)) ::
    (((List.finRange 5).flatMap fun i =>
      [ (Fin.castAdd 7 i, Fin.castAdd 7 (i+1)),
        (Fin.natAdd 5 (free i), Fin.castAdd 7 (σ i)) ]) ++
      (List.finRange 7).map fun j => (Fin.natAdd 5 j, Fin.natAdd 5 (j+1))))

def Covered (σ : Fin 5 → Fin 5) : Prop :=
  (layout σ).card = 18 ∧ ∃ rows : Fin 4 → Finset (Sym2 (Fin 12)), CheckedRows (layout σ) rows

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1234 : Covered ![0, 1, 2, 3, 4] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 11, 5, 6, 7, 8, 9, 10, 3, 2, 1],
      cycleEdges [0, 6, 7, 1, 2, 9, 8, 5, 11, 10, 3, 4],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1243 : Covered ![0, 1, 2, 4, 3] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 10, 9, 8, 7, 6, 5, 11, 3, 2, 1],
      cycleEdges [0, 6, 5, 8, 7, 1, 2, 9, 10, 11, 3, 4],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1324 : Covered ![0, 1, 3, 2, 4] := by
  refine ⟨by decide,
    ![cycleEdges [0, 6, 7, 8, 5, 11, 4, 3, 9, 10, 2, 1],
      cycleEdges [0, 4, 11, 10, 2, 3, 9, 8, 5, 6, 7, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1342 : Covered ![0, 1, 3, 4, 2] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 10, 11, 5, 6, 7, 8, 9, 3, 2, 1],
      cycleEdges [0, 6, 5, 8, 7, 1, 2, 11, 10, 9, 3, 4],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1423 : Covered ![0, 1, 4, 2, 3] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 3, 11, 5, 6, 7, 8, 9, 10, 2, 1],
      cycleEdges [0, 6, 5, 8, 7, 1, 2, 3, 11, 10, 9, 4],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1432 : Covered ![0, 1, 4, 3, 2] := by
  refine ⟨by decide,
    ![cycleEdges [0, 6, 7, 8, 5, 11, 10, 9, 4, 3, 2, 1],
      cycleEdges [0, 6, 5, 11, 2, 1, 7, 8, 9, 10, 3, 4],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2134 : Covered ![0, 2, 1, 3, 4] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 11, 5, 6, 7, 8, 9, 10, 3, 2, 1],
      cycleEdges [0, 6, 5, 8, 7, 2, 3, 4, 11, 10, 9, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2143 : Covered ![0, 2, 1, 4, 3] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 10, 9, 8, 7, 6, 5, 11, 3, 2, 1],
      cycleEdges [0, 6, 7, 2, 3, 4, 10, 11, 5, 8, 9, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2314 : Covered ![0, 2, 3, 1, 4] := by
  refine ⟨by decide,
    ![cycleEdges [0, 6, 5, 11, 4, 3, 2, 7, 8, 9, 10, 1],
      cycleEdges [0, 6, 7, 2, 1, 10, 11, 5, 8, 9, 3, 4],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2341 : Covered ![0, 2, 3, 4, 1] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 10, 11, 5, 6, 7, 8, 9, 3, 2, 1],
      cycleEdges [0, 6, 7, 2, 3, 4, 10, 9, 8, 5, 11, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2413 : Covered ![0, 2, 4, 1, 3] := by
  refine ⟨by decide,
    ![cycleEdges [0, 6, 7, 8, 5, 11, 10, 9, 4, 3, 2, 1],
      cycleEdges [0, 4, 9, 8, 5, 6, 7, 2, 3, 11, 10, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2431 : Covered ![0, 2, 4, 3, 1] := by
  refine ⟨by decide,
    ![cycleEdges [0, 6, 7, 8, 5, 11, 10, 9, 4, 3, 2, 1],
      cycleEdges [0, 4, 9, 8, 5, 6, 7, 2, 3, 10, 11, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 5000000 in
lemma all_layouts (σ : Fin 5 → Fin 5) (hσ : Function.Injective σ)
    (h0 : σ 0 = 0) (h1 : σ 1 ≤ 2) : Covered σ := by
  have hne (a b : Fin 5) (hab : a ≠ b) : σ a ≠ σ b := hσ.ne hab
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have h03 := hne 0 3 (by decide)
  have h04 := hne 0 4 (by decide)
  have h12 := hne 1 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have h14 := hne 1 4 (by decide)
  have h23 := hne 2 3 (by decide)
  have h24 := hne 2 4 (by decide)
  have h34 := hne 3 4 (by decide)
  have hx : σ = ![0, 1, 2, 3, 4] ∨
      σ = ![0, 1, 2, 4, 3] ∨
      σ = ![0, 1, 3, 2, 4] ∨
      σ = ![0, 1, 3, 4, 2] ∨
      σ = ![0, 1, 4, 2, 3] ∨
      σ = ![0, 1, 4, 3, 2] ∨
      σ = ![0, 2, 1, 3, 4] ∨
      σ = ![0, 2, 1, 4, 3] ∨
      σ = ![0, 2, 3, 1, 4] ∨
      σ = ![0, 2, 3, 4, 1] ∨
      σ = ![0, 2, 4, 1, 3] ∨
      σ = ![0, 2, 4, 3, 1] := by
    have aux : ∀ a b c d : Fin 5, a ≤ 2 → 0 ≠ a → 0 ≠ b → 0 ≠ c → 0 ≠ d →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ![0, a, b, c, d] = (![0, 1, 2, 3, 4] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 2, 4, 3] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 3, 2, 4] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 3, 4, 2] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 4, 2, 3] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 4, 3, 2] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 1, 3, 4] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 3, 1, 4] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 3, 4, 1] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 4, 1, 3] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 4, 3, 1] : Fin 5 → Fin 5) := by decide
    have he : σ = ![0, σ 1, σ 2, σ 3, σ 4] := by
      funext i
      fin_cases i <;> first | exact h0 | rfl
    rw [h0] at h01 h02 h03 h04
    have h := aux _ _ _ _ h1 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    exact he.symm ▸ h
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case1234
  · exact case1243
  · exact case1324
  · exact case1342
  · exact case1423
  · exact case1432
  · exact case2134
  · exact case2143
  · exact case2314
  · exact case2341
  · exact case2413
  · exact case2431

lemma realize [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : Fin 5 → V} {v : Fin 7 → V} {σ : Fin 5 → Fin 5}
    (hf : Function.Bijective (Fin.append u v)) (hσ : Function.Injective σ)
    (h0 : σ 0 = 0) (h1 : σ 1 ≤ 2)
    (ha : ∀ i, G.Adj (u i) (u (i+1))) (hb : ∀ i, G.Adj (v i) (v (i+1)))
    (hc : G.Adj (v 0) (v 3)) (hm : ∀ i, G.Adj (v (free i)) (u (σ i))) (hreg : ∀ x, G.degree x = 3) :
    EvenCover G := by
  let f : Fin 12 ↪ V := ⟨Fin.append u v, hf.1⟩
  have hv : Fintype.card V = 12 := by
    simpa using Fintype.card_congr (Equiv.ofBijective (Fin.append u v) hf).symm
  have hedge := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, sum_const, card_univ, hv, smul_eq_mul] at hedge
  obtain ⟨hsize, rows, hcheck⟩ := all_layouts σ hσ h0 h1
  refine transportRows G f ?_ hcheck
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [card_map, hsize]; omega)
  intro e he
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp he
  simp only [layout, edgePairs, List.mem_toFinset, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha'
  obtain ⟨p, hp, rfl⟩ := ha'
  change s(Fin.append u v p.1, Fin.append u v p.2) ∈ G.edgeFinset
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rcases hp with rfl | (⟨i, _, rfl | rfl⟩ | ⟨j, _, rfl⟩)
  · simpa only [Fin.append_right] using hc
  · simpa only [Fin.append_left] using ha i
  · simpa only [Fin.append_left, Fin.append_right] using hm i
  · simpa only [Fin.append_right] using hb j

end HeptagonCover

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro V inst dec G F hdec mate rs hcyc hdis hspan _ hmate _ hnon hG htri hreg _ _ hrs
  obtain ⟨u, v, σ, hf, hσ, h0, h1, hu, hv, hc, hm⟩ :=
    HeptagonCover.normalize htri mate hmate hnon hG rs hcyc hdis hspan hrs
  exact HeptagonCover.realize hf hσ h0 h1 hu hv hc hm hreg
