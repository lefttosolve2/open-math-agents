import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib

/-!
# The Ramsey number R(3,6)

Any triangle-free 18-vertex graph with no independent 6-set must be 5-regular:
every vertex has degree 4 or 5 (from R(3,5) ≤ 14), and a degree-4 vertex forces
two non-adjacent neighbors of degree 4 whose non-neighborhoods force a 4-set of
shared neighbors, giving 4 ≤ 3. In the 5-regular case, the 12 non-neighbors of v
have distinct masks of size 1 or 2 on N(v) with each element appearing 4 times;
the 3 missing masks partition N(v) as 1+2+2, normalizing to Cariolaro's template,
where five 6-sets force a contradiction.
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.Ramsey36

private lemma exclude_search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (cert : (Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
      (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
      k (List.finRange n)) = false) : G.CliqueFree k := by
  let search := Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
    (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
  have found (j : ℕ) (vs : List (Fin n)) (s : Finset (Fin n)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : search j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) fun w hw => ?_⟩
      obtain ⟨hne', hw⟩ := mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne'.symm, hs.isClique hv hw hne'.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange n) s hs (by simp)
  change search k (List.finRange n) = false at cert
  simp_all

set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
private lemma seventeen_fails : ¬ IsGraphRamsey 17 3 6 := by
  let edge (i j : ℕ) : Bool :=
    match i with
    | 0 => j == 9 || j == 14 || j == 15 || j == 16
    | 1 => j == 7 || j == 11 || j == 13 || j == 16
    | 2 => j == 8 || j == 10 || j == 12 || j == 15
    | 3 => j == 6 || j == 8 || j == 13 || j == 15 || j == 16
    | 4 => j == 5 || j == 7 || j == 12 || j == 14 || j == 16
    | 5 => j == 9 || j == 10 || j == 11 || j == 13
    | 6 => j == 10 || j == 11 || j == 12 || j == 14
    | 7 => j == 9 || j == 10 || j == 15
    | 8 => j == 9 || j == 11 || j == 14
    | 9 => j == 12
    | 10 => j == 16
    | 11 => j == 15
    | 12 => j == 13
    | 13 => j == 14
    | _ => false
  let G : SimpleGraph (Fin 17) :=
    { Adj := fun u v => u ≠ v ∧ edge (min u.val v.val) (max u.val v.val) = true
      symm := ⟨fun {u v} h => ⟨h.1.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ edge (min u.val v.val) (max u.val v.val) = true))
  intro h
  exact h G ⟨exclude_search G 3 rfl, exclude_search Gᶜ 6 rfl⟩

private lemma degree_lt {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : V) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

private lemma enumerate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (s : Finset V) (hn : s.card = n) :
    ∃ f : Fin n ↪ V, univ.map f = s := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin n) (s := s) (by simp [hn])
  exact ⟨f, eq_of_subset_of_card_le
    (fun _ hz => by obtain ⟨i, _, rfl⟩ := mem_map.mp hz; exact hf ⟨i, rfl⟩) (by simp [hn])⟩

private lemma comap_nonneighbors {V : Type*} [DecidableEq V] {k m : ℕ} (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k + 1)) (v : V) (f : Fin m ↪ V)
    (hf : ∀ i, Gᶜ.Adj v (f i)) :
    (G.comap f).CliqueFree 3 ∧ (G.comap f)ᶜ.CliqueFree k := by
  let H := G.comap f
  let e : H ↪g G := Embedding.comap f G
  refine ⟨CliqueFree.comap e.isContained hG, fun t ht => ?_⟩
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact (Embedding.complEquiv e).map_adj_iff.mpr (ht.isClique hi hj fun he => hxy (congrArg f he))
  exact hc _ (hs.insert (a := v) fun w hw => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw; exact hf i)

private lemma nonneighbors_lt {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ}
    (hr : IsGraphRamsey m 3 k) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k + 1)) (v : V) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have ⟨hH, hHc⟩ := comap_nonneighbors G hG hc v f fun i =>
    (Gᶜ.mem_neighborFinset v _).mp (hf ⟨i, rfl⟩)
  exact hr _ ⟨hH, hHc⟩

private lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

private lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

private lemma fourteen_works : IsGraphRamsey 14 3 5 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := nonneighbors_lt nine_works G hG hc 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

private lemma shared_forbids {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 3)
    {a x y : V} (hx : G.Adj a x) (hy : G.Adj a y) : ¬ G.Adj x y := fun h =>
  G.isIndepSet_neighborSet_of_triangleFree hG a hx hy (G.ne_of_adj h) h

private lemma row_degree (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {v a : Fin 18} (ha : a ∈ G.neighborFinset v) :
    (Gᶜ.neighborFinset v ∩ G.neighborFinset a).card = G.degree a - 1 := by
  have hva := (G.mem_neighborFinset v a).mp ha
  have heq : Gᶜ.neighborFinset v ∩ G.neighborFinset a = (G.neighborFinset a).erase v := by
    ext w
    simp only [mem_inter, mem_erase, Gᶜ.mem_neighborFinset, G.mem_neighborFinset]
    exact ⟨fun ⟨⟨hvw, _⟩, haw⟩ => ⟨hvw.symm, haw⟩,
      fun ⟨hwv, haw⟩ => ⟨⟨hwv.symm, shared_forbids G hG hva.symm haw⟩, haw⟩⟩
  rw [heq, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hva.symm), G.card_neighborFinset_eq_degree]

private lemma nonneighbors_deg (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) {v u : Fin 18} (hu : u ∈ Gᶜ.neighborFinset v) :
    (Gᶜ.neighborFinset v).card ≤ 9 + (Gᶜ.neighborFinset v ∩ G.neighborFinset u).card ∧
      (Gᶜ.neighborFinset v ∩ G.neighborFinset u).card ≤ 4 := by
  classical
  set n := (Gᶜ.neighborFinset v).card with hn
  obtain ⟨f, hmap⟩ := enumerate (Gᶜ.neighborFinset v) hn.symm
  have hf (i : Fin n) : f i ∈ Gᶜ.neighborFinset v := by
    rw [← hmap]; exact mem_map_of_mem f (mem_univ i)
  have ⟨hH, hHc⟩ := comap_nonneighbors G hG hc v f fun i =>
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf i)
  obtain ⟨i, _, rfl⟩ := mem_map.mp (hmap.symm ▸ hu)
  have hinter : Gᶜ.neighborFinset v ∩ G.neighborFinset (f i) = ((G.comap f).neighborFinset i).map f := by
    ext w; constructor
    · intro hw
      obtain ⟨hw, hadj⟩ := mem_inter.mp hw
      obtain ⟨j, _, rfl⟩ := mem_map.mp (hmap.symm ▸ hw)
      exact mem_map.mpr ⟨j, ((G.comap f).mem_neighborFinset i j).mpr
        ((G.mem_neighborFinset (f i) (f j)).mp hadj), rfl⟩
    · intro hw
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
      exact mem_inter.mpr ⟨hf j, (G.mem_neighborFinset (f i) (f j)).mpr
        (((G.comap f).mem_neighborFinset i j).mp hj)⟩
  rw [hinter, card_map, (G.comap f).card_neighborFinset_eq_degree]
  have hd := degree_lt (G.comap f) hH hHc i
  have hdc := nonneighbors_lt nine_works (G.comap f) hH hHc i
  rw [(G.comap f).degree_compl, Fintype.card_fin] at hdc
  omega

private lemma neighbor_split (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    {v u : Fin 18} (hu : u ∈ Gᶜ.neighborFinset v) :
    (G.neighborFinset v ∩ G.neighborFinset u).card +
      (Gᶜ.neighborFinset v ∩ G.neighborFinset u).card = G.degree u := by
  have hdisj : Disjoint (G.neighborFinset v ∩ G.neighborFinset u) (Gᶜ.neighborFinset v ∩ G.neighborFinset u) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact ((Gᶜ.mem_neighborFinset v w).mp (mem_inter.mp h2).1).2 ((G.mem_neighborFinset v w).mp (mem_inter.mp h1).1)
  have hsplit : G.neighborFinset u =
      (G.neighborFinset v ∩ G.neighborFinset u) ∪ (Gᶜ.neighborFinset v ∩ G.neighborFinset u) := by
    ext w; simp only [mem_union, mem_inter]
    refine ⟨fun hw => ?_, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h⟩
    by_cases hvw : G.Adj v w
    · exact Or.inl ⟨(G.mem_neighborFinset v w).mpr hvw, hw⟩
    · exact Or.inr ⟨(Gᶜ.mem_neighborFinset v w).mpr
        ⟨by rintro rfl; exact ((Gᶜ.mem_neighborFinset v u).mp hu).2 ((G.mem_neighborFinset u v).mp hw).symm, hvw⟩, hw⟩
  rw [← card_union_of_disjoint hdisj, ← hsplit, G.card_neighborFinset_eq_degree]

private lemma five_regular (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : ∀ v : Fin 18, G.degree v = 5 := by
  have hdeg (x : Fin 18) : 4 ≤ G.degree x ∧ G.degree x ≤ 5 := by
    have hd := degree_lt G hG hc x
    have hdc := nonneighbors_lt fourteen_works G hG hc x
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  intro v
  by_contra hv5
  have hv4 : G.degree v = 4 := by have := hdeg v; omega
  let A := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  have hAc : A.card = 4 := (G.card_neighborFinset_eq_degree v).trans hv4
  have hBc : B.card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv4]
  have hBu {u : Fin 18} (hu : u ∈ B) : (A ∩ G.neighborFinset u).card ≤ 1 := by
    have hnd := (nonneighbors_deg G hG hc hu).1
    have hs := neighbor_split G hu
    have hu5 := (hdeg u).2
    change B.card ≤ 9 + (B ∩ G.neighborFinset u).card at hnd
    change (A ∩ G.neighborFinset u).card + (B ∩ G.neighborFinset u).card = G.degree u at hs
    omega
  have hdouble : ∑ w ∈ A, (G.degree w - 1) ≤ 13 := by
    have hfw (w : Fin 18) : (B ∩ G.neighborFinset w).card = ∑ u ∈ B, if G.Adj w u then 1 else 0 := by
      rw [show B ∩ G.neighborFinset w = B.filter (fun u => G.Adj w u) by
        ext u; simp [G.mem_neighborFinset], card_filter]
    have hfu (u : Fin 18) : (A ∩ G.neighborFinset u).card = ∑ w ∈ A, if G.Adj w u then 1 else 0 := by
      rw [show A ∩ G.neighborFinset u = A.filter (fun w => G.Adj w u) by
        ext w; simp [G.mem_neighborFinset, adj_comm], card_filter]
    calc ∑ w ∈ A, (G.degree w - 1)
        = ∑ w ∈ A, (B ∩ G.neighborFinset w).card := sum_congr rfl fun w hw => (row_degree G hG hw).symm
      _ = ∑ w ∈ A, ∑ u ∈ B, if G.Adj w u then 1 else 0 := sum_congr rfl fun w _ => hfw w
      _ = ∑ u ∈ B, ∑ w ∈ A, if G.Adj w u then 1 else 0 := sum_comm
      _ = ∑ u ∈ B, (A ∩ G.neighborFinset u).card := sum_congr rfl fun u _ => (hfu u).symm
      _ ≤ ∑ _u ∈ B, 1 := sum_le_sum fun u hu => hBu hu
      _ = 13 := by simp [hBc]
  let A4 := A.filter (fun w => G.degree w = 4)
  have hA4 : 2 ≤ A4.card := by
    have hsplit := sum_filter_add_sum_filter_not A (fun w => G.degree w = 4) (fun w => G.degree w - 1)
    have hcs := card_filter_add_card_filter_not (s := A) (fun w => G.degree w = 4)
    have hs1 : ∑ w ∈ A4, (G.degree w - 1) = 3 * A4.card := by
      calc ∑ w ∈ A4, (G.degree w - 1)
          = ∑ _w ∈ A4, 3 := sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
        _ = 3 * A4.card := by simp [mul_comm]
    have hs2 : ∑ w ∈ A.filter (fun w => ¬ G.degree w = 4), (G.degree w - 1) =
        4 * (A.filter (fun w => ¬ G.degree w = 4)).card := by
      calc ∑ w ∈ A.filter (fun w => ¬ G.degree w = 4), (G.degree w - 1)
          = ∑ _w ∈ A.filter (fun w => ¬ G.degree w = 4), 4 :=
            sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; have := hdeg w; omega
        _ = 4 * _ := by simp [mul_comm]
    dsimp [A4] at hs1 ⊢
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := one_lt_card.mp (by omega : 1 < A4.card)
  obtain ⟨hw₁A, hw₁d⟩ := mem_filter.mp hw₁
  obtain ⟨hw₂A, hw₂d⟩ := mem_filter.mp hw₂
  have hvw₁ : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp hw₁A
  have hvw₂ : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp hw₂A
  have hw₁₂ : w₂ ∈ Gᶜ.neighborFinset w₁ :=
    (Gᶜ.mem_neighborFinset w₁ w₂).mpr ⟨hne, shared_forbids G hG hvw₁ hvw₂⟩
  have h4 := (nonneighbors_deg G hG hc hw₁₂).1
  rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hw₁d] at h4
  have hsub : Gᶜ.neighborFinset w₁ ∩ G.neighborFinset w₂ ⊆ (G.neighborFinset w₂).erase v := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun he => ((Gᶜ.mem_neighborFinset w₁ z).mp hz1).2 (he ▸ hvw₁.symm), hz2⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset w₂ v).mpr hvw₂.symm),
    G.card_neighborFinset_eq_degree, hw₂d] at hle
  omega

private def all12 : Finset (Finset (Fin 5)) :=
  univ.filter fun t => t.card = 1 ∨ t.card = 2

private def template : Fin 12 → Finset (Fin 5) :=
  ![{0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 4}, {3, 4}]

private lemma normalize_masks (M : Finset (Finset (Fin 5)))
    (hMsub : M ⊆ all12) (hMc : M.card = 12)
    (hrow : ∀ a : Fin 5, (M.filter (a ∈ ·)).card = 4) :
    ∃ p : Fin 5 ↪ Fin 5, ∀ j : Fin 12, (template j).map p ∈ M := by
  let C := all12 \ M
  have hall : all12.card = 15 := by decide
  have hallr (a : Fin 5) : (all12.filter (a ∈ ·)).card = 5 := by revert a; decide
  have hCc : C.card = 3 := by rw [card_sdiff, inter_eq_left.mpr hMsub, hall, hMc]
  have hCr (a : Fin 5) : (C.filter (a ∈ ·)).card = 1 := by
    have heq : C.filter (a ∈ ·) = all12.filter (a ∈ ·) \ M.filter (a ∈ ·) := by
      ext t; simp only [C, mem_filter, mem_sdiff]; tauto
    have hsub : M.filter (a ∈ ·) ⊆ all12.filter (a ∈ ·) := filter_subset_filter _ hMsub
    rw [heq, card_sdiff, inter_eq_left.mpr hsub, hallr a, hrow a]
  have hCdisj {s t} (hs : s ∈ C) (ht : t ∈ C) (hne : s ≠ t) : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro a has hat
    have hsub : ({s, t} : Finset (Finset (Fin 5))) ⊆ C.filter (a ∈ ·) := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hs, has⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨ht, hat⟩
    have := card_le_card hsub
    rw [card_pair hne, hCr a] at this
    omega
  have hCsum : ∑ t ∈ C, t.card = 5 := by
    have h1 (t : Finset (Fin 5)) : t.card = ∑ a : Fin 5, if a ∈ t then 1 else 0 := by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    calc ∑ t ∈ C, t.card
        = ∑ t ∈ C, ∑ a : Fin 5, if a ∈ t then 1 else 0 := sum_congr rfl fun t _ => h1 t
      _ = ∑ a : Fin 5, ∑ t ∈ C, if a ∈ t then 1 else 0 := sum_comm
      _ = ∑ a : Fin 5, (C.filter (a ∈ ·)).card := sum_congr rfl fun a _ => by rw [card_filter]
      _ = 5 := by simp [hCr]
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, hCeq⟩ := card_eq_three.mp hCc
  have hmemC {t} (ht : t ∈ ({t₁, t₂, t₃} : Finset (Finset (Fin 5)))) : t.card = 1 ∨ t.card = 2 := by
    have := (mem_filter.mp (sdiff_subset (hCeq ▸ ht))).2
    simpa using this
  have hsum3 : t₁.card + t₂.card + t₃.card = 5 := by
    rw [hCeq, sum_insert (by simp [h12, h13]), sum_pair h23, ← add_assoc] at hCsum
    exact hCsum
  have hpat : ∃ s u w : Finset (Fin 5), s ∈ C ∧ u ∈ C ∧ w ∈ C ∧ s ≠ u ∧ s ≠ w ∧ u ≠ w ∧
      s.card = 1 ∧ u.card = 2 ∧ w.card = 2 := by
    have c1 := hmemC (mem_insert_self t₁ _)
    have c2 := hmemC (mem_insert_of_mem (mem_insert_self t₂ _))
    have c3 := hmemC (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self t₃)))
    rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3
    all_goals try omega
    · exact ⟨t₁, t₂, t₃, hCeq ▸ by simp, hCeq ▸ by simp, hCeq ▸ by simp, h12, h13, h23, h1, h2, h3⟩
    · exact ⟨t₂, t₁, t₃, hCeq ▸ by simp, hCeq ▸ by simp, hCeq ▸ by simp, h12.symm, h23, h13, h2, h1, h3⟩
    · exact ⟨t₃, t₁, t₂, hCeq ▸ by simp, hCeq ▸ by simp, hCeq ▸ by simp, h13.symm, h23.symm, h12, h3, h1, h2⟩
  obtain ⟨s, u, w, hsC, huC, hwC, hsu, hsw, huw, hsc, huc, hwc⟩ := hpat
  obtain ⟨x₄, hs⟩ := card_eq_one.mp hsc
  obtain ⟨x₀, x₁, h01, hu⟩ := card_eq_two.mp huc
  obtain ⟨x₂, x₃, h23, hw⟩ := card_eq_two.mp hwc
  have hx4 : x₄ ∈ s := hs ▸ mem_singleton_self x₄
  have hx0 : x₀ ∈ u := hu ▸ mem_insert_self x₀ {x₁}
  have hx1 : x₁ ∈ u := hu ▸ mem_insert_of_mem (mem_singleton_self x₁)
  have hx2 : x₂ ∈ w := hw ▸ mem_insert_self x₂ {x₃}
  have hx3 : x₃ ∈ w := hw ▸ mem_insert_of_mem (mem_singleton_self x₃)
  let vec : Fin 5 → Fin 5 := ![x₀, x₁, x₂, x₃, x₄]
  let grp : Fin 5 → Finset (Fin 5) := ![u, u, w, w, s]
  have hmemv (i : Fin 5) : vec i ∈ grp i := by fin_cases i <;> simp [vec, grp, hx0, hx1, hx2, hx3, hx4]
  have hmemC (i : Fin 5) : grp i ∈ C := by fin_cases i <;> simp [grp, hsC, huC, hwC]
  have hvinj : Function.Injective vec := fun i j hij => by
    by_contra hne
    rcases eq_or_ne (grp i) (grp j) with heq | hd
    · fin_cases i <;> fin_cases j <;> dsimp [grp, vec] at hij heq <;> first
        | exact absurd heq hsu | exact absurd heq hsu.symm
        | exact absurd heq hsw | exact absurd heq hsw.symm
        | exact absurd heq huw | exact absurd heq huw.symm
        | exact absurd hij h01 | exact absurd hij.symm h01
        | exact absurd hij h23 | exact absurd hij.symm h23
        | exact absurd rfl hne
    · exact Finset.disjoint_left.mp (hCdisj (hmemC i) (hmemC j) hd) (hmemv i) (hij ▸ hmemv j)
  let p : Fin 5 ↪ Fin 5 := ⟨vec, hvinj⟩
  have hms : ({4} : Finset (Fin 5)).map p = s := by ext x; simp [p, vec, hs, eq_comm]
  have hmu : ({0, 1} : Finset (Fin 5)).map p = u := by ext x; simp [p, vec, hu, eq_comm]
  have hmw : ({2, 3} : Finset (Fin 5)).map p = w := by ext x; simp [p, vec, hw, eq_comm]
  have hC3 : C = {s, u, w} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simp [insert_subset_iff, hsC, huC, hwC]
    · rw [card_insert_of_notMem (by simp [hsu, hsw]), card_pair huw, hCc]
  refine ⟨p, fun j => ?_⟩
  have hj1 : ((template j).map p).card = 1 ∨ ((template j).map p).card = 2 := by
    rw [card_map]
    exact (by decide : ∀ k : Fin 12, (template k).card = 1 ∨ (template k).card = 2) j
  have hj2 := (by decide : ∀ k : Fin 12, template k ≠ {4} ∧ template k ≠ {0, 1} ∧ template k ≠ {2, 3}) j
  have hjA : (template j).map p ∈ all12 := mem_filter.mpr ⟨mem_univ _, hj1⟩
  by_contra hjM
  have hjC : (template j).map p ∈ C := mem_sdiff.mpr ⟨hjA, hjM⟩
  rw [hC3] at hjC
  rcases mem_insert.mp hjC with h | h
  · exact hj2.1 (map_injective p (h.trans hms.symm))
  rcases mem_insert.mp h with h | h
  · exact hj2.2.1 (map_injective p (h.trans hmu.symm))
  · exact hj2.2.2 (map_injective p ((mem_singleton.mp h).trans hmw.symm))

private def mask17 (j : Fin 17) : Finset (Fin 5) :=
  if h : j.val < 5 then ∅ else template ⟨j.val - 5, by omega⟩

private def blocked (i j : Fin 17) : Bool :=
  decide ((i.val < 5 ∧ j.val < 5) ∨
    (∃ _hi : i.val < 5, 5 ≤ j.val ∧ ⟨i.val, _hi⟩ ∉ mask17 j) ∨
    (5 ≤ i.val ∧ 5 ≤ j.val ∧ ∃ k : Fin 5, k ∈ mask17 i ∧ k ∈ mask17 j))

private lemma edge_in_six {V : Type*} (G : SimpleGraph V) (hc : Gᶜ.CliqueFree 6)
    (f : Fin 17 ↪ V) (s : Finset (Fin 17)) (hs : s.card = 6) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ G.Adj (f i) (f j) := by
  classical
  by_contra! hn
  apply hc (s.map f)
  refine ⟨?_, (card_map ..).trans hs⟩
  intro x hx y hy hne
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne (fun h => hne (congrArg f h)) with h | h
  · exact hn i hi j hj h
  · exact fun ha => hn j hj i hi h ha.symm

private lemma canonical_impossible {V : Type*} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) (f : Fin 17 ↪ V)
    (ha : ∀ i j : Fin 17, i.val < 5 → j.val < 5 → ¬ G.Adj (f i) (f j))
    (hab : ∀ i : Fin 5, ∀ j : Fin 17, 5 ≤ j.val →
      (G.Adj (f ⟨i.val, by omega⟩) (f j) ↔ i ∈ mask17 j)) : False := by
  classical
  have impossible (i j : Fin 17) (h : blocked i j) : ¬ G.Adj (f i) (f j) := by
    simp only [blocked, decide_eq_true_eq] at h
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj, hm⟩ | ⟨hi, hj, k, hki, hkj⟩
    · exact ha i j hi hj
    · exact fun hadj => hm ((hab ⟨i.val, hi⟩ j hj).mp hadj)
    · intro hadj
      exact shared_forbids G ht ((hab k i hi).mpr hki) ((hab k j hj).mpr hkj) hadj
  have forced (s : Finset (Fin 17)) (a b : Fin 17) (hs : s.card = 6)
      (only : ∀ i ∈ s, ∀ j ∈ s, i < j → blocked i j ∨ (i = a ∧ j = b)) :
      G.Adj (f a) (f b) := by
    obtain ⟨i, hi, j, hj, hij, he⟩ := edge_in_six G hc f s hs
    rcases only i hi j hj hij with hn | ⟨rfl, rfl⟩
    · exact (impossible i j hn he).elim
    · exact he
  have e67 := forced {0, 3, 4, 6, 7, 12} 6 7 (by decide +kernel) (by decide +kernel)
  have e68 := forced {0, 2, 4, 6, 8, 13} 6 8 (by decide +kernel) (by decide +kernel)
  have e615 := forced {0, 3, 6, 12, 14, 15} 6 15 (by decide +kernel) (by decide +kernel)
  have e616 := forced {0, 2, 6, 13, 14, 16} 6 16 (by decide +kernel) (by decide +kernel)
  let nbrs : Finset (Fin 17) := {7, 8, 15, 16}
  have adj6 (i : Fin 17) (hi : i ∈ nbrs) : G.Adj (f 6) (f i) := by
    simp only [nbrs, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  let six : Finset (Fin 17) := {0, 1, 7, 8, 15, 16}
  have cases : ∀ i ∈ six, ∀ j ∈ six, i < j → blocked i j ∨
      (i ∈ nbrs ∧ j ∈ nbrs) := by decide +kernel
  obtain ⟨i, hi, j, hj, hij, he⟩ := edge_in_six G hc f six (by decide +kernel)
  rcases cases i hi j hj hij with hn | ⟨hni, hnj⟩
  · exact impossible i j hn he
  · exact shared_forbids G ht (adj6 i hni) (adj6 j hnj) he

private lemma mask_arity (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) (hdeg : ∀ x, G.degree x = 5)
    {v u : Fin 18} (hu : u ∈ Gᶜ.neighborFinset v) :
    (G.neighborFinset v ∩ G.neighborFinset u).card = 1 ∨
      (G.neighborFinset v ∩ G.neighborFinset u).card = 2 := by
  have hB := nonneighbors_deg G hG hc hu
  have hBc : (Gᶜ.neighborFinset v).card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hdeg v]
  have hs := neighbor_split G hu
  have := hdeg u
  omega

private lemma distinct_masks (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) (hdeg : ∀ x, G.degree x = 5) (v : Fin 18) :
    Set.InjOn (fun u => G.neighborFinset v ∩ G.neighborFinset u) (Gᶜ.neighborFinset v) := by
  intro x hx y hy heq
  by_contra hxy
  let A := G.neighborFinset v
  let m u := A ∩ G.neighborFinset u
  change m x = m y at heq
  have hx' := (Gᶜ.mem_neighborFinset v x).mp hx
  have hy' := (Gᶜ.mem_neighborFinset v y).mp hy
  have hadj {u z : Fin 18} (h : z ∈ m u) : G.Adj u z :=
    (G.mem_neighborFinset _ _).mp (mem_inter.mp h).2
  have hA {u z : Fin 18} (h : z ∈ m u) : G.Adj v z :=
    (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
  rcases mask_arity G hG hc hdeg hx with h1 | h2
  · obtain ⟨a, hm⟩ := card_eq_one.mp h1
    have hax : a ∈ m x := by change a ∈ A ∩ G.neighborFinset x; rw [hm]; exact mem_singleton_self a
    have hay : a ∈ m y := heq ▸ hax
    have hsub : Gᶜ.IsNClique 4 (A.erase a) := by
      refine ⟨fun i hi j hj hij => ⟨hij, shared_forbids G hG
        ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hi))
        ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hj))⟩, ?_⟩
      rw [card_erase_of_mem (mem_inter.mp hax).1, G.card_neighborFinset_eq_degree, hdeg v]
    have join {u} (hu : u ∈ Gᶜ.neighborFinset v) (hmu : m u = {a}) :
        ∀ w ∈ A.erase a, Gᶜ.Adj u w := fun w hw => by
      refine ⟨fun he => ((Gᶜ.mem_neighborFinset v u).mp hu).2
          (he ▸ (G.mem_neighborFinset v w).mp (mem_of_mem_erase hw)), fun huw => ?_⟩
      exact (ne_of_mem_erase hw) (mem_singleton.mp (hmu ▸ mem_inter.mpr
        ⟨mem_of_mem_erase hw, (G.mem_neighborFinset _ _).mpr huw⟩))
    apply hc _ ((hsub.insert (join hx hm)).insert (a := y) fun w hw => ?_)
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨fun h => hxy h.symm, shared_forbids G hG (hadj hay).symm (hadj hax).symm⟩
    · exact join hy (heq.symm.trans hm) w hw
  · obtain ⟨a, b, hab, hm⟩ := card_eq_two.mp h2
    have hax : a ∈ m x := by change a ∈ A ∩ G.neighborFinset x; rw [hm]; simp
    have hbx : b ∈ m x := by change b ∈ A ∩ G.neighborFinset x; rw [hm]; simp
    have hay : a ∈ m y := heq ▸ hax
    have hby : b ∈ m y := heq ▸ hbx
    have hcompl : b ∈ Gᶜ.neighborFinset a :=
      (Gᶜ.mem_neighborFinset _ _).mpr ⟨hab, shared_forbids G hG (hA hax) (hA hbx)⟩
    have htwo := mask_arity G hG hc hdeg hcompl
    have hmem {z} (haz : G.Adj z a) (hbz : G.Adj z b) : z ∈ G.neighborFinset a ∩ G.neighborFinset b :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr haz.symm, (G.mem_neighborFinset _ _).mpr hbz.symm⟩
    have hsub : ({v, x, y} : Finset (Fin 18)) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hmem (hA hax) (hA hbx)
      · exact hmem (hadj hax) (hadj hbx)
      · exact hmem (hadj hay) (hadj hby)
    have hle := card_le_card hsub
    rw [card_triple_eq_three_iff.mpr ⟨hx'.1, hy'.1, hxy⟩] at hle
    omega

private lemma regular_impossible (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hdeg : ∀ x, G.degree x = 5) (hc : Gᶜ.CliqueFree 6) : False := by
  classical
  let v : Fin 18 := 0
  let A := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  have hAc : A.card = 5 := (G.card_neighborFinset_eq_degree v).trans (hdeg v)
  have hBc : B.card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hdeg v]
  obtain ⟨f, hfmap⟩ := enumerate A hAc
  have hf (i : Fin 5) : f i ∈ A := by rw [← hfmap]; exact mem_map_of_mem f (mem_univ i)
  have fcover {z} (hz : z ∈ A) : ∃ i, f i = z := by
    obtain ⟨i, _, hi⟩ := mem_map.mp (hfmap.symm ▸ hz); exact ⟨i, hi⟩
  let m (u : Fin 18) : Finset (Fin 5) := univ.filter fun i => G.Adj (f i) u
  have map_m (u : Fin 18) : (m u).map f = A ∩ G.neighborFinset u := by
    ext z; simp only [m, mem_map, mem_filter, mem_univ, true_and, mem_inter, G.mem_neighborFinset]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨hf a, ha.symm⟩
    · rintro ⟨ha, hadj⟩; obtain ⟨a, hae⟩ := fcover ha; exact ⟨a, hae ▸ hadj.symm, hae⟩
  have minj : Set.InjOn m B := fun x hx y hy hxy =>
    distinct_masks G hG hc hdeg v hx hy (by change A ∩ G.neighborFinset x = A ∩ G.neighborFinset y; rw [← map_m, ← map_m, hxy])
  let M : Finset (Finset (Fin 5)) := B.image m
  have hMc : M.card = 12 := (card_image_of_injOn minj).trans hBc
  have hMsub : M ⊆ all12 := by
    intro t ht; obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have := mask_arity G hG hc hdeg hu; rwa [← map_m, card_map] at this
  have hrow (a : Fin 5) : (M.filter (a ∈ ·)).card = 4 := by
    have hfilter : M.filter (a ∈ ·) = (B ∩ G.neighborFinset (f a)).image m := by
      ext t; simp only [M, mem_filter, mem_image, mem_inter, G.mem_neighborFinset]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, ha⟩; exact ⟨u, ⟨hu, by simpa [m] using ha⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hfa⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, by simpa [m] using hfa⟩
    rw [hfilter, card_image_of_injOn (minj.mono inter_subset_left), row_degree G hG (hf a), hdeg (f a)]
  obtain ⟨p, hp⟩ := normalize_masks M hMsub hMc hrow
  have realize (j : Fin 12) : ∃ u ∈ B, m u = (template j).map p := mem_image.mp (hp j)
  choose s hsB hsM using realize
  have sInj : Function.Injective s := fun i j he =>
    (by decide +kernel : Function.Injective template)
      (map_injective p ((hsM i).symm.trans (congrArg m he |>.trans (hsM j))))
  let r := p.trans f
  have ra (i : Fin 5) : G.Adj v (r i) := (G.mem_neighborFinset v _).mp (hf (p i))
  have sb (j : Fin 12) : Gᶜ.Adj v (s j) := (Gᶜ.mem_neighborFinset v _).mp (hsB j)
  let joinFun (i : Fin 17) : Fin 18 := if h : i.val < 5 then r ⟨i.val, h⟩ else s ⟨i.val - 5, by omega⟩
  have joinInj : Function.Injective joinFun := by
    intro i j hij; apply Fin.ext; dsimp [joinFun] at hij
    split_ifs at hij with hi hj hj
    · have e := congrArg (Fin.val (n := 5)) (r.injective hij); dsimp at e; exact e
    · exact ((sb _).2 (hij ▸ ra _)).elim
    · exact ((sb _).2 (hij.symm ▸ ra _)).elim
    · have e := congrArg (Fin.val (n := 12)) (sInj hij); dsimp at e; omega
  let q : Fin 17 ↪ Fin 18 := ⟨joinFun, joinInj⟩
  apply canonical_impossible G hG hc q
  · intro i j hi hj
    change ¬ G.Adj (joinFun i) (joinFun j)
    dsimp [joinFun]; rw [dif_pos hi, dif_pos hj]
    exact shared_forbids G hG (ra _) (ra _)
  · intro i j hj
    have hjnot : ¬ j.val < 5 := by omega
    change G.Adj (joinFun ⟨i.val, by omega⟩) (joinFun j) ↔ i ∈ mask17 j
    dsimp [joinFun, mask17]
    rw [dif_pos (by omega : i.val < 5), dif_neg hjnot, dif_neg hjnot]
    change G.Adj (f (p i)) (s ⟨j.val - 5, by omega⟩) ↔ i ∈ template ⟨j.val - 5, by omega⟩
    have hm : i ∈ template ⟨j.val - 5, by omega⟩ ↔
        p i ∈ (template ⟨j.val - 5, by omega⟩).map p := (mem_map' p).symm
    rw [hm, ← hsM]
    simp [m]

end OMA.Ramsey36

open RamseyNumbers SimpleGraph Finset

theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_three_six := by
  classical
  have upper : IsGraphRamsey 18 3 6 := fun G ⟨tri, ind⟩ =>
    OMA.Ramsey36.regular_impossible G tri (OMA.Ramsey36.five_regular G tri ind) ind
  rw [classicalRamsey_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨upper, fun n hn => ?_⟩
  by_contra! hlt
  have mono : Monotone (fun m => IsGraphRamsey m 3 6) :=
    monotone_nat_of_le_succ fun m => IsGraphRamsey.succ m 3 6
  exact OMA.Ramsey36.seventeen_fails (mono (by omega : n ≤ 17) hn)
