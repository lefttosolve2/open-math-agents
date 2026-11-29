import OMAStatements.S_mo_224391

open OMA.S_mo_224391


namespace GridProof60

abbrev Cell := ℕ × ℕ

-- Label the original blocks with positive coordinates, and shift the other tiling.
private def tile (p : Cell) : Cell := (p.1 / 2 + 1, p.2 / 2 + 1)
private def shifted (p : Cell) : Cell := ((p.1 + 1) / 2, (p.2 + 1) / 2)
private def foot (p : Cell) : Finset Cell :=
  {(p.1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}
private def covered (U : Finset Cell) : Finset Cell := (U.image shifted).biUnion foot

set_option maxHeartbeats 4000000 in
private theorem adj_arith {p q : Cell} (h : grid.Adj p q) :
    (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
    (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  have hrel := h.2
  omega

set_option maxHeartbeats 4000000 in
private theorem same_tile_or_shift {p q : Cell} (h : grid.Adj p q) :
    tile p = tile q ∨ shifted p = shifted q := by
  have h' := adj_arith h
  simp only [tile, shifted, Prod.mk.injEq]
  omega

set_option maxHeartbeats 4000000 in
private theorem shift_near {p q : Cell} (h : grid.Adj p q) :
    shifted p = shifted q ∨
    ((shifted p).1 = (shifted q).1 ∧ (shifted p).2 + 1 = (shifted q).2) ∨
    ((shifted p).1 = (shifted q).1 ∧ (shifted q).2 + 1 = (shifted p).2) ∨
    ((shifted p).2 = (shifted q).2 ∧ (shifted p).1 + 1 = (shifted q).1) ∨
    ((shifted p).2 = (shifted q).2 ∧ (shifted q).1 + 1 = (shifted p).1) := by
  have h' := adj_arith h
  simp only [shifted, Prod.mk.injEq]
  omega

set_option maxHeartbeats 4000000 in
private theorem tile_mem_foot (p : Cell) : tile p ∈ foot (shifted p) := by
  simp only [tile, shifted, foot, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

set_option maxHeartbeats 4000000 in
private theorem foot_step (u v : Cell)
    (h : u = v ∨ (u.1 = v.1 ∧ u.2 + 1 = v.2) ∨
      (u.1 = v.1 ∧ v.2 + 1 = u.2) ∨
      (u.2 = v.2 ∧ u.1 + 1 = v.1) ∨
      (u.2 = v.2 ∧ v.1 + 1 = u.1)) :
    ∃ E : Finset Cell, E.card ≤ 2 ∧ foot v ⊆ foot u ∪ E := by
  rcases h with he | he | he | he | he
  · subst v
    exact ⟨∅, by simp, by simp⟩
  · refine ⟨{(v.1, v.2 + 1), (v.1 + 1, v.2 + 1)}, Finset.card_le_two, ?_⟩
    rintro ⟨x,y⟩ hx
    simp only [foot, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Prod.mk.injEq] at hx ⊢
    omega
  · refine ⟨{(v.1, v.2), (v.1 + 1, v.2)}, Finset.card_le_two, ?_⟩
    rintro ⟨x,y⟩ hx
    simp only [foot, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Prod.mk.injEq] at hx ⊢
    omega
  · refine ⟨{(v.1 + 1, v.2), (v.1 + 1, v.2 + 1)}, Finset.card_le_two, ?_⟩
    rintro ⟨x,y⟩ hx
    simp only [foot, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Prod.mk.injEq] at hx ⊢
    omega
  · refine ⟨{(v.1, v.2), (v.1, v.2 + 1)}, Finset.card_le_two, ?_⟩
    rintro ⟨x,y⟩ hx
    simp only [foot, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Prod.mk.injEq] at hx ⊢
    omega

set_option maxHeartbeats 4000000 in
private theorem foot_subset_covered {U : Finset Cell} {p : Cell} (hp : p ∈ U) :
    foot (shifted p) ⊆ covered U := by
  intro z hz
  change z ∈ (U.image shifted).biUnion foot
  exact Finset.mem_biUnion.mpr ⟨shifted p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hz⟩

set_option maxHeartbeats 4000000 in
private theorem tile_subset_covered (U : Finset Cell) : U.image tile ⊆ covered U := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  exact foot_subset_covered hp (tile_mem_foot p)

private def Good (U : Finset Cell) : Prop :=
  (U.image tile).card + (U.image shifted).card ≤ U.card + 1 ∧
  (covered U).card ≤ 2 * (U.image shifted).card + 2

set_option maxHeartbeats 4000000 in
private theorem good_singleton (p : Cell) : Good {p} := by
  constructor
  · simp
  · have hf : (foot (shifted p)).card ≤ 4 := Finset.card_le_four
    simpa [covered] using hf

set_option maxHeartbeats 4000000 in
private theorem good_insert {U : Finset Cell} {p q : Cell} (hp : p ∈ U) (hq : q ∉ U)
    (ha : grid.Adj p q) (hU : Good U) : Good (insert q U) := by
  obtain ⟨h₁,h₂⟩ := hU
  constructor
  · simp only [Finset.image_insert, Finset.card_insert_of_notMem hq]
    have ht := Finset.card_insert_le (tile q) (U.image tile)
    have hs := Finset.card_insert_le (shifted q) (U.image shifted)
    rcases same_tile_or_shift ha with he | he
    · have hm : tile q ∈ U.image tile := Finset.mem_image.mpr ⟨p,hp,he⟩
      rw [Finset.card_insert_of_mem hm]
      omega
    · have hm : shifted q ∈ U.image shifted := Finset.mem_image.mpr ⟨p,hp,he⟩
      rw [Finset.card_insert_of_mem hm]
      omega
  · by_cases hm : shifted q ∈ U.image shifted
    · have he : (insert q U).image shifted = U.image shifted := by
        rw [Finset.image_insert, Finset.insert_eq_of_mem hm]
      simpa only [covered, he] using h₂
    · obtain ⟨E,hE,hf⟩ := foot_step (shifted p) (shifted q) (shift_near ha)
      have hsub : covered (insert q U) ⊆ covered U ∪ E := by
        intro z hz
        simp only [covered, Finset.image_insert, Finset.biUnion_insert, Finset.mem_union] at hz
        rcases hz with hz | hz
        · rcases Finset.mem_union.mp (hf hz) with hz | hz
          · exact Finset.mem_union.mpr (Or.inl (foot_subset_covered hp hz))
          · exact Finset.mem_union.mpr (Or.inr hz)
        · exact Finset.mem_union.mpr (Or.inl hz)
      have hc := Finset.card_le_card hsub
      have hu := Finset.card_union_le (covered U) E
      rw [Finset.image_insert, Finset.card_insert_of_notMem hm]
      omega

-- A subset closed under graph edges is closed under walks.
set_option maxHeartbeats 4000000 in
private theorem reach_closed {V : Type} {G : SimpleGraph V} {P : V → Prop}
    (step : ∀ u v, G.Adj u v → P u → P v) {u v : V}
    (h : G.Reachable u v) (hu : P u) : P v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ he ih => exact step _ _ he ih

set_option maxHeartbeats 4000000 in
private theorem crossing {S U : Finset Cell}
    (hc : (grid.induce (S : Set Cell)).Connected)
    (hUS : U ⊆ S) (hU : U.Nonempty) (hlt : U.card < S.card) :
    ∃ q ∈ S, q ∉ U ∧ ∃ p ∈ U, grid.Adj p q := by
  classical
  by_contra hn
  obtain ⟨u,hu⟩ := hU
  obtain ⟨v,hv,hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let u' : (S : Set Cell) := ⟨u, hUS hu⟩
  let v' : (S : Set Cell) := ⟨v, hv⟩
  have step : ∀ x y : (S : Set Cell), (grid.induce (S : Set Cell)).Adj x y →
      x.val ∈ U → y.val ∈ U := by
    intro x y hxy hx
    by_contra hy
    exact hn ⟨y.val,y.property,hy,x.val,hx,hxy⟩
  exact hv' (reach_closed (P := fun x : (S : Set Cell) => x.val ∈ U) step (hc u' v') hu)

set_option maxHeartbeats 4000000 in
private theorem grow {S : Finset Cell} (hc : (grid.induce (S : Set Cell)).Connected)
    (hn : S.Nonempty) (k : ℕ) (hk : k + 1 ≤ S.card) :
    ∃ U : Finset Cell, U ⊆ S ∧ U.card = k + 1 ∧ Good U := by
  induction k with
  | zero =>
    obtain ⟨p,hp⟩ := hn
    exact ⟨{p}, by simpa using hp, by simp, good_singleton p⟩
  | succ k ih =>
    obtain ⟨U,hUS,hUc,hUg⟩ := ih (by omega)
    have hUn : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,hqU,p,hp,ha⟩ := crossing hc hUS hUn (by omega)
    refine ⟨insert q U, ?_, ?_, good_insert hp hqU ha hUg⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hq
      · exact hUS hz
    · rw [Finset.card_insert_of_notMem hqU, hUc]

set_option maxHeartbeats 4000000 in
theorem lower (n : ℕ) (hn : 1 ≤ n) (S : Finset Cell) (hS : Admissible n S) :
    6 * n ^ 2 - 2 ≤ S.card := by
  classical
  obtain ⟨hb,hh,hc⟩ := hS
  have hne : S.Nonempty := by
    obtain ⟨p,hp,_⟩ := hh 0 0 (by omega) (by omega)
    exact ⟨p,hp⟩
  have hpos := hne.card_pos
  obtain ⟨U,hUS,hUc,hUg⟩ := grow hc hne (S.card - 1) (by omega)
  have he : U = S := Finset.eq_of_subset_of_card_le hUS (by omega)
  subst U
  obtain ⟨h₁,h₂⟩ := hUg
  let T := ((Finset.range (2*n)).product (Finset.range (2*n))).image
      (fun p : Cell => (p.1 + 1, p.2 + 1))
  have hinj : Function.Injective (fun p : Cell => (p.1 + 1, p.2 + 1)) := by
    intro x y h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at hx hy ⊢ <;> omega
  have hT : T.card = 4 * n ^ 2 := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hinj]
    rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
    ring
  have hsub : T ⊆ S.image tile := by
    intro z hz
    change z ∈ ((Finset.range (2*n)).product (Finset.range (2*n))).image
      (fun p : Cell => (p.1 + 1, p.2 + 1)) at hz
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hz
    have hi := (Finset.mem_product.mp hij).1
    have hj := (Finset.mem_product.mp hij).2
    obtain ⟨p,hp,hpi,hpj⟩ := hh i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    exact Finset.mem_image.mpr ⟨p,hp,by simp [tile,hpi,hpj]⟩
  have hB := Finset.card_le_card hsub
  rw [hT] at hB
  have hC := Finset.card_le_card (tile_subset_covered S)
  omega

-- Explicit shading: long horizontal rows, the other two cells of each
-- central block, and a vertical spine joining the horizontal rows.
private def col (i : ℕ) : ℕ := 4 * (i / 2) + i % 2 + 1
private def H (n : ℕ) : Finset Cell :=
  ((Finset.range (4*n-2)).product (Finset.range n)).image
    (fun p : Cell => (p.1+1,4*p.2+1))
private def L (n : ℕ) : Finset Cell :=
  ((Finset.range (2*n)).product (Finset.range n)).image
    (fun p : Cell => (col p.1,4*p.2+2))
private def C (n : ℕ) : Finset Cell :=
  (Finset.range (2*(n-1))).image (fun i : ℕ => (1,4*(i/2)+3+i%2))
def shape (n : ℕ) : Finset Cell := H n ∪ L n ∪ C n

set_option maxHeartbeats 4000000 in
private theorem Hmem {n x j : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 4*n-2) (hj : j < n) :
    (x,4*j+1) ∈ shape n := by
  unfold shape H
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_union.mpr
  left
  exact Finset.mem_image.mpr ⟨(x-1,j), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr hj⟩, by
      change (x-1+1,4*j+1) = (x,4*j+1)
      simp only [Prod.mk.injEq, and_true, true_and]
      omega⟩

set_option maxHeartbeats 4000000 in
private theorem Lmem {n i j : ℕ} (hi : i < 2*n) (hj : j < n) :
    (col i,4*j+2) ∈ shape n := by
  unfold shape L
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩, rfl⟩))))

set_option maxHeartbeats 4000000 in
private theorem Cmem {n i : ℕ} (hi : i < 2*(n-1)) :
    (1,4*(i/2)+3+i%2) ∈ shape n := by
  unfold shape C
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩))

set_option maxHeartbeats 4000000 in
private theorem col_bounds {n i : ℕ} (hi : i < 2*n) : 1 ≤ col i ∧ col i ≤ 4*n-2 := by
  unfold col
  omega

set_option maxHeartbeats 4000000 in
private theorem spine_mem {n y : ℕ} (hy : 1 ≤ y) (hy' : y ≤ 4*n-2) : (1,y) ∈ shape n := by
  by_cases h1 : y % 4 = 1
  · have he : y = 4*(y/4)+1 := by omega
    rw [he]
    exact Hmem (n := n) (x := 1) (j := y/4) (by omega) (by omega) (by omega)
  by_cases h2 : y % 4 = 2
  · have he : y = 4*(y/4)+2 := by omega
    have hm := Lmem (n := n) (i := 0) (j := y/4) (by omega) (by omega)
    have hm' : (1,4*(y/4)+2) ∈ shape n := by simpa [col] using hm
    rw [he]
    exact hm'
  by_cases h3 : y % 4 = 3
  · have hm := Cmem (n := n) (i := 2*(y/4)) (by omega)
    have he : 4*(2*(y/4)/2)+3+(2*(y/4))%2 = y := by omega
    simpa only [he] using hm
  · have hm := Cmem (n := n) (i := 2*(y/4-1)+1) (by omega)
    have he : 4*((2*(y/4-1)+1)/2)+3+(2*(y/4-1)+1)%2 = y := by omega
    simpa only [he] using hm

set_option maxHeartbeats 4000000 in
private theorem adj_x (x y : ℕ) : grid.Adj (x,y) (x+1,y) := by
  simp only [grid, SimpleGraph.fromRel_adj]
  refine ⟨?_,Or.inl (Or.inr ⟨by simp, by simp⟩)⟩
  intro h
  have hx := congrArg Prod.fst h
  dsimp at hx
  omega

set_option maxHeartbeats 4000000 in
private theorem adj_y (x y : ℕ) : grid.Adj (x,y) (x,y+1) := by
  simp only [grid, SimpleGraph.fromRel_adj]
  refine ⟨?_,Or.inl (Or.inl ⟨by simp, by simp⟩)⟩
  intro h
  have hy := congrArg Prod.snd h
  dsimp at hy
  omega

set_option maxHeartbeats 4000000 in
private theorem chain {S : Finset Cell} (f : ℕ → Cell) (k : ℕ)
    (hm : ∀ i, i ≤ k → f i ∈ S) (ha : ∀ i, i < k → grid.Adj (f i) (f (i+1))) :
    (grid.induce (S : Set Cell)).Reachable ⟨f 0, hm 0 (by omega)⟩ ⟨f k, hm k (by omega)⟩ := by
  induction k with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ k ih =>
    have h := ih (fun i hi => hm i (by omega)) (fun i hi => ha i (by omega))
    have he : (grid.induce (S : Set Cell)).Adj
        ⟨f k,hm k (by omega)⟩ ⟨f (k+1),hm (k+1) (by omega)⟩ := ha k (by omega)
    exact h.trans he.reachable

set_option maxHeartbeats 4000000 in
private theorem connected_shape (n : ℕ) (hn : 1 ≤ n) :
    (grid.induce (shape n : Set Cell)).Connected := by
  classical
  have hr : (1,1) ∈ shape n := spine_mem (by omega) (by omega)
  let root : (shape n : Set Cell) := ⟨(1,1),hr⟩
  have spine : ∀ y (hy : 1 ≤ y) (hy' : y ≤ 4*n-2),
      (grid.induce (shape n : Set Cell)).Reachable root ⟨(1,y),spine_mem hy hy'⟩ := by
    intro y hy hy'
    have h := chain (S := shape n) (fun i => (1,i+1)) (y-1)
      (fun i hi => spine_mem (by omega) (by omega)) (fun i hi => adj_y 1 (i+1))
    have he : y-1+1 = y := by omega
    simpa only [he, root, Nat.zero_add] using h
  have row : ∀ x j (hx : 1 ≤ x) (hx' : x ≤ 4*n-2) (hj : j < n),
      (grid.induce (shape n : Set Cell)).Reachable root ⟨(x,4*j+1), Hmem hx hx' hj⟩ := by
    intro x j hx hx' hj
    have h := chain (S := shape n) (fun i => (i+1,4*j+1)) (x-1)
      (fun i hi => Hmem (by omega) (by omega) hj) (fun i hi => adj_x (i+1) (4*j+1))
    have he : x-1+1 = x := by omega
    exact (spine (4*j+1) (by omega) (by omega)).trans (by simpa only [he, Nat.zero_add] using h)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, ?_⟩
  rintro ⟨p,hp⟩
  change p ∈ H n ∪ L n ∪ C n at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · unfold H at hp
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
      have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
      have hj := Finset.mem_range.mp (Finset.mem_product.mp hij).2
      exact row (i+1) j (by omega) (by omega) hj
    · unfold L at hp
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
      have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
      have hj := Finset.mem_range.mp (Finset.mem_product.mp hij).2
      obtain ⟨hx,hx'⟩ := col_bounds hi
      have ha : (grid.induce (shape n : Set Cell)).Adj
          ⟨(col i,4*j+1),Hmem hx hx' hj⟩ ⟨(col i,4*j+2),Lmem hi hj⟩ := adj_y (col i) (4*j+1)
      exact (row (col i) j hx hx' hj).trans ha.reachable
  · unfold C at hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hi' := Finset.mem_range.mp hi
    exact spine (4*(i/2)+3+i%2) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem admissible_shape (n : ℕ) (hn : 1 ≤ n) : Admissible n (shape n) := by
  refine ⟨?_,?_,connected_shape n hn⟩
  · intro p hp
    change p ∈ H n ∪ L n ∪ C n at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · unfold H at hp
        obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
        have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
        have hj := Finset.mem_range.mp (Finset.mem_product.mp hij).2
        dsimp
        omega
      · unfold L at hp
        obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
        have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
        have hj := Finset.mem_range.mp (Finset.mem_product.mp hij).2
        obtain ⟨hx,hx'⟩ := col_bounds hi
        dsimp
        try simp only [show col (i, j).1 = col i from rfl] at *
        omega
    · unfold C at hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      have hi' := Finset.mem_range.mp hi
      dsimp
      omega
  · intro i j hi hj
    obtain ⟨hx,hx'⟩ := col_bounds hi
    by_cases he : j % 2 = 0
    · refine ⟨(col i,4*(j/2)+1),Hmem hx hx' (by omega),?_⟩
      unfold col
      dsimp
      omega
    · refine ⟨(col i,4*(j/2)+2),Lmem hi (by omega),?_⟩
      unfold col
      dsimp
      omega

set_option maxHeartbeats 4000000 in
theorem shape_card_le (n : ℕ) (hn : 1 ≤ n) : (shape n).card ≤ 6*n^2-2 := by
  have hh : (H n).card ≤ (4*n-2)*n := by
    unfold H
    simpa only [Finset.product_eq_sprod,Finset.card_product,Finset.card_range] using
      (Finset.card_image_le (s := (Finset.range (4*n-2)).product (Finset.range n))
        (f := fun p : Cell => (p.1+1,4*p.2+1)))
  have hl : (L n).card ≤ (2*n)*n := by
    unfold L
    simpa only [Finset.product_eq_sprod,Finset.card_product,Finset.card_range] using
      (Finset.card_image_le (s := (Finset.range (2*n)).product (Finset.range n))
        (f := fun p : Cell => (col p.1,4*p.2+2)))
  have hc : (C n).card ≤ 2*(n-1) := by
    unfold C
    simpa only [Finset.card_range] using
      (Finset.card_image_le (s := Finset.range (2*(n-1)))
        (f := fun i : ℕ => (1,4*(i/2)+3+i%2)))
  have hu := Finset.card_union_le (H n) (L n)
  have hv := Finset.card_union_le (H n ∪ L n) (C n)
  have he : 4*n-2+2 = 4*n := by omega
  have he' : n-1+1 = n := by omega
  have hmul : (4*n-2)*n + 2*n = (4*n)*n := by
    simpa only [Nat.add_mul] using congrArg (fun x : ℕ => x*n) he
  have hsum : (4*n-2)*n + (2*n)*n + 2*(n-1) + 2 = 6*n^2 := by
    calc
      (4*n-2)*n + (2*n)*n + 2*(n-1) + 2 = ((4*n-2)*n + 2*n) + (2*n)*n := by omega
      _ = (4*n)*n + (2*n)*n := by rw [hmul]
      _ = 6*n^2 := by ring
  unfold shape
  omega

end GridProof60

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_224391.main := by
  intro n hn
  have hS := GridProof60.admissible_shape n hn
  refine ⟨⟨GridProof60.shape n,hS,?_⟩,?_⟩
  · exact le_antisymm (GridProof60.shape_card_le n hn) (GridProof60.lower n hn _ hS)
  · intro S hS'
    exact GridProof60.lower n hn S hS'
