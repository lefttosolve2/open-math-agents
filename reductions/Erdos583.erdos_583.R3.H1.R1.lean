import OMAReductions.R_Erdos583_erdos_583_R3

/-
# Odd order via rotating Walecki rows

Credit: @victorlilov-jpg

When deleting a vertex leaves a clique on 2m vertices, sort the remaining
vertices with the nonneighbors first. Each row then has zero, one or two
available spokes to the deleted vertex. The first two cases need no split.
In the third case move the first vertex to the end after the new vertex.
The displaced first edges concatenate to one path.

More generally, odd_rows allows missing first edges and only requires the
displaced present edges to form a suffix of the row indices.

The interval construction and modular arithmetic are adapted from the
R3 reduction by @aptimass under Apache-2.0.
-/

namespace OMA.R_Erdos583_erdos_583_R3_H1_R1
open SimpleGraph Erdos583

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos583.erdos_583.R3.lean
/-- An injectively labeled interval traces a path with exactly its consecutive edges. -/
private theorem segment {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (a k : ℕ)
    (hinj : ∀ i j, a ≤ i → i ≤ a + k → a ≤ j → j ≤ a + k → f i = f j → i = j)
    (hadj : ∀ j, a ≤ j → j < a + k → G.Adj (f j) (f (j + 1))) :
    ∃ p : G.Walk (f a) (f (a + k)), p.IsPath ∧
      (∀ v ∈ p.support, ∃ j, a ≤ j ∧ j ≤ a + k ∧ v = f j) ∧
      ∀ e, e ∈ p.edgeSet ↔ ∃ j, a ≤ j ∧ j < a + k ∧ e = s(f j, f (j + 1)) := by
  induction k with
  | zero =>
    refine ⟨.nil, by simp, ?_, ?_⟩
    · simp only [Walk.support_nil, List.mem_singleton, forall_eq, Nat.add_zero]
      exact ⟨a, le_rfl, le_rfl, rfl⟩
    · simp; omega
  | succ k ih =>
    obtain ⟨p, hp, hs, he⟩ := ih
      (fun i j hi hi' hj hj' h ↦ hinj i j hi (by omega) hj (by omega) h)
      (fun j hj hj' ↦ hadj j hj (by omega))
    let h := hadj (a + k) (by omega) (by omega)
    refine ⟨p.concat h, (Walk.concat_isPath_iff h).2 ⟨hp, ?_⟩, ?_, ?_⟩
    · intro hv
      obtain ⟨j, hj, hj', hh⟩ := hs _ hv
      have := hinj (a + k + 1) j (by omega) (by omega) hj (by omega) hh
      omega
    · intro v hv
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | hv
      · obtain ⟨j, hj, hj', hjv⟩ := hs _ hv
        exact ⟨j, hj, by omega, hjv⟩
      · exact ⟨a + k + 1, by omega, by omega, hv⟩
    · intro e
      simp only [Walk.mem_edgeSet, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      change (_ ∈ p.edgeSet ∨ _) ↔ _
      rw [he]
      constructor
      · rintro (⟨j, hj, hj', rfl⟩ | hh)
        · exact ⟨j, hj, by omega, rfl⟩
        · exact ⟨a + k, by omega, by omega, hh⟩
      · rintro ⟨j, hj, hj', rfl⟩
        by_cases hjk : j = a + k
        · right; subst j; rfl
        · exact Or.inl ⟨j, hj, by omega, rfl⟩


set_option maxHeartbeats 6000000 in
/-- A cyclic construction on an even set with an extra vertex x. -/
theorem odd_rows {V : Type*} (G : SimpleGraph V) (x : V) (m : ℕ) (hm : 0 < m)
    (v : ℕ → V) (hne : ∀ j, j < 2*m → v j ≠ x)
    (hinj : ∀ j k, j < 2*m → k < 2*m → v j = v k → j = k)
    (hall : ∀ y, y ≠ x → ∃ j, j < 2*m ∧ v j = y)
    (t : ℕ) (ht : t ≤ m) :
  let vertex (m i j : ℕ) : ℕ :=
    if j % 2 = 0 then i + j / 2
    else if j / 2 < i then i - (j / 2 + 1) else i + 2 * m - (j / 2 + 1)
  let f (i j : ℕ) := v (vertex m i j)
  (∀ i, i < m → G.Adj x (v i) → G.Adj x (v (i+m))) →
  (∀ i, i < m → (t ≤ i ↔ G.Adj x (v i) ∧ G.Adj (f i 0) (f i 1))) →
  (∀ i j, i < m → 0 < j → j+1 < 2*m → G.Adj (f i j) (f i (j+1))) →
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
    D.card ≤ m+1 := by
  classical
  intro vertex f spokes spill core
  let position (m i x : ℕ) : ℕ :=
    if x < i then 2 * (i - x) - 1 else if x < i + m then 2 * (x - i) else 2 * (i + 2 * m - x) - 1

  let color (m x y : ℕ) : ℕ :=
    (if x + y + 1 < 2 * m then x + y + 1 else x + y + 1 - 2 * m) / 2

  have vertex_lt {m i j : ℕ} (hi : i < m) (hj : j < 2 * m) :
      vertex m i j < 2 * m := by unfold vertex; split_ifs <;> omega

  have position_vertex {m i j : ℕ} (hi : i < m) (hj : j < 2 * m) :
      position m i (vertex m i j) = j := by unfold vertex position; split_ifs <;> omega

  have vertex_position {m i x : ℕ} (hi : i < m) (hx : x < 2 * m) :
      vertex m i (position m i x) = x := by unfold vertex position; split_ifs <;> omega

  have position_lt {m i x : ℕ} (hi : i < m) (hx : x < 2 * m) :
      position m i x < 2 * m := by unfold position; split_ifs <;> omega

  have color_lt {m x y : ℕ} (hx : x < 2 * m) (hy : y < 2 * m) :
      color m x y < m := by unfold color; split_ifs <;> omega

  have color_comm (m x y : ℕ) : color m x y = color m y x := by
    simp [color, Nat.add_comm x y]

  have color_step {m i j : ℕ} (hi : i < m) (hj : j + 1 < 2 * m) :
      color m (vertex m i j) (vertex m i (j + 1)) = i := by
    unfold color vertex; split_ifs <;> omega

  have pos_step {m x y : ℕ} (hx : x < 2 * m) (hy : y < 2 * m) (hne : x ≠ y) :
      let i := color m x y
      position m i x + 1 = position m i y ∨ position m i y + 1 = position m i x := by
    dsimp only
    unfold position color
    split_ifs <;> omega

  have inj {i j k : ℕ} (hi : i < m) (hj : j < 2*m) (hk : k < 2*m)
      (h : f i j = f i k) : j = k := by
    have h' := hinj _ _ (vertex_lt hi hj) (vertex_lt hi hk) h
    simpa only [position_vertex hi hj, position_vertex hi hk] using congrArg (position m i) h'
  have away {i j : ℕ} (hi : i < m) (hj : j < 2*m) : f i j ≠ x :=
    hne _ (vertex_lt hi hj)
  have first (i : ℕ) : f i 0 = v i := by simp [f, vertex]
  have last {i : ℕ} (hi : i < m) : f i (2*m-1) = v (i+m) := by
    apply congrArg v
    unfold vertex
    split_ifs <;> omega
  let F (i j : ℕ) := if j < 2*m then f i j else if j = 2*m then x else v i
  have base {i j : ℕ} (hj : j < 2*m) : F i j = f i j := if_pos hj
  have apex (i : ℕ) : F i (2*m) = x := by simp [F]
  have back (i : ℕ) : F i (2*m+1) = v i := by simp [F]
  let E (i j : ℕ) := s(F i j, F i (j+1))
  have edgeLast {i : ℕ} (hi : i < m) : E i (2*m-1) = s(v (i+m),x) := by
    unfold E
    rw [base (by omega), last hi, Nat.sub_add_cancel (by omega), apex]
  have edgeBack (i : ℕ) : E i (2*m) = s(x,v i) := by simp only [E, apex, back]
  have contains {i j : ℕ} (hi : i < m) (hj : j ≤ 2*m) :
      x ∈ E i j ↔ 2*m-1 ≤ j := by
    by_cases h : j+1 < 2*m
    · simp only [E, base h, base (show j < 2*m by omega), Sym2.mem_iff]
      exact iff_of_false (by simp [(away hi (show j < 2*m by omega)).symm, (away hi h).symm])
        (by omega)
    rcases show j = 2*m-1 ∨ j = 2*m by omega with rfl | rfl
    · rw [edgeLast hi]; simp
    · rw [edgeBack]; simp
  have unique {i j k l : ℕ} (hi : i < m) (hj : j ≤ 2*m) (hk : k < m) (hl : l ≤ 2*m)
      (h : E i j = E k l) : i = k ∧ j = l := by
    have hxx := (contains hi hj).symm.trans ((congrArg (fun e => x ∈ e) h).to_iff.trans (contains hk hl))
    by_cases hja : j+1 < 2*m
    · have hla : l+1 < 2*m := by omega
      unfold E at h
      rw [base (by omega : j < 2*m), base hja, base (by omega : l < 2*m), base hla] at h
      have hij : i = k := by
        have hc := color_step hi hja
        rcases Sym2.eq_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
        · rw [hinj _ _ (vertex_lt hi (by omega : j < 2*m)) (vertex_lt hk (by omega : l < 2*m)) a,
            hinj _ _ (vertex_lt hi hja) (vertex_lt hk hla) b, color_step hk hla] at hc
          exact hc.symm
        · rw [hinj _ _ (vertex_lt hi (by omega : j < 2*m)) (vertex_lt hk hla) a,
            hinj _ _ (vertex_lt hi hja) (vertex_lt hk (by omega : l < 2*m)) b,
            color_comm, color_step hk hla] at hc
          exact hc.symm
      subst k
      refine ⟨rfl, ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
      · exact inj hi (by omega) (by omega) a
      · have := inj hi (by omega) hla a
        have := inj hi hja (by omega) b
        omega
    have same {a b : ℕ} (ha : a < 2*m) (hb : b < 2*m)
        (he : s(x,v a) = s(x,v b)) : a = b := by
      rcases Sym2.eq_iff.mp he with ⟨_,hab⟩ | ⟨_,hax⟩
      · exact hinj _ _ ha hb hab
      · exact (hne a ha hax).elim
    rcases show j = 2*m-1 ∨ j = 2*m by omega with rfl | rfl <;>
      rcases show l = 2*m-1 ∨ l = 2*m by omega with rfl | rfl
    · rw [edgeLast hi, edgeLast hk, Sym2.eq_swap, Sym2.eq_swap (a := v (k+m))] at h
      have := same (by omega) (by omega) h
      omega
    · rw [edgeLast hi, edgeBack, Sym2.eq_swap (a := v (i+m))] at h
      have := same (by omega) (by omega) h
      omega
    · rw [edgeBack, edgeLast hk, Sym2.eq_swap (a := v (k+m))] at h
      have := same (by omega) (by omega) h
      omega
    · rw [edgeBack, edgeBack] at h
      exact ⟨same (by omega) (by omega) h, rfl⟩
  have one (i : Fin m) : ∃ H : G.Subgraph, IsPathSubgraph H ∧
      ∀ w, w ∈ H.edgeSet ↔ ∃ j, j ≤ 2*m ∧ (j = 0 → i.val < t) ∧
        G.Adj (F i j) (F i (j+1)) ∧ w = E i j := by
    have hi := i.isLt
    let a : ℕ := if t ≤ i.val ∨ ¬ G.Adj (f i 0) (f i 1) then 1 else 0
    let b : ℕ := if G.Adj x (v i) then 2*m+1 else
      if G.Adj x (v (i.val+m)) then 2*m else 2*m-1
    have ha : a ≤ 1 := by unfold a; split <;> omega
    have hb : 2*m-1 ≤ b ∧ b ≤ 2*m+1 := by unfold b; split_ifs <;> omega
    have hab : a ≤ b := by omega
    have rotate (h : 2*m < b) : a = 1 := by
      have hx : G.Adj x (v i) := by unfold b at h; split_ifs at h <;> first | assumption | omega
      unfold a
      rw [if_pos (by
        by_cases h0 : G.Adj (f i 0) (f i 1)
        · exact Or.inl ((spill i hi).mpr ⟨hx,h0⟩)
        · exact Or.inr h0)]
    have valid {j : ℕ} (hj : j ≤ 2*m) :
        a ≤ j ∧ j < b ↔ (j = 0 → i.val < t) ∧ G.Adj (F i j) (F i (j+1)) := by
      by_cases h0 : j = 0
      · subst j
        rw [base (by omega : 0 < 2*m), base (by omega : 0+1 < 2*m)]
        have hb0 : 0 < b := by omega
        simp [a, hb0]
      by_cases hc : j+1 < 2*m
      · rw [base (by omega : j < 2*m), base hc]
        exact iff_of_true ⟨by omega, by omega⟩ ⟨fun h => (h0 h).elim, core _ _ hi (by omega) hc⟩
      rcases show j = 2*m-1 ∨ j = 2*m by omega with rfl | rfl
      · rw [base (by omega : 2*m-1 < 2*m), last hi, Nat.sub_add_cancel (by omega), apex, adj_comm]
        have hsp := spokes i hi
        have ha' : a ≤ 2*m-1 := by omega
        simp only [ha', true_and, h0, false_implies]
        unfold b
        split_ifs <;> first | exact iff_of_true (by omega) (by tauto) | exact iff_of_false (by omega) (by tauto)
      · rw [apex, back]
        have ha' : a ≤ 2*m := by omega
        simp only [ha', true_and, h0, false_implies]
        unfold b
        split_ifs <;> first | exact iff_of_true (by omega) (by assumption) | exact iff_of_false (by omega) (by assumption)
    have noDup {j k : ℕ} (hj : a ≤ j) (hjk : j < k) (hk : k ≤ b) : F i j ≠ F i k := by
      intro he
      rcases lt_trichotomy k (2*m) with h | h | h
      · rw [base (by omega : j < 2*m), base h] at he
        exact hjk.ne (inj hi (by omega) h he)
      · subst k
        rw [base hjk, apex] at he
        exact away hi hjk he
      · have hrot := rotate (by omega)
        have heq : k = 2*m+1 := by omega
        rw [heq, back] at he
        by_cases hj' : j < 2*m
        · rw [base hj', ← first i] at he
          have := inj hi hj' (by omega) he
          omega
        · rw [show j = 2*m by omega, apex] at he
          exact hne _ (by omega) he.symm
    obtain ⟨p,hp,_,he⟩ := segment (G := G) (F i) a (b-a)
      (by
        intro j k hj hj' hk hk' he
        rcases lt_trichotomy j k with h | h | h
        · exact (noDup hj h (by omega) he).elim
        · exact h
        · exact (noDup hk h (by omega) he.symm).elim)
      (fun j hj hj' => ((valid (by omega : j ≤ 2*m)).mp ⟨hj, by omega⟩).2)
    refine ⟨p.toSubgraph, ⟨_,_,p,hp,rfl⟩, fun w => ?_⟩
    rw [Walk.edgeSet_toSubgraph, he, Nat.add_sub_of_le hab]
    constructor
    · rintro ⟨j,hj,hj',hw⟩
      have h : j ≤ 2*m := by omega
      have hv := (valid h).mp ⟨hj,hj'⟩
      exact ⟨j,h,hv.1,hv.2,hw⟩
    · rintro ⟨j,hj,h0,had,hw⟩
      have hv := (valid hj).mpr ⟨h0,had⟩
      exact ⟨j,hv.1,hv.2,hw⟩
  let g (j : ℕ) := v (if j = 0 then 2*m-1 else j-1)
  have g0 {i : ℕ} (hi : i < m) : g i = f i 1 := by
    unfold g f
    apply congrArg v
    norm_num [vertex]
    split_ifs <;> omega
  have g1 (i : ℕ) : g (i+1) = f i 0 := by simp [g, first]
  have ge {i : ℕ} (hi : i < m) : s(g i, g (i+1)) = E i 0 := by
    rw [g0 hi, g1, Sym2.eq_swap]
    unfold E
    rw [base (by omega : 0 < 2*m), base (by omega : 0+1 < 2*m)]
  obtain ⟨p,hp,_,he⟩ := segment (G := G) g t (m-t)
    (by
      intro j k hj hj' hk hk' h
      unfold g at h
      split_ifs at h <;> have hh := hinj _ _ (by omega) (by omega) h <;> omega)
    (by
      intro i ha hb
      have hi : i < m := by omega
      rw [g0 hi,g1]
      exact ((spill _ hi).mp ha).2.symm)
  have extra (w : Sym2 V) : w ∈ p.toSubgraph.edgeSet ↔ ∃ i, t ≤ i ∧ i < m ∧ w = E i 0 := by
    rw [Walk.edgeSet_toSubgraph, he, Nat.add_sub_of_le ht]
    constructor
    · rintro ⟨i,ha,hb,rfl⟩
      exact ⟨i,ha,hb,ge hb⟩
    · rintro ⟨i,ha,hb,rfl⟩
      exact ⟨i,ha,hb,(ge hb).symm⟩
  choose H path mem using one
  let D := insert p.toSubgraph (Finset.univ.image H)
  have splitD {A : G.Subgraph} (hA : A ∈ D) : A = p.toSubgraph ∨ ∃ i, H i = A := by
    simpa [D] using hA
  have disj (i : Fin m) : Disjoint p.toSubgraph.edgeSet (H i).edgeSet := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨k,htk,hk,rfl⟩ := (extra w).mp hw
    obtain ⟨j,hj,h0,_,eq⟩ := (mem i _).mp hw'
    obtain ⟨eqi,eqj⟩ := unique hk (by omega) i.isLt hj eq
    exact (not_lt_of_ge (eqi ▸ htk)) (h0 eqj.symm)
  have cover {y z : V} (had : G.Adj y z) : ∃ i j, i < m ∧ j ≤ 2*m ∧ s(y,z) = E i j := by
    have spoke {w : V} (hw : w ≠ x) : ∃ i j, i < m ∧ j ≤ 2*m ∧ s(x,w) = E i j := by
      obtain ⟨r,hr,rfl⟩ := hall w hw
      by_cases h : r < m
      · exact ⟨r,2*m,h,le_rfl,(edgeBack r).symm⟩
      · refine ⟨r-m,2*m-1,by omega,by omega,?_⟩
        rw [edgeLast (by omega), Nat.sub_add_cancel (by omega), Sym2.eq_swap]
    by_cases hy : y = x
    · subst y; exact spoke had.ne.symm
    by_cases hz : z = x
    · subst z; rw [Sym2.eq_swap]; exact spoke hy
    obtain ⟨a,ha,rfl⟩ := hall y hy
    obtain ⟨b,hb,rfl⟩ := hall z hz
    let i := color m a b
    have hi : i < m := color_lt ha hb
    have step {a b : ℕ} (ha : a < 2*m) (hb : b < 2*m)
        (h : position m i a + 1 = position m i b) :
        ∃ j, j ≤ 2*m ∧ s(v a,v b) = E i j := by
      have h1 := position_lt hi ha
      have h2 := position_lt hi hb
      refine ⟨position m i a,h1.le,?_⟩
      unfold E
      rw [h, base h1, base h2]
      simp only [f, vertex_position hi ha, vertex_position hi hb]
    have hn : a ≠ b := fun eq => had.ne (congrArg v eq)
    rcases pos_step ha hb hn with h | h
    · obtain ⟨j,hj,eq⟩ := step ha hb h
      exact ⟨i,j,hi,hj,eq⟩
    · obtain ⟨j,hj,eq⟩ := step hb ha h
      exact ⟨i,j,hi,hj,by rwa [Sym2.eq_swap]⟩
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro A hA
    rcases splitD hA with rfl | ⟨i,rfl⟩
    · exact ⟨_,_,p,hp,rfl⟩
    · exact path i
  · intro A hA B hB hn
    rcases splitD hA with rfl | ⟨i,rfl⟩ <;> rcases splitD hB with rfl | ⟨k,rfl⟩
    · exact (hn rfl).elim
    · exact disj k
    · exact (disj i).symm
    · apply Set.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨j,hj,_,_,rfl⟩ := (mem i _).mp hw
      obtain ⟨l,hl,_,_,eq⟩ := (mem k _).mp hw'
      exact hn (congrArg H (Fin.ext (unique i.isLt hj k.isLt hl eq).1))
  · ext w
    induction w using Sym2.inductionOn with
    | _ y z =>
      simp only [Set.mem_iUnion, exists_prop, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨A,_,ha⟩
        exact A.adj_sub ha
      intro had
      obtain ⟨i,j,hi,hj,eq⟩ := cover had
      by_cases h0 : j = 0 → i < t
      · let k : Fin m := ⟨i,hi⟩
        have hmem : H k ∈ D := Finset.mem_insert_of_mem (Finset.mem_image_of_mem H (Finset.mem_univ k))
        refine ⟨H k,hmem,(mem k _).mpr ⟨j,hj,h0,?_,eq⟩⟩
        change E i j ∈ G.edgeSet
        rw [← eq]
        exact had
      · push Not at h0
        exact ⟨p.toSubgraph,Finset.mem_insert_self ..,(extra _).mpr ⟨i,h0.2,hi,by rwa [← h0.1]⟩⟩
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (by simp)) _)

/-- Order the other vertices by whether they have a spoke to x. -/
private theorem sorted_spokes {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V) (n : ℕ) (hn : Fintype.card V = n + 1) :
    ∃ (v : ℕ → V) (d : ℕ), (∀ j, j < n → v j ≠ x) ∧
      (∀ j k, j < n → k < n → v j = v k → j = k) ∧
      (∀ y, y ≠ x → ∃ j, j < n ∧ v j = y) ∧
      (∀ j, j < n → (G.Adj x (v j) ↔ d ≤ j)) := by
  classical
  let U := {y : V // y ≠ x}
  have hU : Fintype.card U = n := by
    change Fintype.card {y : V // ¬ y = x} = n
    rw [Fintype.card_subtype_compl]
    simp [hn]
  let P := fun y : U => ¬ G.Adj x y.val
  let a := Fintype.card {y : U // P y}
  let b := Fintype.card {y : U // ¬ P y}
  let f := (Fintype.equivFin {y : U // P y}).symm
  let g := (Fintype.equivFin {y : U // ¬ P y}).symm
  let e : Fin (a+b) ≃ U := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.sumCompl P))
  have hab : a+b = n := by simpa [hU] using Fintype.card_congr e
  let v := fun j : ℕ => if h : j < a+b then (e ⟨j,h⟩).val else x
  have val {j : ℕ} (hj : j < n) : v j = (e ⟨j,by omega⟩).val := dif_pos (by omega)
  refine ⟨v,a,?_,?_,?_,?_⟩
  · intro j hj
    rw [val hj]
    exact (e _).property
  · intro j k hj hk h
    rw [val hj,val hk] at h
    exact congrArg Fin.val (e.injective (Subtype.ext h))
  · intro y hy
    obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
    have h : j.val < n := by omega
    exact ⟨j.val,h,(val h).trans (congrArg Subtype.val hj)⟩
  · intro j hj
    rw [val hj]
    let k : Fin (a+b) := ⟨j,by omega⟩
    change G.Adj x (e k).val ↔ a ≤ k.val
    obtain ⟨i,hi⟩ := (finSumFinEquiv (m := a) (n := b)).surjective k
    rw [← hi]
    rcases i with i | i
    · simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
      change G.Adj x (f i).val.val ↔ a ≤ i.val
      exact iff_of_false (f i).property (not_le_of_gt i.isLt)
    · simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
      change G.Adj x (g i).val.val ↔ a ≤ a+i.val
      exact iff_of_true (of_not_not (g i).property) (by omega)

/-- All missing edges intersect pairwise. Either one vertex meets every
missing edge or the missing edges form a triangle. Order nonneighbors first
so the only possible missing core edge is the pair of positions 0 and 1. -/
theorem intersecting_complement {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : ℕ) (hm : 0 < m) (hn : Fintype.card V = 2*m+1)
    (meet : ∀ a b c d, a ≠ b → ¬ G.Adj a b → c ≠ d → ¬ G.Adj c d →
      a = c ∨ a = d ∨ b = c ∨ b = d) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ m+1 := by
  classical
  have hub : ∃ x, (∀ y z, y ≠ x → z ≠ x → y ≠ z → G.Adj y z) ∨
      ∃ a b, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧ ¬ G.Adj x a ∧ ¬ G.Adj x b := by
    by_cases h : ∃ x, ∀ y z, y ≠ x → z ≠ x → y ≠ z → G.Adj y z
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,Or.inl hx⟩
    push Not at h
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    obtain ⟨a,b,_,_,hab,he⟩ := h x
    obtain ⟨c,d,hc,hd,hcd,he'⟩ := h a
    refine ⟨b,Or.inr ?_⟩
    rcases meet a b c d hab he hcd he' with h | h | h | h
    · exact (hc h.symm).elim
    · exact (hd h.symm).elim
    · subst c
      exact ⟨a,d,hab,hcd.symm,hd.symm,fun hh => he hh.symm,he'⟩
    · subst d
      exact ⟨a,c,hab,hcd,hc.symm,fun hh => he hh.symm,fun hh => he' hh.symm⟩
  obtain ⟨x,hx⟩ := hub
  obtain ⟨v,d,hne,hinj,hall,hs⟩ := sorted_spokes G x (2*m) hn
  have near {i j : ℕ} (hi : i < 2*m) (hj : j < 2*m) (hij : i ≠ j)
      (h : ¬ G.Adj (v i) (v j)) : i < d ∧ j < d ∧ i < 2 ∧ j < 2 := by
    have hne' : v i ≠ v j := fun he => hij (hinj _ _ hi hj he)
    rcases hx with hc | ⟨a,b,ha,hb,hab,hxa,hxb⟩
    · exact (h (hc _ _ (hne _ hi) (hne _ hj) hne')).elim
    have force {y : V} (hy : y ≠ x) (hxy : ¬ G.Adj x y) : y = v i ∨ y = v j :=
      (meet x y _ _ hy.symm hxy hne' h).resolve_left (hne _ hi).symm |>.resolve_left (hne _ hj).symm
    have pair : ¬ G.Adj x (v i) ∧ ¬ G.Adj x (v j) := by
      rcases force ha hxa with rfl | rfl <;> rcases force hb hxb with rfl | rfl <;> tauto
    have hi' : i < d := lt_of_not_ge fun hh => pair.1 ((hs i hi).mpr hh)
    have hj' : j < d := lt_of_not_ge fun hh => pair.2 ((hs j hj).mpr hh)
    have only (k : ℕ) (hk : k < 2*m) (hkd : k < d) : k = i ∨ k = j := by
      have hk' : ¬ G.Adj x (v k) := fun he => (not_le_of_gt hkd) ((hs k hk).mp he)
      exact (force (hne _ hk) hk').imp (hinj _ _ hk hi) (hinj _ _ hk hj)
    have h0 := only 0 (by omega) (by omega)
    have h1 := only 1 (by omega) (by omega)
    omega
  apply odd_rows G x m hm v hne hinj hall (min d m) (min_le_right ..)
  · intro i hi had
    exact (hs _ (by omega)).mpr (by have := (hs _ (by omega : i < 2*m)).mp had; omega)
  · intro i hi
    have hx' := hs i (by omega)
    constructor
    · intro ht
      refine ⟨hx'.mpr (by omega),?_⟩
      norm_num
      by_contra h
      split_ifs at h <;> have := near (by omega) (by omega) (by omega) h <;> omega
    · rintro ⟨h,_⟩
      have := hx'.mp h
      omega
  · intro i j hi hj hj'
    dsimp only
    by_contra h
    split_ifs at h <;> have := near (by omega) (by omega) (by omega) h <;> omega

/-- The complement has matching number exactly two. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → Odd n →
    (∃ a b c d : Fin n, [a,b,c,d].Nodup ∧ ¬ G.Adj a b ∧ ¬ G.Adj c d) →
    (¬ ∃ a b c d u v : Fin n, [a,b,c,d,u,v].Nodup ∧
      ¬ G.Adj a b ∧ ¬ G.Adj c d ∧ ¬ G.Adj u v) →
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(n : ℚ) / 2⌉₊

/-- The complement has a matching of size three. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → Odd n →
    (∃ a b c d u v : Fin n, [a,b,c,d,u,v].Nodup ∧
      ¬ G.Adj a b ∧ ¬ G.Adj c d ∧ ¬ G.Adj u v) →
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(n : ℚ) / 2⌉₊

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R3.H1 := by
  classical
  intro h1 h2 n G hG ho
  by_cases h3 : ∃ a b c d u v : Fin n, [a,b,c,d,u,v].Nodup ∧
      ¬ G.Adj a b ∧ ¬ G.Adj c d ∧ ¬ G.Adj u v
  · exact h2 n G hG ho h3
  by_cases h : ∃ a b c d : Fin n, [a,b,c,d].Nodup ∧ ¬ G.Adj a b ∧ ¬ G.Adj c d
  · exact h1 n G hG ho h h3
  obtain ⟨m,rfl⟩ := ho
  by_cases hm : m = 0
  · subst m
    refine ⟨∅,by simp,⟨by simp,?_⟩,by simp⟩
    ext w
    induction w using Sym2.inductionOn with
    | _ x y =>
      have he : x = y := by omega
      simp [he]
  have meet : ∀ a b c d, a ≠ b → ¬ G.Adj a b → c ≠ d → ¬ G.Adj c d →
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    intro a b c d hab h1' hcd h2'
    by_contra! hn
    exact h ⟨a,b,c,d,by simp [hab,hcd,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2],h1',h2'⟩
  obtain ⟨D,hp,hd,hc⟩ := intersecting_complement G m (by omega) (Fintype.card_fin _) meet
  refine ⟨D,hp,hd,hc.trans ?_⟩
  rw [show ⌈((2*m+1 : ℕ) : ℚ) / 2⌉₊ = m+1 from Nat.ceil_eq_iff (by omega) |>.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩]

end OMA.R_Erdos583_erdos_583_R3_H1_R1
