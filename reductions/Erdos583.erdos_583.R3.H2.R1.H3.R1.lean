import OMAReductions.R_Erdos583_erdos_583_R3_H2_R1

/-
# Counting surviving runs in a Walecki decomposition

Credit: @victorlilov-jpg

In a cyclic ordering of 2m vertices, take m zigzag rows. Count a start whenever
a present edge is first in its row or follows an absent edge. Each start gives
one nonempty path, ending just before the next absent edge or at the row end.
Rows may have arbitrarily many gaps. Empty rows can offset extra runs in others.

A second construction covers each even clique extension. Cut one edge
from each Walecki cycle and replace selected antipodal edges by pairs
of spokes. An extra path collects all cut and replaced edges.

The two remaining cases exclude one-edge deletions from clique extensions and complete
multipartite graphs. They distinguish whether the best ordering costs exactly
one extra path or at least two. Neither case includes graphs with at most m starts.

The interval lemma and the arithmetic of the Walecki rows are adapted from
@aptimass, Erdos583.erdos_583.R3, under Apache-2.0.
-/

namespace OMA.R_Erdos583_erdos_583_R3_H2_R1_H3_R1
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


/-- Every live edge has a run start, even with multiple gaps. -/
private theorem locate (P : ℕ → Prop) (j : ℕ) (hj : P j) :
    ∃ a, a ≤ j ∧ (a = 0 ∨ ¬ P (a - 1)) ∧ ∀ t, a ≤ t → t ≤ j → P t := by
  induction j with
  | zero => exact ⟨0, le_rfl, Or.inl rfl, fun t _ ht => (show t = 0 by omega).symm ▸ hj⟩
  | succ j ih =>
    by_cases h : P j
    · obtain ⟨a, ha, hp, ht⟩ := ih h
      refine ⟨a, by omega, hp, fun t hat htj => ?_⟩
      by_cases he : t = j + 1
      · exact he.symm ▸ hj
      · exact ht t hat (by omega)
    · refine ⟨j+1, le_rfl, Or.inr h, fun t ht ht' => ?_⟩
      exact (le_antisymm ht' ht).symm ▸ hj

private theorem run_stop (P : ℕ → Prop) (n a : ℕ) (ha : a < n) (hp : P a) :
    ∃ b, a < b ∧ b ≤ n ∧ (b = n ∨ ¬ P b) ∧ ∀ t, a ≤ t → t < b → P t := by
  classical
  have hex : ∃ b, a ≤ b ∧ (b = n ∨ ¬ P b) := ⟨n, ha.le, Or.inl rfl⟩
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex ⟨ha.le, Or.inl rfl⟩, hs.2, ?_⟩
  · exact lt_of_le_of_ne hs.1 (by
      intro h
      have h' : a = n ∨ ¬ P a := h.symm ▸ hs.2
      exact h'.elim ha.ne (fun f => f hp))
  · intro t ht htb
    exact of_not_not fun h => Nat.find_min hex htb ⟨ht, Or.inr h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos583.erdos_583.R3.lean
set_option maxHeartbeats 5000000 in
/-- A path decomposition bounded by the total number of starts in any ordering. -/
theorem run_bound {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hm : 0 < m) (e : V ≃ Fin (2*m)) :
  let vertex (m i j : ℕ) : ℕ :=
    if j % 2 = 0 then i + j / 2
    else if j / 2 < i then i - (j / 2 + 1) else i + 2 * m - (j / 2 + 1)
  let f (i j : ℕ) := e.symm (⟨vertex m i j % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m))
  let S := ((Finset.range m) ×ˢ (Finset.range (2*m-1))).filter
    (fun z : ℕ × ℕ => G.Adj (f z.1 z.2) (f z.1 (z.2+1)) ∧
      (z.2 = 0 ∨ ¬ G.Adj (f z.1 (z.2-1)) (f z.1 (z.2-1+1))))
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
    D.card ≤ S.card := by
  classical
  intro vertex f S
  let P (i j : ℕ) := G.Adj (f i j) (f i (j + 1))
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

  have label {i j : ℕ} (hi : i < m) (hj : j < 2 * m) :
      (e (f i j)).val = vertex m i j := by
    simp [f, Nat.mod_eq_of_lt (vertex_lt hi hj)]
  have atPos {i : ℕ} (hi : i < m) (x : V) : f i (position m i (e x).val) = x := by
    apply e.injective
    apply Fin.ext
    rw [label hi (position_lt hi (e x).isLt), vertex_position hi (e x).isLt]
  have inj {i j k : ℕ} (hi : i < m) (hj : j < 2 * m) (hk : k < 2 * m) (h : f i j = f i k) : j = k := by
    have h' := congrArg (fun v ↦ (e v).val) h
    change (e (f i j)).val = (e (f i k)).val at h'
    rw [label hi hj, label hi hk] at h'
    simpa only [position_vertex hi hj, position_vertex hi hk] using congrArg (position m i) h'
  have start (z : ↥S) : z.val.1 < m ∧ z.val.2 < 2*m-1 ∧
      P z.val.1 z.val.2 ∧ (z.val.2 = 0 ∨ ¬ P z.val.1 (z.val.2-1)) := by
    have hz := z.property
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  choose stop hstop using fun z : ↥S =>
    run_stop (P z.val.1) (2*m-1) z.val.2 (start z).2.1 (start z).2.2.1
  have one (z : ↥S) :
      ∃ H : G.Subgraph, IsPathSubgraph H ∧ ∀ w, w ∈ H.edgeSet ↔
        ∃ j, z.val.2 ≤ j ∧ j < stop z ∧ w = s(f z.val.1 j, f z.val.1 (j+1)) := by
    obtain ⟨hlt, hle, _, live⟩ := hstop z
    obtain ⟨p, hp, _, he⟩ := segment (G := G) (f z.val.1) z.val.2 (stop z - z.val.2)
      (fun j k _ hj _ hk h => inj (start z).1 (by omega) (by omega) h)
      (fun j ha hb => live j ha (by omega))
    refine ⟨p.toSubgraph, ⟨_, _, p, hp, rfl⟩, fun w => ?_⟩
    rw [Walk.edgeSet_toSubgraph, he, Nat.add_sub_of_le hlt.le]
  choose H path mem using one
  have unique {z w : ↥S} {j k : ℕ}
      (hj : z.val.2 ≤ j) (hj' : j < stop z) (hk : w.val.2 ≤ k) (hk' : k < stop w)
      (eq : s(f z.val.1 j, f z.val.1 (j+1)) = s(f w.val.1 k, f w.val.1 (k+1))) :
      z = w := by
    have hjn : j+1 < 2*m := by have := (hstop z).2.1; omega
    have hkn : k+1 < 2*m := by have := (hstop w).2.1; omega
    have col {i a : ℕ} (hi : i < m) (ha : a+1 < 2*m) :
        color m (e (f i a)).val (e (f i (a+1))).val = i := by
      rw [label hi (by omega), label hi ha, color_step hi ha]
    have hi := (start z).1
    have hw := (start w).1
    have row : z.val.1 = w.val.1 := by
      have h := col hi hjn
      rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁,h₂,col hw hkn] at h
        exact h.symm
      · rw [h₁,h₂,color_comm,col hw hkn] at h
        exact h.symm
    rw [← row] at eq
    have he : j = k := by
      rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact inj hi (by omega) (by omega) h₁
      · have := inj hi (by omega) hkn h₁
        have := inj hi hjn (by omega) h₂
        omega
    apply Subtype.ext
    refine Prod.ext row (le_antisymm ?_ ?_)
    · by_contra! h
      rcases (start z).2.2.2 with hz | hz
      · omega
      · apply hz
        rw [row]
        exact (hstop w).2.2.2 _ (by omega) (by omega)
    · by_contra! h
      rcases (start w).2.2.2 with hw' | hw'
      · omega
      · apply hw'
        rw [← row]
        exact (hstop z).2.2.2 _ (by omega) (by omega)
  refine ⟨S.attach.image H, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans (by simp)⟩
  · intro A hA
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hA
    exact path z
  · intro A hA B hB hn
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hB
    apply Set.disjoint_left.mpr
    intro a ha hb
    obtain ⟨j,hj,hj',eq⟩ := (mem z a).mp ha
    obtain ⟨k,hk,hk',eq'⟩ := (mem w a).mp hb
    exact hn (congrArg H (unique hj hj' hk hk' (eq.symm.trans eq')))
  · ext a
    induction a using Sym2.inductionOn with
    | _ x y =>
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_attach,
        true_and, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨K, _, h⟩
        exact K.adj_sub h
      · intro h
        have hxy : (e x).val ≠ (e y).val := fun hh => h.ne (e.injective (Fin.ext hh))
        let i := color m (e x).val (e y).val
        have hi : i < m := color_lt (e x).isLt (e y).isLt
        have step {x y : V} (had : G.Adj x y)
            (hs : position m i (e x).val + 1 = position m i (e y).val) :
            ∃ z : ↥S, s(x,y) ∈ (H z).edgeSet := by
          let j := position m i (e x).val
          have hx : f i j = x := atPos hi x
          have hy : f i (j + 1) = y := by rw [hs, atPos hi y]
          have hj : j + 1 < 2*m := by rw [hs]; exact position_lt hi (e y).isLt
          have hp : P i j := by unfold P; rwa [hx, hy]
          obtain ⟨a,ha,prev,live⟩ := locate (P i) j hp
          let z : ↥S := ⟨(i,a), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr
              (show a < 2*m-1 by omega)⟩, live a le_rfl ha, prev⟩⟩
          refine ⟨z, (mem z _).mpr ⟨j, ha, ?_, by change _ = s(f i j, f i (j+1)); rw [hx,hy]⟩⟩
          by_contra! hle
          have hlt : a < stop z := (hstop z).1
          rcases (hstop z).2.2.1 with hlast | habs
          · omega
          · exact habs (live _ hlt.le hle)
        rcases pos_step (e x).isLt (e y).isLt hxy with hs | hs
        · obtain ⟨z,hz⟩ := step h hs
          exact ⟨H z, ⟨z,rfl⟩, hz⟩
        · obtain ⟨z,hz⟩ := step h.symm hs
          exact ⟨H z, ⟨z,rfl⟩, by rwa [Sym2.eq_swap]⟩

set_option maxHeartbeats 1500000 in
/-- Suppose each nonedge has a closed arc of mutually nonadjacent vertices
between its endpoints. Then each row has at most one start. This includes
complete multipartite graphs with each part consecutive around the circle. -/
theorem independent_arc_bound {V : Type*} (G : SimpleGraph V)
    (m : ℕ) (hm : 0 < m) (e : V ≃ Fin (2*m))
    (harc : ∀ r : ℕ, r < 2*m →
      let v := fun x : ℕ => e.symm (⟨(r+x) % (2*m), Nat.mod_lt _ (by omega)⟩ : Fin (2*m))
      ∀ a b : ℕ, a < 2*m → b < 2*m → a ≠ b → ¬ G.Adj (v a) (v b) →
        (∀ x y, min a b ≤ x → x ≤ max a b → min a b ≤ y → y ≤ max a b →
          ¬ G.Adj (v x) (v y)) ∨
        (∀ x y, x < 2*m → y < 2*m → (x ≤ min a b ∨ max a b ≤ x) →
          (y ≤ min a b ∨ max a b ≤ y) → ¬ G.Adj (v x) (v y))) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ m := by
  classical
  let vertex (m i j : ℕ) : ℕ :=
    if j % 2 = 0 then i + j / 2
    else if j / 2 < i then i - (j / 2 + 1) else i + 2 * m - (j / 2 + 1)
  let f (i j : ℕ) := e.symm (⟨vertex m i j % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m))
  let S := ((Finset.range m) ×ˢ (Finset.range (2*m-1))).filter
    (fun z : ℕ × ℕ => G.Adj (f z.1 z.2) (f z.1 (z.2+1)) ∧
      (z.2 = 0 ∨ ¬ G.Adj (f z.1 (z.2-1)) (f z.1 (z.2-1+1))))
  obtain ⟨D, hp, hd, hc⟩ := run_bound G m hm e
  refine ⟨D, hp, hd, hc.trans ?_⟩
  change S.card ≤ m
  let q (j : ℕ) := if j % 2 = 0 then m + j/2 else m - (j/2+1)
  have qlt {j : ℕ} (hj : j < 2*m) : q j < 2*m := by unfold q; split <;> omega
  have gap {i s t u : ℕ} (hi : i < m) (hst : s < t) (htu : t < u) (hu : u+1 < 2*m)
      (hs : G.Adj (f i s) (f i (s+1))) (ht : ¬ G.Adj (f i t) (f i (t+1)))
      (hu' : G.Adj (f i u) (f i (u+1))) : False := by
    let v := fun x : ℕ => e.symm (⟨(i+m+x) % (2*m), Nat.mod_lt _ (by omega)⟩ : Fin (2*m))
    have link (j : ℕ) (hj : j < 2*m) : f i j = v (q j) := by
      apply congrArg e.symm
      apply Fin.ext
      change vertex m i j % (2*m) = (i+m+q j) % (2*m)
      have hr : i+m+q j = vertex m i j ∨ i+m+q j = vertex m i j + 2*m := by
        unfold q vertex
        split_ifs <;> omega
      rcases hr with h | h
      · rw [h]
      · rw [h, Nat.add_mod_right]
    rw [link s (by omega), link (s+1) (by omega)] at hs
    rw [link t (by omega), link (t+1) (by omega)] at ht
    rw [link u (by omega), link (u+1) hu] at hu'
    have hne : q t ≠ q (t+1) := by unfold q; split_ifs <;> omega
    have inner (j : ℕ) (hj : j ≤ t) :
        min (q t) (q (t+1)) ≤ q j ∧ q j ≤ max (q t) (q (t+1)) := by
      unfold q
      split_ifs <;> omega
    have outer (j : ℕ) (hj : t < j) (hj' : j < 2*m) :
        q j ≤ min (q t) (q (t+1)) ∨ max (q t) (q (t+1)) ≤ q j := by
      unfold q
      split_ifs <;> omega
    rcases harc (i+m) (by omega) (q t) (q (t+1)) (qlt (by omega)) (qlt (by omega)) hne ht with h | h
    · exact h _ _ (inner s hst.le).1 (inner s hst.le).2
        (inner (s+1) hst).1 (inner (s+1) hst).2 hs
    · exact h _ _ (qlt (by omega)) (qlt hu) (outer u htu (by omega))
        (outer (u+1) (by omega) hu) hu'
  have earlier {i s u : ℕ} (hs : (i,s) ∈ S) (hu : (i,u) ∈ S) (h : s < u) : False := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs hu
    rcases hu.2.2 with h0 | ht
    · omega
    · by_cases he : s = u-1
      · rw [← he] at ht
        exact ht hs.2.1
      · exact gap (s := s) (t := u-1) (u := u) hs.1.1 (by omega) (by omega)
          (by omega) hs.2.1 ht hu.2.1
  apply le_trans (b := (Finset.range m).card) _ (by simp)
  refine Finset.card_le_card_of_injOn Prod.fst (fun z hz =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1) ?_
  rintro ⟨i,s⟩ hs ⟨k,u⟩ hu h
  change i = k at h
  subst k
  rcases lt_trichotomy s u with hsu | hsu | hsu
  · exact (earlier hs hu hsu).elim
  · rw [hsu]
  · exact (earlier hu hs hsu).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos583.erdos_583.R2.lean (via LTS Wiki)
private lemma walk_split_at_edge {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) {e₀ : Sym2 W} (he : e₀ ∈ p.edges) :
    ∃ (c d : W) (hcd : H.Adj c d) (p₁ : H.Walk u c) (p₂ : H.Walk d v),
      s(c, d) = e₀ ∧ p = p₁.append (Walk.cons hcd p₂) := by
  induction p with
  | nil => simp at he
  | cons hadj q ih =>
    rename_i x y z
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨x, y, hadj, Walk.nil, q, rfl, rfl⟩
    · obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := ih hq
      exact ⟨c, d, hcd, Walk.cons hadj p₁, p₂, hcd_eq, rfl⟩


/-- Replace a path edge by two edges through a vertex outside the path. -/
private theorem insert_vertex {V : Type*} {G : SimpleGraph V} {x a b u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hx : x ∉ p.support)
    (he : s(a,b) ∈ p.edges) (ha : G.Adj x a) (hb : G.Adj x b) :
    ∃ H : G.Subgraph, IsPathSubgraph H ∧ ∀ w, w ∈ H.edgeSet ↔
      (w ∈ p.edges ∧ w ≠ s(a,b)) ∨ w = s(x,a) ∨ w = s(x,b) := by
  obtain ⟨c,d,e,l,r,eq,rfl⟩ := walk_split_at_edge p he
  rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append, not_or] at hx
  rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons] at hp
  obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp hp
  have hnd := ((Walk.isPath_def _).mpr (show (l.append (Walk.cons e r)).support.Nodup by
    simpa only [Walk.support_append, Walk.support_cons, List.tail_cons] using hp)).isTrail.edges_nodup
  rw [Walk.edges_append, Walk.edges_cons] at hnd
  have hn1 : s(c,d) ∉ l.edges := fun h =>
    (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_cons_self ..) rfl
  have hn2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have h : G.Adj c x ∧ G.Adj x d := by
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ha.symm,hb⟩
    · exact ⟨hb.symm,ha⟩
  let q := l.append (Walk.cons h.1 (Walk.cons h.2 r))
  refine ⟨q.toSubgraph, ⟨_,_,q,?_,rfl⟩, fun w => ?_⟩
  · simp only [q,Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons]
    refine List.nodup_append.mpr ⟨hl,List.nodup_cons.mpr ⟨hx.2,hr⟩,?_⟩
    intro y hy z hz hyz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx.1 (hyz ▸ hy)
    · exact hd _ hy _ hz hyz
  · have swap : (w = s(x,a) ∨ w = s(x,b)) ↔ (w = s(c,x) ∨ w = s(x,d)) := by
      rw [Sym2.eq_swap (a := c) (b := x)]
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact or_comm
    rw [swap, ← eq]
    simp only [q,Walk.mem_edges_toSubgraph,Walk.edges_append, Walk.edges_cons,
      List.mem_append,List.mem_cons]
    by_cases hw : w = s(c,d)
    · subst w; simp [hn1,hn2]
    · tauto

/-- Traverse a cycle from the vertex immediately after edge c to the vertex before it. -/
private theorem cut_cycle {V : Type*} {G : SimpleGraph V} (x : V)
    (n c : ℕ) (hn : 1 < n) (hc : c < n) (F : ℕ → V) (hF : F n = F 0)
    (hne : ∀ j, j < n → F j ≠ x)
    (hinj : ∀ j k, j < n → k < n → F j = F k → j = k)
    (had : ∀ j, j < n → G.Adj (F j) (F (j+1))) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ x ∉ p.support ∧
      ∀ w, w ∈ p.edges ↔ ∃ j, j < n ∧ j ≠ c ∧ w = s(F j,F (j+1)) := by
  let r (i : ℕ) := if i < n then i else i-n
  let g (i : ℕ) := F (r i)
  have lt {i} (h : i < 2*n) : r i < n := by unfold r; split <;> omega
  have step {i} (h : i+1 < 2*n) : g (i+1) = F (r i+1) := by
    unfold g r
    split_ifs <;> first | rfl | (apply congrArg F; omega) | (rw [show i+1 = n by omega, Nat.sub_self, hF])
  have end_eq : c+1+(n-1) = c+n := by omega
  obtain ⟨p,hp,hs,he⟩ := segment (G := G) g (c+1) (n-1)
    (by
      intro i j hi hi' hj hj' eq
      have := hinj _ _ (lt (by omega : i < 2*n)) (lt (by omega : j < 2*n)) eq
      unfold r at this
      split_ifs at this <;> omega)
    (by
      intro i hi hi'
      rw [step (by omega)]
      exact had _ (lt (by omega)))
  refine ⟨_,_,p,hp,?_,fun w => ?_⟩
  · intro hx
    obtain ⟨i,hi,hi',eq⟩ := hs _ hx
    exact hne _ (lt (by omega : i < 2*n)) eq.symm
  · rw [← Walk.mem_edgeSet, he, end_eq]
    constructor
    · rintro ⟨i,hi,hi',rfl⟩
      rw [step (by omega)]
      exact ⟨r i,lt (by omega),by unfold r; split <;> omega,rfl⟩
    · rintro ⟨j,hj,hjc,rfl⟩
      let i := if c < j then j else j+n
      have hi : c+1 ≤ i ∧ i < c+n := by unfold i; split <;> omega
      have hr : r i = j := by unfold r i; split_ifs <;> omega
      refine ⟨i,hi.1,hi.2,?_⟩
      rw [step (by omega),show g i = F j from congrArg F hr,hr]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos583.erdos_583.R3.lean
private theorem transportBound {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {J : SimpleGraph W} (N : ℕ) (e : G ≃g J) (D : Finset G.Subgraph)
    (hp : ∀ H ∈ D, IsPathSubgraph H) (hd : IsDecomposition G D)
    (hc : D.card ≤ N) :
    ∃ E : Finset J.Subgraph, (∀ H ∈ E, IsPathSubgraph H) ∧ IsDecomposition J E ∧
      E.card ≤ N := by
  classical
  let g := Subgraph.map e.toHom
  have inj : Function.Injective (Sym2.map e.toHom) := Sym2.map.injective e.injective
  refine ⟨D.image g, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨u, v, p, h, rfl⟩ := hp _ hH
    exact ⟨_, _, p.map e.toHom, h.map e.injective, (Walk.toSubgraph_map ..).symm⟩
  · intro K hK L hL hn
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hL
    change Disjoint ((A.map e.toHom).edgeSet) ((B.map e.toHom).edgeSet)
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    apply Set.disjoint_left.2
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.1 (hd.1 hA hB (fun h ↦ hn (congrArg g h))) ha (inj hab ▸ hb)
  · ext z
    induction z using Sym2.inductionOn with
    | _ x y =>
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨K, _, h⟩
        exact K.adj_sub h
      · intro h
        have hm : s(e.symm x, e.symm y) ∈ G.edgeSet := e.symm.toHom.map_adj h
        rw [← hd.2] at hm
        obtain ⟨A, hA, ha⟩ := (show ∃ A ∈ D, s(e.symm x, e.symm y) ∈ A.edgeSet by simpa using hm)
        refine ⟨g A, ⟨A, hA, rfl⟩, ?_⟩
        change _ ∈ (A.map e.toHom).edgeSet
        rw [Subgraph.edgeSet_map]
        exact ⟨_, ha, by simp [Sym2.map_mk]⟩
  · exact Finset.card_image_le.trans hc


/-- Delete an edge incident to a degree-one vertex of the path. -/
private theorem clip {V : Type*} {H : SimpleGraph V} {T : H.Subgraph}
    (hp : IsPathSubgraph T) (e : Sym2 V) (a : V) (ha : a ∈ e)
    (leaf : ∀ w ∈ T.edgeSet, a ∈ w → w = e) :
    ∃ S : H.Subgraph, IsPathSubgraph S ∧ ∀ w, w ∈ S.edgeSet ↔ w ∈ T.edgeSet ∧ w ≠ e := by
  by_cases he : e ∈ T.edgeSet
  · obtain ⟨u,v,p,hp,rfl⟩ := hp
    rw [Walk.mem_edges_toSubgraph] at he
    obtain ⟨c,d,h,l,r,rfl,rfl⟩ := walk_split_at_edge p he
    have nd := hp.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_cons] at nd
    have hn1 : s(c,d) ∉ l.edges := fun ht =>
      (List.nodup_append.mp nd).2.2 _ ht _ (List.mem_cons_self ..) rfl
    have hn2 := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons] at hp
    obtain ⟨hl,hr,_⟩ := List.nodup_append.mp hp
    simp only [Walk.mem_edges_toSubgraph,Walk.edges_append,Walk.edges_cons,
      List.mem_append,List.mem_cons] at leaf ⊢
    rcases Sym2.mem_iff.mp ha with hca|hda
    · subst a
      have empty : l.edges = [] := by
        by_contra hne
        have hmem := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
          (mt Walk.edges_eq_nil.mpr hne)).mp l.end_mem_support
        obtain ⟨w,hw,hwc⟩ := hmem
        exact hn1 ((leaf w (Or.inl hw) hwc) ▸ hw)
      refine ⟨r.toSubgraph,⟨_,_,r,(Walk.isPath_def _).mpr hr,rfl⟩,fun w => ?_⟩
      rw [Walk.mem_edges_toSubgraph,empty]
      by_cases eq : w = s(c,d)
      · subst w; simp [hn2]
      · simp [eq]
    · subst a
      have empty : r.edges = [] := by
        by_contra hne
        obtain ⟨w,hw,hwc⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
          (mt Walk.edges_eq_nil.mpr hne)).mp r.start_mem_support
        exact hn2 ((leaf w (Or.inr (Or.inr hw)) hwc) ▸ hw)
      refine ⟨l.toSubgraph,⟨_,_,l,(Walk.isPath_def _).mpr hl,rfl⟩,fun w => ?_⟩
      rw [Walk.mem_edges_toSubgraph,empty]
      by_cases eq : w = s(c,d)
      · subst w; simp [hn1]
      · simp [eq]
  · exact ⟨T,hp,fun w => ⟨fun hw => ⟨hw,by rintro rfl; contradiction⟩,And.left⟩⟩

/-- Removing an exposed edge costs no additional paths. -/
private theorem erase_exposed {V : Type*} (H J : SimpleGraph V)
    (D : Finset H.Subgraph) (hp : ∀ T ∈ D, IsPathSubgraph T) (hd : IsDecomposition H D)
    (e : Sym2 V) (hj : ∀ w, w ∈ J.edgeSet ↔ w ∈ H.edgeSet ∧ w ≠ e)
    (T : H.Subgraph) (ht : T ∈ D) (he : e ∈ T.edgeSet) (a : V) (ha : a ∈ e)
    (leaf : ∀ w ∈ T.edgeSet, a ∈ w → w = e) :
    ∃ E : Finset J.Subgraph, (∀ U ∈ E, IsPathSubgraph U) ∧ IsDecomposition J E ∧
      E.card ≤ D.card := by
  classical
  have one (U : D) : ∃ S : J.Subgraph, IsPathSubgraph S ∧
      ∀ w, w ∈ S.edgeSet ↔ w ∈ U.val.edgeSet ∧ w ≠ e := by
    have hl (w) (hw : w ∈ U.val.edgeSet) (h : a ∈ w) : w = e ∨ e ∉ U.val.edgeSet := by
      by_cases he' : e ∈ U.val.edgeSet
      · have eq : U.val = T := by
          by_contra hn
          exact Set.disjoint_left.mp (hd.1 U.property ht hn) he' he
        exact Or.inl (leaf w (eq ▸ hw) h)
      exact Or.inr he'
    obtain ⟨S,hs,mem⟩ : ∃ S : H.Subgraph, IsPathSubgraph S ∧
        ∀ w, w ∈ S.edgeSet ↔ w ∈ U.val.edgeSet ∧ w ≠ e := by
      by_cases h : e ∈ U.val.edgeSet
      · exact clip (hp _ U.property) e a ha (fun w hw hx => (hl _ hw hx).resolve_right (not_not.mpr h))
      exact ⟨_,hp _ U.property,fun w => ⟨fun hw => ⟨hw,by rintro rfl; contradiction⟩,And.left⟩⟩
    obtain ⟨u,v,p,hpp,rfl⟩ := hs
    have sub : ∀ w ∈ p.edges, w ∈ J.edgeSet := by
      intro w hw
      have hw' := (mem w).mp ((Walk.mem_edges_toSubgraph _).mpr hw)
      exact (hj w).mpr ⟨U.val.edgeSet_subset hw'.1,hw'.2⟩
    exact ⟨(p.transfer J sub).toSubgraph,⟨_,_,_,hpp.transfer sub,rfl⟩,
      fun w => by simpa only [Walk.mem_edges_toSubgraph,Walk.edges_transfer] using mem w⟩
  choose F path mem using one
  refine ⟨Finset.univ.image F,?_,⟨?_,?_⟩,Finset.card_image_le.trans (by simp)⟩
  · intro U hU
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hU
    exact path i
  · intro U hU W hW hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hW
    exact Set.disjoint_left.mpr fun w hw hw' => Set.disjoint_left.mp
      (hd.1 i.property k.property (fun eq => hn (congrArg F (Subtype.ext eq))))
      ((mem i w).mp hw).1 ((mem k w).mp hw').1
  · ext w
    rw [hj,←hd.2]
    simp only [Set.mem_iUnion,exists_prop,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,hw⟩
      exact ⟨⟨_,i.property,((mem i _).mp hw).1⟩,((mem i _).mp hw).2⟩
    · rintro ⟨⟨T,hT,hw⟩,hne⟩
      exact ⟨_,⟨⟨T,hT⟩,rfl⟩,(mem ⟨T,hT⟩ _).mpr ⟨hw,hne⟩⟩

private theorem complete_hub {V : Type*} (G : SimpleGraph V) (x a b : V)
    (hab : ¬ G.Adj a b)
    (gap : ∀ y z, y ≠ x → z ≠ x → y ≠ z → ¬ G.Adj y z → s(y,z) = s(a,b)) :
    ∃ H : SimpleGraph V, (∀ y, H.Adj x y ↔ G.Adj x y) ∧
      (∀ y z, y ≠ x → z ≠ x → y ≠ z → H.Adj y z) ∧
      (∀ y z, G.Adj y z ↔ H.Adj y z ∧ s(y,z) ≠ s(a,b)) := by
  let H : SimpleGraph V := {
    Adj := fun y z => G.Adj y z ∨ (y ≠ x ∧ z ≠ x ∧ y ≠ z)
    symm := ⟨fun _ _ h => h.imp (fun h => h.symm) (fun h => ⟨h.2.1,h.1,h.2.2.symm⟩)⟩
    loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.2.2 rfl)⟩ }
  refine ⟨H,fun y => by simp [H],fun y z hy hz h => Or.inr ⟨hy,hz,h⟩,fun y z => ?_⟩
  constructor
  · exact fun h => ⟨Or.inl h,fun he => hab (show s(a,b) ∈ G.edgeSet by rw [← he]; exact h)⟩
  · rintro ⟨h,hn⟩
    rcases h with h|⟨hy,hz,h⟩
    · exact h
    · exact of_not_not fun he => hn (gap y z hy hz h he)

/-- A permutation fixing x can move an ordered pair to any pair with the
same two adjacency flags at x. -/
private theorem perm_pair {V : Type*} (P : V → Prop) (x u v a b : V)
    (ux : u ≠ x) (vx : v ≠ x) (uv : u ≠ v)
    (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b)
    (ha : P u ↔ P a) (hb : P v ↔ P b) :
    ∃ σ : Equiv.Perm V, σ x = x ∧ σ u = a ∧ σ v = b ∧ ∀ w, P (σ w) ↔ P w := by
  classical
  have sw {i j : V} (h : P i ↔ P j) (w : V) : P (Equiv.swap i j w) ↔ P w := by
    by_cases hi : w = i
    · subst w; simpa using h.symm
    by_cases hj : w = j
    · subst w; simpa using h
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  let τ := Equiv.swap u a
  have hτ : τ x = x := Equiv.swap_apply_of_ne_of_ne ux.symm ax.symm
  have hτu : τ u = a := Equiv.swap_apply_left .. 
  have hv : τ v ≠ x := fun h => vx (τ.injective (h.trans hτ.symm))
  have hv' : τ v ≠ a := fun h => uv (τ.injective (hτu.trans h.symm))
  refine ⟨τ.trans (Equiv.swap (τ v) b),?_,?_,?_,fun w => ?_⟩
  · simp only [Equiv.trans_apply,hτ,Equiv.swap_apply_of_ne_of_ne hv.symm bx.symm]
  · simp only [Equiv.trans_apply,hτu,Equiv.swap_apply_of_ne_of_ne hv'.symm ab]
  · exact Equiv.swap_apply_left ..
  · exact (sw ((sw ha v).trans hb) (τ w)).trans (sw ha w)

set_option maxHeartbeats 1000000 in
private theorem realize_gap {V : Type*} [Fintype V] {H G : SimpleGraph V} {x a b : V}
    (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b)
    (cl : ∀ y z, y ≠ x → z ≠ x → y ≠ z → H.Adj y z)
    (gap : ∀ y z, G.Adj y z ↔ H.Adj y z ∧ s(y,z) ≠ s(a,b))
    {N : ℕ} {D : Finset H.Subgraph} (hp : ∀ T ∈ D, IsPathSubgraph T)
    (hd : IsDecomposition H D) (hc : D.card ≤ N)
    {T : H.Subgraph} (ht : T ∈ D) (u v : V) (ux : u ≠ x) (vx : v ≠ x)
    (he : s(u,v) ∈ T.edgeSet)
    (leaf : ∀ w ∈ T.edgeSet, u ∈ w → w = s(u,v))
    (flags : ((H.Adj x u ↔ H.Adj x a) ∧ (H.Adj x v ↔ H.Adj x b)) ∨
             ((H.Adj x u ↔ H.Adj x b) ∧ (H.Adj x v ↔ H.Adj x a))) :
    ∃ E : Finset G.Subgraph, (∀ U ∈ E, IsPathSubgraph U) ∧ IsDecomposition G E ∧ E.card ≤ N := by
  have uv : u ≠ v := (show H.Adj u v from T.adj_sub he).ne
  obtain ⟨σ,fix,pair,sp⟩ : ∃ σ : Equiv.Perm V, σ x = x ∧ s(σ u,σ v) = s(a,b) ∧
      ∀ w, H.Adj x (σ w) ↔ H.Adj x w := by
    rcases flags with h|h
    · obtain ⟨σ,hx,hu,hv,hw⟩ := perm_pair (H.Adj x) x u v a b ux vx uv ax bx ab h.1 h.2
      exact ⟨σ,hx,by rw [hu,hv],hw⟩
    · obtain ⟨σ,hx,hu,hv,hw⟩ := perm_pair (H.Adj x) x u v b a ux vx uv bx ax ab.symm h.1 h.2
      exact ⟨σ,hx,by rw [hu,hv,Sym2.eq_swap],hw⟩
  have same (y z : V) : H.Adj (σ y) (σ z) ↔ H.Adj y z := by
    by_cases hy : y = x
    · subst y; rw [fix,sp]
    by_cases hz : z = x
    · subst z; rw [fix,adj_comm,sp,adj_comm]
    by_cases h : y = z
    · subst z; simp
    exact iff_of_true (cl _ _ (fix ▸ σ.injective.ne hy) (fix ▸ σ.injective.ne hz)
      (σ.injective.ne h)) (cl _ _ hy hz h)
  have hj (w) : w ∈ (G.comap σ).edgeSet ↔ w ∈ H.edgeSet ∧ w ≠ s(u,v) := by
    induction w using Sym2.inductionOn with
    | _ y z =>
      change G.Adj (σ y) (σ z) ↔ H.Adj y z ∧ _
      rw [gap,same,←pair]
      have h := Sym2.map.injective σ.injective
      exact and_congr_right fun _ => not_congr (h.eq_iff (a := s(y,z)) (b := s(u,v)))
  obtain ⟨E,hp',hd',hc'⟩ := erase_exposed H _ D hp hd _ hj T ht he u (by simp) leaf
  exact transportBound N (Iso.comap σ G) E hp' hd' (hc'.trans hc)

set_option maxHeartbeats 6000000 in
/-- Walecki cycles with prescribed cuts. Each antipodal pair occurs in a
different cycle. The cuts may lie at either end of the original row. -/
private theorem cycle_system {V : Type*} (G : SimpleGraph V) (X x : V)
    (m : ℕ) (hm : 0 < m) (hx : x ≠ X)
    (cl : ∀ y z, y ≠ X → z ≠ X → y ≠ z → G.Adj y z)
    (v : ℕ → V) (hne : ∀ j, j < 2*m → v j ≠ x)
    (hout : ∀ j, j < 2*m → v j ≠ X)
    (hinj : ∀ j k, j < 2*m → k < 2*m → v j = v k → j = k)
    (hall : ∀ y, y ≠ X → y ≠ x → ∃ j, j < 2*m ∧ v j = y)
    (K : ℕ → Sym2 V) (hK0 : K 0 = s(x,v 0))
    (hK : ∀ i, 0 < i → i < m →
       K i = s(v (i-1),v i) ∨ K i = s(v (i+m-1),v (i+m))) :
    ∃ C : Fin m → Set (Sym2 V),
      (∀ i k w, w ∈ C i → w ∈ C k → i = k) ∧
      (∀ i w, w ∈ C i → X ∉ w) ∧
      (∀ y z, G.Adj y z → y ≠ X → z ≠ X → ∃ i, s(y,z) ∈ C i) ∧
      (∀ i : Fin m, K i ∈ C i) ∧
      (∀ i a b, a < m → b < m → s(v a,v (a+m)) ∈ C i → s(v b,v (b+m)) ∈ C i → a = b) ∧
      (s(x,v m) ∈ C ⟨0,hm⟩ ∧ ∀ w ∈ C ⟨0,hm⟩, x ∈ w → w ≠ K 0 → w = s(x,v m)) ∧
      (∀ i : Fin m, ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ X ∉ p.support ∧
        ∀ e, e ∈ p.edges ↔ e ∈ C i ∧ e ≠ K i) := by
  classical
  let vertex (m i j : ℕ) : ℕ :=
    if j % 2 = 0 then i + j / 2
    else if j / 2 < i then i - (j / 2 + 1) else i + 2 * m - (j / 2 + 1)
  let f (i j : ℕ) := v (vertex m i j)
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
  let C (i : Fin m) : Set (Sym2 V) := {w | ∃ j, j ≤ 2*m ∧ w = E i j}
  have uniq {i k : Fin m} {w} (hi : w ∈ C i) (hk : w ∈ C k) : i = k := by
    obtain ⟨j,hj,rfl⟩ := hi
    obtain ⟨l,hl,h⟩ := hk
    exact Fin.ext (unique i.isLt hj k.isLt hl h).1
  have cut (i : Fin m) : K i ∈ C i := by
    have hi := i.isLt
    by_cases h : i.val = 0
    · exact ⟨2*m,le_rfl,by rw [h,hK0,edgeBack]⟩
    rcases hK i (by omega) hi with a|a
    · refine ⟨0,by omega,?_⟩
      rw [a,Sym2.eq_swap]
      unfold E
      rw [base (by omega : 0 < 2*m),first,base (by omega : 0+1 < 2*m)]
      have hh : vertex m i 1 = i.val-1 := by norm_num [vertex]; omega
      simp [f,hh]
    · refine ⟨2*m-2,by omega,?_⟩
      unfold E
      rw [a,show 2*m-2+1 = 2*m-1 by omega,base (by omega : 2*m-2 < 2*m),
        base (by omega : 2*m-1 < 2*m),last hi]
      have hh : vertex m i (2*m-2) = i.val+m-1 := by unfold vertex; split_ifs <;> omega
      simp only [f,hh]
  have outside {i j : ℕ} (hi : i < m) (hj : j ≤ 2*m+1) : F i j ≠ X := by
    unfold F
    split_ifs with h
    · exact hout _ (vertex_lt hi h)
    · exact hx
    · exact hout _ (by omega)
  have pairs {a b : ℕ} (ha : a < 2*m) (hb : b < 2*m) (hn : a ≠ b) :
      s(v a,v b) ∈ C ⟨color m a b,color_lt ha hb⟩ := by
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
    rcases pos_step ha hb hn with h | h
    · obtain ⟨j,hj,eq⟩ := step ha hb h
      exact ⟨j,hj,eq⟩
    · obtain ⟨j,hj,eq⟩ := step hb ha h
      exact ⟨j,hj,by rwa [Sym2.eq_swap]⟩
  refine ⟨C,fun _ _ _ => uniq,?_,?_,cut,?_,?_,?_⟩
  · rintro i w ⟨j,hj,rfl⟩
    simp only [E,Sym2.mem_iff]
    exact not_or.mpr ⟨(outside i.isLt (by omega)).symm,(outside i.isLt (by omega)).symm⟩
  · intro y z had hy' hz'
    have spoke {w : V} (hw' : w ≠ X) (hw : w ≠ x) : ∃ i, s(x,w) ∈ C i := by
      obtain ⟨r,hr,rfl⟩ := hall w hw' hw
      by_cases h : r < m
      · exact ⟨⟨r,h⟩,2*m,le_rfl,(edgeBack r).symm⟩
      · refine ⟨⟨r-m,by omega⟩,2*m-1,by omega,?_⟩
        dsimp
        rw [edgeLast (by omega), Nat.sub_add_cancel (by omega), Sym2.eq_swap]
    by_cases hy : y = x
    · subst y; exact spoke hz' had.ne.symm
    by_cases hz : z = x
    · subst z; rw [Sym2.eq_swap]; exact spoke hy' hy
    obtain ⟨a,ha,rfl⟩ := hall y hy' hy
    obtain ⟨b,hb,rfl⟩ := hall z hz' hz
    exact ⟨_,pairs ha hb (fun eq => had.ne (congrArg v eq))⟩
  · intro i a b ha hb ha' hb'
    have hh := congrArg Fin.val ((uniq (pairs (by omega) (by omega) (by omega)) ha').trans
      (uniq hb' (pairs (by omega) (by omega) (by omega))))
    dsimp only [color] at hh
    split_ifs at hh <;> omega
  · constructor
    · refine ⟨2*m-1,by omega,?_⟩
      change s(x,v m) = E 0 (2*m-1)
      rw [edgeLast hm,zero_add,Sym2.eq_swap]
    · rintro w ⟨j,hj,rfl⟩ h hn
      change x ∈ E 0 j at h
      have := (contains hm hj).mp h
      rcases show j = 2*m-1 ∨ j = 2*m by omega with rfl|rfl
      · change E 0 (2*m-1) = _
        rw [edgeLast hm,zero_add,Sym2.eq_swap]
      · exact (hn ((edgeBack 0).trans hK0.symm)).elim
  · intro i
    obtain ⟨c,hc,he⟩ := cut i
    have hi := i.isLt
    have close : F i (2*m+1) = F i 0 := by rw [back,base (by omega : 0 < 2*m),first]
    have noDup (j k : ℕ) (hj : j < 2*m+1) (hk : k < 2*m+1)
        (eq : F i j = F i k) : j = k := by
      by_cases a : j < 2*m <;> by_cases b : k < 2*m
      · rw [base a,base b] at eq; exact inj hi a b eq
      · rw [base a,show k = 2*m by omega,apex] at eq; exact (away hi a eq).elim
      · rw [base b,show j = 2*m by omega,apex] at eq; exact (away hi b eq.symm).elim
      · omega
    obtain ⟨u,w,p,hp,hx',mem⟩ := cut_cycle (G := G) X (2*m+1) c (by omega) (by omega)
      (F i) close (fun j hj => outside hi (by omega)) noDup (by
        intro j hj
        apply cl _ _ (outside hi (by omega)) (outside hi (by omega))
        intro eq
        by_cases h : j+1 < 2*m+1
        · have := noDup _ _ hj h eq; omega
        rw [show j+1 = 2*m+1 by omega,close] at eq
        have := noDup _ _ hj (by omega) eq
        omega)
    refine ⟨u,w,p,hp,hx',fun e => ?_⟩
    rw [mem,he]
    constructor
    · rintro ⟨j,hj,hjc,rfl⟩
      exact ⟨⟨j,by omega,rfl⟩,fun eq => hjc (unique hi (by omega) hi hc eq).2⟩
    · rintro ⟨⟨j,hj,rfl⟩,hd⟩
      exact ⟨j,by omega,fun eq => hd (congrArg (E i) eq),rfl⟩

set_option maxHeartbeats 5000000 in
/-- Assemble the paths. B receives all cuts and all selected antipodes.
Each affected cycle gets both spokes in exchange for its antipode. -/
private theorem assemble {V : Type*} (G : SimpleGraph V) (x z : V)
    (m q lo : ℕ) (hq : lo+q ≤ m) (v : ℕ → V)
    (hinj : ∀ a b, a < 2*m → b < 2*m → v a = v b → a = b)
    (hnz : ∀ a, a < 2*m → v a ≠ z)
    (hs : ∀ a, a < 2*m → (G.Adj x (v a) ↔ (lo ≤ a ∧ a < lo+q) ∨ m+lo ≤ a ∧ a < m+lo+q))
    (hall : ∀ y, y ≠ x → y ≠ z → ∃ a, a < 2*m ∧ v a = y)
    (C : Fin m → Set (Sym2 V)) (K : ℕ → Sym2 V)
    (uniq : ∀ i k w, w ∈ C i → w ∈ C k → i = k)
    (out : ∀ i w, w ∈ C i → x ∉ w)
    (cover : ∀ y w, G.Adj y w → y ≠ x → w ≠ x → ∃ i, s(y,w) ∈ C i)
    (cut : ∀ i : Fin m, K i ∈ C i)
    (rainbow : ∀ i a b, a < m → b < m → s(v a,v (a+m)) ∈ C i → s(v b,v (b+m)) ∈ C i → a = b)
    (rows : ∀ i : Fin m, ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ x ∉ p.support ∧
        ∀ e, e ∈ p.edges ↔ e ∈ C i ∧ e ≠ K i)
    (avoid : ∀ i r, i < m → (lo ≤ r ∧ r < lo+q) → K i ≠ s(v r,v (r+m)))
    (hm0 : 0 < m) (L : V) (zx : z ≠ x)
    (side : s(z,L) ∈ C ⟨0,hm0⟩ ∧ ∀ w ∈ C ⟨0,hm0⟩, z ∈ w → w ≠ K 0 → w = s(z,L))
    (diff : s(z,L) ≠ K 0)
    (B : G.Subgraph) (hB : IsPathSubgraph B)
    (extra : ∀ w, w ∈ B.edgeSet ↔ (∃ i : Fin m, w = K i) ∨
      (∃ r, (lo ≤ r ∧ r < lo+q) ∧ w = s(v r,v (r+m))) ∨ (G.Adj x z ∧ w = s(x,z))) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ m+1 ∧ B ∈ D ∧ ∃ T ∈ D, s(z,L) ∈ T.edgeSet ∧
        ∀ w ∈ T.edgeSet, z ∈ w → w = s(z,L) := by
  classical
  let A (r : ℕ) := s(v r,v (r+m))
  let S (r : ℕ) (w : Sym2 V) := w = s(x,v r) ∨ w = s(x,v (r+m))
  have ax (r : ℕ) (hr : (lo ≤ r ∧ r < lo+q)) : G.Adj x (v r) := (hs _ (by omega)).mpr (by omega)
  have bx (r : ℕ) (hr : (lo ≤ r ∧ r < lo+q)) : G.Adj x (v (r+m)) := (hs _ (by omega)).mpr (by omega)
  have sx {r w} (h : S r w) : x ∈ w := by rcases h with rfl|rfl <;> simp
  have same {a b : ℕ} (ha : a < 2*m) (hb : b < 2*m)
      (h : s(x,v a) = s(x,v b)) : a = b := by
    apply hinj _ _ ha hb
    rcases Sym2.eq_iff.mp h with ⟨_,h⟩|⟨h,h'⟩
    · exact h
    · exact h'.trans h
  have one (i : Fin m) : ∃ H : G.Subgraph, IsPathSubgraph H ∧ ∀ w, w ∈ H.edgeSet ↔
      (w ∈ C i ∧ w ≠ K i ∧ ¬ ∃ r, (lo ≤ r ∧ r < lo+q) ∧ w = A r) ∨
      ∃ r, (lo ≤ r ∧ r < lo+q) ∧ A r ∈ C i ∧ S r w := by
    obtain ⟨u,w,p,hp,hx,mem⟩ := rows i
    by_cases h : ∃ r, (lo ≤ r ∧ r < lo+q) ∧ A r ∈ C i
    · obtain ⟨r,hr,ha⟩ := h
      obtain ⟨H,hH,hm⟩ := insert_vertex p hp hx
        ((mem _).mpr ⟨ha,(avoid _ _ i.isLt hr).symm⟩) (ax r hr) (bx r hr)
      have only {k} (hk : (lo ≤ k ∧ k < lo+q)) (hh : A k ∈ C i) : k = r :=
        rainbow i k r (by omega) (by omega) hh ha
      refine ⟨H,hH,fun e => ?_⟩
      rw [hm,mem]
      constructor
      · rintro (⟨⟨hc,hk⟩,hd⟩|hs')
        · refine Or.inl ⟨hc,hk,?_⟩
          rintro ⟨k,hkk,rfl⟩
          exact hd (congrArg A (only hkk hc))
        · exact Or.inr ⟨r,hr,ha,hs'⟩
      · rintro (⟨hc,hk,hd⟩|⟨k,hk,hc,hs'⟩)
        · exact Or.inl ⟨⟨hc,hk⟩,fun eq => hd ⟨r,hr,eq⟩⟩
        · rw [only hk hc] at hs'
          exact Or.inr hs'
    · refine ⟨p.toSubgraph,⟨_,_,p,hp,rfl⟩,fun e => ?_⟩
      rw [Walk.mem_edges_toSubgraph,mem]
      constructor
      · rintro ⟨hc,hd⟩
        refine Or.inl ⟨hc,hd,?_⟩
        rintro ⟨r,hr,rfl⟩
        exact h ⟨r,hr,hc⟩
      · rintro (⟨hc,hk,_⟩|⟨k,hk,hc,_⟩)
        · exact ⟨hc,hk⟩
        · exact (h ⟨k,hk,hc⟩).elim
  choose H path mem using one
  let D := insert B (Finset.univ.image H)
  have splitD {T : G.Subgraph} (h : T ∈ D) : T = B ∨ ∃ i, H i = T := by
    simpa [D] using h
  have disj (i : Fin m) : Disjoint B.edgeSet (H i).edgeSet := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    rcases (mem i _).mp hw' with ⟨hc,hk,hd⟩|⟨r,hr,ha,hs'⟩
    · rcases (extra _).mp hw with ⟨k,rfl⟩|h|⟨_,rfl⟩
      · exact hk (congrArg (fun j : Fin m => K j) (uniq k i _ (cut k) hc))
      · exact hd h
      · exact out _ _ hc (by simp)
    · rcases (extra _).mp hw with ⟨k,rfl⟩|⟨k,hk,rfl⟩|⟨_,rfl⟩
      · exact out _ _ (cut k) (sx hs')
      · have h := sx hs'
        simp only [Sym2.mem_iff] at h
        exact h.elim (ax k hk).ne (bx k hk).ne
      · have ne {j} (hj : j < 2*m) (eq : s(x,z) = s(x,v j)) : False := by
          apply hnz j hj
          rcases Sym2.eq_iff.mp eq with ⟨_,h⟩|⟨h,h'⟩
          · exact h.symm
          · exact (h'.trans h).symm
        exact hs'.elim (ne (by omega)) (ne (by omega))
  have hm (i : Fin m) : H i ∈ D := Finset.mem_insert_of_mem (Finset.mem_image_of_mem H (Finset.mem_univ i))
  have allSpokes {y} (h : G.Adj x y) : ∃ T ∈ D, s(x,y) ∈ T.edgeSet := by
    by_cases hy : y = z
    · subst y; exact ⟨B,Finset.mem_insert_self ..,(extra _).mpr (Or.inr (Or.inr ⟨h,rfl⟩))⟩
    obtain ⟨j,hj,rfl⟩ := hall y h.ne.symm hy
    obtain ⟨r,hr,hj'⟩ : ∃ r, (lo ≤ r ∧ r < lo+q) ∧ (j = r ∨ j = r+m) := by
      rcases (hs j hj).mp h with h|h
      · exact ⟨j,h,Or.inl rfl⟩
      · exact ⟨j-m,by omega,Or.inr (by omega)⟩
    have has : ∃ i, A r ∈ C i := by
      by_contra hh
      have hmem := (extra (A r)).mpr (Or.inr (Or.inl ⟨r,hr,rfl⟩))
      have ha : G.Adj (v r) (v (r+m)) := B.adj_sub hmem
      exact hh (cover _ _ ha (ax r hr).ne.symm (bx r hr).ne.symm)
    obtain ⟨i,hi⟩ := has
    refine ⟨H i,hm i,(mem i _).mpr (Or.inr ⟨r,hr,hi,?_⟩)⟩
    rcases hj' with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨D,?_,⟨?_,?_⟩,?_,Finset.mem_insert_self ..,?_⟩
  · intro T ht
    rcases splitD ht with rfl|⟨i,rfl⟩
    · exact hB
    · exact path i
  · intro T ht U hu hn
    rcases splitD ht with rfl|⟨i,rfl⟩ <;> rcases splitD hu with rfl|⟨k,rfl⟩
    · exact hn rfl |>.elim
    · exact disj k
    · exact (disj i).symm
    apply Set.disjoint_left.mpr
    intro w hw hw'
    apply hn
    apply congrArg H
    rcases (mem i _).mp hw with ⟨hc,_⟩|⟨r,hr,ha,hs'⟩ <;>
      rcases (mem k _).mp hw' with ⟨hc',_⟩|⟨s,hs'',ha',ht'⟩
    · exact uniq i k _ hc hc'
    · exact (out _ _ hc (sx ht')).elim
    · exact (out _ _ hc' (sx hs')).elim
    · have eq : r = s := by
        rcases hs' with rfl|rfl <;> rcases ht' with h|h <;>
          have := same (by omega) (by omega) h <;> omega
      subst s
      exact uniq i k _ ha ha'
  · ext w
    induction w using Sym2.inductionOn with
    | _ y t =>
      simp only [Set.mem_iUnion, exists_prop, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨T,_,ha⟩; exact T.adj_sub ha
      intro had
      by_cases h : y = x
      · subst y; exact allSpokes had
      by_cases h' : t = x
      · subst t
        obtain ⟨T,hT,he⟩ := allSpokes had.symm
        exact ⟨T,hT,by rwa [Sym2.eq_swap]⟩
      obtain ⟨i,hi⟩ := cover _ _ had h h'
      by_cases he : s(y,t) ∈ B.edgeSet
      · exact ⟨B,Finset.mem_insert_self ..,he⟩
      exact ⟨H i,hm i,(mem i _).mpr (Or.inl ⟨hi,
        fun eq => he ((extra _).mpr (Or.inl ⟨i,eq⟩)),
        fun hh => he ((extra _).mpr (Or.inr (Or.inl hh)))⟩)⟩
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (by simp)) _)

  · let i : Fin m := ⟨0,hm0⟩
    refine ⟨H i,hm i,(mem i _).mpr (Or.inl ⟨side.1,diff,?_⟩),?_⟩
    · rintro ⟨r,hr,h⟩
      rcases Sym2.eq_iff.mp h with ⟨he,_⟩|⟨he,_⟩ <;> exact hnz _ (by omega) he.symm
    · intro w hw hz
      rcases (mem i _).mp hw with ⟨ha,hk,_⟩|⟨r,hr,_,hh⟩
      · exact side.2 w ha hz hk
      · rcases hh with rfl|rfl <;> simp only [Sym2.mem_iff] at hz <;>
          exact (hz.elim zx (hnz _ (by omega)).symm).elim

/-- Order the other vertices by whether they have a spoke to x. -/
private theorem sorted_spokes {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V) (n : ℕ) (hn : Fintype.card V = n + 1) :
    ∃ (v : ℕ → V) (d : ℕ), d ≤ n ∧ (∀ j, j < n → v j ≠ x) ∧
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
  refine ⟨v,a,by omega,?_,?_,?_,?_⟩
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

/-- Put the distinguished clique vertex at index zero and the paired
neighbors at indices one through 2q. -/
private theorem paired_labels {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V) (m : ℕ) (hn : Fintype.card V = 2*m+2) :
    ∃ (u : ℕ → V) (q : ℕ), q ≤ m ∧
      (∀ j, j ≤ 2*m → u j ≠ x) ∧
      (∀ j k, j ≤ 2*m → k ≤ 2*m → u j = u k → j = k) ∧
      (∀ y, y ≠ x → ∃ j, j ≤ 2*m ∧ u j = y) ∧
      (∀ j, 0 < j → j ≤ 2*m → (G.Adj x (u j) ↔ j ≤ 2*q)) := by
  obtain ⟨w,d,hd,hw,hi,ha,hs⟩ := sorted_spokes G x (2*m+1) hn
  let q := (2*m+1-d)/2
  let r (j : ℕ) := if d%2 = 0 then 2*m-j else if j = 0 then 0 else 2*m+1-j
  have lt {j} (hj : j ≤ 2*m) : r j < 2*m+1 := by unfold r; split_ifs <;> omega
  have inv {j} (hj : j ≤ 2*m) : r (r j) = j := by unfold r; split_ifs <;> omega
  refine ⟨fun j => w (r j),q,by unfold q; omega,fun j hj => hw _ (lt hj),?_,?_,?_⟩
  · intro j k hj hk h
    have he := congrArg r (hi _ _ (lt hj) (lt hk) h)
    rwa [inv hj,inv hk] at he
  · intro y hy
    obtain ⟨j,hj,h⟩ := ha y hy
    have hj' : j ≤ 2*m := by omega
    exact ⟨r j,by have := lt hj'; omega,by dsimp; rw [inv hj',h]⟩
  · intro j hj hj'
    dsimp
    rw [hs _ (lt hj')]
    unfold r q
    split_ifs <;> omega


/-- Move the neighbor block to start immediately after index lo. -/
private theorem offset_labels {V : Type*} (G : SimpleGraph V) (x : V) (m q lo : ℕ)
    (hq : lo+q ≤ m) (w : ℕ → V) (hw : ∀ j, j ≤ 2*m → w j ≠ x)
    (hi : ∀ j k, j ≤ 2*m → k ≤ 2*m → w j = w k → j = k)
    (ha : ∀ y, y ≠ x → ∃ j, j ≤ 2*m ∧ w j = y)
    (hs : ∀ j, 0 < j → j ≤ 2*m → (G.Adj x (w j) ↔ j ≤ 2*q)) :
    ∃ u : ℕ → V, u 0 = w 0 ∧ (∀ j, j ≤ 2*m → u j ≠ x) ∧
      (∀ j k, j ≤ 2*m → k ≤ 2*m → u j = u k → j = k) ∧
      (∀ y, y ≠ x → ∃ j, j ≤ 2*m ∧ u j = y) ∧
      (∀ j, 0 < j → j ≤ 2*m → (G.Adj x (u j) ↔ lo < j ∧ j ≤ lo+2*q)) := by
  let r (j : ℕ) := if j = 0 then 0 else if j ≤ lo then 2*m-lo+j else j-lo
  have lt {j} (h : j ≤ 2*m) : r j ≤ 2*m := by unfold r; split_ifs <;> omega
  refine ⟨fun j => w (r j),by simp [r],fun j h => hw _ (lt h),?_,?_,?_⟩
  · intro j k hj hk eq
    have := hi _ _ (lt hj) (lt hk) eq
    unfold r at this
    split_ifs at this <;> omega
  · intro y hy
    obtain ⟨j,hj,h⟩ := ha y hy
    let k := if j = 0 then 0 else if j+lo ≤ 2*m then j+lo else j+lo-2*m
    have hk : r k = j := by unfold r k; split_ifs <;> omega
    exact ⟨k,by unfold k; split_ifs <;> omega,by dsimp; rw [hk,h]⟩
  · intro j hj hj'
    dsimp
    rw [hs _ (by unfold r; split_ifs <;> omega) (lt hj')]
    unfold r
    split_ifs <;> omega

set_option maxHeartbeats 12000000 in
/-- Select the consecutive block of q antipodal pairs beginning at lo.
Return the two exposed ends needed for subsequent edge deletion. -/
private theorem even_paths {V : Type*} (G : SimpleGraph V)
    (x : V) (m q lo : ℕ) (hm : 0 < m) (hq : lo+q ≤ m)
    (cl : ∀ y z, y ≠ x → z ≠ x → y ≠ z → G.Adj y z)
    (u : ℕ → V) (hu : ∀ j, j ≤ 2*m → u j ≠ x)
    (inj : ∀ j k, j ≤ 2*m → k ≤ 2*m → u j = u k → j = k)
    (all : ∀ y, y ≠ x → ∃ j, j ≤ 2*m ∧ u j = y)
    (adj : ∀ j, 0 < j → j ≤ 2*m → (G.Adj x (u j) ↔ lo < j ∧ j ≤ lo+2*q)) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ m+1 ∧
      (∃ B ∈ D, ∀ w, w ∈ B.edgeSet ↔
        (∃ i, i < m+q ∧ w = s(u i,u (i+1))) ∨ (G.Adj x (u 0) ∧ w = s(x,u 0))) ∧
      (∃ T ∈ D, ∃ L, L ≠ x ∧ (G.Adj x L ↔ lo = 0 ∧ 0 < q) ∧
        s(u 0,L) ∈ T.edgeSet ∧ ∀ w ∈ T.edgeSet, u 0 ∈ w → w = s(u 0,L)) := by
  classical
  let z := u 0
  let a (i : ℕ) := i + min (i-lo) q + 1
  let b (i : ℕ) := if i < lo then m+q+i+1 else if i < lo+q then 2*i-lo+2 else m+i+1
  let side (i : ℕ) := min (i-lo) q % 2
  let idx (i : ℕ) := if i < m then i else i-m
  let slot (i : ℕ) := if (i < m ↔ side (idx i) = 0) then a (idx i) else b (idx i)
  let v (i : ℕ) := u (slot i)
  have ix {i} (hi : i < 2*m) : idx i < m := by unfold idx; split <;> omega
  have bound {i} (hi : i < 2*m) : 0 < slot i ∧ slot i ≤ 2*m := by
    have := ix hi
    unfold slot a b
    split_ifs <;> omega
  have out (i) (hi : i < 2*m) : v i ≠ x := hu _ (bound hi).2
  have nz (i) (hi : i < 2*m) : v i ≠ z := fun h =>
    (bound hi).1.ne' (inj _ _ (bound hi).2 (by omega) h)
  have vi (i j) (hi : i < 2*m) (hj : j < 2*m) (h : v i = v j) : i = j := by
    have he := inj _ _ (bound hi).2 (bound hj).2 h
    have ii := ix hi
    have jj := ix hj
    have same : idx i = idx j := by
      unfold slot a b at he
      split_ifs at he <;> omega
    unfold slot at he
    rw [same] at he
    have ab : a (idx j) ≠ b (idx j) := by unfold a b; split_ifs <;> omega
    unfold idx at same
    split_ifs at same he <;> omega
  have order {i} (hi : i < m) :
      (side i = 0 → v i = u (a i) ∧ v (i+m) = u (b i)) ∧
      (side i ≠ 0 → v i = u (b i) ∧ v (i+m) = u (a i)) := by
    have hh : ¬ i+m < m := by omega
    constructor <;> intro h <;> simp [v,slot,idx,hi,hh,h]
  have va (y : V) (hy : y ≠ x) (hz : y ≠ z) : ∃ j, j < 2*m ∧ v j = y := by
    obtain ⟨j,hj,rfl⟩ := all y hy
    have hj0 : j ≠ 0 := fun h => hz (congrArg u h)
    obtain ⟨i,hi,h⟩ : ∃ i, i < m ∧ (a i = j ∨ b i = j) := by
      by_cases hl : j ≤ lo
      · exact ⟨j-1,by omega,Or.inl (by unfold a; omega)⟩
      by_cases h : j ≤ lo+2*q
      · refine ⟨(j+lo-1)/2,by omega,?_⟩
        unfold a b
        split_ifs <;> omega
      by_cases h' : j ≤ m+q
      · exact ⟨j-q-1,by omega,Or.inl (by unfold a; omega)⟩
      by_cases h'' : j ≤ m+q+lo
      · exact ⟨j-m-q-1,by omega,Or.inr (by unfold b; split_ifs <;> omega)⟩
      · exact ⟨j-m-1,by omega,Or.inr (by unfold b; split_ifs <;> omega)⟩
    by_cases s : side i = 0
    · obtain ⟨l,r⟩ := (order hi).1 s
      rcases h with h|h
      · exact ⟨i,by omega,by rw [l,h]⟩
      · exact ⟨i+m,by omega,by rw [r,h]⟩
    · obtain ⟨l,r⟩ := (order hi).2 s
      rcases h with h|h
      · exact ⟨i+m,by omega,by rw [r,h]⟩
      · exact ⟨i,by omega,by rw [l,h]⟩
  have hs (i) (hi : i < 2*m) : G.Adj x (v i) ↔ (lo ≤ i ∧ i < lo+q) ∨ m+lo ≤ i ∧ i < m+lo+q := by
    unfold v
    rw [adj _ (bound hi).1 (bound hi).2]
    have h := ix hi
    have step : (lo < slot i ∧ slot i ≤ lo+2*q) ↔ lo ≤ idx i ∧ idx i < lo+q := by
      unfold slot a b
      split_ifs <;> omega
    rw [step]
    unfold idx
    split <;> omega
  let K (i : ℕ) := s(u (i+min (i-lo) q),u (i+min (i-lo) q+1))
  have k0 : K 0 = s(z,v 0) := by
    rw [((order hm).1 (by simp [side])).1]
    simp [K,z,a]
  have ki (i) (hi : 0 < i) (hi' : i < m) :
      K i = s(v (i-1),v i) ∨ K i = s(v (i+m-1),v (i+m)) := by
    have p := order (by omega : i-1 < m)
    have t := order hi'
    have e : i+m-1 = i-1+m := by omega
    rw [e]
    change s(u (i+min (i-lo) q),u (a i)) = _ ∨ _
    by_cases s : side i = 0
    · left
      rw [(t.1 s).1]
      by_cases h : side (i-1) = 0
      · rw [(p.1 h).1,show a (i-1) = i+min (i-lo) q by unfold side at s h; unfold a; omega]
      · rw [(p.2 h).1,show b (i-1) = i+min (i-lo) q by unfold side at s h; unfold b; split_ifs <;> omega]
    · right
      rw [(t.2 s).2]
      by_cases h : side (i-1) = 0
      · rw [(p.1 h).2,show b (i-1) = i+min (i-lo) q by unfold side at s h; unfold b; split_ifs <;> omega]
      · rw [(p.2 h).2,show a (i-1) = i+min (i-lo) q by unfold side at s h; unfold a; omega]
  obtain ⟨C,uniq,noX,cov,cut,rain,side0,rows⟩ := cycle_system G x z m hm (hu _ (by omega : 0 ≤ 2*m))
    cl v nz out vi va K k0 ki
  have anti (r) (hr : lo ≤ r ∧ r < lo+q) : s(v r,v (r+m)) = s(u (2*r-lo+1),u (2*r-lo+2)) := by
    have p := order (by omega : r < m)
    have ha : a r = 2*r-lo+1 := by unfold a; omega
    have hb : b r = 2*r-lo+2 := by unfold b; split_ifs <;> omega
    by_cases s : side r = 0
    · rw [(p.1 s).1,(p.1 s).2,ha,hb]
    · rw [(p.2 s).1,(p.2 s).2,ha,hb,Sym2.eq_swap]
  have avoid (i r) (hi : i < m) (hr : lo ≤ r ∧ r < lo+q) : K i ≠ s(v r,v (r+m)) := by
    rw [anti r hr]
    intro he
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨h,h'⟩
    · have := inj _ _ (by omega) (by omega) h; omega
    · have := inj _ _ (by omega) (by omega) h
      have := inj _ _ (by omega) (by omega) h'
      omega
  let start := if G.Adj x z then 0 else 1
  let g (j : ℕ) := if j = 0 then x else u (j-1)
  have g0 : g 0 = x := by simp [g]
  have gs (j : ℕ) : g (j+1) = u j := by simp [g]
  have hs0 : start ≤ 1 := by unfold start; split <;> omega
  have end_eq : start + (m+q+1-start) = m+q+1 := by omega
  have distinct (i j) (h : i ≤ m+q+1) (h' : j ≤ m+q+1) (eq : g i = g j) : i = j := by
    cases i <;> cases j
    · rfl
    · rw [g0,gs] at eq; exact (hu _ (by omega) eq.symm).elim
    · rw [gs,g0] at eq; exact (hu _ (by omega) eq).elim
    · rw [gs,gs] at eq
      have := inj _ _ (by omega) (by omega) eq
      omega
  obtain ⟨p,hp,_,he⟩ := segment (G := G) g start (m+q+1-start)
    (fun i j _ h _ h' => distinct i j (by omega) (by omega))
    (by
      intro i ha hb
      cases i with
      | zero =>
        rw [g0,gs]
        change G.Adj x z
        by_contra h
        simp [start,h] at ha
      | succ j =>
        rw [gs,gs]
        refine cl _ _ (hu _ (by omega)) (hu _ (by omega)) ?_
        intro eq
        have := inj _ _ (by omega) (by omega) eq
        omega)
  have membership (w : Sym2 V) : w ∈ p.toSubgraph.edgeSet ↔
      (∃ i, i < m+q ∧ w = s(u i,u (i+1))) ∨ (G.Adj x (u 0) ∧ w = s(x,u 0)) := by
    rw [Walk.edgeSet_toSubgraph,he,end_eq]
    constructor
    · rintro ⟨j,hj,hj',rfl⟩
      cases j with
      | zero =>
        refine Or.inr ⟨?_,by rw [g0,gs]⟩
        change G.Adj x z
        by_contra h; simp [start,h] at hj
      | succ j =>
        exact Or.inl ⟨j,by omega,by rw [gs,gs]⟩
    · rintro (⟨i,hi,rfl⟩|⟨h,rfl⟩)
      · exact ⟨i+1,by omega,by omega,by rw [gs,gs]⟩
      · change G.Adj x z at h
        exact ⟨0,by simp [start,h],by omega,by rw [g0,gs]⟩
  have diff : s(z,v m) ≠ K 0 := by
    rw [k0]
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨_,h⟩ | ⟨h,_⟩
    · have := vi _ _ (by omega) (by omega) h; omega
    · exact nz _ (by omega) h.symm
  obtain ⟨D,hp',hd,hc,hB,T,hT,hL,hl⟩ := assemble G x z m q lo hq v vi nz hs va C K
    uniq noX cov cut rain rows avoid hm (v m) (hu 0 (by omega)) side0 diff
    p.toSubgraph ⟨_,_,p,hp,rfl⟩ (by
      intro w
      rw [membership]
      constructor
      · rintro (⟨j,hj,rfl⟩|h)
        · by_cases h : j < lo
          · exact Or.inl ⟨⟨j,by omega⟩,by
              change _ = s(u (j+min (j-lo) q),u (j+min (j-lo) q+1))
              rw [show j+min (j-lo) q = j by omega]⟩
          by_cases h' : j < lo+2*q
          · by_cases h'' : (j-lo)%2 = 0
            · let k := (j+lo)/2
              have hk : k+min (k-lo) q = j := by unfold k; omega
              refine Or.inl ⟨⟨k,by unfold k; omega⟩,?_⟩
              change _ = s(u (k+min (k-lo) q),u (k+min (k-lo) q+1))
              rw [hk]
            · let k := (j+lo)/2
              have hk : lo ≤ k ∧ k < lo+q := by unfold k; omega
              refine Or.inr (Or.inl ⟨k,hk,?_⟩)
              rw [anti _ hk,show 2*k-lo+1 = j by unfold k; omega,show 2*k-lo+2 = j+1 by unfold k; omega]
          · refine Or.inl ⟨⟨j-q,by omega⟩,?_⟩
            change _ = s(u (j-q+min (j-q-lo) q),u (j-q+min (j-q-lo) q+1))
            rw [show j-q+min (j-q-lo) q = j by omega]
        · exact Or.inr (Or.inr h)
      · rintro (⟨i,rfl⟩|⟨r,hr,rfl⟩|h)
        · exact Or.inl ⟨i.val+min (i.val-lo) q,by omega,rfl⟩
        · exact Or.inl ⟨2*r-lo+1,by omega,anti r hr⟩
        · exact Or.inr h)
  exact ⟨D,hp',hd,hc,⟨_,hB,membership⟩,T,hT,v m,out m (by omega),
    (hs m (by omega)).trans (by omega),hL,hl⟩

/-- Arbitrary spokes over a clique. -/
theorem even_clique_extension {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V) (m : ℕ) (hm : 0 < m) (hn : Fintype.card V = 2*m+2)
    (cl : ∀ y z, y ≠ x → z ≠ x → y ≠ z → G.Adj y z) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ m+1 := by
  obtain ⟨u,q,hq,hu,inj,all,adj⟩ := paired_labels G x m hn
  obtain ⟨D,hp,hd,hc,_⟩ := even_paths G x m q 0 hm (by omega) cl u hu inj all
    (fun j hj h => by rw [adj j hj h]; omega)
  exact ⟨D,hp,hd,hc⟩

set_option maxHeartbeats 3000000 in
/-- Delete a single clique edge. The extra nonneighbor c excludes a
triangle of missing edges, handled by the intersecting case. -/
theorem even_gap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x a b c : V) (m : ℕ) (hm : 0 < m) (hn : Fintype.card V = 2*m+2)
    (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b) (hab : ¬ G.Adj a b)
    (cx : c ≠ x) (ca : c ≠ a) (cb : c ≠ b) (hc : ¬ G.Adj x c)
    (gap : ∀ y z, y ≠ x → z ≠ x → y ≠ z → ¬ G.Adj y z → s(y,z) = s(a,b)) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ m+1 := by
  classical
  obtain ⟨H,sp,cl,del⟩ := complete_hub G x a b hab gap
  obtain ⟨w,q,hq,hw,wi,wa,hs⟩ := paired_labels H x m hn
  let P := H.Adj x
  have hnc : ¬ P c := fun h => hc ((sp _).mp h)
  have nonzero (h : P a ∧ P b) : 0 < q := by
    obtain ⟨i,hi,eq⟩ := wa _ ax
    obtain ⟨j,hj,eq'⟩ := wa _ bx
    have neq : i ≠ j := fun e => ab (eq.symm.trans ((congrArg w e).trans eq'))
    by_cases h0 : i = 0
    · exact Nat.pos_of_ne_zero fun hz => by
        have := (hs j (by omega) hj).mp (eq'.symm ▸ h.2)
        omega
    have := (hs i (by omega) hi).mp (eq.symm ▸ h.1)
    omega
  have lower (hy : ¬ P (w 0)) (y) (hyx : y ≠ x) (h : P y) : 0 < q := by
    obtain ⟨j,hj,rfl⟩ := wa _ hyx
    have hj' : j ≠ 0 := by rintro rfl; contradiction
    have := (hs _ (by omega) hj).mp h
    omega
  have upper (hy : P (w 0)) : q < m := by
    obtain ⟨j,hj,h⟩ := wa _ cx
    have hj' : j ≠ 0 := by rintro rfl; exact hnc (h ▸ hy)
    have h' : ¬ H.Adj x (w j) := by rw [h]; exact hnc
    have := mt (hs _ (by omega) hj).mpr h'
    omega
  have lowerB (h : ¬ P a ∧ ¬ P b) : q < m := by
    obtain ⟨i,hi,eq⟩ := wa _ ax
    obtain ⟨j,hj,eq'⟩ := wa _ bx
    have neq : i ≠ j := fun e => ab (eq.symm.trans ((congrArg w e).trans eq'))
    by_cases h0 : i = 0
    · have := mt (hs j (by omega) hj).mpr (show ¬ H.Adj x (w j) by rw [eq']; exact h.2)
      omega
    have := mt (hs i (by omega) hi).mpr (show ¬ H.Adj x (w i) by rw [eq]; exact h.1)
    omega
  have room (hz : P (w 0)) (ha : ¬ P a) (hb : ¬ P b) : q+2 ≤ m := by
    have aux (y) (hy : y ≠ x) (hy' : ¬ P y) : ∃ i, 2*q < i ∧ i ≤ 2*m ∧ w i = y := by
      obtain ⟨i,hi,h⟩ := wa _ hy
      have hi' : i ≠ 0 := by rintro rfl; exact hy' (h ▸ hz)
      have := mt (hs _ (by omega) hi).mpr (show ¬ H.Adj x (w i) by rw [h]; exact hy')
      exact ⟨i,by omega,hi,h⟩
    obtain ⟨i,h1,h2,hi⟩ := aux a ax ha
    obtain ⟨j,h3,h4,hj⟩ := aux b bx hb
    obtain ⟨k,h5,h6,hk⟩ := aux c cx hnc
    have ij : i ≠ j := fun e => ab (hi.symm.trans ((congrArg w e).trans hj))
    have ki : k ≠ i := fun e => ca (hk.symm.trans ((congrArg w e).trans hi))
    have kj : k ≠ j := fun e => cb (hk.symm.trans ((congrArg w e).trans hj))
    omega
  let lo := if P (w 0) then (if P a ∨ P b then m-q else 0) else
    (if (P a ↔ P b) then m-q else 0)
  have hlo : lo+q ≤ m := by unfold lo; split_ifs <;> omega
  obtain ⟨u,uz,hu,ui,ua,adj⟩ := offset_labels H x m q lo hlo w hw wi wa hs
  obtain ⟨D,hp,hd,hcard,⟨B,hB,mem⟩,T,hT,L,hL,hl,he,leaf⟩ :=
    even_paths H x m q lo hm hlo cl u hu ui ua adj
  have ends : s(u (m+q),u (m+q-1)) ∈ B.edgeSet := by
    rw [Sym2.eq_swap]
    exact (mem _).mpr (Or.inl ⟨m+q-1,by omega,by rw [Nat.sub_add_cancel (by omega)]⟩)
  have leaf' (e) (h : e ∈ B.edgeSet) (hh : u (m+q) ∈ e) :
      e = s(u (m+q),u (m+q-1)) := by
    rcases (mem _).mp h with ⟨i,hi,rfl⟩|⟨_,rfl⟩
    · rcases Sym2.mem_iff.mp hh with h|h
      · have := ui _ _ (by omega) (by omega) h; omega
      · have := ui _ _ (by omega) (by omega) h
        rw [show i+1 = m+q by omega,show i = m+q-1 by omega,Sym2.eq_swap]
    · rcases Sym2.mem_iff.mp hh with h|h
      · exact (hu _ (by omega) h).elim
      · have := ui _ _ (by omega) (by omega) h; omega
  by_cases both : (P a ∧ P b) ∨ (P (w 0) ∧ ¬ P a ∧ ¬ P b)
  · apply realize_gap ax bx ab cl del hp hd hcard hB _ _ (hu _ (by omega)) (hu _ (by omega)) ends leaf'
    left
    rcases both with h|⟨hz,ha,hb⟩
    · have hq' := nonzero h
      have heq : lo = m-q := by simp [lo,h.1,h.2]
      exact ⟨iff_of_true ((adj _ (by omega) (by omega)).mpr (by omega)) h.1,
        iff_of_true ((adj _ (by omega) (by omega)).mpr (by omega)) h.2⟩
    · have hq' := room hz ha hb
      have heq : lo = 0 := by simp [lo,hz,ha,hb]
      exact ⟨iff_of_false (mt (adj _ (by omega) (by omega)).mp (by omega)) ha,
        iff_of_false (mt (adj _ (by omega) (by omega)).mp (by omega)) hb⟩
  · apply realize_gap ax bx ab cl del hp hd hcard hT _ _ (hu _ (by omega)) hL he leaf
    rw [uz,hl]
    change ((P (w 0) ↔ P a) ∧ ((lo = 0 ∧ 0 < q) ↔ P b)) ∨
      ((P (w 0) ↔ P b) ∧ ((lo = 0 ∧ 0 < q) ↔ P a))
    by_cases hz : P (w 0)
    · have hq' := upper hz
      have h : P a ∨ P b := by
        by_contra! h; exact both (Or.inr ⟨hz,h⟩)
      have hne : lo ≠ 0 := by simp [lo,hz,h]; omega
      rcases h with ha|hb
      · have hb : ¬ P b := fun hb => both (Or.inl ⟨ha,hb⟩)
        simp [hz,ha,hb,hne]
      · have ha : ¬ P a := fun ha => both (Or.inl ⟨ha,hb⟩)
        simp [hz,ha,hb,hne]
    · by_cases h : P a ↔ P b
      · have ha : ¬ P a := fun h1 => both (Or.inl ⟨h1,h.mp h1⟩)
        have hb : ¬ P b := mt h.mpr ha
        have hq' := lowerB ⟨ha,hb⟩
        have hne : lo ≠ 0 := by simp [lo,hz,h]; omega
        simp [hz,ha,hb,hne]
      · have hq' : 0 < q := by
          have hh : P a ∨ P b := by
            by_contra! hn; exact h (iff_of_false hn.1 hn.2)
          rcases hh with ha|hb
          · exact lower hz _ ax ha
          · exact lower hz _ bx hb
        have heq : lo = 0 := by simp [lo,hz,h]
        by_cases ha : P a <;> by_cases hb : P b <;> simp [hz,ha,hb,heq,hq'] at h ⊢

/-- When there are two disjoint nonedges and only one avoids x, there
must be a nonneighbor of x outside the endpoints of that one. -/
private theorem outside_pair {V : Type*} (G : SimpleGraph V)
    (two : ∃ p q r s, [p,q,r,s].Nodup ∧ ¬ G.Adj p q ∧ ¬ G.Adj r s)
    (x a b : V)
    (gap : ∀ y z, y ≠ x → z ≠ x → y ≠ z → ¬ G.Adj y z → s(y,z) = s(a,b)) :
    ∃ c, c ≠ x ∧ c ≠ a ∧ c ≠ b ∧ ¬ G.Adj x c := by
  by_contra! hn
  have ends (y z) (hy : y ≠ z) (h : ¬ G.Adj y z) : y = x ∨ y = a ∨ y = b := by
    by_cases hx : y = x
    · exact Or.inl hx
    by_cases hz : z = x
    · subst z
      by_contra! hg
      exact h (hn y hx hg.2.1 hg.2.2).symm
    exact Or.inr ((Sym2.eq_iff.mp (gap y z hx hz hy h)).imp And.left And.left)
  obtain ⟨p,q,r,s,h,h1,h2⟩ := two
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  have hp := ends p q h.1.1 h1
  have hq := ends q p (Ne.symm h.1.1) (fun h => h1 h.symm)
  have hr := ends r s h.2.2.1 h2
  have hs := ends s r (Ne.symm h.2.2.1) (fun h => h2 h.symm)
  grind


set_option maxHeartbeats 2000000 in
/-- Nonadjacency is transitive precisely for complete multipartite graphs.
Sort the classes, then use the arc within one class. -/
theorem multipartite_bound (m : ℕ) (hm : 0 < m) (G : SimpleGraph (Fin (2*m)))
    (trans : ∀ x a b, ¬ G.Adj x a → ¬ G.Adj x b → ¬ G.Adj a b) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ m := by
  classical
  let R : Setoid (Fin (2*m)) := {
    r := fun a b => ¬ G.Adj a b
    iseqv := ⟨fun _ h => h.ne rfl,
      fun {_ _} h he => h he.symm, fun {a b c} hab hbc => trans b a c (fun h => hab h.symm) hbc⟩ }
  let key (a : Fin (2*m)) := Fintype.equivFin (Quotient R) (Quotient.mk R a)
  have eq (a b) : key a = key b ↔ ¬ G.Adj a b := by
    unfold key
    rw [Equiv.apply_eq_iff_eq]
    exact ⟨Quotient.exact,fun h => @Quotient.sound _ R a b h⟩
  let σ := Tuple.sort key
  have mono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  apply independent_arc_bound G m hm σ.symm
  intro r hr v a b ha hb _ hab
  let p (i : ℕ) := (⟨(r+i) % (2*m), Nat.mod_lt _ (by omega)⟩ : Fin (2*m))
  have step {i} (hi : i < 2*m) :
      (p i).val = if r+i < 2*m then r+i else r+i-2*m := by
    change (r+i) % (2*m) = _
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have between (i) (h : min (p a).val (p b).val ≤ (p i).val ∧
      (p i).val ≤ max (p a).val (p b).val) : key (v i) = key (v a) := by
    have e : (key ∘ σ) (p a) = (key ∘ σ) (p b) := (eq _ _).mpr hab
    change (key ∘ σ) (p i) = (key ∘ σ) (p a)
    rcases le_total (p a).val (p b).val with h'|h'
    · exact le_antisymm ((mono (show p i ≤ p b from Fin.le_def.mpr (by omega))).trans e.ge)
        (mono (Fin.le_def.mpr (by omega)))
    · exact le_antisymm (mono (Fin.le_def.mpr (by omega)))
        (e.le.trans (mono (Fin.le_def.mpr (by omega))))
  by_cases h : r + max a b < 2*m ∨ 2*m ≤ r + min a b
  · left
    intro i j hi hi' hj hj'
    apply (eq _ _).mp
    exact (between i (by rw [step ha,step hb,step (by omega : i < 2*m)]; split_ifs <;> omega)).trans
      (between j (by rw [step ha,step hb,step (by omega : j < 2*m)]; split_ifs <;> omega)).symm
  · right
    intro i j hi hj hi' hj'
    apply (eq _ _).mp
    exact (between i (by rw [step ha,step hb,step hi]; split_ifs <;> omega)).trans
      (between j (by rw [step ha,step hb,step hj]; split_ifs <;> omega)).symm

/-- Gallai's bound for even order when no two missing edges are disjoint. -/
theorem even_intersecting_complement (m : ℕ) (hm : 0 < m) (G : SimpleGraph (Fin (2*m)))
    (meet : ∀ a b c d, a ≠ b → ¬ G.Adj a b → c ≠ d → ¬ G.Adj c d →
      a = c ∨ a = d ∨ b = c ∨ b = d) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ m := by
  by_cases ht : ∀ x a b, ¬ G.Adj x a → ¬ G.Adj x b → ¬ G.Adj a b
  · exact multipartite_bound m hm G ht
  push Not at ht
  obtain ⟨x,a,b,ha,hb,hab⟩ := ht
  have hxa : x ≠ a := by rintro rfl; exact hb hab
  have hxb : x ≠ b := by rintro rfl; exact ha hab.symm
  have hbig : 1 < m := by
    by_contra h
    have hm' : m = 1 := by omega
    subst m
    have := hab.ne
    omega
  have cl (y z) (hy : y ≠ x) (hz : z ≠ x) (hyz : y ≠ z) : G.Adj y z := by
    by_contra h
    have l := (meet x a y z hxa ha hyz h).resolve_left hy.symm |>.resolve_left hz.symm
    have r := (meet x b y z hxb hb hyz h).resolve_left hy.symm |>.resolve_left hz.symm
    rcases l with rfl|rfl <;> rcases r with he|he <;> subst_vars <;>
      first | exact h hab | exact h hab.symm | exact hab.ne rfl
  obtain ⟨D,hp,hd,hc⟩ := even_clique_extension G x (m-1) (by omega)
    (by rw [Fintype.card_fin]; omega) cl
  exact ⟨D,hp,hd,by omega⟩

/-- The best ordering needs one extra run. -/
def H1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 6 < 2*m →
    ∀ (G : SimpleGraph (Fin (2*m))) [DecidableRel G.Adj], G.Connected →
      (∀ (k : ℕ), 0 < k → ∀ e : Fin (2*m) ≃ Fin (2*k), ∃ x y : Fin (2*m),
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2*k-1) = (e y).val ∨ (e y).val + (2*k-1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∃ v : Fin (2*m), 3 ≤ G.degree v) →
      (∃ a b c d, [a,b,c,d].Nodup ∧ ¬ G.Adj a b ∧ ¬ G.Adj c d) →
      (∃ x a b, ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj a b) →
      (∀ x a b, a ≠ x → b ≠ x → a ≠ b → ¬ G.Adj a b →
        ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ¬ G.Adj y z ∧ s(y,z) ≠ s(a,b)) →
      let cost := fun e : Fin (2*m) ≃ Fin (2*m) =>
        let vertex (m i j : ℕ) : ℕ :=
          if j % 2 = 0 then i + j / 2
          else if j / 2 < i then i - (j / 2 + 1) else i + 2 * m - (j / 2 + 1)
        let f (i j : ℕ) := e.symm (⟨vertex m i j % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m))
        let S := ((Finset.range m) ×ˢ (Finset.range (2*m-1))).filter
          (fun z : ℕ × ℕ => G.Adj (f z.1 z.2) (f z.1 (z.2+1)) ∧
            (z.2 = 0 ∨ ¬ G.Adj (f z.1 (z.2-1)) (f z.1 (z.2-1+1))))
        S.card
      (∀ e, m < cost e) → (∃ e, cost e = m + 1) →
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈((2*m : ℕ) : ℚ) / 2⌉₊

/-- Every ordering needs at least two extra runs. -/
def H2 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 6 < 2*m →
    ∀ (G : SimpleGraph (Fin (2*m))) [DecidableRel G.Adj], G.Connected →
      (∀ (k : ℕ), 0 < k → ∀ e : Fin (2*m) ≃ Fin (2*k), ∃ x y : Fin (2*m),
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2*k-1) = (e y).val ∨ (e y).val + (2*k-1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∃ v : Fin (2*m), 3 ≤ G.degree v) →
      (∃ a b c d, [a,b,c,d].Nodup ∧ ¬ G.Adj a b ∧ ¬ G.Adj c d) →
      (∃ x a b, ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj a b) →
      (∀ x a b, a ≠ x → b ≠ x → a ≠ b → ¬ G.Adj a b →
        ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ¬ G.Adj y z ∧ s(y,z) ≠ s(a,b)) →
      let cost := fun e : Fin (2*m) ≃ Fin (2*m) =>
        let vertex (m i j : ℕ) : ℕ :=
          if j % 2 = 0 then i + j / 2
          else if j / 2 < i then i - (j / 2 + 1) else i + 2 * m - (j / 2 + 1)
        let f (i j : ℕ) := e.symm (⟨vertex m i j % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m))
        let S := ((Finset.range m) ×ˢ (Finset.range (2*m-1))).filter
          (fun z : ℕ × ℕ => G.Adj (f z.1 z.2) (f z.1 (z.2+1)) ∧
            (z.2 = 0 ∨ ¬ G.Adj (f z.1 (z.2-1)) (f z.1 (z.2-1+1))))
        S.card
      (∀ e, m + 2 ≤ cost e) →
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈((2*m : ℕ) : ℚ) / 2⌉₊

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R3_H2_R1.H3 := by
  intro h1 h2 n hn G inst hG hEven hmiss hdeg
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hEven
  have hm : 0 < m := by omega
  by_cases hh : ∃ a b c d, [a,b,c,d].Nodup ∧ ¬ G.Adj a b ∧ ¬ G.Adj c d
  swap
  · have meet : ∀ a b c d, a ≠ b → ¬ G.Adj a b → c ≠ d → ¬ G.Adj c d →
        a = c ∨ a = d ∨ b = c ∨ b = d := by
      intro a b c d hab h1' hcd h2'
      by_contra! h
      exact hh ⟨a,b,c,d,by simp [hab,hcd,h.1,h.2.1,h.2.2.1,h.2.2.2],h1',h2'⟩
    obtain ⟨D,hp,hd,hc⟩ := even_intersecting_complement m hm G meet
    exact ⟨D,hp,hd,hc.trans (by simp)⟩
  by_cases ht : ∀ x a b, ¬ G.Adj x a → ¬ G.Adj x b → ¬ G.Adj a b
  · obtain ⟨D,hp,hd,hc⟩ := multipartite_bound m hm G ht
    exact ⟨D,hp,hd,hc.trans (by simp)⟩
  push Not at ht
  by_cases holes : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → ¬ G.Adj a b →
        ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ¬ G.Adj y z ∧ s(y,z) ≠ s(a,b)
  swap
  · push Not at holes
    obtain ⟨x,a,b,ax,bx,ab,hab,gap⟩ := holes
    obtain ⟨c,cx,ca,cb,hc⟩ := outside_pair G hh x a b gap
    obtain ⟨D,hp,hd,hc'⟩ := even_gap G x a b c (m-1) (by omega)
      (by rw [Fintype.card_fin]; omega) ax bx ab hab cx ca cb hc gap
    exact ⟨D,hp,hd,(hc'.trans (by omega : m-1+1 ≤ m)).trans (by simp)⟩
  let cost := fun e : Fin (2*m) ≃ Fin (2*m) =>
    let vertex (m i j : ℕ) : ℕ :=
      if j % 2 = 0 then i + j / 2
      else if j / 2 < i then i - (j / 2 + 1) else i + 2 * m - (j / 2 + 1)
    let f (i j : ℕ) := e.symm (⟨vertex m i j % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m))
    let S := ((Finset.range m) ×ˢ (Finset.range (2*m-1))).filter
      (fun z : ℕ × ℕ => G.Adj (f z.1 z.2) (f z.1 (z.2+1)) ∧
        (z.2 = 0 ∨ ¬ G.Adj (f z.1 (z.2-1)) (f z.1 (z.2-1+1))))
    S.card
  by_cases h : ∀ e, m < cost e
  · by_cases hex : ∃ e, cost e = m + 1
    · exact h1 m hm hn G hG hmiss hdeg hh ht holes h hex
    · apply h2 m hm hn G hG hmiss hdeg hh ht holes
      intro e
      change m + 2 ≤ cost e
      have he : cost e ≠ m+1 := fun he => hex ⟨e, he⟩
      have := h e
      omega
  · push Not at h
    obtain ⟨e, he⟩ := h
    obtain ⟨D, hp, hd, hc⟩ := run_bound G m hm e
    exact ⟨D, hp, hd, (hc.trans he).trans (by simp)⟩

end OMA.R_Erdos583_erdos_583_R3_H2_R1_H3_R1
