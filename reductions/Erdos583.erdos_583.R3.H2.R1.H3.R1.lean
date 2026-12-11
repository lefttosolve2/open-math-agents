import OMAReductions.R_Erdos583_erdos_583_R3_H2_R1

/-
# Counting surviving runs in a Walecki decomposition

Credit: @victorlilov-jpg

In a cyclic ordering of 2m vertices, take m zigzag rows. Count a start whenever
a present edge is first in its row or follows an absent edge. Each start gives
one nonempty path, ending just before the next absent edge or at the row end.
Rows may have arbitrarily many gaps. Empty rows can offset extra runs in others.

The two remaining cases distinguish whether the best ordering costs exactly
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

/-- The best ordering needs one extra run. -/
def H1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 6 < 2*m →
    ∀ (G : SimpleGraph (Fin (2*m))) [DecidableRel G.Adj], G.Connected →
      (∀ (k : ℕ), 0 < k → ∀ e : Fin (2*m) ≃ Fin (2*k), ∃ x y : Fin (2*m),
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2*k-1) = (e y).val ∨ (e y).val + (2*k-1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∃ v : Fin (2*m), 3 ≤ G.degree v) →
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
    · exact h1 m hm hn G hG hmiss hdeg h hex
    · apply h2 m hm hn G hG hmiss hdeg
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
