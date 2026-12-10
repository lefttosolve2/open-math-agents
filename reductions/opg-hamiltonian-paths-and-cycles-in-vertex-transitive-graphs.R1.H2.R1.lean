import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

-- Credit: @para1lel

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1

open SimpleGraph OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

/-!
If every vertex has degree at least `(n - 1)/2`, a longest path must span the
connected graph. Otherwise the neighbors of its two endpoints, all on the path,
force a splice that forms a cycle on the same vertices. An edge from an outside
vertex into the cycle then extends the path. The two residual hypotheses treat
the even and odd orders below this degree bound.
-/

private theorem prepend {V : Type} (G : SimpleGraph V) {m : ℕ} (f : Fin (m + 1) ↪ V)
    (step : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) (x : V)
    (outside : ∀ i, f i ≠ x) (edge : G.Adj x (f 0)) :
    ∃ g : Fin (m + 2) ↪ V, ∀ i : Fin (m + 1), G.Adj (g i.castSucc) (g i.succ) := by
  let g : Fin (m + 2) ↪ V := ⟨Fin.cons x f, by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact fun _ => rfl
      | succ b => exact fun h => (outside b (by simpa using h.symm)).elim
    | succ a =>
      cases j using Fin.cases with
      | zero => exact fun h => (outside a (by simpa using h)).elim
      | succ b =>
        intro h
        have he : f a = f b := by simpa using h
        rw [f.injective he]⟩
  refine ⟨g, fun i => Fin.cases ?_ (fun j => ?_) i⟩
  · exact edge
  · change G.Adj (Fin.cons (α := fun _ => V) x f (j.succ.castSucc))
      (Fin.cons (α := fun _ => V) x f (j.succ.succ))
    rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
    exact step j

private theorem boundaryEdge {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Prop) (hu : P u) (hv : ¬ P v) :
    ∃ y x, P y ∧ ¬ P x ∧ G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hu, hb, hab.symm⟩

private theorem walkOfChain {V : Type} (G : SimpleGraph V) (l : List V) (hne : l ≠ [])
    (hl : l.IsChain G.Adj) : ∃ u v, ∃ p : G.Walk u v, p.support = l := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    cases l with
    | nil => exact ⟨a, a, .nil, rfl⟩
    | cons b t =>
      obtain ⟨u, v, p, hp⟩ := ih (by simp) (List.isChain_cons_cons.mp hl).2
      have hs : p.support.head? = some u := by cases p <;> rfl
      have hb : u = b := by simpa [hs] using congrArg List.head? hp
      subst u
      exact ⟨a, v, p.cons (List.isChain_cons_cons.mp hl).1, congrArg (a :: ·) hp⟩

private theorem closesPath {V : Type} (G : SimpleGraph V) {m : ℕ} (f : Fin (m + 1) ↪ V)
    (step : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) (i : Fin m)
    (first : G.Adj (f 0) (f i.succ)) (last : G.Adj (f (Fin.last m)) (f i.castSucc)) :
    ∃ e : Equiv.Perm (Fin (m + 1)), ∀ j, G.Adj (f (e j)) (f (e (finRotate _ j))) := by
  let rev (j : Fin (m + 1)) : Fin (m + 1) :=
    if h : j.val ≤ i.val then j else ⟨m + i.val + 1 - j.val, by have := j.isLt; omega⟩
  have hf (j : Fin (m + 1)) (h : j.val ≤ i.val) : rev j = j := dif_pos h
  have hb (j : Fin (m + 1)) (h : i.val < j.val) : (rev j).val = m + i.val + 1 - j.val := by
    simp [rev, show ¬ j.val ≤ i.val by omega]
  have inv (j : Fin (m + 1)) : rev (rev j) = j := by
    by_cases hj : j.val ≤ i.val
    · rw [hf j hj, hf j hj]
    · have hval := hb j (by omega)
      apply Fin.ext
      rw [hb _ (by have := j.isLt; omega)]
      have := j.isLt
      omega
  refine ⟨⟨rev, rev, inv, inv⟩, ?_⟩
  intro j
  change G.Adj (f (rev j)) (f (rev (finRotate _ j)))
  by_cases hj : j.val < m
  · let t : Fin m := ⟨j.val, hj⟩
    have ht : t.castSucc = j := rfl
    have hr : finRotate (m + 1) j = t.succ := by
      rw [← ht]
      exact finRotate_of_lt t.isLt
    rw [hr]
    change G.Adj (f (rev t.castSucc)) (f (rev t.succ))
    rcases lt_trichotomy t.val i.val with h | h | h
    · rw [hf _ (by simpa using h.le), hf _ (by simpa using h)]
      exact step t
    · have he : t = i := Fin.ext h
      rw [he]
      have he' : rev i.succ = Fin.last m := Fin.ext (by
        rw [hb _ (by simp)]
        simp)
      rw [hf _ (by simp), he']
      exact last.symm
    · let k : Fin m := ⟨m + i.val - t.val, by have := t.isLt; omega⟩
      have ha : rev t.castSucc = k.succ := Fin.ext (by
        rw [hb _ (by simpa using h)]
        simp [k]
        have := t.isLt
        omega)
      have hc : rev t.succ = k.castSucc := Fin.ext (by
        rw [hb _ (by simp; omega)]
        simp [k])
      rw [ha, hc]
      exact (step k).symm
  · have he : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
    subst j
    rw [finRotate_last, hf 0 (by simp)]
    have he' : rev (Fin.last m) = i.succ := Fin.ext (by
      rw [hb _ (by simpa only [Fin.val_last] using i.isLt)]
      simp
      omega)
    rw [he']
    exact first.symm

private theorem denseTraceable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (conn : G.Connected)
    (dense : ∀ u, Fintype.card V ≤ 2 * (G.neighborSet u).ncard + 1) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  obtain ⟨a⟩ := conn.nonempty
  let sizes := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ f : Fin (m + 1) ↪ V, ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)
  have one : 0 ∈ sizes := by
    refine Finset.mem_filter.mpr ⟨by simp, ⟨⟨fun _ => a, fun x y _ => Fin.ext (by omega)⟩, ?_⟩⟩
    exact fun i => i.elim0
  obtain ⟨m, hm, maximal⟩ := Finset.exists_max_image sizes id ⟨0, one⟩
  obtain ⟨-, f, step⟩ := Finset.mem_filter.mp hm
  have noLonger (g : Fin (m + 2) ↪ V) (next : ∀ i : Fin (m + 1), G.Adj (g i.castSucc) (g i.succ)) : False := by
    have hc : m + 2 ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding g
    have hg : m + 1 ∈ sizes := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), g, next⟩
    exact (Nat.not_succ_le_self m) (maximal _ hg)
  have hSurj : Function.Surjective f := by
    by_contra h
    change ¬ ∀ v, ∃ i, f i = v at h
    push Not at h
    obtain ⟨x, hx⟩ := h
    have hSmall : m + 1 < Fintype.card V := by
      simpa using Fintype.card_lt_of_injective_of_notMem f f.injective (fun ⟨i, hi⟩ => hx i hi)
    let back := f (Fin.last m)
    have firstCovered (v : V) (adj : G.Adj (f 0) v) : ∃ i, f i = v := by
      by_contra hv
      obtain ⟨g, hg⟩ := prepend G f step v (fun i he => hv ⟨i, he⟩) adj.symm
      exact noLonger g hg
    let rf : Fin (m + 1) ↪ V := Fin.revPerm.toEmbedding.trans f
    have reversed (i : Fin m) : G.Adj (rf i.castSucc) (rf i.succ) := by
      let j := i.rev
      have h1 : (i.castSucc : Fin (m + 1)).rev = j.succ := by
        apply Fin.ext
        simp [j, Fin.val_rev]
        have := i.isLt
        omega
      have h2 : (i.succ : Fin (m + 1)).rev = j.castSucc := by
        apply Fin.ext
        simp [j, Fin.val_rev]
      change G.Adj (f i.castSucc.rev) (f i.succ.rev)
      rw [h1, h2]
      exact (step j).symm
    have lastCovered (v : V) (adj : G.Adj back v) : ∃ i, f i = v := by
      by_contra hv
      have hout : ∀ i, rf i ≠ v := fun i he => hv ⟨i.rev, he⟩
      obtain ⟨g, hg⟩ := prepend G rf reversed v hout (by simpa [rf, back] using adj.symm)
      exact noLonger g hg
    let A := Finset.univ.filter (fun i : Fin m => G.Adj (f 0) (f i.succ))
    let B := Finset.univ.filter (fun i : Fin m => G.Adj back (f i.castSucc))
    have hA : A.card = (G.neighborSet (f 0)).ncard := by
      let next (i : Fin m) := f i.succ
      have eq : A.image next = (G.neighborSet (f 0)).toFinset := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_toFinset, SimpleGraph.mem_neighborSet, A, next]
        constructor
        · rintro ⟨i, h, rfl⟩
          exact h
        · intro hv
          obtain ⟨i, rfl⟩ := firstCovered v hv
          cases i using Fin.cases with
          | zero => exact (G.irrefl hv).elim
          | succ j => exact ⟨j, hv, rfl⟩
      rw [Set.ncard_eq_toFinset_card', ← eq]
      exact (Finset.card_image_of_injective (f := next) A
        (f.injective.comp (Fin.succ_injective m))).symm
    have hB : B.card = (G.neighborSet back).ncard := by
      let next (i : Fin m) := f i.castSucc
      have eq : B.image next = (G.neighborSet back).toFinset := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_toFinset, SimpleGraph.mem_neighborSet, B, next]
        constructor
        · rintro ⟨i, h, rfl⟩
          exact h
        · intro hv
          obtain ⟨i, rfl⟩ := lastCovered v hv
          cases i using Fin.lastCases with
          | last => exact (G.irrefl hv).elim
          | cast j => exact ⟨j, hv, rfl⟩
      rw [Set.ncard_eq_toFinset_card', ← eq]
      exact (Finset.card_image_of_injective (f := next) B
        (f.injective.comp (Fin.castSucc_injective m))).symm
    have overlap : ∃ i, i ∈ A ∧ i ∈ B := by
      by_contra hh
      have hd : Disjoint A B := Finset.disjoint_left.mpr (fun i hi hj => hh ⟨i, hi, hj⟩)
      have hc := Finset.card_le_univ (A ∪ B)
      rw [Finset.card_union_of_disjoint hd, Fintype.card_fin, hA, hB] at hc
      have hda := dense (f 0)
      have hdb := dense back
      omega
    obtain ⟨i, hiA, hiB⟩ := overlap
    obtain ⟨e, cyc⟩ := closesPath G f step i (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2
    obtain ⟨p⟩ := conn.preconnected (f 0) x
    obtain ⟨y, z, hy, hz, hadj⟩ := boundaryEdge p (fun v => ∃ j, f j = v) ⟨0, rfl⟩
      (fun ⟨j, hj⟩ => hx j hj)
    obtain ⟨j, rfl⟩ := hy
    let s := e.symm j
    let g : Fin (m + 1) ↪ V := (Equiv.addRight s).toEmbedding.trans (e.toEmbedding.trans f)
    have axis : g 0 = f j := by simp [g, s]
    have hg (a : Fin m) : G.Adj (g a.castSucc) (g a.succ) := by
      have hs : finRotate (m + 1) (a.castSucc + s) = a.succ + s := by
        rw [finRotate_apply]
        have ht : a.castSucc + 1 = a.succ := by
          rw [← finRotate_apply]
          exact finRotate_of_lt a.isLt
        rw [add_right_comm, ht]
      change G.Adj (f (e (a.castSucc + s))) (f (e (a.succ + s)))
      simpa only [hs] using cyc (a.castSucc + s)
    obtain ⟨g', hg'⟩ := prepend G g hg z (fun a he => hz ⟨e (a + s), he⟩) (axis.symm ▸ hadj)
    exact noLonger g' hg'
  let l := List.ofFn f
  have chain : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hlen : l.length = m + 1 := List.length_ofFn
    simp only [l, List.getElem_ofFn]
    exact step ⟨j, by omega⟩
  obtain ⟨u, v, p, hp⟩ := walkOfChain G l (by simp [l]) chain
  have hPath : p.IsPath := SimpleGraph.Walk.IsPath.mk' (hp ▸ List.nodup_ofFn.mpr f.injective)
  refine ⟨u, v, p, hPath.isHamiltonian_of_mem ?_⟩
  · intro v
    rw [hp]
    exact (List.mem_ofFn' f v).mpr (hSurj v)

/-- The remaining sparse vertex-transitive graphs of even order. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime → G.Connected → IsVertexTransitive G →
    (∃ x, 2 * (G.neighborSet x).ncard + 1 < Fintype.card V) → Even (Fintype.card V) →
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian

/-- The remaining sparse vertex-transitive graphs of odd order. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime → G.Connected → IsVertexTransitive G →
    (∃ x, 2 * (G.neighborSet x).ncard + 1 < Fintype.card V) → Odd (Fintype.card V) →
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H2 := by
  intro evenCase oddCase V _ _ G n comp hc ht
  by_cases dense : ∀ u, Fintype.card V ≤ 2 * (G.neighborSet u).ncard + 1
  · exact denseTraceable G hc dense
  push Not at dense
  rcases Nat.even_or_odd (Fintype.card V) with he | ho
  · exact evenCase V G n comp hc ht dense he
  · exact oddCase V G n comp hc ht dense ho

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1
