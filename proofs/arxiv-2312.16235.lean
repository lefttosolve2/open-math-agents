import OMAStatements.S_arxiv_2312_16235

/-! Counterexample. Let `T` be the tree on `Fin 6` with edges `0-1`, `1-2`, `2-3`, `3-4`, `3-5`:
a path from the root `0` to the vertex `3`, which carries the two leaves `4` and `5`. Its levels
from the root are `{0}, {1}, {2}, {3}, {4, 5}`, with degrees `1, 2, 2, 3, 1`, so `T` is a rooted
symmetric tree. The levels are computed with the potential `lvl` (a walk raises `lvl` by at most
one per step) and explicit walks.

`T` is not 0-rotatable: there is no graceful labelling `f` with `f 2 = 0`. A graceful labelling
of `T` is a permutation of `{0, ..., 5}` whose five edge labels are distinct; with `f 2 = 0` an
exhaustive kernel check of the other five labels (`key`) shows that no such permutation exists. -/

namespace OMA.P_arxiv_2312_16235

open SimpleGraph

/-- The edges `0-1`, `1-2`, `2-3`, `3-4`, `3-5`, as a test on ordered pairs of numbers. -/
def adjB (u v : ℕ) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) || (u == 3 && v == 4) ||
    (u == 3 && v == 5)

/-- The counterexample tree. -/
def T : SimpleGraph (Fin 6) where
  Adj u v := adjB u v = true ∨ adjB v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel T.Adj := fun u v =>
  inferInstanceAs (Decidable (adjB u v = true ∨ adjB v u = true))

theorem a01 : T.Adj 0 1 := by decide
theorem a12 : T.Adj 1 2 := by decide
theorem a23 : T.Adj 2 3 := by decide
theorem a34 : T.Adj 3 4 := by decide
theorem a35 : T.Adj 3 5 := by decide

theorem reach0 (v : Fin 6) : T.Reachable 0 v := by
  fin_cases v
  · exact Reachable.refl _
  · exact a01.reachable
  · exact a01.reachable.trans a12.reachable
  · exact (a01.reachable.trans a12.reachable).trans a23.reachable
  · exact ((a01.reachable.trans a12.reachable).trans a23.reachable).trans a34.reachable
  · exact ((a01.reachable.trans a12.reachable).trans a23.reachable).trans a35.reachable

theorem T_connected : T.Connected where
  preconnected := fun u v => (reach0 u).symm.trans (reach0 v)

theorem T_card : Nat.card T.edgeSet = 5 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem T_tree : T.IsTree :=
  isTree_iff_connected_and_card.mpr ⟨T_connected, by rw [T_card]; simp⟩

/-- The level of a vertex: its distance from the root `0`. -/
def lvl (v : Fin 6) : ℕ := if (v : ℕ) = 5 then 4 else v

theorem lvl_adj : ∀ a c : Fin 6, T.Adj a c → lvl c ≤ lvl a + 1 := by decide

theorem lvl_walk {a b : Fin 6} (p : T.Walk a b) : lvl b ≤ lvl a + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := lvl_adj _ _ h
    rw [Walk.length_cons]
    omega

theorem dist_eq (v : Fin 6) : T.dist 0 v = lvl v := by
  have lo : lvl v ≤ T.dist 0 v := by
    obtain ⟨p, hp⟩ := (reach0 v).exists_walk_length_eq_dist
    have h1 := lvl_walk p
    have h0 : lvl 0 = 0 := by decide
    omega
  have up : T.dist 0 v ≤ lvl v := by
    fin_cases v
    · exact (dist_le (Walk.nil : T.Walk 0 0)).trans (by decide)
    · exact (dist_le (Walk.cons a01 Walk.nil)).trans (by decide)
    · exact (dist_le (Walk.cons a01 (Walk.cons a12 Walk.nil))).trans (by decide)
    · exact (dist_le (Walk.cons a01 (Walk.cons a12 (Walk.cons a23 Walk.nil)))).trans (by decide)
    · exact (dist_le (Walk.cons a01 (Walk.cons a12 (Walk.cons a23 (Walk.cons a34
        Walk.nil))))).trans (by decide)
    · exact (dist_le (Walk.cons a01 (Walk.cons a12 (Walk.cons a23 (Walk.cons a35
        Walk.nil))))).trans (by decide)
  omega

theorem nb4 : T.neighborFinset 4 = {3} := by
  ext x
  rw [mem_neighborFinset, Finset.mem_singleton]
  revert x
  decide

theorem nb5 : T.neighborFinset 5 = {3} := by
  ext x
  rw [mem_neighborFinset, Finset.mem_singleton]
  revert x
  decide

theorem deg45 : T.degree 4 = T.degree 5 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, nb4, nb5]

theorem lvl_eq : ∀ u w : Fin 6, lvl u = lvl w → u = w ∨ (u = 4 ∧ w = 5) ∨ (u = 5 ∧ w = 4) := by
  decide

theorem T_sym : OMA.S_arxiv_2312_16235.IsRootedSymmetricTree T 0 := by
  unfold OMA.S_arxiv_2312_16235.IsRootedSymmetricTree
  refine ⟨T_tree, fun u w h => ?_⟩
  rw [dist_eq, dist_eq] at h
  rcases lvl_eq u w h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact deg45
  · exact deg45.symm

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- No permutation `(a, b, c, d, e, g)` of `{0, ..., 5}` with `c = 0` gives distinct labels to
the edges `ab`, `bc`, `cd`, `de`, `dg`. -/
theorem key : ∀ c : Fin 6, (c : ℕ) = 0 → ∀ a b d e g : Fin 6,
    (a : ℕ) ≠ b → (a : ℕ) ≠ c → (a : ℕ) ≠ d → (a : ℕ) ≠ e → (a : ℕ) ≠ g →
    (b : ℕ) ≠ c → (b : ℕ) ≠ d → (b : ℕ) ≠ e → (b : ℕ) ≠ g →
    (c : ℕ) ≠ d → (c : ℕ) ≠ e → (c : ℕ) ≠ g →
    (d : ℕ) ≠ e → (d : ℕ) ≠ g → (e : ℕ) ≠ g →
    Int.natAbs (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ≠ Int.natAbs (((b : ℕ) : ℤ) - ((c : ℕ) : ℤ)) →
    Int.natAbs (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ≠ Int.natAbs (((c : ℕ) : ℤ) - ((d : ℕ) : ℤ)) →
    Int.natAbs (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ≠ Int.natAbs (((d : ℕ) : ℤ) - ((e : ℕ) : ℤ)) →
    Int.natAbs (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ≠ Int.natAbs (((d : ℕ) : ℤ) - ((g : ℕ) : ℤ)) →
    Int.natAbs (((b : ℕ) : ℤ) - ((c : ℕ) : ℤ)) ≠ Int.natAbs (((c : ℕ) : ℤ) - ((d : ℕ) : ℤ)) →
    Int.natAbs (((b : ℕ) : ℤ) - ((c : ℕ) : ℤ)) ≠ Int.natAbs (((d : ℕ) : ℤ) - ((e : ℕ) : ℤ)) →
    Int.natAbs (((b : ℕ) : ℤ) - ((c : ℕ) : ℤ)) ≠ Int.natAbs (((d : ℕ) : ℤ) - ((g : ℕ) : ℤ)) →
    Int.natAbs (((c : ℕ) : ℤ) - ((d : ℕ) : ℤ)) ≠ Int.natAbs (((d : ℕ) : ℤ) - ((e : ℕ) : ℤ)) →
    Int.natAbs (((c : ℕ) : ℤ) - ((d : ℕ) : ℤ)) ≠ Int.natAbs (((d : ℕ) : ℤ) - ((g : ℕ) : ℤ)) →
    Int.natAbs (((d : ℕ) : ℤ) - ((e : ℕ) : ℤ)) ≠ Int.natAbs (((d : ℕ) : ℤ) - ((g : ℕ) : ℤ)) →
    False := by
  decide +kernel

end OMA.P_arxiv_2312_16235

open OMA.P_arxiv_2312_16235 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_16235.main) := by
  intro h
  obtain ⟨f, ⟨hinj, hle, -, -, hd⟩, h2⟩ := h (Fin 6) T 0 T_sym 2
  rw [T_card] at hle
  have b : ∀ v, f v < 6 := fun v => by have := hle v; omega
  have ne : ∀ u v x y : Fin 6, T.Adj u v → T.Adj x y → ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      Int.natAbs ((f u : ℤ) - f v) ≠ Int.natAbs ((f x : ℤ) - f y) :=
    fun u v x y h1 h3 hn heq => hn (hd u v x y h1 h3 heq)
  exact key ⟨f 2, b 2⟩ h2 ⟨f 0, b 0⟩ ⟨f 1, b 1⟩ ⟨f 3, b 3⟩ ⟨f 4, b 4⟩ ⟨f 5, b 5⟩
    (hinj.ne (show (0 : Fin 6) ≠ 1 by decide)) (hinj.ne (show (0 : Fin 6) ≠ 2 by decide))
    (hinj.ne (show (0 : Fin 6) ≠ 3 by decide)) (hinj.ne (show (0 : Fin 6) ≠ 4 by decide))
    (hinj.ne (show (0 : Fin 6) ≠ 5 by decide))
    (hinj.ne (show (1 : Fin 6) ≠ 2 by decide)) (hinj.ne (show (1 : Fin 6) ≠ 3 by decide))
    (hinj.ne (show (1 : Fin 6) ≠ 4 by decide)) (hinj.ne (show (1 : Fin 6) ≠ 5 by decide))
    (hinj.ne (show (2 : Fin 6) ≠ 3 by decide)) (hinj.ne (show (2 : Fin 6) ≠ 4 by decide))
    (hinj.ne (show (2 : Fin 6) ≠ 5 by decide))
    (hinj.ne (show (3 : Fin 6) ≠ 4 by decide)) (hinj.ne (show (3 : Fin 6) ≠ 5 by decide))
    (hinj.ne (show (4 : Fin 6) ≠ 5 by decide))
    (ne 0 1 1 2 a01 a12 (by decide)) (ne 0 1 2 3 a01 a23 (by decide))
    (ne 0 1 3 4 a01 a34 (by decide)) (ne 0 1 3 5 a01 a35 (by decide))
    (ne 1 2 2 3 a12 a23 (by decide)) (ne 1 2 3 4 a12 a34 (by decide))
    (ne 1 2 3 5 a12 a35 (by decide))
    (ne 2 3 3 4 a23 a34 (by decide)) (ne 2 3 3 5 a23 a35 (by decide))
    (ne 3 4 3 5 a34 a35 (by decide))
