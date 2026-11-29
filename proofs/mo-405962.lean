import OMAStatements.S_mo_405962

-- Problem: generating Hamilton cycles by deleting cycle-cover edges (MathOverflow 405962)
-- Upstream: statements/mo-405962.lean (declaration OMA.S_mo_405962.main)
-- Credit: @marcusbuffett
-- Disproof on K_7 (vertices 0..6). Let H be K_5 on {2,3,4,5,6} together with the triangle {0,1,2}.
-- Delete the 8 edges between {0,1} and {3,4,5,6} one by one; an edge {0,t} lies in the cover with
-- cycles (0 1 2 t) and the triangle on the other three of 3..6, and {1,t} in the cover with cycles
-- (1 0 2 t) and that triangle, and after each deletion H still has the cover (0 1 2)(3 4 5 6).
-- Then delete {3,4} from the cover (0 1 2)(3 4 5 6) of H. The final graph H - {3,4} has the
-- single cover (0 1 2)(3 5 4 6) up to orientation (0 and 1 have degree 2, which forces the
-- triangle, and then 3 and 4 have only the neighbours 5 and 6), so no edge can be deleted.
-- None of the ten covers is a Hamilton cycle.

namespace OMA.P405962

open Equiv OMA.S_mo_405962

/-- The deleted edges, in order. -/
def L : List (Fin 7 × Fin 7) := [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4)]

/-- Whether `{a, b}` is among the first `i` deleted edges. -/
def delB (i : ℕ) (a b : Fin 7) : Bool :=
  (L.take i).any fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

theorem delB_symm (i : ℕ) (a b : Fin 7) : delB i a b = delB i b a := by
  unfold delB
  congr 1
  funext p
  rw [Bool.or_comm]

/-- The graph after `i` deletions. -/
def Gr (i : ℕ) : SimpleGraph (Fin 7) where
  Adj a b := a ≠ b ∧ delB i a b = false
  symm := ⟨fun a b (h : a ≠ b ∧ delB i a b = false) => ⟨h.1.symm, by rw [delB_symm]; exact h.2⟩⟩
  loopless := ⟨fun a (h : a ≠ a ∧ delB i a a = false) => h.1 rfl⟩

instance (i : ℕ) : DecidableRel (Gr i).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ delB i a b = false))

theorem Gr_adj (i : ℕ) (a b : Fin 7) : (Gr i).Adj a b ↔ a ≠ b ∧ delB i a b = false := Iff.rfl

/-- A permutation of `Fin 7` from a function and its inverse. -/
def mkPerm (f g : Fin 7 → Fin 7) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) :
    Perm (Fin 7) := ⟨f, g, h1, h2⟩
def d0 : Perm (Fin 7) := mkPerm ![3, 0, 1, 2, 6, 4, 5] ![1, 2, 3, 0, 5, 6, 4] (by decide) (by decide)
def d1 : Perm (Fin 7) := mkPerm ![4, 0, 1, 6, 2, 3, 5] ![1, 2, 4, 5, 0, 6, 3] (by decide) (by decide)
def d2 : Perm (Fin 7) := mkPerm ![5, 0, 1, 6, 3, 2, 4] ![1, 2, 5, 4, 6, 0, 3] (by decide) (by decide)
def d3 : Perm (Fin 7) := mkPerm ![6, 0, 1, 5, 3, 4, 2] ![1, 2, 6, 4, 5, 3, 0] (by decide) (by decide)
def d4 : Perm (Fin 7) := mkPerm ![1, 3, 0, 2, 6, 4, 5] ![2, 0, 3, 1, 5, 6, 4] (by decide) (by decide)
def d5 : Perm (Fin 7) := mkPerm ![1, 4, 0, 6, 2, 3, 5] ![2, 0, 4, 5, 1, 6, 3] (by decide) (by decide)
def d6 : Perm (Fin 7) := mkPerm ![1, 5, 0, 6, 3, 2, 4] ![2, 0, 5, 4, 6, 1, 3] (by decide) (by decide)
def d7 : Perm (Fin 7) := mkPerm ![1, 6, 0, 5, 3, 4, 2] ![2, 0, 6, 4, 5, 3, 1] (by decide) (by decide)
def d8 : Perm (Fin 7) := mkPerm ![2, 0, 1, 6, 3, 4, 5] ![1, 2, 0, 4, 5, 6, 3] (by decide) (by decide)
def d9 : Perm (Fin 7) := mkPerm ![2, 0, 1, 6, 5, 3, 4] ![1, 2, 0, 5, 6, 4, 3] (by decide) (by decide)
def dd : ℕ → Perm (Fin 7)
  | 0 => d0
  | 1 => d1
  | 2 => d2
  | 3 => d3
  | 4 => d4
  | 5 => d5
  | 6 => d6
  | 7 => d7
  | 8 => d8
  | _ => d9
def ee (i : ℕ) : Sym2 (Fin 7) := s(((L.getD i (0, 0)).1), ((L.getD i (0, 0)).2))

theorem cover_ok : ∀ i ≤ 9, IsCover (Gr i) (dd i) := by
  intro i hi
  interval_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> decide

theorem G0 : Gr 0 = ⊤ := by
  ext a b
  simp [Gr_adj, delB]

theorem step_eq : ∀ i < 9, Gr (i + 1) = (Gr i).deleteEdges {ee i} := by
  intro i hi
  ext a b
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Gr_adj, Gr_adj]
  revert a b
  interval_cases i <;> decide

theorem step_mem : ∀ i < 9, ee i ∈ coverEdges (dd i) := by
  intro i hi
  interval_cases i
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨3, by decide⟩

theorem step_has : ∀ i < 9, HasCover ((Gr i).deleteEdges {ee i}) := by
  intro i hi
  rw [← step_eq i hi]
  interval_cases i
  · exact ⟨d8, ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨d8, ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨d8, ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨d8, ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨d8, ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨d8, ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨d8, ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨d8, ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨d9, ⟨by decide, by decide, by decide⟩⟩

/-- Every cover of the final graph is `d9` or its reverse. -/
theorem forced_dec : ∀ s0 : Fin 7, (Gr 9).Adj 0 s0 → ∀ s1 : Fin 7, (Gr 9).Adj 1 s1 → ∀ s2 : Fin 7, (Gr 9).Adj 2 s2 → ∀ s3 : Fin 7, (Gr 9).Adj 3 s3 → ∀ s4 : Fin 7, (Gr 9).Adj 4 s4 → ∀ s5 : Fin 7, (Gr 9).Adj 5 s5 → ∀ s6 : Fin 7, (Gr 9).Adj 6 s6 →
    (∀ j : Fin 7, (![s0, s1, s2, s3, s4, s5, s6] : Fin 7 → Fin 7) j ≠ j) →
    (∀ j : Fin 7, (![s0, s1, s2, s3, s4, s5, s6] : Fin 7 → Fin 7)
      ((![s0, s1, s2, s3, s4, s5, s6] : Fin 7 → Fin 7) j) ≠ j) →
    (∀ a b : Fin 7, (![s0, s1, s2, s3, s4, s5, s6] : Fin 7 → Fin 7) a =
      (![s0, s1, s2, s3, s4, s5, s6] : Fin 7 → Fin 7) b → a = b) →
    ([s0, s1, s2, s3, s4, s5, s6] = [1, 2, 0, 5, 6, 4, 3] ∨ [s0, s1, s2, s3, s4, s5, s6] = [1, 2, 0, 6, 5, 3, 4] ∨ [s0, s1, s2, s3, s4, s5, s6] = [2, 0, 1, 5, 6, 4, 3] ∨ [s0, s1, s2, s3, s4, s5, s6] = [2, 0, 1, 6, 5, 3, 4]) := by
  decide

theorem forced (δ : Perm (Fin 7)) (h : IsCover (Gr 9) δ) :
    (∀ j, δ.symm j = (![1, 2, 0, 5, 6, 4, 3] : Fin 7 → Fin 7) j) ∨ (∀ j, δ.symm j = (![1, 2, 0, 6, 5, 3, 4] : Fin 7 → Fin 7) j) ∨ (∀ j, δ.symm j = (![2, 0, 1, 5, 6, 4, 3] : Fin 7 → Fin 7) j) ∨ (∀ j, δ.symm j = (![2, 0, 1, 6, 5, 3, 4] : Fin 7 → Fin 7) j) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : (δ.symm : Fin 7 → Fin 7) = ![δ.symm 0, δ.symm 1, δ.symm 2, δ.symm 3, δ.symm 4,
      δ.symm 5, δ.symm 6] := by
    funext j
    fin_cases j <;> rfl
  have hfix : ∀ j, δ.symm j ≠ j := by
    intro j hj
    apply h1 j
    conv_lhs => rw [← hj]
    simp
  have key := forced_dec _ (h3 0) _ (h3 1) _ (h3 2) _ (h3 3) _ (h3 4) _ (h3 5) _ (h3 6)
    (by rw [← hf]; exact hfix) (by rw [← hf]; exact h2) (by rw [← hf]; exact fun a b hab => δ.symm.injective hab)
  rcases key with k | k | k | k <;> simp only [List.cons.injEq] at k <;>
    [left; (right; left); (right; right; left); (right; right; right)] <;>
    intro j <;> fin_cases j <;> simp [k]

theorem stuck : ∀ δ' : Perm (Fin 7), IsCover (Gr 9) δ' →
    ∀ e' ∈ coverEdges δ', ¬ HasCover ((Gr 9).deleteEdges {e'}) := by
  rintro δ' hδ' e' ⟨j, rfl⟩ ⟨δ, hδ⟩
  have hadj := fun i => (SimpleGraph.deleteEdges_adj (G := Gr 9)
    (s := {s(j, δ'.symm j)})).mp (hδ.2.2 i)
  have hδ9 : IsCover (Gr 9) δ := ⟨hδ.1, hδ.2.1, fun i => (hadj i).1⟩
  have hdel : ∀ i, s(i, δ.symm i) ≠ s(j, δ'.symm j) := by
    intro i hi
    have := (hadj i).2
    rw [Set.mem_singleton_iff] at this
    exact this hi
  clear hadj hδ
  rcases forced δ' hδ' with h' | h' | h' | h' <;> rcases forced δ hδ9 with h | h | h | h <;>
    · simp only [h, h'] at hdel
      clear h h' hδ9 hδ'
      revert hdel
      revert j
      decide

theorem orbit (δ : Perm (Fin 7)) (T : Fin 7 → Bool) (hT : ∀ v, T v = true → T (δ v) = true)
    (r : Fin 7) (h0 : T 0 = true) (hr : T r = false) : ¬ IsHamiltonian δ := by
  intro hH
  obtain ⟨m, hm⟩ := (hH 0 r).exists_nat_pow_eq
  have : ∀ m : ℕ, T ((δ ^ m) 0) = true := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hT _ ih
  have := this m
  rw [hm, hr] at this
  exact Bool.false_ne_true this

theorem not_ham : ∀ i ≤ 9, ¬ IsHamiltonian (dd i) := by
  intro i hi
  interval_cases i
  · exact orbit _ ![true, true, true, true, false, false, false] (by decide) 4 rfl rfl
  · exact orbit _ ![true, true, true, false, true, false, false] (by decide) 3 rfl rfl
  · exact orbit _ ![true, true, true, false, false, true, false] (by decide) 3 rfl rfl
  · exact orbit _ ![true, true, true, false, false, false, true] (by decide) 3 rfl rfl
  · exact orbit _ ![true, true, true, true, false, false, false] (by decide) 4 rfl rfl
  · exact orbit _ ![true, true, true, false, true, false, false] (by decide) 3 rfl rfl
  · exact orbit _ ![true, true, true, false, false, true, false] (by decide) 3 rfl rfl
  · exact orbit _ ![true, true, true, false, false, false, true] (by decide) 3 rfl rfl
  · exact orbit _ ![true, true, true, false, false, false, false] (by decide) 3 rfl rfl
  · exact orbit _ ![true, true, true, false, false, false, false] (by decide) 3 rfl rfl

end OMA.P405962

open OMA.P405962 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405962.main) := by
  intro h
  obtain ⟨i, hi, hH⟩ := h 7 (by norm_num) 9 Gr dd ee
    ⟨G0, cover_ok, fun i hi => ⟨step_mem i hi, step_has i hi, step_eq i hi⟩, stuck⟩
  exact not_ham i hi hH
