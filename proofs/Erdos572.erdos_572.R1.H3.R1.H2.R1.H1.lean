import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1_H2_R1
import Mathlib

namespace CyclePacking

open SimpleGraph
open scoped SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Two simple length-`k` paths in `G`, oriented from the same initial vertex to the
same terminal vertex. The two paths share only those vertices. -/
structure PathPair (G : SimpleGraph V) (k : ℕ) where
  left : Fin (k + 1) → V
  right : Fin (k + 1) → V
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  left_step (i : Fin k) : G.Adj (left i.castSucc) (left i.succ)
  right_step (i : Fin k) : G.Adj (right i.castSucc) (right i.succ)
  start_eq : left 0 = right 0
  end_eq : left (Fin.last k) = right (Fin.last k)
  meet {i j : Fin (k + 1)} : left i = right j →
    (i = 0 ∧ j = 0) ∨ (i = Fin.last k ∧ j = Fin.last k)

/-- A pair of length at least two has distinct paths, as witnessed by their first
internal vertices. -/
theorem PathPair.left_ne_right (P : PathPair G k) (hk : 2 ≤ k) : P.left ≠ P.right := by
  intro h
  let i : Fin (k + 1) := ⟨1, by omega⟩
  rcases P.meet (congrFun h i) with ⟨hi, _⟩ | ⟨hi, _⟩
  · have hi' := congrArg Fin.val hi
    change 1 = 0 at hi'
    omega
  · have hi' := congrArg Fin.val hi
    change 1 = k at hi'
    omega

private theorem cycleGraph_adj_iff_values (u v : Fin (2 * k)) :
    (cycleGraph (2 * k)).Adj u v ↔
      (u.val + 1 = v.val ∨ u.val + 1 = 2 * k ∧ v.val = 0) ∨
      (v.val + 1 = u.val ∨ v.val + 1 = 2 * k ∧ u.val = 0) := by
  have sub_eq (a b : Fin (2 * k)) : (a - b).val = 1 ↔
      b.val + 1 = a.val ∨ b.val + 1 = 2 * k ∧ a.val = 0 := by
    have h := Fin.intCast_val_sub_eq_sub_add_ite a b
    simp only [Fin.le_def] at h
    split at h <;> constructor
    · intro he
      omega
    · rintro (he | ⟨he, he'⟩) <;> omega
    · intro he
      omega
    · rintro (he | ⟨he, he'⟩) <;> omega
  rw [cycleGraph_adj', sub_eq, sub_eq, or_comm]

private def leftIndex (hk : 2 ≤ k) (i : Fin (k + 1)) : Fin (2 * k) :=
  ⟨i.val, by omega⟩

private def rightIndex (hk : 2 ≤ k) (i : Fin (k + 1)) : Fin (2 * k) :=
  ⟨if i.val = 0 then 0 else 2 * k - i.val, by split <;> omega⟩

/-- A copy of the even cycle gives the two paths from vertex `0` to vertex `k`. -/
def PathPair.ofCycleCopy (hk : 2 ≤ k) (f : (cycleGraph (2 * k)).Copy G) : PathPair G k where
  left i := f (leftIndex hk i)
  right i := f (rightIndex hk i)
  left_injective := by
    intro i j h
    have e := congrArg Fin.val (f.injective h)
    exact Fin.ext e
  right_injective := by
    intro i j h
    have e := congrArg Fin.val (f.injective h)
    simp only [rightIndex] at e
    apply Fin.ext
    split at e <;> split at e <;> omega
  left_step i := by
    apply f.toHom.map_adj
    exact (cycleGraph_adj_iff_values _ _).2 (Or.inl (Or.inl rfl))
  right_step i := by
    apply f.toHom.map_adj
    apply (cycleGraph_adj_iff_values _ _).2
    simp only [rightIndex, Fin.val_castSucc, Fin.val_succ, Nat.add_one_ne_zero, if_false]
    split <;> omega
  start_eq := rfl
  end_eq := by
    apply congrArg f
    apply Fin.ext
    change k = (if k = 0 then 0 else 2 * k - k)
    split <;> omega
  meet := by
    intro i j h
    have e := congrArg Fin.val (f.injective h)
    change i.val = (if j.val = 0 then 0 else 2 * k - j.val) at e
    split at e
    · exact Or.inl ⟨Fin.ext e, Fin.ext (by assumption)⟩
    · exact Or.inr ⟨Fin.ext (by change i.val = k; omega),
        Fin.ext (by change j.val = k; omega)⟩

private def PathPair.cycleVertex (P : PathPair G k) (i : Fin (2 * k)) : V :=
  if hi : i.val ≤ k then P.left ⟨i.val, by omega⟩
  else P.right ⟨2 * k - i.val, by omega⟩

private theorem PathPair.cycleVertex_right (P : PathPair G k) (i : Fin (2 * k))
    (hi : k ≤ i.val) : P.cycleVertex i = P.right ⟨2 * k - i.val, by omega⟩ := by
  unfold cycleVertex
  split
  next h =>
    have hl : (⟨i.val, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by
      change i.val = k
      omega)
    have hr : (⟨2 * k - i.val, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by
      change 2 * k - i.val = k
      omega)
    rw [hl, hr, P.end_eq]
  next => rfl

private theorem PathPair.cycleVertex_injective (P : PathPair G k) :
    Function.Injective P.cycleVertex := by
  intro u v h
  by_cases hu : u.val ≤ k <;> by_cases hv : v.val ≤ k
  · simp only [cycleVertex, dif_pos hu, dif_pos hv] at h
    have e := congrArg Fin.val (P.left_injective h)
    exact Fin.ext e
  · simp only [cycleVertex, dif_pos hu, dif_neg hv] at h
    rcases P.meet h with ⟨_, h0⟩ | ⟨_, hk⟩
    · have e := congrArg Fin.val h0
      change 2 * k - v.val = 0 at e
      omega
    · have e := congrArg Fin.val hk
      change 2 * k - v.val = k at e
      omega
  · simp only [cycleVertex, dif_neg hu, dif_pos hv] at h
    rcases P.meet h.symm with ⟨_, h0⟩ | ⟨_, hk⟩
    · have e := congrArg Fin.val h0
      change 2 * k - u.val = 0 at e
      omega
    · have e := congrArg Fin.val hk
      change 2 * k - u.val = k at e
      omega
  · simp only [cycleVertex, dif_neg hu, dif_neg hv] at h
    have e := congrArg Fin.val (P.right_injective h)
    change 2 * k - u.val = 2 * k - v.val at e
    exact Fin.ext (by omega)

private theorem PathPair.cycleVertex_adj_forward (P : PathPair G k) {u v : Fin (2 * k)}
    (h : u.val + 1 = v.val ∨ u.val + 1 = 2 * k ∧ v.val = 0) :
    G.Adj (P.cycleVertex u) (P.cycleVertex v) := by
  rcases h with h | ⟨hu, hv⟩
  · by_cases hv : v.val ≤ k
    · have hu : u.val ≤ k := by omega
      have h' : (⟨u.val + 1, by omega⟩ : Fin (k + 1)) = ⟨v.val, by omega⟩ := Fin.ext h
      rw [cycleVertex, dif_pos hu, cycleVertex, dif_pos hv, ← h']
      exact P.left_step ⟨u.val, by omega⟩
    · rw [P.cycleVertex_right u (by omega), P.cycleVertex_right v (by omega)]
      let j : Fin k := ⟨2 * k - v.val, by omega⟩
      have h' : j.succ = (⟨2 * k - u.val, by omega⟩ : Fin (k + 1)) := Fin.ext (by
        change 2 * k - v.val + 1 = 2 * k - u.val
        omega)
      rw [← h']
      exact (P.right_step j).symm
  · have hleft : P.cycleVertex v = P.left 0 := by
      rw [cycleVertex, dif_pos (show v.val ≤ k by omega)]
      exact congrArg P.left (Fin.ext hv)
    have hright : P.cycleVertex u = P.right (⟨1, by omega⟩ : Fin (k + 1)) := by
      rw [P.cycleVertex_right u (by omega)]
      exact congrArg P.right (Fin.ext (by change 2 * k - u.val = 1; omega))
    rw [hleft, hright, P.start_eq]
    exact (P.right_step ⟨0, by omega⟩).symm

/-- Following the left path and then reversing the right path gives a copy of the cycle. -/
def PathPair.toCycleCopy (P : PathPair G k) : (cycleGraph (2 * k)).Copy G where
  toHom :=
    { toFun := P.cycleVertex
      map_rel' := by
        intro u v huv
        rcases (cycleGraph_adj_iff_values u v).1 huv with h | h
        · exact P.cycleVertex_adj_forward h
        · exact (P.cycleVertex_adj_forward h).symm }
  injective' := P.cycleVertex_injective

/-- A graph contains the even cycle of length `2 * k` exactly when it has the
corresponding pair of paths. -/
theorem cycleGraph_isContained_iff_nonempty_pathPair (hk : 2 ≤ k) :
    cycleGraph (2 * k) ⊑ G ↔ Nonempty (PathPair G k) :=
  ⟨fun ⟨f⟩ ↦ ⟨PathPair.ofCycleCopy hk f⟩, fun ⟨P⟩ ↦ ⟨P.toCycleCopy⟩⟩

/-- A graph is free of the cycle of length `2 * k` exactly when it has no two
internally disjoint simple paths of length `k` with common endpoints. -/
theorem cycleGraph_free_iff_no_pathPair (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).Free G ↔ ¬ Nonempty (PathPair G k) :=
  (cycleGraph_isContained_iff_nonempty_pathPair (G := G) hk).not

end CyclePacking

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1.H1 := by
  intro k m hk G h
  apply (CyclePacking.cycleGraph_free_iff_no_pathPair hk).2
  rintro ⟨P⟩
  obtain ⟨i,j,hij,hn⟩ := h P.left P.right P.left_injective P.right_injective
    P.left_step P.right_step P.start_eq P.end_eq
  exact hn (P.meet hij)
