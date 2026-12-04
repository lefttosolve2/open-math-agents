import OMAReductions.R_CernyConjecture_cerny_conjecture_R2

/-!
The three-state compression estimate is the triangle case of the Pin–Frankl
bound. The counting proof below uses paths in the graph of undistinguished
edges. It bounds the cost of merging any three specified states in any
synchronizing automaton, independently of the size of its alphabet.
-/

open Finset SimpleGraph
open scoped Sym2
namespace SolverB.Cerny
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- The triangle case of the Pin--Frankl count. Delete the distinguished edges.
Each deleted edge can be replaced by the other two sides of its triangle,
recursively using only earlier deleted edges. The remaining graph stays connected. -/
theorem triangle_count {t : ℕ} (x y z : Fin t → V)
    (hx : ∀ i, x i ≠ y i) (hy : ∀ i, x i ≠ z i) (hz : ∀ i, z i ≠ y i)
    (fresh : ∀ i j : Fin t, i < j →
      ¬(x j ∈ ({x i,y i,z i}:Finset V) ∧ y j ∈ ({x i,y i,z i}:Finset V))) :
    t ≤ (Fintype.card V - 1).choose 2 := by
  classical
  let edge (i : Fin t) := s(x i,y i)
  let R := univ.image edge
  let G := (⊤ : SimpleGraph V).deleteEdges (↑R : Set (Sym2 V))
  have endpoints (i : Fin t) {a b : V} (he : edge i = s(a,b)) (S : Finset V)
      (ha : a ∈ S) (hb : b ∈ S) : x i ∈ S ∧ y i ∈ S := by
    rcases Sym2.eq_iff.mp he with ⟨u,v⟩ | ⟨u,v⟩ <;> simp_all
  have ninj (i j : Fin t) (ij : i < j) : edge j ≠ edge i := by
    intro he;apply fresh i j ij
    exact endpoints j he _ (by simp) (by simp)
  have inj : Function.Injective edge := by
    intro i j he;rcases lt_trichotomy i j with ij | eq | ji
    · exact False.elim (ninj _ _ ij he.symm)
    · exact eq
    · exact False.elim (ninj _ _ ji he)
  have get (a b : V) (ne : a ≠ b) (h : s(a,b) ∉ R) : G.Reachable a b :=
    ((SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.top_adj ..).mpr ne,h⟩) : G.Adj a b).reachable
  have flip (j : Fin t) {a b : V} (he : edge j = s(a,b))
      (r : G.Reachable (x j) (y j)) : G.Reachable a b := by
    rcases Sym2.eq_iff.mp he with ⟨u,v⟩ | ⟨u,v⟩
    · simpa only [←u,←v] using r
    · simpa only [←u,←v] using r.symm
  have path (i : Fin t) : G.Reachable (x i) (y i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let S : Finset V := {x i,y i,z i}
      have side (a b : V) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
          (other : edge i ≠ s(a,b)) : G.Reachable a b := by
        by_cases h : s(a,b) ∈ R
        · obtain ⟨j,_,he⟩ := mem_image.mp h
          have ji : j < i := by
            rcases lt_trichotomy j i with lt | eq | gt
            · exact lt
            · exact False.elim (other (eq ▸ he))
            · exact False.elim (fresh i j gt (endpoints j he _ ha hb))
          exact flip j he (ih j ji)
        · exact get a b ne h
      apply (side (x i) (z i) (by simp [S]) (by simp [S]) (hy i) ?_).trans
        (side (z i) (y i) (by simp [S]) (by simp [S]) (hz i) ?_)
      · simp [edge,(hz i).symm,hy i]
      · simp [edge,hy i,hx i]
  have con : G.Connected := by
    constructor
    intro a b
    by_cases eq : a = b
    · subst b;exact SimpleGraph.Reachable.refl a
    by_cases h : s(a,b) ∈ R
    · obtain ⟨j,_,he⟩:=mem_image.mp h;exact flip j he (path j)
    · exact get a b eq h
  have sub : R ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he;obtain ⟨j,_,rfl⟩:=mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.top_adj ..).mpr (hx j))
  have egs : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ R := by
    ext e;simp only [G,mem_edgeFinset,edgeSet_deleteEdges,Set.mem_sdiff,Finset.mem_sdiff,SetLike.mem_coe]
  have c:=con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card] at c
  have total:=Finset.card_sdiff_add_card_eq_card sub
  rw [←egs,SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at total
  have rc : R.card = t := by simp [R,Finset.card_image_of_injective _ inj]
  have np:=Fintype.card_pos (α:=V)
  have pred : Fintype.card V = (Fintype.card V-1)+1 := by omega
  have split : (Fintype.card V).choose 2 = (Fintype.card V-1).choose 2+(Fintype.card V-1) := by
    conv_lhs => rw [pred]
    rw [Nat.choose_succ_succ];simp [add_comm]
  omega
end SolverB.Cerny

open Finset SimpleGraph
open scoped Sym2
namespace SolverB.Cerny
variable {α V : Type*} [Fintype V] (M : DFA α V)
private def collision (a b c : V) (u : List α) : Prop :=
  M.evalFrom a u = M.evalFrom b u ∨ M.evalFrom a u = M.evalFrom c u ∨ M.evalFrom b u = M.evalFrom c u

omit [Fintype V] in
private theorem collision_of_pair [DecidableEq V] (f : V → V) {a b c x y : V}
    (hx : x ∈ ({a,b,c}:Finset V)) (hy : y ∈ ({a,b,c}:Finset V)) (hne : x ≠ y) (hf : f x = f y) :
    f a = f b ∨ f a = f c ∨ f b = f c := by
  simp only [mem_insert,mem_singleton] at hx hy
  grind

private theorem word_bound (a b c : V) (w : List α) (heq : M.evalFrom a w = M.evalFrom b w)
    (minimal : ∀ v, collision M a b c v → w.length ≤ v.length) :
    w.length ≤ (Fintype.card V-1).choose 2 := by
  classical
  let _ : Nonempty V := ⟨a⟩
  let X (i : Fin w.length) := M.evalFrom a (w.take i)
  let Y (i : Fin w.length) := M.evalFrom b (w.take i)
  let Z (i : Fin w.length) := M.evalFrom c (w.take i)
  have non (i : Fin w.length) : ¬collision M a b c (w.take i) := by
    intro eq
    have hh:=minimal _ eq
    simp only [List.length_take,Nat.min_eq_left i.isLt.le] at hh
    exact i.isLt.not_ge hh
  have xy (i) : X i ≠ Y i := fun eq => non i (Or.inl eq)
  have xz (i) : X i ≠ Z i := fun eq => non i (Or.inr (Or.inl eq))
  have zy (i) : Z i ≠ Y i := fun eq => non i (Or.inr (Or.inr eq.symm))
  apply triangle_count X Y Z xy xz zy
  intro i j hij ⟨hx,hy⟩
  let f (q : V) := M.evalFrom q (w.drop j)
  have hf : f (X j) = f (Y j) := by
    dsimp [f,X,Y];rw [←DFA.evalFrom_of_append,←DFA.evalFrom_of_append,List.take_append_drop];exact heq
  have hu : collision M a b c (w.take i ++ w.drop j) := by
    simpa only [collision,DFA.evalFrom_of_append,f,X,Y,Z] using collision_of_pair f hx hy (xy j) hf
  have hh:=minimal _ hu
  simp only [List.length_append,List.length_take,List.length_drop,Nat.min_eq_left i.isLt.le] at hh
  have ij : (i:ℕ) < j := hij
  have := j.isLt
  omega

theorem compress_three (sync : M.IsSynchronizing) (a b c : V) :
    ∃ u : List α, collision M a b c u ∧ u.length ≤ (Fintype.card V-1).choose 2 := by
  classical
  let P (k : ℕ) := ∃ v : List α, v.length = k ∧ collision M a b c v
  obtain ⟨s,p,hs⟩:=sync
  have ex : ∃ k, P k := ⟨s.length,s,rfl,Or.inl ((hs a).trans (hs b).symm)⟩
  obtain ⟨w,hw,hh⟩:=Nat.find_spec ex
  have min (u : List α) (h : collision M a b c u) : w.length ≤ u.length := by
    rw [hw];exact Nat.find_min' ex ⟨u,rfl,h⟩
  refine ⟨w,hh,?_⟩
  rcases hh with ab | ac | bc
  · exact word_bound M a b c w ab min
  · apply word_bound M a c b w ac
    intro u h;apply min;unfold collision at *;grind
  · apply word_bound M b c a w bc
    intro u h;apply min;unfold collision at *;grind

theorem merge_pair (sync : M.IsSynchronizing) (a b : V) :
    ∃ w : List α, M.evalFrom a w = M.evalFrom b w ∧ w.length ≤ (Fintype.card V).choose 2 := by
  classical
  let P (k : ℕ) := ∃ v : List α, v.length = k ∧ M.evalFrom a v = M.evalFrom b v
  obtain ⟨s,p,hs⟩:=sync
  have ex : ∃ k, P k := ⟨s.length,s,rfl,(hs a).trans (hs b).symm⟩
  obtain ⟨w,hw,h⟩:=Nat.find_spec ex
  have minimal (u : List α) (hu : M.evalFrom a u = M.evalFrom b u) : w.length ≤ u.length := by
    rw [hw];exact Nat.find_min' ex ⟨u,rfl,hu⟩
  let X (i : Fin w.length) := M.evalFrom a (w.take i)
  let Y (i : Fin w.length) := M.evalFrom b (w.take i)
  let edge (i : Fin w.length) := s(X i,Y i)
  have ne (i : Fin w.length) : X i ≠ Y i := by
    intro eq;have hh:=minimal (w.take i) eq
    simp only [List.length_take,Nat.min_eq_left i.isLt.le] at hh;exact i.isLt.not_ge hh
  have norep (i j : Fin w.length) (hij : i < j) : edge i ≠ edge j := by
    intro same
    let f (q : V) := M.evalFrom q (w.drop j)
    have hfj : f (X j) = f (Y j) := by
      dsimp [f,X,Y];rw [←DFA.evalFrom_of_append,←DFA.evalFrom_of_append,List.take_append_drop];exact h
    have hfi : f (X i) = f (Y i) := by
      rcases Sym2.eq_iff.mp same with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v] <;> first | exact hfj | exact hfj.symm
    have hh:=minimal (w.take i ++ w.drop j) (by simpa only [DFA.evalFrom_of_append] using hfi)
    simp only [List.length_append,List.length_take,List.length_drop,Nat.min_eq_left i.isLt.le] at hh
    have ij : (i:ℕ) < j := hij
    have := j.isLt
    omega
  have inj : Function.Injective edge := by
    intro i j eq;rcases lt_trichotomy i j with ij | h | ji
    · exact False.elim (norep i j ij eq)
    · exact h
    · exact False.elim (norep j i ji eq.symm)
  have sub : Finset.univ.image edge ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he;obtain ⟨i,_,rfl⟩:=mem_image.mp he
    exact mem_edgeFinset.mpr ((top_adj ..).mpr (ne i))
  have cnt:=Finset.card_le_card sub
  simp only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,card_edgeFinset_top_eq_card_choose_two] at cnt
  exact ⟨w,h,cnt⟩

private theorem combine (n : ℕ) (hn : 0 < n) : (n-1).choose 2 + n.choose 2 = (n-1)^2 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one]
  have pascal (j : ℕ) : (j+1).choose 2 = j + j.choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ j 1
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    change k.choose 2 + (k+1).choose 2 = k^2 at ih
    change (k+1).choose 2 + ((k+1)+1).choose 2 = (k+1)^2
    rw [pascal k] at ih
    rw [pascal (k+1),pascal k];nlinarith only [ih]

theorem synchronize_three (sync : M.IsSynchronizing) (a b c : V) :
    ∃ w : List α, (M.evalFrom a w = M.evalFrom b w ∧ M.evalFrom b w = M.evalFrom c w) ∧
      w.length ≤ (Fintype.card V-1)^2 := by
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨u,hu,hlu⟩:=compress_three M sync a b c
  have finish (x y : V) (cover : ∀ q : V, q = a ∨ q = b ∨ q = c →
      M.evalFrom q u = x ∨ M.evalFrom q u = y) :
      ∃ w : List α, (M.evalFrom a w = M.evalFrom b w ∧ M.evalFrom b w = M.evalFrom c w) ∧
        w.length ≤ (Fintype.card V-1)^2 := by
    obtain ⟨v,hh,hlv⟩:=merge_pair M sync x y
    have eval (q : V) (hq : q = a ∨ q = b ∨ q = c) : M.evalFrom q (u++v) = M.evalFrom y v := by
      rw [DFA.evalFrom_of_append];rcases cover q hq with eq | eq <;> rw [eq]; assumption
    have ha:=eval a (by simp);have hb:=eval b (by simp);have hc:=eval c (by simp)
    exact ⟨u++v,⟨ha.trans hb.symm,hb.trans hc.symm⟩,by rw [List.length_append,←combine _ Fintype.card_pos];omega⟩
  rcases hu with hh | hh | hh
  · apply finish (M.evalFrom a u) (M.evalFrom c u);intro q hq;grind
  · apply finish (M.evalFrom a u) (M.evalFrom b u);intro q hq;grind
  · apply finish (M.evalFrom a u) (M.evalFrom b u);intro q hq;grind

end SolverB.Cerny

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1
open SolverB.Cerny

private def tripleTests {α σ : Type} (M : DFA α σ) (x y z : σ) : Prop :=
  ∀ w : List α, M.evalFrom x w = M.evalFrom y w → M.evalFrom y w = M.evalFrom z w →
    M.IsSynchronizingWord w

private def fourTests {α σ : Type} (M : DFA α σ) (x y z t : σ) : Prop :=
  ∀ w : List α, M.evalFrom x w = M.evalFrom y w → M.evalFrom y w = M.evalFrom z w →
    M.evalFrom z w = M.evalFrom t w → M.IsSynchronizingWord w

private def unbalanced {α σ : Type} [Fintype α] (M : DFA α σ) : Prop :=
  ¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α

/-- If four states suffice to test synchronization and no triple suffices, only the
cost of merging those four specified states remains to be bounded. -/
def H1 : Prop := ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ),
  M.IsSynchronizing → unbalanced M → (¬ ∃ x y z, tripleTests M x y z) →
  ∀ x y z t, fourTests M x y z t → ∃ w : List α,
  (M.evalFrom x w = M.evalFrom y w ∧ M.evalFrom y w = M.evalFrom z w ∧
    M.evalFrom z w = M.evalFrom t w) ∧ w.length ≤ (Fintype.card σ-1)^2

/-- The residual class requires more than four states to certify a reset. In
particular no automaton on at most four states can occur in this branch. -/
def H2 : Prop := ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ),
  M.IsSynchronizing → unbalanced M → (¬ ∃ x y z t, fourTests M x y z t) →
  ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ-1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2.H2 := by
  intro hfour hlarge α σ _ _ M hs hu
  by_cases ht : ∃ x y z, tripleTests M x y z
  · obtain ⟨x,y,z,cert⟩:=ht
    obtain ⟨w,⟨hxy,hyz⟩,hl⟩:=synchronize_three M hs x y z
    exact ⟨w,cert w hxy hyz,hl⟩
  by_cases hf : ∃ x y z t, fourTests M x y z t
  · obtain ⟨x,y,z,t,cert⟩:=hf
    obtain ⟨w,⟨hxy,hyz,hzt⟩,hl⟩:=hfour M hs hu ht x y z t cert
    exact ⟨w,cert w hxy hyz hzt,hl⟩
  exact hlarge M hs hu hf
end OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1
