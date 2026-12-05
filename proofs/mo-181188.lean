import OMAStatements.S_mo_181188

namespace OMA.P_mo_181188

open OMA.S_mo_181188 CategoryTheory

private def pathSSet (n : ℕ) : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → Fin (n + 1) // ∀ i j, (f i : ℕ) ≤ (f j : ℕ) + 1}
  map θ := TypeCat.ofHom fun f =>
    ⟨fun i => f.val (θ.unop.toOrderHom i), fun _ _ => f.property _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def vertex (n : ℕ) (k : Fin (n + 1)) :
    (pathSSet n).obj (Opposite.op (SimplexCategory.mk 0)) :=
  ⟨fun _ => k, fun _ _ => Nat.le_succ _⟩

private lemma step_edge (n m : ℕ) (hm : m < n) :
    Edge (pathSSet n) (vertex n ⟨m, by omega⟩) (vertex n ⟨m + 1, by omega⟩) := by
  let e : (pathSSet n).obj (Opposite.op (SimplexCategory.mk 1)) :=
    ⟨fun i => if i = 0 then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩, by
      intro i j
      fin_cases i <;> fin_cases j <;> (simp; try omega)⟩
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    funext i
    fin_cases i
    rfl
  · apply Subtype.ext
    funext i
    fin_cases i
    rfl

private lemma path_connected (n : ℕ) : ∀ m (hm : m ≤ n),
    ConnectedByEdges (pathSSet n) (vertex n ⟨0, Nat.zero_lt_succ n⟩) (vertex n ⟨m, by omega⟩)
  | 0, _ => Relation.EqvGen.refl _
  | m + 1, hm =>
    Relation.EqvGen.trans _ _ _ (path_connected n m (by omega))
      (Relation.EqvGen.rel _ _ (step_edge n m (by omega)))

private lemma prod_edge_step {u v : (degreewiseProduct pathSSet).obj (Opposite.op (SimplexCategory.mk 0))}
    (h : Edge (degreewiseProduct pathSSet) u v) (n : ℕ) :
    ((u n).val 0 : ℕ) ≤ ((v n).val 0 : ℕ) + 1 ∧ ((v n).val 0 : ℕ) ≤ ((u n).val 0 : ℕ) + 1 := by
  rcases h with ⟨e, he1, he0⟩
  have h1 : (e n).val 0 = (u n).val 0 := by
    have := congrArg (fun x => (x n).val 0) he1
    exact this
  have h0 : (e n).val 1 = (v n).val 0 := by
    have := congrArg (fun x => (x n).val 0) he0
    exact this
  rw [← h1, ← h0]
  exact ⟨(e n).property 0 1, (e n).property 1 0⟩

private lemma prod_connected_bound
    {u v : (degreewiseProduct pathSSet).obj (Opposite.op (SimplexCategory.mk 0))}
    (h : ConnectedByEdges (degreewiseProduct pathSSet) u v) :
    ∃ L : ℕ, ∀ n : ℕ,
      ((u n).val 0 : ℕ) ≤ ((v n).val 0 : ℕ) + L ∧ ((v n).val 0 : ℕ) ≤ ((u n).val 0 : ℕ) + L := by
  induction h with
  | rel x y hxy =>
    exact ⟨1, fun n => prod_edge_step hxy n⟩
  | refl x =>
    exact ⟨0, fun n => ⟨by omega, by omega⟩⟩
  | symm x y _ ih =>
    rcases ih with ⟨L, hL⟩
    exact ⟨L, fun n => ⟨(hL n).2, (hL n).1⟩⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with ⟨L1, hL1⟩
    rcases ih2 with ⟨L2, hL2⟩
    refine ⟨L1 + L2, fun n => ?_⟩
    have h1 := hL1 n
    have h2 := hL2 n
    omega

theorem disproof : ¬ (type_of% @OMA.S_mo_181188.main) := by
  intro hmain
  let a : (degreewiseProduct pathSSet).obj (Opposite.op (SimplexCategory.mk 0)) :=
    fun n => vertex n ⟨0, Nat.zero_lt_succ n⟩
  let b : (degreewiseProduct pathSSet).obj (Opposite.op (SimplexCategory.mk 0)) :=
    fun n => vertex n ⟨n, Nat.lt_succ_self n⟩
  have hconn := hmain pathSSet a b (fun n => path_connected n n le_rfl)
  obtain ⟨L, hL⟩ := prod_connected_bound hconn
  have hcontra := (hL (L + 1)).2
  simp only [a, b, vertex] at hcontra
  omega

end OMA.P_mo_181188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) :=
  OMA.P_mo_181188.disproof
