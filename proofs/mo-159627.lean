import OMAStatements.S_mo_159627

namespace OMA.P_mo_159627

open SimpleGraph OMA.S_mo_159627

private def adj1 (u v : Fin 10) : Bool :=
  (u.val ≤ 2 && 3 ≤ v.val && v.val ≤ 5) || (v.val ≤ 2 && 3 ≤ u.val && u.val ≤ 5)

private def adj2 (u v : Fin 10) : Bool :=
  ((u.val ≤ 1 || u.val == 6) && 7 ≤ v.val) || ((v.val ≤ 1 || v.val == 6) && 7 ≤ u.val)

private lemma dart_ext {V : Type*} {G : SimpleGraph V} {d₁ d₂ : G.Dart}
    (h1 : d₁.fst = d₂.fst) (h2 : d₁.snd = d₂.snd) : d₁ = d₂ := by
  cases d₁
  cases d₂
  congr 1
  exact Prod.ext h1 h2

private lemma adj1_symm : ∀ u v : Fin 10, adj1 u v = true → adj1 v u = true := by decide
private lemma adj2_symm : ∀ u v : Fin 10, adj2 u v = true → adj2 v u = true := by decide
private lemma adj1_loopless : ∀ u : Fin 10, adj1 u u = true → False := by decide
private lemma adj2_loopless : ∀ u : Fin 10, adj2 u u = true → False := by decide
private lemma adj1_verts : ∀ u v : Fin 10, adj1 u v = true → u.val ≤ 5 := by decide
private lemma adj2_verts : ∀ u v : Fin 10, adj2 u v = true → u.val ≤ 1 ∨ 6 ≤ u.val := by decide

private def myG : SimpleGraph (Fin 10) where
  Adj u v := adj1 u v = true ∨ adj2 u v = true
  symm := ⟨fun u v h => h.elim (fun h1 => Or.inl (adj1_symm u v h1)) (fun h2 => Or.inr (adj2_symm u v h2))⟩
  loopless := ⟨fun u h => h.elim (adj1_loopless u) (adj2_loopless u)⟩

private lemma myG_adj_iff (u v : Fin 10) : myG.Adj u v ↔ (adj1 u v = true ∨ adj2 u v = true) :=
  Iff.rfl

private def myH0 : myG.Subgraph where
  verts := {u : Fin 10 | u.val ≤ 5}
  Adj u v := adj1 u v = true
  adj_sub h := Or.inl h
  edge_vert h := adj1_verts _ _ h
  symm := ⟨fun u v h => adj1_symm u v h⟩

private def myH1 : myG.Subgraph where
  verts := {u : Fin 10 | u.val ≤ 1 ∨ 6 ≤ u.val}
  Adj u v := adj2 u v = true
  adj_sub h := Or.inr h
  edge_vert h := adj2_verts _ _ h
  symm := ⟨fun u v h => adj2_symm u v h⟩

private def myH (i : Fin 2) : myG.Subgraph :=
  if i = 0 then myH0 else myH1

private lemma disjoint_myH : Disjoint myH0.edgeSet myH1.edgeSet := by
  rw [Set.disjoint_left]
  intro e he0 he1
  induction e using Sym2.ind with
  | _ u v =>
    change adj1 u v = true at he0
    change adj2 u v = true at he1
    have hdec : ∀ u v : Fin 10, adj1 u v = true → adj2 u v = true → False := by decide
    exact hdec u v he0 he1

private lemma inter_verts_myH : (myH0.verts ∩ myH1.verts).ncard ≤ 2 := by
  have hsub : myH0.verts ∩ myH1.verts ⊆ ({0, 1} : Finset (Fin 10)) := by
    intro u hu
    rcases hu with ⟨h0, h1⟩
    change u.val ≤ 5 at h0
    change u.val ≤ 1 ∨ 6 ≤ u.val at h1
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  calc (myH0.verts ∩ myH1.verts).ncard
      ≤ (({0, 1} : Finset (Fin 10)) : Set (Fin 10)).ncard := Set.ncard_le_ncard hsub
    _ = ({0, 1} : Finset (Fin 10)).card := Set.ncard_coe_finset _
    _ ≤ 2 := by decide

-- Rotation system for myG giving 8 faces (genus <= 1)
private def nextNbrG (u v : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => match v.val with | 4 => 8 | 8 => 7 | 7 => 3 | 3 => 9 | 9 => 5 | 5 => 4 | _ => v
  | 1 => match v.val with | 7 => 9 | 9 => 3 | 3 => 5 | 5 => 8 | 8 => 4 | 4 => 7 | _ => v
  | 2 => match v.val with | 3 => 4 | 4 => 5 | 5 => 3 | _ => v
  | 3 => match v.val with | 1 => 0 | 0 => 2 | 2 => 1 | _ => v
  | 4 => match v.val with | 0 => 2 | 2 => 1 | 1 => 0 | _ => v
  | 5 => match v.val with | 2 => 0 | 0 => 1 | 1 => 2 | _ => v
  | 6 => match v.val with | 7 => 8 | 8 => 9 | 9 => 7 | _ => v
  | 7 => match v.val with | 1 => 0 | 0 => 6 | 6 => 1 | _ => v
  | 8 => match v.val with | 0 => 1 | 1 => 6 | 6 => 0 | _ => v
  | 9 => match v.val with | 6 => 0 | 0 => 1 | 1 => 6 | _ => v
  | _ => v

private def prevNbrG (u v : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => match v.val with | 8 => 4 | 7 => 8 | 3 => 7 | 9 => 3 | 5 => 9 | 4 => 5 | _ => v
  | 1 => match v.val with | 9 => 7 | 3 => 9 | 5 => 3 | 8 => 5 | 4 => 8 | 7 => 4 | _ => v
  | 2 => match v.val with | 4 => 3 | 5 => 4 | 3 => 5 | _ => v
  | 3 => match v.val with | 0 => 1 | 2 => 0 | 1 => 2 | _ => v
  | 4 => match v.val with | 2 => 0 | 1 => 2 | 0 => 1 | _ => v
  | 5 => match v.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => v
  | 6 => match v.val with | 8 => 7 | 9 => 8 | 7 => 9 | _ => v
  | 7 => match v.val with | 0 => 1 | 6 => 0 | 1 => 6 | _ => v
  | 8 => match v.val with | 1 => 0 | 6 => 1 | 0 => 6 | _ => v
  | 9 => match v.val with | 0 => 6 | 1 => 0 | 6 => 1 | _ => v
  | _ => v

private lemma nextNbrG_adj {u v : Fin 10} (h : myG.Adj u v) : myG.Adj u (nextNbrG u v) := by
  have hdec : ∀ u v : Fin 10, (adj1 u v = true ∨ adj2 u v = true) →
      (adj1 u (nextNbrG u v) = true ∨ adj2 u (nextNbrG u v) = true) := by decide
  exact (myG_adj_iff _ _).mpr (hdec u v ((myG_adj_iff _ _).mp h))

private lemma prevNbrG_adj {u v : Fin 10} (h : myG.Adj u v) : myG.Adj u (prevNbrG u v) := by
  have hdec : ∀ u v : Fin 10, (adj1 u v = true ∨ adj2 u v = true) →
      (adj1 u (prevNbrG u v) = true ∨ adj2 u (prevNbrG u v) = true) := by decide
  exact (myG_adj_iff _ _).mpr (hdec u v ((myG_adj_iff _ _).mp h))

private lemma prev_nextNbrG {u v : Fin 10} (h : myG.Adj u v) : prevNbrG u (nextNbrG u v) = v := by
  have hdec : ∀ u v : Fin 10, (adj1 u v = true ∨ adj2 u v = true) →
      prevNbrG u (nextNbrG u v) = v := by decide
  exact hdec u v ((myG_adj_iff _ _).mp h)

private lemma next_prevNbrG {u v : Fin 10} (h : myG.Adj u v) : nextNbrG u (prevNbrG u v) = v := by
  have hdec : ∀ u v : Fin 10, (adj1 u v = true ∨ adj2 u v = true) →
      nextNbrG u (prevNbrG u v) = v := by decide
  exact hdec u v ((myG_adj_iff _ _).mp h)

private def sigmaG : Equiv.Perm myG.Dart where
  toFun d := ⟨(d.fst, nextNbrG d.fst d.snd), nextNbrG_adj d.adj⟩
  invFun d := ⟨(d.fst, prevNbrG d.fst d.snd), prevNbrG_adj d.adj⟩
  left_inv d := dart_ext rfl (prev_nextNbrG d.adj)
  right_inv d := dart_ext rfl (next_prevNbrG d.adj)

private def iterNextG : ℕ → Fin 10 → Fin 10 → Fin 10
  | 0, _, v => v
  | k + 1, u, v => nextNbrG u (iterNextG k u v)

private lemma sigmaG_pow (k : ℕ) (d : myG.Dart) :
    ((sigmaG ^ k) d).fst = d.fst ∧ ((sigmaG ^ k) d).snd = iterNextG k d.fst d.snd := by
  induction k with
  | zero => simp [iterNextG]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with ⟨hf, hs⟩
    refine ⟨hf, ?_⟩
    change nextNbrG ((sigmaG ^ k) d).fst ((sigmaG ^ k) d).snd = nextNbrG d.fst (iterNextG k d.fst d.snd)
    rw [hf, hs]

private lemma sigmaG_sameCycle_iff : IsRotation myG sigmaG := by
  intro d d'
  constructor
  · rintro ⟨n, rfl⟩
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have hinv : ∀ x : myG.Dart, (sigmaG⁻¹ x).fst = x.fst := fun _ => rfl
      rw [hinv, ih]
  · intro h
    rcases d with ⟨⟨u, a⟩, ha⟩
    rcases d' with ⟨⟨u', b⟩, hb⟩
    dsimp only at h
    subst h
    have hpow : ∀ u a b : Fin 10, (adj1 u a = true ∨ adj2 u a = true) →
        (adj1 u b = true ∨ adj2 u b = true) → ∃ k : Fin 6, iterNextG k.val u a = b := by
      decide
    obtain ⟨k, hk⟩ := hpow u a b ((myG_adj_iff _ _).mp ha) ((myG_adj_iff _ _).mp hb)
    refine ⟨(k.val : ℤ), ?_⟩
    rw [zpow_natCast]
    apply dart_ext
    · exact (sigmaG_pow k.val ⟨(u, a), ha⟩).1
    · rw [(sigmaG_pow k.val ⟨(u, a), ha⟩).2, hk]

private def faceIdGVal (u v : Fin 10) : Fin 8 :=
  match u.val with
  | 0 => match v.val with | 3 => 0 | 4 => 1 | 5 => 2 | 7 => 3 | 8 => 4 | 9 => 5 | _ => 0
  | 1 => match v.val with | 3 => 5 | 4 => 4 | 5 => 6 | 7 => 0 | 8 => 2 | 9 => 7 | _ => 0
  | 2 => match v.val with | 3 => 6 | 4 => 0 | 5 => 1 | _ => 0
  | 3 => match v.val with | 0 => 5 | 1 => 6 | 2 => 0 | _ => 0
  | 4 => match v.val with | 0 => 4 | 1 => 0 | 2 => 1 | _ => 0
  | 5 => match v.val with | 0 => 1 | 1 => 2 | 2 => 6 | _ => 0
  | 6 => match v.val with | 7 => 7 | 8 => 3 | 9 => 2 | _ => 0
  | 7 => match v.val with | 0 => 0 | 1 => 7 | 6 => 3 | _ => 0
  | 8 => match v.val with | 0 => 3 | 1 => 4 | 6 => 2 | _ => 0
  | 9 => match v.val with | 0 => 2 | 1 => 5 | 6 => 7 | _ => 0
  | _ => 0

private def faceRepGPair (i : Fin 8) : Fin 10 × Fin 10 :=
  match i with
  | 0 => (0, 3)
  | 1 => (0, 4)
  | 2 => (0, 5)
  | 3 => (0, 7)
  | 4 => (0, 8)
  | 5 => (0, 9)
  | 6 => (1, 5)
  | 7 => (1, 9)

private lemma faceRepGPair_adj (i : Fin 8) : myG.Adj (faceRepGPair i).1 (faceRepGPair i).2 := by
  have hdec : ∀ i : Fin 8, (adj1 (faceRepGPair i).1 (faceRepGPair i).2 = true ∨
      adj2 (faceRepGPair i).1 (faceRepGPair i).2 = true) := by decide
  exact (myG_adj_iff _ _).mpr (hdec i)

private def faceRepG (i : Fin 8) : myG.Dart :=
  ⟨faceRepGPair i, faceRepGPair_adj i⟩

private def stepFaceG (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  (p.2, nextNbrG p.2 p.1)

private def iterFaceG : ℕ → Fin 10 × Fin 10 → Fin 10 × Fin 10
  | 0, p => p
  | k + 1, p => stepFaceG (iterFaceG k p)

private lemma facePermG_step (d : myG.Dart) :
    (facePerm myG sigmaG d).fst = (stepFaceG (d.fst, d.snd)).1 ∧
    (facePerm myG sigmaG d).snd = (stepFaceG (d.fst, d.snd)).2 :=
  ⟨rfl, rfl⟩

private lemma facePermG_pow (k : ℕ) (d : myG.Dart) :
    ((facePerm myG sigmaG ^ k) d).fst = (iterFaceG k (d.fst, d.snd)).1 ∧
    ((facePerm myG sigmaG ^ k) d).snd = (iterFaceG k (d.fst, d.snd)).2 := by
  induction k with
  | zero => simp [iterFaceG]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with ⟨hf, hs⟩
    change (stepFaceG (((facePerm myG sigmaG ^ k) d).fst, ((facePerm myG sigmaG ^ k) d).snd)).1 =
      (stepFaceG (iterFaceG k (d.fst, d.snd))).1 ∧
      (stepFaceG (((facePerm myG sigmaG ^ k) d).fst, ((facePerm myG sigmaG ^ k) d).snd)).2 =
      (stepFaceG (iterFaceG k (d.fst, d.snd))).2
    rw [hf, hs]
    exact ⟨rfl, rfl⟩

private lemma faceIdG_step (d : myG.Dart) :
    faceIdGVal (facePerm myG sigmaG d).fst (facePerm myG sigmaG d).snd = faceIdGVal d.fst d.snd := by
  have hdec : ∀ u v : Fin 10, (adj1 u v = true ∨ adj2 u v = true) →
      faceIdGVal (stepFaceG (u, v)).1 (stepFaceG (u, v)).2 = faceIdGVal u v := by
    decide
  exact hdec d.fst d.snd ((myG_adj_iff _ _).mp d.adj)

private lemma faceIdG_inv {d d' : myG.Dart} (h : (facePerm myG sigmaG).SameCycle d d') :
    faceIdGVal d.fst d.snd = faceIdGVal d'.fst d'.snd := by
  rcases h with ⟨n, rfl⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, faceIdG_step]
    exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hstep := faceIdG_step ((facePerm myG sigmaG)⁻¹ ((facePerm myG sigmaG ^ (-(k : ℤ))) d))
    change faceIdGVal ((facePerm myG sigmaG) ((facePerm myG sigmaG).symm ((facePerm myG sigmaG ^ (-(k : ℤ))) d))).fst
      ((facePerm myG sigmaG) ((facePerm myG sigmaG).symm ((facePerm myG sigmaG ^ (-(k : ℤ))) d))).snd = _ at hstep
    rw [(facePerm myG sigmaG).apply_symm_apply] at hstep
    rw [← hstep, ih]

private lemma faceRepG_cycle (d : myG.Dart) :
    (facePerm myG sigmaG).SameCycle d (faceRepG (faceIdGVal d.fst d.snd)) := by
  have hdec : ∀ u v : Fin 10, (adj1 u v = true ∨ adj2 u v = true) →
      ∃ k : Fin 6, iterFaceG k.val (u, v) = faceRepGPair (faceIdGVal u v) := by
    decide
  obtain ⟨k, hk⟩ := hdec d.fst d.snd ((myG_adj_iff _ _).mp d.adj)
  refine ⟨(k.val : ℤ), ?_⟩
  rw [zpow_natCast]
  have hp := facePermG_pow k.val d
  ext
  · rw [hp.1, hk]; rfl
  · rw [hp.2, hk]; rfl

private lemma faceIdG_rep (i : Fin 8) : faceIdGVal (faceRepG i).fst (faceRepG i).snd = i := by
  fin_cases i <;> decide

private lemma numFaces_myG : numFaces myG sigmaG = 8 := by
  have hiso : {v : Fin 10 | ∀ w : Fin 10, ¬ myG.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    refine ⟨if v.val ≤ 2 then 3 else if v.val ≤ 5 then 0 else if v.val == 6 then 7 else 0, ?_⟩
    rw [myG_adj_iff]
    fin_cases v <;> decide
  have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm myG sigmaG))) = 8 := by
    let phi : Quotient (Equiv.Perm.SameCycle.setoid (facePerm myG sigmaG)) → Fin 8 :=
      Quotient.lift (fun d : myG.Dart => faceIdGVal d.fst d.snd) (fun _ _ h => faceIdG_inv h)
    rw [← Nat.card_fin 8]
    refine Nat.card_eq_of_bijective phi ?_
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | _ d₁ =>
        induction q₂ using Quotient.inductionOn with
        | _ d₂ =>
          apply Quotient.sound
          have h1 := faceRepG_cycle d₁
          have h2 := faceRepG_cycle d₂
          dsimp [phi] at hq
          rw [hq] at h1
          exact h1.trans h2.symm
    · intro i
      exact ⟨Quotient.mk _ (faceRepG i), faceIdG_rep i⟩
  simp [numFaces, hiso, hcard]

private lemma card_edgeSet_myG : myG.edgeSet.ncard = 18 := by
  let f : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) → Sym2 (Fin 10)
    | Sum.inl (a, b) => s(⟨a.val, by omega⟩, ⟨3 + b.val, by omega⟩)
    | Sum.inr (a, b) => s(if a.val ≤ 1 then ⟨a.val, by omega⟩ else 6, ⟨7 + b.val, by omega⟩)
  have hcard : ((Set.univ : Set ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)))).ncard = 18 := by
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_prod, Nat.card_fin]
  rw [← hcard]
  symm
  refine Set.ncard_congr (fun x _ => f x) ?_ ?_ ?_
  · intro x _
    rcases x with ⟨a, b⟩ | ⟨a, b⟩
    · change myG.Adj _ _
      rw [myG_adj_iff]
      fin_cases a <;> fin_cases b <;> decide
    · change myG.Adj _ _
      rw [myG_adj_iff]
      fin_cases a <;> fin_cases b <;> decide
  · intro x₁ x₂ _ _ h
    rcases x₁ with ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ <;> rcases x₂ with ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩
    · simp only [f, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp at h1v h2v
        have ha : a₁ = a₂ := Fin.ext h1v
        have hb : b₁ = b₂ := Fin.ext (by omega)
        subst ha; subst hb; rfl
      · exfalso; have h1v := congrArg Fin.val h1; dsimp at h1v; omega
    · simp only [f, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp [f] at h1v h2v;
          simp only [apply_ite Fin.val] at h1v h2v; split_ifs at h1v h2v <;> omega)
    · simp only [f, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp [f] at h1v h2v;
          simp only [apply_ite Fin.val] at h1v h2v; split_ifs at h1v h2v <;> omega)
    · simp only [f, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp [f] at h1v h2v
        simp only [apply_ite Fin.val] at h1v
        have ha1 := a₁.isLt; have ha2 := a₂.isLt
        have ha : a₁ = a₂ := Fin.ext (by split_ifs at h1v <;> omega)
        have hb : b₁ = b₂ := Fin.ext (by omega)
        subst ha; subst hb; rfl
      · exfalso
        have h2v := congrArg Fin.val h2; dsimp [f] at h2v
        simp only [apply_ite Fin.val] at h2v
        split_ifs at h2v <;> omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      change myG.Adj u v at he
      rw [myG_adj_iff] at he
      have hex : ∃ x : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3), f x = s(u, v) := by
        fin_cases u <;> fin_cases v <;> revert he <;> decide
      obtain ⟨x, hx⟩ := hex
      exact ⟨x, Set.mem_univ x, hx⟩

private lemma card_cc_myG : Nat.card myG.ConnectedComponent = 1 := by
  have hreach : ∀ u : Fin 10, myG.Reachable 0 u := by
    have hadj : ∀ a b : Fin 10, (adj1 a b = true ∨ adj2 a b = true) → myG.Adj a b :=
      fun a b h => (myG_adj_iff a b).mpr h
    intro u
    fin_cases u
    · exact Reachable.refl 0
    · exact (Adj.reachable (hadj 0 3 (by decide))).trans (Adj.reachable (hadj 3 1 (by decide)))
    · exact (Adj.reachable (hadj 0 3 (by decide))).trans (Adj.reachable (hadj 3 2 (by decide)))
    · exact Adj.reachable (hadj 0 3 (by decide))
    · exact Adj.reachable (hadj 0 4 (by decide))
    · exact Adj.reachable (hadj 0 5 (by decide))
    · exact (Adj.reachable (hadj 0 7 (by decide))).trans (Adj.reachable (hadj 7 6 (by decide)))
    · exact Adj.reachable (hadj 0 7 (by decide))
    · exact Adj.reachable (hadj 0 8 (by decide))
    · exact Adj.reachable (hadj 0 9 (by decide))
  haveI : Subsingleton myG.ConnectedComponent := ⟨fun c₁ c₂ => by
    induction c₁ using ConnectedComponent.ind with
    | _ u =>
      induction c₂ using ConnectedComponent.ind with
      | _ v =>
        exact ConnectedComponent.sound ((hreach u).symm.trans (hreach v))⟩
  haveI : Nonempty myG.ConnectedComponent := ⟨myG.connectedComponentMk 0⟩
  exact Nat.card_unique

private lemma genus_myG_le_one : genus myG ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨sigmaG, sigmaG_sameCycle_iff, ?_⟩
  rw [Nat.card_fin, card_edgeSet_myG, numFaces_myG, card_cc_myG]
  norm_num

-- General lower bound for K_{3,3}-like graphs: genus >= 1
private lemma sameCycle_fst_of_isRotation {V : Type*} (K : SimpleGraph V) (σ : Equiv.Perm K.Dart)
    (hrot : IsRotation K σ) (d : K.Dart) : (σ d).fst = d.fst :=
  ((hrot d (σ d)).mp ⟨1, by simp⟩).symm

private lemma genus_ge_one_of_bipartite_6_9 {V : Type} [Finite V] (K : SimpleGraph V)
    (hV : Nat.card V = 6) (hE : K.edgeSet.ncard = 9) (hC : Nat.card K.ConnectedComponent = 1)
    (hD : Nat.card K.Dart = 18)
    (hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ K.Adj v w₁ ∧ K.Adj v w₂)
    (hnotri : ∀ a b c : V, ¬ (K.Adj a b ∧ K.Adj b c ∧ K.Adj c a))
    (h1 : ∃ σ : Equiv.Perm K.Dart, IsRotation K σ ∧ numFaces K σ = 3) :
    1 ≤ genus K := by
  have h1mem : 1 ∈ {g : ℕ | ∃ σ : Equiv.Perm K.Dart, IsRotation K σ ∧
      (Nat.card V : ℤ) - (K.edgeSet.ncard : ℤ) + (numFaces K σ : ℤ) =
        2 * (Nat.card K.ConnectedComponent : ℤ) - 2 * (g : ℤ)} := by
    obtain ⟨σ, hσ, hf⟩ := h1
    refine ⟨σ, hσ, ?_⟩
    rw [hV, hE, hf, hC]
    norm_num
  apply le_csInf ⟨1, h1mem⟩
  rintro g ⟨σ, hrot, heuler⟩
  by_contra hlt
  have hg0 : g = 0 := by omega
  subst hg0
  have hiso : {v : V | ∀ w : V, ¬ K.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨w₁, _, _, hadj, _⟩ := hdeg v
    exact ⟨w₁, hadj⟩
  have hf5 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm K σ))) = 5 := by
    rw [hV, hE, hC] at heuler
    have hnf : numFaces K σ = 5 := by
      have : (numFaces K σ : ℤ) = 5 := by omega
      exact Int.ofNat.inj this
    simp [numFaces, hiso] at hnf
    exact hnf
  set P := facePerm K σ
  have hP_fst : ∀ d : K.Dart, (P d).fst = d.snd := by
    intro d
    change (σ d.symm).fst = d.snd
    rw [sameCycle_fst_of_isRotation K σ hrot d.symm]
    rfl
  have hne1 : ∀ d : K.Dart, P d ≠ d := by
    intro d h
    have := congrArg (fun x : K.Dart => x.fst) h
    rw [hP_fst] at this
    exact K.ne_of_adj d.adj this.symm
  have hne2 : ∀ d : K.Dart, P (P d) ≠ d := by
    intro d h
    set d₁ := P d
    have h1f : d₁.fst = d.snd := hP_fst d
    have h2f : d.fst = d₁.snd := by
      have := congrArg (fun x : K.Dart => x.fst) h
      rw [hP_fst d₁] at this
      exact this.symm
    have hd1 : d₁ = d.symm := dart_ext h1f h2f.symm
    have hfix : σ d.symm = d.symm := by
      change P d = d.symm at hd1
      exact hd1
    obtain ⟨w₁, w₂, hwne, ha1, ha2⟩ := hdeg d.snd
    have hex : ∃ w : V, w ≠ d.fst ∧ K.Adj d.snd w := by
      by_cases h1eq : w₁ = d.fst
      · exact ⟨w₂, fun h => hwne (h1eq.trans h.symm), ha2⟩
      · exact ⟨w₁, h1eq, ha1⟩
    obtain ⟨w, hwf, haw⟩ := hex
    let d' : K.Dart := ⟨(d.snd, w), haw⟩
    have hsc : σ.SameCycle d.symm d' := (hrot d.symm d').mpr rfl
    rcases hsc with ⟨n, hn⟩
    have hpowfix : ∀ m : ℤ, (σ ^ m) d.symm = d.symm := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfix]
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        exact (Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm)
    rw [hpowfix n] at hn
    exact hwf (congrArg (fun x : K.Dart => x.snd) hn).symm
  have hne3 : ∀ d : K.Dart, P (P (P d)) ≠ d := by
    intro d h
    set d₁ := P d
    set d₂ := P d₁
    have h1f : d₁.fst = d.snd := hP_fst d
    have h2f : d₂.fst = d₁.snd := hP_fst d₁
    have h3f : d.fst = d₂.snd := by
      have := congrArg (fun x : K.Dart => x.fst) h
      rw [hP_fst d₂] at this
      exact this.symm
    apply hnotri d.fst d₁.fst d₂.fst
    refine ⟨?_, ?_, ?_⟩
    · rw [h1f]; exact d.adj
    · rw [h2f]; exact d₁.adj
    · rw [h3f]; exact d₂.adj
  -- Map each quotient class to 4 distinct darts inside it -> card Dart >= 4 * 5 = 20
  classical
  haveI : Finite K.Dart :=
    Finite.of_injective Dart.toProd (fun _ _ h => dart_ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let Q := Quotient (Equiv.Perm.SameCycle.setoid P)
  haveI : Fintype K.Dart := Fintype.ofFinite K.Dart
  haveI : Fintype Q := Fintype.ofFinite Q
  have h4 : ∀ q : Q, 4 ≤ (Finset.univ.filter (fun d : K.Dart => Quotient.mk _ d = q)).card := by
    intro q
    induction q using Quotient.inductionOn with
    | _ d =>
      have hsub : ({d, P d, P (P d), P (P (P d))} : Finset K.Dart) ⊆
          Finset.univ.filter (fun x : K.Dart => Quotient.mk (Equiv.Perm.SameCycle.setoid P) x = Quotient.mk _ d) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Quotient.sound
        apply Equiv.Perm.SameCycle.symm
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp⟩
        · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add, zpow_one]; rfl⟩
        · exact ⟨3, by rw [show (3 : ℤ) = 1 + 1 + 1 by rfl, zpow_add, zpow_add, zpow_one]; rfl⟩
      have hcard4 : ({d, P d, P (P d), P (P (P d))} : Finset K.Dart).card = 4 := by
        have h01 : d ≠ P d := (hne1 d).symm
        have h02 : d ≠ P (P d) := (hne2 d).symm
        have h03 : d ≠ P (P (P d)) := (hne3 d).symm
        have h12 : P d ≠ P (P d) := fun h => h01 (P.injective h)
        have h13 : P d ≠ P (P (P d)) := fun h => h02 (P.injective h)
        have h23 : P (P d) ≠ P (P (P d)) := fun h => h01 (P.injective (P.injective h))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [h12, h13]
        · simp [h01, h02, h03]
      exact hcard4 ▸ Finset.card_le_card hsub
  have hle : ∑ q : Q, 4 ≤ ∑ q : Q, (Finset.univ.filter (fun d : K.Dart => Quotient.mk (Equiv.Perm.SameCycle.setoid P) d = q)).card :=
    Finset.sum_le_sum (fun q _ => h4 q)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  have hD_fin : Fintype.card K.Dart = 18 := by rw [← Nat.card_eq_fintype_card]; exact hD
  have hQ_fin : Fintype.card Q = 5 := by rw [← Nat.card_eq_fintype_card]; exact hf5
  have hsum2 : ∑ q : Q, (Finset.univ.filter (fun d : K.Dart => Quotient.mk (Equiv.Perm.SameCycle.setoid P) d = q)).card =
      Fintype.card K.Dart := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun d : K.Dart => Quotient.mk (Equiv.Perm.SameCycle.setoid P) d)
      (s := Finset.univ) (t := Finset.univ)]
    · simp
    · intro x _; simp
  omega

-- Standard K_{3,3} on Fin 6
private def adjK33 (u v : Fin 6) : Bool :=
  (u.val < 3 && 3 ≤ v.val) || (v.val < 3 && 3 ≤ u.val)

private lemma adjK33_symm : ∀ u v : Fin 6, adjK33 u v = true → adjK33 v u = true := by decide
private lemma adjK33_loopless : ∀ u : Fin 6, adjK33 u u = true → False := by decide

private def K33 : SimpleGraph (Fin 6) where
  Adj u v := adjK33 u v = true
  symm := ⟨fun u v h => adjK33_symm u v h⟩
  loopless := ⟨fun u h => adjK33_loopless u h⟩

private def nextNbrK33 (u v : Fin 6) : Fin 6 :=
  if u.val < 3 then ⟨3 + (v.val - 3 + 1) % 3, by omega⟩
  else ⟨(v.val + 1) % 3, by omega⟩

private def prevNbrK33 (u v : Fin 6) : Fin 6 :=
  if u.val < 3 then ⟨3 + (v.val - 3 + 2) % 3, by omega⟩
  else ⟨(v.val + 2) % 3, by omega⟩

private lemma K33_adj_iff (u v : Fin 6) : K33.Adj u v ↔ adjK33 u v = true :=
  Iff.rfl

private lemma nextNbrK33_adj {u v : Fin 6} (h : K33.Adj u v) : K33.Adj u (nextNbrK33 u v) := by
  have hdec : ∀ u v : Fin 6, adjK33 u v = true → adjK33 u (nextNbrK33 u v) = true := by decide
  exact (K33_adj_iff _ _).mpr (hdec u v ((K33_adj_iff _ _).mp h))

private lemma prevNbrK33_adj {u v : Fin 6} (h : K33.Adj u v) : K33.Adj u (prevNbrK33 u v) := by
  have hdec : ∀ u v : Fin 6, adjK33 u v = true → adjK33 u (prevNbrK33 u v) = true := by decide
  exact (K33_adj_iff _ _).mpr (hdec u v ((K33_adj_iff _ _).mp h))

private lemma prev_nextNbrK33 {u v : Fin 6} (h : K33.Adj u v) : prevNbrK33 u (nextNbrK33 u v) = v := by
  have hdec : ∀ u v : Fin 6, adjK33 u v = true → prevNbrK33 u (nextNbrK33 u v) = v := by decide
  exact hdec u v ((K33_adj_iff _ _).mp h)

private lemma next_prevNbrK33 {u v : Fin 6} (h : K33.Adj u v) : nextNbrK33 u (prevNbrK33 u v) = v := by
  have hdec : ∀ u v : Fin 6, adjK33 u v = true → nextNbrK33 u (prevNbrK33 u v) = v := by decide
  exact hdec u v ((K33_adj_iff _ _).mp h)

private def sigmaK33 : Equiv.Perm K33.Dart where
  toFun d := ⟨(d.fst, nextNbrK33 d.fst d.snd), nextNbrK33_adj d.adj⟩
  invFun d := ⟨(d.fst, prevNbrK33 d.fst d.snd), prevNbrK33_adj d.adj⟩
  left_inv d := dart_ext rfl (prev_nextNbrK33 d.adj)
  right_inv d := dart_ext rfl (next_prevNbrK33 d.adj)

private def iterNextK33 : ℕ → Fin 6 → Fin 6 → Fin 6
  | 0, _, v => v
  | k + 1, u, v => nextNbrK33 u (iterNextK33 k u v)

private lemma sigmaK33_pow (k : ℕ) (d : K33.Dart) :
    ((sigmaK33 ^ k) d).fst = d.fst ∧ ((sigmaK33 ^ k) d).snd = iterNextK33 k d.fst d.snd := by
  induction k with
  | zero => simp [iterNextK33]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with ⟨hf, hs⟩
    refine ⟨hf, ?_⟩
    change nextNbrK33 ((sigmaK33 ^ k) d).fst ((sigmaK33 ^ k) d).snd = nextNbrK33 d.fst (iterNextK33 k d.fst d.snd)
    rw [hf, hs]

private lemma sigmaK33_rot : IsRotation K33 sigmaK33 := by
  intro d d'
  constructor
  · rintro ⟨n, rfl⟩
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have hinv : ∀ x : K33.Dart, (sigmaK33⁻¹ x).fst = x.fst := fun _ => rfl
      rw [hinv, ih]
  · intro h
    rcases d with ⟨⟨u, a⟩, ha⟩
    rcases d' with ⟨⟨u', b⟩, hb⟩
    dsimp only at h; subst h
    have hpow : ∀ u a b : Fin 6, adjK33 u a = true → adjK33 u b = true →
        ∃ k : Fin 3, iterNextK33 k.val u a = b := by
      decide
    obtain ⟨k, hk⟩ := hpow u a b ((K33_adj_iff _ _).mp ha) ((K33_adj_iff _ _).mp hb)
    refine ⟨(k.val : ℤ), ?_⟩
    rw [zpow_natCast]
    simp only [Dart.ext_iff, Prod.ext_iff]
    refine ⟨(sigmaK33_pow k.val ⟨(u, a), ha⟩).1, ?_⟩
    rw [(sigmaK33_pow k.val ⟨(u, a), ha⟩).2, hk]

private def faceIdK33 (u v : Fin 6) : Fin 3 :=
  if u.val < 3 then ⟨(v.val - u.val) % 3, Nat.mod_lt _ (by decide)⟩
  else ⟨(u.val + 1 - v.val) % 3, Nat.mod_lt _ (by decide)⟩

private def faceRepK33Pair (i : Fin 3) : Fin 6 × Fin 6 :=
  (0, ⟨3 + i.val, by omega⟩)

private lemma faceRepK33Pair_adj (i : Fin 3) : K33.Adj (faceRepK33Pair i).1 (faceRepK33Pair i).2 := by
  have hdec : ∀ i : Fin 3, adjK33 (faceRepK33Pair i).1 (faceRepK33Pair i).2 = true := by decide
  exact (K33_adj_iff _ _).mpr (hdec i)

private def faceRepK33 (i : Fin 3) : K33.Dart :=
  ⟨faceRepK33Pair i, faceRepK33Pair_adj i⟩

private def stepFaceK33 (p : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  (p.2, nextNbrK33 p.2 p.1)

private def iterFaceK33 : ℕ → Fin 6 × Fin 6 → Fin 6 × Fin 6
  | 0, p => p
  | k + 1, p => stepFaceK33 (iterFaceK33 k p)

private lemma facePermK33_pow (k : ℕ) (d : K33.Dart) :
    ((facePerm K33 sigmaK33 ^ k) d).fst = (iterFaceK33 k (d.fst, d.snd)).1 ∧
    ((facePerm K33 sigmaK33 ^ k) d).snd = (iterFaceK33 k (d.fst, d.snd)).2 := by
  induction k with
  | zero => simp [iterFaceK33]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with ⟨hf, hs⟩
    change (stepFaceK33 (((facePerm K33 sigmaK33 ^ k) d).fst, ((facePerm K33 sigmaK33 ^ k) d).snd)).1 =
      (stepFaceK33 (iterFaceK33 k (d.fst, d.snd))).1 ∧
      (stepFaceK33 (((facePerm K33 sigmaK33 ^ k) d).fst, ((facePerm K33 sigmaK33 ^ k) d).snd)).2 =
      (stepFaceK33 (iterFaceK33 k (d.fst, d.snd))).2
    rw [hf, hs]
    exact ⟨rfl, rfl⟩

private lemma faceIdK33_step (d : K33.Dart) :
    faceIdK33 (facePerm K33 sigmaK33 d).fst (facePerm K33 sigmaK33 d).snd = faceIdK33 d.fst d.snd := by
  have hdec : ∀ u v : Fin 6, adjK33 u v = true →
      faceIdK33 (stepFaceK33 (u, v)).1 (stepFaceK33 (u, v)).2 = faceIdK33 u v := by
    decide
  exact hdec d.fst d.snd ((K33_adj_iff _ _).mp d.adj)

private lemma faceIdK33_inv {d d' : K33.Dart} (h : (facePerm K33 sigmaK33).SameCycle d d') :
    faceIdK33 d.fst d.snd = faceIdK33 d'.fst d'.snd := by
  rcases h with ⟨n, rfl⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, faceIdK33_step, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hstep := faceIdK33_step ((facePerm K33 sigmaK33)⁻¹ ((facePerm K33 sigmaK33 ^ (-(k : ℤ))) d))
    change faceIdK33 ((facePerm K33 sigmaK33) ((facePerm K33 sigmaK33).symm ((facePerm K33 sigmaK33 ^ (-(k : ℤ))) d))).fst
      ((facePerm K33 sigmaK33) ((facePerm K33 sigmaK33).symm ((facePerm K33 sigmaK33 ^ (-(k : ℤ))) d))).snd = _ at hstep
    rw [(facePerm K33 sigmaK33).apply_symm_apply] at hstep
    rw [← hstep, ih]

private lemma faceRepK33_cycle (d : K33.Dart) :
    (facePerm K33 sigmaK33).SameCycle d (faceRepK33 (faceIdK33 d.fst d.snd)) := by
  have hdec : ∀ u v : Fin 6, adjK33 u v = true →
      ∃ k : Fin 6, iterFaceK33 k.val (u, v) = faceRepK33Pair (faceIdK33 u v) := by
    decide
  obtain ⟨k, hk⟩ := hdec d.fst d.snd ((K33_adj_iff _ _).mp d.adj)
  refine ⟨(k.val : ℤ), ?_⟩
  rw [zpow_natCast]
  have hp := facePermK33_pow k.val d
  ext
  · rw [hp.1, hk]; rfl
  · rw [hp.2, hk]; rfl

private lemma faceIdK33_rep (i : Fin 3) : faceIdK33 (faceRepK33 i).fst (faceRepK33 i).snd = i := by
  fin_cases i <;> decide

private lemma numFaces_K33 : numFaces K33 sigmaK33 = 3 := by
  have hiso : {v : Fin 6 | ∀ w : Fin 6, ¬ K33.Adj v w} = ∅ := by
    ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    refine ⟨if v.val < 3 then 3 else 0, ?_⟩
    rw [K33_adj_iff]
    fin_cases v <;> decide
  have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm K33 sigmaK33))) = 3 := by
    let phi : Quotient (Equiv.Perm.SameCycle.setoid (facePerm K33 sigmaK33)) → Fin 3 :=
      Quotient.lift (fun d : K33.Dart => faceIdK33 d.fst d.snd) (fun _ _ h => faceIdK33_inv h)
    rw [← Nat.card_fin 3]
    refine Nat.card_eq_of_bijective phi ?_
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | _ d₁ =>
        induction q₂ using Quotient.inductionOn with
        | _ d₂ =>
          apply Quotient.sound
          have h1 := faceRepK33_cycle d₁
          have h2 := faceRepK33_cycle d₂
          dsimp [phi] at hq; rw [hq] at h1
          exact h1.trans h2.symm
    · intro i
      exact ⟨Quotient.mk _ (faceRepK33 i), faceIdK33_rep i⟩
  simp [numFaces, hiso, hcard]

private lemma genus_K33_ge_one : 1 ≤ genus K33 := by
  apply genus_ge_one_of_bipartite_6_9 K33
  · exact Nat.card_fin 6
  · let f : Fin 3 × Fin 3 → Sym2 (Fin 6) := fun (a, b) => s(⟨a.val, by omega⟩, ⟨3 + b.val, by omega⟩)
    have hcard : (Set.univ : Set (Fin 3 × Fin 3)).ncard = 9 := by
      rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin]
    rw [← hcard]; symm
    refine Set.ncard_congr (fun x _ => f x) ?_ ?_ ?_
    · intro ⟨a, b⟩ _
      change K33.Adj _ _
      rw [K33_adj_iff]
      fin_cases a <;> fin_cases b <;> decide
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _ h
      simp only [f, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : a₁ = a₂ := Fin.ext (by simpa using congrArg Fin.val h1)
        have hb : b₁ = b₂ := Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
        subst ha; subst hb; rfl
      · exfalso; have h1v := congrArg Fin.val h1; dsimp at h1v; omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        change K33.Adj u v at he
        rw [K33_adj_iff] at he
        have hex : ∃ x : Fin 3 × Fin 3, f x = s(u, v) := by
          fin_cases u <;> fin_cases v <;> revert he <;> decide
        obtain ⟨x, hx⟩ := hex
        exact ⟨x, Set.mem_univ x, hx⟩
  · have hreach : ∀ u : Fin 6, K33.Reachable 0 u := by
      have hadj : ∀ a b : Fin 6, adjK33 a b = true → K33.Adj a b :=
        fun a b h => (K33_adj_iff a b).mpr h
      intro u; fin_cases u
      · exact Reachable.refl 0
      · exact (Adj.reachable (hadj 0 3 (by decide))).trans (Adj.reachable (hadj 3 1 (by decide)))
      · exact (Adj.reachable (hadj 0 3 (by decide))).trans (Adj.reachable (hadj 3 2 (by decide)))
      · exact Adj.reachable (hadj 0 3 (by decide))
      · exact Adj.reachable (hadj 0 4 (by decide))
      · exact Adj.reachable (hadj 0 5 (by decide))
    haveI : Subsingleton K33.ConnectedComponent := ⟨fun c₁ c₂ => by
      induction c₁ using ConnectedComponent.ind with
      | _ u => induction c₂ using ConnectedComponent.ind with
        | _ v => exact ConnectedComponent.sound ((hreach u).symm.trans (hreach v))⟩
    haveI : Nonempty K33.ConnectedComponent := ⟨K33.connectedComponentMk 0⟩
    exact Nat.card_unique
  · let g : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) → K33.Dart
      | Sum.inl (a, b) => ⟨(⟨a.val, by omega⟩, ⟨3 + b.val, by omega⟩),
          (K33_adj_iff _ _).mpr (by fin_cases a <;> fin_cases b <;> decide)⟩
      | Sum.inr (a, b) => ⟨(⟨3 + a.val, by omega⟩, ⟨b.val, by omega⟩),
          (K33_adj_iff _ _).mpr (by fin_cases a <;> fin_cases b <;> decide)⟩
    have hcard : Nat.card ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) = 18 := by
      rw [Nat.card_sum, Nat.card_prod, Nat.card_fin]
    rw [← hcard]
    symm
    refine Nat.card_eq_of_bijective g ⟨?_, ?_⟩
    · intro x₁ x₂ h
      rcases x₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ | ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ <;>
        rcases x₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ | ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
      · have h1 := congrArg (fun d : K33.Dart => d.fst.val) h
        have h2 := congrArg (fun d : K33.Dart => d.snd.val) h
        dsimp [g] at h1 h2
        simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
        exact ⟨h1, by omega⟩
      · exfalso
        have h1 := congrArg (fun d : K33.Dart => d.fst.val) h
        dsimp [g] at h1; omega
      · exfalso
        have h1 := congrArg (fun d : K33.Dart => d.fst.val) h
        dsimp [g] at h1; omega
      · have h1 := congrArg (fun d : K33.Dart => d.fst.val) h
        have h2 := congrArg (fun d : K33.Dart => d.snd.val) h
        dsimp [g] at h1 h2
        simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
        exact ⟨by omega, h2⟩
    · intro d
      rcases d with ⟨⟨u, v⟩, huv⟩
      rw [K33_adj_iff] at huv
      have huv_bounds : (u.val < 3 → 3 ≤ v.val) ∧ (¬ u.val < 3 → v.val < 3) := by
        have hdec : ∀ u v : Fin 6, adjK33 u v = true →
            (u.val < 3 → 3 ≤ v.val) ∧ (¬ u.val < 3 → v.val < 3) := by decide
        exact hdec u v huv
      by_cases hu : u.val < 3
      · have hv : 3 ≤ v.val := huv_bounds.1 hu
        refine ⟨Sum.inl (⟨u.val, hu⟩, ⟨v.val - 3, by omega⟩), ?_⟩
        ext <;> dsimp [g] <;> omega
      · have hv : v.val < 3 := huv_bounds.2 hu
        refine ⟨Sum.inr (⟨u.val - 3, by omega⟩, ⟨v.val, hv⟩), ?_⟩
        ext <;> dsimp [g] <;> omega
  · intro v; fin_cases v
    · exact ⟨3, 4, by decide, (K33_adj_iff _ _).mpr (by decide), (K33_adj_iff _ _).mpr (by decide)⟩
    · exact ⟨3, 4, by decide, (K33_adj_iff _ _).mpr (by decide), (K33_adj_iff _ _).mpr (by decide)⟩
    · exact ⟨3, 4, by decide, (K33_adj_iff _ _).mpr (by decide), (K33_adj_iff _ _).mpr (by decide)⟩
    · exact ⟨0, 1, by decide, (K33_adj_iff _ _).mpr (by decide), (K33_adj_iff _ _).mpr (by decide)⟩
    · exact ⟨0, 1, by decide, (K33_adj_iff _ _).mpr (by decide), (K33_adj_iff _ _).mpr (by decide)⟩
    · exact ⟨0, 1, by decide, (K33_adj_iff _ _).mpr (by decide), (K33_adj_iff _ _).mpr (by decide)⟩
  · intro a b c ⟨hab, hbc, hca⟩
    rw [K33_adj_iff] at hab hbc hca
    revert a b c hab hbc hca; decide
  · exact ⟨sigmaK33, sigmaK33_rot, numFaces_K33⟩

-- Transport genus across graph isomorphism
private def isoDart {V W : Type} {K₁ : SimpleGraph V} {K₂ : SimpleGraph W} (e : K₁ ≃g K₂) :
    K₁.Dart ≃ K₂.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
  left_inv d := by ext; exact e.symm_apply_apply _; exact e.symm_apply_apply _
  right_inv d := by ext; exact e.apply_symm_apply _; exact e.apply_symm_apply _

private lemma sameCycle_conj {α β : Type*} (f : α ≃ β) (p : Equiv.Perm α) (x y : α) :
    (f.permCongr p).SameCycle (f x) (f y) ↔ p.SameCycle x y := by
  have hpow : ∀ (m : ℤ) (z : α), ((f.permCongr p) ^ m) (f z) = f ((p ^ m) z) := by
    intro m z
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply]
      simp only [Equiv.symm_apply_apply]
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
      have hinv : ∀ w : α, (f.permCongr p)⁻¹ (f w) = f (p⁻¹ w) := by
        intro w
        apply (f.permCongr p).injective
        simp [Equiv.permCongr_apply]
      rw [hinv, ← Equiv.Perm.mul_apply, ← zpow_neg_one p, ← zpow_add]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, f.injective (by rw [← hpow]; exact hn)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, hpow n x⟩

private lemma numFaces_congr {V W : Type} [Finite V] [Finite W] {K₁ : SimpleGraph V}
    {K₂ : SimpleGraph W} (e : K₁ ≃g K₂) (σ : Equiv.Perm K₁.Dart) :
    numFaces K₂ ((isoDart e).permCongr σ) = numFaces K₁ σ := by
  have hface : facePerm K₂ ((isoDart e).permCongr σ) = (isoDart e).permCongr (facePerm K₁ σ) := by
    apply Equiv.Perm.ext
    intro d
    change ((isoDart e).permCongr σ) d.symm = (isoDart e) (σ ((isoDart e).symm d).symm)
    simp only [Equiv.permCongr_apply]
    rfl
  have hq : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm K₂ ((isoDart e).permCongr σ)))) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm K₁ σ))) := by
    rw [hface]
    symm
    refine Nat.card_congr ?_
    refine Equiv.ofBijective
      (Quotient.lift (fun d : K₁.Dart => Quotient.mk _ (isoDart e d))
        (fun a b h => Quotient.sound ((sameCycle_conj (isoDart e) (facePerm K₁ σ) a b).mpr h)))
      ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | _ a =>
        induction q₂ using Quotient.inductionOn with
        | _ b =>
          exact Quotient.sound ((sameCycle_conj (isoDart e) (facePerm K₁ σ) a b).mp (Quotient.exact hq))
    · intro q
      induction q using Quotient.inductionOn with
      | _ d =>
        refine ⟨Quotient.mk _ ((isoDart e).symm d), ?_⟩
        simp
  have hiso : {w : W | ∀ w' : W, ¬ K₂.Adj w w'}.ncard = {v : V | ∀ v' : V, ¬ K₁.Adj v v'}.ncard := by
    refine Set.ncard_congr (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw v' hadj
      have h' := e.map_adj_iff.mpr hadj
      rw [e.apply_symm_apply] at h'
      exact hw (e v') h'
    · intro w₁ w₂ _ _ h
      exact e.symm.injective h
    · intro v hv
      refine ⟨e v, fun w' hadj => ?_, e.symm_apply_apply v⟩
      have h' := e.symm.map_adj_iff.mpr hadj
      rw [e.symm_apply_apply] at h'
      exact hv (e.symm w') h'
  simp [numFaces, hq, hiso]

private lemma mem_genusSet_of_iso {V W : Type} [Finite V] [Finite W] {K₁ : SimpleGraph V}
    {K₂ : SimpleGraph W} (e : K₁ ≃g K₂) {g : ℕ}
    (hg : ∃ σ : Equiv.Perm K₁.Dart, IsRotation K₁ σ ∧
      (Nat.card V : ℤ) - (K₁.edgeSet.ncard : ℤ) + (numFaces K₁ σ : ℤ) =
        2 * (Nat.card K₁.ConnectedComponent : ℤ) - 2 * (g : ℤ)) :
    ∃ σ : Equiv.Perm K₂.Dart, IsRotation K₂ σ ∧
      (Nat.card W : ℤ) - (K₂.edgeSet.ncard : ℤ) + (numFaces K₂ σ : ℤ) =
        2 * (Nat.card K₂.ConnectedComponent : ℤ) - 2 * (g : ℤ) := by
  have hV : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have hE : K₁.edgeSet.ncard = K₂.edgeSet.ncard := by
    refine Set.ncard_congr (fun s _ => Sym2.map e s) ?_ ?_ ?_
    · intro s hs
      induction s using Sym2.ind with
      | _ u v => exact e.map_adj_iff.mpr hs
    · intro s₁ s₂ _ _ h
      exact (Sym2.map.injective e.injective) h
    · intro s hs
      induction s using Sym2.ind with
      | _ u v =>
        refine ⟨s(e.symm u, e.symm v), e.symm.map_adj_iff.mpr hs, ?_⟩
        simp
  have hC : Nat.card K₁.ConnectedComponent = Nat.card K₂.ConnectedComponent := by
    refine Nat.card_congr ?_
    refine Equiv.ofBijective
      (ConnectedComponent.lift (fun v => K₂.connectedComponentMk (e v))
        (fun _ _ h _ => ConnectedComponent.sound ⟨h.map e.toHom⟩))
      ⟨?_, ?_⟩
    · intro c₁ c₂ hc
      induction c₁ using ConnectedComponent.ind with
      | _ v₁ =>
        induction c₂ using ConnectedComponent.ind with
        | _ v₂ =>
          rcases ConnectedComponent.exact hc with ⟨w⟩
          exact ConnectedComponent.sound ⟨by simpa using w.map e.symm.toHom⟩
    · intro c
      induction c using ConnectedComponent.ind with
      | _ w => exact ⟨K₁.connectedComponentMk (e.symm w), by simp⟩
  rcases hg with ⟨σ, hrot, heuler⟩
  refine ⟨(isoDart e).permCongr σ, ?_, ?_⟩
  · intro d d'
    obtain ⟨a, rfl⟩ := (isoDart e).surjective d
    obtain ⟨b, rfl⟩ := (isoDart e).surjective d'
    rw [sameCycle_conj]
    change σ.SameCycle a b ↔ e a.fst = e b.fst
    rw [hrot a b]
    exact e.injective.eq_iff.symm
  · rw [numFaces_congr, ← hV, ← hE, ← hC]
    exact heuler

private lemma genus_congr {V W : Type} [Finite V] [Finite W] {K₁ : SimpleGraph V}
    {K₂ : SimpleGraph W} (e : K₁ ≃g K₂) : genus K₁ = genus K₂ := by
  unfold genus
  congr 1
  ext g
  exact ⟨mem_genusSet_of_iso e, mem_genusSet_of_iso e.symm⟩

private def isoH0 : myH0.coe ≃g K33 where
  toFun u := ⟨u.1.val, by have h : u.1.val ≤ 5 := u.2; omega⟩
  invFun x := ⟨⟨x.val, by omega⟩, by change x.val ≤ 5; omega⟩
  left_inv u := Subtype.ext (Fin.ext rfl)
  right_inv x := Fin.ext rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    change u.val ≤ 5 at hu
    change v.val ≤ 5 at hv
    change K33.Adj ⟨u.val, _⟩ ⟨v.val, _⟩ ↔ adj1 u v = true
    rw [K33_adj_iff]
    revert hu hv
    fin_cases u <;> fin_cases v <;> decide

private def isoH1 : myH1.coe ≃g K33 where
  toFun u :=
    if h : u.1.val ≤ 1 then ⟨u.1.val, by omega⟩
    else ⟨u.1.val - 4, by have hu : u.1.val ≤ 1 ∨ 6 ≤ u.1.val := u.2; omega⟩
  invFun x :=
    if h : x.val ≤ 1 then ⟨⟨x.val, by omega⟩, by change x.val ≤ 1 ∨ 6 ≤ x.val; exact Or.inl h⟩
    else ⟨⟨x.val + 4, by omega⟩, by change x.val + 4 ≤ 1 ∨ 6 ≤ x.val + 4; right; omega⟩
  left_inv u := by
    rcases u with ⟨u, hu⟩
    have hu' : u.val ≤ 1 ∨ 6 ≤ u.val := hu
    apply Subtype.ext; apply Fin.ext
    fin_cases u <;> simp_all [Fin.val_mk]
  right_inv x := by
    apply Fin.ext
    fin_cases x <;> simp [Fin.val_mk]
  map_rel_iff' {u v} := by
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    have hu' : u.val ≤ 1 ∨ 6 ≤ u.val := hu
    have hv' : v.val ≤ 1 ∨ 6 ≤ v.val := hv
    change K33.Adj _ _ ↔ adj2 u v = true
    rw [K33_adj_iff]
    have hdec : ∀ u v : Fin 10, (hu : u.val ≤ 1 ∨ 6 ≤ u.val) → (hv : v.val ≤ 1 ∨ 6 ≤ v.val) →
        (adjK33 (if h : u.val ≤ 1 then ⟨u.val, by omega⟩ else ⟨u.val - 4, by omega⟩)
          (if h : v.val ≤ 1 then ⟨v.val, by omega⟩ else ⟨v.val - 4, by omega⟩) = true ↔
          adj2 u v = true) := by
      decide
    exact hdec u v hu' hv'

end OMA.P_mo_159627

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro h
  have hle := h (Fin 10) OMA.P_mo_159627.myG 2 OMA.P_mo_159627.myH (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [OMA.P_mo_159627.myH]
    · exact absurd rfl hij
    · exact ⟨OMA.P_mo_159627.disjoint_myH, OMA.P_mo_159627.inter_verts_myH⟩
    · exact ⟨OMA.P_mo_159627.disjoint_myH.symm,
        by simpa [Set.inter_comm] using OMA.P_mo_159627.inter_verts_myH⟩
    · exact absurd rfl hij)
  have hg0 : 1 ≤ OMA.S_mo_159627.genus (OMA.P_mo_159627.myH 0).coe := by
    change 1 ≤ OMA.S_mo_159627.genus OMA.P_mo_159627.myH0.coe
    rw [OMA.P_mo_159627.genus_congr OMA.P_mo_159627.isoH0]
    exact OMA.P_mo_159627.genus_K33_ge_one
  have hg1 : 1 ≤ OMA.S_mo_159627.genus (OMA.P_mo_159627.myH 1).coe := by
    change 1 ≤ OMA.S_mo_159627.genus OMA.P_mo_159627.myH1.coe
    rw [OMA.P_mo_159627.genus_congr OMA.P_mo_159627.isoH1]
    exact OMA.P_mo_159627.genus_K33_ge_one
  have hsum : (2 : ℕ) ≤ ∑ i : Fin 2, OMA.S_mo_159627.genus (OMA.P_mo_159627.myH i).coe := by
    rw [Fin.sum_univ_two]
    omega
  have hgG := OMA.P_mo_159627.genus_myG_le_one
  omega
