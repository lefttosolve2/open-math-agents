import OMAStatements.S_mo_503772

/-!
# MathOverflow 503772: Relation of two notions of n-ineffable cardinal (Proof)

Source: https://mathoverflow.net/questions/503772
Title: Relation of two notions of n-ineffable cardinal
-/

namespace OMA.P_mo_503772

open OMA.S_mo_503772

/-! ### Helper tuple operations -/

private def snocTuple {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (t : IncTuple O k) (alpha : kappa) (ht : TupleBelow alpha t) : IncTuple O (k + 1) where
  val := fun i =>
    if h : i.val < k then t.val ⟨i.val, h⟩ else alpha
  strictMono := by
    intro i j hij
    cases Nat.decLt j.val k with
    | isTrue hj =>
      have hi : i.val < k := Nat.lt_trans hij hj
      simp only [hi, hj, dite_true]
      exact t.strictMono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    | isFalse hj =>
      have hi : i.val < k := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
      simp only [hi, hj, dite_true, dite_false]
      exact ht ⟨i.val, hi⟩

private def initTuple {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (u : IncTuple O (k + 1)) : IncTuple O k where
  val := fun i => u.val ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  strictMono := fun i j hij =>
    u.strictMono ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij

private def lastCoord {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (u : IncTuple O (k + 1)) : kappa :=
  u.val ⟨k, Nat.lt_succ_self k⟩

private theorem init_below_last {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (u : IncTuple O (k + 1)) : TupleBelow (lastCoord u) (initTuple u) :=
  fun i => u.strictMono ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨k, Nat.lt_succ_self k⟩ i.isLt

private theorem init_in {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    {D : kappa -> Prop} {u : IncTuple O (k + 1)} (hu : TupleIn D u) :
    TupleIn D (initTuple u) :=
  fun i => hu ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private theorem last_in {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    {D : kappa -> Prop} {u : IncTuple O (k + 1)} (hu : TupleIn D u) :
    D (lastCoord u) :=
  hu ⟨k, Nat.lt_succ_self k⟩

private theorem snoc_init_last {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (u : IncTuple O (k + 1)) :
    snocTuple (initTuple u) (lastCoord u) (init_below_last u) = u := by
  cases u with
  | mk val strictMono =>
    dsimp [snocTuple, initTuple, lastCoord]
    congr 1
    funext i
    cases Nat.decLt i.val k with
    | isTrue hi =>
      simp [hi]
    | isFalse hi =>
      simp [hi]
      have heq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)
      cases i with
      | mk iv hlt =>
        dsimp at heq
        subst heq
        rfl

private theorem hom_implies_dependsOnLeast {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    {c : IncTuple O (k + 1) -> Bool} {D : kappa -> Prop} {i : Bool}
    (h : IsHomogeneous c D i) : DependsOnLeast c D :=
  ⟨fun _ => i, fun t ht => h t ht⟩

private theorem hasHom_implies_hasMin {kappa : Type} {O : StrictLinOrder kappa}
    {I : (kappa -> Prop) -> Prop} {n : Nat} {A : kappa -> Prop}
    (h : HasHomProp O I n A) : HasMinCoordProp O I n A := by
  intro c
  rcases h c with ⟨D, i, hsub, hpos, hhom⟩
  exact ⟨D, hsub, hpos, hom_implies_dependsOnLeast hhom⟩

/-! ### Classical extraction from IdealPos -/

private theorem exists_of_not_forall {alpha : Type} {P : alpha -> Prop}
    (h : ¬ ∀ x, P x) : ∃ x, ¬ P x :=
  Classical.byContradiction fun hne =>
    h fun x => Classical.byContradiction fun hnpx => hne ⟨x, hnpx⟩

/-! ### Core induction for iterMinIdeal and iterHomIdeal -/

private theorem iterMin_implies_hasMin {kappa : Type} (O : StrictLinOrder kappa)
    (I : (kappa -> Prop) -> Prop) :
    ∀ (m : Nat) (A : kappa -> Prop),
      IdealPos (iterMinIdeal O I (m + 1)) A -> HasMinCoordProp O I (m + 1) A
  | 0, A, hpos => by
    intro c
    have hnot : ¬ ∀ B : kappa -> Prop, Sub B A -> DependsOnLeast c B -> I B :=
      fun hall => hpos ⟨c, hall⟩
    rcases exists_of_not_forall hnot with ⟨D, hD⟩
    have hD1 : Sub D A ∧ DependsOnLeast c D ∧ ¬ I D := by
      refine Classical.byContradiction fun hneg => hD fun hsub hdep => ?_
      exact Classical.byContradiction fun hni => hneg ⟨hsub, hdep, hni⟩
    exact ⟨D, hD1.1, hD1.2.2, hD1.2.1⟩
  | m + 1, A, hpos => by
    intro c
    let L : LocalList O (m + 2) := fun alpha t ht => c (snocTuple t alpha ht)
    have hnot : ¬ ∀ b : IncTuple O (m + 2) -> Bool,
        iterMinIdeal O I (m + 1) (coherenceSet A L b) :=
      fun hall => hpos ⟨L, hall⟩
    rcases exists_of_not_forall hnot with ⟨b, hbpos⟩
    have ih := iterMin_implies_hasMin O I m (coherenceSet A L b) hbpos
    rcases ih b with ⟨D, hDsub, hDpos, ⟨g, hg⟩⟩
    refine ⟨D, fun x hx => (hDsub x hx).1, hDpos, ⟨g, ?_⟩⟩
    intro u hu
    have hinitIn : TupleIn D (initTuple u) := init_in hu
    have hlastC : coherenceSet A L b (lastCoord u) := hDsub (lastCoord u) (last_in hu)
    have hcoh : b (initTuple u) = L (lastCoord u) (initTuple u) (init_below_last u) :=
      hlastC.2 (initTuple u) (init_below_last u)
    have hcu : c u = L (lastCoord u) (initTuple u) (init_below_last u) := by
      dsimp [L]
      rw [snoc_init_last u]
    have hbg : b (initTuple u) = g ((initTuple u).val ⟨0, Nat.zero_lt_succ (m + 1)⟩) :=
      hg (initTuple u) hinitIn
    rw [hcu, ← hcoh, hbg]
    rfl

private theorem iterHom_implies_hasHom {kappa : Type} (O : StrictLinOrder kappa)
    (I : (kappa -> Prop) -> Prop) :
    ∀ (m : Nat) (A : kappa -> Prop),
      IdealPos (iterHomIdeal O I (m + 1)) A -> HasHomProp O I (m + 1) A
  | 0, A, hpos => by
    intro c
    have hnot : ¬ ∀ B : kappa -> Prop, ∀ i : Bool, Sub B A -> IsHomogeneous c B i -> I B :=
      fun hall => hpos ⟨c, hall⟩
    rcases exists_of_not_forall hnot with ⟨D, hD⟩
    rcases exists_of_not_forall hD with ⟨i, hi⟩
    have hDi : Sub D A ∧ IsHomogeneous c D i ∧ ¬ I D := by
      refine Classical.byContradiction fun hneg => hi fun hsub hhom => ?_
      exact Classical.byContradiction fun hni => hneg ⟨hsub, hhom, hni⟩
    exact ⟨D, i, hDi.1, hDi.2.2, hDi.2.1⟩
  | m + 1, A, hpos => by
    intro c
    let L : LocalList O (m + 2) := fun alpha t ht => c (snocTuple t alpha ht)
    have hnot : ¬ ∀ b : IncTuple O (m + 2) -> Bool,
        iterHomIdeal O I (m + 1) (coherenceSet A L b) :=
      fun hall => hpos ⟨L, hall⟩
    rcases exists_of_not_forall hnot with ⟨b, hbpos⟩
    have ih := iterHom_implies_hasHom O I m (coherenceSet A L b) hbpos
    rcases ih b with ⟨D, i, hDsub, hDpos, hhom⟩
    refine ⟨D, i, fun x hx => (hDsub x hx).1, hDpos, ?_⟩
    intro u hu
    have hinitIn : TupleIn D (initTuple u) := init_in hu
    have hlastC : coherenceSet A L b (lastCoord u) := hDsub (lastCoord u) (last_in hu)
    have hcoh : b (initTuple u) = L (lastCoord u) (initTuple u) (init_below_last u) :=
      hlastC.2 (initTuple u) (init_below_last u)
    have hcu : c u = L (lastCoord u) (initTuple u) (init_below_last u) := by
      dsimp [L]
      rw [snoc_init_last u]
    rw [hcu, ← hcoh, hhom (initTuple u) hinitIn]

/-! ### Concrete witnesses on (Nat, natOrder) -/

private def tuple012 : IncTuple natOrder 3 where
  val := fun i => i.val
  strictMono := fun _ _ hij => hij

private def tuple123 : IncTuple natOrder 3 where
  val := fun i => i.val + 1
  strictMono := fun _ _ hij => Nat.succ_lt_succ hij

private def pair01 : IncTuple natOrder 2 where
  val := fun i => i.val
  strictMono := fun _ _ hij => hij

private def pair02 : IncTuple natOrder 2 where
  val := fun i => if i.val = 0 then 0 else 2
  strictMono := by
    intro i j hij
    cases i with
    | mk iv hilt =>
      cases j with
      | mk jv hjlt =>
        dsimp at hij ⊢
        have hi0 : iv = 0 := by omega
        have hj1 : jv = 1 := by omega
        subst hi0; subst hj1
        show (if 0 = 0 then 0 else 2) < (if 1 = 0 then 0 else 2)
        simp

private theorem evenSet_bounded_pos : IdealPos boundedIdeal.mem evenSet := by
  intro ⟨N, hN⟩
  have hev : evenSet (2 * (N + 1)) := by
    dsimp [evenSet]
    omega
  have hle : 2 * (N + 1) ≤ N := hN (2 * (N + 1)) hev
  omega

private theorem parityColor3_not_hom_univ :
    ∀ i : Bool, ¬ IsHomogeneous parityColor3 (fun _ => True) i := by
  intro i hhom
  have h0 : parityColor3 tuple012 = i := hhom tuple012 (fun _ => trivial)
  have h1 : parityColor3 tuple123 = i := hhom tuple123 (fun _ => trivial)
  have hv0 : parityColor3 tuple012 = true := by decide
  have hv1 : parityColor3 tuple123 = false := by decide
  rw [hv0] at h0
  rw [hv1] at h1
  rw [← h0] at h1
  cases h1

private theorem parityColor3_hom_even :
    IsHomogeneous parityColor3 evenSet true := by
  intro t ht
  exact decide_eq_true (ht ⟨0, by decide⟩)

private theorem secondParityColor2_not_dependsOnLeast_univ :
    ¬ DependsOnLeast secondParityColor2 (fun _ => True) := by
  intro ⟨g, hg⟩
  have h01 : secondParityColor2 pair01 = g (pair01.val ⟨0, by decide⟩) :=
    hg pair01 (fun _ => trivial)
  have h02 : secondParityColor2 pair02 = g (pair02.val ⟨0, by decide⟩) :=
    hg pair02 (fun _ => trivial)
  have hv01 : secondParityColor2 pair01 = false := by decide
  have hv02 : secondParityColor2 pair02 = true := by decide
  have hmin : pair01.val ⟨0, by decide⟩ = pair02.val ⟨0, by decide⟩ := by decide
  rw [hv01] at h01
  rw [hv02, ← hmin] at h02
  rw [← h01] at h02
  cases h02

private theorem secondParityColor2_hom_even :
    IsHomogeneous secondParityColor2 evenSet true := by
  intro t ht
  exact decide_eq_true (ht ⟨1, by decide⟩)

theorem main_proof :
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa) (A : kappa -> Prop),
      I.mem A ->
        colMinIdeal O I.mem A ∧
        (∀ k : Nat, homIdeal O k I.mem A) ∧
        (∀ k : Nat, listIdeal O k I.mem A)) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I J : (kappa -> Prop) -> Prop),
      (∀ X, I X -> J X) ->
        (∀ A, colMinIdeal O I A -> colMinIdeal O J A) ∧
        (∀ k A, homIdeal O k I A -> homIdeal O k J A) ∧
        (∀ k A, listIdeal O k I A -> listIdeal O k J A)) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa) (A B : kappa -> Prop),
      Sub B A ->
        (colMinIdeal O I.mem A -> colMinIdeal O I.mem B) ∧
        (∀ k, homIdeal O k I.mem A -> homIdeal O k I.mem B) ∧
        (∀ k, listIdeal O k I.mem A -> listIdeal O k I.mem B)) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa),
      IdealPos (listIdeal O 2 (homIdeal O 2 I.mem)) (fun _ => True) ->
        HasHomProp O I.mem 2 (fun _ => True) ∧ HasMinCoordProp O I.mem 2 (fun _ => True)) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa)
        (n : Nat) (A : kappa -> Prop),
      n ≥ 1 -> IdealPos (iterMinIdeal O I.mem n) A -> HasMinCoordProp O I.mem n A) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa)
        (n : Nat) (A : kappa -> Prop),
      n ≥ 1 -> IdealPos (iterHomIdeal O I.mem n) A ->
        HasHomProp O I.mem n A ∧ HasMinCoordProp O I.mem n A) ∧
    (IdealPos boundedIdeal.mem evenSet ∧
      (∀ i : Bool, ¬ IsHomogeneous parityColor3 (fun _ => True) i) ∧
      IsHomogeneous parityColor3 evenSet true ∧
      ¬ DependsOnLeast secondParityColor2 (fun _ => True) ∧
      IsHomogeneous secondParityColor2 evenSet true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kappa O I A hA
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun _ => true, fun B hsub _ => I.downward A B hsub hA⟩
    · intro k
      exact ⟨fun _ => true, fun B _ hsub _ => I.downward A B hsub hA⟩
    · intro k
      exact ⟨fun _ _ _ => true, fun b => I.downward A (coherenceSet A (fun _ _ _ => true) b) (fun x hx => hx.1) hA⟩
  · intro kappa O I J hIJ
    refine ⟨?_, ?_, ?_⟩
    · intro A ⟨f, hf⟩
      exact ⟨f, fun B hsub hdep => hIJ B (hf B hsub hdep)⟩
    · intro k A ⟨f, hf⟩
      exact ⟨f, fun B i hsub hhom => hIJ B (hf B i hsub hhom)⟩
    · intro k A ⟨L, hL⟩
      exact ⟨L, fun b => hIJ _ (hL b)⟩
  · intro kappa O I A B hBA
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨f, hf⟩
      exact ⟨f, fun C hCB hdep => hf C (fun x hx => hBA x (hCB x hx)) hdep⟩
    · intro k ⟨f, hf⟩
      exact ⟨f, fun C i hCB hhom => hf C i (fun x hx => hBA x (hCB x hx)) hhom⟩
    · intro k ⟨L, hL⟩
      exact ⟨L, fun b => I.downward (coherenceSet A L b) (coherenceSet B L b)
        (fun x hx => ⟨hBA x hx.1, hx.2⟩) (hL b)⟩
  · intro kappa O I hpos
    have hhom : HasHomProp O I.mem 2 (fun _ => True) :=
      iterHom_implies_hasHom O I.mem 1 (fun _ => True) hpos
    exact ⟨hhom, hasHom_implies_hasMin hhom⟩
  · intro kappa O I n A hn hpos
    cases n with
    | zero => omega
    | succ m => exact iterMin_implies_hasMin O I.mem m A hpos
  · intro kappa O I n A hn hpos
    cases n with
    | zero => omega
    | succ m =>
      have hhom := iterHom_implies_hasHom O I.mem m A hpos
      exact ⟨hhom, hasHom_implies_hasMin hhom⟩
  · exact ⟨evenSet_bounded_pos, parityColor3_not_hom_univ, parityColor3_hom_even,
      secondParityColor2_not_dependsOnLeast_univ, secondParityColor2_hom_even⟩

end OMA.P_mo_503772

theorem OMA.solution : type_of% @OMA.S_mo_503772.main :=
  OMA.P_mo_503772.main_proof
