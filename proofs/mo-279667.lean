import OMAStatements.S_mo_279667

open OMA.S_mo_279667

private theorem blockSwap_zero : blockSwap 0 = permId 0 :=
  Equiv.ext fun i => Fin.elim0 i

private theorem blockSwap_ne_id {n : Nat} (hn : 0 < n) : blockSwap n ≠ permId (n + n) := by
  intro h
  have h0 := congrArg (fun σ : Perm (n + n) => (σ ⟨0, by omega⟩).val) h
  dsimp only [blockSwap, permId, Equiv.coe_fn_mk, Equiv.refl_apply] at h0
  simp only [hn, dite_true] at h0
  omega

private theorem permMul_inv_right {n : Nat} (σ : Perm n) :
    permMul σ (permInv σ) = permId n :=
  Equiv.ext fun i => σ.apply_symm_apply i

private theorem biAct_blockSwap_self (P : PropStruct) {m n : Nat} (x : P.Hom m n) :
    biAct P (blockSwap m) (blockSwap n) (P.horiz x x) = P.horiz x x := by
  dsimp only [biAct]
  rw [P.actL_actR, P.braid_self x, ← P.actR_mul, permMul_inv_right, P.actR_id]

private def swap12Fun (i : Fin 3) : Fin 3 :=
  match i.val with
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | _ => i

private def swap12 : Perm 3 where
  toFun := swap12Fun
  invFun := swap12Fun
  left_inv := fun i => by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  right_inv := fun i => by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega

theorem OMA.solution : type_of% @OMA.S_mo_279667.main := by
  refine ⟨?p1a, ?p1b, ?p2a, ?p2b, ?p3a, ?p3b, ?p3c, ?p3d⟩
  · -- (1a) Universal Observation 3 obstruction on (n, 0)
    intro P n hn ⟨x⟩ hfree
    have hfix : P.actL (blockSwap n) (P.horiz x x) = P.horiz x x := by
      rw [P.braid_self x, blockSwap_zero, P.actR_id]
    exact blockSwap_ne_id hn (hfree (P.horiz x x) (blockSwap n) hfix)
  · -- (1b) Universal Observation 3 obstruction on (0, n)
    intro P n hn ⟨y⟩ hfree
    have hfix : P.actR (P.horiz y y) (blockSwap n) = P.horiz y y := by
      rw [← P.braid_self y, blockSwap_zero, P.actL_id]
    exact blockSwap_ne_id hn (hfree (P.horiz y y) (blockSwap n) hfix)
  · -- (2a) Universal diagonal obstruction to bi-Σ-freeness on (m+m, n+n)
    intro P m n hm _hn ⟨x⟩ hfree
    have hfix := biAct_blockSwap_self P x
    exact blockSwap_ne_id hm (hfree (P.horiz x x) (blockSwap m) (blockSwap n) hfix).1
  · -- (2b) Refutation of BiSigmaFreeMod whenever some x ⊗ x avoids the ideal I
    intro P I m n hm hn ⟨x, hx⟩ hfree
    have hfix := biAct_blockSwap_self P x
    have hEq := hfree (by omega) (by omega) (P.horiz x x) hx (blockSwap m) (blockSwap n) hfix
    exact blockSwap_ne_id hm hEq.1
  · -- (3a) DiscardProp has Hom 0 0 ≃ Unit, inhabited (n, 0) for all n, and zero-arity ideal
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨{ toFun := fun _ => ()
                invFun := fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
                left_inv := fun f => Subtype.ext (funext fun i => Fin.elim0 i)
                right_inv := fun _ => rfl }⟩
    · intro n
      exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩
    · constructor
      · intro n hn _f
        exact ⟨⟨0, hn⟩, fun x => Fin.elim0 x⟩
      · intro n hn g
        exact Fin.elim0 (g.val ⟨0, hn⟩)
  · -- (3b) Positive witness: DiscardProp is one-sided Σ-free modulo DiscardZeroIdeal
    intro m n _hm _hn f hnot
    constructor
    · intro σ hact
      apply Equiv.ext
      intro y
      refine Decidable.byContradiction fun hne => hnot ⟨y, fun x hx => hne ?_⟩
      have hfx : σ (f.val x) = f.val x := congrArg (fun g : DiscardHom m n => g.val x) hact
      rw [← hx]
      exact hfx
    · intro τ hact
      apply Equiv.ext
      intro i
      have hfi : f.val (τ i) = f.val i := congrArg (fun g : DiscardHom m n => g.val i) hact
      exact f.property (τ i) i hfi
  · -- (3c) Negative witness 1: without modding out DiscardZeroIdeal, left Σ_3-freeness fails at (3, 1)
    intro hfree
    let f : DiscardHom 3 1 := ⟨fun _ => ⟨0, by omega⟩, fun i j _ => Fin.ext (by omega)⟩
    have hfix : DiscardProp.actL swap12 f = f := by
      apply Subtype.ext
      funext i
      rfl
    have heq : swap12 = permId 3 := hfree f swap12 hfix
    have h1 := congrArg (fun σ : Perm 3 => (σ ⟨1, by omega⟩).val) heq
    exact (by decide : (2 : Nat) ≠ 1) h1
  · -- (3d) Negative witness 2: even modulo DiscardZeroIdeal, bi-Σ-freeness fails
    intro hfree
    let x := DiscardProp.idP 1
    have hnot : ¬ DiscardZeroIdeal.mem (DiscardProp.horiz x x) := by
      rintro ⟨y, hy⟩
      refine hy y ?_
      apply Fin.ext
      dsimp only [DiscardProp, discardHoriz, x]
      rcases y with ⟨v, hv⟩
      dsimp only
      split <;> dsimp only <;> omega
    have hfix := biAct_blockSwap_self DiscardProp x
    have hEq := hfree (by omega) (by omega) (DiscardProp.horiz x x) hnot
      (blockSwap 1) (blockSwap 1) hfix
    exact blockSwap_ne_id (by omega) hEq.1
