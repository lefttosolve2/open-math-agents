import OMAStatements.S_mo_284899

namespace OMA.P_mo_284899

open OMA.S_mo_284899

/-! ## Section 1: Stratification Obstruction -/

private lemma stratification_obstruction (n₁ n₂ : Nat) (hne : n₁ ≠ n₂) :
    ¬ ∃ t_y t_x : Int, IterMemStratified t_y t_x n₁ ∧ IterMemStratified t_y t_x n₂ := by
  rintro ⟨t_y, t_x, h1, h2⟩
  dsimp only [IterMemStratified] at h1 h2
  have h3 : t_x + (n₁ : Int) = t_x + (n₂ : Int) := h1.symm.trans h2
  have h4 : (n₁ : Int) = (n₂ : Int) := Int.add_left_cancel h3
  exact hne (Int.ofNat.inj h4)

/-! ## Section 2: Decreasing Chain & Greatest Fixed Point of Pure Sets -/

private lemma iterP_isSet (M : NFUModel) (x : M.U) (hx : M.isSet x) :
    ∀ n : Nat, M.isSet (iterP M n x)
  | 0 => hx
  | n + 1 => M.pow_isSet _ (iterP_isSet M x hx n)

private lemma pow_mono (M : NFUModel) (x y : M.U) (hx : M.isSet x) (hy : M.isSet y)
    (hxy : Subset M x y) : Subset M (M.pow x) (M.pow y) := by
  intro u hu
  rw [M.pow_mem x hx u] at hu
  rw [M.pow_mem y hy u]
  exact ⟨hu.1, fun z hz => hxy z (hu.2 z hz)⟩

private lemma iterP_decreasing (M : NFUModel) (x : M.U) (hx : M.isSet x)
    (hsub : Subset M (M.pow x) x) :
    ∀ n : Nat, Subset M (iterP M (n + 1) x) (iterP M n x)
  | 0 => hsub
  | n + 1 =>
      pow_mono M (iterP M (n + 1) x) (iterP M n x)
        (iterP_isSet M x hx (n + 1)) (iterP_isSet M x hx n)
        (iterP_decreasing M x hx hsub n)

private lemma iterP_V_decreasing (M : NFUModel) (n : Nat) :
    Subset M (iterP M (n + 1) M.V) (iterP M n M.V) :=
  iterP_decreasing M M.V M.V_isSet (fun z _ => M.V_mem z) n

private lemma isPure_iff (M : NFUModel) (y : M.U) :
    IsPure M y ↔ M.isSet y ∧ ∀ z : M.U, M.mem z y → IsPure M z := by
  constructor
  · intro hp
    have h1 := hp 1
    rw [iterP, iterP, M.pow_mem M.V M.V_isSet y] at h1
    refine ⟨h1.1, fun z hz n => ?_⟩
    have hn := hp (n + 1)
    rw [iterP, M.pow_mem (iterP M n M.V) (iterP_isSet M M.V M.V_isSet n) y] at hn
    exact hn.2 z hz
  · rintro ⟨hy, hmem⟩ n
    cases n with
    | zero => exact M.V_mem y
    | succ n =>
        rw [iterP, M.pow_mem (iterP M n M.V) (iterP_isSet M M.V M.V_isSet n) y]
        exact ⟨hy, fun z hz => hmem z hz n⟩

private lemma isPure_coind (M : NFUModel) (Q : M.U → Prop)
    (hQ : ∀ y, Q y → M.isSet y ∧ ∀ z, M.mem z y → Q z) :
    ∀ y, Q y → IsPure M y := by
  intro y hy n
  induction n generalizing y with
  | zero => exact M.V_mem y
  | succ n ih =>
      rw [iterP, M.pow_mem (iterP M n M.V) (iterP_isSet M M.V M.V_isSet n) y]
      have hQy := hQ y hy
      exact ⟨hQy.1, fun z hz => ih z (hQy.2 z hz)⟩

/-! ## Section 3: Pure Extensional Subuniverse & Cantor Obstruction -/

private lemma pure_subuniverse (M : NFUModel) (W : M.U)
    (hWset : M.isSet W) (hWmem : ∀ y : M.U, M.mem y W ↔ IsPure M y) :
    M.mem W W ∧ M.pow W = W ∧
    ∃ (P : PureExtModel) (e : P.U ≃ { y : M.U // M.mem y W }),
      (∀ a b : P.U, P.mem a b ↔ M.mem (e a).val (e b).val) ∧
      (e P.V).val = W ∧
      (∀ a : P.U, (e (P.pow a)).val = M.pow (e a).val) := by
  have hWpure : IsPure M W := by
    rw [isPure_iff]
    exact ⟨hWset, fun z hz => (hWmem z).mp hz⟩
  have hWW : M.mem W W := (hWmem W).mpr hWpure
  have hpowW : M.pow W = W := by
    apply M.ext (M.pow W) W (M.pow_isSet W hWset) hWset
    intro y
    rw [M.pow_mem W hWset y, hWmem y, isPure_iff]
    constructor
    · rintro ⟨hy, hsub⟩
      exact ⟨hy, fun z hz => (hWmem z).mp (hsub z hz)⟩
    · rintro ⟨hy, hp⟩
      exact ⟨hy, fun z hz => (hWmem z).mpr (hp z hz)⟩
  have hpowClosed : ∀ x : M.U, M.mem x W → M.mem (M.pow x) W := by
    intro x hx
    have hxPure : IsPure M x := (hWmem x).mp hx
    have hxSet : M.isSet x := ((isPure_iff M x).mp hxPure).1
    rw [hWmem (M.pow x), isPure_iff]
    refine ⟨M.pow_isSet x hxSet, fun z hz => ?_⟩
    rw [M.pow_mem x hxSet z] at hz
    rw [isPure_iff]
    exact ⟨hz.1, fun u hu => ((isPure_iff M x).mp hxPure).2 u (hz.2 u hu)⟩
  let P : PureExtModel :=
    { U := { y : M.U // M.mem y W }
      mem := fun a b => M.mem a.val b.val
      ext := fun a b hab => by
        apply Subtype.ext
        have haPure : IsPure M a.val := (hWmem a.val).mp a.property
        have hbPure : IsPure M b.val := (hWmem b.val).mp b.property
        have haSet : M.isSet a.val := ((isPure_iff M a.val).mp haPure).1
        have hbSet : M.isSet b.val := ((isPure_iff M b.val).mp hbPure).1
        apply M.ext a.val b.val haSet hbSet
        intro z
        constructor
        · intro hz
          have hzW : M.mem z W := (hWmem z).mpr (((isPure_iff M a.val).mp haPure).2 z hz)
          exact (hab ⟨z, hzW⟩).mp hz
        · intro hz
          have hzW : M.mem z W := (hWmem z).mpr (((isPure_iff M b.val).mp hbPure).2 z hz)
          exact (hab ⟨z, hzW⟩).mpr hz
      V := ⟨W, hWW⟩
      V_mem := fun z => z.property
      pow := fun a => ⟨M.pow a.val, hpowClosed a.val a.property⟩
      pow_mem := fun a b => by
        have haPure : IsPure M a.val := (hWmem a.val).mp a.property
        have hbPure : IsPure M b.val := (hWmem b.val).mp b.property
        have haSet : M.isSet a.val := ((isPure_iff M a.val).mp haPure).1
        have hbSet : M.isSet b.val := ((isPure_iff M b.val).mp hbPure).1
        change M.mem b.val (M.pow a.val) ↔ ∀ z : { y : M.U // M.mem y W }, M.mem z.val b.val → M.mem z.val a.val
        rw [M.pow_mem a.val haSet b.val]
        constructor
        · intro ⟨_, hsub⟩ z hz
          exact hsub z.val hz
        · intro hsub
          refine ⟨hbSet, fun z hz => ?_⟩
          have hzW : M.mem z W := (hWmem z).mpr (((isPure_iff M b.val).mp hbPure).2 z hz)
          exact hsub ⟨z, hzW⟩ hz }
  exact ⟨hWW, hpowW, P, Equiv.refl _, fun _ _ => Iff.rfl, rfl, fun _ => rfl⟩

private lemma cantor_fin_obstruction (n : Nat) (f : Fin n → (Fin n → Bool)) :
    ∃ S : Fin n → Bool, ∀ x : Fin n, f x ≠ S := by
  refine ⟨fun i => !(f i i), fun x hx => ?_⟩
  have hxx : f x x = !(f x x) := congrFun hx x
  cases h : f x x <;> rw [h] at hxx <;> exact Bool.noConfusion hxx

/-! ## Section 4: Positive Witness (`pureInterModel`) -/

private lemma pureInter_iterP_level (k : Nat) :
    ∀ n : Nat, iterP pureInterModel n (PureChainU.level k) = PureChainU.level (k + n)
  | 0 => rfl
  | n + 1 => by
      change pureChainPow (iterP pureInterModel n (PureChainU.level k)) = PureChainU.level (k + (n + 1))
      rw [pureInter_iterP_level k n]
      rfl

private lemma pureInter_iterP_top :
    ∀ n : Nat, iterP pureInterModel n PureChainU.pureTop = PureChainU.pureTop
  | 0 => rfl
  | n + 1 => by
      change pureChainPow (iterP pureInterModel n PureChainU.pureTop) = PureChainU.pureTop
      rw [pureInter_iterP_top n]
      rfl

private lemma pureInter_strict_chain (n : Nat) :
    StrictSubset pureInterModel
      (iterP pureInterModel (n + 1) pureInterModel.V)
      (iterP pureInterModel n pureInterModel.V) := by
  refine ⟨iterP_V_decreasing pureInterModel n, ?_⟩
  have hV : pureInterModel.V = PureChainU.level 0 := rfl
  rw [hV, pureInter_iterP_level 0 (n + 1), pureInter_iterP_level 0 n]
  cases n with
  | zero =>
      refine ⟨PureChainU.urelem, rfl, fun h => ?_⟩
      exact Nat.succ_ne_zero 0 h
  | succ n =>
      refine ⟨PureChainU.level n, Nat.le_of_eq (Nat.zero_add (n + 1)), fun h => ?_⟩
      change 0 + (n + 1 + 1) ≤ n + 1 at h
      rw [Nat.zero_add] at h
      exact Nat.not_succ_le_self (n + 1) h

private lemma pureInter_hasAll (x : pureInterModel.U) (hx : pureInterModel.isSet x) :
    HasIterPInter pureInterModel x := by
  cases x with
  | urelem => exact False.elim hx
  | pureTop =>
      refine ⟨PureChainU.pureTop, trivial, fun y => ?_⟩
      constructor
      · intro hy n
        rw [pureInter_iterP_top n]
        exact hy
      · intro h
        exact h 0
  | level k =>
      refine ⟨PureChainU.pureTop, trivial, fun y => ?_⟩
      cases y with
      | pureTop =>
          constructor
          · intro _ n
            rw [pureInter_iterP_level k n]
            trivial
          · intro _; trivial
      | urelem =>
          constructor
          · exact False.elim
          · intro h
            have h1 := h 1
            rw [pureInter_iterP_level k 1] at h1
            exact Nat.succ_ne_zero k h1
      | level m =>
          constructor
          · exact False.elim
          · intro h
            have hm := h (m + 2)
            rw [pureInter_iterP_level k (m + 2)] at hm
            change k + (m + 2) ≤ m + 1 at hm
            exact Nat.not_succ_le_self (m + 1) (Nat.le_trans (Nat.le_add_left (m + 2) k) hm)

/-! ## Section 5: Negative Witness (`noIterInterModel`) -/

private lemma noIter_iterP_some (k : Nat) :
    ∀ n : Nat, iterP noIterInterModel n (some k) = some (k + n)
  | 0 => rfl
  | n + 1 => by
      change noIterPow (iterP noIterInterModel n (some k)) = some (k + (n + 1))
      rw [noIter_iterP_some k n]
      rfl

private lemma noIter_strict_chain (n : Nat) :
    StrictSubset noIterInterModel
      (iterP noIterInterModel (n + 1) noIterInterModel.V)
      (iterP noIterInterModel n noIterInterModel.V) := by
  refine ⟨iterP_V_decreasing noIterInterModel n, ?_⟩
  have hV : noIterInterModel.V = some 0 := rfl
  rw [hV, noIter_iterP_some 0 (n + 1), noIter_iterP_some 0 n]
  cases n with
  | zero =>
      refine ⟨none, rfl, fun h => ?_⟩
      exact Nat.succ_ne_zero 0 h
  | succ n =>
      refine ⟨some n, Nat.le_of_eq (Nat.zero_add (n + 1)), fun h => ?_⟩
      change 0 + (n + 1 + 1) ≤ n + 1 at h
      rw [Nat.zero_add] at h
      exact Nat.not_succ_le_self (n + 1) h

private lemma noIter_not_hasAll (x : noIterInterModel.U) (hx : noIterInterModel.isSet x) :
    ¬ HasIterPInter noIterInterModel x := by
  cases x with
  | none => exact False.elim hx
  | some k =>
      rintro ⟨w, hwset, hwmem⟩
      cases w with
      | none => exact False.elim hwset
      | some m =>
          have hself : noIterInterModel.mem (some m) (some m) := Nat.le_succ m
          have hall := (hwmem (some m)).mp hself (m + 2)
          rw [noIter_iterP_some k (m + 2)] at hall
          change k + (m + 2) ≤ m + 1 at hall
          exact Nat.not_succ_le_self (m + 1) (Nat.le_trans (Nat.le_add_left (m + 2) k) hall)

/-! ## Section 6: Final Assembly -/

private theorem main_proof :
    (∀ (n₁ n₂ : Nat), n₁ ≠ n₂ →
      ¬ ∃ t_y t_x : Int, IterMemStratified t_y t_x n₁ ∧ IterMemStratified t_y t_x n₂) ∧
    (∀ (M : NFUModel),
      (∀ x : M.U, M.isSet x → Subset M (M.pow x) x →
        ∀ n : Nat, Subset M (iterP M (n + 1) x) (iterP M n x)) ∧
      (∀ n : Nat, Subset M (iterP M (n + 1) M.V) (iterP M n M.V)) ∧
      (∀ y : M.U, IsPure M y ↔ M.isSet y ∧ ∀ z : M.U, M.mem z y → IsPure M z) ∧
      (∀ Q : M.U → Prop, (∀ y, Q y → M.isSet y ∧ ∀ z, M.mem z y → Q z) →
        ∀ y, Q y → IsPure M y)) ∧
    ((∀ (M : NFUModel) (W : M.U),
      M.isSet W → (∀ y : M.U, M.mem y W ↔ IsPure M y) →
        M.mem W W ∧ M.pow W = W ∧
        ∃ (P : PureExtModel) (e : P.U ≃ { y : M.U // M.mem y W }),
          (∀ a b : P.U, P.mem a b ↔ M.mem (e a).val (e b).val) ∧
          (e P.V).val = W ∧
          (∀ a : P.U, (e (P.pow a)).val = M.pow (e a).val)) ∧
     (∀ (n : Nat) (f : Fin n → (Fin n → Bool)),
        ∃ S : Fin n → Bool, ∀ x : Fin n, f x ≠ S)) ∧
    ((∃ u : pureInterModel.U, ¬ pureInterModel.isSet u) ∧
      (∀ n : Nat, StrictSubset pureInterModel
        (iterP pureInterModel (n + 1) pureInterModel.V)
        (iterP pureInterModel n pureInterModel.V)) ∧
      (∀ x : pureInterModel.U, pureInterModel.isSet x → HasIterPInter pureInterModel x) ∧
      (pureInterModel.mem PureChainU.pureTop PureChainU.pureTop ∧
        pureInterModel.pow PureChainU.pureTop = PureChainU.pureTop)) ∧
    ((∃ u : noIterInterModel.U, ¬ noIterInterModel.isSet u) ∧
      (∀ n : Nat, StrictSubset noIterInterModel
        (iterP noIterInterModel (n + 1) noIterInterModel.V)
        (iterP noIterInterModel n noIterInterModel.V)) ∧
      (∀ x : noIterInterModel.U, noIterInterModel.isSet x → ¬ HasIterPInter noIterInterModel x) ∧
      ¬ HasIterPInter noIterInterModel noIterInterModel.V) :=
  ⟨stratification_obstruction,
   fun M => ⟨iterP_decreasing M, iterP_V_decreasing M, isPure_iff M, isPure_coind M⟩,
   ⟨pure_subuniverse, cantor_fin_obstruction⟩,
   ⟨⟨PureChainU.urelem, fun h => h⟩, pureInter_strict_chain, pureInter_hasAll, ⟨trivial, rfl⟩⟩,
   ⟨⟨none, fun h => h⟩, noIter_strict_chain, noIter_not_hasAll,
     noIter_not_hasAll noIterInterModel.V noIterInterModel.V_isSet⟩⟩

end OMA.P_mo_284899

theorem OMA.solution : type_of% @OMA.S_mo_284899.main :=
  OMA.P_mo_284899.main_proof
