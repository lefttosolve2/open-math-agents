import OMAStatements.S_mo_421544

/-
Crux:
∀ (L : ConstructibleLevel) (treeForm : SetFormula), ∃ enumForm : SetFormula,
  ∀ n m : Nat,
    Sat L.M L.E enumForm
      (envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)) ↔
    Sat L.M L.E treeForm
      (envCons (L.natEmb (cantorUnpair n).1)
        (envCons (L.natEmb (cantorUnpair n).2)
          (envCons (L.natEmb m) L.baseParams)))
-/

namespace OMA

open S_mo_421544

private theorem pairNextDiagonal (n : Nat) :
    cantorPair (n + 1) 0 = cantorPair 0 n + 1 := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    rw [show n + 1 + 1 = n + 2 by rfl, Nat.mul_add,
      Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
  simp only [cantorPair, Nat.add_zero, Nat.zero_add, h]
  omega

private theorem pairNextOnDiagonal (m n : Nat) :
    cantorPair m (n + 1) = cantorPair (m + 1) n + 1 := by
  simp only [cantorPair]
  rw [show m + 1 + n = m + (n + 1) by omega]
  omega

private theorem pairUnpair (z : Nat) :
    cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rcases hz : cantorUnpair z with ⟨m, n⟩
    rw [hz] at ih
    cases m with
    | zero =>
      simpa only [cantorUnpair, hz, pairNextDiagonal] using congrArg Nat.succ ih
    | succ m =>
      simpa only [cantorUnpair, hz, pairNextOnDiagonal] using congrArg Nat.succ ih

private theorem unpairPair (m n : Nat) : cantorUnpair (cantorPair m n) = (m, n) := by
  suffices h : ∀ z m n : Nat, cantorPair m n = z → cantorUnpair z = (m, n) from
    h (cantorPair m n) m n rfl
  intro z
  induction z with
  | zero =>
    intro m n h
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m => rw [pairNextDiagonal] at h; omega
    | succ n => rw [pairNextOnDiagonal] at h; omega
  | succ z ih =>
    intro m n h
    cases n with
    | zero =>
      cases m with
      | zero => change 0 = z + 1 at h; omega
      | succ m =>
        rw [pairNextDiagonal] at h
        have hprev := ih 0 m (Nat.succ.inj h)
        simp only [cantorUnpair, hprev]
    | succ n =>
      rw [pairNextOnDiagonal] at h
      have hprev := ih (m + 1) n (Nat.succ.inj h)
      simp only [cantorUnpair, hprev]

private theorem satSubstVar (M : Type) (E : M → M → Prop) (φ : SetFormula)
    (σ : Nat → Nat) (ρ : Nat → M) :
    Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i)) := by
  induction φ generalizing σ ρ with
  | mem => rfl
  | eq => rfl
  | neg φ ih => simp only [substVar, Sat, ih]
  | imp φ ψ ihφ ihψ => simp only [substVar, Sat, ihφ, ihψ]
  | ex φ ih =>
    have hlift (a : M) :
        (fun i => envCons a ρ (liftRenaming σ i)) = envCons a (fun i => ρ (σ i)) := by
      funext i
      cases i <;> rfl
    simp only [substVar, Sat, ih, hlift]

private def formulaAnd (φ ψ : SetFormula) : SetFormula := .neg (.imp φ (.neg ψ))

private theorem satFormulaAnd (M : Type) (E : M → M → Prop)
    (φ ψ : SetFormula) (ρ : Nat → M) :
    Sat M E (formulaAnd φ ψ) ρ ↔ Sat M E φ ρ ∧ Sat M E ψ ρ := by
  classical
  simp [formulaAnd, Sat]

private theorem treeEnumeration (L : ConstructibleLevel) (treeForm : SetFormula) :
    ∃ enumForm : SetFormula, ∀ n m : Nat,
      Sat L.M L.E enumForm
        (envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)) ↔
      Sat L.M L.E treeForm
        (envCons (L.natEmb (cantorUnpair n).1)
          (envCons (L.natEmb (cantorUnpair n).2)
            (envCons (L.natEmb m) L.baseParams))) := by
  -- Inside both quantifiers the environment starts with e, k, n, m.
  let renameFirst : Nat → Nat
    | 0 => 1
    | i + 1 => i + 4
  let renameSecond : Nat → Nat
    | 0 => 0
    | i + 1 => i + 4
  let renamePair : Nat → Nat
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | i + 3 => i + 4
  let renameTree : Nat → Nat
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | i + 3 => i + 4
  refine ⟨.ex (.ex (formulaAnd
    (substVar L.natPred renameFirst) (formulaAnd
      (substVar L.natPred renameSecond) (formulaAnd
        (substVar L.pairForm renamePair) (substVar treeForm renameTree))))), ?_⟩
  intro n m
  let ρ := envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)
  have hFirst (k e : L.M) :
      (fun i => envCons e (envCons k ρ) (renameFirst i)) = envCons k L.baseParams := by
    funext i
    cases i <;> rfl
  have hSecond (k e : L.M) :
      (fun i => envCons e (envCons k ρ) (renameSecond i)) = envCons e L.baseParams := by
    funext i
    cases i <;> rfl
  have hPair (k e : L.M) :
      (fun i => envCons e (envCons k ρ) (renamePair i)) =
        envCons k (envCons e (envCons (L.natEmb n) L.baseParams)) := by
    funext i
    rcases i with _ | _ | _ | i <;> rfl
  have hTree (k e : L.M) :
      (fun i => envCons e (envCons k ρ) (renameTree i)) =
        envCons k (envCons e (envCons (L.natEmb m) L.baseParams)) := by
    funext i
    rcases i with _ | _ | _ | i <;> rfl
  change Sat L.M L.E _ ρ ↔ _
  simp only [Sat, satFormulaAnd, satSubstVar, hFirst, hSecond, hPair, hTree]
  constructor
  · rintro ⟨k, e, hk, he, hp, ht⟩
    obtain ⟨kIndex, rfl⟩ := (L.natPred_spec k).mp hk
    obtain ⟨eIndex, rfl⟩ := (L.natPred_spec e).mp he
    have hCode := (L.pairForm_spec kIndex eIndex n).mp hp
    have hDecode : cantorUnpair n = (kIndex, eIndex) := by
      rw [← hCode, unpairPair]
    rw [hDecode]
    exact ht
  · intro ht
    let k := (cantorUnpair n).1
    let e := (cantorUnpair n).2
    exact ⟨L.natEmb k, L.natEmb e,
      (L.natPred_spec _).mpr ⟨k, rfl⟩, (L.natPred_spec _).mpr ⟨e, rfl⟩,
      (L.pairForm_spec k e n).mpr (pairUnpair n), ht⟩

private theorem satDiagFormula (M : Type) (E : M → M → Prop) (φ : SetFormula)
    (a : M) (params : Nat → M) :
    Sat M E (diagFormula φ) (envCons a params) ↔
      ¬ Sat M E φ (envCons a (envCons a params)) := by
  simp only [diagFormula, Sat, satSubstVar]
  apply not_congr
  apply Iff.of_eq
  apply congrArg (Sat M E φ)
  funext i
  rcases i with _ | _ | i <;> rfl

private theorem diagonalObstruction (M : Type) (E : M → M → Prop) (natEmb : Nat → M)
    (enumForm : SetFormula) (params : Nat → M)
    (hEnum : ∀ a : M, ∃ n : Nat, ∀ m : Nat,
      realOfElem E natEmb a m ↔
        Sat M E enumForm (envCons (natEmb n) (envCons (natEmb m) params))) :
    IsDefinableReal M E natEmb
      (fun n => Sat M E (diagFormula enumForm) (envCons (natEmb n) params)) ∧
    (∀ a : M, ¬ ∀ n : Nat,
      Sat M E (diagFormula enumForm) (envCons (natEmb n) params) ↔
        realOfElem E natEmb a n) ∧
    ¬ IsGapOrdinal M E natEmb := by
  have hDef : IsDefinableReal M E natEmb
      (fun n => Sat M E (diagFormula enumForm) (envCons (natEmb n) params)) :=
    ⟨diagFormula enumForm, params, fun _ => Iff.rfl⟩
  have hMissing (a : M) (ha : ∀ n : Nat,
      Sat M E (diagFormula enumForm) (envCons (natEmb n) params) ↔
        realOfElem E natEmb a n) : False := by
    obtain ⟨n, hn⟩ := hEnum a
    have h := (satDiagFormula M E enumForm (natEmb n) params).symm.trans
      ((ha n).trans (hn n))
    have hNot : ¬ Sat M E enumForm (envCons (natEmb n) (envCons (natEmb n) params)) :=
      fun hp => h.mpr hp hp
    exact hNot (h.mp hNot)
  refine ⟨hDef, hMissing, ?_⟩
  intro hGap
  obtain ⟨a, ha⟩ := hGap _ hDef
  exact hMissing a ha

end OMA

open OMA OMA.S_mo_421544 in
theorem OMA.solution : type_of% @OMA.S_mo_421544.main := by
  refine ⟨⟨unpairPair, pairUnpair⟩, satSubstVar, diagonalObstruction, ?_, ?_⟩
  · intro L hGap x hWell emb
    obtain ⟨treeForm, hTree⟩ := L.treeCoding x hWell emb
    obtain ⟨enumForm, hEnumForm⟩ := treeEnumeration L treeForm
    have hEnum (a : L.M) : ∃ n : Nat, ∀ m : Nat,
        realOfElem L.E L.natEmb a m ↔
          Sat L.M L.E enumForm (envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)) := by
      obtain ⟨e, he⟩ := hTree a
      let k := emb.toFun (L.stageOf a)
      refine ⟨cantorPair k e, ?_⟩
      intro m
      have hRow := hEnumForm (cantorPair k e) m
      rw [unpairPair] at hRow
      exact (he m).trans hRow.symm
    exact (diagonalObstruction L.M L.E L.natEmb enumForm L.baseParams hEnum).2.2 hGap
  · let E : Nat → Nat → Prop := fun i _ => (cantorUnpair i).1 < (cantorUnpair i).2
    have hRel : relOfReal (realOfElem E id 0) = (fun a b : Nat => a < b) := by
      funext a b
      simp only [relOfReal, realOfElem, E, id, unpairPair]
    refine ⟨Nat, E, id, 0, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [hRel] using Nat.lt_irrefl
      · intro a b c
        simpa only [hRel] using (show a < b → b < c → a < c from Nat.lt_trans)
      · intro a b _ _
        simpa only [hRel] using Nat.lt_trichotomy a b
      · rw [hRel]
        exact Nat.lt_wfRel.wf
    · refine ⟨⟨id, ?_, ?_⟩⟩
      · intro a
        refine ⟨a + 1, Or.inl ?_⟩
        simpa only [hRel, id] using Nat.lt_succ_self a
      · intro a b h
        simpa only [hRel, id] using h
    · intro hGap
      have hEmpty : IsDefinableReal Nat E id (fun _ => False) :=
        ⟨.neg (.eq 0 0), fun _ => 0, fun _ => by simp [Sat]⟩
      obtain ⟨a, ha⟩ := hGap _ hEmpty
      apply (ha (cantorPair 0 1)).mpr
      change relOfReal (realOfElem E id 0) 0 1
      rw [hRel]
      exact Nat.zero_lt_succ 0
