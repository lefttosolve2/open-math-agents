import OMAStatements.S_mo_234018

namespace OMA.P_mo_234018

open OMA.S_mo_234018

/-! ### Helper Lemmas for `ModData` and `Fin N` Cyclic Indexing -/

private theorem add_zero_mod {R M : Type} {rR : RingData R} (mM : ModData rR M) (x : M) :
    mM.add x mM.zero = x := by
  rw [mM.add_comm, mM.zero_add]

private theorem add_right_neg_mod {R M : Type} {rR : RingData R} (mM : ModData rR M) (x : M) :
    mM.add x (mM.neg x) = mM.zero := by
  rw [mM.add_comm, mM.add_left_neg]

private theorem add_left_cancel_mod {R M : Type} {rR : RingData R} (mM : ModData rR M)
    {a b c : M} (h : mM.add a b = mM.add a c) : b = c := by
  have h1 := congrArg (mM.add (mM.neg a)) h
  rw [← mM.add_assoc, ← mM.add_assoc, mM.add_left_neg, mM.zero_add, mM.zero_add] at h1
  exact h1

private theorem map_zero_mod {R M N : Type} {rR : RingData R}
    {mM : ModData rR M} {mN : ModData rR N} (f : ModHom mM mN) :
    f.toFun mM.zero = mN.zero := by
  apply add_left_cancel_mod mN (a := f.toFun mM.zero)
  rw [← f.map_add, mM.zero_add, add_zero_mod]

private theorem map_neg_mod {R M N : Type} {rR : RingData R}
    {mM : ModData rR M} {mN : ModData rR N} (f : ModHom mM mN) (x : M) :
    f.toFun (mM.neg x) = mN.neg (f.toFun x) := by
  apply add_left_cancel_mod mN (a := f.toFun x)
  rw [← f.map_add, add_right_neg_mod, map_zero_mod, add_right_neg_mod]

private theorem neg_neg_mod {R M : Type} {rR : RingData R} (mM : ModData rR M) (x : M) :
    mM.neg (mM.neg x) = x := by
  apply add_left_cancel_mod mM (a := mM.neg x)
  rw [add_right_neg_mod, mM.add_left_neg]

private theorem neg_eq_zero_iff {R M : Type} {rR : RingData R} (mM : ModData rR M) (x : M) :
    mM.neg x = mM.zero ↔ x = mM.zero := by
  constructor
  · intro h
    have h1 := congrArg mM.neg h
    rw [neg_neg_mod] at h1
    have hz : mM.neg mM.zero = mM.zero := by
      apply add_left_cancel_mod mM (a := mM.zero)
      rw [add_right_neg_mod, mM.zero_add]
    rw [hz] at h1
    exact h1
  · intro h
    subst h
    apply add_left_cancel_mod mM (a := mM.zero)
    rw [add_right_neg_mod, mM.zero_add]

private theorem smul_zero_mod {R M : Type} {rR : RingData R} (mM : ModData rR M) (r : R) :
    mM.smul r mM.zero = mM.zero := by
  apply add_left_cancel_mod mM (a := mM.smul r mM.zero)
  rw [← mM.smul_add, mM.zero_add, add_zero_mod]

private theorem zero_smul_mod {R M : Type} {rR : RingData R} (mM : ModData rR M) (x : M) :
    mM.smul rR.zero x = mM.zero := by
  apply add_left_cancel_mod mM (a := mM.smul rR.zero x)
  rw [← mM.add_smul, rR.zero_add, add_zero_mod]

private theorem sub_eq_iff_mod {R M : Type} {rR : RingData R} (mM : ModData rR M)
    {a b c : M} (h : mM.add a (mM.neg b) = c) :
    b = mM.add a (mM.neg c) := by
  apply add_left_cancel_mod mM (a := c)
  have h1 := congrArg (fun z => mM.add z b) h
  rw [mM.add_assoc, mM.add_left_neg, add_zero_mod] at h1
  rw [← mM.add_assoc, mM.add_comm c a, mM.add_assoc, add_right_neg_mod, add_zero_mod]
  exact h1.symm

private def finPrev {N : Nat} (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private theorem finNext_finPrev {N : Nat} (i : Fin N) : finNext (finPrev i) = i := by
  apply Fin.ext
  dsimp [finNext, finPrev]
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.sub_add_cancel (Nat.le_trans hN (Nat.le_add_left N i.val)),
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem finPrev_finNext {N : Nat} (i : Fin N) : finPrev (finNext i) = i := by
  apply Fin.ext
  dsimp [finNext, finPrev]
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  cases Nat.lt_or_ge (i.val + 1) N with
  | inl hlt =>
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : i.val + 1 + N - 1 = i.val + N := by
      rw [Nat.add_right_comm, Nat.add_sub_cancel]
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  | inr hge =>
    have heq : i.val + 1 = N := Nat.le_antisymm i.isLt hge
    rw [heq, Nat.mod_self, Nat.zero_add]
    have hlt2 : N - 1 < N := Nat.sub_lt hN (Nat.zero_lt_one)
    rw [Nat.mod_eq_of_lt hlt2]
    exact Nat.sub_eq_of_eq_add heq.symm

/-! ### Part 1: Chain Homotopy Equivalence Implies Quasi-Isomorphism -/

theorem homotopy_equiv_qiso :
    ∀ {R : Type} (rR : RingData R) (N : Nat) (C D : NPeriodicCpx rR N)
      (e : ChainHomotopyEquiv C D), IsQuasiIso e.toMap := by
  intro R rR N C D e
  constructor
  · intro i x hx ⟨w, hw⟩
    have hht : (C.mod (finNext i)).add ((e.invMap.f (finNext i)).toFun ((e.toMap.f (finNext i)).toFun x))
        ((C.mod (finNext i)).neg x) =
      (C.mod (finNext i)).add ((C.d i).toFun ((e.leftHomotopy.h i).toFun x))
        ((e.leftHomotopy.h (finNext i)).toFun ((C.d (finNext i)).toFun x)) :=
      e.leftHomotopy.homotopy_eq i x
    rw [hx, map_zero_mod, add_zero_mod, ← hw, ← e.invMap.comm i w] at hht
    have hxEq := sub_eq_iff_mod (C.mod (finNext i)) hht
    refine ⟨(C.mod i).add ((e.invMap.f i).toFun w)
              ((C.mod i).neg ((e.leftHomotopy.h i).toFun x)), ?_⟩
    rw [(C.d i).map_add, map_neg_mod]
    exact hxEq.symm
  · intro i z hz
    refine ⟨(e.invMap.f (finNext i)).toFun z, ?_, ?_⟩
    · dsimp [IsCycle]
      rw [e.invMap.comm (finNext i) z, hz, map_zero_mod]
    · dsimp [Homologous, IsBdry]
      have hht := e.rightHomotopy.homotopy_eq i z
      dsimp [compChainMap, compModHom, idChainMap, idModHom] at hht
      rw [hz, map_zero_mod, add_zero_mod] at hht
      exact ⟨(e.rightHomotopy.h i).toFun z, hht.symm⟩

/-! ### Part 2: Shift Functor Preserves Acyclicity -/

theorem shift_acyclic_iff :
    ∀ {R : Type} (rR : RingData R) (N : Nat) (C : NPeriodicCpx rR N),
      IsAcyclic C ↔ IsAcyclic (shiftCpx C) := by
  intro R rR N C
  constructor
  · intro hC i x hx
    dsimp [shiftCpx, IsCycle, negModHom] at hx
    have hx' : IsCycle C (finNext i) x :=
      (neg_eq_zero_iff (C.mod (finNext (finNext (finNext i)))) _).mp hx
    obtain ⟨y, hy⟩ := hC (finNext i) x hx'
    refine ⟨(C.mod (finNext i)).neg y, ?_⟩
    dsimp [shiftCpx, negModHom]
    rw [map_neg_mod, neg_neg_mod, hy]
  · intro hS i x hx
    have aux : ∀ (j k : Fin N), finNext j = k → ∀ (x : C.obj (finNext k)),
        IsCycle C k x → IsBdry C k x := by
      intro j k hjk x hx
      subst hjk
      have hx' : IsCycle (shiftCpx C) j x := by
        dsimp [shiftCpx, IsCycle, negModHom]
        exact (neg_eq_zero_iff _ _).mpr hx
      obtain ⟨y, hy⟩ := hS j x hx'
      let y' : C.obj (finNext j) := y
      have hy' : (C.mod (finNext (finNext j))).neg ((C.d (finNext j)).toFun y') = x := hy
      refine ⟨(C.mod (finNext j)).neg y', ?_⟩
      rw [map_neg_mod]
      exact hy' 
    exact aux (finPrev i) i (finNext_finPrev i) x hx

/-! ### Part 3: Free Disk Complex Cofibrancy & Constructive Finite Choice -/

private theorem finChoiceAux {N : Nat} {α : Fin N → Type} {P : ∀ i : Fin N, α i → Prop} :
    ∀ (k : Nat), k ≤ N →
      (∀ i : Fin N, i.val < k → ∃ a : α i, P i a) →
      ∃ f : ∀ (i : Fin N), i.val < k → α i, ∀ i (hi : i.val < k), P i (f i hi)
  | 0, _, _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
                fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk, hall => by
      obtain ⟨fprev, hfprev⟩ :=
        finChoiceAux k (Nat.le_of_succ_le hk)
          (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      have hkN : k < N := hk
      obtain ⟨ak, hak⟩ := hall ⟨k, hkN⟩ (Nat.lt_succ_self k)
      refine ⟨fun i hi =>
        if hlt : i.val < k then
          fprev i hlt
        else
          have heq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt)
          have hfin : ⟨k, hkN⟩ = i := Fin.ext heq.symm
          Eq.rec (motive := fun idx _ => α idx) ak hfin,
        ?_⟩
      intro i hi
      dsimp only
      split
      · rename_i hlt
        exact hfprev i hlt
      · rename_i hnot
        have heq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hnot)
        have hfin : ⟨k, hkN⟩ = i := Fin.ext heq.symm
        cases hfin
        exact hak

private theorem finChoice {N : Nat} {α : Fin N → Type} {P : ∀ i : Fin N, α i → Prop}
    (hall : ∀ i : Fin N, ∃ a : α i, P i a) :
    ∃ f : ∀ i : Fin N, α i, ∀ i : Fin N, P i (f i) := by
  obtain ⟨f, hf⟩ := finChoiceAux N (Nat.le_refl N) (fun i _ => hall i)
  exact ⟨fun i => f i i.isLt, fun i => hf i i.isLt⟩

private theorem acyclic_of_contractible {R : Type} {rR : RingData R} {N : Nat}
    {C : NPeriodicCpx rR N} (ch : ContractingHomotopy C) : IsAcyclic C := by
  intro i x hx
  have h := ch.contract_eq i x
  rw [hx, map_zero_mod, add_zero_mod] at h
  exact ⟨(ch.h i).toFun x, h.symm⟩

theorem disk_cofibrant :
    ∀ {R : Type} (rR : RingData R) (N : Nat), 0 < N →
      Nonempty (ContractingHomotopy (freeDiskCpx rR N)) ∧
      IsAcyclic (freeDiskCpx rR N) ∧
      ∀ (E B : NPeriodicCpx rR N) (p : ChainMap E B)
        (u : ChainMap (freeDiskCpx rR N) B),
        IsDegreewiseSurj p →
        ∃ l : ChainMap (freeDiskCpx rR N) E,
          ∀ (i : Fin N) (x : R × R), (p.f i).toFun ((l.f i).toFun x) = (u.f i).toFun x := by
  intro R rR N _
  let ch : ContractingHomotopy (freeDiskCpx rR N) := {
    h := fun _ => {
      toFun := fun p => (rR.zero, p.1)
      map_add := fun ⟨_, _⟩ ⟨_, _⟩ => congrArg₂ Prod.mk (rR.zero_add rR.zero).symm rfl
      map_smul := fun r ⟨_, _⟩ => by
        apply congrArg₂ Prod.mk _ rfl
        exact (smul_zero_mod (regMod rR) r).symm
    }
    contract_eq := fun _ ⟨a, b⟩ => by
      dsimp [freeDiskCpx, prodMod, regMod]
      exact congrArg₂ Prod.mk (add_zero_mod (regMod rR) a).symm (rR.zero_add b).symm
  }
  refine ⟨⟨ch⟩, acyclic_of_contractible ch, ?_⟩
  intro E B p u hp
  obtain ⟨e, he⟩ := finChoice (fun i : Fin N => hp i ((u.f i).toFun (rR.zero, rR.one)))
  let g : ∀ i : Fin N, E.obj i := fun i =>
    Eq.rec (motive := fun idx _ => E.obj idx)
      ((E.d (finPrev i)).toFun (e (finPrev i))) (finNext_finPrev i)
  have hg_next : ∀ i : Fin N, g (finNext i) = (E.d i).toFun (e i) := by
    intro i
    have aux : ∀ (j : Fin N) (hj : finNext j = finNext i), j = i →
        Eq.rec (motive := fun idx _ => E.obj idx) ((E.d j).toFun (e j)) hj =
          (E.d i).toFun (e i) := by
      intro j hj hji
      subst hji
      rfl
    exact aux (finPrev (finNext i)) (finNext_finPrev (finNext i)) (finPrev_finNext i)
  have hg_d : ∀ i : Fin N, (E.d i).toFun (g i) = (E.mod (finNext i)).zero := by
    intro i
    have hprev := finNext_finPrev i
    let j := finPrev i
    have hgi : g (finNext j) = (E.d j).toFun (e j) := hg_next j
    have hsq := E.d_sq j (e j)
    rw [← hgi] at hsq
    change (E.d (finNext j)).toFun (g (finNext j)) = (E.mod (finNext (finNext j))).zero at hsq
    rw [hprev] at hsq
    exact hsq
  have hg_p : ∀ i : Fin N, (p.f i).toFun (g i) = (u.f i).toFun (rR.one, rR.zero) := by
    intro i
    have hprev := finNext_finPrev i
    let j := finPrev i
    have h1 : (p.f (finNext j)).toFun (g (finNext j)) = (u.f (finNext j)).toFun (rR.one, rR.zero) := by
      rw [hg_next j, ← p.comm j (e j), he j, u.comm j (rR.zero, rR.one)]
      rfl
    rw [hprev] at h1
    exact h1
  let l : ChainMap (freeDiskCpx rR N) E := {
    f := fun i => {
      toFun := fun x => (E.mod i).add ((E.mod i).smul x.1 (g i)) ((E.mod i).smul x.2 (e i))
      map_add := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        dsimp [freeDiskCpx, prodMod, regMod]
        rw [(E.mod i).add_smul, (E.mod i).add_smul]
        rw [(E.mod i).add_assoc, ← (E.mod i).add_assoc ((E.mod i).smul a₂ (g i)),
            (E.mod i).add_comm ((E.mod i).smul a₂ (g i)) ((E.mod i).smul b₁ (e i)),
            (E.mod i).add_assoc ((E.mod i).smul b₁ (e i)), ← (E.mod i).add_assoc]
      map_smul := fun r ⟨a, b⟩ => by
        dsimp [freeDiskCpx, prodMod, regMod]
        rw [(E.mod i).smul_add, (E.mod i).mul_smul, (E.mod i).mul_smul]
    }
    comm := fun i ⟨a, b⟩ => by
      dsimp [freeDiskCpx]
      rw [(E.d i).map_add, (E.d i).map_smul, (E.d i).map_smul, hg_d i,
          smul_zero_mod, (E.mod (finNext i)).zero_add,
          zero_smul_mod, add_zero_mod, hg_next i]
  }
  refine ⟨l, ?_⟩
  intro i ⟨a, b⟩
  dsimp [l]
  rw [(p.f i).map_add, (p.f i).map_smul, (p.f i).map_smul, hg_p i, he i]
  have hs1 : (B.mod i).smul a ((u.f i).toFun (rR.one, rR.zero)) =
      (u.f i).toFun (((freeDiskCpx rR N).mod i).smul a (rR.one, rR.zero)) :=
    ((u.f i).map_smul a (rR.one, rR.zero)).symm
  have hs2 : (B.mod i).smul b ((u.f i).toFun (rR.zero, rR.one)) =
      (u.f i).toFun (((freeDiskCpx rR N).mod i).smul b (rR.zero, rR.one)) :=
    ((u.f i).map_smul b (rR.zero, rR.one)).symm
  have ha : (B.mod i).add
      ((u.f i).toFun (((freeDiskCpx rR N).mod i).smul a (rR.one, rR.zero)))
      ((u.f i).toFun (((freeDiskCpx rR N).mod i).smul b (rR.zero, rR.one))) =
      (u.f i).toFun (((freeDiskCpx rR N).mod i).add
        (((freeDiskCpx rR N).mod i).smul a (rR.one, rR.zero))
        (((freeDiskCpx rR N).mod i).smul b (rR.zero, rR.one))) :=
    ((u.f i).map_add _ _).symm
  rw [hs1, hs2, ha]
  have hx : ((freeDiskCpx rR N).mod i).add
      (((freeDiskCpx rR N).mod i).smul a (rR.one, rR.zero))
      (((freeDiskCpx rR N).mod i).smul b (rR.zero, rR.one)) = (a, b) := by
    apply congrArg₂ Prod.mk
    · show rR.add (rR.mul a rR.one) (rR.mul b rR.zero) = a
      have hzr : rR.mul b rR.zero = rR.zero := smul_zero_mod (regMod rR) b
      have haz : rR.add a rR.zero = a := add_zero_mod (regMod rR) a
      rw [rR.mul_one, hzr, haz]
    · show rR.add (rR.mul a rR.zero) (rR.mul b rR.one) = b
      have hzr : rR.mul a rR.zero = rR.zero := smul_zero_mod (regMod rR) a
      rw [hzr, rR.mul_one, rR.zero_add]
  exact congrArg (u.f i).toFun hx

/-! ### Part 4: $\mathbb{Z}/4\mathbb{Z}$ Obstruction to Degree-Induction -/

private theorem z4_acyclic_aux :
    ∀ x : Fin 4, z4Ring.mul ⟨2, by decide⟩ x = z4Ring.zero →
      ∃ y : Fin 4, z4Ring.mul ⟨2, by decide⟩ y = x := by
  decide

private theorem z4_no_contract_aux :
    ∀ c₀ c₁ : Fin 4,
      (⟨1, by decide⟩ : Fin 4) ≠
        z4Ring.add (z4Ring.mul ⟨2, by decide⟩ c₀) (z4Ring.mul ⟨2, by decide⟩ c₁) := by
  decide

theorem z4_obstruction :
    ∀ (N : Nat), 0 < N →
      IsAcyclic (z4Cpx N) ∧ ¬ Nonempty (ContractingHomotopy (z4Cpx N)) := by
  intro N hN
  constructor
  · intro i x hx
    exact z4_acyclic_aux x hx
  · rintro ⟨ch⟩
    let i₀ : Fin N := ⟨0, hN⟩
    let x₁ : Fin 4 := ⟨1, by decide⟩
    have h : x₁ = z4Ring.add (z4Ring.mul ⟨2, by decide⟩ ((ch.h i₀).toFun x₁))
        ((ch.h (finNext i₀)).toFun (z4Ring.mul ⟨2, by decide⟩ x₁)) :=
      ch.contract_eq i₀ x₁
    have hsmul : (ch.h (finNext i₀)).toFun (z4Ring.mul ⟨2, by decide⟩ x₁) =
        z4Ring.mul ⟨2, by decide⟩ ((ch.h (finNext i₀)).toFun x₁) :=
      (ch.h (finNext i₀)).map_smul ⟨2, by decide⟩ x₁
    rw [hsmul] at h
    exact z4_no_contract_aux ((ch.h i₀).toFun x₁) ((ch.h (finNext i₀)).toFun x₁) h

/-! ### Part 5: Unfolding to $\mathbb{Z}$-Graded Strictly $N$-Periodic Complexes -/

private def zMod {N : Nat} (hN : 0 < N) (k : Int) : Fin N :=
  ⟨(k % Int.ofNat N).toNat, by
    have hpos : (0 : Int) < Int.ofNat N := Int.ofNat_lt.mpr hN
    have hlt : k % Int.ofNat N < Int.ofNat N := Int.emod_lt_of_pos k hpos
    have hnn : 0 ≤ k % Int.ofNat N := Int.emod_nonneg k (Int.ne_of_gt hpos)
    exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnn]; exact hlt)⟩

private theorem zMod_add_N {N : Nat} (hN : 0 < N) (k : Int) :
    zMod hN (k + Int.ofNat N) = zMod hN k := by
  apply Fin.ext
  dsimp [zMod]
  rw [Int.add_emod_right]

private theorem zMod_succ {N : Nat} (hN : 0 < N) (k : Int) :
    zMod hN (k + 1) = finNext (zMod hN k) := by
  apply Fin.ext
  dsimp [zMod, finNext]
  have hpos : (0 : Int) < Int.ofNat N := Int.ofNat_lt.mpr hN
  have hnn : 0 ≤ k % Int.ofNat N := Int.emod_nonneg k (Int.ne_of_gt hpos)
  have hnn1 : 0 ≤ (k + 1) % Int.ofNat N := Int.emod_nonneg (k + 1) (Int.ne_of_gt hpos)
  apply Int.ofNat.inj
  have hL : (↑((k + 1) % ↑N).toNat : Int) = (k + 1) % ↑N := Int.toNat_of_nonneg hnn1
  have hM : (↑((k % ↑N).toNat) : Int) = k % ↑N := Int.toNat_of_nonneg hnn
  have hR : (↑(((k % ↑N).toNat + 1) % N) : Int) = (↑((k % ↑N).toNat) + 1) % ↑N := rfl
  change (↑((k + 1) % ↑N).toNat : Int) = ↑(((k % ↑N).toNat + 1) % N)
  rw [hL, hR, hM, Int.add_emod k 1, Int.add_emod (k % ↑N) 1, Int.emod_emod k]

private theorem zMod_ofNat {N : Nat} (hN : 0 < N) (i : Fin N) :
    zMod hN (Int.ofNat i.val) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem unfold_zperiodic :
    ∀ {R : Type} (rR : RingData R) (N : Nat), 0 < N →
      ∀ C : NPeriodicCpx rR N,
        ∃ Z : ZPeriodicCpx rR N, ∀ i : Fin N, Z.obj (Int.ofNat i.val) = C.obj i := by
  intro R rR N hN C
  let Z : ZPeriodicCpx rR N := {
    obj := fun k => C.obj (zMod hN k)
    mod := fun k => C.mod (zMod hN k)
    d := fun k =>
      Eq.rec (motive := fun j _ => ModHom (C.mod (zMod hN k)) (C.mod j))
        (C.d (zMod hN k)) (zMod_succ hN k).symm
    d_sq := fun k x => by
      have aux : ∀ (j₁ j₂ : Fin N) (e1 : finNext (zMod hN k) = j₁) (e2 : finNext j₁ = j₂),
          (Eq.rec (motive := fun j _ => ModHom (C.mod j₁) (C.mod j)) (C.d j₁) e2).toFun
            ((Eq.rec (motive := fun j _ => ModHom (C.mod (zMod hN k)) (C.mod j))
              (C.d (zMod hN k)) e1).toFun x) = (C.mod j₂).zero := by
        intro j₁ j₂ e1 e2
        cases e1
        cases e2
        exact C.d_sq (zMod hN k) x
      exact aux (zMod hN (k + 1)) (zMod hN (k + 1 + 1))
        (zMod_succ hN k).symm (zMod_succ hN (k + 1)).symm
    perObj := fun k => congrArg C.obj (zMod_add_N hN k)
  }
  exact ⟨Z, fun i => congrArg C.obj (zMod_ofNat hN i)⟩

end OMA.P_mo_234018

/-! ### Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_234018.main :=
  ⟨OMA.P_mo_234018.homotopy_equiv_qiso,
   OMA.P_mo_234018.shift_acyclic_iff,
   OMA.P_mo_234018.disk_cofibrant,
   OMA.P_mo_234018.z4_obstruction,
   OMA.P_mo_234018.unfold_zperiodic⟩
