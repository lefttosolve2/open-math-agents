import OMAStatements.S_mo_485315

namespace OMA.S_mo_485315

/-! ### Part 0: Constructive unbounded μ-search via `Acc` and `unpairStep` surjectivity -/

private def searchRel (P : Nat → Bool) (a b : Nat) : Prop :=
  a = b + 1 ∧ P b = false

private theorem acc_of_hit (P : Nat → Bool) :
    ∀ d k : Nat, P (k + d) = true → Acc (searchRel P) k
  | 0, k, h =>
    Acc.intro k (fun _ hrel => by
      exact absurd (hrel.2.symm.trans h) (by decide)
)
  | d + 1, k, h =>
    Acc.intro k (fun a hrel => by
      rw [hrel.1]
      have h' : P ((k + 1) + d) = true := by
        have hk : (k + 1) + d = k + (d + 1) := Nat.succ_add k d
        rw [hk]
        exact h
      exact acc_of_hit P d (k + 1) h')

private noncomputable def findLeastAux (P : Nat → Bool) (k : Nat) (hacc : Acc (searchRel P) k) :
    (∀ j : Nat, j < k → P j = false) →
      {n : Nat // P n = true ∧ ∀ j : Nat, j < n → P j = false} :=
  Acc.recOn (motive := fun k _ =>
      (∀ j : Nat, j < k → P j = false) →
        {n : Nat // P n = true ∧ ∀ j : Nat, j < n → P j = false}) hacc
    (fun k _ ih hlt =>
      match hk : P k with
      | true => ⟨k, hk, hlt⟩
      | false =>
        ih (k + 1) ⟨rfl, hk⟩ (fun j hj => by
          cases Nat.lt_or_ge j k with
          | inl hjk => exact hlt j hjk
          | inr hge =>
            have hjeq : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
            rw [hjeq]
            exact hk))

private noncomputable def findLeast (P : Nat → Bool) (hex : ∃ n : Nat, P n = true) :
    {n : Nat // P n = true ∧ ∀ j : Nat, j < n → P j = false} :=
  findLeastAux P 0
    (by
      obtain ⟨n, hn⟩ := hex
      have h0 : P (0 + n) = true := by rw [Nat.zero_add]; exact hn
      exact acc_of_hit P n 0 h0)
    (fun _ hj => False.elim (Nat.not_lt_zero _ hj))

private theorem nat_sub_succ_add (s d : Nat) (h : d + 1 ≤ s) : s - d = (s - (d + 1)) + 1 := by
  have h1 : s - (d + 1) + (d + 1) = s := Nat.sub_add_cancel h
  have h2 : (s - (d + 1) + 1) + d = s := by rw [Nat.add_assoc, Nat.add_comm 1 d]; exact h1
  exact (congrArg (fun t => t - d) h2.symm).trans (Nat.add_sub_cancel _ d)

private theorem unpairStep_diag_start :
    ∀ s : Nat, ∃ c : Nat, unpairStep c = (s, 0) := by
  intro s
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨c, hc⟩ := ih
    have hstep : ∀ d : Nat, d ≤ s → unpairStep (c + d) = (s - d, d) := by
      intro d hd
      induction d with
      | zero => rw [Nat.add_zero, Nat.sub_zero]; exact hc
      | succ d ihd =>
        have hprev := ihd (Nat.le_of_succ_le hd)
        have hpos : s - d = (s - (d + 1)) + 1 := nat_sub_succ_add s d hd
        change (let p := unpairStep (c + d); match p.1 with | 0 => (p.2 + 1, 0) | a + 1 => (a, p.2 + 1)) =
          (s - (d + 1), d + 1)
        rw [hprev, hpos]
    have hend : unpairStep (c + s) = (0, s) := by
      have h := hstep s (Nat.le_refl s)
      rw [Nat.sub_self] at h; exact h
    refine ⟨c + s + 1, ?_⟩
    change (let p := unpairStep (c + s); match p.1 with | 0 => (p.2 + 1, 0) | a + 1 => (a, p.2 + 1)) = (s + 1, 0)
    rw [hend]

private theorem unpairStep_surj (a b : Nat) :
    ∃ c : Nat, unpairStep c = (a, b) := by
  obtain ⟨c, hc⟩ := unpairStep_diag_start (a + b)
  have hstep : ∀ d : Nat, d ≤ a + b → unpairStep (c + d) = (a + b - d, d) := by
    intro d hd
    induction d with
    | zero => rw [Nat.add_zero, Nat.sub_zero]; exact hc
    | succ d ihd =>
      have hprev := ihd (Nat.le_of_succ_le hd)
      have hpos : a + b - d = (a + b - (d + 1)) + 1 := nat_sub_succ_add (a + b) d hd
      change (let p := unpairStep (c + d); match p.1 with | 0 => (p.2 + 1, 0) | k + 1 => (k, p.2 + 1)) =
        (a + b - (d + 1), d + 1)
      rw [hprev, hpos]
  refine ⟨c + b, ?_⟩
  have h := hstep b (Nat.le_add_left b a)
  have hab : a + b - b = a := Nat.add_sub_cancel a b
  rw [hab] at h
  exact h

/-! ### Part 1: Friedman's Finite Disjunction & Bounding Reduction -/

private theorem dp_finDisj (T : ArithTheory) (ψ : T.Form1) :
    ∀ n : Nat, DP T → 1 ≤ n → T.Prov (T.finDisj ψ n) →
      ∃ k : Nat, k < n ∧ T.Prov (T.subst1 ψ k)
  | 0, _, h1, _ => False.elim (Nat.not_succ_le_zero 0 h1)
  | 1, _, _, hprov => ⟨0, Nat.zero_lt_one, hprov⟩
  | n + 2, hDP, _, hprov => by
    cases hDP (T.finDisj ψ (n + 1)) (T.subst1 ψ (n + 1)) hprov with
    | inl hleft =>
      obtain ⟨k, hk, hpk⟩ := dp_finDisj T ψ (n + 1) hDP (Nat.succ_le_succ (Nat.zero_le n)) hleft
      exact ⟨k, Nat.lt_succ_of_lt hk, hpk⟩
    | inr hright =>
      exact ⟨n + 1, Nat.lt_succ_self (n + 1), hright⟩

private theorem friedman_dp_implies_nep (T : ArithTheory)
    (hB : HasFriedmanBound T) (hDP : DP T) : NEP T := by
  intro ψ hprov
  obtain ⟨n, hn, hdisj⟩ := hB ψ hprov
  obtain ⟨k, _, hpk⟩ := dp_finDisj T ψ n hDP hn hdisj
  exact ⟨k, hpk⟩

/-! ### Part 2: Constructive `Acc` Extraction `NEP → WeakCR` -/

private theorem nep_implies_weakCR (T : ArithTheory)
    (hUI : HasUnivInst T) (hNEP : NEP T) : WeakCR T := by
  intro φ hprov
  have hex : ∀ m : Nat, ∃ c : Nat,
      T.prf (unpairStep c).2 (T.subst1 (T.instX φ m) (unpairStep c).1) = true := by
    intro m
    obtain ⟨y, p, hp⟩ := hNEP (T.instX φ m) (hUI φ m hprov)
    obtain ⟨c, hc⟩ := unpairStep_surj y p
    refine ⟨c, ?_⟩
    rw [hc]
    exact hp
  refine ⟨fun m => (unpairStep (findLeast (fun c =>
      T.prf (unpairStep c).2 (T.subst1 (T.instX φ m) (unpairStep c).1)) (hex m)).val).1, ?_, ?_⟩
  · intro m
    let r := findLeast (fun c =>
      T.prf (unpairStep c).2 (T.subst1 (T.instX φ m) (unpairStep c).1)) (hex m)
    exact ⟨r.val, rfl, r.property.1, r.property.2⟩
  · intro m
    let r := findLeast (fun c =>
      T.prf (unpairStep c).2 (T.subst1 (T.instX φ m) (unpairStep c).1)) (hex m)
    exact ⟨(unpairStep r.val).2, r.property.1⟩

private theorem dp_friedman_implies_weakCR (T : ArithTheory)
    (hUI : HasUnivInst T) (hB : HasFriedmanBound T) (hDP : DP T) : WeakCR T :=
  nep_implies_weakCR T hUI (friedman_dp_implies_nep T hB hDP)

/-! ### Part 3: Reflection Bridge to `InternalCR` and Soundness Converse -/

private theorem dp_friedman_refl_implies_internalCR (T : ArithTheory)
    (hUI : HasUnivInst T) (hB : HasFriedmanBound T) (hRefl : HasSearchReflection T)
    (hDP : DP T) : InternalCR T := by
  intro φ hprov
  obtain ⟨f, hleast, _⟩ := dp_friedman_implies_weakCR T hUI hB hDP φ hprov
  obtain ⟨c, hceval, hcprov⟩ := hRefl φ f hleast
  refine ⟨c, ?_, hcprov⟩
  intro m
  rw [hceval m]
  exact hleast m

private theorem graphSound_internalCR_implies_weakCR (T : ArithTheory)
    (hSound : HasGraphSoundness T) (hICR : InternalCR T) : WeakCR T := by
  intro φ hprov
  obtain ⟨c, hleast, hcprov⟩ := hICR φ hprov
  exact ⟨T.evalFn c, hleast, hSound c φ hcprov⟩

/-! ### Part 4: Concrete Non-Degenerate Positive, Non-DP, and Separation Witnesses -/

private theorem toyCheck_or_false (allowGraph : Bool) (a b : ToyForm) :
    toyCheck allowGraph false (ToyForm.orF a b) = true →
      toyCheck allowGraph false a = true ∨ toyCheck allowGraph false b = true := by
  intro h
  change ((false && isAtomPair a b) || toyCheck allowGraph false a ||
    toyCheck allowGraph false b) = true at h
  cases ha : toyCheck allowGraph false a
  · cases hb : toyCheck allowGraph false b
    · rw [ha, hb] at h; cases h
    · exact Or.inr rfl
  · exact Or.inl rfl

private theorem mkToy_dp (allowGraph : Bool) : DP (mkToyTheory allowGraph false) := by
  intro α β ⟨p, hp⟩
  cases toyCheck_or_false allowGraph α β hp with
  | inl ha => exact Or.inl ⟨p, ha⟩
  | inr hb => exact Or.inr ⟨p, hb⟩

private theorem mkToy_univInst (allowGraph allowDisj : Bool) :
    HasUnivInst (mkToyTheory allowGraph allowDisj) := by
  intro φ m ⟨p, hp⟩
  cases φ with
  | addK c => exact ⟨p, rfl⟩
  | false2 => cases hp

private theorem mkToy_finDisj_eqK (allowGraph : Bool) (k : Nat) :
    ∀ n : Nat, k < n →
      toyCheck allowGraph false ((mkToyTheory allowGraph false).finDisj (ToyForm1.eqK k) n) = true
  | 0, hk => False.elim (Nat.not_lt_zero k hk)
  | 1, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst hk0
    rfl
  | n + 2, hk => by
    change ((false && isAtomPair _ _) ||
      toyCheck allowGraph false ((mkToyTheory allowGraph false).finDisj (ToyForm1.eqK k) (n + 1)) ||
      toyCheck allowGraph false (if n + 1 = k then ToyForm.tt else ToyForm.ff)) = true
    cases Nat.lt_or_ge k (n + 1) with
    | inl hkn =>
      rw [mkToy_finDisj_eqK allowGraph k (n + 1) hkn]
      rfl
    | inr hge =>
      have heq : n + 1 = k := Nat.le_antisymm hge (Nat.le_of_lt_succ hk)
      rw [if_pos heq]
      cases toyCheck allowGraph false ((mkToyTheory allowGraph false).finDisj (ToyForm1.eqK k) (n + 1)) <;> rfl

private theorem mkToy_friedmanBound (allowGraph : Bool) :
    HasFriedmanBound (mkToyTheory allowGraph false) := by
  intro ψ ⟨p, hp⟩
  cases ψ with
  | eqK k => exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ⟨p, mkToy_finDisj_eqK allowGraph k (k + 1) (Nat.lt_succ_self k)⟩⟩
  | false1 => cases hp

private theorem thFull_searchReflection : HasSearchReflection thFull := by
  intro φ f hleast
  cases φ with
  | addK c =>
    refine ⟨c, ?_, ⟨0, by change (true && decide (c = c)) = true; rw [decide_eq_true rfl]; rfl⟩⟩
    intro m
    obtain ⟨code, hval, hprf, _⟩ := hleast m
    change toyCheck true false (if (unpairStep code).1 = m + c then ToyForm.tt else ToyForm.ff) = true at hprf
    cases Nat.decEq (unpairStep code).1 (m + c) with
    | isTrue heq => rw [← hval, heq]; rfl
    | isFalse hne => rw [if_neg hne] at hprf; cases hprf
  | false2 =>
    obtain ⟨code, _, hprf, _⟩ := hleast 0
    cases hprf

private theorem thNoDP_not_dp : ¬ DP thNoDP := by
  intro hDP
  have hprov : thNoDP.Prov (ToyForm.orF ToyForm.atomA ToyForm.atomB) := ⟨0, rfl⟩
  cases hDP ToyForm.atomA ToyForm.atomB hprov with
  | inl ha => obtain ⟨_, h⟩ := ha; cases h
  | inr hb => obtain ⟨_, h⟩ := hb; cases h

private theorem thDPNotInternalCR_not_internalCR : ¬ InternalCR thDPNotInternalCR := by
  intro hICR
  obtain ⟨c, _, ⟨_, hprf⟩⟩ := hICR (ToyForm2.addK 0) ⟨0, rfl⟩
  cases hprf

private theorem thFull_part :
    thFull.Prov ToyForm.tt ∧ ¬ thFull.Prov ToyForm.ff ∧
    HasUnivInst thFull ∧ HasFriedmanBound thFull ∧ HasSearchReflection thFull ∧
    DP thFull ∧ NEP thFull ∧ WeakCR thFull ∧ InternalCR thFull := by
  have hUI := mkToy_univInst true false
  have hB := mkToy_friedmanBound true
  have hR := thFull_searchReflection
  have hDP := mkToy_dp true
  have hNEP := friedman_dp_implies_nep thFull hB hDP
  have hWCR := nep_implies_weakCR thFull hUI hNEP
  have hICR := dp_friedman_refl_implies_internalCR thFull hUI hB hR hDP
  have htt : thFull.Prov ToyForm.tt := ⟨0, rfl⟩
  have hff : ¬ thFull.Prov ToyForm.ff := fun ⟨_, h⟩ => by cases h
  exact ⟨htt, hff, hUI, hB, hR, hDP, hNEP, hWCR, hICR⟩

private theorem thNoDP_part :
    thNoDP.Prov ToyForm.tt ∧ ¬ thNoDP.Prov ToyForm.ff ∧ ¬ DP thNoDP := by
  have htt : thNoDP.Prov ToyForm.tt := ⟨0, rfl⟩
  have hff : ¬ thNoDP.Prov ToyForm.ff := fun ⟨_, h⟩ => by cases h
  exact ⟨htt, hff, thNoDP_not_dp⟩

private theorem thDPNotInternalCR_part :
    thDPNotInternalCR.Prov ToyForm.tt ∧ ¬ thDPNotInternalCR.Prov ToyForm.ff ∧
    HasUnivInst thDPNotInternalCR ∧ HasFriedmanBound thDPNotInternalCR ∧
    DP thDPNotInternalCR ∧ NEP thDPNotInternalCR ∧ WeakCR thDPNotInternalCR ∧
    ¬ InternalCR thDPNotInternalCR := by
  have htt : thDPNotInternalCR.Prov ToyForm.tt := ⟨0, rfl⟩
  have hff : ¬ thDPNotInternalCR.Prov ToyForm.ff := fun ⟨_, h⟩ => by cases h
  have hUI := mkToy_univInst false false
  have hB := mkToy_friedmanBound false
  have hDP := mkToy_dp false
  have hNEP := friedman_dp_implies_nep thDPNotInternalCR hB hDP
  have hWCR := nep_implies_weakCR thDPNotInternalCR hUI hNEP
  exact ⟨htt, hff, hUI, hB, hDP, hNEP, hWCR, thDPNotInternalCR_not_internalCR⟩

end OMA.S_mo_485315

theorem OMA.solution : type_of% @OMA.S_mo_485315.main :=
  ⟨⟨OMA.S_mo_485315.dp_finDisj, OMA.S_mo_485315.friedman_dp_implies_nep⟩,
   ⟨OMA.S_mo_485315.nep_implies_weakCR, OMA.S_mo_485315.dp_friedman_implies_weakCR⟩,
   ⟨OMA.S_mo_485315.dp_friedman_refl_implies_internalCR,
    OMA.S_mo_485315.graphSound_internalCR_implies_weakCR⟩,
   ⟨OMA.S_mo_485315.thFull_part,
    OMA.S_mo_485315.thNoDP_part,
    OMA.S_mo_485315.thDPNotInternalCR_part⟩⟩
