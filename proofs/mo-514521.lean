import OMAStatements.S_mo_514521

namespace OMA.P_mo_514521

open OMA.S_mo_514521

private def pairCodeNat (a b : Nat) : Nat :=
  let x := min a b
  let y := max a b
  x * 5 + y - x * (x + 1) / 2

private def pairDecode (p : Nat) : Nat × Nat :=
  match p with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (0, 3)
  | 4 => (0, 4)
  | 5 => (1, 1)
  | 6 => (1, 2)
  | 7 => (1, 3)
  | 8 => (1, 4)
  | 9 => (2, 2)
  | 10 => (2, 3)
  | 11 => (2, 4)
  | 12 => (3, 3)
  | 13 => (3, 4)
  | _ => (4, 4)

private def nwRow (p1 : Nat) : Nat :=
  match p1 with
  | 0 => 1152921504606846975
  | 1 => 1152745582745419088
  | 2 => 1107885508332946928
  | 3 => 1152921504439029968
  | 4 => 1152921501921828608
  | 5 => 432169642366099280
  | 6 => 1152921504605802448
  | 7 => 1152921504605851888
  | 8 => 1152921504605863680
  | 9 => 1105070758565971280
  | 10 => 1152921504606781680
  | 11 => 1152921504606784768
  | 12 => 1152920817243607280
  | 13 => 1152921504606711808
  | _ => 1152921501911348480

private def nlRow (p1 : Nat) : Nat :=
  match p1 with
  | 0 => 0
  | 1 => 284852676431134719
  | 2 => 1149543804873735999
  | 3 => 288229551517204479
  | 4 => 1152920679960540159
  | _ => 1152921504606846975

private def bitIdx (p2 : Nat) (mu ou : Bool) : Nat :=
  p2 * 4 + (if mu then 2 else 0) + (if ou then 1 else 0)

private def inNW (p1 p2 : Nat) (mu ou : Bool) : Bool :=
  Nat.testBit (nwRow p1) (bitIdx p2 mu ou)

private def inNL (p1 p2 : Nat) (mu ou : Bool) : Bool :=
  Nat.testBit (nlRow p1) (bitIdx p2 mu ou)

private def checkNWAttack (p1 p2 : Nat) (_mu ou : Bool) : Bool :=
  let (a, b) := pairDecode p1
  let (c, d) := pairDecode p2
  let ok (x y z : Nat) : Bool :=
    if x == 0 || y == 0 then true
    else inNL (pairCodeNat ((y + x) % 5) z) p1 ou false
  ok a c d && ok a d c && ok b c d && ok b d c

private def checkNWSpecial (p1 p2 : Nat) (mu ou : Bool) : Bool :=
  if mu then true
  else
    let (a, b) := pairDecode p1
    let tot := (a + b) % 5
    let ok (nc : Nat) : Bool :=
      let nd := (tot + 5 - nc) % 5
      if (nc == a && nd == b) || (nc == b && nd == a) then true
      else inNL p2 (pairCodeNat nc nd) ou true
    ok 0 && ok 1 && ok 2 && ok 3 && ok 4

private def checkNWOne (p1 p2 : Nat) (mu ou : Bool) : Bool :=
  if !inNW p1 p2 mu ou then true
  else if p1 == 0 then true
  else if p2 == 0 then false
  else checkNWAttack p1 p2 mu ou && checkNWSpecial p1 p2 mu ou

private def existsNLAttack (p1 p2 : Nat) (ou : Bool) : Bool :=
  let (a, b) := pairDecode p1
  let (c, d) := pairDecode p2
  let hitOk (x y z : Nat) : Bool :=
    x != 0 && y != 0 && inNW (pairCodeNat ((y + x) % 5) z) p1 ou false
  hitOk a c d || hitOk a d c || hitOk b c d || hitOk b d c

private def existsNLSpecial (p1 p2 : Nat) (mu ou : Bool) : Bool :=
  if mu then false
  else
    let (a, b) := pairDecode p1
    let tot := (a + b) % 5
    let ok (nc : Nat) : Bool :=
      let nd := (tot + 5 - nc) % 5
      !((nc == a && nd == b) || (nc == b && nd == a)) &&
        inNW p2 (pairCodeNat nc nd) ou true
    ok 0 || ok 1 || ok 2 || ok 3 || ok 4

private def checkNLOne (p1 p2 : Nat) (mu ou : Bool) : Bool :=
  if !inNL p1 p2 mu ou then true
  else if p1 == 0 then false
  else if p2 == 0 then true
  else existsNLAttack p1 p2 ou || existsNLSpecial p1 p2 mu ou

private def checkAll (f : Nat → Nat → Bool → Bool → Bool) : Bool :=
  (List.range 15).all fun p1 =>
    (List.range 15).all fun p2 =>
      f p1 p2 false false && f p1 p2 false true &&
      f p1 p2 true false && f p1 p2 true true

private lemma checkAll_true_iff (f : Nat → Nat → Bool → Bool → Bool)
    (h : checkAll f = true) :
    ∀ p1 < 15, ∀ p2 < 15, ∀ mu ou : Bool, f p1 p2 mu ou = true := by
  intro p1 hp1 p2 hp2 mu ou
  unfold checkAll at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h1 := h p1 hp1 p2 hp2
  cases mu <;> cases ou
  · exact h1.1.1.1
  · exact h1.1.1.2
  · exact h1.1.2
  · exact h1.2

private lemma checkNW_all : checkAll checkNWOne = true := by decide

private lemma checkNL_all : checkAll checkNLOne = true := by decide

private lemma pairCodeNat_lt (a b : ZMod 5) : pairCodeNat a.val b.val < 15 := by
  have ha : a.val < 5 := a.val_lt
  have hb : b.val < 5 := b.val_lt
  generalize a.val = x at ha ⊢
  generalize b.val = y at hb ⊢
  interval_cases x <;> interval_cases y <;> decide

private lemma pairDecode_pairCodeNat (a b : ZMod 5) :
    (pairDecode (pairCodeNat a.val b.val) = (a.val, b.val)) ∨
    (pairDecode (pairCodeNat a.val b.val) = (b.val, a.val)) := by
  have ha : a.val < 5 := a.val_lt
  have hb : b.val < 5 := b.val_lt
  generalize a.val = x at ha ⊢
  generalize b.val = y at hb ⊢
  interval_cases x <;> interval_cases y <;> decide

private lemma pairCodeNat_eq_zero_iff (a b : ZMod 5) :
    pairCodeNat a.val b.val = 0 ↔ (a, b) = (0, 0) := by
  constructor
  · intro h
    have hd := pairDecode_pairCodeNat a b
    rw [h] at hd
    simp only [pairDecode, Prod.mk.injEq] at hd
    have ha : a.val = 0 := by rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    have hb : b.val = 0 := by rcases hd with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    ext
    · exact (ZMod.val_eq_zero a).mp ha
    · exact (ZMod.val_eq_zero b).mp hb
  · intro h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    decide

private lemma pairCodeNat_comm (x y : Nat) : pairCodeNat x y = pairCodeNat y x := by
  unfold pairCodeNat
  rw [min_comm, max_comm]

private lemma zmod_add_val (x y : ZMod 5) : (x + y).val = (x.val + y.val) % 5 :=
  ZMod.val_add x y

private lemma pair_set_eq_iff (a b c d : ZMod 5) :
    ({c, d} : Set (ZMod 5)) = {a, b} ↔ (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  constructor
  · intro h
    have hc : c ∈ ({a, b} : Set (ZMod 5)) := by rw [← h]; exact Or.inl rfl
    have hd : d ∈ ({a, b} : Set (ZMod 5)) := by rw [← h]; exact Or.inr rfl
    have ha : a ∈ ({c, d} : Set (ZMod 5)) := by rw [h]; exact Or.inl rfl
    have hb : b ∈ ({c, d} : Set (ZMod 5)) := by rw [h]; exact Or.inr rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hd ha hb
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · rcases hb with rfl | rfl <;> simp
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases ha with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Set.pair_comm _ _

private def posNW (p : Pos) : Bool :=
  inNW (pairCodeNat p.mover.1.val p.mover.2.val) (pairCodeNat p.other.1.val p.other.2.val)
    p.moverUsedSpecial p.otherUsedSpecial

private def posNL (p : Pos) : Bool :=
  inNL (pairCodeNat p.mover.1.val p.mover.2.val) (pairCodeNat p.other.1.val p.other.2.val)
    p.moverUsedSpecial p.otherUsedSpecial

private lemma posNW_other_ne_zero {p : Pos} (hnw : posNW p = true)
    (hm : p.mover ≠ (0, 0)) : p.other ≠ (0, 0) := by
  have hchk := checkAll_true_iff checkNWOne checkNW_all
    _ (pairCodeNat_lt p.mover.1 p.mover.2)
    _ (pairCodeNat_lt p.other.1 p.other.2)
    p.moverUsedSpecial p.otherUsedSpecial
  unfold posNW at hnw
  unfold checkNWOne at hchk
  rw [hnw] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hp1 : pairCodeNat p.mover.1.val p.mover.2.val ≠ 0 :=
    mt (pairCodeNat_eq_zero_iff p.mover.1 p.mover.2).mp hm
  intro ho
  have hp2 : pairCodeNat p.other.1.val p.other.2.val = 0 :=
    (pairCodeNat_eq_zero_iff p.other.1 p.other.2).mpr ho
  simp [hp1, hp2] at hchk

private lemma posNL_mover_ne_zero {p : Pos} (hnl : posNL p = true) : p.mover ≠ (0, 0) := by
  have hchk := checkAll_true_iff checkNLOne checkNL_all
    _ (pairCodeNat_lt p.mover.1 p.mover.2)
    _ (pairCodeNat_lt p.other.1 p.other.2)
    p.moverUsedSpecial p.otherUsedSpecial
  unfold posNL at hnl
  unfold checkNLOne at hchk
  rw [hnl] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  intro hm
  have hp1 : pairCodeNat p.mover.1.val p.mover.2.val = 0 :=
    (pairCodeNat_eq_zero_iff p.mover.1 p.mover.2).mpr hm
  simp [hp1] at hchk

private lemma posNW_move_posNL {p q : Pos} (hnw : posNW p = true) (hm : Move p q) :
    posNL q = true := by
  have hchk := checkAll_true_iff checkNWOne checkNW_all
    _ (pairCodeNat_lt p.mover.1 p.mover.2)
    _ (pairCodeNat_lt p.other.1 p.other.2)
    p.moverUsedSpecial p.otherUsedSpecial
  unfold posNW at hnw
  unfold checkNWOne at hchk
  rw [hnw] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  cases hm with
  | attack i j hno hi hj =>
    have hp1 : pairCodeNat p.mover.1.val p.mover.2.val ≠ 0 := by
      intro h0
      exact hno (Or.inl ((pairCodeNat_eq_zero_iff _ _).mp h0))
    have hp2 : pairCodeNat p.other.1.val p.other.2.val ≠ 0 := by
      intro h0
      exact hno (Or.inr ((pairCodeNat_eq_zero_iff _ _).mp h0))
    simp only [beq_iff_eq, hp1, hp2, ↓reduceIte, Bool.and_eq_true] at hchk
    have hatk := hchk.1
    unfold checkNWAttack at hatk
    have hd1 := pairDecode_pairCodeNat p.mover.1 p.mover.2
    have hd2 := pairDecode_pairCodeNat p.other.1 p.other.2
    have hi' : (hand p.mover i).val ≠ 0 := fun h0 => hi ((ZMod.val_eq_zero _).mp h0)
    have hj' : (hand p.other j).val ≠ 0 := fun h0 => hj ((ZMod.val_eq_zero _).mp h0)
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
    all_goals
      rw [h1, h2] at hatk
      simp only [Bool.and_eq_true] at hatk
      fin_cases i <;> fin_cases j <;>
        simp only [hand, hit, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff] at hi' hj' ⊢
      all_goals
        unfold posNL
        simp only [zmod_add_val]
        try rw [pairCodeNat_comm p.other.1.val ((p.other.2.val + p.mover.1.val) % 5)]
        try rw [pairCodeNat_comm p.other.1.val ((p.other.2.val + p.mover.2.val) % 5)]
        first
        | (have := hatk.1.1.1; simp [hi', hj'] at this; exact this)
        | (have := hatk.1.1.2; simp [hi', hj'] at this; exact this)
        | (have := hatk.1.2; simp [hi', hj'] at this; exact this)
        | (have := hatk.2; simp [hi', hj'] at this; exact this)
  | special c d hno hmu hsum hneq =>
    have hp1 : pairCodeNat p.mover.1.val p.mover.2.val ≠ 0 := by
      intro h0
      exact hno (Or.inl ((pairCodeNat_eq_zero_iff _ _).mp h0))
    have hp2 : pairCodeNat p.other.1.val p.other.2.val ≠ 0 := by
      intro h0
      exact hno (Or.inr ((pairCodeNat_eq_zero_iff _ _).mp h0))
    simp only [beq_iff_eq, hp1, hp2, ↓reduceIte, Bool.and_eq_true] at hchk
    have hsp := hchk.2
    unfold checkNWSpecial at hsp
    rw [hmu] at hsp
    simp only [Bool.false_eq_true, ↓reduceIte] at hsp
    have hneq' : ¬ ((c = p.mover.1 ∧ d = p.mover.2) ∨ (c = p.mover.2 ∧ d = p.mover.1)) :=
      fun h => hneq ((pair_set_eq_iff _ _ _ _).mpr h)
    have hsum_val : (c.val + d.val) % 5 = (p.mover.1.val + p.mover.2.val) % 5 := by
      rw [← zmod_add_val, ← zmod_add_val, hsum]
    have hd_eq : d.val = ((p.mover.1.val + p.mover.2.val) % 5 + 5 - c.val) % 5 := by
      have hc5 := c.val_lt; have hd5 := d.val_lt; omega
    have hneq_val : ¬ ((c.val = p.mover.1.val ∧ d.val = p.mover.2.val) ∨
        (c.val = p.mover.2.val ∧ d.val = p.mover.1.val)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hneq' (Or.inl ⟨ZMod.val_injective 5 h1, ZMod.val_injective 5 h2⟩)
      · exact hneq' (Or.inr ⟨ZMod.val_injective 5 h1, ZMod.val_injective 5 h2⟩)
    have hd1 := pairDecode_pairCodeNat p.mover.1 p.mover.2
    unfold posNL
    have hc5 := c.val_lt
    rcases hd1 with h1 | h1
    · rw [h1] at hsp
      simp only [Bool.and_eq_true] at hsp
      have hc_ok : inNL (pairCodeNat p.other.1.val p.other.2.val)
          (pairCodeNat c.val (((p.mover.1.val + p.mover.2.val) % 5 + 5 - c.val) % 5))
          p.otherUsedSpecial true = true := by
        have hnc : ¬ ((c.val = p.mover.1.val ∧
              ((p.mover.1.val + p.mover.2.val) % 5 + 5 - c.val) % 5 = p.mover.2.val) ∨
            (c.val = p.mover.2.val ∧
              ((p.mover.1.val + p.mover.2.val) % 5 + 5 - c.val) % 5 = p.mover.1.val)) := by
          rwa [← hd_eq]
        generalize hcv : c.val = cv at hc5 hnc ⊢
        interval_cases cv
        · have h := hsp.1.1.1.1; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
        · have h := hsp.1.1.1.2; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
        · have h := hsp.1.1.2; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
        · have h := hsp.1.2; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
        · have h := hsp.2; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
      simpa [← hd_eq] using hc_ok
    · rw [h1] at hsp
      simp only [Bool.and_eq_true] at hsp
      have hcomm : (p.mover.2.val + p.mover.1.val) % 5 = (p.mover.1.val + p.mover.2.val) % 5 := by
        rw [Nat.add_comm]
      have hd_eq2 : d.val = ((p.mover.2.val + p.mover.1.val) % 5 + 5 - c.val) % 5 := by
        rw [hcomm]; exact hd_eq
      have hc_ok : inNL (pairCodeNat p.other.1.val p.other.2.val)
          (pairCodeNat c.val (((p.mover.2.val + p.mover.1.val) % 5 + 5 - c.val) % 5))
          p.otherUsedSpecial true = true := by
        have hnc : ¬ ((c.val = p.mover.2.val ∧
              ((p.mover.2.val + p.mover.1.val) % 5 + 5 - c.val) % 5 = p.mover.1.val) ∨
            (c.val = p.mover.1.val ∧
              ((p.mover.2.val + p.mover.1.val) % 5 + 5 - c.val) % 5 = p.mover.2.val)) := by
          rw [← hd_eq2]
          exact fun h => hneq_val h.symm
        generalize hcv : c.val = cv at hc5 hnc ⊢
        interval_cases cv
        · have h := hsp.1.1.1.1; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
        · have h := hsp.1.1.1.2; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
        · have h := hsp.1.1.2; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
        · have h := hsp.1.2; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
        · have h := hsp.2; split_ifs at h with hc
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact hnc hc
          · exact h
      simpa [← hd_eq2] using hc_ok

private lemma posNL_exists_move_posNW {p : Pos} (hnl : posNL p = true) (hno : ¬ p.over) :
    ∃ q, Move p q ∧ posNW q = true := by
  have hchk := checkAll_true_iff checkNLOne checkNL_all
    _ (pairCodeNat_lt p.mover.1 p.mover.2)
    _ (pairCodeNat_lt p.other.1 p.other.2)
    p.moverUsedSpecial p.otherUsedSpecial
  unfold posNL at hnl
  unfold checkNLOne at hchk
  rw [hnl] at hchk
  have hp1 : pairCodeNat p.mover.1.val p.mover.2.val ≠ 0 := by
    intro h0; exact hno (Or.inl ((pairCodeNat_eq_zero_iff _ _).mp h0))
  have hp2 : pairCodeNat p.other.1.val p.other.2.val ≠ 0 := by
    intro h0; exact hno (Or.inr ((pairCodeNat_eq_zero_iff _ _).mp h0))
  simp only [Bool.not_true, Bool.false_eq_true, beq_iff_eq, hp1, hp2, ↓reduceIte,
    Bool.or_eq_true] at hchk
  have hd1 := pairDecode_pairCodeNat p.mover.1 p.mover.2
  have hd2 := pairDecode_pairCodeNat p.other.1 p.other.2
  rcases hchk with hatk | hsp
  · unfold existsNLAttack at hatk
    have mkAtk : ∀ (i j : Fin 2),
        (hand p.mover i).val ≠ 0 → (hand p.other j).val ≠ 0 →
        inNW (pairCodeNat (((hand p.other j).val + (hand p.mover i).val) % 5)
            (hand p.other (if j = 0 then 1 else 0)).val)
          (pairCodeNat p.mover.1.val p.mover.2.val) p.otherUsedSpecial false = true →
        ∃ q, Move p q ∧ posNW q = true := by
      intro i j hi hj hok
      have hi' : hand p.mover i ≠ 0 := fun h => hi (by simp [h])
      have hj' : hand p.other j ≠ 0 := fun h => hj (by simp [h])
      refine ⟨⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩,
        Move.attack p i j hno hi' hj', ?_⟩
      unfold posNW
      fin_cases j
      · simpa [hit, hand, zmod_add_val] using hok
      · simpa [hit, hand, zmod_add_val, pairCodeNat_comm] using hok
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
    all_goals
      rw [h1, h2] at hatk
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hatk
      rcases hatk with (((⟨⟨h_a, h_b⟩, h_c⟩ | ⟨⟨h_a, h_b⟩, h_c⟩) | ⟨⟨h_a, h_b⟩, h_c⟩) | ⟨⟨h_a, h_b⟩, h_c⟩)
      all_goals
        first
        | exact mkAtk 0 0 h_a h_b h_c
        | exact mkAtk 0 1 h_a h_b h_c
        | exact mkAtk 1 0 h_a h_b h_c
        | exact mkAtk 1 1 h_a h_b h_c
  · unfold existsNLSpecial at hsp
    have hmu : p.moverUsedSpecial = false := by
      cases h : p.moverUsedSpecial
      · rfl
      · simp [h] at hsp
    rw [hmu] at hsp
    simp only [Bool.false_eq_true, ↓reduceIte] at hsp
    have mkSp : ∀ (nc : Nat), nc < 5 →
        let nd := ((p.mover.1.val + p.mover.2.val) % 5 + 5 - nc) % 5
        ¬ ((nc = p.mover.1.val ∧ nd = p.mover.2.val) ∨
           (nc = p.mover.2.val ∧ nd = p.mover.1.val)) →
        inNW (pairCodeNat p.other.1.val p.other.2.val) (pairCodeNat nc nd)
          p.otherUsedSpecial true = true →
        ∃ q, Move p q ∧ posNW q = true := by
      intro nc hnc nd hneq_v hok
      let c : ZMod 5 := (nc : ZMod 5)
      let d : ZMod 5 := (nd : ZMod 5)
      have hc_val : c.val = nc := ZMod.val_natCast_of_lt hnc
      have hnd5 : nd < 5 := Nat.mod_lt _ (by decide)
      have hd_val : d.val = nd := ZMod.val_natCast_of_lt hnd5
      have hsum : c + d = p.mover.1 + p.mover.2 := by
        apply ZMod.val_injective 5
        rw [zmod_add_val, zmod_add_val, hc_val, hd_val]
        dsimp [nd]
        omega
      have hneq : ({c, d} : Set (ZMod 5)) ≠ {p.mover.1, p.mover.2} := by
        intro heq
        rcases (pair_set_eq_iff _ _ _ _).mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hneq_v (Or.inl ⟨by rw [← hc_val, h1], by rw [← hd_val, h2]⟩)
        · exact hneq_v (Or.inr ⟨by rw [← hc_val, h1], by rw [← hd_val, h2]⟩)
      refine ⟨⟨p.other, (c, d), p.otherUsedSpecial, true⟩,
        Move.special p c d hno hmu hsum hneq, ?_⟩
      unfold posNW
      simpa [hc_val, hd_val] using hok
    rcases hd1 with h1 | h1
    · rw [h1] at hsp
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hsp
      have toNeg : ∀ (nc nd : Nat),
          ((nc ≠ p.mover.1.val ∨ nd ≠ p.mover.2.val) ∧
           (nc ≠ p.mover.2.val ∨ nd ≠ p.mover.1.val)) →
          ¬ ((nc = p.mover.1.val ∧ nd = p.mover.2.val) ∨
             (nc = p.mover.2.val ∧ nd = p.mover.1.val)) := by
        intro nc nd h
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases h.1 with h' | h' <;> exact h' rfl
        · rcases h.2 with h' | h' <;> exact h' rfl
      rcases hsp with (((⟨hn, ho⟩ | ⟨hn, ho⟩) | ⟨hn, ho⟩) | ⟨hn, ho⟩) | ⟨hn, ho⟩
      · exact mkSp 0 (by decide) (toNeg _ _ hn) ho
      · exact mkSp 1 (by decide) (toNeg _ _ hn) ho
      · exact mkSp 2 (by decide) (toNeg _ _ hn) ho
      · exact mkSp 3 (by decide) (toNeg _ _ hn) ho
      · exact mkSp 4 (by decide) (toNeg _ _ hn) ho
    · rw [h1] at hsp
      have hcomm : (p.mover.2.val + p.mover.1.val) % 5 = (p.mover.1.val + p.mover.2.val) % 5 := by
        rw [Nat.add_comm]
      simp only [hcomm, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hsp
      have toNeg : ∀ (nc nd : Nat),
          ((nc ≠ p.mover.2.val ∨ nd ≠ p.mover.1.val) ∧
           (nc ≠ p.mover.1.val ∨ nd ≠ p.mover.2.val)) →
          ¬ ((nc = p.mover.1.val ∧ nd = p.mover.2.val) ∨
             (nc = p.mover.2.val ∧ nd = p.mover.1.val)) := by
        intro nc nd h
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases h.2 with h' | h' <;> exact h' rfl
        · rcases h.1 with h' | h' <;> exact h' rfl
      rcases hsp with (((⟨hn, ho⟩ | ⟨hn, ho⟩) | ⟨hn, ho⟩) | ⟨hn, ho⟩) | ⟨hn, ho⟩
      · exact mkSp 0 (by decide) (toNeg _ _ hn) ho
      · exact mkSp 1 (by decide) (toNeg _ _ hn) ho
      · exact mkSp 2 (by decide) (toNeg _ _ hn) ho
      · exact mkSp 3 (by decide) (toNeg _ _ hn) ho
      · exact mkSp 4 (by decide) (toNeg _ _ hn) ho

private lemma forced_contradiction :
    ∀ {b : Bool} {p : Pos}, Forced b p →
      (b = true → posNW p = false) ∧ (b = false → posNL p = false) := by
  intro b p hf
  induction hf with
  | otherLost p ho hm =>
    refine ⟨fun _ => ?_, (fun h => by cases h)⟩
    cases hnw : posNW p
    · rfl
    · exact False.elim (posNW_other_ne_zero hnw hm ho)
  | moverLost p hm =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    cases hnl : posNL p
    · rfl
    · exact False.elim (posNL_mover_ne_zero hnl hm)
  | move p q hmq _ ih =>
    refine ⟨fun _ => ?_, (fun h => by cases h)⟩
    cases hnw : posNW p
    · rfl
    · have hnl := posNW_move_posNL hnw hmq
      have hfalse := ih.2 rfl
      rw [hnl] at hfalse
      cases hfalse
  | allMoves p hno _ ih =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    cases hnl : posNL p
    · rfl
    · obtain ⟨q, hmq, hnw⟩ := posNL_exists_move_posNW hnl hno
      have hfalse := (ih q hmq).1 rfl
      rw [hnw] at hfalse
      cases hfalse

private lemma posNW_start : posNW start = true := by decide

private lemma posNL_start : posNL start = true := by decide

end OMA.P_mo_514521

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514521.main) := by
  rintro (ht | hf)
  · have h1 := (OMA.P_mo_514521.forced_contradiction ht).1 rfl
    have h2 := OMA.P_mo_514521.posNW_start
    rw [h2] at h1
    cases h1
  · have h1 := (OMA.P_mo_514521.forced_contradiction hf).2 rfl
    have h2 := OMA.P_mo_514521.posNL_start
    rw [h2] at h1
    cases h1
