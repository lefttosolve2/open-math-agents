import OMAStatements.S_mo_85570

namespace OMA.P_mo_85570

open OMA.S_mo_85570

/-! ### Part 1: Exact state-space impossibility via Euclid's product + 1 -/

private def prodPos : List FSM → Nat
  | [] => 1
  | M :: rest => if M.S = 0 then prodPos rest else M.S * prodPos rest

private lemma prodPos_pos : ∀ G : List FSM, 0 < prodPos G
  | [] => Nat.zero_lt_one
  | M :: rest => by
    unfold prodPos
    split
    · exact prodPos_pos rest
    · rename_i hne
      exact Nat.mul_pos (Nat.pos_of_ne_zero hne) (prodPos_pos rest)

private lemma mem_dvd_prodPos : ∀ {G : List FSM} {M : FSM}, M ∈ G → 0 < M.S → M.S ∣ prodPos G
  | [], _, h, _ => nomatch h
  | A :: rest, M, h, hpos => by
    unfold prodPos
    cases h with
    | head _ =>
      have hne : A.S ≠ 0 := Nat.ne_of_gt hpos
      rw [if_neg hne]
      exact Nat.dvd_mul_right A.S (prodPos rest)
    | tail _ hmem =>
      split
      · exact mem_dvd_prodPos hmem hpos
      · exact Nat.dvd_trans (mem_dvd_prodPos hmem hpos) (Nat.dvd_mul_left _ _)

private lemma gcd_eq_one_of_dvd_pred {a P : Nat} (hdvd : a ∣ P) : Nat.gcd a (P + 1) = 1 := by
  have hd1 : Nat.gcd a (P + 1) ∣ P := Nat.dvd_trans (Nat.gcd_dvd_left a (P + 1)) hdvd
  have hd2 : Nat.gcd a (P + 1) ∣ P + 1 := Nat.gcd_dvd_right a (P + 1)
  have hd3 : Nat.gcd a (P + 1) ∣ (P + 1) - P := Nat.dvd_sub hd2 hd1
  rw [Nat.add_sub_cancel_left] at hd3
  exact Nat.eq_one_of_dvd_one hd3

private lemma buildable_state_inv {G : List FSM} {k : Nat} {M : FSM}
    (hb : BuildableWithCount G k M) : M.S = 0 ∨ Nat.gcd M.S (prodPos G + 1) = 1 := by
  induction hb with
  | base hmem =>
    rename_i A
    cases hA : A.S with
    | zero => exact Or.inl rfl
    | succ n =>
      right
      have hpos : 0 < A.S := by rw [hA]; exact Nat.zero_lt_succ n
      have hdvd := mem_dvd_prodPos hmem hpos
      rw [hA] at hdvd
      exact gcd_eq_one_of_dvd_pred hdvd
  | tensor _ _ ih₁ ih₂ =>
    rename_i M₁ M₂ _ _
    cases ih₁ with
    | inl h0 =>
      left
      change M₁.S * M₂.S = 0
      rw [h0, Nat.zero_mul]
    | inr hg₁ =>
      cases ih₂ with
      | inl h0 =>
        left
        change M₁.S * M₂.S = 0
        rw [h0, Nat.mul_zero]
      | inr hg₂ =>
        right
        exact Nat.Coprime.mul_left hg₁ hg₂
  | relabel _ _ ih => exact ih
  | join _ _ _ ih => exact ih

private lemma part1 (G : List FSM) :
    ∃ T : FSM, 2 ≤ T.S ∧ T.C = 1 ∧ ∀ M : FSM, Buildable G M → M.S ≠ T.S := by
  let P := prodPos G
  have hP : 0 < P := prodPos_pos G
  let T : FSM := { S := P + 1, C := 1, step := fun _ _ => none }
  refine ⟨T, Nat.succ_le_succ hP, rfl, ?_⟩
  intro M ⟨k, hk⟩ hEq
  cases buildable_state_inv hk with
  | inl h0 =>
    rw [hEq] at h0
    exact Nat.succ_ne_zero P h0
  | inr hg =>
    rw [hEq, Nat.gcd_self] at hg
    have hP0 : P = 0 := Nat.add_right_cancel hg
    exact Nat.ne_of_gt hP hP0

/-! ### Part 2: Exactness of bounded internal-loop detection via constructive pigeonhole -/

private lemma joinLoop_mono (M : FSM) (C : Nat) (hC : M.C = C + 2) :
    ∀ {k k' : Nat} {s : Fin M.S} {c : Fin (C + 2)} {res : Fin M.S × Fin C},
      k ≤ k' →
      joinLoop M C hC k s c = some res →
      joinLoop M C hC k' s c = some res
  | 0, _, _, _, _, _, h => nomatch h
  | k + 1, 0, _, _, _, hle, _ => False.elim (Nat.not_succ_le_zero k hle)
  | k + 1, k' + 1, s, c, res, hle, h => by
    unfold joinLoop at h ⊢
    cases hstep : M.step s ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hC.symm⟩ with
    | none => rw [hstep] at h; exact nomatch h
    | some sc =>
      rw [hstep] at h
      rcases sc with ⟨s', c'⟩
      dsimp only at h ⊢
      split at h
      · rename_i hlt
        rw [dif_pos hlt]
        exact h
      · rename_i hlt
        rw [dif_neg hlt]
        split at h
        · rename_i heq
          rw [if_pos heq]
          exact joinLoop_mono M C hC (Nat.le_of_succ_le_succ hle) h
        · rename_i heq
          rw [if_neg heq]
          exact joinLoop_mono M C hC (Nat.le_of_succ_le_succ hle) h

/-- Constructive search on `Fin n` for a decidable predicate. -/
private def findFin : ∀ (n : Nat) (P : Fin n → Bool),
    Option { i : Fin n // P i = true }
  | 0, _ => none
  | n + 1, P =>
    if h : P ⟨n, Nat.lt_succ_self n⟩ = true then
      some ⟨⟨n, Nat.lt_succ_self n⟩, h⟩
    else
      match findFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | none => none
      | some ⟨i, hi⟩ => some ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

private lemma findFin_none : ∀ (n : Nat) (P : Fin n → Bool),
    findFin n P = none → ∀ i : Fin n, P i ≠ true
  | 0, _, _, i => i.elim0
  | n + 1, P, hnone, i => by
    unfold findFin at hnone
    by_cases hlast : P ⟨n, Nat.lt_succ_self n⟩ = true
    · rw [dif_pos hlast] at hnone
      exact nomatch hnone
    · rw [dif_neg hlast] at hnone
      cases hrec : findFin n (fun j => P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | some r => rw [hrec] at hnone; exact nomatch hnone
      | none =>
        by_cases hi : i.val = n
        · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
          rw [heq]
          exact hlast
        · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hi
          exact findFin_none n (fun j => P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hrec ⟨i.val, hlt⟩

/-- Punch out a value `v : Fin (n + 1)` from `Fin (n + 1) \ {v}` into `Fin n`. -/
private def punchOut {n : Nat} (v x : Fin (n + 1)) (hne : x ≠ v) : Fin n :=
  if h : x.val < v.val then
    ⟨x.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ v.isLt)⟩
  else
    ⟨x.val - 1, by
      have hgt : v.val < x.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun heq => hne (Fin.ext heq.symm))
      have hpos : 0 < x.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      have hle : x.val ≤ n := Nat.le_of_lt_succ x.isLt
      exact Nat.lt_of_add_lt_add_right (n := 1) (by
        rw [Nat.sub_add_cancel hpos]
        exact Nat.lt_succ_of_le hle)⟩

private lemma punchOut_inj {n : Nat} {v x y : Fin (n + 1)}
    (hx : x ≠ v) (hy : y ≠ v) (heq : punchOut v x hx = punchOut v y hy) : x = y := by
  unfold punchOut at heq
  by_cases h1 : x.val < v.val <;> by_cases h2 : y.val < v.val
  · rw [dif_pos h1, dif_pos h2] at heq
    exact Fin.ext (congrArg (Fin.val : Fin n → Nat) heq)
  · rw [dif_pos h1, dif_neg h2] at heq
    have hval : x.val = y.val - 1 := congrArg Fin.val heq
    have hygt : v.val < y.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun h => hy (Fin.ext h.symm))
    have hyle : v.val ≤ y.val - 1 := Nat.le_sub_one_of_lt hygt
    rw [← hval] at hyle
    exact False.elim (Nat.not_lt_of_le hyle h1)
  · rw [dif_neg h1, dif_pos h2] at heq
    have hval : x.val - 1 = y.val := congrArg Fin.val heq
    have hxgt : v.val < x.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun h => hx (Fin.ext h.symm))
    have hxle : v.val ≤ x.val - 1 := Nat.le_sub_one_of_lt hxgt
    rw [hval] at hxle
    exact False.elim (Nat.not_lt_of_le hxle h2)
  · rw [dif_neg h1, dif_neg h2] at heq
    have hval : x.val - 1 = y.val - 1 := congrArg Fin.val heq
    have hxpos : 1 ≤ x.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun h => hx (Fin.ext h.symm)))
    have hypos : 1 ≤ y.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun h => hy (Fin.ext h.symm)))
    have hxy : x.val = y.val := by
      have := congrArg (· + 1) hval
      rw [Nat.sub_add_cancel hxpos, Nat.sub_add_cancel hypos] at this
      exact this
    exact Fin.ext hxy

/-- Pure constructive pigeonhole principle on `Fin n`. -/
private lemma pigeonhole : ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => (f ⟨0, Nat.zero_lt_succ 0⟩).elim0
  | n + 1, f => by
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let v : Fin (n + 1) := f last
    match hfind : findFin (n + 1) (fun i => decide (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = v)) with
    | some ⟨i, hi⟩ =>
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, ?_⟩
      exact of_decide_eq_true hi
    | none =>
      have hne : ∀ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ v := fun i heq =>
        findFin_none (n + 1) (fun j => decide (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = v)) hfind i
          (decide_eq_true heq)
      let g : Fin (n + 1) → Fin n := fun i =>
        punchOut v (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hne i)
      rcases pigeonhole n g with ⟨i, j, hij, hgeq⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      exact punchOut_inj (hne i) (hne j) hgeq

private def chanOf (C : Nat) (side : Bool) : Fin (C + 2) :=
  if side then ⟨C + 1, Nat.lt_succ_self (C + 1)⟩
  else ⟨C, Nat.lt_succ_of_lt (Nat.lt_succ_self C)⟩

private def stepConf (M : FSM) (C : Nat) (hC : M.C = C + 2)
    (s : Fin M.S) (c : Fin (C + 2)) : Option (Fin M.S × Bool) :=
  match M.step s ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hC.symm⟩ with
  | none => none
  | some (s', c') =>
    if c'.val < C then none
    else if c'.val = C then some (s', true)
    else some (s', false)

private def iterConf (M : FSM) (C : Nat) (hC : M.C = C + 2) :
    Nat → Fin M.S × Bool → Option (Fin M.S × Bool)
  | 0, x => some x
  | n + 1, x =>
    match iterConf M C hC n x with
    | none => none
    | some p => stepConf M C hC p.1 (chanOf C p.2)

private lemma iterConf_add (M : FSM) (C : Nat) (hC : M.C = C + 2) (x : Fin M.S × Bool) :
    ∀ m n : Nat,
      iterConf M C hC (m + n) x =
        match iterConf M C hC m x with
        | none => none
        | some p => iterConf M C hC n p
  | _, 0 => by
    rw [Nat.add_zero]
    cases iterConf M C hC _ x <;> rfl
  | m, n + 1 => by
    rw [← Nat.add_assoc]
    change (match iterConf M C hC (m + n) x with
      | none => none
      | some p => stepConf M C hC p.1 (chanOf C p.2)) = _
    rw [iterConf_add M C hC x m n]
    cases iterConf M C hC m x with
    | none => rfl
    | some p => rfl

private lemma iterConf_one (M : FSM) (C : Nat) (hC : M.C = C + 2) (x : Fin M.S × Bool) :
    iterConf M C hC 1 x = stepConf M C hC x.1 (chanOf C x.2) := rfl

private lemma iterConf_none_le_agree (M : FSM) (C : Nat) (hC : M.C = C + 2) :
    ∀ (t : Nat) (s : Fin M.S) (side : Bool) (k₁ k₂ : Nat),
      t ≤ k₁ → t ≤ k₂ →
      iterConf M C hC t (s, side) = none →
      joinLoop M C hC k₁ s (chanOf C side) = joinLoop M C hC k₂ s (chanOf C side)
  | 0, _, _, _, _, _, _, h => nomatch h
  | t + 1, s, side, 0, _, h1, _, _ => False.elim (Nat.not_succ_le_zero t h1)
  | t + 1, s, side, _, 0, _, h2, _ => False.elim (Nat.not_succ_le_zero t h2)
  | t + 1, s, side, k₁ + 1, k₂ + 1, h1, h2, hnone => by
    have hstep_eq : iterConf M C hC (1 + t) (s, side) = none := by
      rw [Nat.add_comm]
      exact hnone
    rw [iterConf_add, iterConf_one] at hstep_eq
    unfold joinLoop
    unfold stepConf at hstep_eq
    cases hst : M.step s ⟨(chanOf C side).val, Nat.lt_of_lt_of_eq (chanOf C side).isLt hC.symm⟩ with
    | none => rfl
    | some sc =>
      rw [hst] at hstep_eq
      rcases sc with ⟨s', c'⟩
      dsimp only at hstep_eq ⊢
      by_cases hlt : c'.val < C
      · rw [dif_pos hlt, dif_pos hlt]
      · rw [dif_neg hlt, dif_neg hlt]
        rw [if_neg hlt] at hstep_eq
        by_cases heq : c'.val = C
        · rw [if_pos heq, if_pos heq]
          rw [if_pos heq] at hstep_eq
          exact iterConf_none_le_agree M C hC t s' true k₁ k₂
            (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2) hstep_eq
        · rw [if_neg heq, if_neg heq]
          rw [if_neg heq] at hstep_eq
          exact iterConf_none_le_agree M C hC t s' false k₁ k₂
            (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2) hstep_eq

private lemma iterConf_some_implies_joinLoop_none_of_periodic (M : FSM) (C : Nat) (hC : M.C = C + 2)
    (x : Fin M.S × Bool) (i d : Nat) (hd : 0 < d) (p : Fin M.S × Bool)
    (hi : iterConf M C hC i x = some p) (hj : iterConf M C hC (i + d) x = some p) :
    ∀ k : Nat, iterConf M C hC k x ≠ none := by
  have hper : ∀ m : Nat, iterConf M C hC (i + m) x = iterConf M C hC (i + d + m) x := by
    intro m
    rw [iterConf_add, hi, iterConf_add, hj]
  have hge : ∀ n : Nat, iterConf M C hC (i + n) x ≠ none := by
    intro n
    refine Nat.strongRecOn (motive := fun n => iterConf M C hC (i + n) x ≠ none) n ?_
    intro n ih
    by_cases hlt : n < d
    · intro hnone
      have hstep : iterConf M C hC (i + d) x = none := by
        have hadd : i + d = (i + n) + (d - n) := by
          rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        rw [hadd, iterConf_add, hnone]
      rw [hj] at hstep
      exact nomatch hstep
    · have hle : d ≤ n := Nat.le_of_not_lt hlt
      have hsub : n - d < n := Nat.sub_lt (Nat.lt_of_lt_of_le hd hle) hd
      have heq : i + n = i + d + (n - d) := by
        rw [Nat.add_assoc, Nat.add_sub_of_le hle]
      rw [heq, ← hper (n - d)]
      exact ih (n - d) hsub
  intro k hnone
  by_cases hk : k < i
  · have hstep : iterConf M C hC i x = none := by
      have hadd : i = k + (i - k) := (Nat.add_sub_of_le (Nat.le_of_lt hk)).symm
      rw [hadd, iterConf_add, hnone]
    rw [hi] at hstep
    exact nomatch hstep
  · have hle : i ≤ k := Nat.le_of_not_lt hk
    have heq : k = i + (k - i) := (Nat.add_sub_of_le hle).symm
    rw [heq] at hnone
    exact hge (k - i) hnone

private lemma iterConf_all_some_implies_joinLoop_none (M : FSM) (C : Nat) (hC : M.C = C + 2) :
    ∀ (k : Nat) (s : Fin M.S) (side : Bool),
      (∀ t : Nat, iterConf M C hC t (s, side) ≠ none) →
      joinLoop M C hC k s (chanOf C side) = none
  | 0, _, _, _ => rfl
  | k + 1, s, side, hall => by
    have h1 := hall 1
    rw [iterConf_one] at h1
    unfold stepConf at h1
    unfold joinLoop
    cases hst : M.step s ⟨(chanOf C side).val, Nat.lt_of_lt_of_eq (chanOf C side).isLt hC.symm⟩ with
    | none => rfl
    | some sc =>
      rw [hst] at h1
      rcases sc with ⟨s', c'⟩
      dsimp only at h1 ⊢
      by_cases hlt : c'.val < C
      · rw [if_pos hlt] at h1
        exact False.elim (h1 rfl)
      · rw [dif_neg hlt]
        rw [if_neg hlt] at h1
        by_cases heq : c'.val = C
        · rw [if_pos heq]
          apply iterConf_all_some_implies_joinLoop_none M C hC k s' true
          intro t hnone
          have ht := hall (1 + t)
          rw [iterConf_add, iterConf_one] at ht
          unfold stepConf at ht
          rw [hst] at ht
          dsimp only at ht
          rw [if_neg hlt, if_pos heq] at ht
          exact ht hnone
        · rw [if_neg heq]
          apply iterConf_all_some_implies_joinLoop_none M C hC k s' false
          intro t hnone
          have ht := hall (1 + t)
          rw [iterConf_add, iterConf_one] at ht
          unfold stepConf at ht
          rw [hst] at ht
          dsimp only at ht
          rw [if_neg hlt, if_neg heq] at ht
          exact ht hnone

private def encodeConf {S : Nat} (p : Fin S × Bool) : Fin (2 * S) :=
  ⟨2 * p.1.val + (if p.2 then 1 else 0), by
    have h1 : 2 * p.1.val + 2 ≤ 2 * S := by
      have := Nat.mul_le_mul_left 2 p.1.isLt
      rw [Nat.mul_succ] at this
      exact this
    cases p.2
    · exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) h1
    · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self 1) _) h1⟩

private lemma encodeConf_inj {S : Nat} {p q : Fin S × Bool}
    (h : encodeConf p = encodeConf q) : p = q := by
  have hv : 2 * p.1.val + (if p.2 then 1 else 0) = 2 * q.1.val + (if q.2 then 1 else 0) :=
    congrArg Fin.val h
  cases hp : p.2 <;> cases hq : q.2
  · rw [hp, hq] at hv
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hv
    have hs : p.1.val = q.1.val := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) hv
    exact Prod.ext (Fin.ext hs) (hp.trans hq.symm)
  · rw [hp, hq] at hv
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hv
    have hmod := congrArg (· % 2) hv
    rw [Nat.mul_mod_right, Nat.mul_add_mod] at hmod
    exact nomatch hmod
  · rw [hp, hq] at hv
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hv
    have hmod := congrArg (· % 2) hv
    rw [Nat.mul_mod_right, Nat.mul_add_mod] at hmod
    exact nomatch hmod
  · rw [hp, hq] at hv
    simp only [↓reduceIte] at hv
    have hs1 : 2 * p.1.val = 2 * q.1.val := Nat.add_right_cancel hv
    have hs : p.1.val = q.1.val := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) hs1
    exact Prod.ext (Fin.ext hs) (hp.trans hq.symm)

private lemma joinLoop_from_conf_exact (M : FSM) (C : Nat) (hC : M.C = C + 2)
    (s : Fin M.S) (side : Bool)
    (hnone : joinLoop M C hC (2 * M.S) s (chanOf C side) = none) :
    ∀ k : Nat, joinLoop M C hC k s (chanOf C side) = none := by
  intro k
  by_cases hle : k ≤ 2 * M.S
  · cases hres : joinLoop M C hC k s (chanOf C side) with
    | none => rfl
    | some r =>
      have hcontra := joinLoop_mono M C hC hle hres
      rw [hnone] at hcontra
      exact nomatch hcontra
  · have hlt : 2 * M.S < k := Nat.lt_of_not_le hle
    cases hlast : iterConf M C hC (2 * M.S) (s, side) with
    | none =>
      have hag := iterConf_none_le_agree M C hC (2 * M.S) s side (2 * M.S) k
        (Nat.le_refl _) (Nat.le_of_lt hlt) hlast
      rw [← hag, hnone]
    | some _ =>
      have hall_le : ∀ t : Fin (2 * M.S + 1), iterConf M C hC t.val (s, side) ≠ none := by
        intro t htnone
        have hadd : 2 * M.S = t.val + (2 * M.S - t.val) :=
          (Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt)).symm
        rw [hadd, iterConf_add, htnone] at hlast
        exact nomatch hlast
      let f : Fin (2 * M.S + 1) → Fin (2 * M.S) := fun t =>
        match h : iterConf M C hC t.val (s, side) with
        | none => False.elim (hall_le t h)
        | some p => encodeConf p
      rcases pigeonhole (2 * M.S) f with ⟨i, j, hij, hfeq⟩
      cases hi : iterConf M C hC i.val (s, side) with
      | none => exact False.elim (hall_le i hi)
      | some pi =>
        cases hj : iterConf M C hC j.val (s, side) with
        | none => exact False.elim (hall_le j hj)
        | some pj =>
          have hpi : encodeConf pi = encodeConf pj := by
            have hfi : f i = encodeConf pi := by
              dsimp only [f]
              split
              · rename_i h; exact False.elim (hall_le i h)
              · rename_i p hp; rw [hi] at hp; cases hp; rfl
            have hfj : f j = encodeConf pj := by
              dsimp only [f]
              split
              · rename_i h; exact False.elim (hall_le j h)
              · rename_i p hp; rw [hj] at hp; cases hp; rfl
            rw [← hfi, ← hfj]
            exact hfeq
          have hp : pi = pj := encodeConf_inj hpi
          rw [← hp] at hj
          have hd : 0 < j.val - i.val := Nat.sub_pos_of_lt hij
          have hj' : iterConf M C hC (i.val + (j.val - i.val)) (s, side) = some pi := by
            rw [Nat.add_sub_of_le (Nat.le_of_lt hij)]
            exact hj
          have hall := iterConf_some_implies_joinLoop_none_of_periodic M C hC (s, side)
            i.val (j.val - i.val) hd pi hi hj'
          exact iterConf_all_some_implies_joinLoop_none M C hC k s side hall

private lemma part2 (M : FSM) (C : Nat) (hC : M.C = C + 2) (s : Fin M.S) (c : Fin C) :
    (joinLoop M C hC (2 * M.S + 1) s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩ = none →
      ∀ k : Nat, joinLoop M C hC k s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩ = none) ∧
    (∀ res : Fin M.S × Fin C,
      joinLoop M C hC (2 * M.S + 1) s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩ = some res →
      ∀ k : Nat, 2 * M.S + 1 ≤ k →
        joinLoop M C hC k s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩ = some res) := by
  constructor
  · intro hnone k
    cases k with
    | zero => rfl
    | succ k' =>
      unfold joinLoop at hnone ⊢
      cases hst : M.step s ⟨c.val, Nat.lt_of_lt_of_eq (Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))) hC.symm⟩ with
      | none => rfl
      | some sc =>
        rw [hst] at hnone
        rcases sc with ⟨s', c'⟩
        dsimp only at hnone ⊢
        by_cases hlt : c'.val < C
        · rw [dif_pos hlt] at hnone
          exact nomatch hnone
        · rw [dif_neg hlt] at hnone ⊢
          by_cases heq : c'.val = C
          · rw [if_pos heq] at hnone ⊢
            exact joinLoop_from_conf_exact M C hC s' true hnone k'
          · rw [if_neg heq] at hnone ⊢
            exact joinLoop_from_conf_exact M C hC s' false hnone k'
  · intro res hsome k hle
    exact joinLoop_mono M C hC hle hsome

/-! ### Part 3: Finite component-count bound when every generator has >= 2 states -/

private lemma lt_two_pow : ∀ k : Nat, k < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have ih := lt_two_pow k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    have h1 : 1 ≤ 2 ^ k := Nat.lt_of_le_of_lt (Nat.zero_le k) ih
    exact Nat.add_lt_add_of_lt_of_le ih h1

private lemma part3 (G : List FSM) (hG : ∀ g ∈ G, 2 ≤ g.S)
    (k : Nat) (M : FSM) (hb : BuildableWithCount G k M) :
    2 ^ k ≤ M.S ∧ k < M.S := by
  have hpow : 2 ^ k ≤ M.S := by
    induction hb with
    | base hmem =>
      rw [Nat.pow_one]
      exact hG _ hmem
    | tensor _ _ ih₁ ih₂ =>
      rename_i k₁ k₂ _ _ _ _
      rw [Nat.pow_add]
      exact Nat.mul_le_mul ih₁ ih₂
    | relabel _ _ ih => exact ih
    | join _ _ _ ih => exact ih
  exact ⟨hpow, Nat.lt_of_lt_of_le (lt_two_pow k) hpow⟩

/-! ### Part 4: Unbounded component-count contrast when a 1-state generator is present -/

private def unitFSM : FSM where
  S := 1
  C := 0
  step := fun _ c => c.elim0

private lemma part4 :
    ∃ G : List FSM, ∀ k : Nat, ∃ M : FSM, BuildableWithCount G (k + 1) M ∧ M.S = 1 := by
  refine ⟨[unitFSM], ?_⟩
  intro k
  induction k with
  | zero =>
    exact ⟨unitFSM, BuildableWithCount.base (List.Mem.head _), rfl⟩
  | succ k ih =>
    rcases ih with ⟨M, hM, hMS⟩
    refine ⟨tensor M unitFSM, BuildableWithCount.tensor hM (BuildableWithCount.base (List.Mem.head _)), ?_⟩
    change M.S * 1 = 1
    rw [hMS]

/-! ### Part 5: Positive buildability & emergent internal-loop witness from loop-free components -/

private def loopGenFSM : FSM where
  S := 1
  C := 4
  step := fun s c =>
    if c.val = 0 then some (s, ⟨0, Nat.zero_lt_succ 3⟩)
    else some (s, ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩)

private lemma loopGenFSM_loopFree : IsLoopFree loopGenFSM := by
  intro s c
  unfold loopGenFSM
  dsimp only
  split <;> intro h <;> exact nomatch h

private lemma part5 :
    ∃ (G₀ : List FSM) (M : FSM),
      (∀ g ∈ G₀, IsLoopFree g) ∧
      Buildable G₀ M ∧
      (∃ (s : Fin M.S) (c : Fin M.C), M.step s c = none) ∧
      (∃ (s : Fin M.S) (c : Fin M.C) (res : Fin M.S × Fin M.C), M.step s c = some res) := by
  let M := joinLastTwo loopGenFSM 2 rfl
  refine ⟨[loopGenFSM], M, ?_, ?_, ?_, ?_⟩
  · intro g hg
    cases hg with
    | head _ => exact loopGenFSM_loopFree
    | tail _ h => exact nomatch h
  · exact ⟨1, BuildableWithCount.join 2 rfl (BuildableWithCount.base (List.Mem.head _))⟩
  · exact ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.lt_succ_self 1⟩, rfl⟩
  · exact ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_succ 1⟩, (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_succ 1⟩), rfl⟩

end OMA.P_mo_85570

open OMA.S_mo_85570 OMA.P_mo_85570 in
theorem OMA.solution : type_of% @OMA.S_mo_85570.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
