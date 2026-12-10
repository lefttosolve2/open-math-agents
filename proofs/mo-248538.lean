import OMAStatements.S_mo_248538

namespace OMA.P_mo_248538

open OMA.S_mo_248538

private lemma domLe_refl (p : DomCond) : domLe p p :=
  ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => rfl⟩

private lemma domLe_trans (p q r : DomCond) (hpq : domLe p q) (hqr : domLe q r) : domLe p r := by
  refine ⟨Nat.le_trans hpq.1 hqr.1, fun k => Nat.le_trans (hpq.2.1 k) (hqr.2.1 k), ?_⟩
  intro k hk
  rw [hqr.2.2 k (Nat.lt_of_lt_of_le hk hpq.1), hpq.2.2 k hk]

private lemma domLe_antisymm (p q : DomCond) (hpq : domLe p q) (hqp : domLe q p) : p = q := by
  rcases p with ⟨m, f⟩
  rcases q with ⟨m', f'⟩
  have hm : m = m' := Nat.le_antisymm hpq.1 hqp.1
  have hf : f = f' := funext fun k => Nat.le_antisymm (hpq.2.1 k) (hqp.2.1 k)
  subst hm hf
  rfl

private lemma domCompat_iff (p q : DomCond) :
    domCompat p q ↔
      (p.1 ≤ q.1 ∧ (∀ k, k < p.1 → p.2 k = q.2 k) ∧
        (∀ k, p.1 ≤ k → k < q.1 → p.2 k ≤ q.2 k)) ∨
      (q.1 ≤ p.1 ∧ (∀ k, k < q.1 → q.2 k = p.2 k) ∧
        (∀ k, q.1 ≤ k → k < p.1 → q.2 k ≤ p.2 k)) := by
  constructor
  · rintro ⟨r, hpr, hqr⟩
    rcases Nat.le_total p.1 q.1 with hpq | hqp
    · left
      refine ⟨hpq, ?_, ?_⟩
      · intro k hk
        rw [← hpr.2.2 k hk, hqr.2.2 k (Nat.lt_of_lt_of_le hk hpq)]
      · intro k _ hk2
        rw [← hqr.2.2 k hk2]
        exact hpr.2.1 k
    · right
      refine ⟨hqp, ?_, ?_⟩
      · intro k hk
        rw [← hqr.2.2 k hk, hpr.2.2 k (Nat.lt_of_lt_of_le hk hqp)]
      · intro k _ hk2
        rw [← hpr.2.2 k hk2]
        exact hqr.2.1 k
  · rintro (⟨hpq, heq, hle⟩ | ⟨hqp, heq, hle⟩)
    · refine ⟨(q.1, fun k => max (p.2 k) (q.2 k)), ?_, ?_⟩
      · refine ⟨hpq, fun k => Nat.le_max_left _ _, ?_⟩
        intro k hk
        dsimp only
        have h := heq k hk
        omega
      · refine ⟨Nat.le_refl _, fun k => Nat.le_max_right _ _, ?_⟩
        intro k hk
        dsimp only
        by_cases hlt : k < p.1
        · have h := heq k hlt
          omega
        · have h := hle k (Nat.le_of_not_lt hlt) hk
          omega
    · refine ⟨(p.1, fun k => max (p.2 k) (q.2 k)), ?_, ?_⟩
      · refine ⟨Nat.le_refl _, fun k => Nat.le_max_left _ _, ?_⟩
        intro k hk
        dsimp only
        by_cases hlt : k < q.1
        · have h := heq k hlt
          omega
        · have h := hle k (Nat.le_of_not_lt hlt) hk
          omega
      · refine ⟨hqp, fun k => Nat.le_max_right _ _, ?_⟩
        intro k hk
        dsimp only
        have h := heq k hk
        omega

private lemma domCompat_same_stem (p q : DomCond) (hm : p.1 = q.1)
    (heq : ∀ k, k < p.1 → p.2 k = q.2 k) : domCompat p q := by
  rw [domCompat_iff]
  left
  refine ⟨Nat.le_of_eq hm, heq, ?_⟩
  intro k hk1 hk2
  omega

private lemma domFilter_props (a : Nat → Nat) :
    domFilter a (0, fun _ => 0) ∧
    (∀ p q : DomCond, domLe p q → domFilter a q → domFilter a p) ∧
    (∀ p q : DomCond, domFilter a p → domFilter a q →
      ∃ r : DomCond, domLe p r ∧ domLe q r ∧ domFilter a r) := by
  refine ⟨⟨fun k hk => by omega, fun _ => Nat.zero_le _⟩, ?_, ?_⟩
  · intro p q hpq hq
    refine ⟨?_, fun k => Nat.le_trans (hpq.2.1 k) (hq.2 k)⟩
    intro k hk
    rw [hq.1 k (Nat.lt_of_lt_of_le hk hpq.1), hpq.2.2 k hk]
  · intro p q hp hq
    refine ⟨(max p.1 q.1, fun k => if k < max p.1 q.1 then a k else max (p.2 k) (q.2 k)),
      ?_, ?_, ?_⟩
    · refine ⟨Nat.le_max_left _ _, ?_, ?_⟩
      · intro k
        by_cases hk : k < max p.1 q.1
        · simp only [hk, ite_true]
          exact hp.2 k
        · simp only [hk, ite_false]
          exact Nat.le_max_left _ _
      · intro k hk
        have hkm : k < max p.1 q.1 := Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)
        simp only [hkm, ite_true]
        exact hp.1 k hk
    · refine ⟨Nat.le_max_right _ _, ?_, ?_⟩
      · intro k
        by_cases hk : k < max p.1 q.1
        · simp only [hk, ite_true]
          exact hq.2 k
        · simp only [hk, ite_false]
          exact Nat.le_max_right _ _
      · intro k hk
        have hkm : k < max p.1 q.1 := Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)
        simp only [hkm, ite_true]
        exact hq.1 k hk
    · refine ⟨?_, ?_⟩
      · intro k hk
        simp only [hk, ite_true]
      · intro k
        by_cases hk : k < max p.1 q.1
        · simp only [hk, ite_true]
          exact Nat.le_refl _
        · simp only [hk, ite_false]
          exact Nat.max_le.mpr ⟨hp.2 k, hq.2 k⟩

private lemma domDomSet_dense (h : Nat → Nat) : domDense (domDomSet h) := by
  intro p
  refine ⟨(p.1, fun k => if k < p.1 then p.2 k else max (p.2 k) (h k)), ?_, ?_⟩
  · refine ⟨Nat.le_refl _, ?_, ?_⟩
    · intro k
      by_cases hk : k < p.1
      · simp only [hk, ite_true]
        exact Nat.le_refl _
      · simp only [hk, ite_false]
        exact Nat.le_max_left _ _
    · intro k hk
      simp only [hk, ite_true]
  · intro k hk
    have hnot : ¬ k < p.1 := Nat.not_lt.mpr hk
    simp only [hnot, ite_false]
    exact Nat.le_max_right _ _

private lemma domDomSet_implies_dom (a h : Nat → Nat)
    (hm : ∃ p : DomCond, domFilter a p ∧ domDomSet h p) :
    ∃ m : Nat, ∀ k : Nat, m ≤ k → h k ≤ a k := by
  rcases hm with ⟨p, hfp, hdp⟩
  exact ⟨p.1, fun k hk => Nat.le_trans (hdp k hk) (hfp.2 k)⟩

private lemma domShift_props (a : Nat → Nat) :
    (∀ p q : DomCond, domLe p q ↔ domLe (domShift a p) (domShift a q)) ∧
    (∀ b : Nat → Nat, ∀ p : DomCond,
      domFilter b p ↔ domFilter (fun k => a k + b k) (domShift a p)) ∧
    (∀ E : DomCond → Prop, domDense E → domDense (fun p => E (domShift a p))) ∧
    (∀ b : Nat → Nat, ∀ E : DomCond → Prop,
      (∃ p : DomCond, domFilter b p ∧ E (domShift a p)) →
      ∃ q : DomCond, domFilter (fun k => a k + b k) q ∧ E q) := by
  have hle : ∀ p q : DomCond, domLe p q ↔ domLe (domShift a p) (domShift a q) := by
    intro p q
    constructor
    · intro hpq
      refine ⟨hpq.1, ?_, ?_⟩
      · intro k
        dsimp only [domShift]
        have := hpq.2.1 k
        omega
      · intro k hk
        dsimp only [domShift] at hk ⊢
        have := hpq.2.2 k hk
        omega
    · intro hpq
      refine ⟨hpq.1, ?_, ?_⟩
      · intro k
        have h := hpq.2.1 k
        dsimp only [domShift] at h
        omega
      · intro k hk
        have h := hpq.2.2 k hk
        dsimp only [domShift] at h
        omega
  have hfilt : ∀ b : Nat → Nat, ∀ p : DomCond,
      domFilter b p ↔ domFilter (fun k => a k + b k) (domShift a p) := by
    intro b p
    constructor
    · intro hbp
      refine ⟨?_, ?_⟩
      · intro k hk
        dsimp only [domShift] at hk ⊢
        have := hbp.1 k hk
        omega
      · intro k
        dsimp only [domShift]
        have := hbp.2 k
        omega
    · intro habp
      refine ⟨?_, ?_⟩
      · intro k hk
        have h := habp.1 k hk
        dsimp only [domShift] at h
        omega
      · intro k
        have h := habp.2 k
        dsimp only [domShift] at h
        omega
  refine ⟨hle, hfilt, ?_, ?_⟩
  · intro E hE p
    rcases hE (domShift a p) with ⟨q, hpq, hEq⟩
    let p' : DomCond := (q.1, fun k => q.2 k - a k)
    have hshift : domShift a p' = q := by
      rcases q with ⟨m, g⟩
      apply Prod.ext
      · rfl
      · funext k
        have hge : a k + p.2 k ≤ g k := hpq.2.1 k
        change a k + (g k - a k) = g k
        omega
    refine ⟨p', (hle p p').mpr (by rw [hshift]; exact hpq), by dsimp only; rw [hshift]; exact hEq⟩
  · intro b E ⟨p, hbp, hEp⟩
    exact ⟨domShift a p, (hfilt b p).mp hbp, hEp⟩

private lemma prodDiffHit_dense (N c : Nat) : prodDomDense (prodDiffHit N c) := by
  rintro ⟨p1, p2⟩
  let k0 : Nat := max N (max p1.1 p2.1)
  let q1 : DomCond := (k0 + 1, fun j => if j = k0 then max (p1.2 k0) (p2.2 k0) + c else p1.2 j)
  let q2 : DomCond := (k0 + 1, fun j => if j = k0 then max (p1.2 k0) (p2.2 k0) else p2.2 j)
  refine ⟨(q1, q2), ⟨?_, ?_⟩, ?_⟩
  · refine ⟨by dsimp only [q1, k0]; omega, ?_, ?_⟩
    · intro j
      by_cases hj : j = k0
      · subst hj
        simp only [q1, ite_true]
        omega
      · simp only [q1, hj, ite_false]
        exact Nat.le_refl _
    · intro j hj
      dsimp only at hj
      have hne : j ≠ k0 := by dsimp only [k0]; omega
      simp only [q1, hne, ite_false]
  · refine ⟨by dsimp only [q2, k0]; omega, ?_, ?_⟩
    · intro j
      by_cases hj : j = k0
      · subst hj
        simp only [q2, ite_true]
        omega
      · simp only [q2, hj, ite_false]
        exact Nat.le_refl _
    · intro j hj
      dsimp only at hj
      have hne : j ≠ k0 := by dsimp only [k0]; omega
      simp only [q2, hne, ite_false]
  · refine ⟨k0, by dsimp only [k0]; omega, by dsimp only [q1, k0]; omega,
      by dsimp only [q2, k0]; omega, ?_⟩
    simp only [q1, q2, ite_true]

private lemma prodLeHit_dense (N : Nat) : prodDomDense (prodLeHit N) := by
  intro p
  rcases prodDiffHit_dense N 0 p with ⟨q, hpq, ⟨k, hkN, hk1, hk2, heq⟩⟩
  exact ⟨q, hpq, ⟨k, hkN, hk1, hk2, by omega⟩⟩

private lemma prodLeHit_obstruction (a b : Nat → Nat)
    (hmeet : ∀ N : Nat, ∃ p : DomCond × DomCond,
      domFilter (fun k => a k + b k) p.1 ∧ domFilter b p.2 ∧ prodLeHit N p) :
    (∀ N : Nat, ∃ k : Nat, N ≤ k ∧ a k = 0) ∧
    ¬ (∃ p : DomCond, domFilter a p ∧ domDomSet (fun _ => 1) p) := by
  have hzero : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ a k = 0 := by
    intro N
    rcases hmeet N with ⟨p, hf1, hf2, ⟨k, hkN, hk1, hk2, hle⟩⟩
    have e1 : a k + b k = p.1.2 k := hf1.1 k hk1
    have e2 : b k = p.2.2 k := hf2.1 k hk2
    exact ⟨k, hkN, by omega⟩
  refine ⟨hzero, ?_⟩
  intro hdom
  rcases domDomSet_implies_dom a (fun _ => 1) hdom with ⟨m, hm⟩
  rcases hzero m with ⟨k, hmk, hak⟩
  have h1 := hm k hmk
  omega

private lemma prodDiffHit_implies_all_values (a b : Nat → Nat)
    (hmeet : ∀ N c : Nat, ∃ p : DomCond × DomCond,
      domFilter (fun k => a k + b k) p.1 ∧ domFilter b p.2 ∧ prodDiffHit N c p) :
    ∀ N c : Nat, ∃ k : Nat, N ≤ k ∧ a k = c := by
  intro N c
  rcases hmeet N c with ⟨p, hf1, hf2, ⟨k, hkN, hk1, hk2, heq⟩⟩
  have e1 : a k + b k = p.1.2 k := hf1.1 k hk1
  have e2 : b k = p.2.2 k := hf2.1 k hk2
  exact ⟨k, hkN, by omega⟩

private lemma quotient_forcing_props (P : Type) (le : P → P → Prop)
    (hrefl : ∀ x : P, le x x) (_htrans : ∀ x y z : P, le x y → le y z → le x z)
    (F G : P → Prop) (hFG : ∀ x : P, F x → G x)
    (hdir : ∀ x y : P, G x → G y → ∃ z : P, le x z ∧ le y z ∧ G z) :
    (∀ x : P, G x → quotientPred le F x) ∧
    (∀ E : P → Prop,
      (∀ p : P, quotientPred le F p → ∃ q : P, quotientPred le F q ∧ le p q ∧ E q) →
      (∀ p : P, ∃ q : P, le p q ∧ (E q ∨ ¬ quotientPred le F q)) ∧
      ((∀ D : P → Prop, (∀ p : P, ∃ q : P, le p q ∧ D q) → ∃ p : P, G p ∧ D p) →
        ∃ p : P, G p ∧ E p)) := by
  have hGsub : ∀ x : P, G x → quotientPred le F x := by
    intro x hx q hq
    rcases hdir x q hx (hFG q hq) with ⟨z, hxz, hqz, _⟩
    exact ⟨z, hxz, hqz⟩
  refine ⟨hGsub, ?_⟩
  intro E hE
  have hD : ∀ p : P, ∃ q : P, le p q ∧ (E q ∨ ¬ quotientPred le F q) := by
    intro p
    rcases Classical.em (quotientPred le F p) with hp | hnp
    · rcases hE p hp with ⟨q, _, hpq, hEq⟩
      exact ⟨q, hpq, Or.inl hEq⟩
    · exact ⟨p, hrefl p, Or.inr hnp⟩
  refine ⟨hD, ?_⟩
  intro hGgen
  rcases hGgen (fun q => E q ∨ ¬ quotientPred le F q) hD with ⟨p, hGp, hEp | hnp⟩
  · exact ⟨p, hGp, hEp⟩
  · exact False.elim (hnp (hGsub p hGp))

end OMA.P_mo_248538

theorem OMA.solution : type_of% @OMA.S_mo_248538.main :=
  ⟨⟨OMA.P_mo_248538.domLe_refl,
    OMA.P_mo_248538.domLe_trans,
    OMA.P_mo_248538.domLe_antisymm,
    OMA.P_mo_248538.domCompat_iff,
    OMA.P_mo_248538.domCompat_same_stem⟩,
   ⟨OMA.P_mo_248538.domFilter_props,
    OMA.P_mo_248538.domDomSet_dense,
    OMA.P_mo_248538.domDomSet_implies_dom⟩,
   OMA.P_mo_248538.domShift_props,
   ⟨OMA.P_mo_248538.prodDiffHit_dense,
    OMA.P_mo_248538.prodLeHit_dense,
    OMA.P_mo_248538.prodLeHit_obstruction,
    OMA.P_mo_248538.prodDiffHit_implies_all_values⟩,
   OMA.P_mo_248538.quotient_forcing_props⟩
