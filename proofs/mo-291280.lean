import OMAStatements.S_mo_291280
import Mathlib.Tactic

open OMA.S_mo_291280 in
/-- Equip the data with genuine `CommRing`/`Module` instances and verify the identities with
`linear_combination` using `φ₁² + φ₂² = 1` and `φ₁ dφ₁ + φ₂ dφ₂ = 0`; part 3 is index bookkeeping. -/
theorem OMA.solution : type_of% @OMA.S_mo_291280.main := by
  have ringOf : ∀ R : CommRingData, (∀ a, R.mul a R.zero = R.zero) ∧ (∀ a, R.mul R.zero a = R.zero) := by
    intro R
    have hmz : ∀ a, R.mul a R.zero = R.zero := by
      intro a
      have h := R.left_distrib a R.zero R.zero
      rw [R.zero_add] at h
      calc R.mul a R.zero
          = R.add (R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero)) (R.mul a R.zero) := by
            rw [R.add_left_neg, R.zero_add]
        _ = R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) := by rw [R.add_assoc, ← h]
        _ = R.zero := R.add_left_neg _
    exact ⟨hmz, fun a => by rw [R.mul_comm]; exact hmz a⟩
  refine ⟨fun R c => ?_, fun R c => ?_, ?_⟩
  · let : Zero R.Carrier := ⟨R.zero⟩
    let : Add R.Carrier := ⟨R.add⟩
    let : Neg R.Carrier := ⟨R.neg⟩
    let iR : CommRing R.Carrier :=
      { zero := R.zero, one := R.one, add := R.add, neg := R.neg, mul := R.mul,
        sub := fun a b => R.add a (R.neg b),
        add_assoc := R.add_assoc, zero_add := R.zero_add, add_zero := R.add_zero,
        add_comm := R.add_comm, neg_add_cancel := R.add_left_neg,
        mul_assoc := R.mul_assoc, one_mul := R.one_mul, mul_one := R.mul_one,
        mul_comm := R.mul_comm, left_distrib := R.left_distrib,
        right_distrib := fun a b c => by
          show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
          rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
        zero_mul := (ringOf R).2, mul_zero := (ringOf R).1,
        nsmul := nsmulRec, zsmul := zsmulRec }
    have rA : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have rM : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
    have rN : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
    have hs : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    refine ⟨fun V p => ?_, fun x y => ?_⟩
    · let : Zero V.Vec := ⟨V.zero⟩
      let : Add V.Vec := ⟨V.add⟩
      let : Neg V.Vec := ⟨V.neg⟩
      let iV : AddCommGroup V.Vec :=
        { zero := V.zero, add := V.add, neg := V.neg, sub := fun a b => V.add a (V.neg b),
          add_assoc := V.add_assoc, zero_add := V.zero_add, add_zero := V.add_zero,
          add_comm := V.add_comm, neg_add_cancel := V.add_left_neg,
          nsmul := nsmulRec, zsmul := zsmulRec }
      let iM : Module R.Carrier V.Vec :=
        { smul := V.smul, one_smul := V.one_smul, mul_smul := V.mul_smul,
          smul_add := V.smul_add, add_smul := V.add_smul,
          smul_zero := fun a => by
            have h : V.smul a V.zero = V.smul a V.zero + V.smul a V.zero := by
              have := V.smul_add a V.zero V.zero
              rw [V.zero_add] at this
              exact this
            calc V.smul a V.zero = V.smul a V.zero + V.smul a V.zero - V.smul a V.zero :=
                  (add_sub_cancel_right _ _).symm
              _ = V.smul a V.zero - V.smul a V.zero := by rw [← h]
              _ = 0 := sub_self _
          zero_smul := fun u => by
            have h : V.smul R.zero u = V.smul R.zero u + V.smul R.zero u := by
              have := V.add_smul R.zero R.zero u
              rw [R.zero_add] at this
              exact this
            calc V.smul R.zero u = V.smul R.zero u + V.smul R.zero u - V.smul R.zero u :=
                  (add_sub_cancel_right _ _).symm
              _ = V.smul R.zero u - V.smul R.zero u := by rw [← h]
              _ = 0 := sub_self _ }
      have eA : ∀ u v : V.Vec, V.add u v = u + v := fun _ _ => rfl
      have eS : ∀ (a : R.Carrier) (u : V.Vec), V.smul a u = a • u := fun _ _ => rfl
      obtain ⟨p1, p2⟩ := p
      simp only [totalGluing, totalGluingAdj, eA, eS, rN]
      refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> dsimp only
      · linear_combination (norm := module) hs • p1
      · linear_combination (norm := module) hs • p2
      · linear_combination (norm := module) hs • p1
      · linear_combination (norm := module) hs • p2
    · obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only [pairInner, totalGluing, selfModule, rA, rM, rN]
      linear_combination (x1 * y1 + x2 * y2) * hs
  · let : Zero R.Carrier := ⟨R.zero⟩
    let : Add R.Carrier := ⟨R.add⟩
    let : Neg R.Carrier := ⟨R.neg⟩
    let iR : CommRing R.Carrier :=
      { zero := R.zero, one := R.one, add := R.add, neg := R.neg, mul := R.mul,
        sub := fun a b => R.add a (R.neg b),
        add_assoc := R.add_assoc, zero_add := R.zero_add, add_zero := R.add_zero,
        add_comm := R.add_comm, neg_add_cancel := R.add_left_neg,
        mul_assoc := R.mul_assoc, one_mul := R.one_mul, mul_one := R.mul_one,
        mul_comm := R.mul_comm, left_distrib := R.left_distrib,
        right_distrib := fun a b c => by
          show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
          rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
        zero_mul := (ringOf R).2, mul_zero := (ringOf R).1,
        nsmul := nsmulRec, zsmul := zsmulRec }
    have rA : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have rM : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
    have rN : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
    have rZ : R.zero = 0 := rfl
    have hs : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    have ho : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 := c.deriv_orth
    have hω : (c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁)) * (c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁)) =
        c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂ := by
      linear_combination (-(c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂)) * ho +
        (c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂) * hs
    refine ⟨fun V D p => ?_, hω, fun x => ?_, fun h1 h2 V p => ?_⟩
    · let : Zero V.Vec := ⟨V.zero⟩
      let : Add V.Vec := ⟨V.add⟩
      let : Neg V.Vec := ⟨V.neg⟩
      let iV : AddCommGroup V.Vec :=
        { zero := V.zero, add := V.add, neg := V.neg, sub := fun a b => V.add a (V.neg b),
          add_assoc := V.add_assoc, zero_add := V.zero_add, add_zero := V.add_zero,
          add_comm := V.add_comm, neg_add_cancel := V.add_left_neg,
          nsmul := nsmulRec, zsmul := zsmulRec }
      let iM : Module R.Carrier V.Vec :=
        { smul := V.smul, one_smul := V.one_smul, mul_smul := V.mul_smul,
          smul_add := V.smul_add, add_smul := V.add_smul,
          smul_zero := fun a => by
            have h : V.smul a V.zero = V.smul a V.zero + V.smul a V.zero := by
              have := V.smul_add a V.zero V.zero
              rw [V.zero_add] at this
              exact this
            calc V.smul a V.zero = V.smul a V.zero + V.smul a V.zero - V.smul a V.zero :=
                  (add_sub_cancel_right _ _).symm
              _ = V.smul a V.zero - V.smul a V.zero := by rw [← h]
              _ = 0 := sub_self _
          zero_smul := fun u => by
            have h : V.smul R.zero u = V.smul R.zero u + V.smul R.zero u := by
              have := V.add_smul R.zero R.zero u
              rw [R.zero_add] at this
              exact this
            calc V.smul R.zero u = V.smul R.zero u + V.smul R.zero u - V.smul R.zero u :=
                  (add_sub_cancel_right _ _).symm
              _ = V.smul R.zero u - V.smul R.zero u := by rw [← h]
              _ = 0 := sub_self _ }
      have eA : ∀ u v : V.Vec, V.add u v = u + v := fun _ _ => rfl
      have eS : ∀ (a : R.Carrier) (u : V.Vec), V.smul a u = a • u := fun _ _ => rfl
      have hDa : ∀ u v, D.apply (u + v) = D.apply u + D.apply v := D.map_add
      have hl1 : ∀ u, D.apply (c.φ₁ • u) = c.dφ₁ • u + c.φ₁ • D.apply u := D.leibniz_φ₁
      have hl2 : ∀ u, D.apply (c.φ₂ • u) = c.dφ₂ • u + c.φ₂ • D.apply u := D.leibniz_φ₂
      have hl3 : ∀ u, D.apply ((-c.φ₂) • u) = (-c.dφ₂) • u + (-c.φ₂) • D.apply u :=
        D.leibniz_neg_φ₂
      obtain ⟨p1, p2⟩ := p
      dsimp only
      simp only [totalGluing, totalGluingAdj, gluingPerturb, cutoffOmega, eA, eS, rA, rM, rN]
      simp only [hDa, hl1, hl2, hl3]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (norm := module) ho • p1 + hs • D.apply p1
      · linear_combination (norm := module) ho • p2 + hs • D.apply p2
    · obtain ⟨x1, x2⟩ := x
      simp only [pairInner, gluingPerturb, selfModule, cutoffOmega, rA, rM, rN]
      linear_combination (x1 * x1 + x2 * x2) * hω
    · have e0 : cutoffOmega c = 0 := by
        simp only [cutoffOmega, h1, h2, rA, rM, rN, rZ, mul_zero, neg_zero, add_zero]
      simp only [gluingPerturb, e0]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · have h := V.add_smul R.zero R.zero p.2
        rw [R.zero_add] at h
        rw [rZ] at h
        calc V.smul 0 p.2 = V.add (V.neg (V.smul 0 p.2)) (V.add (V.smul 0 p.2) (V.smul 0 p.2)) := by
              rw [← V.add_assoc, V.add_left_neg, V.zero_add]
          _ = V.zero := by rw [← h, V.add_left_neg]
      · have h := V.add_smul R.zero R.zero p.1
        rw [R.zero_add] at h
        rw [rZ] at h
        have hn : R.neg (0 : R.Carrier) = 0 := by rw [rN, neg_zero]
        rw [hn]
        calc V.smul 0 p.1 = V.add (V.neg (V.smul 0 p.1)) (V.add (V.smul 0 p.1) (V.smul 0 p.1)) := by
              rw [← V.add_assoc, V.add_left_neg, V.zero_add]
          _ = V.zero := by rw [← h, V.add_left_neg]
  · intro F D₁ D₂ Ds Dt h1 h2 hs ht he
    have a := F.conj_index _ (F.oplus_fred _ _ hs (F.inv_fred _ ht))
    have b := F.perturb_index _ (F.oplus_fred _ _ h1 h2)
    rw [he] at a
    rw [F.oplus_ker, F.oplus_coker] at a b
    have k := F.inv_ker_zero _ ht
    have co := F.inv_coker_zero _ ht
    have hi1 : fredIndex F Ds = fredIndex F D₁ + fredIndex F D₂ := by
      unfold fredIndex
      push_cast at a b
      rw [k, co] at a
      omega
    refine ⟨hi1, fun s1 s2 sp => ?_⟩
    have hsurjO : F.IsSurjective (F.oplus Ds Dt) := F.conj_surj _ (by rw [he]; exact sp)
    rw [F.surj_iff_coker_zero, F.oplus_coker] at hsurjO
    rw [F.surj_iff_coker_zero] at s1 s2
    refine ⟨(F.surj_iff_coker_zero _).2 (by omega), ?_⟩
    unfold fredIndex at hi1
    omega
