import OMAStatements.S_mo_443519

namespace OMA.S_mo_443519

/-! ### 1. Basic `FieldCharNe2` arithmetic lemmas -/

private theorem f_add_zero (F : FieldCharNe2) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_neg_add (F : FieldCharNe2) (a : F.K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem f_neg_unique (F : FieldCharNe2) (a b : F.K) (h : F.add a b = F.zero) :
    b = F.neg a :=
  calc
    b = F.add F.zero b := (F.zero_add b).symm
    _ = F.add (F.add (F.neg a) a) b := by rw [f_neg_add]
    _ = F.add (F.neg a) (F.add a b) := F.add_assoc _ _ _
    _ = F.add (F.neg a) F.zero := by rw [h]
    _ = F.neg a := f_add_zero F _

private theorem f_neg_zero (F : FieldCharNe2) : F.neg F.zero = F.zero :=
  (f_neg_unique F F.zero F.zero (F.zero_add F.zero)).symm

private theorem f_neg_neg (F : FieldCharNe2) (a : F.K) : F.neg (F.neg a) = a :=
  (f_neg_unique F (F.neg a) a (f_neg_add F a)).symm

private theorem f_mul_zero (F : FieldCharNe2) (a : F.K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  calc
    F.mul a F.zero = F.add (F.mul a F.zero) F.zero := (f_add_zero F _).symm
    _ = F.add (F.mul a F.zero) (F.add (F.mul a F.zero) (F.neg (F.mul a F.zero))) := by
        rw [F.add_neg]
    _ = F.add (F.add (F.mul a F.zero) (F.mul a F.zero)) (F.neg (F.mul a F.zero)) :=
        (F.add_assoc _ _ _).symm
    _ = F.add (F.mul a F.zero) (F.neg (F.mul a F.zero)) := by rw [h]
    _ = F.zero := F.add_neg _

private theorem f_zero_mul (F : FieldCharNe2) (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_one (F : FieldCharNe2) (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_mul_neg (F : FieldCharNe2) (a b : F.K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) :=
  f_neg_unique F (F.mul a b) (F.mul a (F.neg b)) (by
    rw [← F.left_distrib, F.add_neg, f_mul_zero])

private theorem f_neg_mul (F : FieldCharNe2) (a b : F.K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_neg_mul_neg (F : FieldCharNe2) (a b : F.K) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private theorem f_two_cancel (F : FieldCharNe2) (a b : F.K)
    (h : F.mul (F.add F.one F.one) a = F.mul (F.add F.one F.one) b) : a = b :=
  calc
    a = F.mul F.one a := (F.one_mul a).symm
    _ = F.mul (F.mul (F.add F.one F.one) F.half) a := by rw [F.two_mul_half]
    _ = F.mul F.half (F.mul (F.add F.one F.one) a) := by
        rw [F.mul_comm (F.add F.one F.one) F.half, F.mul_assoc]
    _ = F.mul F.half (F.mul (F.add F.one F.one) b) := by rw [h]
    _ = F.mul (F.mul (F.add F.one F.one) F.half) b := by
        rw [← F.mul_assoc, F.mul_comm F.half (F.add F.one F.one)]
    _ = F.mul F.one b := by rw [F.two_mul_half]
    _ = b := F.one_mul b

/-! ### 2. Part 1: Factorization of `dΦ_x` through `N_x = T_x(X) / T_x(O(x))` -/

private theorem part1_factorization (D : TangentDiffData) :
    ∃ bar : NormalSpace D → D.TW,
      (∀ u, bar (Quot.mk (OrbitRel D) u) = D.dPhi u) ∧
      (∀ bar' : NormalSpace D → D.TW,
        (∀ u, bar' (Quot.mk (OrbitRel D) u) = D.dPhi u) → bar' = bar) ∧
      ((∀ u, D.dPhi u = D.zW → D.inOrbit u) →
        ∀ x y, bar x = bar y → x = y) ∧
      ((∀ w, ∃ u, D.dPhi u = w) →
        ∀ w, ∃ x, bar x = w) := by
  have hresp : ∀ u v : D.TX, OrbitRel D u v → D.dPhi u = D.dPhi v := by
    intro u v huv
    have hu : u = D.addX (D.addX u (D.negX v)) v := by
      rw [D.addX_assoc, D.addX_comm (D.negX v) v, D.addX_neg, D.addX_comm, D.zero_addX]
    rw [hu, D.dPhi_add, D.dPhi_orbit_zero _ huv, D.zero_addW]
  let bar : NormalSpace D → D.TW := Quot.lift D.dPhi hresp
  refine ⟨bar, fun _ => rfl, ?_, ?_, ?_⟩
  · intro bar' hbar'
    funext x
    exact Quot.ind (β := fun z => bar' z = bar z) (fun u => hbar' u) x
  · intro hker x y
    exact Quot.ind (β := fun z => ∀ y, bar z = bar y → z = y)
      (fun u y => Quot.ind (β := fun w => bar (Quot.mk (OrbitRel D) u) = bar w →
        Quot.mk (OrbitRel D) u = w)
        (fun v hbar_eq => by
          have hsub : D.dPhi (D.addX u (D.negX v)) = D.zW := by
            have hduv : D.dPhi u = D.dPhi v := hbar_eq
            rw [D.dPhi_add, D.dPhi_neg, hduv, D.addW_neg]
          exact Quot.sound (hker _ hsub)) y) x y
  · intro hsurj w
    rcases hsurj w with ⟨u, hu⟩
    exact ⟨Quot.mk (OrbitRel D) u, hu⟩

/-! ### 3. Part 2: General dimension relations -/

private theorem part2_dimensions (dimX dimO dimKer rankD dimW dimTW : Nat)
    (h1 : dimO ≤ dimKer) (h2 : rankD + dimKer = dimX)
    (h3 : dimW + dimO = dimX) (h4 : dimW ≤ dimTW) :
    rankD ≤ dimW ∧
    dimW ≤ dimTW ∧
    (dimTW + dimO = dimX ↔ dimTW = dimW) ∧
    (rankD = dimTW → dimKer = dimO ∧ dimTW = dimW) := by
  have hrk : rankD ≤ dimW := by
    have hle : rankD + dimO ≤ dimW + dimO := by
      have h' : rankD + dimO ≤ rankD + dimKer := Nat.add_le_add_left h1 rankD
      rw [h2, ← h3] at h'
      exact h'
    exact Nat.le_of_add_le_add_right hle
  refine ⟨hrk, h4, ⟨fun h => Nat.add_right_cancel (h.trans h3.symm), fun h => by rw [h]; exact h3⟩, ?_⟩
  intro heq
  have htw : dimTW = dimW := Nat.le_antisymm (heq ▸ hrk) h4
  have hker : dimKer = dimO := by
    rw [heq, htw] at h2
    exact Nat.add_left_cancel (h2.trans h3.symm)
  exact ⟨hker, htw⟩

/-! ### 4. Part 3: Concrete quotient singularity `𝔸² → 𝔸² / μ₂ = {a c = b²}` -/

private theorem part3_quadric_cone (F : FieldCharNe2) :
    (∀ p : F.K × F.K, phiA2 F (F.neg p.1, F.neg p.2) = phiA2 F p) ∧
    (∀ p : F.K × F.K, coneEq F (phiA2 F p) = F.zero) ∧
    (∀ dp : F.K × F.K, dPhiA2 F (F.zero, F.zero) dp = (F.zero, F.zero, F.zero)) ∧
    (∀ dq : F.K × F.K × F.K, dConeEq F (F.zero, F.zero, F.zero) dq = F.zero) ∧
    (∀ dp : F.K × F.K,
      dConeEq F (phiA2 F (F.one, F.zero)) (dPhiA2 F (F.one, F.zero) dp) = F.zero) ∧
    (∀ dp₁ dp₂ : F.K × F.K,
      dPhiA2 F (F.one, F.zero) dp₁ = dPhiA2 F (F.one, F.zero) dp₂ → dp₁ = dp₂) ∧
    (∀ dq : F.K × F.K × F.K,
      dConeEq F (phiA2 F (F.one, F.zero)) dq = F.zero →
      ∃ dp : F.K × F.K, dPhiA2 F (F.one, F.zero) dp = dq) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    dsimp [phiA2]
    rw [f_neg_mul_neg, f_neg_mul_neg, f_neg_mul_neg]
  · intro p
    dsimp [coneEq, phiA2]
    have hmul : F.mul (F.mul p.1 p.1) (F.mul p.2 p.2) = F.mul (F.mul p.1 p.2) (F.mul p.1 p.2) := by
      rw [F.mul_assoc, ← F.mul_assoc p.1 p.2 p.2, F.mul_comm p.1 p.2,
          F.mul_assoc p.2 p.1 p.2, ← F.mul_assoc p.1 p.2 (F.mul p.1 p.2), F.mul_comm p.2 p.1]
    rw [hmul, F.add_neg]
  · intro dp
    dsimp [dPhiA2]
    simp only [f_mul_zero, f_zero_mul, F.zero_add]
  · intro dq
    dsimp [dConeEq]
    simp only [f_mul_zero, f_zero_mul, f_neg_zero, F.zero_add]
  · intro dp
    dsimp [dConeEq, phiA2, dPhiA2]
    simp only [f_mul_zero, f_zero_mul, f_neg_zero, F.zero_add]
  · intro dp₁ dp₂ h
    dsimp [dPhiA2] at h
    have h1 : F.mul (F.mul (F.add F.one F.one) F.one) dp₁.1 =
        F.mul (F.mul (F.add F.one F.one) F.one) dp₂.1 := congrArg Prod.fst h
    have h2 : F.add (F.mul F.zero dp₁.1) (F.mul F.one dp₁.2) =
        F.add (F.mul F.zero dp₂.1) (F.mul F.one dp₂.2) :=
      congrArg (fun t => t.2.1) h
    rw [f_mul_one] at h1
    rw [f_zero_mul, f_zero_mul, F.zero_add, F.zero_add, F.one_mul, F.one_mul] at h2
    exact Prod.ext (f_two_cancel F dp₁.1 dp₂.1 h1) h2
  · intro dq hdq
    dsimp [dConeEq, phiA2] at hdq
    simp only [f_mul_zero, f_zero_mul, F.one_mul, f_neg_zero, F.zero_add,
      f_add_zero] at hdq
    refine ⟨(F.mul F.half dq.1, dq.2.1), ?_⟩
    dsimp [dPhiA2]
    rw [f_mul_one, ← F.mul_assoc, F.two_mul_half, F.one_mul,
        f_zero_mul, F.zero_add, F.one_mul, f_mul_zero, f_zero_mul, ← hdq]

/-! ### 5. Part 4: Concrete smooth quotient `𝔸¹ → 𝔸¹ / μ₂ ≃ 𝔸¹` -/

private theorem part4_smooth_quotient (F : FieldCharNe2) :
    (∀ u : F.K, phiA1 F (F.neg u) = phiA1 F u) ∧
    (∀ du : F.K, dPhiA1 F F.zero du = F.zero) ∧
    (¬ ∀ w : F.K, ∃ du : F.K, dPhiA1 F F.zero du = w) ∧
    (∀ du₁ du₂ : F.K, dPhiA1 F F.one du₁ = dPhiA1 F F.one du₂ → du₁ = du₂) ∧
    (∀ w : F.K, ∃ du : F.K, dPhiA1 F F.one du = w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp [phiA1]
    exact f_neg_mul_neg F u u
  · intro du
    dsimp [dPhiA1]
    rw [f_mul_zero, f_zero_mul]
  · intro hsurj
    rcases hsurj F.one with ⟨du, hdu⟩
    dsimp [dPhiA1] at hdu
    rw [f_mul_zero, f_zero_mul] at hdu
    exact F.one_ne_zero hdu.symm
  · intro du₁ du₂ h
    dsimp [dPhiA1] at h
    rw [f_mul_one] at h
    exact f_two_cancel F du₁ du₂ h
  · intro w
    refine ⟨F.mul F.half w, ?_⟩
    dsimp [dPhiA1]
    rw [f_mul_one, ← F.mul_assoc, F.two_mul_half, F.one_mul]

end OMA.S_mo_443519

/-! ### 6. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_443519.main :=
  ⟨OMA.S_mo_443519.part1_factorization,
   OMA.S_mo_443519.part2_dimensions,
   OMA.S_mo_443519.part3_quadric_cone,
   OMA.S_mo_443519.part4_smooth_quotient⟩
