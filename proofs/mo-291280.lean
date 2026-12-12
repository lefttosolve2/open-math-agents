import OMAStatements.S_mo_291280
import Mathlib

/-!
We equip the carrier of the ring data with its `CommRing` structure and each module with its
`Module` structure (`CommRing.ofMinimalAxioms`, `Module.ofMinimalAxioms`), translate the
operations into `+`, `*`, `•`, and check each identity with `linear_combination`, using
`φ₁² + φ₂² = 1` and `φ₁ dφ₁ + φ₂ dφ₂ = 0` (Lagrange's identity gives `ω² = dφ₁² + dφ₂²`).
The Fredholm part is index bookkeeping with the axioms of the abstract system.
-/

open OMA.S_mo_291280 in
theorem OMA.solution : type_of% @OMA.S_mo_291280.main := by
  refine ⟨fun R c => ?_, fun R c => ?_, ?_⟩
  · let _ : Add R.Carrier := ⟨R.add⟩
    let _ : Mul R.Carrier := ⟨R.mul⟩
    let _ : Neg R.Carrier := ⟨R.neg⟩
    let _ : Zero R.Carrier := ⟨R.zero⟩
    let _ : One R.Carrier := ⟨R.one⟩
    let _ : CommRing R.Carrier := CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    have hRadd : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have hRmul : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
    have hRneg : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
    have hsq : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    refine ⟨fun V p => ?_, fun x y => ?_⟩
    · let _ : Add V.Vec := ⟨V.add⟩
      let _ : Neg V.Vec := ⟨V.neg⟩
      let _ : Zero V.Vec := ⟨V.zero⟩
      let _ : AddCommGroup V.Vec :=
        { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with add_comm := V.add_comm }
      let _ : SMul R.Carrier V.Vec := ⟨V.smul⟩
      let _ : Module R.Carrier V.Vec :=
        Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul
      have hVadd : ∀ u v : V.Vec, V.add u v = u + v := fun _ _ => rfl
      have hVsm : ∀ (a : R.Carrier) (u : V.Vec), V.smul a u = a • u := fun _ _ => rfl
      obtain ⟨p1, p2⟩ := p
      simp only [totalGluing, totalGluingAdj, hVadd, hVsm, hRneg, Prod.mk.injEq]
      exact ⟨⟨by linear_combination (norm := module) hsq • p1,
          by linear_combination (norm := module) hsq • p2⟩,
        ⟨by linear_combination (norm := module) hsq • p1,
          by linear_combination (norm := module) hsq • p2⟩⟩
    · simp only [pairInner, totalGluing, selfModule, hRadd, hRmul, hRneg]
      linear_combination (x.1 * y.1 + x.2 * y.2) * hsq
  · let _ : Add R.Carrier := ⟨R.add⟩
    let _ : Mul R.Carrier := ⟨R.mul⟩
    let _ : Neg R.Carrier := ⟨R.neg⟩
    let _ : Zero R.Carrier := ⟨R.zero⟩
    let _ : One R.Carrier := ⟨R.one⟩
    let _ : CommRing R.Carrier := CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    have hRadd : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have hRmul : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
    have hRneg : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
    have hRzero : R.zero = 0 := rfl
    have hsq : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    have horth : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 := c.deriv_orth
    have hω : (c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁)) * (c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁)) =
        c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂ := by
      linear_combination (c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂) * hsq -
        (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) * horth
    refine ⟨fun V D p => ?_, hω, fun x => ?_, fun h1 h2 V p => ?_⟩
    · let _ : Add V.Vec := ⟨V.add⟩
      let _ : Neg V.Vec := ⟨V.neg⟩
      let _ : Zero V.Vec := ⟨V.zero⟩
      let _ : AddCommGroup V.Vec :=
        { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with add_comm := V.add_comm }
      let _ : SMul R.Carrier V.Vec := ⟨V.smul⟩
      let _ : Module R.Carrier V.Vec :=
        Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul
      have hVadd : ∀ u v : V.Vec, V.add u v = u + v := fun _ _ => rfl
      have hVsm : ∀ (a : R.Carrier) (u : V.Vec), V.smul a u = a • u := fun _ _ => rfl
      intro q r k
      simp only [r, q, k, totalGluingAdj, totalGluing, gluingPerturb, D.map_add, D.leibniz_φ₁,
        D.leibniz_φ₂, D.leibniz_neg_φ₂]
      simp only [cutoffOmega, hVadd, hVsm, hRadd, hRmul, hRneg, Prod.mk.injEq]
      exact ⟨by linear_combination (norm := module) horth • p.1 + hsq • D.apply p.1,
        by linear_combination (norm := module) horth • p.2 + hsq • D.apply p.2⟩
    · simp only [pairInner, gluingPerturb, selfModule, cutoffOmega, hRadd, hRmul, hRneg]
      linear_combination (x.1 * x.1 + x.2 * x.2) * hω
    · let _ : Add V.Vec := ⟨V.add⟩
      let _ : Neg V.Vec := ⟨V.neg⟩
      let _ : Zero V.Vec := ⟨V.zero⟩
      let _ : AddCommGroup V.Vec :=
        { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with add_comm := V.add_comm }
      let _ : SMul R.Carrier V.Vec := ⟨V.smul⟩
      let _ : Module R.Carrier V.Vec :=
        Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul
      have hVsm : ∀ (a : R.Carrier) (u : V.Vec), V.smul a u = a • u := fun _ _ => rfl
      have hVzero : V.zero = 0 := rfl
      simp only [gluingPerturb, cutoffOmega, h1, h2, hVsm, hRadd, hRmul, hRneg, hRzero, hVzero,
        mul_zero, neg_zero, add_zero, zero_smul]
  · intro F D₁ D₂ Ds Dt h1 h2 hs ht heq
    have hfs : F.IsFredholm (F.oplus Ds Dt) := F.oplus_fred _ _ hs (F.inv_fred _ ht)
    have hf12 : F.IsFredholm (F.oplus D₁ D₂) := F.oplus_fred _ _ h1 h2
    have e1 := F.conj_index _ hfs
    have e2 := F.perturb_index _ hf12
    rw [heq] at e1
    rw [F.oplus_ker, F.oplus_coker] at e1
    rw [F.oplus_ker, F.oplus_coker] at e2
    push_cast at e1 e2
    have k0 := F.inv_ker_zero _ ht
    have c0 := F.inv_coker_zero _ ht
    refine ⟨?_, fun s1 s2 sp => ?_⟩
    · simp only [fredIndex]
      omega
    · have hsp : F.IsSurjective (F.conjugate (F.oplus Ds Dt)) := by rw [heq]; exact sp
      have hso := (F.surj_iff_coker_zero _).mp (F.conj_surj _ hsp)
      rw [F.oplus_coker] at hso
      have q1 := (F.surj_iff_coker_zero _).mp s1
      have q2 := (F.surj_iff_coker_zero _).mp s2
      refine ⟨(F.surj_iff_coker_zero _).mpr (by omega), ?_⟩
      omega
