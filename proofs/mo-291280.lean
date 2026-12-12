import OMAStatements.S_mo_291280

/- Crux:
  ∀ (R : CommRingData) (c : CutoffPair R)
    (V : RingModule R) (D : FirstOrderOp V c) (p : V.Vec × V.Vec),
    let q := totalGluing V c p
    let r := totalGluingAdj V c (D.apply q.1, D.apply q.2)
    let k := gluingPerturb V c p
    r = (V.add (D.apply p.1) k.1, V.add (D.apply p.2) k.2)
-/

import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

open OMA.S_mo_291280

private abbrev ringOf (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

private abbrev groupOf {R : CommRingData} (V : RingModule R) : AddCommGroup V.Vec :=
  letI : Add V.Vec := ⟨V.add⟩
  letI : Neg V.Vec := ⟨V.neg⟩
  letI : Zero V.Vec := ⟨V.zero⟩
  { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with
    add_comm := V.add_comm }

private abbrev moduleOf {R : CommRingData} (V : RingModule R) :
    letI := ringOf R
    letI := groupOf V
    Module R.Carrier V.Vec := by
  letI := ringOf R
  letI := groupOf V
  exact
    { smul := V.smul
      one_smul := V.one_smul
      mul_smul := V.mul_smul
      smul_add := V.smul_add
      add_smul := V.add_smul
      smul_zero := fun a => by
        have h : V.smul a V.zero = V.add (V.smul a V.zero) (V.smul a V.zero) := by
          simpa only [V.zero_add] using V.smul_add a V.zero V.zero
        exact add_left_cancel ((V.add_zero (V.smul a V.zero)).trans h).symm
      zero_smul := fun u => by
        have h : V.smul R.zero u = V.add (V.smul R.zero u) (V.smul R.zero u) := by
          simpa only [R.zero_add] using V.add_smul R.zero R.zero u
        exact add_left_cancel ((V.add_zero (V.smul R.zero u)).trans h).symm }

theorem OMA.solution : type_of% @OMA.S_mo_291280.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R c
    letI := ringOf R
    have hsq : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    constructor
    · intro V ⟨u, v⟩
      letI := groupOf V
      letI := moduleOf V
      have cancel (b : R.Carrier) (hb : c.φ₁ * c.φ₁ + b * b = 1) :
          (c.φ₁ • (c.φ₁ • u + b • v) + (-b) • ((-b) • u + c.φ₁ • v),
           b • (c.φ₁ • u + b • v) + c.φ₁ • ((-b) • u + c.φ₁ • v)) = (u, v) := by
        apply Prod.ext
        · calc
            _ = (c.φ₁ * c.φ₁ + b * b) • u := by module
            _ = u := by rw [hb, one_smul]
        · calc
            _ = (c.φ₁ * c.φ₁ + b * b) • v := by module
            _ = v := by rw [hb, one_smul]
      have hneg : c.φ₁ * c.φ₁ + (-c.φ₂) * (-c.φ₂) = 1 := by
        simpa only [neg_mul_neg] using hsq
      have hrev := cancel (-c.φ₂) hneg
      rw [neg_neg] at hrev
      exact ⟨cancel c.φ₂ hsq, hrev⟩
    · intro ⟨u, v⟩ ⟨x, y⟩
      change
        (c.φ₁ * u + c.φ₂ * v) * (c.φ₁ * x + c.φ₂ * y) +
          ((-c.φ₂) * u + c.φ₁ * v) * ((-c.φ₂) * x + c.φ₁ * y) = u * x + v * y
      calc
        _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) * (u * x + v * y) := by ring
        _ = _ := by rw [hsq, one_mul]
  · intro R c
    letI := ringOf R
    have hsq : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    have horth : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 := c.deriv_orth
    constructor
    · intro V D ⟨u, v⟩
      letI := groupOf V
      letI := moduleOf V
      simp only [totalGluing, totalGluingAdj, gluingPerturb, D.map_add,
        D.leibniz_φ₁, D.leibniz_φ₂, D.leibniz_neg_φ₂]
      apply Prod.ext
      · change
          c.φ₁ • ((c.dφ₁ • u + c.φ₁ • D.apply u) + (c.dφ₂ • v + c.φ₂ • D.apply v)) +
            (-c.φ₂) • (((-c.dφ₂) • u + (-c.φ₂) • D.apply u) +
              (c.dφ₁ • v + c.φ₁ • D.apply v)) =
          D.apply u + (c.φ₁ * c.dφ₂ - c.φ₂ * c.dφ₁) • v
        calc
          _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • D.apply u +
                (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) • u +
                (c.φ₁ * c.dφ₂ - c.φ₂ * c.dφ₁) • v := by module
          _ = _ := by simp only [hsq, horth, one_smul, zero_smul, add_zero]
      · change
          c.φ₂ • ((c.dφ₁ • u + c.φ₁ • D.apply u) + (c.dφ₂ • v + c.φ₂ • D.apply v)) +
            c.φ₁ • (((-c.dφ₂) • u + (-c.φ₂) • D.apply u) +
              (c.dφ₁ • v + c.φ₁ • D.apply v)) =
          D.apply v + (-(c.φ₁ * c.dφ₂ - c.φ₂ * c.dφ₁)) • u
        calc
          _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • D.apply v +
                (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) • v +
                (-(c.φ₁ * c.dφ₂ - c.φ₂ * c.dφ₁)) • u := by module
          _ = _ := by simp only [hsq, horth, one_smul, zero_smul, add_zero]
    · have hOmega : cutoffOmega c * cutoffOmega c = c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂ := by
        change (c.φ₁ * c.dφ₂ - c.φ₂ * c.dφ₁) * (c.φ₁ * c.dφ₂ - c.φ₂ * c.dφ₁) = _
        calc
          _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) * (c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂) -
                (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) * (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) := by ring
          _ = _ := by rw [hsq, horth, one_mul, zero_mul, sub_zero]
      refine ⟨hOmega, ?_, ?_⟩
      · intro ⟨u, v⟩
        change (cutoffOmega c * v) * (cutoffOmega c * v) +
            ((-cutoffOmega c) * u) * ((-cutoffOmega c) * u) =
          (c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂) * (u * u + v * v)
        rw [← hOmega]
        ring
      · intro h₁ h₂ V ⟨u, v⟩
        letI := groupOf V
        letI := moduleOf V
        have hd₁ : c.dφ₁ = 0 := h₁
        have hd₂ : c.dφ₂ = 0 := h₂
        have hz : cutoffOmega c = 0 := by
          change c.φ₁ * c.dφ₂ - c.φ₂ * c.dφ₁ = 0
          simp only [hd₁, hd₂, mul_zero, sub_zero]
        change (cutoffOmega c • v, (-cutoffOmega c) • u) = (0, 0)
        simp only [hz, neg_zero, zero_smul]
  · intro F D₁ D₂ D_sharp D_tube h₁ h₂ h_sharp h_tube h_match
    have hSource := F.oplus_fred D₁ D₂ h₁ h₂
    have hTarget := F.oplus_fred D_sharp D_tube h_sharp (F.inv_fred D_tube h_tube)
    have hIndex : fredIndex F D_sharp = fredIndex F D₁ + fredIndex F D₂ := by
      calc
        fredIndex F D_sharp = fredIndex F (F.oplus D_sharp D_tube) := by
          simp only [fredIndex, F.oplus_ker, F.oplus_coker,
            F.inv_ker_zero D_tube h_tube, F.inv_coker_zero D_tube h_tube, Nat.add_zero]
        _ = fredIndex F (F.conjugate (F.oplus D_sharp D_tube)) :=
          (F.conj_index _ hTarget).symm
        _ = fredIndex F (F.perturb (F.oplus D₁ D₂)) := congrArg (fredIndex F) h_match
        _ = fredIndex F (F.oplus D₁ D₂) := F.perturb_index _ hSource
        _ = fredIndex F D₁ + fredIndex F D₂ := by
          simp only [fredIndex, F.oplus_ker, F.oplus_coker, Int.natCast_add]
          ring
    refine ⟨hIndex, ?_⟩
    intro hs₁ hs₂ hsPerturb
    have hsConj : F.IsSurjective (F.conjugate (F.oplus D_sharp D_tube)) := by
      rwa [h_match]
    have hzeroSum := (F.surj_iff_coker_zero _).mp (F.conj_surj _ hsConj)
    have hzeroSharp : F.cokerDim D_sharp = 0 := by
      simpa only [F.oplus_coker, F.inv_coker_zero D_tube h_tube, Nat.add_zero] using hzeroSum
    have hzero₁ := (F.surj_iff_coker_zero D₁).mp hs₁
    have hzero₂ := (F.surj_iff_coker_zero D₂).mp hs₂
    refine ⟨(F.surj_iff_coker_zero D_sharp).mpr hzeroSharp, ?_⟩
    simpa only [fredIndex, hzeroSharp, hzero₁, hzero₂, Int.natCast_zero, sub_zero,
      ← Int.natCast_add, Int.natCast_inj] using hIndex
