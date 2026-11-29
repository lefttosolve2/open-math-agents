import OMAStatements.S_mo_182845
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Proof of mo-182845

We prove that the transfer matrix system `system r s canonical` has determinant
with constant coefficient 1, and that multiplying the generating series of
`number r s m canonical` by this determinant yields the corresponding sum of
adjugate entries.
-/

open Finset Matrix OMA.S_mo_182845

private noncomputable def genMatrix (r s : ℕ) (canonical : Bool) :
    Matrix (State r s) (State r s) (PowerSeries ℚ) :=
  Matrix.of fun u v => PowerSeries.mk fun n => ((transfer r s canonical) ^ n) u v

private lemma map_constantCoeff_system (r s : ℕ) (canonical : Bool) :
    (system r s canonical).map PowerSeries.constantCoeff = 1 := by
  ext u v
  simp [system, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

private lemma transfer_pow_apply (r s : ℕ) (canonical : Bool) :
    ∀ (n : ℕ) (u v : State r s),
      ((transfer r s canonical) ^ n) u v =
        ∑ w : Fin n → Move r s, if readWord canonical n u w = some v then (1 : ℚ) else 0
  | 0, u, v => by
    simp [Matrix.one_apply, readWord]
  | n + 1, u, v => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [transfer_pow_apply r s canonical n, transfer, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hlhs :
        (∑ e : Move r s, ∑ mid : State r s,
            (if legal canonical u e ∧ advance u e = mid then (1 : ℚ) else 0) *
              ∑ w' : Fin n → Move r s,
                if readWord canonical n mid w' = some v then (1 : ℚ) else 0) =
        ∑ e : Move r s, ∑ w' : Fin n → Move r s,
            if (if legal canonical u e then readWord canonical n (advance u e) w' else none) =
              some v then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hleg : legal canonical u e
      · simp [hleg]
      · simp [hleg]
    rw [hlhs, ← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Move r s)).symm _ _ ?_
    intro w
    change (if readWord canonical (n + 1) u w = some v then (1 : ℚ) else 0) =
      if (if legal canonical u (w 0) then readWord canonical n (advance u (w 0)) (Fin.tail w)
        else none) = some v then (1 : ℚ) else 0
    rfl

private lemma number_cast_eq (r s m : ℕ) (canonical : Bool) (n : ℕ) :
    (number r s m canonical n : ℚ) =
      ∑ a : Fin r, if starts canonical a then
        ∑ u : State r s, if finishes m a u then ((transfer r s canonical) ^ n) (a, ∅) u else 0
      else 0 := by
  simp only [number, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp_rw [transfer_pow_apply]
    have hswap :
        (∑ u : State r s, if finishes m a u then
            ∑ w : Fin n → Move r s,
              if readWord canonical n (a, ∅) w = some u then (1 : ℚ) else 0
          else 0) =
        ∑ w : Fin n → Move r s, ∑ u : State r s,
          if finishes m a u ∧ readWord canonical n (a, ∅) w = some u then (1 : ℚ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hf
      · simp [hf]
      · simp [hf]
    rw [hswap]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases h : readWord canonical n (a, ∅) w with
    | none => simp
    | some u₀ =>
      simp only [Option.any_some, Option.some.injEq]
      symm
      calc
        (∑ u : State r s, if finishes m a u ∧ u₀ = u then (1 : ℚ) else 0) =
            ∑ u : State r s, if u = u₀ then (if finishes m a u then (1 : ℚ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u = u₀
          · subst hu; simp
          · simp [hu, Ne.symm hu]
        _ = if finishes m a u₀ then (1 : ℚ) else 0 := by simp
  · rfl

private lemma system_mul_genMatrix (r s : ℕ) (canonical : Bool) :
    system r s canonical * genMatrix r s canonical = 1 := by
  ext u v n
  have hmul : (system r s canonical * genMatrix r s canonical) u v =
      genMatrix r s canonical u v -
        PowerSeries.X *
          (((transfer r s canonical).map PowerSeries.C) * genMatrix r s canonical) u v := by
    have h : system r s canonical * genMatrix r s canonical =
        genMatrix r s canonical -
          (PowerSeries.X : PowerSeries ℚ) •
            (((transfer r s canonical).map PowerSeries.C) * genMatrix r s canonical) := by
      rw [system, sub_mul, one_mul, Matrix.smul_mul]
    rw [h, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hmul, map_sub]
  cases n with
  | zero =>
    simp [genMatrix, Matrix.one_apply, apply_ite]
  | succ n =>
    simp only [PowerSeries.coeff_succ_X_mul, genMatrix, Matrix.of_apply, PowerSeries.coeff_mk,
      Matrix.mul_apply, Matrix.map_apply, map_sum, PowerSeries.coeff_C_mul]
    have hpow : ((transfer r s canonical) ^ (n + 1)) u v =
        ∑ mid : State r s, transfer r s canonical u mid * ((transfer r s canonical) ^ n) mid v := by
      rw [pow_succ', Matrix.mul_apply]
    rw [hpow, sub_self, Matrix.one_apply]
    split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_182845.main := by
  intro r s m canonical
  dsimp only
  set K := system r s canonical
  set G := genMatrix r s canonical
  constructor
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_constantCoeff_system, Matrix.det_one]
  · have hKG : K * G = 1 := system_mul_genMatrix r s canonical
    have hdetG : K.det • G = K.adjugate := by
      calc
        K.det • G = (K.det • (1 : Matrix (State r s) (State r s) (PowerSeries ℚ))) * G := by
          rw [Matrix.smul_mul, one_mul]
        _ = (K.adjugate * K) * G := by rw [Matrix.adjugate_mul]
        _ = K.adjugate * (K * G) := by rw [Matrix.mul_assoc]
        _ = K.adjugate := by rw [hKG, mul_one]
    have hdetG_apply : ∀ u v, K.det * G u v = K.adjugate u v := fun u v => by
      have h := congr_fun (congr_fun hdetG u) v
      simpa [Matrix.smul_apply, smul_eq_mul] using h
    have hgf : PowerSeries.mk (fun n => (number r s m canonical n : ℚ)) =
        ∑ a : Fin r, if starts canonical a then
          ∑ u : State r s, if finishes m a u then G (a, ∅) u else 0
        else 0 := by
      ext n
      simp [G, genMatrix, number_cast_eq, map_sum, apply_ite]
    rw [hgf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · exact hdetG_apply (a, ∅) u
      · simp
    · simp
