import OMAStatements.S_mo_331096
import Mathlib

open OMA.S_mo_331096

namespace OMA.P_mo_331096

theorem switch_update {d : ℕ} (j : Fin d) (p : Switch j) (side : Bool) :
    switchAt j (Function.update p.val j side) = p := by
  apply Subtype.ext
  simp only [switchAt, Function.update_idem]
  exact Function.update_eq_self_iff.mpr p.2.symm

theorem stage_iff {d : ℕ} (j : Fin d) (s : Controls j) (z y : Word d) :
    stage j s z = y ↔ ∀ p : Switch j,
      (fun side => readPair z p (sourceSide (s p) side)) = readPair y p := by
  constructor
  · intro H p
    funext side
    have := congrFun H (Function.update p.val j side)
    simp only [stage, switch_update, Function.update_self] at this
    exact this
  · intro H
    funext v
    have := congrFun (H (switchAt j v)) (v j)
    simp only [readPair, switchAt, Function.update_idem, Function.update_eq_self] at this
    simp only [stage, readPair, switchAt, Function.update_idem]
    exact this

theorem key {d : ℕ} (j : Fin d) (z y : Word d) :
    count (fun s : Controls j => stage j s z = y) = transfer j z y := by
  classical
  unfold count transfer
  calc ∑ s : Controls j, (if stage j s z = y then 1 else 0)
      = ∑ s : Controls j, ∏ p : Switch j,
          (if (fun side => readPair z p (sourceSide (s p) side)) = readPair y p then 1 else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.prod_boole]
        simp only [Finset.mem_univ, true_implies]
        exact if_congr (stage_iff j s z y) rfl rfl
    _ = ∏ p : Switch j, ∑ b : Bool,
          (if (fun side => readPair z p (sourceSide b side)) = readPair y p then 1 else 0) :=
        (Fintype.prod_sum (fun (p : Switch j) (b : Bool) =>
          if (fun side => readPair z p (sourceSide b side)) = readPair y p then 1 else 0)).symm
    _ = ∏ p : Switch j, pairCount (readPair z p) (readPair y p) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        simp only [Fintype.sum_bool, pairCount, sourceSide, Bool.false_eq_true, ↓reduceIte]
        rw [show (fun side => readPair z p side) = readPair z p from rfl]
        omega

theorem mult_eq {d : ℕ} : ∀ (js : List (Fin d)) (x y : Word d),
    multiplicity js x y = recurrence js x y
  | [], x, y => by
    show (∑ _a : Unit, if x = y then 1 else 0) = if x = y then 1 else 0
    simp
  | j :: js, x, y => by
    classical
    have ih := fun z => mult_eq js x z
    simp only [recurrence, ← ih]
    unfold OMA.S_mo_331096.multiplicity count
    rw [show (∑ a : Settings (j :: js), if run (j :: js) a x = y then 1 else 0) =
        ∑ a : Controls j × Settings js, if stage j a.1 (run js a.2 x) = y then 1 else 0 from rfl,
      Fintype.sum_prod_type, Finset.sum_comm]
    have hk : ∀ h : Settings js, (∑ s : Controls j, if stage j s (run js h x) = y then 1 else 0) =
        transfer j (run js h x) y := fun h => key j (run js h x) y
    rw [Finset.sum_congr rfl fun h _ => hk h]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Settings js)) (fun h => run js h x)
      (fun h => transfer j (run js h x) y)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => transfer j z y)
      fun h hh => by rw [(Finset.mem_filter.mp hh).2], Finset.sum_const, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id]

end OMA.P_mo_331096

open OMA.P_mo_331096 in
theorem OMA.solution : type_of% @OMA.S_mo_331096.main := by
  intro d w y _
  exact mult_eq _ _ _
