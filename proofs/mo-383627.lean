import OMAStatements.S_mo_383627
import Mathlib

private def wt {α : Type} [Zero α] [DecidableEq α] (v : Fin 4 → α) : ℕ := ∑ i, if v i = 0 then 0 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma count4 : Fintype.card {v : Fin 4 → Fin 4 // v ≠ 0 ∧ 2 ∣ wt v} = 45 * 3 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := by
  intro F _ _ _ hc
  classical
  have h4 := Nat.cast_card_eq_zero F
  rw [hc] at h4
  have h2 : (2 : F) = 0 := by
    have h : (2 : F) * 2 = 0 := by convert h4 using 1 <;> norm_num
    exact (mul_eq_zero.mp h).elim id id
  letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero (by decide)).2 h2
  let d := Fintype.equivFinOfCardEq hc
  let e := d.trans (Equiv.swap (d 0) 0)
  have ez : e 0 = 0 := Equiv.swap_apply_left _ _
  have ez' (a : F) : e a = 0 ↔ a = 0 := by rw [← ez, e.injective.eq_iff]
  let E := (Equiv.refl (Fin 4)).arrowCongr e
  have en (v : Fin 4 → F) : E v = 0 ↔ v = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    exact forall_congr' (fun i => ez' (v i))
  have ew (v : Fin 4 → F) : wt (E v) = wt v := by
    unfold wt
    change (∑ i, if e (v i) = 0 then 0 else 1) = _
    simp only [ez']
  have pw (a : F) : a * a ^ 2 = if a = 0 then 0 else 1 := by
    split_ifs with h
    · simp [h]
    · have k := FiniteField.pow_card_sub_one_eq_one a h
      rw [hc] at k
      convert k using 1 <;> ring
  apply (Fintype.card_congr (E.subtypeEquiv (by
    intro v
    change (v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0) ↔ (E v ≠ 0 ∧ 2 ∣ wt (E v))
    constructor
    · rintro ⟨hv, hs⟩
      refine ⟨?_, ?_⟩
      · exact fun hz => hv (en v |>.mp hz)
      · rw [ew]
        have : (∑ i, if v i = 0 then 0 else 1 : F) = 0 := by simpa [pw] using hs
        exact (CharP.cast_eq_zero_iff F 2 _).mp (by simpa [wt, apply_ite] using this)
    · rintro ⟨hv, hp⟩
      refine ⟨?_, ?_⟩
      · intro hz
        apply hv
        exact en v |>.mpr hz
      · rw [ew] at hp
        have hh := (CharP.cast_eq_zero_iff F 2 _).mpr hp
        simpa [pw, wt, apply_ite] using hh))
  ).trans count4
