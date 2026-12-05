import OMAStatements.S_mo_372475
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace OMA.S_mo_372475

open HahnSeries

private def centers : Fin 3 → ℂ := ![0, 1, 3]

private theorem centers_injective : Function.Injective centers := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [centers] at h

private theorem order_const {c : ℂ} (hc : c ≠ 0) :
    (HahnSeries.C c : Series).orderTop = 0 := by
  simpa only [HahnSeries.C_apply, WithTop.coe_zero] using
    (HahnSeries.orderTop_single (a := (0 : ℝ)) hc)

private theorem shift_center (z : Series) (a b : ℂ) :
    z - HahnSeries.C b = (z - HahnSeries.C a) + HahnSeries.C (a - b) := by
  rw [map_sub]
  abel

private theorem order_shift_of_neg (z : Series) (a b : ℂ)
    (h : (z - HahnSeries.C a).orderTop < 0) :
    (z - HahnSeries.C b).orderTop = (z - HahnSeries.C a).orderTop := by
  by_cases hab : a = b
  · subst b
    rfl
  rw [shift_center z a b]
  apply HahnSeries.orderTop_add_eq_left
  rwa [order_const (sub_ne_zero.mpr hab)]

private theorem order_shift_of_pos (z : Series) (a b : ℂ) (hab : a ≠ b)
    (h : 0 < (z - HahnSeries.C a).orderTop) :
    (z - HahnSeries.C b).orderTop = 0 := by
  have hlt : (HahnSeries.C (a - b) : Series).orderTop < (z - HahnSeries.C a).orderTop := by
    rwa [order_const (sub_ne_zero.mpr hab)]
  rw [shift_center z a b, HahnSeries.orderTop_add_eq_right hlt,
    order_const (sub_ne_zero.mpr hab)]

private theorem origin_vector : (0 : Fin 3 → ℝ) ∈ tropicalization centers := by
  refine ⟨HahnSeries.C (2 : ℂ), ?_⟩
  intro i
  change (HahnSeries.C (2 : ℂ) - HahnSeries.C (centers i) : Series).orderTop = 0
  rw [← map_sub]
  apply order_const
  fin_cases i <;> norm_num [centers]

private theorem ray_zero (i : Fin 4) : ray i 0 = 0 := by
  funext j
  by_cases hi : i.val < 3 <;> simp [ray, hi]

private theorem ray_mem (i : Fin 4) (r : ℝ) (hr : 0 ≤ r) :
    ray i r ∈ tropicalization centers := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · rw [ray_zero]
    exact origin_vector
  by_cases hi : i.val < 3
  · let i' : Fin 3 := ⟨i.val, hi⟩
    let z : Series := HahnSeries.C (centers i') + single r (1 : ℂ)
    have hz : (z - HahnSeries.C (centers i')).orderTop = (r : WithTop ℝ) := by
      simp [z, HahnSeries.orderTop_single (one_ne_zero : (1 : ℂ) ≠ 0)]
    refine ⟨z, fun j => ?_⟩
    by_cases hji : j = i'
    · subst j
      simpa [ray, hi, i'] using hz
    · have hcenters : centers i' ≠ centers j := centers_injective.ne (fun h => hji h.symm)
      have h := order_shift_of_pos z (centers i') (centers j) hcenters
        (by rw [hz]; exact_mod_cast hr)
      simpa [ray, hi, Pi.single_apply, i', hji] using h
  · let z : Series := single (-r) (1 : ℂ)
    have hz : (z - HahnSeries.C (centers 0)).orderTop = ((-r : ℝ) : WithTop ℝ) := by
      simp [z, centers, HahnSeries.orderTop_single (one_ne_zero : (1 : ℂ) ≠ 0)]
    refine ⟨z, fun j => ?_⟩
    rw [order_shift_of_neg z (centers 0) (centers j) (by rw [hz]; exact_mod_cast neg_neg_of_pos hr), hz]
    simp [ray, hi]

private theorem member_is_ray {w : Fin 3 → ℝ} (hw : w ∈ tropicalization centers) :
    ∃ (i : Fin 4) (r : ℝ), 0 ≤ r ∧ ray i r = w := by
  obtain ⟨z, hzw⟩ := hw
  by_cases hn : ∃ i, w i < 0
  · obtain ⟨i, hwi⟩ := hn
    refine ⟨3, -w i, by linarith, ?_⟩
    funext j
    have hij := order_shift_of_neg z (centers i) (centers j)
      (by rw [hzw i]; exact_mod_cast hwi)
    rw [hzw j, hzw i] at hij
    have hj : w j = w i := by exact_mod_cast hij
    simpa [ray] using hj.symm
  · push Not at hn
    by_cases hp : ∃ i, 0 < w i
    · obtain ⟨i, hwi⟩ := hp
      let l : Fin 4 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
      refine ⟨l, w i, hwi.le, ?_⟩
      funext j
      have hl : l.val < 3 := i.isLt
      by_cases hj : j = i
      · subst j
        simp [ray, hl, l]
      · have hcenters : centers i ≠ centers j := centers_injective.ne (fun h => hj h.symm)
        have hv := order_shift_of_pos z (centers i) (centers j) hcenters
          (by rw [hzw i]; exact_mod_cast hwi)
        rw [hzw j] at hv
        have hwj : w j = 0 := by exact_mod_cast hv
        simp [ray, hl, l, hj, hwj]
    · push Not at hp
      refine ⟨0, 0, le_rfl, ?_⟩
      rw [ray_zero]
      funext j
      exact (le_antisymm (hp j) (hn j)).symm

private theorem ray_eq_ray (i j : Fin 4) (r s : ℝ) (_hr : 0 ≤ r) (_hs : 0 ≤ s) :
    ray i r = ray j s ↔ r = s ∧ (i = j ∨ r = 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [ray, funext_iff, Fin.forall_fin_succ, Pi.single_apply] <;> grind

private theorem swap_not_lifted :
    Equiv.swap (0 : Fin 4) 1 ∉ liftedPermutations centers := by
  rintro ⟨A, B, C, D, hdet, h⟩
  have h0 : B = D := by simpa [puncture, centers, Equiv.swap_apply_def] using h 0
  have h1 : A + B = 0 := by simpa [puncture, centers, Equiv.swap_apply_def] using h 1
  have h2 : A * 3 + B = (C * 3 + D) * 3 := by
    simpa [puncture, centers, Equiv.swap_apply_def] using h 2
  have h3 : C = 0 := by simpa [puncture, centers, Equiv.swap_apply_def] using (h 3).symm
  have hB : B = 0 := by linear_combination (h2 + 9 * h3 - 3 * h1 - 3 * h0) / (-5 : ℂ)
  have hA : A = 0 := by linear_combination h1 - hB
  simp [hA, hB] at hdet

end OMA.S_mo_372475

open OMA.S_mo_372475

theorem OMA.solution : type_of% @OMA.S_mo_372475.main := by
  refine ⟨centers, centers_injective, ?_, ray_eq_ray, ?_, ?_⟩
  · ext w
    exact ⟨member_is_ray, fun ⟨i, r, hr, he⟩ => he ▸ ray_mem i r hr⟩
  · intro σ i j r s
    simp [rayDistance, σ.injective.eq_iff]
  · have hproper : liftedPermutations centers ⊂ (Set.univ : Set (Equiv.Perm (Fin 4))) := by
      refine Set.ssubset_univ_iff.mpr ?_
      intro he
      exact swap_not_lifted (he.symm ▸ Set.mem_univ _)
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using Set.ncard_lt_ncard hproper
