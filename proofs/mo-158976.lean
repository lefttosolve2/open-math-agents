import OMAStatements.S_mo_158976

namespace OMA.S_mo_158976

open Finset

private theorem sum_single_spike {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : ℤ) :
    (∑ j, if j = i then a else (-1 : ℤ)) = a + 1 - (Fintype.card ι : ℤ) := by
  have ht : (∑ j ∈ univ.erase i, if j = i then a else (-1 : ℤ)) =
      ∑ _ ∈ univ.erase i, (-1 : ℤ) := by
    apply sum_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  calc
    _ = (∑ j ∈ univ.erase i, if j = i then a else (-1 : ℤ)) + a := by
      simpa only [if_true, if_pos rfl] using
        (sum_erase_add univ (fun j => if j = i then a else (-1 : ℤ)) (mem_univ i)).symm
    _ = a + 1 - (Fintype.card ι : ℤ) := by
      rw [ht, sum_const, card_erase_of_mem (mem_univ i), card_univ]
      simp only [nsmul_eq_mul, Nat.cast_sub hcard, Nat.cast_one]
      ring

private theorem ample : AnticanonicalAmple := by
  intro i j b
  let t : ℤ := if b then 1 else -1
  let u : Ray → ℤ
    | .inl (.inl k) => if k = i then 6*t+6 else -1
    | .inl (.inr k) => if k = j then 1-t else -1
    | .inr k => if k then t else -t
  have ht : -1 ≤ t ∧ t ≤ 1 := by cases b <;> norm_num [t]
  have huT : u (fiber true) = t := rfl
  have hx : (∑ i, u (wide i)) = 6*t := by
    simp only [u, wide, sum_single_spike, Fintype.card_fin, Nat.cast_ofNat]
    omega
  have hy : (∑ j, u (narrow j)) = -t := by
    simp only [u, narrow, sum_single_spike, Fintype.card_fin, Nat.cast_ofNat]
    omega
  refine ⟨u, ⟨hx, hy, rfl⟩, ?_, ?_, ?_, ?_⟩
  · have h : 0 ≤ 6*t+6 := by linarith [ht.1]
    simpa [u, wide] using h
  · have h : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    simpa [u, narrow] using h
  · cases b <;> norm_num [u, t, fiber]
  · intro a hw hn hb
    rcases a with (k | k) | k
    · have hki : k ≠ i := fun h => hw (h ▸ rfl)
      simp [u, hki]
    · have hkj : k ≠ j := fun h => hn (h ▸ rfl)
      simp [u, hkj]
    · have hkb : k ≠ b := fun h => hb (h ▸ rfl)
      cases k <;> cases b <;> simp_all [u, t]

private theorem symmetric : Reductive := by
  intro u ⟨⟨hx, hy, hf⟩, a, ha, hrest⟩
  classical
  let t := u (fiber true)
  have ht0 : t = 0 := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have hax : a = fiber true := by
        by_contra hn
        exact (not_le_of_gt ht) (hrest _ (Ne.symm hn))
      have hpos : 0 ≤ ∑ i, u (wide i) := sum_nonneg fun i _ =>
        hrest _ (by rw [hax]; exact Sum.inl_ne_inr)
      omega
    · exact ht
    · have hax : a = fiber false := by
        by_contra hn
        have hp := hrest _ (Ne.symm hn)
        change 0 < u (fiber true) at ht
        omega
      have hpos : 0 ≤ ∑ j, u (narrow j) := sum_nonneg fun j _ =>
        hrest _ (by rw [hax]; exact Sum.inl_ne_inr)
      change 0 < u (fiber true) at ht
      omega
  change u (fiber true) = 0 at ht0
  have hsum : (∑ r : Ray, u r) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    change (∑ i, u (wide i)) + (∑ j, u (narrow j)) +
      (u (fiber true) + u (fiber false)) = 0
    omega
  let s := (univ : Finset Ray).erase a
  have hs : (∑ r ∈ s, u r) = 1 := by
    have := sum_erase_add (univ : Finset Ray) u (mem_univ a)
    dsimp [s]
    omega
  have hsn : ∀ r ∈ s, 0 ≤ u r := fun r hr => hrest r (mem_erase.mp hr).1
  obtain ⟨c, hc, hcp⟩ : ∃ c ∈ s, 0 < u c := by
    by_contra! hh
    have hz : ∀ c ∈ s, u c = 0 := fun c hc => le_antisymm (hh c hc) (hsn c hc)
    rw [sum_eq_zero hz] at hs
    omega
  have hcu : u c = 1 := by
    have := single_le_sum hsn hc
    omega
  have hsz : (∑ r ∈ s.erase c, u r) = 0 := by
    have := sum_erase_add s u hc
    omega
  refine ⟨⟨by simpa [sum_neg_distrib] using congrArg Neg.neg hx,
      by simpa [sum_neg_distrib] using congrArg Neg.neg hy, ?_⟩, c, ?_, fun r hr => ?_⟩
  · change -u (fiber false) = -(-u (fiber true))
    rw [hf]
  · change -u c = -1
    rw [hcu]
  · change 0 ≤ -u r
    by_cases hra : r = a
    · subst r
      omega
    · have hz : r ∈ s.erase c := mem_erase.mpr ⟨hr, mem_erase.mpr ⟨hra, mem_univ _⟩⟩
      have hle := single_le_sum (fun i hi => hsn i (mem_erase.mp hi).2) hz
      omega

end OMA.S_mo_158976

theorem OMA.solution : type_of% @OMA.S_mo_158976.main := by
  refine ⟨OMA.S_mo_158976.ample, OMA.S_mo_158976.symmetric, ?_⟩
  decide
