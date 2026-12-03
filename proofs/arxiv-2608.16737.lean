import OMAStatements.S_arxiv_2608_16737

namespace OMA.X_arxiv_2608_16737

open Finset Polynomial Set

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def elem (k : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ T ∈ Finset.univ.powersetCard k, ∏ i ∈ T, x i

private noncomputable def energy (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

private noncomputable def smooth (x : ι → ℝ) (i j : ι) (t : ι) : ℝ :=
  if t = i ∨ t = j then (x i + x j) / 2 else x t

private abbrev rest (i j : ι) : Finset ι := (Finset.univ.erase i).erase j

private lemma split_sum (f : ι → ℝ) {i j : ι} (h : i ≠ j) :
    ∑ t, f t = (∑ t ∈ rest i j, f t) + f j + f i := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨h.symm, mem_univ _⟩),
    sum_erase_add _ _ (mem_univ _)]

private lemma split_prod (f : ι → ℝ[X]) {i j : ι} (h : i ≠ j) :
    ∏ t, f t = (∏ t ∈ rest i j, f t) * f j * f i := by
  rw [prod_erase_mul _ _ (mem_erase.mpr ⟨h.symm, mem_univ _⟩),
    prod_erase_mul _ _ (mem_univ _)]

private lemma sum_smooth (x : ι → ℝ) {i j : ι} (h : i ≠ j) :
    ∑ t, smooth x i j t = ∑ t, x t := by
  rw [split_sum _ h, split_sum x h]
  have hr : ∑ t ∈ rest i j, smooth x i j t = ∑ t ∈ rest i j, x t := by
    apply sum_congr rfl
    intro t ht
    simp [smooth, (mem_erase.mp ht).2 |> mem_erase.mp |>.1, (mem_erase.mp ht).1]
  rw [hr]
  simp only [smooth, or_true, true_or, if_true]
  ring

private lemma energy_smooth (x : ι → ℝ) {i j : ι} (h : x i ≠ x j) :
    energy (smooth x i j) < energy x := by
  have hn : i ≠ j := fun e ↦ h (e ▸ rfl)
  unfold energy
  rw [split_sum _ hn, split_sum (fun i ↦ x i ^ 2) hn]
  have hr : ∑ t ∈ rest i j, smooth x i j t ^ 2 = ∑ t ∈ rest i j, x t ^ 2 := by
    apply sum_congr rfl
    intro t ht
    simp [smooth, (mem_erase.mp ht).2 |> mem_erase.mp |>.1, (mem_erase.mp ht).1]
  rw [hr]
  simp only [smooth, or_true, true_or, if_true]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

private lemma coeff_nonneg_prod (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∀ n, 0 ≤ (∏ i ∈ s, (X + C (x i))).coeff n := by
  induction s using Finset.induction_on with
  | empty =>
      intro n
      by_cases h : n = 0 <;> simp [coeff_one, h]
  | insert i s hi ih =>
      intro n
      rw [prod_insert hi, coeff_mul]
      apply sum_nonneg
      intro ij _
      apply mul_nonneg _ (ih _)
      rw [coeff_add]
      apply add_nonneg
      · rw [coeff_X]
        split <;> norm_num
      · rw [coeff_C]
        split <;> simp [hx i]

private lemma elem_smooth {k : ℕ} (hk : k ≤ Fintype.card ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {i j : ι} (h : i ≠ j) : elem k x ≤ elem k (smooth x i j) := by
  let n := Fintype.card ι - k
  have hn : n ≤ Finset.univ.card (α := ι) := by simp [n]
  have hcoeff (z : ι → ℝ) : (∏ t, (X + C (z t))).coeff n = elem k z := by
    rw [Finset.prod_X_add_C_coeff _ _ hn]
    simp [n, elem, Nat.sub_sub_self hk]
  rw [← hcoeff x, ← hcoeff (smooth x i j), split_prod _ h, split_prod _ h]
  let A := (x i + x j) / 2
  let R : ℝ[X] := ∏ t ∈ rest i j, (X + C (x t))
  have hrest : ∏ t ∈ rest i j, (X + C (smooth x i j t)) = R := by
    apply prod_congr rfl
    intro t ht
    simp [smooth, (mem_erase.mp ht).2 |> mem_erase.mp |>.1, (mem_erase.mp ht).1]
  rw [hrest]
  simp only [smooth, or_true, true_or, if_true]
  change (R * (X + C (x j)) * (X + C (x i))).coeff n ≤
    (R * (X + C A) * (X + C A)).coeff n
  have hquad : ((X + C A) * (X + C A) : ℝ[X]) =
      (X + C (x j)) * (X + C (x i)) + C (A ^ 2 - x j * x i) := by
    have hsum : A + A = x j + x i := by unfold A; ring
    have hc : C (A ^ 2 - x j * x i) =
        C A ^ 2 - (C (x j) * C (x i) : ℝ[X]) := by simp only [map_sub, map_pow, map_mul]
    have ha : C A + C A = (C (x j) + C (x i) : ℝ[X]) := by
      simpa only [map_add] using congrArg (C : ℝ →+* ℝ[X]) hsum
    calc
      _ = X ^ 2 + (C A + C A) * X + C A ^ 2 := by ring
      _ = _ := by rw [hc, ha]; ring
  rw [mul_assoc R (X + C (x j)), mul_assoc R (X + C A), hquad, mul_add R,
    coeff_add, le_add_iff_nonneg_right]
  rw [mul_comm, coeff_C_mul]
  exact mul_nonneg (by unfold A; nlinarith [sq_nonneg (x i - x j)])
    (coeff_nonneg_prod (rest i j) x hx n)

private lemma elem_continuous (k : ℕ) : Continuous (elem k : (ι → ℝ) → ℝ) := by
  unfold elem
  fun_prop

private lemma energy_continuous : Continuous (energy : (ι → ℝ) → ℝ) := by
  unfold energy
  fun_prop

private lemma all_equal_max [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    elem k x ≤ elem k (fun _ : ι ↦ (∑ i, x i) / Fintype.card ι) := by
  let s := ∑ i, x i
  let Q : Set (ι → ℝ) := {y | ∀ i, y i ∈ Icc 0 s} ∩ {y | ∑ i, y i = s}
  have hsum : Continuous (fun y : ι → ℝ ↦ ∑ i, y i) := by fun_prop
  have hbox : IsCompact {y : ι → ℝ | ∀ i, y i ∈ Icc 0 s} :=
    isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
  have hQc : IsCompact Q := by
    exact hbox.inter_right (isClosed_eq hsum (continuous_const (y := s)))
  have hmem (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (hs : ∑ i, y i = s) : y ∈ Q := by
    refine ⟨fun i ↦ ⟨hy i, ?_⟩, hs⟩
    rw [← hs]
    exact single_le_sum (fun t _ ↦ hy t) (mem_univ _)
  have hxq := hmem x hx rfl
  obtain ⟨y, hy, hymax⟩ := hQc.exists_isMaxOn ⟨x, hxq⟩ (elem_continuous k).continuousOn
  let Q' := Q ∩ {z | elem k z = elem k y}
  have hQ' : IsCompact Q' :=
    hQc.inter_right (isClosed_eq (elem_continuous k) continuous_const)
  obtain ⟨z, hz, hzmin⟩ := hQ'.exists_isMinOn ⟨y, hy, rfl⟩ energy_continuous.continuousOn
  have hzconst (i j : ι) : z i = z j := by
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    have hz0 : ∀ t, 0 ≤ z t := fun t ↦ (hz.1.1 t).1
    let w := smooth z i j
    have hw0 (t : ι) : 0 ≤ w t := by
      unfold w smooth
      split
      · exact div_nonneg (add_nonneg (hz0 i) (hz0 j)) (by norm_num)
      · exact hz0 t
    have hwq : w ∈ Q := hmem w hw0 ((sum_smooth z hij).trans hz.1.2)
    have hwl := elem_smooth hk z hz0 hij
    have he : elem k y ≤ elem k w := hz.2 ▸ hwl
    have hwq' : w ∈ Q' := ⟨hwq, le_antisymm (hymax hwq) he⟩
    exact (not_lt_of_ge (hzmin hwq')) (energy_smooth z hne)
  obtain ⟨t⟩ := ‹Nonempty ι›
  have hsz : (Fintype.card ι : ℝ) * z t = s := by
    calc
      _ = ∑ i : ι, z t := by simp
      _ = ∑ i, z i := sum_congr rfl (fun i _ ↦ hzconst t i)
      _ = s := hz.1.2
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hzflat : z = fun _ ↦ s / Fintype.card ι := by
    funext i
    exact (eq_div_iff hcard).mpr (by rw [hzconst i t, mul_comm]; exact hsz)
  rw [← hzflat, hz.2]
  exact hymax hxq

end OMA.X_arxiv_2608_16737

open OMA.X_arxiv_2608_16737 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737.main := by
  intro h b hb k
  by_cases hk : k ≤ h
  · cases h with
    | zero =>
        have he : k = 0 := by omega
        subst k
        simp
    | succ h =>
        have hh : k ≤ Fintype.card (Fin (h+1)) := by simpa using hk
        let z : ℝ := (∑ i, b i) / (h + 1 : ℕ)
        have hflat : elem k (fun _ : Fin (h + 1) ↦ z) = ((h+1).choose k : ℝ) * z ^ k := by
          unfold elem
          calc
            _ = ∑ T ∈ (univ : Finset (Fin (h + 1))).powersetCard k, z ^ k := by
              apply sum_congr rfl
              intro T hT
              rw [prod_const, (mem_powersetCard.mp hT).2]
            _ = _ := by simp [card_powersetCard, nsmul_eq_mul]
        have he : elem k b ≤ elem k (fun _ : Fin (h + 1) ↦ z) := by
          simpa only [Fintype.card_fin, z] using (all_equal_max b hb hh)
        rw [hflat] at he
        exact he
  · rw [powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hk), sum_empty,
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp
