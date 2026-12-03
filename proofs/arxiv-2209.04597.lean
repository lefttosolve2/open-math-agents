import OMAStatements.S_arxiv_2209_04597
import Mathlib

lemma OMA.A2209.L1 (u : Finset ℕ) (hu : (u : Set ℕ).Pairwise Nat.Coprime) (j : ℕ) :
    ∏ c ∈ u, (if c ∣ j then (c : ℤ) else 0) =
      if (∏ c ∈ u, c) ∣ j then ((∏ c ∈ u, c : ℕ) : ℤ) else 0 := by
  by_cases h : ∀ c ∈ u, c ∣ j
  · have hd : (∏ c ∈ u, (c : ℤ)) ∣ (j : ℤ) := by
      refine Finset.prod_dvd_of_coprime ?_ (fun c hc => Int.natCast_dvd_natCast.mpr (h c hc))
      intro a ha b hb hab
      exact Nat.isCoprime_iff_coprime.mpr (hu ha hb hab)
    rw [← Nat.cast_prod, Int.natCast_dvd_natCast] at hd
    rw [if_pos hd, Nat.cast_prod]
    exact Finset.prod_congr rfl (fun c hc => if_pos (h c hc))
  · push Not at h
    obtain ⟨c, hc, hcj⟩ := h
    rw [Finset.prod_eq_zero hc (if_neg hcj), if_neg]
    exact fun h2 => hcj (dvd_trans (Finset.dvd_prod_of_mem _ hc) h2)

lemma OMA.A2209.L2 (P m : ℕ) (hP : 0 < P) :
    ∑ j ∈ Finset.range (P * m), (if P ∣ j then (P : ℤ) else 0) = P * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range P, (if P ∣ P * m + x then (P : ℤ) else 0) = P := by
      simp_rw [Nat.dvd_add_right (dvd_mul_right P m)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      have hf : Finset.filter (fun x => P ∣ x) (Finset.range P) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          exact Nat.eq_zero_of_dvd_of_lt h2 h1
        · rintro rfl
          exact ⟨hP, dvd_zero P⟩
      rw [hf]
      simp
    rw [this]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := by
  intro C d hne hpos hcop hd0 hdvd
  have key : ∀ j, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) =
      ∏ c ∈ C, ((-1 : ℤ) + (if c ∣ j then (c : ℤ) else 0)) := by
    intro j
    refine Finset.prod_congr rfl (fun c _ => ?_)
    split_ifs <;> ring
  simp_rw [key, Finset.prod_add]
  rw [Finset.sum_comm]
  have term : ∀ t ∈ C.powerset, ∑ j ∈ Finset.range d,
      (∏ i ∈ t, (-1 : ℤ)) * ∏ i ∈ C \ t, (if i ∣ j then (i : ℤ) else 0) = (-1) ^ t.card * d := by
    intro t _
    have hu : ((C \ t : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (by simp [Finset.coe_sdiff, Set.diff_subset])
    simp_rw [OMA.A2209.L1 _ hu, Finset.prod_const, ← Finset.mul_sum]
    set P := ∏ c ∈ C \ t, c
    have hPpos : 0 < P := Finset.prod_pos (fun c hc => hpos c (Finset.mem_sdiff.mp hc).1)
    have hPd : P ∣ d := by
      have : (∏ c ∈ C \ t, (c : ℤ)) ∣ (d : ℤ) := by
        refine Finset.prod_dvd_of_coprime ?_
          (fun c hc => Int.natCast_dvd_natCast.mpr (hdvd c (Finset.mem_sdiff.mp hc).1))
        intro a ha b hb hab
        exact Nat.isCoprime_iff_coprime.mpr (hu ha hb hab)
      rwa [← Nat.cast_prod, Int.natCast_dvd_natCast] at this
    obtain ⟨m, hm⟩ := hPd
    rw [hm, OMA.A2209.L2 P m hPpos]
    push_cast
    ring
  rw [Finset.sum_congr rfl term, ← Finset.sum_mul,
    Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_mul]
