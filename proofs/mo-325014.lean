import OMAStatements.S_mo_325014

open OMA.S_mo_325014

private lemma zmod2_case :
    ∀ a b c d e f : ZMod 2, ∃ x y z : ZMod 2, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * x * y + e * x * z + f * y * z = 0 := by
  decide

private lemma exists_sq_add_sq_eq (p : ℕ) [Fact p.Prime]
    (A B C : ZMod p) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ x y : ZMod p, A * x ^ 2 + B * y ^ 2 + C = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  let f : ZMod p → ZMod p := fun x => A * x ^ 2
  let g : ZMod p → ZMod p := fun y => -C - B * y ^ 2
  let S1 : Finset (ZMod p) := Finset.univ.image f
  let S2 : Finset (ZMod p) := Finset.univ.image g
  have hS1_bound : p + 1 ≤ 2 * S1.card := by
    have hsum : ∑ u ∈ S1, (Finset.univ.filter (fun x => f x = u)).card = p := by
      rw [← Finset.card_biUnion]
      · have huniv : S1.biUnion (fun u => Finset.univ.filter (fun x => f x = u)) = Finset.univ := by
          ext x
          simp [S1]
        rw [huniv, Finset.card_univ, hcard]
      · intro u _ v _ huv
        exact Finset.disjoint_filter.mpr (fun x _ h1 h2 => huv (h1.symm.trans h2))
    have h0_mem : (0 : ZMod p) ∈ S1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [f]⟩
    have h0_card : (Finset.univ.filter (fun x => f x = 0)).card = 1 := by
      have hfilt : Finset.univ.filter (fun x => f x = 0) = {0} := by
        ext x
        simp [f, hA]
      rw [hfilt, Finset.card_singleton]
    have hle2 : ∀ u ∈ S1, (Finset.univ.filter (fun x => f x = u)).card ≤ 2 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x0, _, rfl⟩
      have hsub : Finset.univ.filter (fun x => f x = f x0) ⊆ {x0, -x0} := by
        intro x hx
        have heq : A * x ^ 2 = A * x0 ^ 2 := (Finset.mem_filter.mp hx).2
        have hsq : x ^ 2 = x0 ^ 2 := mul_left_cancel₀ hA heq
        have hfac : (x - x0) * (x + x0) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsplit : ∑ u ∈ S1, (Finset.univ.filter (fun x => f x = u)).card =
        (Finset.univ.filter (fun x => f x = 0)).card +
        ∑ u ∈ S1.erase 0, (Finset.univ.filter (fun x => f x = u)).card :=
      (Finset.add_sum_erase S1 _ h0_mem).symm
    have herase : ∑ u ∈ S1.erase 0, (Finset.univ.filter (fun x => f x = u)).card ≤ 2 * (S1.card - 1) := by
      calc ∑ u ∈ S1.erase 0, (Finset.univ.filter (fun x => f x = u)).card
          ≤ ∑ _u ∈ S1.erase 0, 2 := Finset.sum_le_sum (fun u hu => hle2 u (Finset.mem_of_mem_erase hu))
        _ = (S1.erase 0).card * 2 := by simp
        _ = 2 * (S1.card - 1) := by rw [Finset.card_erase_of_mem h0_mem, mul_comm]
    have hpos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    omega
  have hS2_bound : p + 1 ≤ 2 * S2.card := by
    have hsum : ∑ u ∈ S2, (Finset.univ.filter (fun y => g y = u)).card = p := by
      rw [← Finset.card_biUnion]
      · have huniv : S2.biUnion (fun u => Finset.univ.filter (fun y => g y = u)) = Finset.univ := by
          ext y
          simp [S2]
        rw [huniv, Finset.card_univ, hcard]
      · intro u _ v _ huv
        exact Finset.disjoint_filter.mpr (fun y _ h1 h2 => huv (h1.symm.trans h2))
    have h0_mem : (-C : ZMod p) ∈ S2 := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [g]⟩
    have h0_card : (Finset.univ.filter (fun y => g y = -C)).card = 1 := by
      have hfilt : Finset.univ.filter (fun y => g y = -C) = {0} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, g]
        constructor
        · intro h
          have : B * y ^ 2 = 0 := by linear_combination -h
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hB)
        · rintro rfl; ring
      rw [hfilt, Finset.card_singleton]
    have hle2 : ∀ u ∈ S2, (Finset.univ.filter (fun y => g y = u)).card ≤ 2 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨y0, _, rfl⟩
      have hsub : Finset.univ.filter (fun y => g y = g y0) ⊆ {y0, -y0} := by
        intro y hy
        have heq : -C - B * y ^ 2 = -C - B * y0 ^ 2 := (Finset.mem_filter.mp hy).2
        have hBy : B * y ^ 2 = B * y0 ^ 2 := by linear_combination -heq
        have hsq : y ^ 2 = y0 ^ 2 := mul_left_cancel₀ hB hBy
        have hfac : (y - y0) * (y + y0) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsplit : ∑ u ∈ S2, (Finset.univ.filter (fun y => g y = u)).card =
        (Finset.univ.filter (fun y => g y = -C)).card +
        ∑ u ∈ S2.erase (-C), (Finset.univ.filter (fun y => g y = u)).card :=
      (Finset.add_sum_erase S2 _ h0_mem).symm
    have herase : ∑ u ∈ S2.erase (-C), (Finset.univ.filter (fun y => g y = u)).card ≤ 2 * (S2.card - 1) := by
      calc ∑ u ∈ S2.erase (-C), (Finset.univ.filter (fun y => g y = u)).card
          ≤ ∑ _u ∈ S2.erase (-C), 2 := Finset.sum_le_sum (fun u hu => hle2 u (Finset.mem_of_mem_erase hu))
        _ = (S2.erase (-C)).card * 2 := by simp
        _ = 2 * (S2.card - 1) := by rw [Finset.card_erase_of_mem h0_mem, mul_comm]
    have hpos : 1 ≤ S2.card := Finset.card_pos.mpr ⟨-C, h0_mem⟩
    omega
  have hne : (S1 ∩ S2).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hunion : (S1 ∪ S2).card = S1.card + S2.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr h)
    have hle : (S1 ∪ S2).card ≤ p := by
      calc (S1 ∪ S2).card ≤ Finset.univ.card := Finset.card_le_univ _
        _ = p := hcard
    omega
  rcases hne with ⟨u, hu⟩
  rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
  rcases Finset.mem_image.mp hu1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hu2 with ⟨y, _, hy⟩
  refine ⟨x, y, ?_⟩
  dsimp only [f, g] at hy
  linear_combination -hy

theorem OMA.solution : type_of% @OMA.S_mo_325014.main := by
  intro p _ a b c d e f
  by_cases ha : a = 0
  · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨0, 1, 0, Or.inr (Or.inl one_ne_zero), by simp [hb]⟩
  by_cases hc : c = 0
  · exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), by simp [hc]⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact zmod2_case a b c d e f
  · have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hp_prime : p.Prime := Fact.out
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ≤ p := hp_prime.two_le
      omega
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    let B : ZMod p := b - d ^ 2 / (4 * a)
    let C : ZMod p := c - e ^ 2 / (4 * a)
    let F : ZMod p := f - d * e / (2 * a)
    by_cases hB : B = 0
    · refine ⟨-(d / (2 * a)), 1, 0, Or.inr (Or.inl one_ne_zero), ?_⟩
      have hb_eq : b = d ^ 2 / (4 * a) := sub_eq_zero.mp hB
      rw [hb_eq]
      field_simp [h2, h4, ha]
      ring
    · let C' : ZMod p := C - F ^ 2 / (4 * B)
      obtain ⟨X, Y, hXY⟩ := exists_sq_add_sq_eq p a B C' ha hB
      let y : ZMod p := Y - F / (2 * B)
      let x : ZMod p := X - (d * y + e) / (2 * a)
      refine ⟨x, y, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
      have hstep1 : a * x ^ 2 + b * y ^ 2 + c * 1 ^ 2 + d * x * y + e * x * 1 + f * y * 1 =
          a * X ^ 2 + B * y ^ 2 + C + F * y := by
        dsimp only [x, B, C, F]
        field_simp [h2, h4, ha]
        ring
      have hstep2 : a * X ^ 2 + B * y ^ 2 + C + F * y = a * X ^ 2 + B * Y ^ 2 + C' := by
        dsimp only [y, C']
        field_simp [h2, h4, hB]
        ring
      rw [hstep1, hstep2, hXY]
