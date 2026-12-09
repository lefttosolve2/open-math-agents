import OMAStatements.S_mo_316102

open OMA.S_mo_316102

namespace OMA.P316102

theorem act_e {m n : ℕ} (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (a : Fin m ⊕ Fin n) :
    act w (e a) = e (Equiv.sumCongr w.1 w.2 a) := by
  funext x
  simp only [act, e, Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

theorem act_sub {m n : ℕ} (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (u v : Wt m n) :
    act w (u - v) = act w u - act w v := rfl

theorem e_sub_inj {m n : ℕ} {a b c d : Fin m ⊕ Fin n} (hab : a ≠ b)
    (h : e a - e b = e c - e d) : a = c ∧ b = d := by
  have h1 := congrFun h a
  have h2 := congrFun h b
  have hba : b ≠ a := Ne.symm hab
  simp only [e, Pi.sub_apply, Pi.single_apply, if_true, hab, hba, if_false] at h1 h2
  constructor
  · by_contra hc
    simp only [hc, if_false] at h1
    split_ifs at h1 <;> omega
  · by_contra hd
    simp only [hd, if_false] at h2
    split_ifs at h2 <;> omega

theorem mem_oddPos {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (v : Wt m n) :
    v ∈ oddPos r ↔ ∃ a b, r a < r b ∧ a.isLeft ≠ b.isLeft ∧ v = e a - e b := Iff.rfl

theorem cond_inv {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ)
    (h : (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)))
    (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (a b : Fin m ⊕ Fin n) :
    (r (Equiv.sumCongr w.1 w.2 a) < r (Equiv.sumCongr w.1 w.2 b) ∧
      (Equiv.sumCongr w.1 w.2 a).isLeft ≠ (Equiv.sumCongr w.1 w.2 b).isLeft) ↔
    (r a < r b ∧ a.isLeft ≠ b.isLeft) := by
  rcases h with hA | hA <;>
  rcases a with i | j <;> rcases b with i' | j' <;>
  simp [Equiv.sumCongr_apply, hA, (hA _ _).not_gt]

theorem image_eq {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ)
    (h : (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)))
    (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : act w '' oddPos r = oddPos r := by
  ext v
  constructor
  · rintro ⟨u, ⟨a, b, hab, hpar, rfl⟩, rfl⟩
    refine ⟨Equiv.sumCongr w.1 w.2 a, Equiv.sumCongr w.1 w.2 b, ?_⟩
    have := (cond_inv r h w a b).2 ⟨hab, hpar⟩
    refine ⟨this.1, this.2, ?_⟩
    rw [act_sub, act_e, act_e]
  · rintro ⟨a, b, hab, hpar, rfl⟩
    refine ⟨e ((Equiv.sumCongr w.1 w.2).symm a) - e ((Equiv.sumCongr w.1 w.2).symm b), ?_, ?_⟩
    · refine ⟨_, _, ?_, ?_, rfl⟩
      · have := (cond_inv r h w ((Equiv.sumCongr w.1 w.2).symm a)
          ((Equiv.sumCongr w.1 w.2).symm b)).1
        simp only [Equiv.apply_symm_apply] at this
        exact (this ⟨hab, hpar⟩).1
      · have := (cond_inv r h w ((Equiv.sumCongr w.1 w.2).symm a)
          ((Equiv.sumCongr w.1 w.2).symm b)).1
        simp only [Equiv.apply_symm_apply] at this
        exact (this ⟨hab, hpar⟩).2
    · rw [act_sub, act_e, act_e]
      simp

theorem three_of_inv {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (hr : Function.Injective r)
    (h : ∀ w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), act w '' oddPos r = oddPos r) :
    (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i, j, hij⟩, ⟨i', j', hij'⟩⟩ := hcon
  have h1 : r (Sum.inr j) < r (Sum.inl i) := by
    rcases lt_or_eq_of_le hij with h' | h'
    · exact h'
    · exact absurd (hr h') (by simp)
  have h2 : r (Sum.inl i') < r (Sum.inr j') := by
    rcases lt_or_eq_of_le hij' with h' | h'
    · exact h'
    · exact absurd (hr h') (by simp)
  -- the root e(inr j) - e(inl i) is positive; move it by w to e(inr j') - e(inl i')
  have hmem : e (Sum.inr j : Fin m ⊕ Fin n) - e (Sum.inl i) ∈ oddPos r :=
    ⟨_, _, h1, by simp, rfl⟩
  let w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) := (Equiv.swap i i', Equiv.swap j j')
  have hw : act w (e (Sum.inr j : Fin m ⊕ Fin n) - e (Sum.inl i)) ∈ oddPos r := by
    rw [← h w]
    exact ⟨_, hmem, rfl⟩
  rw [act_sub, act_e, act_e] at hw
  obtain ⟨a, b, hab, hpar, heq⟩ := hw
  have hne : (Equiv.sumCongr w.1 w.2 (Sum.inr j) : Fin m ⊕ Fin n) ≠
      Equiv.sumCongr w.1 w.2 (Sum.inl i) := by simp
  have hne' : a ≠ b := fun hh => hpar (by rw [hh])
  have := e_sub_inj hne' heq.symm
  obtain ⟨rfl, rfl⟩ := this
  simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, w, Equiv.swap_apply_left,
    Equiv.swap_apply_left] at hab
  omega

theorem act_sum {m n : ℕ} (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) {ι : Type*}
    (s : Finset ι) (f : ι → Wt m n) : act w (∑ a ∈ s, f a) = ∑ a ∈ s, act w (f a) := by
  funext x
  simp [act, Finset.sum_apply]

theorem sum_fixed {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ)
    (h : (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)))
    (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : act w (oddSum r) = oddSum r := by
  unfold oddSum
  rw [act_sum]
  simp_rw [act_sum]
  have key : ∀ a b : Fin m ⊕ Fin n,
      act w (if r a < r b ∧ a.isLeft ≠ b.isLeft then e a - e b else 0) =
      (if r (Equiv.sumCongr w.1 w.2 a) < r (Equiv.sumCongr w.1 w.2 b) ∧
        (Equiv.sumCongr w.1 w.2 a).isLeft ≠ (Equiv.sumCongr w.1 w.2 b).isLeft then
        e (Equiv.sumCongr w.1 w.2 a) - e (Equiv.sumCongr w.1 w.2 b) else 0) := by
    intro a b
    by_cases hc : r a < r b ∧ a.isLeft ≠ b.isLeft
    · have hc' := (cond_inv r h w a b).2 hc
      rw [if_pos hc, if_pos hc', act_sub, act_e, act_e]
    · have hc' : ¬ (r (Equiv.sumCongr w.1 w.2 a) < r (Equiv.sumCongr w.1 w.2 b) ∧
        (Equiv.sumCongr w.1 w.2 a).isLeft ≠ (Equiv.sumCongr w.1 w.2 b).isLeft) :=
        fun h' => hc ((cond_inv r h w a b).1 h')
      rw [if_neg hc, if_neg hc']
      rfl
  simp_rw [key]
  rw [← Equiv.sum_comp (Equiv.sumCongr w.1 w.2)
    (fun a => ∑ b, if r a < r b ∧ a.isLeft ≠ b.isLeft then e a - e b else 0)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Equiv.sum_comp (Equiv.sumCongr w.1 w.2)
    (fun b => if r (Equiv.sumCongr w.1 w.2 a) < r b ∧
      (Equiv.sumCongr w.1 w.2 a).isLeft ≠ b.isLeft then
      e (Equiv.sumCongr w.1 w.2 a) - e b else 0)

theorem coord {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (x : Fin m ⊕ Fin n) :
    oddSum r x = (∑ b, if (r x < r b ∧ x.isLeft ≠ b.isLeft) then (1:ℤ) else 0) -
      ∑ a, if (r a < r x ∧ a.isLeft ≠ x.isLeft) then (1:ℤ) else 0 := by
  unfold oddSum
  rw [Finset.sum_apply]
  simp_rw [Finset.sum_apply]
  have : ∀ a b : Fin m ⊕ Fin n, (if r a < r b ∧ a.isLeft ≠ b.isLeft then e a - e b else 0) x =
      (if a = x then (if r a < r b ∧ a.isLeft ≠ b.isLeft then (1:ℤ) else 0) else 0) -
      (if b = x then (if r a < r b ∧ a.isLeft ≠ b.isLeft then (1:ℤ) else 0) else 0) := by
    intro a b
    by_cases h : r a < r b ∧ a.isLeft ≠ b.isLeft <;>
      simp [h, e, Pi.single_apply, eq_comm]
  simp_rw [this]
  simp [Finset.sum_sub_distrib]

theorem term_one {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (hr : Function.Injective r)
    (a b : Fin m ⊕ Fin n) (hab : a ≠ b) :
    (if r a < r b then (1:ℤ) else 0) + (if r b < r a then 1 else 0) = 1 := by
  have hne : r a ≠ r b := fun h => hab (hr h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

theorem coord_inl {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (hr : Function.Injective r) (i : Fin m) :
    oddSum r (Sum.inl i) = (n:ℤ) - 2 * ∑ j, if r (Sum.inr j) < r (Sum.inl i) then (1:ℤ) else 0 := by
  rw [coord, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, ne_eq, not_true_eq_false, and_false, if_false,
    Finset.sum_const_zero, zero_add, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, and_true]
  have h1 : ∑ j, ((if r (Sum.inl i) < r (Sum.inr j) then (1:ℤ) else 0) +
      (if r (Sum.inr j) < r (Sum.inl i) then 1 else 0)) = n := by
    have : ∀ j : Fin n, ((if r (Sum.inl i) < r (Sum.inr j) then (1:ℤ) else 0) +
      (if r (Sum.inr j) < r (Sum.inl i) then 1 else 0)) = 1 :=
      fun j => term_one r hr _ _ (by simp)
    simp [this]
  rw [Finset.sum_add_distrib] at h1
  linarith

theorem coord_inr {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (hr : Function.Injective r) (j : Fin n) :
    oddSum r (Sum.inr j) = (m:ℤ) - 2 * ∑ i, if r (Sum.inl i) < r (Sum.inr j) then (1:ℤ) else 0 := by
  rw [coord, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, ne_eq, not_true_eq_false, and_false, if_false,
    Finset.sum_const_zero, add_zero, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, and_true]
  have h1 : ∑ i, ((if r (Sum.inr j) < r (Sum.inl i) then (1:ℤ) else 0) +
      (if r (Sum.inl i) < r (Sum.inr j) then 1 else 0)) = m := by
    have : ∀ i : Fin m, ((if r (Sum.inr j) < r (Sum.inl i) then (1:ℤ) else 0) +
      (if r (Sum.inl i) < r (Sum.inr j) then 1 else 0)) = 1 :=
      fun i => term_one r hr _ _ (by simp)
    simp [this]
  rw [Finset.sum_add_distrib] at h1
  linarith

theorem three_of_sum {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) (hr : Function.Injective r)
    (h : ∀ w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), act w (oddSum r) = oddSum r) :
    (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)) := by
  have hl : ∀ i i' : Fin m, oddSum r (Sum.inl i) = oddSum r (Sum.inl i') := by
    intro i i'
    have := congrFun (h (Equiv.swap i i', 1)) (Sum.inl i')
    simpa [act] using this
  have hr' : ∀ j j' : Fin n, oddSum r (Sum.inr j) = oddSum r (Sum.inr j') := by
    intro j j'
    have := congrFun (h (1, Equiv.swap j j')) (Sum.inr j')
    simpa [act] using this
  rcases isEmpty_or_nonempty (Fin m ⊕ Fin n) with hE | hN
  · left
    intro i
    exact (IsEmpty.false (Sum.inl i : Fin m ⊕ Fin n)).elim
  · obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    rcases x0 with i0 | j0
    · left
      intro i j
      have h0 : ∑ j, (if r (Sum.inr j) < r (Sum.inl i0) then (1:ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have := hx0 (Sum.inr j) (Finset.mem_univ _)
        simp [not_lt.mpr this]
      have h1 := hl i i0
      rw [coord_inl r hr, coord_inl r hr, h0] at h1
      have h2 : ∑ j, (if r (Sum.inr j) < r (Sum.inl i) then (1:ℤ) else 0) = 0 := by linarith
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => by split_ifs <;> norm_num)).mp h2 j (Finset.mem_univ _)
      have h4 : ¬ r (Sum.inr j) < r (Sum.inl i) := by
        intro hh; simp [hh] at h3
      rcases lt_or_eq_of_le (not_lt.mp h4) with h5 | h5
      · exact h5
      · exact absurd (hr h5) (by simp)
    · right
      intro i j
      have h0 : ∑ i, (if r (Sum.inl i) < r (Sum.inr j0) then (1:ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have := hx0 (Sum.inl i) (Finset.mem_univ _)
        simp [not_lt.mpr this]
      have h1 := hr' j j0
      rw [coord_inr r hr, coord_inr r hr, h0] at h1
      have h2 : ∑ i, (if r (Sum.inl i) < r (Sum.inr j) then (1:ℤ) else 0) = 0 := by linarith
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => by split_ifs <;> norm_num)).mp h2 i (Finset.mem_univ _)
      have h4 : ¬ r (Sum.inl i) < r (Sum.inr j) := by
        intro hh; simp [hh] at h3
      rcases lt_or_eq_of_le (not_lt.mp h4) with h5 | h5
      · exact h5
      · exact absurd (hr h5) (by simp)

end OMA.P316102

theorem OMA.solution : type_of% @OMA.S_mo_316102.main := by
  intro m n r hr
  exact ⟨⟨fun h => OMA.P316102.three_of_inv r hr h, fun h w => OMA.P316102.image_eq r h w⟩,
    ⟨fun h => OMA.P316102.three_of_sum r hr h, fun h w => OMA.P316102.sum_fixed r h w⟩⟩
