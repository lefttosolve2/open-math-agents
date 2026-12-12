import OMAStatements.S_mo_230242

namespace OMA.P_mo_230242

private lemma cauchy_comm {R : Type} [CommRing R] (f g : ℕ → R) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), f i * g (k - i) =
      ∑ i ∈ Finset.range (k + 1), g i * f (k - i) := by
  refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
    have h2 : i₂ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
    omega
  · intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k - (k - i) = i := by omega
    rw [hsub, mul_comm]

private lemma sum_triangle_swap {R : Type} [CommRing R] (F : ℕ → ℕ → R) :
    ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (i + 1), F a (i - a) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k - a + 1), F a b
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_triangle_swap F k]
    rw [Finset.sum_range_succ (fun a => F a (k + 1 - a)) (k + 1)]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    have h1 :
        ∑ a ∈ Finset.range (k + 1),
            ((∑ b ∈ Finset.range (k - a + 1), F a b) + F a (k + 1 - a)) =
          ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a + 1), F a b := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hidx : k + 1 - a = k - a + 1 := by omega
      rw [hidx, ← Finset.sum_range_succ]
    rw [h1]
    have h2 : F (k + 1) (k + 1 - (k + 1)) =
        ∑ b ∈ Finset.range (k + 1 - (k + 1) + 1), F (k + 1) b := by
      simp
    rw [h2, ← Finset.sum_range_succ]

private lemma cauchy_assoc {R : Type} [CommRing R] (f g h : ℕ → R) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        (∑ a ∈ Finset.range (i + 1), f a * g (i - a)) * h (k - i) =
      ∑ a ∈ Finset.range (k + 1),
        f a * (∑ b ∈ Finset.range (k - a + 1), g b * h (k - a - b)) := by
  calc
    ∑ i ∈ Finset.range (k + 1),
        (∑ a ∈ Finset.range (i + 1), f a * g (i - a)) * h (k - i)
        = ∑ i ∈ Finset.range (k + 1),
            ∑ a ∈ Finset.range (i + 1), f a * g (i - a) * h (k - (a + (i - a))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hadd : a + (i - a) = i := by omega
          rw [hadd]
    _ = ∑ a ∈ Finset.range (k + 1),
          ∑ b ∈ Finset.range (k - a + 1), f a * g b * h (k - (a + b)) :=
        sum_triangle_swap (fun a b => f a * g b * h (k - (a + b))) k
    _ = ∑ a ∈ Finset.range (k + 1),
          f a * (∑ b ∈ Finset.range (k - a + 1), g b * h (k - a - b)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_assoc, Nat.sub_add_eq]

private lemma cauchy_split_zero {R : Type} [CommRing R] (w wbar : ℕ → R) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 2), w i * wbar (m + 1 - i) =
      (∑ i ∈ Finset.range (m + 1), w (i + 1) * wbar (m - i)) + w 0 * wbar (m + 1) := by
  rw [Finset.sum_range_succ']
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.succ_sub_succ_eq_sub]

private def dualSeq {R : Type} [CommRing R] (w : ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => - ∑ i ∈ (Finset.range (k + 1)).attach, w (i.1 + 1) * dualSeq w (k - i.1)
termination_by n => n
decreasing_by
  have := Finset.mem_range.mp i.2
  omega

private lemma dualSeq_zero {R : Type} [CommRing R] (w : ℕ → R) : dualSeq w 0 = 1 := by
  rw [dualSeq]

private lemma dualSeq_succ {R : Type} [CommRing R] (w : ℕ → R) (k : ℕ) :
    dualSeq w (k + 1) = - ∑ i ∈ Finset.range (k + 1), w (i + 1) * dualSeq w (k - i) := by
  rw [dualSeq]
  congr 1
  exact Finset.sum_attach (Finset.range (k + 1)) (fun i => w (i + 1) * dualSeq w (k - i))

private lemma part1 {R : Type} [CommRing R] (w : ℕ → R) (hw0 : w 0 = 1) :
    ∃! wbar : ℕ → R, wbar 0 = 1 ∧
      ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0 := by
  refine ⟨dualSeq w, ⟨dualSeq_zero w, ?_⟩, ?_⟩
  · intro k hk
    cases k with
    | zero => omega
    | succ m =>
      rw [cauchy_split_zero, hw0, one_mul, dualSeq_succ, add_neg_cancel]
  · intro u ⟨hu0, hu⟩
    funext k
    refine Nat.strong_induction_on k fun n ih => ?_
    cases n with
    | zero => rw [hu0, dualSeq_zero]
    | succ m =>
      have hsum := hu (m + 1) (Nat.succ_pos m)
      rw [cauchy_split_zero, hw0, one_mul] at hsum
      have hu_eq : u (m + 1) = - ∑ i ∈ Finset.range (m + 1), w (i + 1) * u (m - i) :=
        eq_neg_of_add_eq_zero_right hsum
      rw [hu_eq, dualSeq_succ]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : m - i < m + 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [ih (m - i) hlt]

private lemma wbar_mem_closure {R : Type} [CommRing R] (w wbar : ℕ → R)
    (hw0 : w 0 = 1) (hwbar0 : wbar 0 = 1)
    (hrel : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0)
    (k : ℕ) :
    wbar k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i} := by
  refine Nat.strong_induction_on k fun n ih => ?_
  cases n with
  | zero =>
    rw [hwbar0]
    exact Subring.one_mem _
  | succ m =>
    have hsum := hrel (m + 1) (Nat.succ_pos m)
    rw [cauchy_split_zero, hw0, one_mul] at hsum
    have heq : wbar (m + 1) = - ∑ i ∈ Finset.range (m + 1), w (i + 1) * wbar (m - i) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [heq]
    refine Subring.neg_mem _ (Subring.sum_mem _ fun i hi => ?_)
    have him : i < m + 1 := Finset.mem_range.mp hi
    have hw_mem : w (i + 1) ∈
        Subring.closure {x : R | ∃ r : ℕ, 1 ≤ r ∧ r ≤ m + 1 ∧ x = w r} :=
      Subring.subset_closure ⟨i + 1, Nat.succ_pos i, by omega, rfl⟩
    have hsub : {x : R | ∃ r : ℕ, 1 ≤ r ∧ r ≤ m - i ∧ x = w r} ⊆
        {x : R | ∃ r : ℕ, 1 ≤ r ∧ r ≤ m + 1 ∧ x = w r} := by
      rintro x ⟨r, hr1, hr2, rfl⟩
      exact ⟨r, hr1, by omega, rfl⟩
    have hwbar_mem : wbar (m - i) ∈
        Subring.closure {x : R | ∃ r : ℕ, 1 ≤ r ∧ r ≤ m + 1 ∧ x = w r} :=
      Subring.closure_mono hsub (ih (m - i) (by omega))
    exact Subring.mul_mem _ hw_mem hwbar_mem

private lemma closure_truncate_le {R : Type} [CommRing R] (f : ℕ → R) (n k : ℕ)
    (hf : ∀ i : ℕ, n < i → f i = 0) :
    Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = f i} ≤
      Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = f i} := by
  rw [Subring.closure_le]
  rintro x ⟨i, hi1, _, rfl⟩
  if hle : i ≤ n then
    exact Subring.subset_closure ⟨i, hi1, hle, rfl⟩
  else
    rw [hf i (by omega)]
    exact Subring.zero_mem _

private lemma part2 {R : Type} [CommRing R] (w wbar : ℕ → R)
    (hw0 : w 0 = 1) (hwbar0 : wbar 0 = 1)
    (hrel : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) :
    (∀ k : ℕ, wbar k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i}) ∧
    (∀ k : ℕ, w k ∈ Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ x = wbar j}) ∧
    (∀ n m : ℕ, (∀ i : ℕ, n < i → w i = 0) → (∀ j : ℕ, m < j → wbar j = 0) →
      Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
        Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} ∧
      Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
        Subring.closure ({x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} ∪
          {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j})) := by
  have hrel_symm : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), wbar i * w (k - i) = 0 := by
    intro k hk
    rw [cauchy_comm]
    exact hrel k hk
  refine ⟨wbar_mem_closure w wbar hw0 hwbar0 hrel,
    wbar_mem_closure wbar w hwbar0 hw0 hrel_symm, ?_⟩
  intro n m hwn hwm
  have hle1 : Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} ≤
      Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} := by
    rw [Subring.closure_le]
    rintro x ⟨j, _, _, rfl⟩
    exact closure_truncate_le w n j hwn (wbar_mem_closure w wbar hw0 hwbar0 hrel j)
  have hle2 : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} ≤
      Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} := by
    rw [Subring.closure_le]
    rintro x ⟨i, _, _, rfl⟩
    exact closure_truncate_le wbar m i hwm (wbar_mem_closure wbar w hwbar0 hw0 hrel_symm i)
  have heq : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
      Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} :=
    le_antisymm hle2 hle1
  refine ⟨heq, le_antisymm (Subring.closure_mono Set.subset_union_left) ?_⟩
  rw [Subring.closure_le]
  intro x hx
  cases hx with
  | inl hx1 => exact Subring.subset_closure hx1
  | inr hx2 => exact hle1 (Subring.subset_closure hx2)

private lemma part3 {R : Type} [CommRing R] (n m : ℕ) (w wbar : ℕ → R)
    (hw0 : w 0 = 1) (_hwbar0 : wbar 0 = 1)
    (hwn : ∀ i : ℕ, n < i → w i = 0)
    (hrel : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) :
    (∀ j : ℕ, m < j → wbar j = 0) ↔
      (∀ j : ℕ, m + 1 ≤ j → j ≤ m + n → wbar j = 0) := by
  constructor
  · intro hall j hj1 _
    exact hall j (by omega)
  · intro hwin j hj
    refine Nat.strong_induction_on j (fun r ih hr => ?_) hj
    if hle : r ≤ m + n then
      exact hwin r (by omega) hle
    else
      cases r with
      | zero => omega
      | succ k =>
        have hsum := hrel (k + 1) (Nat.succ_pos k)
        rw [cauchy_split_zero, hw0, one_mul] at hsum
        have heq : wbar (k + 1) = - ∑ i ∈ Finset.range (k + 1), w (i + 1) * wbar (k - i) :=
          eq_neg_of_add_eq_zero_right hsum
        rw [heq]
        have hzero : ∑ i ∈ Finset.range (k + 1), w (i + 1) * wbar (k - i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hik : i < k + 1 := Finset.mem_range.mp hi
          if hle2 : i + 1 ≤ n then
            rw [ih (k - i) (by omega) (by omega), mul_zero]
          else
            rw [hwn (i + 1) (by omega), zero_mul]
        rw [hzero, neg_zero]

private lemma part4 {R : Type} [CommRing R] (w₁ wbar₁ w₂ wbar₂ : ℕ → R)
    (hw₁0 : w₁ 0 = 1) (hwbar₁0 : wbar₁ 0 = 1) (hw₂0 : w₂ 0 = 1) (hwbar₂0 : wbar₂ 0 = 1)
    (hrel₁ : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w₁ i * wbar₁ (k - i) = 0)
    (hrel₂ : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w₂ i * wbar₂ (k - i) = 0) :
    ∑ i ∈ Finset.range 1, w₁ i * w₂ (0 - i) = 1 ∧
    ∑ i ∈ Finset.range 1, wbar₁ i * wbar₂ (0 - i) = 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      ∑ i ∈ Finset.range (k + 1),
        (∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a)) *
        (∑ b ∈ Finset.range (k - i + 1), wbar₁ b * wbar₂ (k - i - b)) = 0 := by
  refine ⟨by simp [hw₁0, hw₂0], by simp [hwbar₁0, hwbar₂0], ?_⟩
  intro k hk
  let d₂ : ℕ → R := fun n => ∑ i ∈ Finset.range (n + 1), w₂ i * wbar₂ (n - i)
  have hd₂ : ∀ n : ℕ, d₂ n = if n = 0 then 1 else 0 := by
    intro n
    cases n with
    | zero => simp [d₂, hw₂0, hwbar₂0]
    | succ m => simp [d₂, hrel₂ (m + 1) (Nat.succ_pos m)]
  let g₂ : ℕ → R := fun n => ∑ b ∈ Finset.range (n + 1), wbar₁ b * wbar₂ (n - b)
  calc
    ∑ i ∈ Finset.range (k + 1),
        (∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a)) * g₂ (k - i)
        = ∑ a ∈ Finset.range (k + 1),
            w₁ a * (∑ b ∈ Finset.range (k - a + 1), w₂ b * g₂ (k - a - b)) :=
          cauchy_assoc w₁ w₂ g₂ k
    _ = ∑ a ∈ Finset.range (k + 1),
          w₁ a * (∑ b ∈ Finset.range (k - a + 1),
            (∑ c ∈ Finset.range (b + 1), wbar₁ c * wbar₂ (b - c)) * w₂ (k - a - b)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        exact cauchy_comm w₂ g₂ (k - a)
    _ = ∑ a ∈ Finset.range (k + 1),
          w₁ a * (∑ c ∈ Finset.range (k - a + 1), wbar₁ c * d₂ (k - a - c)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [cauchy_assoc wbar₁ wbar₂ w₂ (k - a)]
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        exact cauchy_comm wbar₂ w₂ (k - a - c)
    _ = ∑ a ∈ Finset.range (k + 1), w₁ a * wbar₁ (k - a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        congr 1
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Finset.sum_eq_single (k - a)]
        · rw [Nat.sub_self, hd₂ 0]
          simp
        · intro c hc hne
          have hcle : c ≤ k - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          have hsub : k - a - c ≠ 0 := by omega
          rw [hd₂ (k - a - c), if_neg hsub, mul_zero]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self (k - a)))
    _ = 0 := hrel₁ k hk

private lemma part5 {R : Type} [CommRing R] (x : R) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
      (match i with | 0 => (1 : R) | 1 => x | _ + 2 => 0) * (-x) ^ (k - i) = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest' : ∑ i ∈ Finset.range m,
        (match i + 1 + 1 with | 0 => (1 : R) | 1 => x | _ + 2 => 0) *
          (-x) ^ (m + 1 - (i + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp
    rw [hrest', zero_add]
    simp only [Nat.sub_zero, Nat.add_sub_cancel, one_mul, pow_succ']
    rw [← add_mul, add_neg_cancel, zero_mul]

end OMA.P_mo_230242

theorem OMA.solution : type_of% @OMA.S_mo_230242.main :=
  ⟨OMA.P_mo_230242.part1, OMA.P_mo_230242.part2, OMA.P_mo_230242.part3,
    OMA.P_mo_230242.part4, OMA.P_mo_230242.part5⟩
