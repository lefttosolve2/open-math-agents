import OMAStatements.S_arxiv_1905_05723

namespace OMA.X_arxiv_1905_05723

open OMA.S_arxiv_1905_05723 Finset

def pos (m : ℕ) (lam : ℕ → ℕ) (i : ℕ) := lam i + (m - 1 - i)

def positions (m : ℕ) (lam : ℕ → ℕ) := (range m).image (pos m lam)

lemma pos_lt {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam)
    {i : ℕ} (hi : i < m) : pos m lam i < m + k := by
  have hb := (h.1 (Nat.zero_le i)).trans h.2.1
  unfold pos
  omega

lemma positions_subset {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    positions m lam ⊆ range (m + k) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (pos_lt h (mem_range.mp hi))

lemma pos_inj {m : ℕ} {lam : ℕ → ℕ} (h : Antitone lam) :
    Set.InjOn (pos m lam) (range m : Finset ℕ) := by
  intro i hi j hj hij
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hb := h hlt.le
    unfold pos at hij
    omega
  · exact heq
  · have hb := h hgt.le
    unfold pos at hij
    omega

lemma shift_preserves {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) : IsPartitionIn m k (seidelShift m k lam) := by
  rcases h with ⟨hmono, hk, ht⟩
  unfold seidelShift
  split_ifs with h0
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j < m
      · have hi : i < m := lt_of_le_of_lt hij hj
        simp only [if_pos hi, if_pos hj]
        exact Nat.succ_le_succ (hmono hij)
      · simp [hj]
    · simpa [hm] using (show lam 0 + 1 ≤ k by omega)
    · intro i hi
      simp [Nat.not_lt_of_ge hi]
  · refine ⟨fun i j hij => hmono (Nat.succ_le_succ hij), (hmono (by omega)).trans hk, ?_⟩
    intro i hi
    exact ht (i + 1) (by omega)

lemma shift_positions {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) :
    positions m (seidelShift m k lam) =
      (positions m lam).image (fun t => (t + 1) % (m + k)) := by
  have hb (i : ℕ) := (h.1 (Nat.zero_le i)).trans h.2.1
  by_cases h0 : lam 0 < k
  · have hstep (i : ℕ) (hi : i < m) :
        pos m (seidelShift m k lam) i = (pos m lam i + 1) % (m + k) := by
      have hlt : pos m lam i + 1 < m + k := by
        have hi0 := h.1 (Nat.zero_le i)
        unfold pos
        omega
      rw [Nat.mod_eq_of_lt hlt]
      simp [pos, seidelShift, h0, hi]
      omega
    unfold positions
    rw [image_image]
    exact image_congr (fun i hi => hstep i (mem_range.mp hi))
  · have he : lam 0 = k := by have := h.2.1; omega
    have zero_step : pos m (seidelShift m k lam) (m - 1)
        = (pos m lam 0 + 1) % (m + k) := by
      have ht := h.2.2 (m - 1 + 1) (by omega)
      have hs : pos m lam 0 + 1 = m + k := by unfold pos; omega
      rw [hs, Nat.mod_self]
      simp [pos, seidelShift, h0, ht]
    have other_step (i : ℕ) (hi : i + 1 < m) :
        pos m (seidelShift m k lam) i = (pos m lam (i + 1) + 1) % (m + k) := by
      have hlt : pos m lam (i + 1) + 1 < m + k := by
        have := hb (i + 1)
        unfold pos
        omega
      rw [Nat.mod_eq_of_lt hlt]
      simp only [pos, seidelShift, if_neg h0]
      omega
    ext x
    unfold positions
    rw [image_image]
    simp only [mem_image, mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases htop : i = m - 1
      · exact ⟨0, hm, (htop ▸ zero_step).symm⟩
      · exact ⟨i + 1, by omega, (other_step i (by omega)).symm⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact ⟨m - 1, by omega, zero_step⟩
      | succ i => exact ⟨i, by omega, other_step i hi⟩

lemma iter_preserves {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) (p : ℕ) :
    IsPartitionIn m k ((seidelShift m k)^[p] lam) := by
  induction p with
  | zero => exact h
  | succ p ih => rw [Function.iterate_succ_apply']; exact shift_preserves hm ih

lemma iter_positions {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) (p : ℕ) :
    positions m ((seidelShift m k)^[p] lam) =
      (positions m lam).image (fun t => (t + p) % (m + k)) := by
  induction p with
  | zero =>
    change positions m lam = (positions m lam).image _
    conv_lhs => rw [← Finset.image_id (s := positions m lam)]
    apply image_congr
    intro x hx
    have hlt := mem_range.mp (positions_subset h hx)
    simp [Nat.mod_eq_of_lt hlt]
  | succ p ih =>
    rw [Function.iterate_succ_apply', shift_positions hm (iter_preserves hm h p), ih, image_image]
    apply image_congr
    intro t ht
    change ((t + p) % (m + k) + 1) % (m + k) = _
    rw [Nat.mod_add_mod, Nat.add_assoc]

lemma rotate_inj (n p : ℕ) :
    Set.InjOn (fun t => (t + p) % n) (range n : Finset ℕ) := by
  intro a ha b hb hab
  have hmod : a % n = b % n := Nat.ModEq.add_right_cancel' p hab
  exact (Nat.mod_eq_of_lt (mem_range.mp ha)).symm.trans
    (hmod.trans (Nat.mod_eq_of_lt (mem_range.mp hb)))

lemma rotate_sum (n t : ℕ) (hn : 0 < n) :
    ∑ p ∈ range n, (t + p) % n = ∑ p ∈ range n, p := by
  have hinj : Set.InjOn (fun p => (t + p) % n) (range n : Finset ℕ) := by
    intro a ha b hb hab
    exact rotate_inj n t ha hb (by simpa only [Nat.add_comm] using hab)
  have hperm : (range n).image (fun p => (t + p) % n) = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hn)
    · rw [card_image_iff.mpr hinj]
  calc
    _ = ∑ p ∈ (range n).image (fun p => (t + p) % n), p :=
      (sum_image (f := id) hinj).symm
    _ = _ := by rw [hperm]

lemma sum_pos {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    ∑ t ∈ positions m lam, t = size m lam + ∑ i ∈ range m, i := by
  unfold positions
  rw [sum_image (f := fun x : ℕ => x) (pos_inj h.1)]
  change ∑ i ∈ range m, (lam i + (m - 1 - i)) = _
  rw [sum_add_distrib]
  exact congrArg (size m lam + ·) (sum_range_reflect id m)

lemma all_pos_sum {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    ∑ p ∈ range (m + k), ∑ t ∈ positions m ((seidelShift m k)^[p] lam), t =
      m * ∑ p ∈ range (m + k), p := by
  have hinj (p : ℕ) :
      Set.InjOn (fun t => (t + p) % (m + k)) (positions m lam : Finset ℕ) := by
    intro a ha b hb hab
    exact rotate_inj (m + k) p (positions_subset h ha) (positions_subset h hb) hab
  calc
    _ = ∑ p ∈ range (m + k), ∑ t ∈ positions m lam, (t + p) % (m + k) := by
      apply sum_congr rfl
      intro p hp
      rw [iter_positions hm h p]
      exact sum_image (f := fun x : ℕ => x) (hinj p)
    _ = ∑ t ∈ positions m lam, ∑ p ∈ range (m + k), p := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => rotate_sum (m + k) t (by omega)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      unfold positions
      rw [card_image_iff.mpr (pos_inj h.1), card_range, Nat.cast_id]

lemma size_sum (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) :
    ((∑ p ∈ range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) =
      1 / 2 * k * m * (m + k) := by
  by_cases hm : m = 0
  · subst m
    simp [size]
  have hsum := all_pos_sum (show 0 < m by omega) h
  simp_rw [sum_pos (iter_preserves (show 0 < m by omega) h _)] at hsum
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have hq := congrArg (fun x : ℕ => (x : ℚ)) hsum
  have hmq := congrArg (fun x : ℕ => (x : ℚ)) (sum_range_id_mul_two m)
  have hnq := congrArg (fun x : ℕ => (x : ℚ)) (sum_range_id_mul_two (m + k))
  push_cast [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 1 ≤ m + k by omega)] at hq hmq hnq
  push_cast
  linear_combination hq + (m : ℚ) / 2 * hnq - ((m : ℚ) + k) / 2 * hmq

end OMA.X_arxiv_1905_05723

open OMA.S_arxiv_1905_05723 OMA.X_arxiv_1905_05723 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723.main := by
  intro m k
  refine ⟨size_sum m k, ?_⟩
  intro lam mu hlam hmu hlt
  by_contra! hnone
  have hn : 0 < m + k := by
    by_contra! hn
    have hm : m = 0 := by omega
    simp [hm, size] at hlt
  have hh := sum_lt_sum (s := range (m + k)) (fun p _ => hnone p)
    ⟨0, mem_range.mpr hn, hlt⟩
  have he := (size_sum m k mu hmu).trans (size_sum m k lam hlam).symm
  exact (ne_of_lt hh) (Nat.cast_injective (R := ℚ) he)
