import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2

theorem L1 : ∀ (x d : ℕ), 0 < d → d ≤ 2 * (x % d) → 2 * (x / d) + 1 ≤ (2 * x) / d := by
  intro x d hd h
  apply (Nat.le_div_iff_mul_le hd).2
  calc
    (2 * (x / d) + 1) * d = 2 * (d * (x / d)) + d := by ring
    _ ≤ 2 * (d * (x / d)) + 2 * (x % d) := Nat.add_le_add_left h _
    _ = 2 * x := by
      rw [← Nat.mul_add, add_comm (d * (x / d)) (x % d), Nat.mod_add_div]

theorem L2 : ∀ (n p r : ℕ), 0 < p → p ≤ 2 * ((n / p ^ r) % p) → 1 ≤ (2 * n) / p ^ (r + 1) - 2 * (n / p ^ (r + 1)) := by
  intro n p r hp hd
  have hdouble : 2 * (n / p ^ r) ≤ (2 * n) / p ^ r := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp r)).2
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ r))
  have hmono : (2 * (n / p ^ r)) / p ≤ ((2 * n) / p ^ r) / p :=
    Nat.div_le_div_right hdouble
  have hh : 2 * (n / p ^ (r + 1)) + 1 ≤ (2 * n) / p ^ (r + 1) := by
    simpa only [pow_succ, Nat.div_div_eq_div_mul] using
      (L1 (n / p ^ r) p hp hd).trans hmono
  omega

theorem L3 : ∀ (s : Finset ℕ) (m : ℕ) (f : ℕ → ℕ),
    (∀ r ∈ s, r < m) → (∀ r ∈ s, 1 ≤ f (r + 1)) →
    s.card ≤ Finset.sum (Finset.Icc 1 m) f := by
  intro s m f hlo hhi
  let e : ℕ ↪ ℕ := ⟨Nat.succ, by
    intro a b hab
    exact Nat.succ.inj hab⟩
  have hsub : s.map e ⊆ Finset.Icc 1 m := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hj
    change r + 1 ∈ Finset.Icc 1 m
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (hlo r hr)⟩
  calc
    s.card = (s.map e).card := by simp
    _ = Finset.sum (s.map e) (fun _ => (1 : ℕ)) := by simp
    _ ≤ Finset.sum (s.map e) f := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hj
      exact hhi r hr
    _ ≤ Finset.sum (Finset.Icc 1 m) f :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

theorem L4 : ∀ (n p : ℕ), 0 < p → ((Finset.range (Nat.log p (2 * n))).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤ Finset.sum (Finset.Icc 1 (Nat.log p (2 * n))) (fun j => (2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  intro n p hp
  refine L3 _ _ _ ?_ ?_
  · intro r hr
    exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  · intro r hr
    exact L2 n p r hp (Finset.mem_filter.mp hr).2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2.H1
  intro n p hp
  exact L4 n p hp.pos
