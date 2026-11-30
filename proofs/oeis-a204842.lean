import OMAStatements.S_oeis_a204842

namespace OMA.P204842
open OMA.S_oeis_a204842

private def r : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | m + 1, j => ∑ i ∈ Finset.range (m + 1), r m i * M i j

private lemma r_gt : ∀ m j, m < j → r m j = 0
  | 0, j, h => by simp [r]; omega
  | m + 1, j, h => Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      rw [show M i j = 0 by unfold M; split_ifs <;> first | rfl | omega, mul_zero]

private lemma pow_row (n : ℕ) : ∀ m, m ≤ n → ∀ j : Fin (n + 1),
    ((Matrix.of fun i j : Fin (n + 1) => M i j) ^ m) 0 j = r m j
  | 0, _, j => by
      rw [pow_zero, Matrix.one_apply]
      by_cases hj : (j : ℕ) = 0
      · simp [r, show (0 : Fin (n + 1)) = j from Fin.ext (by simp [hj]), hj]
      · simp [r, show (0 : Fin (n + 1)) ≠ j from fun h => hj (by rw [← h]; rfl), hj]
  | m + 1, h, j => by
      rw [pow_succ, Matrix.mul_apply]
      have h1 (i : Fin (n + 1)) : ((Matrix.of fun i j : Fin (n + 1) => M i j) ^ m) 0 i *
          (Matrix.of fun i j : Fin (n + 1) => M i j) i j = r m i * M i j := by
        rw [pow_row n m (by omega) i]; rfl
      rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun i => r m i * M i j) (n + 1), r]
      exact (Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
        fun i _ hi => by rw [r_gt m i (by rw [Finset.mem_range] at hi; omega), zero_mul]).symm

private lemma r_diff (m a b j : ℕ) (c : ℤ) (hc : m + 1 ≤ j → r m j = 0)
    (hM : ∀ i, M i a = (if i = j then c else 0) + M i b) :
    r (m + 1) a = c * r m j + r (m + 1) b := by
  simp only [r, hM, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single j (fun _ _ hij => by simp [hij])
    fun hj => by rw [hc (by rw [Finset.mem_range] at hj; omega), zero_mul]]
  simp [mul_comm]

private def β (a k : ℕ) : ℚ := if a = 0 then 1 else (k : ℚ) / (k + 2 * a) * (Nat.choose (k + 2 * a) a : ℚ)
private def b (n k : ℕ) : ℚ := if k ≤ n then β (n - k) k else 0

private lemma b_rec (n k : ℕ) : b (n + 1) (k + 1) = b n k + b (n + 1) (k + 2) := by
  rcases lt_trichotomy k n with h | rfl | h
  · obtain ⟨a, rfl⟩ : ∃ a, n = k + a + 1 := ⟨n - k - 1, by omega⟩
    simp only [b, if_pos (by omega : k + 1 ≤ k + a + 1 + 1), if_pos (by omega : k ≤ k + a + 1),
      if_pos (by omega : k + 2 ≤ k + a + 1 + 1),
      show k + a + 1 + 1 - (k + 1) = a + 1 by omega, show k + a + 1 - k = a + 1 by omega,
      show k + a + 1 + 1 - (k + 2) = a by omega]
    have e3 : β a (k + 2) = ((k : ℚ) + 2) / (k + 2 * a + 2) * (Nat.choose (k + 2 * a + 2) a : ℚ) := by
      unfold β; by_cases ha : a = 0
      · subst ha; simp [show ((k : ℚ) + 2) ≠ 0 by positivity]
      · rw [if_neg ha, show k + 2 + 2 * a = k + 2 * a + 2 by ring]; push_cast
        rw [show (k : ℚ) + 2 + 2 * a = k + 2 * a + 2 by ring]
    have e1 : β (a + 1) (k + 1) = ((k : ℚ) + 1) / (k + 2 * a + 3) *
        ((Nat.choose (k + 2 * a + 2) a : ℚ) + Nat.choose (k + 2 * a + 2) (a + 1)) := by
      unfold β; rw [if_neg (by omega), show k + 1 + 2 * (a + 1) = k + 2 * a + 2 + 1 by ring, Nat.choose_succ_succ]
      push_cast; rw [show (k : ℚ) + 1 + 2 * (a + 1) = k + 2 * a + 3 by ring]
    have e2 : β (a + 1) k = (k : ℚ) / (k + 2 * a + 2) * (Nat.choose (k + 2 * a + 2) (a + 1) : ℚ) := by
      unfold β; rw [if_neg (by omega), show k + 2 * (a + 1) = k + 2 * a + 2 by ring]; push_cast
      rw [show (k : ℚ) + 2 * (a + 1) = k + 2 * a + 2 by ring]
    have hd : (Nat.choose (k + 2 * a + 2) (a + 1) : ℚ) =
        (Nat.choose (k + 2 * a + 2) a : ℚ) * (k + a + 2) / (a + 1) := by
      rw [eq_div_iff (by positivity)]
      have h := Nat.choose_succ_right_eq (k + 2 * a + 2) a
      rw [show k + 2 * a + 2 - a = k + a + 2 by omega] at h; exact_mod_cast h
    rw [e1, e2, e3, hd]; field_simp; ring
  · simp [b, β]
  · simp [b, show ¬ k + 1 ≤ n + 1 by omega, show ¬ k ≤ n by omega, show ¬ k + 2 ≤ n + 1 by omega]

private lemma b_eq (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) :
    b n i = (i : ℚ) / (2 * n - i) * (Nat.choose (2 * n - i) (n - i) : ℚ) := by
  simp only [b, if_pos hi, β]
  by_cases h : n - i = 0
  · obtain rfl : i = n := by omega
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    rw [if_pos h, h, Nat.choose_zero_right, show 2 * (i : ℚ) - i = i by ring, div_self hi0]; simp
  · rw [if_neg h, show i + 2 * (n - i) = 2 * n - i by omega, Nat.cast_sub hi]
    congr 2; ring

private def cv (N : ℕ) (x : ℕ → ℚ) (k : ℕ) : ℚ := ∑ i ∈ Finset.range N, (Nat.fib (i + 1 - k) : ℚ) * x i

private lemma cv_rec (N : ℕ) (x : ℕ → ℚ) (hx : ∀ k, N ≤ k → x k = 0) (k : ℕ) :
    cv N x k = x k + cv N x (k + 1) + cv N x (k + 2) := by
  have ht (i : ℕ) : (Nat.fib (i + 1 - k) : ℚ) * x i =
      (if i = k then x k else 0) + (Nat.fib (i + 1 - (k + 1)) : ℚ) * x i + (Nat.fib (i + 1 - (k + 2)) : ℚ) * x i := by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [show i ≠ k by omega, show i + 1 - k = 0 by omega, show i + 1 - (k + 1) = 0 by omega, show i + 1 - (k + 2) = 0 by omega]
    · simp [show i + 1 - i = 1 by omega, show i + 1 - (i + 2) = 0 by omega]
    · obtain ⟨t, rfl⟩ : ∃ t, i = k + 1 + t := ⟨i - k - 1, by omega⟩
      rw [if_neg (by omega), show k + 1 + t + 1 - k = t + 2 by omega,
        show k + 1 + t + 1 - (k + 1) = t + 1 by omega, show k + 1 + t + 1 - (k + 2) = t by omega, Nat.fib_add_two]
      push_cast; ring
  unfold cv; simp_rw [ht, Finset.sum_add_distrib]; congr 2
  rw [Finset.sum_ite_eq' (Finset.range N) k fun _ => x k]
  split_ifs with hk
  · rfl
  · exact (hx k (by rw [Finset.mem_range] at hk; omega)).symm

private lemma cv_gt (N : ℕ) (x : ℕ → ℚ) (n : ℕ) (hx : ∀ i, n < i → x i = 0) (k : ℕ) (hk : n < k) :
    cv N x k = 0 := Finset.sum_eq_zero fun i _ =>
  if hi : n < i then by rw [hx i hi, mul_zero] else by rw [show i + 1 - k = 0 by omega]; simp

private lemma down (e : ℕ → ℚ) (K : ℕ) (h0 : ∀ j, K ≤ j → e j = 0)
    (h : ∀ j, e (j + 1) = 0 → e (j + 2) = 0 → e j = 0) (j : ℕ) : e j = 0 := by
  have key : ∀ t j, K ≤ j + t → e j = 0 := fun t => by
    induction t with
    | zero => exact h0
    | succ t ih => exact fun j hj => h j (ih (j + 1) (by omega)) (ih (j + 2) (by omega))
  exact key K j (by omega)

private lemma column (N : ℕ) : ∀ n, n < N →
    (r n 0 : ℚ) = cv N (b n) 0 ∧ ∀ k, (r n (k + 1) : ℚ) = 2 * cv N (b n) (k + 1)
  | 0, hN => by
      have hcb (k : ℕ) : cv N (b 0) k = (Nat.fib (1 - k) : ℚ) := by
        unfold cv; rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [b, show ¬ i ≤ 0 by omega])
          fun h => by rw [Finset.mem_range] at h; omega]; simp [b, β]
      exact ⟨by rw [hcb]; simp [r], fun k => by rw [hcb, show 1 - (k + 1) = 0 by omega]; simp [r]⟩
  | n + 1, hN => by
      obtain ⟨ih0, ihk⟩ := column N n (by omega)
      have hu := cv_rec N (b (n + 1)) fun k hk => by simp [b, show ¬ k ≤ n + 1 by omega]
      have hv := cv_rec N (b n) fun k hk => by simp [b, show ¬ k ≤ n by omega]
      have hu0 := cv_gt N (b (n + 1)) (n + 1) fun i hi => by simp [b, show ¬ i ≤ n + 1 by omega]
      have hv0 := cv_gt N (b n) n fun i hi => by simp [b, show ¬ i ≤ n by omega]
      have ha : ∀ j, cv N (b (n + 1)) (j + 1) - cv N (b n) j - cv N (b (n + 1)) (j + 2) = 0 :=
        down _ (n + 2) (fun j hj => by rw [hu0 _ (by omega), hu0 _ (by omega), hv0 _ (by omega)]; ring)
          fun j h1 h2 => by linarith [hu (j + 1), hv j, hu (j + 2), b_rec n j]
      have h2 : ∀ j, (r (n + 1) (j + 2) : ℚ) - 2 * cv N (b (n + 1)) (j + 2) = 0 :=
        down _ (n + 2) (fun j hj => by rw [r_gt _ _ (by omega), hu0 _ (by omega)]; simp) fun j h1 _ => by
          have hs : (r (n + 1) (j + 2) : ℚ) = (r n (j + 1) : ℚ) + r (n + 1) (j + 3) := by
            have := r_diff n (j + 2) (j + 3) (j + 1) 1 (fun hj => r_gt n (j + 1) (by omega)) fun i => by
              rcases i with _ | i
              · simp [M]
              · simp only [M, Nat.add_right_cancel_iff, Nat.add_le_add_iff_right, if_neg (Nat.succ_ne_zero i)]
                split_ifs <;> omega
            exact_mod_cast (by simpa using this : r (n + 1) (j + 2) = r n (j + 1) + r (n + 1) (j + 3))
          linarith [ihk j, ha (j + 1)]
      have s1 : (r (n + 1) 1 : ℚ) = 2 * r n 0 + r (n + 1) 2 := by
        exact_mod_cast r_diff n 1 2 0 2 (fun h => by omega) fun i => by rcases i with _ | i <;> simp [M]
      have s0 : (r (n + 1) 0 : ℚ) = r n 0 + r (n + 1) 2 := by
        have := r_diff n 0 2 0 1 (fun h => by omega) fun i => by rcases i with _ | i <;> simp [M]
        exact_mod_cast (by simpa using this : r (n + 1) 0 = r n 0 + r (n + 1) 2)
      have a0 := ha 0; have t0 := h2 0; have u0 := hu 0
      have bz : b (n + 1) 0 = 0 := by simp [b, β]
      rw [zero_add] at a0 t0 u0
      exact ⟨by linarith, fun k => by cases k with | zero => rw [zero_add]; linarith | succ j => linarith [h2 j]⟩

end OMA.P204842

open OMA.P204842 OMA.S_oeis_a204842 in
theorem OMA.solution : type_of% @OMA.S_oeis_a204842.main :=
  ⟨fun n hn => by
    rw [show T n ⟨1, by omega⟩ = r n 1 from pow_row n n le_rfl ⟨1, by omega⟩, (column (n + 1) n (by omega)).2 0]
    congr 1; unfold cv A109262
    exact Finset.sum_congr rfl fun i hi => by
      rw [b_eq n i hn (by rw [Finset.mem_range] at hi; omega), show i + 1 - (0 + 1) = i by omega]; ring,
   fun n hn => by
    rw [show T n ⟨2, by omega⟩ = r n 2 from pow_row n n le_rfl ⟨2, by omega⟩, (column (n + 1) n (by omega)).2 1]
    congr 1; unfold cv A109263
    exact Finset.sum_congr rfl fun i hi => by
      rw [b_eq n i (by omega) (by rw [Finset.mem_range] at hi; omega)]; unfold fibPred
      by_cases h0 : i = 0
      · subst h0; simp
      · rw [if_neg h0, zero_pow h0, sub_zero, show i + 1 - (1 + 1) = i - 1 by omega]; ring⟩
