import OMAStatements.S_mo_349248

/-!
A finite verification, organised so that the kernel has little to do. The sum is larger than its
last term `(n + u * d) ^ m`, so only `a > n + u * d` matters; and since `a ↦ a ^ m` is monotone,
the candidates are scanned upwards only until `a ^ m` reaches the sum.
-/

namespace MO349248

/-- `psum n d m u = ∑ q ∈ range (u + 1), (n + q * d) ^ m`. -/
def psum (n d m : ℕ) : ℕ → ℕ
  | 0 => n ^ m
  | u + 1 => psum n d m u + (n + (u + 1) * d) ^ m

theorem psum_eq (n d m u : ℕ) :
    ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m = psum n d m u := by
  induction u with
  | zero => simp [psum]
  | succ u ih => rw [Finset.sum_range_succ, ih, psum]

theorem psum_pos (n d m u : ℕ) (hn : 1 ≤ n) : 0 < psum n d m u := by
  induction u with
  | zero => exact Nat.pow_pos hn
  | succ u ih =>
    rw [psum]
    omega

theorem psum_gt (n d m u : ℕ) (hn : 1 ≤ n) (hu : 1 ≤ u) :
    (n + u * d) ^ m < psum n d m u := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  rw [psum]
  have := psum_pos n d m v hn
  omega

/-- Scan `a, a + 1, …, a + k - 1`, stopping at the first `b` with `S ≤ b ^ m`, and report whether
`S` has been found to differ from all the powers met. -/
def scan (S m : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => if a ^ m < S then scan S m (a + 1) k else a ^ m != S

theorem scan_spec (S m : ℕ) :
    ∀ k a : ℕ, scan S m a k = true → ∀ b, a ≤ b → b < a + k → b ^ m ≠ S := by
  intro k
  induction k with
  | zero =>
    intro a _ b h1 h2
    omega
  | succ k ih =>
    intro a h b h1 h2
    rw [scan] at h
    by_cases hlt : a ^ m < S
    · rw [if_pos hlt] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hab
      · omega
      · exact ih (a + 1) h b hab (by omega)
    · rw [if_neg hlt] at h
      have hne : a ^ m ≠ S := by simpa using h
      have : a ^ m ≤ b ^ m := Nat.pow_le_pow_left h1 m
      omega

/-- The finite check. -/
def chk : Bool :=
  (List.range' 1 60).all fun n => (List.range' 1 10).all fun u => (List.range' 1 20).all fun d =>
    (List.range' 4 7).all fun m => scan (psum n d m u) m (n + u * d + 1) (100 - (n + u * d))

set_option maxHeartbeats 4000000 in
theorem chk_true : chk = true := by decide +kernel

end MO349248

open MO349248 in
theorem OMA.solution : type_of% @OMA.S_mo_349248.main := by
  intro n hn u hu d hd a ha m hm
  rw [Finset.mem_Icc] at hn hu hd ha hm
  rw [psum_eq]
  by_cases hle : a ≤ n + u * d
  · have h1 := psum_gt n d m u hn.1 hu.1
    have h2 : a ^ m ≤ (n + u * d) ^ m := Nat.pow_le_pow_left hle m
    omega
  · have h := chk_true
    unfold chk at h
    rw [List.all_eq_true] at h
    have h1 := h n (List.mem_range'_1.mpr ⟨hn.1, by omega⟩)
    rw [List.all_eq_true] at h1
    have h2 := h1 u (List.mem_range'_1.mpr ⟨hu.1, by omega⟩)
    rw [List.all_eq_true] at h2
    have h3 := h2 d (List.mem_range'_1.mpr ⟨hd.1, by omega⟩)
    rw [List.all_eq_true] at h3
    have h4 := h3 m (List.mem_range'_1.mpr ⟨hm.1, by omega⟩)
    exact (scan_spec _ m _ _ h4 a (by omega) (by omega)).symm
