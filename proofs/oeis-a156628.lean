import OMAStatements.S_oeis_a156628
import Mathlib

namespace OMA.A156628Proof

open OMA.S_oeis_a156628 Finset

theorem exists_tri_ge (k : ℕ) : ∃ s : ℕ, k ≤ s * (s + 1) / 2 := by
  refine ⟨2 * k, ?_⟩
  have h : 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) := by ring
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  nlinarith [Nat.zero_le (k * k)]

theorem f_succ_pos (k : ℕ) : 0 < f (k + 1) := by
  unfold f
  exact (Nat.find_pos _).2 (by simp)

/-- Triangular numbers. -/
def T (j : ℕ) : ℕ := j * (j + 1) / 2

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_succ (j : ℕ) : T (j + 1) = T j + (j + 1) := by
  unfold T
  have h : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
  rw [h]
  omega

theorem T_pred {j : ℕ} (hj : 1 ≤ j) : T j = T (j - 1) + j := by
  have h := T_succ (j - 1)
  rwa [Nat.sub_add_cancel hj] at h

theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · have h2 := ih (by omega)
      rw [T_succ]
      omega
    · have ha : a = b + 1 := by omega
      subst ha
      exact le_rfl

theorem T_ge (K : ℕ) : K ≤ T K := by
  rcases K with _ | k
  · exact Nat.zero_le _
  · rw [T_succ]
    omega

theorem f_spec (k : ℕ) : k ≤ T (f k) := Nat.find_spec (exists_tri_ge k)

theorem f_min {k t : ℕ} (h : t < f k) : T t < k := by
  have h' := Nat.find_min (exists_tri_ge k) h
  unfold T
  omega

theorem f_le_of {k s : ℕ} (h : k ≤ T s) : f k ≤ s := Nat.find_min' (exists_tri_ge k) h

theorem f_eq {k s : ℕ} (h1 : k ≤ T s) (h2 : ∀ t, t < s → T t < k) : f k = s := by
  apply le_antisymm (f_le_of h1)
  by_contra hlt
  have h3 := h2 (f k) (by omega)
  have h4 := f_spec k
  omega

theorem f_block (s r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ s + 1) : f (T s + r) = s + 1 := by
  apply f_eq
  · rw [T_succ]
    omega
  · intro t ht
    have h3 := T_mono (show t ≤ s by omega)
    omega

theorem f_tri (j : ℕ) : f (T j) = j := by
  rcases j with _ | j
  · exact f_eq le_rfl (fun t ht => absurd ht (Nat.not_lt_zero _))
  · rw [T_succ]
    exact f_block j (j + 1) (by omega) le_rfl

theorem f_zero : f 0 = 0 := by
  have h := f_tri 0
  rwa [T_zero] at h

theorem f_pos {K : ℕ} (hK : 1 ≤ K) : 1 ≤ f K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  exact f_succ_pos k

theorem f_le (K : ℕ) : f K ≤ K := f_le_of (T_ge K)

/-- Block coordinates: every `K ≥ 1` is `T s + r` with `1 ≤ r ≤ s + 1` (and then `f K = s + 1`). -/
theorem decomp {K : ℕ} (hK : 1 ≤ K) : ∃ s r, 1 ≤ r ∧ r ≤ s + 1 ∧ K = T s + r := by
  have h1 := f_pos hK
  have h2 : T (f K - 1) < K := f_min (by omega)
  have h3 := f_spec K
  have h4 := T_pred h1
  exact ⟨f K - 1, K - T (f K - 1), by omega, by omega, by omega⟩

theorem B_zero (k : ℕ) : B 0 k = 1 := B.eq_1 k

theorem B_succ_zero (n : ℕ) : B (n + 1) 0 = 0 := B.eq_2 n

theorem B_succ_succ (n k : ℕ) :
    B (n + 1) (k + 1) = B (n + 1) (k + 1 - f (k + 1)) + (n + f (k + 1)) * B n (k + 1) :=
  B.eq_3 n k

theorem mul_B_zero (n : ℕ) : n * B n 0 = 0 := by
  rcases n with _ | m
  · simp
  · simp [B_succ_zero]

theorem B_rec_zero (n : ℕ) : B (n + 1) 0 = B (n + 1) (0 - f 0) + (n + f 0) * B n 0 := by
  simp only [f_zero, Nat.sub_self, Nat.add_zero, mul_B_zero]

/-- The recursion holds at every `K`, including `K = 0` (where `f 0 = 0`). -/
theorem B_rec (n K : ℕ) : B (n + 1) K = B (n + 1) (K - f K) + (n + f K) * B n K := by
  rcases K with _ | k
  · exact B_rec_zero n
  · exact B_succ_succ n k

theorem B_one (K : ℕ) : B 1 K = K := by
  induction K using Nat.strong_induction_on with
  | h K ih =>
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0
      exact B_succ_zero 0
    · have h1 : B 1 K = B 1 (K - f K) + (0 + f K) * B 0 K := B_rec 0 K
      have h2 := f_pos h0
      have h3 := f_le K
      rw [B_zero, ih (K - f K) (by omega)] at h1
      omega

/-- Difference form of the row rule of the second array:
`B(n+1, K) = B(n+1, K-1) + B(n, K + f K)` for `K ≥ 1`. -/
theorem Q_step (n : ℕ) : ∀ K, 1 ≤ K → B (n + 1) K = B (n + 1) (K - 1) + B n (K + f K) := by
  induction n with
  | zero =>
    intro K hK
    show B 1 K = B 1 (K - 1) + B 0 (K + f K)
    rw [B_one, B_one, B_zero]
    omega
  | succ n ihn =>
    intro K
    induction K using Nat.strong_induction_on with
    | h K ihK =>
      intro hK
      obtain ⟨s, r, hr1, hr2, hKsr⟩ := decomp hK
      have hTs := T_ge s
      have hf : f K = s + 1 := by
        rw [hKsr]
        exact f_block s r hr1 hr2
      have e1 : B (n + 1 + 1) K =
          B (n + 1 + 1) (K - (s + 1)) + (n + 1 + (s + 1)) * B (n + 1) K := by
        have h := B_rec (n + 1) K
        rwa [hf] at h
      have e2 : B (n + 1) K = B (n + 1) (K - 1) + B n (K + (s + 1)) := by
        have h := ihn K hK
        rwa [hf] at h
      have hKs : K + (s + 1) = T (s + 1) + r := by
        rw [T_succ]
        omega
      have hf2 : f (K + (s + 1)) = s + 1 + 1 := by
        rw [hKs]
        exact f_block (s + 1) r hr1 (by omega)
      have e3 : B (n + 1) (K + (s + 1)) =
          B (n + 1) (K - 1) + (n + (s + 1 + 1)) * B n (K + (s + 1)) := by
        have h := B_rec n (K + (s + 1))
        have hc : K + (s + 1) - (s + 1 + 1) = K - 1 := by omega
        rw [hf2, hc] at h
        exact h
      rw [hf]
      rcases Nat.lt_or_ge r 2 with hr | hr
      · have hK1 : K - 1 = T s := by omega
        have hf3 : f (K - 1) = s := by
          rw [hK1]
          exact f_tri s
        have e4 : B (n + 1 + 1) (K - 1) =
            B (n + 1 + 1) (K - (s + 1)) + (n + 1 + s) * B (n + 1) (K - 1) := by
          have h := B_rec (n + 1) (K - 1)
          have hc : K - 1 - s = K - (s + 1) := by omega
          rw [hf3, hc] at h
          exact h
        rw [e1, e2, e3, e4]
        ring
      · have hs : 1 ≤ s := by omega
        have hK1 : K - 1 = T s + (r - 1) := by omega
        have hf3 : f (K - 1) = s + 1 := by
          rw [hK1]
          exact f_block s (r - 1) (by omega) (by omega)
        have e4 : B (n + 1 + 1) (K - 1) =
            B (n + 1 + 1) (K - (s + 1) - 1) + (n + 1 + (s + 1)) * B (n + 1) (K - 1) := by
          have h := B_rec (n + 1) (K - 1)
          have hc : K - 1 - (s + 1) = K - (s + 1) - 1 := by omega
          rw [hf3, hc] at h
          exact h
        have hTp := T_pred hs
        have hf4 : f (K - (s + 1)) = s := by
          have h := f_block (s - 1) (r - 1) (by omega) (by omega)
          have hc1 : T (s - 1) + (r - 1) = K - (s + 1) := by omega
          have hc2 : s - 1 + 1 = s := by omega
          rw [hc1, hc2] at h
          exact h
        have e5 : B (n + 1 + 1) (K - (s + 1)) =
            B (n + 1 + 1) (K - (s + 1) - 1) + B (n + 1) (K - 1) := by
          have h := ihK (K - (s + 1)) (by omega) (by omega)
          have hc : K - (s + 1) + s = K - 1 := by omega
          rw [hf4, hc] at h
          exact h
        rw [e1, e2, e3, e4, e5]
        ring

/-! ### The kept positions are `i + f (i + 2)` -/

theorem T_one : T 1 = 1 := by simp [T]

theorem T_two : T 2 = 3 := by simp [T]

theorem f_mono {a b : ℕ} (h : a ≤ b) : f a ≤ f b := f_le_of (le_trans h (f_spec b))

/-- The `i`-th kept position, in closed form. -/
def g (i : ℕ) : ℕ := i + f (i + 2)

theorem g_strictMono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := f_mono (show i + 2 ≤ i + 1 + 2 by omega)
  unfold g
  omega

theorem kept_iff (c : ℕ) : Kept c ↔ c ≠ 0 ∧ ∀ m : ℕ, 0 < m → c + 2 ≠ T (m + 1) := by
  unfold Kept
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun m hm heq => h m hm ?_⟩
    have h1 : T (m + 1) = (m + 1) * (m + 2) / 2 := rfl
    omega
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun m hm heq => h m hm ?_⟩
    have h1 : T (m + 1) = (m + 1) * (m + 2) / 2 := rfl
    have h2 := T_mono (show 2 ≤ m + 1 by omega)
    rw [T_two] at h2
    omega

theorem g_kept (i : ℕ) : Kept (g i) := by
  rw [kept_iff]
  obtain ⟨s, r, hr1, hr2, hK⟩ := decomp (show 1 ≤ i + 2 by omega)
  have hf : f (i + 2) = s + 1 := by
    rw [hK]
    exact f_block s r hr1 hr2
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      rw [T_zero] at hK
      omega
    · exact h0
  have hT1 := T_succ s
  have hT2 := T_succ (s + 1)
  have hT3 := T_mono (show 1 ≤ s by omega)
  rw [T_one] at hT3
  have hg : g i + 2 = T (s + 1) + r := by
    unfold g
    rw [hf]
    omega
  refine ⟨by unfold g; omega, fun m hm heq => ?_⟩
  rw [hg] at heq
  rcases Nat.lt_or_ge m (s + 1) with h | h
  · have := T_mono (show m + 1 ≤ s + 1 by omega)
    omega
  · have := T_mono (show s + 1 + 1 ≤ m + 1 by omega)
    omega

theorem kept_g {c : ℕ} (hc : Kept c) : ∃ i, g i = c := by
  rw [kept_iff] at hc
  obtain ⟨h0, h⟩ := hc
  obtain ⟨s, r, hr1, hr2, hK⟩ := decomp (show 1 ≤ c + 2 by omega)
  have hs : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h2 | h2
    · exfalso
      rcases Nat.eq_zero_or_pos s with h3 | h3
      · subst h3
        rw [T_zero] at hK
        omega
      · have hs1 : s = 1 := by omega
        subst hs1
        rw [T_one] at hK
        have hr : r = 2 := by omega
        subst hr
        exact h 1 (by omega) (by rw [hK, T_two])
    · exact h2
  have hr : r ≤ s := by
    by_contra hcon
    have hr' : r = s + 1 := by omega
    subst hr'
    exact h s (by omega) (by rw [hK, T_succ])
  have hTp := T_pred (show 1 ≤ s by omega)
  have hT3 := T_mono (show 1 ≤ s - 1 by omega)
  rw [T_one] at hT3
  have hf : f (T (s - 1) + r) = s := by
    have h1 := f_block (s - 1) r hr1 (by omega)
    rwa [show s - 1 + 1 = s by omega] at h1
  refine ⟨T (s - 1) + r - 2, ?_⟩
  unfold g
  rw [show T (s - 1) + r - 2 + 2 = T (s - 1) + r by omega, hf]
  omega

theorem range_g : Set.range g = Set.ofPred Kept := by
  ext c
  constructor
  · rintro ⟨i, rfl⟩
    exact g_kept i
  · intro hc
    exact kept_g hc

theorem nth_kept : Nat.nth Kept = g := by
  have hinf : (Set.ofPred Kept).Infinite := by
    rw [← range_g]
    exact Set.infinite_range_of_injective g_strictMono.injective
  exact (StrictMono.range_inj (Nat.nth_strictMono hinf) g_strictMono).1
    (by rw [Nat.range_nth_of_infinite hinf, range_g])

/-! ### The identity -/

theorem A_zero (k : ℕ) : A 0 k = 1 := by rw [A]

theorem A_succ (n k : ℕ) : A (n + 1) k = ∑ i ∈ range (k + 1), A n (g i) := by
  rw [A, nth_kept]

theorem f_two : f 2 = 2 := by
  have h := f_block 1 1 le_rfl (by omega)
  rwa [T_one] at h

theorem B_two (n : ℕ) : B n 2 = (n + 1).factorial := by
  induction n with
  | zero => rw [B_zero]; rfl
  | succ n ih =>
    have h := B_rec n 2
    rw [f_two, Nat.sub_self, B_succ_zero, ih] at h
    rw [h, Nat.factorial_succ (n + 1)]
    ring

/-- Row rule of the second array, shifted by two columns. -/
theorem B_row (n k : ℕ) :
    B (n + 1) (k + 2) = (n + 1).factorial + ∑ i ∈ range (k + 1), B n (g i + 2) := by
  have h1 : B (n + 1) 1 = (n + 1).factorial := by
    have h := Q_step n 1 le_rfl
    have hf1 : f 1 = 1 := by
      have h := f_block 0 1 le_rfl le_rfl
      rwa [T_zero] at h
    rw [hf1, Nat.sub_self, B_succ_zero, B_two] at h
    omega
  induction k with
  | zero =>
    have h := Q_step n 2 (by omega)
    rw [show 2 - 1 = 1 from rfl, h1] at h
    rw [h, Finset.sum_range_one]
    unfold g
    rw [show 0 + f (0 + 2) + 2 = 2 + f 2 by simp only [Nat.zero_add]; omega]
  | succ k ih =>
    have h := Q_step n (k + 1 + 2) (by omega)
    rw [show k + 1 + 2 - 1 = k + 2 by omega, ih] at h
    rw [h, Finset.sum_range_succ _ (k + 1)]
    unfold g
    rw [show k + 1 + f (k + 1 + 2) + 2 = k + 1 + 2 + f (k + 1 + 2) by omega]
    ring

/-- The right-hand side of the conjecture moved to one side. -/
noncomputable def C (n k : ℕ) : ℕ := ∑ j ∈ range (n + 1), (n - j).factorial * A j k

theorem C_row (n k : ℕ) :
    C (n + 1) k = (n + 1).factorial + ∑ i ∈ range (k + 1), C n (g i) := by
  unfold C
  rw [Finset.sum_range_succ', A_zero, Finset.sum_comm]
  simp only [A_succ, Nat.add_sub_add_right, Finset.mul_sum, Nat.sub_zero, mul_one]
  ring

theorem B_eq_C (n : ℕ) : ∀ k, B n (k + 2) = C n k := by
  induction n with
  | zero =>
    intro k
    simp [C, B_zero, A_zero]
  | succ n ih =>
    intro k
    rw [B_row, C_row]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => ih (g i))

end OMA.A156628Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a156628.main := by
  intro n k
  have h := OMA.A156628Proof.B_eq_C n k
  unfold OMA.A156628Proof.C at h
  rw [Finset.sum_range_succ, Nat.sub_self] at h
  rw [h]
  push_cast
  simp
