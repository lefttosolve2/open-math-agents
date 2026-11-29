import OMAStatements.S_oeis_a325690

-- Problem: A325690: Number of length-3 integer partitions of n whose largest part is not the sum of the other two.
-- Credit: @SSmurf
-- Method: a(n) = (n^2 + 6)/12 - [n even] * (n/4), from counting all length-3 partitions (shift by 6)
-- and the ones with x = y + z; the recurrence then holds because the defect is 12-periodic,
-- and the generating function follows coefficientwise.

namespace SSmurfA325690

open OMA.S_oeis_a325690

/-- All length-3 partitions `x ≥ y ≥ z ≥ 1` of `n`. -/
def S (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
    t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1

/-- Those whose largest part is the sum of the other two. -/
def B (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (S n).filter fun t => t.1 = t.2.1 + t.2.2

lemma mem_S {n x y z : ℕ} : (x, y, z) ∈ S n ↔ 1 ≤ z ∧ x + y + z = n ∧ z ≤ y ∧ y ≤ x := by
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨h5, _⟩⟩, h7, h8, h9⟩
    exact ⟨h5, h7, h8, h9⟩
  · rintro ⟨h5, h7, h8, h9⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h7, h8, h9⟩ <;> omega

lemma a_eq (n : ℕ) : a n + (B n).card = (S n).card := by
  have h : a n = ((S n).filter fun t : ℕ × ℕ × ℕ => ¬ t.1 = t.2.1 + t.2.2).card := by
    unfold a
    congr 1
    ext t
    simp only [S, Finset.mem_filter, ne_eq]
    tauto
  rw [h, B, add_comm]
  exact Finset.card_filter_add_card_filter_not _

lemma card_B (n : ℕ) : (B n).card = if n % 2 = 0 then n / 4 else 0 := by
  split_ifs with h
  · have hc : (Finset.Icc 1 (n / 4)).card = n / 4 := by simp
    rw [← hc]
    symm
    apply Finset.card_nbij' (fun z => (n / 2, n / 2 - z, z)) (fun t => t.2.2)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_Icc] at hz
      simp only [Finset.mem_coe, B, Finset.mem_filter, mem_S, and_true, true_and]
      omega
    · rintro ⟨x, y, z⟩ ht
      simp only [Finset.mem_coe, B, Finset.mem_filter, mem_S, and_true, true_and] at ht
      show z ∈ (Finset.Icc 1 (n / 4) : Set ℕ)
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro z _
      rfl
    · rintro ⟨x, y, z⟩ ht
      simp only [Finset.mem_coe, B, Finset.mem_filter, mem_S, and_true, true_and] at ht
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y, z⟩ ht
    simp only [B, Finset.mem_filter, mem_S, and_true, true_and] at ht
    omega

lemma card_z (m c : ℕ) (hc : 1 ≤ c) :
    ((S m).filter fun t : ℕ × ℕ × ℕ => t.2.2 = c).card = (m - c) / 2 + 1 - c := by
  have hc' : (Finset.Icc c ((m - c) / 2)).card = (m - c) / 2 + 1 - c := by simp
  rw [← hc']
  symm
  apply Finset.card_nbij' (fun y => (m - c - y, y, c)) (fun t => t.2.1)
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S, and_true, true_and]
    omega
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S, and_true, true_and] at ht
    show y ∈ (Finset.Icc c ((m - c) / 2) : Set ℕ)
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  · intro y _
    rfl
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S, and_true, true_and] at ht
    simp only [Prod.mk.injEq, and_true, true_and]
    omega

lemma card_ge3 (n : ℕ) :
    ((S (n + 6)).filter fun t : ℕ × ℕ × ℕ => 3 ≤ t.2.2).card = (S n).card := by
  apply Finset.card_nbij' (fun t => (t.1 - 2, t.2.1 - 2, t.2.2 - 2))
    (fun t => (t.1 + 2, t.2.1 + 2, t.2.2 + 2))
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S, and_true, true_and] at ht ⊢
    omega
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S, and_true, true_and] at ht ⊢
    omega
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S, and_true, true_and] at ht
    simp only [Prod.mk.injEq, and_true, true_and]
    omega
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_coe, mem_S, and_true, true_and] at ht
    simp only [Prod.mk.injEq, and_true, true_and]
    omega

lemma card_S_add6 (n : ℕ) : (S (n + 6)).card = (S n).card + (n + 3) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S (n + 6))
    (fun t : ℕ × ℕ × ℕ => 3 ≤ t.2.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.2.2))
    (fun t : ℕ × ℕ × ℕ => t.2.2 = 1)
  have e1 : ((S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.2.2)).filter
      (fun t : ℕ × ℕ × ℕ => t.2.2 = 1) = (S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => t.2.2 = 1) := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, mem_S, and_true, true_and]
    constructor
    · intro h; omega
    · intro h; omega
  have e2 : ((S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.2.2)).filter
      (fun t : ℕ × ℕ × ℕ => ¬ t.2.2 = 1) =
        (S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => t.2.2 = 2) := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, mem_S, and_true, true_and]
    constructor
    · intro h; omega
    · intro h; omega
  rw [e1, e2, card_z _ 1 le_rfl, card_z _ 2 (by norm_num)] at h2
  rw [card_ge3] at h1
  omega

lemma card_S (n : ℕ) : (S n).card = (n ^ 2 + 6) / 12 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [card_S_add6, ih m (by omega)]
      have e : (m + 6) ^ 2 + 6 = (m ^ 2 + 6) + 12 * (m + 3) := by ring
      rw [e, Nat.add_mul_div_left _ _ (by norm_num)]

/-- The closed form. -/
def F (n : ℕ) : ℤ := (((n ^ 2 + 6) / 12 : ℕ) : ℤ) - (((if n % 2 = 0 then n / 4 else 0) : ℕ) : ℤ)

lemma a_F (n : ℕ) : (a n : ℤ) = F n := by
  have h := a_eq n
  rw [card_B, card_S] at h
  unfold F
  generalize (n ^ 2 + 6) / 12 = q at h ⊢
  generalize (if n % 2 = 0 then n / 4 else 0) = r at h ⊢
  omega

lemma F_add12 (n : ℕ) : F (n + 12) = F n + 2 * n + 12 - (if n % 2 = 0 then 3 else 0) := by
  unfold F
  have h1 : (n + 12) ^ 2 + 6 = (n ^ 2 + 6) + 12 * (2 * n + 12) := by ring
  have h2 : (n + 12) % 2 = n % 2 := by omega
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num), h2]
  generalize (n ^ 2 + 6) / 12 = q
  split_ifs with h <;> push_cast <;> omega

lemma F_rec (m : ℕ) :
    F (m + 9) = F (m + 7) + F (m + 6) + F (m + 5) - F (m + 4) - F (m + 3) - F (m + 2) + F m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 12 with h | h
    · interval_cases m <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 12 := ⟨m - 12, by omega⟩
      have hk := ih k (by omega)
      rw [show k + 12 + 9 = (k + 9) + 12 by ring, show k + 12 + 7 = (k + 7) + 12 by ring,
        show k + 12 + 6 = (k + 6) + 12 by ring, show k + 12 + 5 = (k + 5) + 12 by ring,
        show k + 12 + 4 = (k + 4) + 12 by ring, show k + 12 + 3 = (k + 3) + 12 by ring,
        show k + 12 + 2 = (k + 2) + 12 by ring]
      rw [F_add12 (k + 9), F_add12 (k + 7), F_add12 (k + 6), F_add12 (k + 5), F_add12 (k + 4),
        F_add12 (k + 3), F_add12 (k + 2), F_add12 k]
      split_ifs <;> omega

lemma a_rec (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = a (n - 2) + a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) - a (n - 7) +
      a (n - 9) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rw [show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega,
    show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega,
    show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega,
    show m + 9 - 9 = m by omega]
  simp only [a_F]
  exact F_rec m

end SSmurfA325690

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a325690.main := by
  refine ⟨SSmurfA325690.a_rec, ?_⟩
  have hQ : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℤ) =
      1 - X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 - X ^ 9 := by ring
  have hP : (X ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) = X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 := by
    ring
  rw [hQ, hP]
  ext k
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mk, coeff_mul_X_pow', coeff_X_pow]
  rcases Nat.lt_or_ge k 9 with h | h
  · interval_cases k <;> simp [SSmurfA325690.a_F, SSmurfA325690.F]
  · have hr := SSmurfA325690.a_rec k (by omega)
    simp only [show 2 ≤ k by omega, show 3 ≤ k by omega, show 4 ≤ k by omega, show 5 ≤ k by omega,
      show 6 ≤ k by omega, show 7 ≤ k by omega, show 9 ≤ k by omega, if_true,
      show k ≠ 3 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega, if_false]
    linarith
