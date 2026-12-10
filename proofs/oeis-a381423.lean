import OMAStatements.S_oeis_a381423
import Mathlib


section

namespace D5.S3.Analytic.Polynomial.HermiteSignedMode

open Finset

def q0 (n j : ℕ) : ℚ :=
  if j ≤ n ∧ (n - j) % 2 = 0 then
    (-1 : ℚ) ^ ((n - j) / 2) * n.factorial * 2 ^ j /
      (((n - j) / 2).factorial * j.factorial)
  else 0

noncomputable def physicistsHermite (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n / 2 + 1), Polynomial.monomial (n - 2 * k)
    ((-1 : ℚ) ^ k * n.factorial * 2 ^ (n - 2 * k) /
      (k.factorial * (n - 2 * k).factorial))

def q9 (j : ℕ) : ℕ := (j + 1) * (j + 2) * (j + 3) * (j + 4)
def q4 (r : ℕ) : ℕ := 16 * (2 * r) * (2 * r - 1)
def rises (n r : ℕ) : Prop := 4 * r ≤ n ∧ q4 r ≤ q9 (n - 4 * r)
private instance (n r : ℕ) : Decidable (rises n r) := inferInstanceAs (Decidable (_ ∧ _))
private def qb (n : ℕ) := (range (n + 1)).filter (rises n)
private theorem qe (n : ℕ) : 0 ∈ qb n := by
  simp [qb, rises, q4, q9]
def mode (n : ℕ) : ℕ := (qb n).max' ⟨0, qe n⟩
theorem q3 (n : ℕ) : rises n (mode n) :=
  (mem_filter.mp (max'_mem _ _)).2
theorem qd {n r : ℕ} (h : rises n r) : r ≤ mode n := by
  apply le_max'
  exact mem_filter.mpr ⟨mem_range.mpr (by have := h.1; omega), h⟩

private theorem q8 : Monotone q9 := by
  intro a b h
  unfold q9
  gcongr
private theorem qc : Monotone q4 := by
  intro a b h
  unfold q4
  gcongr
theorem qi {n r s : ℕ} (h : rises n r) (hs : s ≤ r) : rises n s := by
  refine ⟨by have := h.1; omega, ?_⟩
  exact (qc hs).trans (h.2.trans (q8 (by omega)))
private theorem qj {n r : ℕ} (h : rises n r) : rises (n + 1) r :=
  ⟨by have := h.1; omega, h.2.trans (q8 (by omega))⟩
private theorem qh {n r : ℕ} (h : rises (n + 1) (r + 1)) : rises n r := by
  refine ⟨by have := h.1; omega, ?_⟩
  exact (qc (by omega : r ≤ r + 1)).trans
    (h.2.trans (q8 (by omega)))
private theorem qk (n : ℕ) : mode n ≤ mode (n + 1) ∧ mode (n + 1) ≤ mode n + 1 := by
  refine ⟨qd (qj (q3 n)), ?_⟩
  cases h : mode (n + 1) with
  | zero => omega
  | succ r =>
    have hr := q3 (n + 1)
    rw [h] at hr
    have := qd (qh hr)
    omega

def q1 (n r : ℕ) : ℚ :=
  2 ^ (n - 4 * r) / ((2 * r).factorial * (n - 4 * r).factorial)

theorem qf (n r : ℕ) : 0 < q1 n r := by
  unfold q1
  positivity

theorem ql (n r : ℕ) (h : 4 * (r + 1) ≤ n) :
    q1 n (r + 1) * q4 (r + 1) = q1 n r * q9 (n - 4 * (r + 1)) := by
  let j := n - 4 * (r + 1)
  have hj : n - 4 * r = j + 4 := by dsimp [j]; omega
  have hr : 2 * (r + 1) = 2 * r + 2 := by omega
  have hr' : 2 * r + 2 - 1 = 2 * r + 1 := by omega
  simp only [q1, q4, q9, hj, hr, hr']
  change (2 : ℚ)^j / (↑((2 * r + 2).factorial) * ↑(j.factorial)) *
      ↑(16 * (2 * r + 2) * (2 * r + 1)) =
    2^(j + 4) / (↑((2 * r).factorial) * ↑((j + 4).factorial)) *
      ↑((j + 1) * (j + 2) * (j + 3) * (j + 4))
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, pow_add]
  have hrf : (↑((2 * r).factorial) : ℚ) ≠ 0 := by positivity
  have hjf : (↑(j.factorial) : ℚ) ≠ 0 := by positivity
  field_simp
  <;> ring

private theorem qa (n r : ℕ) (h : 4 * (r + 1) ≤ n) :
    q1 n r ≤ q1 n (r + 1) ↔ rises n (r + 1) := by
  have hd : (0 : ℚ) < q4 (r + 1) := by
    unfold q4
    have : 0 < 2 * (r + 1) - 1 := by omega
    positivity
  have hw := qf n r
  have he := ql n r h
  constructor
  · intro hh
    refine ⟨h, ?_⟩
    have hh' := mul_le_mul_of_nonneg_right hh hd.le
    rw [he] at hh'
    exact_mod_cast (by nlinarith : (q4 (r + 1) : ℚ) ≤ q9 (n - 4 * (r + 1)))
  · intro hh
    have hh' : (q4 (r + 1) : ℚ) ≤ q9 (n - 4 * (r + 1)) := by exact_mod_cast hh.2
    have hm := mul_le_mul_of_nonneg_left hh' hw.le
    nlinarith [he]

private theorem q7 (n r : ℕ) (hr : 4 * r ≤ n) : q1 n r ≤ q1 n (mode n) := by
  by_cases h : r ≤ mode n
  · have aux : ∀ k, k ≤ mode n → ∀ i, i ≤ k → q1 n i ≤ q1 n k := by
      intro k
      induction k with
      | zero =>
        intro hk i hi
        have : i = 0 := by omega
        subst i
        rfl
      | succ k ih =>
        intro hk i hi
        by_cases hik : i ≤ k
        · exact (ih (by omega) i hik).trans
            ((qa n k (by have := (q3 n).1; omega)).mpr
              (qi (q3 n) hk))
        · have : i = k + 1 := by omega
          subst i
          rfl
    exact aux _ le_rfl r h
  · have aux : ∀ k, 4 * k ≤ n → mode n ≤ k → q1 n k ≤ q1 n (mode n) := by
      intro k
      induction k with
      | zero =>
        intro hk hm
        have : mode n = 0 := by omega
        rw [this]
      | succ k ih =>
        intro hk hm
        by_cases hkm : mode n ≤ k
        · have hnot : ¬ rises n (k + 1) := fun hh => by have := qd hh; omega
          have hlt : q1 n (k + 1) < q1 n k :=
            lt_of_not_ge (fun hh => hnot ((qa n k hk).mp hh))
          exact hlt.le.trans (ih (by omega) hkm)
        · have : mode n = k + 1 := by omega
          rw [this]
    exact aux r hr (by omega)

theorem qg (n r : ℕ) (hr : 4 * r ≤ n) (hm : mode n < r) :
    q1 n r < q1 n (mode n) := by
  cases r with
  | zero => omega
  | succ r =>
    have hnot : ¬ rises n (r + 1) := fun hh => by have := qd hh; omega
    have hlt : q1 n (r + 1) < q1 n r :=
      lt_of_not_ge (fun hh => hnot ((qa n r hr).mp hh))
    exact hlt.trans_le (q7 n r (by omega))

theorem q5 (n r : ℕ) (hr : 4 * r ≤ n) :
    q0 n (n - 4 * r) = n.factorial * q1 n r := by
  have hs : n - (n - 4 * r) = 4 * r := by omega
  have he : 4 * r/2 = 2 * r := by omega
  simp [q0, hs, he, show (4 * r)%2 = 0 by omega, show (n - 4 * r ≤ n) by omega, q1,
    show (-1 : ℚ)^(2 * r) = 1 by rw [pow_mul]; norm_num]
  <;> ring

theorem q6 (n j : ℕ) : q0 n j ≤ 0 ∨
    ∃ r, 4 * r ≤ n ∧ j = n - 4 * r ∧ q0 n j = n.factorial * q1 n r := by
  by_cases h : j ≤ n ∧ (n - j)%2 = 0
  · by_cases h4 : (n - j)%4 = 0
    · right
      let r := (n - j)/4
      have hr : n - j = 4 * r := by dsimp [r]; omega
      have hj : j = n - 4 * r := by omega
      exact ⟨r, by omega, hj, hj ▸ q5 n r (by omega)⟩
    · left
      have he : (n - j)/2 = 2 * ((n - j)/4) + 1 := by omega
      have hp : (-1 : ℚ)^((n - j)/2) = -1 := by
        rw [he, pow_add, pow_mul]
        norm_num
      rw [q0, if_pos h, hp]
      have : (0 : ℚ) < n.factorial := by positivity
      have : (0 : ℚ) < 2^j := by positivity
      have : (0 : ℚ) < ((n - j)/2).factorial * j.factorial := by positivity
      exact (div_neg_of_neg_of_pos (by nlinarith) this).le
  · left
    simp [q0, h]

noncomputable def a (n : ℕ) : ℕ := n - 4 * mode n

def IsSmallestMax (n j : ℕ) : Prop :=
  j ≤ n ∧ (∀ k, k ≤ n → (physicistsHermite n).coeff k ≤ (physicistsHermite n).coeff j) ∧
    ∀ k, k ≤ n → (physicistsHermite n).coeff k = (physicistsHermite n).coeff j → j ≤ k

theorem q2 (n j : ℕ) (hj : j ≤ n) :
    (physicistsHermite n).coeff j = q0 n j := by
  classical
  simp only [physicistsHermite, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases h : j ≤ n ∧ (n - j)%2 = 0
  · rw [q0, if_pos h]
    have he : n - 2 * ((n - j)/2) = j := by omega
    rw [sum_eq_single ((n - j)/2)]
    · simp [he]
    · intro b hb hne
      have hn : 2 * b ≤ n := by have := mem_range.mp hb; omega
      have hh : n - 2 * b ≠ j := by omega
      simp [hh, Ne.symm hh]
    · intro hh
      exact (hh (mem_range.mpr (by omega))).elim
  · rw [q0, if_neg h]
    apply sum_eq_zero
    intro b hb
    have hn : 2 * b ≤ n := by have := mem_range.mp hb; omega
    have hh : n - 2 * b ≠ j := by
      intro he
      apply h
      constructor <;> omega
    simp [hh, Ne.symm hh]

private theorem a_spec (n : ℕ) : IsSmallestMax n (a n) := by
  have hm := (q3 n).1
  have ha : a n ≤ n := Nat.sub_le _ _
  have hcoeff := q5 n (mode n) hm
  have hp : (0 : ℚ) < n.factorial * q1 n (mode n) := by
    have := qf n (mode n)
    positivity
  refine ⟨ha, ?_, ?_⟩
  · intro k hk
    rw [q2 n k hk, q2 n (a n) ha]
    change q0 n k ≤ q0 n (n - 4 * mode n)
    rw [hcoeff]
    rcases q6 n k with h | ⟨r, hr, hj, hc⟩
    · exact h.trans hp.le
    · rw [hc]
      exact mul_le_mul_of_nonneg_left (q7 n r hr) (by positivity)
  · intro k hk he
    rw [q2 n k hk, q2 n (a n) ha] at he
    change q0 n k = q0 n (n - 4 * mode n) at he
    rw [hcoeff] at he
    rcases q6 n k with h | ⟨r, hr, hj, hc⟩
    · linarith
    · have hle : r ≤ mode n := by
        by_contra hh
        have ht := qg n r hr (by omega)
        have hnf : (0 : ℚ) < n.factorial := by positivity
        rw [hc] at he
        nlinarith
      dsimp [a]
      omega

def claim : Prop :=
  (∀ n, IsSmallestMax n (a n)) ∧
  ∀ n : ℕ, (a (n + 1) : ℤ) - (a n : ℤ) = 1 ∨ (a (n + 1) : ℤ) - (a n : ℤ) = -3

theorem result : claim := by
  refine ⟨a_spec, ?_⟩
  intro n
  have hs := qk n
  have hm := (q3 n).1
  have hn := (q3 (n + 1)).1
  have hcases : mode (n + 1) = mode n ∨ mode (n + 1) = mode n + 1 := by omega
  dsimp [a]
  rcases hcases with h | h
  · left; omega
  · right; omega

end D5.S3.Analytic.Polynomial.HermiteSignedMode

end

namespace OMA.P_oeis_a381423

open D5.S3.Analytic.Polynomial.HermiteSignedMode

theorem smax_iff (n j : ℕ) : OMA.S_oeis_a381423.IsSmallestMax n j ↔ IsSmallestMax n j := Iff.rfl

theorem smax_unique {n j j' : ℕ} (h : IsSmallestMax n j) (h' : IsSmallestMax n j') : j = j' := by
  have e : (physicistsHermite n).coeff j = (physicistsHermite n).coeff j' :=
    le_antisymm (h'.2.1 j h.1) (h.2.1 j' h'.1)
  exact le_antisymm (h.2.2 j' h'.1 e.symm) (h'.2.2 j h.1 e)

end OMA.P_oeis_a381423

theorem OMA.solution : type_of% @OMA.S_oeis_a381423.main := by
  obtain ⟨ha, hd⟩ := D5.S3.Analytic.Polynomial.HermiteSignedMode.result
  refine ⟨fun n => ⟨_, ha n⟩, ?_⟩
  intro n j j' h h'
  have e1 := OMA.P_oeis_a381423.smax_unique h (ha n)
  have e2 := OMA.P_oeis_a381423.smax_unique h' (ha (n + 1))
  subst e1 e2
  exact hd n
