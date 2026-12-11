import OMAStatements.S_oeis_a380645
import Mathlib

namespace LabS
/-- weighted number of paths of m steps from height 0 to height h; a down-step into height k weighs w k -/
def T (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | m + 1, h => (if h = 0 then 0 else T w m (h - 1)) + w h * T w m (h + 1)
/-- product of the weights below h -/
def d (w : ℕ → ℕ) (h : ℕ) : ℕ := ∏ i ∈ Finset.range h, w i
end LabS

namespace LabB
open OMA.S_oeis_a380645

/-- weight of one step from height x to height y; zero when the step is not allowed -/
def E (w : ℕ → ℕ) (x y : ℕ) : ℕ :=
  if y = x + 1 then 1 else if x = y + 1 then w y else 0

/-- weight of a path of m steps with heights at most N -/
def pw (w : ℕ → ℕ) {N m : ℕ} (p : Fin (m + 1) → Fin (N + 1)) : ℕ :=
  ∏ i : Fin m, E w (p i.castSucc).val (p i.succ).val

/-- capped path sum: paths of m steps from height 0 to height h with all heights at most N -/
def S (w : ℕ → ℕ) (N m h : ℕ) : ℕ :=
  ∑ p : Fin (m + 1) → Fin (N + 1),
    if (p 0).val = 0 ∧ (p (Fin.last m)).val = h then pw w p else 0

theorem pw_snoc (w : ℕ → ℕ) {N m : ℕ} (q : Fin (m + 1) → Fin (N + 1)) (x : Fin (N + 1)) :
    pw w (Fin.snoc q x : Fin (m + 1 + 1) → Fin (N + 1)) =
      pw w q * E w (q (Fin.last m)).val x.val := by
  unfold pw
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

theorem sum_snoc {α : Type} [Fintype α] (m : ℕ) (f : (Fin (m + 1 + 1) → α) → ℕ) :
    ∑ p, f p = ∑ q : Fin (m + 1) → α, ∑ x : α, f (Fin.snoc q x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (m + 1 + 1) => α)).sum_comp f, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem step_term (w : ℕ → ℕ) (a l h P : ℕ) :
    (if a = 0 then P * E w l h else 0) =
      (if h = 0 then 0 else if a = 0 ∧ l = h - 1 then P else 0) +
        w h * (if a = 0 ∧ l = h + 1 then P else 0) := by
  unfold E
  split_ifs <;> first | omega | ring

theorem S_zero (w : ℕ → ℕ) (N h : ℕ) : S w N 0 h = if h = 0 then 1 else 0 := by
  unfold S
  by_cases h0 : h = 0
  · subst h0
    rw [if_pos rfl, Finset.sum_eq_single (fun _ => (0 : Fin (N + 1)))]
    · simp [pw]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨h1, _⟩
      apply hb
      funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi]
      exact Fin.ext h1
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h0]
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have h3 : (Fin.last 0 : Fin (0 + 1)) = 0 := rfl
    rw [h3] at h2
    omega

theorem S_cap (w : ℕ → ℕ) (N m h : ℕ) (hN : N < h) : S w N m h = 0 := by
  unfold S
  apply Finset.sum_eq_zero
  intro p _
  rw [if_neg]
  rintro ⟨_, h2⟩
  have h3 := (p (Fin.last m)).isLt
  omega

theorem S_succ (w : ℕ → ℕ) (N m h : ℕ) (hN : h ≤ N) :
    S w N (m + 1) h = (if h = 0 then 0 else S w N m (h - 1)) + w h * S w N m (h + 1) := by
  unfold S
  rw [sum_snoc]
  simp only [pw_snoc, Fin.snoc_last, Fin.snoc_apply_zero]
  have inner : ∀ q : Fin (m + 1) → Fin (N + 1),
      (∑ x : Fin (N + 1), if (q 0).val = 0 ∧ x.val = h then
          pw w q * E w (q (Fin.last m)).val x.val else 0) =
      (if h = 0 then 0 else if (q 0).val = 0 ∧ (q (Fin.last m)).val = h - 1 then pw w q else 0) +
        w h * (if (q 0).val = 0 ∧ (q (Fin.last m)).val = h + 1 then pw w q else 0) := by
    intro q
    rw [← step_term, Finset.sum_eq_single (⟨h, Nat.lt_succ_of_le hN⟩ : Fin (N + 1))]
    · simp
    · intro b _ hb
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact hb (Fin.ext h2)
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  rw [Finset.sum_congr rfl (fun q _ => inner q), Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  by_cases h0 : h = 0
  · simp only [if_pos h0, Finset.sum_const_zero]
  · simp only [if_neg h0]

theorem T_zero_of_lt (w : ℕ → ℕ) : ∀ (m h : ℕ), m < h → LabS.T w m h = 0 := by
  intro m
  induction m with
  | zero =>
    intro h hh
    have h0 : h ≠ 0 := by omega
    simp only [LabS.T, if_neg h0]
  | succ m ih =>
    intro h hh
    have h0 : h ≠ 0 := by omega
    simp only [LabS.T, if_neg h0]
    rw [ih (h - 1) (by omega), ih (h + 1) (by omega)]
    simp

theorem S_eq_T (w : ℕ → ℕ) (N : ℕ) :
    ∀ (m h : ℕ), h ≤ N → m + h ≤ 2 * N → S w N m h = LabS.T w m h := by
  intro m
  induction m with
  | zero =>
    intro h _ _
    rw [S_zero]
    simp only [LabS.T]
  | succ m ih =>
    intro h hN hm
    rw [S_succ w N m h hN]
    simp only [LabS.T]
    have e1 : (if h = 0 then 0 else S w N m (h - 1)) =
        (if h = 0 then 0 else LabS.T w m (h - 1)) := by
      by_cases h0 : h = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0]
        exact ih (h - 1) (by omega) (by omega)
    have e2 : S w N m (h + 1) = LabS.T w m (h + 1) := by
      by_cases hc : h + 1 ≤ N
      · exact ih (h + 1) hc (by omega)
      · rw [S_cap w N m (h + 1) (by omega), T_zero_of_lt w m (h + 1) (by omega)]
    rw [e1, e2]

theorem moment_eq_S (a : ℕ → ℕ) (n : ℕ) : moment a n = S (weight a) n (2 * n) 0 := by
  unfold moment S
  apply Finset.sum_congr rfl
  intro p _
  by_cases hD : IsDyck p
  · rw [if_pos hD]
    obtain ⟨h0, hl, hs⟩ := hD
    have hc : (p 0).val = 0 ∧ (p (Fin.last (2 * n))).val = 0 := ⟨by simp [h0], by simp [hl]⟩
    rw [if_pos hc]
    unfold pw
    apply Finset.prod_congr rfl
    intro i _
    unfold E
    rcases hs i with h1 | h1 <;> split_ifs <;> first | rfl | omega
  · rw [if_neg hD]
    by_cases hc : (p 0).val = 0 ∧ (p (Fin.last (2 * n))).val = 0
    · rw [if_pos hc]
      have hex : ∃ i : Fin (2 * n), ¬ ((p i.succ).val = (p i.castSucc).val + 1 ∨
          (p i.castSucc).val = (p i.succ).val + 1) := by
        by_contra hcon
        exact hD ⟨Fin.ext hc.1, Fin.ext hc.2, fun i => by
          by_contra hi
          exact hcon ⟨i, hi⟩⟩
      obtain ⟨i, hi⟩ := hex
      symm
      unfold pw
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      unfold E
      split_ifs <;> first | rfl | omega
    · rw [if_neg hc]

theorem bridge :
    ∀ (a : ℕ → ℕ) (n : ℕ), moment a n = LabS.T (weight a) (2 * n) 0 := by
  intro a n
  rw [moment_eq_S]
  exact S_eq_T (weight a) n (2 * n) 0 (Nat.zero_le n) (by omega)

end LabB

namespace LabT
open OMA.S_oeis_a380645

theorem T_zero (w : ℕ → ℕ) (h : ℕ) : LabS.T w 0 h = if h = 0 then 1 else 0 := by
  rfl

theorem T_succ (w : ℕ → ℕ) (m h : ℕ) :
    LabS.T w (m + 1) h =
      (if h = 0 then 0 else LabS.T w m (h - 1)) + w h * LabS.T w m (h + 1) := by
  rfl

theorem d_zero (w : ℕ → ℕ) : LabS.d w 0 = 1 := by
  simp [LabS.d]

theorem d_succ (w : ℕ → ℕ) (h : ℕ) : LabS.d w (h + 1) = LabS.d w h * w h := by
  simp [LabS.d, Finset.prod_range_succ]

theorem zero :
    ∀ (w : ℕ → ℕ) (m h : ℕ), m < h → LabS.T w m h = 0 := by
  intro w m
  induction m with
  | zero =>
    intro h hh
    have h0 : h ≠ 0 := by omega
    rw [T_zero, if_neg h0]
  | succ m ih =>
    intro h hh
    have h0 : h ≠ 0 := by omega
    rw [T_succ, if_neg h0, ih (h - 1) (by omega), ih (h + 1) (by omega)]
    simp

theorem diag :
    ∀ (w : ℕ → ℕ) (m : ℕ), LabS.T w m m = 1 := by
  intro w m
  induction m with
  | zero => simp [T_zero]
  | succ m ih =>
    rw [T_succ, if_neg (by omega), zero w m (m + 1 + 1) (by omega)]
    simpa using ih

theorem parity_zero (w : ℕ → ℕ) :
    ∀ (m h : ℕ), (m + h) % 2 = 1 → LabS.T w m h = 0 := by
  intro m
  induction m with
  | zero =>
    intro h hh
    have h0 : h ≠ 0 := by omega
    rw [T_zero, if_neg h0]
  | succ m ih =>
    intro h hh
    rw [T_succ, ih (h + 1) (by omega)]
    by_cases h0 : h = 0
    · simp [h0]
    · rw [if_neg h0, ih (h - 1) (by omega)]
      simp

theorem step_expand (w : ℕ → ℕ) (m1 m2 N : ℕ) (h1 : m1 ≤ N) :
    ∑ h ∈ Finset.range (N + 1), LabS.T w (m1 + 1) h * LabS.d w h * LabS.T w m2 h =
      ∑ h ∈ Finset.range N, LabS.T w m1 h * LabS.d w (h + 1) * LabS.T w m2 (h + 1) +
      ∑ h ∈ Finset.range N, LabS.T w m2 h * LabS.d w (h + 1) * LabS.T w m1 (h + 1) := by
  have e : ∀ h, LabS.T w (m1 + 1) h * LabS.d w h * LabS.T w m2 h =
      (if h = 0 then 0 else LabS.T w m1 (h - 1)) * LabS.d w h * LabS.T w m2 h +
      LabS.T w m2 h * LabS.d w (h + 1) * LabS.T w m1 (h + 1) := by
    intro h
    rw [T_succ, d_succ]
    ring
  rw [Finset.sum_congr rfl (fun h _ => e h), Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp
  · rw [Finset.sum_range_succ, zero w m1 (N + 1) (by omega)]
    simp

theorem step_shift (w : ℕ → ℕ) (m1 m2 N : ℕ) (h1 : m1 ≤ N) (h2 : m2 ≤ N) :
    ∑ h ∈ Finset.range (N + 1), LabS.T w (m1 + 1) h * LabS.d w h * LabS.T w m2 h =
      ∑ h ∈ Finset.range (N + 1), LabS.T w m1 h * LabS.d w h * LabS.T w (m2 + 1) h := by
  have e : ∀ h, LabS.T w m1 h * LabS.d w h * LabS.T w (m2 + 1) h =
      LabS.T w (m2 + 1) h * LabS.d w h * LabS.T w m1 h := fun h => by ring
  rw [step_expand w m1 m2 N h1, Finset.sum_congr rfl (fun h _ => e h),
    step_expand w m2 m1 N h2, add_comm]

theorem convolution (w : ℕ → ℕ) :
    ∀ (m2 m1 N : ℕ), m1 + m2 < N →
      ∑ h ∈ Finset.range N, LabS.T w m1 h * LabS.d w h * LabS.T w m2 h =
        LabS.T w (m1 + m2) 0 := by
  intro m2
  induction m2 with
  | zero =>
    intro m1 N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp [T_zero, d_zero]
  | succ m2 ih =>
    intro m1 N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [← step_shift w m1 m2 N' (by omega) (by omega), ih (m1 + 1) (N' + 1) (by omega)]
    congr 1
    omega

theorem sum_pair (f : ℕ → ℕ) (N : ℕ) :
    ∑ h ∈ Finset.range (2 * N), f h =
      ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem even :
    ∀ (w : ℕ → ℕ) (i j n : ℕ), i < n → j < n →
      LabS.T w (2 * (i + j)) 0 =
        ∑ k ∈ Finset.range n, LabS.T w (2 * i) (2 * k) * LabS.d w (2 * k) * LabS.T w (2 * j) (2 * k) := by
  intro w i j n hi hj
  have hc := convolution w (2 * j) (2 * i) (2 * (i + j + n)) (by omega)
  rw [show 2 * (i + j) = 2 * i + 2 * j by ring, ← hc, sum_pair]
  have hpar : ∀ k, LabS.T w (2 * i) (2 * k + 1) = 0 :=
    fun k => parity_zero w _ _ (by omega)
  simp only [hpar, zero_mul, add_zero]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  rw [zero w (2 * i) (2 * k) (by omega)]
  simp

theorem odd :
    ∀ (w : ℕ → ℕ) (i j n : ℕ), i < n → j < n →
      LabS.T w (2 * (i + j) + 2) 0 =
        ∑ k ∈ Finset.range n,
          LabS.T w (2 * i + 1) (2 * k + 1) * LabS.d w (2 * k + 1) * LabS.T w (2 * j + 1) (2 * k + 1) := by
  intro w i j n hi hj
  have hc := convolution w (2 * j + 1) (2 * i + 1) (2 * (i + j + n + 1)) (by omega)
  rw [show 2 * (i + j) + 2 = 2 * i + 1 + (2 * j + 1) by ring, ← hc, sum_pair]
  have hpar : ∀ k, LabS.T w (2 * i + 1) (2 * k) = 0 :=
    fun k => parity_zero w _ _ (by omega)
  simp only [hpar, zero_mul, zero_add]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  rw [zero w (2 * i + 1) (2 * k + 1) (by omega)]
  simp

end LabT

namespace LabH
open OMA.S_oeis_a380645

/-- H1: determinant of L * diagonal D * transpose L for a lower unitriangular L -/
theorem det_ldl (n : ℕ) (L : Matrix (Fin n) (Fin n) ℤ) (D : Fin n → ℤ)
    (hL0 : ∀ i j : Fin n, i < j → L i j = 0) (hL1 : ∀ i : Fin n, L i i = 1) :
    Matrix.det (L * Matrix.diagonal D * L.transpose) = ∏ k : Fin n, D k := by
  have hdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun i j hij => hL0 i j hij)]
    exact Finset.prod_eq_one (fun i _ => hL1 i)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hdet, one_mul, mul_one]

/-- entries of L * diagonal D * transpose L -/
theorem ldl_apply (n : ℕ) (L : Matrix (Fin n) (Fin n) ℤ) (D : Fin n → ℤ) (i j : Fin n) :
    (L * Matrix.diagonal D * L.transpose) i j = ∑ k : Fin n, L i k * D k * L j k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- H1 + H2 in the form used twice: a matrix whose entries factor through a unitriangular table -/
theorem det_of_factor (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ)
    (hA : ∀ i j : Fin n, A i j = ((∑ k ∈ Finset.range n, f i.val k * g k * f j.val k : ℕ) : ℤ))
    (h0 : ∀ i k : ℕ, i < k → f i k = 0) (h1 : ∀ i : ℕ, f i i = 1) :
    A.det = ((∏ k ∈ Finset.range n, g k : ℕ) : ℤ) := by
  have hA' : A = (Matrix.of fun i k : Fin n => (f i.val k.val : ℤ)) *
      Matrix.diagonal (fun k : Fin n => (g k.val : ℤ)) *
      (Matrix.of fun i k : Fin n => (f i.val k.val : ℤ)).transpose := by
    ext i j
    rw [hA, ldl_apply, ← Fin.sum_univ_eq_sum_range (fun k => f i.val k * g k * f j.val k) n,
      Nat.cast_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Matrix.of_apply, Nat.cast_mul]
  rw [hA', det_ldl, ← Fin.prod_univ_eq_prod_range g n, Nat.cast_prod]
  · intro i j hij
    simp only [Matrix.of_apply]
    rw [h0 i.val j.val hij, Nat.cast_zero]
  · intro i
    simp only [Matrix.of_apply]
    rw [h1, Nat.cast_one]

theorem d_succ (w : ℕ → ℕ) (h : ℕ) : LabS.d w (h + 1) = LabS.d w h * w h :=
  Finset.prod_range_succ _ _

theorem d_even (w : ℕ → ℕ) (k : ℕ) :
    LabS.d w (2 * k) = ∏ i ∈ Finset.range k, (w (2 * i) * w (2 * i + 1)) := by
  induction k with
  | zero => simp [LabS.d]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, show 2 * (k + 1) = 2 * k + 1 + 1 from by ring,
      d_succ, d_succ, mul_assoc]

theorem d_odd (w : ℕ → ℕ) (k : ℕ) :
    LabS.d w (2 * k + 1) = w 0 * ∏ i ∈ Finset.range k, (w (2 * i + 1) * w (2 * i + 2)) := by
  induction k with
  | zero => simp [LabS.d]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih,
      show 2 * (k + 1) + 1 = 2 * k + 2 + 1 from by ring, d_succ,
      show 2 * k + 2 = 2 * k + 1 + 1 from by ring, d_succ, mul_assoc]

/-- H3, generic regrouping -/
theorem prod_prod_range (f : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), ∏ i ∈ Finset.range k, f i =
      ∏ i ∈ Finset.range n, f i ^ (n - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ _ (n + 1), ih]
    have h1 : ∏ i ∈ Finset.range (n + 1), f i ^ (n + 1 - i)
        = (∏ i ∈ Finset.range (n + 1), f i ^ (n - i)) * ∏ i ∈ Finset.range (n + 1), f i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show n + 1 - i = (n - i) + 1 from by omega, pow_succ]
    rw [h1, Finset.prod_range_succ (fun i => f i ^ (n - i)) n, Nat.sub_self, pow_zero, mul_one]

theorem prod_prod_range' (f : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.range n, ∏ i ∈ Finset.range k, f i =
      ∏ i ∈ Finset.range (n - 1), f i ^ (n - 1 - i) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    exact prod_prod_range f n

theorem prod_d_even (w : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.range n, LabS.d w (2 * k) =
      ∏ i ∈ Finset.range (n - 1), (w (2 * i) * w (2 * i + 1)) ^ (n - 1 - i) :=
  (Finset.prod_congr rfl (fun k _ => d_even w k)).trans
    (prod_prod_range' (fun i => w (2 * i) * w (2 * i + 1)) n)

theorem prod_d_odd (w : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.range n, LabS.d w (2 * k + 1) =
      w 0 ^ n * ∏ i ∈ Finset.range (n - 1), (w (2 * i + 1) * w (2 * i + 2)) ^ (n - 1 - i) := by
  have h1 : ∏ k ∈ Finset.range n, LabS.d w (2 * k + 1) =
      ∏ k ∈ Finset.range n, (w 0 * ∏ i ∈ Finset.range k, (w (2 * i + 1) * w (2 * i + 2))) :=
    Finset.prod_congr rfl (fun k _ => d_odd w k)
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    prod_prod_range' (fun i => w (2 * i + 1) * w (2 * i + 2)) n]

theorem hankel_formula
    (hE : ∀ (w : ℕ → ℕ) (i j n : ℕ), i < n → j < n →
          LabS.T w (2 * (i + j)) 0 =
            ∑ k ∈ Finset.range n, LabS.T w (2 * i) (2 * k) * LabS.d w (2 * k) * LabS.T w (2 * j) (2 * k))
    (hO : ∀ (w : ℕ → ℕ) (i j n : ℕ), i < n → j < n →
          LabS.T w (2 * (i + j) + 2) 0 =
            ∑ k ∈ Finset.range n,
              LabS.T w (2 * i + 1) (2 * k + 1) * LabS.d w (2 * k + 1) * LabS.T w (2 * j + 1) (2 * k + 1))
    (hD : ∀ (w : ℕ → ℕ) (m : ℕ), LabS.T w m m = 1)
    (hZ : ∀ (w : ℕ → ℕ) (m h : ℕ), m < h → LabS.T w m h = 0) :
    ∀ (a w : ℕ → ℕ), (∀ n, a n = LabS.T w (2 * n) 0) → ∀ n : ℕ,
      hankel a 0 n = ∏ i ∈ Finset.range (n - 1),
          (((w (2 * i) * w (2 * i + 1) : ℕ) : ℤ) ^ (n - 1 - i)) ∧
      hankel a 1 n = (w 0 : ℤ) ^ n * (∏ i ∈ Finset.range (n - 1),
          (((w (2 * i + 1) * w (2 * i + 2) : ℕ) : ℤ) ^ (n - 1 - i))) := by
  intro a w ha n
  constructor
  · have h := det_of_factor n (fun i j : Fin n => (a (0 + i.val + j.val) : ℤ))
      (fun i k => LabS.T w (2 * i) (2 * k)) (fun k => LabS.d w (2 * k))
      (fun i j => by
        show (a (0 + i.val + j.val) : ℤ) = _
        rw [ha, Nat.zero_add, hE w i.val j.val n i.isLt j.isLt])
      (fun i k hik => hZ w (2 * i) (2 * k) (by omega))
      (fun i => hD w (2 * i))
    show Matrix.det (fun i j : Fin n => (a (0 + i.val + j.val) : ℤ)) = _
    rw [h, prod_d_even, Nat.cast_prod]
    exact Finset.prod_congr rfl (fun i _ => Nat.cast_pow _ _)
  · have h := det_of_factor n (fun i j : Fin n => (a (1 + i.val + j.val) : ℤ))
      (fun i k => LabS.T w (2 * i + 1) (2 * k + 1)) (fun k => LabS.d w (2 * k + 1))
      (fun i j => by
        show (a (1 + i.val + j.val) : ℤ) = _
        rw [ha, show 2 * (1 + i.val + j.val) = 2 * (i.val + j.val) + 2 from by ring,
          hO w i.val j.val n i.isLt j.isLt])
      (fun i k hik => hZ w (2 * i + 1) (2 * k + 1) (by omega))
      (fun i => hD w (2 * i + 1))
    show Matrix.det (fun i j : Fin n => (a (1 + i.val + j.val) : ℤ)) = _
    rw [h, prod_d_odd, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    exact congrArg (fun x => (w 0 : ℤ) ^ n * x)
      (Finset.prod_congr rfl (fun i _ => Nat.cast_pow _ _))

end LabH

namespace LabE
open OMA.S_oeis_a380645

/-- no path of m steps from height 0 reaches a height above m -/
theorem T_zero (w : ℕ → ℕ) : ∀ (m h : ℕ), m < h → LabS.T w m h = 0 := by
  intro m
  induction m with
  | zero =>
    intro h hh
    have h0 : h ≠ 0 := by omega
    simp only [LabS.T, if_neg h0]
  | succ m ih =>
    intro h hh
    have h0 : h ≠ 0 := by omega
    simp only [LabS.T, if_neg h0]
    rw [ih (h - 1) (by omega), ih (h + 1) (by omega)]
    simp

/-- T w m h only reads the weights w k with 2 * k + 2 ≤ m + h -/
theorem T_congr (w w' : ℕ → ℕ) : ∀ (m h : ℕ),
    (∀ k, 2 * k + 2 ≤ m + h → w k = w' k) → LabS.T w m h = LabS.T w' m h := by
  intro m
  induction m with
  | zero =>
    intro h _
    simp only [LabS.T]
  | succ m ih =>
    intro h hw
    simp only [LabS.T]
    have e2 : LabS.T w m (h + 1) = LabS.T w' m (h + 1) :=
      ih (h + 1) (fun k hk => hw k (by omega))
    have e3 : w h * LabS.T w m (h + 1) = w' h * LabS.T w' m (h + 1) := by
      rcases Nat.lt_or_ge h m with hlt | hge
      · rw [hw h (by omega), e2]
      · rw [T_zero w m (h + 1) (by omega), T_zero w' m (h + 1) (by omega)]
        simp
    rw [e3]
    by_cases h0 : h = 0
    · simp only [if_pos h0]
    · simp only [if_neg h0]
      rw [ih (h - 1) (fun k hk => hw k (by omega))]

/-- the weight at a height below n only reads the sequence below n -/
theorem weight_congr (a b : ℕ → ℕ) (n : ℕ) (hab : ∀ k, k < n → a k = b k) :
    ∀ h, h < n → weight a h = weight b h := by
  intro h hh
  unfold weight
  by_cases h0 : h = 0
  · simp only [if_pos h0]
  · simp only [if_neg h0]
    apply hab
    have hp : 0 < 2 ^ h.log2 := Nat.two_pow_pos _
    omega

/-- the sequence, defined by recursion on all earlier values -/
def fixSeq : ℕ → ℕ
  | n => LabS.T (weight (fun k => if _h : k < n then fixSeq k else 0)) (2 * n) 0
termination_by n => n
decreasing_by assumption

theorem fixSeq_eq (n : ℕ) : fixSeq n = LabS.T (weight fixSeq) (2 * n) 0 := by
  rw [fixSeq]
  apply T_congr
  intro k hk
  apply weight_congr _ _ n
  · intro j hj
    simp only [dif_pos hj]
  · omega

theorem exists_fix
    (hB : ∀ (a : ℕ → ℕ) (n : ℕ), moment a n = LabS.T (weight a) (2 * n) 0) :
    ∃ a : ℕ → ℕ, ∀ n, a n = moment a n :=
  ⟨fixSeq, fun n => (fixSeq_eq n).trans (hB fixSeq n).symm⟩

end LabE

namespace LabV
open OMA.S_oeis_a380645

/-- two last steps peeled off a path that ends at height 0 -/
theorem T_two (w : ℕ → ℕ) (m : ℕ) :
    LabS.T w (m + 2) 0 = w 0 * (LabS.T w m 0 + w 1 * LabS.T w m 2) := by
  simp [LabS.T]

/-- with w 0 = 1 the even moments are positive -/
theorem T_even_pos (w : ℕ → ℕ) (hw : w 0 = 1) (n : ℕ) : 0 < LabS.T w (2 * n) 0 := by
  induction n with
  | zero => simp [LabS.T]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, T_two, hw, one_mul]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem weight_zero (a : ℕ → ℕ) : weight a 0 = 1 := by
  simp [weight]

theorem pos :
    ∀ a : ℕ → ℕ, (∀ n, a n = LabS.T (weight a) (2 * n) 0) → ∀ h : ℕ, 0 < weight a h := by
  intro a ha h
  have hpos : ∀ n, 0 < a n := by
    intro n
    rw [ha n]
    exact T_even_pos (weight a) (weight_zero a) n
  unfold weight
  split_ifs
  · exact Nat.zero_lt_one
  · exact hpos _

theorem values :
    ∀ a : ℕ → ℕ, (∀ n, a n = LabS.T (weight a) (2 * n) 0) →
      a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 5 ∧ a 4 = 15 ∧ a 5 = 52 := by
  intro a ha
  have hw0 : weight a 0 = 1 := weight_zero a
  have l1 : Nat.log2 1 = 0 := by simp [Nat.log2_def]
  have l2 : Nat.log2 2 = 1 := by simp [Nat.log2_def]
  have l3 : Nat.log2 3 = 1 := by simp [Nat.log2_def]
  have l4 : Nat.log2 4 = 2 := by simp [Nat.log2_def]
  have h0 : a 0 = 1 := by
    have h := ha 0
    simp [LabS.T] at h
    exact h
  have h1 : a 1 = 1 := by
    have h := ha 1
    simp [LabS.T, hw0] at h
    exact h
  have hw1 : weight a 1 = 1 := by simp [weight, l1, h1]
  have hw2 : weight a 2 = 1 := by simp [weight, l2, h1]
  have h2 : a 2 = 2 := by
    have h := ha 2
    simp [LabS.T, hw0, hw1, hw2] at h
    exact h
  have h3 : a 3 = 5 := by
    have h := ha 3
    simp [LabS.T, hw0, hw1, hw2] at h
    exact h
  have hw3 : weight a 3 = 2 := by simp [weight, l3, h2]
  have h4 : a 4 = 15 := by
    have h := ha 4
    simp [LabS.T, hw0, hw1, hw2, hw3] at h
    exact h
  have hw4 : weight a 4 = 1 := by simp [weight, l4, h1]
  have h5 : a 5 = 52 := by
    have h := ha 5
    simp [LabS.T, hw0, hw1, hw2, hw3, hw4] at h
    exact h
  exact ⟨h0, h1, h2, h3, h4, h5⟩

end LabV

namespace LabA
open OMA.S_oeis_a380645
theorem final
    (hB : ∀ (a : ℕ → ℕ) (n : ℕ), moment a n = LabS.T (weight a) (2 * n) 0)
    (hX : ∃ a : ℕ → ℕ, ∀ n, a n = moment a n)
    (hH : ∀ (a w : ℕ → ℕ), (∀ n, a n = LabS.T w (2 * n) 0) → ∀ n : ℕ,
          hankel a 0 n = ∏ i ∈ Finset.range (n - 1),
              (((w (2 * i) * w (2 * i + 1) : ℕ) : ℤ) ^ (n - 1 - i)) ∧
          hankel a 1 n = (w 0 : ℤ) ^ n * (∏ i ∈ Finset.range (n - 1),
              (((w (2 * i + 1) * w (2 * i + 2) : ℕ) : ℤ) ^ (n - 1 - i))))
    (hV1 : ∀ a : ℕ → ℕ, (∀ n, a n = LabS.T (weight a) (2 * n) 0) →
          a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 5 ∧ a 4 = 15 ∧ a 5 = 52)
    (hV2 : ∀ a : ℕ → ℕ, (∀ n, a n = LabS.T (weight a) (2 * n) 0) → ∀ h : ℕ, 0 < weight a h) :
    type_of% @OMA.S_oeis_a380645.main := by
  obtain ⟨a, ha⟩ := hX
  have ha' : ∀ n, a n = LabS.T (weight a) (2 * n) 0 := fun n => (ha n).trans (hB a n)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hV1 a ha'
  have hw := hV2 a ha'
  refine ⟨a, ha, h0, h1, h2, h3, h4, h5, fun n => ?_⟩
  obtain ⟨e0, e1⟩ := hH a (weight a) ha' n
  refine ⟨e0, e1, ?_, ?_⟩
  · rw [e0]
    exact Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast Nat.mul_pos (hw _) (hw _)) _)
  · rw [e1]
    exact mul_pos (pow_pos (by exact_mod_cast hw 0) _)
      (Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast Nat.mul_pos (hw _) (hw _)) _))

theorem result : type_of% @OMA.S_oeis_a380645.main :=
  LabA.final LabB.bridge (LabE.exists_fix LabB.bridge)
    (LabH.hankel_formula LabT.even LabT.odd LabT.diag LabT.zero) LabV.values LabV.pos
end LabA

theorem OMA.solution : type_of% @OMA.S_oeis_a380645.main := LabA.result
