import OMAStatements.S_oeis_a355282

namespace OMA.P355282
open OMA.S_oeis_a355282

def Mg (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
  | n + 1, k + 1 => Mg x n k + x (k + 1) * Mg x n (k + 1)

def Jg (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, _ + 1 => 0 | m + 1, 0 => -(x m * Jg x m 0)
  | m + 1, i + 1 => Jg x m i - x m * Jg x m (i + 1)

def Hg (x : ℕ → ℤ) (a : ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 1
  | k + 1, m + 1 => Hg x a k (m + 1) + x (a + k) * Hg x a (k + 1) m

lemma Hg0 (x : ℕ → ℤ) a k : Hg x a k 0 = 1 := by cases k <;> simp [Hg]
lemma Jg_lt (x : ℕ → ℤ) : ∀ m i, m < i → Jg x m i = 0
  | 0, 0, h => by omega | 0, _ + 1, _ => rfl | _ + 1, 0, h => by omega
  | m + 1, i + 1, h => by rw [Jg, Jg_lt x m i (by omega), Jg_lt x m (i + 1) (by omega)]; ring
lemma Mg_lt (x : ℕ → ℤ) : ∀ n k, n < k → Mg x n k = 0
  | 0, 0, h => by omega | 0, _ + 1, _ => rfl | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by rw [Mg, Mg_lt x n k (by omega), Mg_lt x n (k + 1) (by omega)]; ring

lemma Jg_row (x : ℕ → ℤ) m (v : ℕ → ℤ) :
    ∑ i ∈ Finset.range (m + 2), Jg x (m + 1) i * v i =
      ∑ i ∈ Finset.range (m + 1), Jg x m i * v (i + 1) - x m * ∑ i ∈ Finset.range (m + 1), Jg x m i * v i := by
  have h1 : ∑ i ∈ Finset.range (m + 1), Jg x m (i + 1) * v (i + 1) = ∑ i ∈ Finset.range m, Jg x m (i + 1) * v (i + 1) := by
    rw [Finset.sum_range_succ, Jg_lt x m (m + 1) (by omega)]; ring
  have h3 : ∑ i ∈ Finset.range (m + 1), Jg x (m + 1) (i + 1) * v (i + 1) =
      ∑ i ∈ Finset.range (m + 1), Jg x m i * v (i + 1) - x m * ∑ i ∈ Finset.range (m + 1), Jg x m (i + 1) * v (i + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Jg]; ring
  rw [Finset.sum_range_succ', h3, h1, Finset.sum_range_succ' (fun i => Jg x m i * v i) m, Jg]; ring

lemma Jg_Mg (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ m k, ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x i k = if m = k then 1 else 0
  | 0, 0 => by simp [Jg, Mg] | 0, _ + 1 => by simp [Jg, Mg]
  | m + 1, k => by
    rw [Jg_row x m (Mg x · k)]
    cases k with
    | zero =>
      rw [Finset.sum_eq_zero fun i _ => by rw [Mg]; ring, Jg_Mg x hx m 0]
      by_cases hm : m = 0
      · subst hm; simp [hx]
      · simp [hm]
    | succ k =>
      have h0 : ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (i + 1) (k + 1) =
          ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x i k + x (k + 1) * ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x i (k + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Mg]; ring
      rw [h0, Jg_Mg x hx m k, Jg_Mg x hx m (k + 1)]
      by_cases h1 : m = k; · subst h1; simp
      by_cases h2 : m = k + 1; · subst h2; simp
      simp [h1, h2]

lemma Hg_bot (x : ℕ → ℤ) a : ∀ k j, Hg x a (k + 1) (j + 1) = Hg x (a + 1) k (j + 1) + x a * Hg x a (k + 1) j
  | 0, j => by rw [Hg, Hg, Hg]; simp
  | k + 1, 0 => by
    have e1 := Hg_bot x a k 0; simp only [Hg, Hg0, mul_one] at e1 ⊢
    rw [show a + 1 + k = a + (k + 1) by omega]; linear_combination e1
  | k + 1, j + 1 => by
    have ih := Hg_bot x a k (j + 1); have ihj := Hg_bot x a (k + 1) j
    have e1 : Hg x a (k + 2) (j + 2) = Hg x a (k + 1) (j + 2) + x (a + (k + 1)) * Hg x a (k + 2) (j + 1) := by rw [Hg]
    have e3 : Hg x (a + 1) (k + 1) (j + 2) = Hg x (a + 1) k (j + 2) + x (a + 1 + k) * Hg x (a + 1) (k + 1) (j + 1) := by rw [Hg]
    have e4 : Hg x a (k + 2) (j + 1) = Hg x a (k + 1) (j + 1) + x (a + (k + 1)) * Hg x a (k + 2) j := by rw [Hg]
    rw [show a + 1 + k = a + (k + 1) by omega] at e3
    linear_combination e1 + ih - e3 + x (a + (k + 1)) * ihj - x a * e4

lemma Mg_Hg (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ k j, Mg x (k + j) k = Hg x 0 (k + 1) j
  | 0, 0 => by simp [Mg, Hg]
  | 0, j + 1 => by rw [Hg, Hg]; simp [Mg, hx]
  | k + 1, 0 => by have e := Mg_Hg x hx k 0; simp [Hg] at e ⊢; rw [Mg, Mg_lt x k (k + 1) (by omega), e]; ring
  | k + 1, j + 1 => by
    have e1 : Mg x (k + 1 + (j + 1)) (k + 1) = Mg x (k + (j + 1)) k + x (k + 1) * Mg x (k + 1 + j) (k + 1) := by
      show Mg x (k + 1 + j + 1) (k + 1) = _; rw [Mg, show k + 1 + j = k + (j + 1) by omega]
    rw [e1, Mg_Hg x hx k (j + 1), Mg_Hg x hx (k + 1) j]
    rw [show Hg x 0 (k + 1 + 1) (j + 1) = Hg x 0 (k + 1) (j + 1) + x (0 + (k + 1)) * Hg x 0 (k + 1 + 1) j by rw [Hg], zero_add]

lemma conv (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ m k s,
    ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (m + k + (i + s)) (m + k) = Hg x m (k + 1) (m + s)
  | 0, k, s => by simpa [Jg] using Mg_Hg x hx k s
  | m + 1, k, s => by
    rw [Jg_row x m fun i => Mg x (m + 1 + k + (i + s)) (m + 1 + k)]
    have h1 : ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (m + 1 + k + (i + 1 + s)) (m + 1 + k) = Hg x m (k + 2) (m + (s + 1)) := by
      rw [← conv x hx m (k + 1) (s + 1)]
      exact Finset.sum_congr rfl fun i _ => by rw [show m + 1 + k + (i + 1 + s) = m + (k + 1) + (i + (s + 1)) by omega, show m + 1 + k = m + (k + 1) by omega]
    have h2 : ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (m + 1 + k + (i + s)) (m + 1 + k) = Hg x m (k + 2) (m + s) := by
      rw [← conv x hx m (k + 1) s]; exact Finset.sum_congr rfl fun _ _ => by rw [show m + 1 + k = m + (k + 1) by omega]
    rw [h1, h2, show m + 1 + s = m + s + 1 by omega, show m + (s + 1) = m + s + 1 by omega]
    linear_combination Hg_bot x m (k + 1) (m + s)

lemma Hg1 (x : ℕ → ℤ) a : ∀ j, Hg x a 1 j = x a ^ j
  | 0 => by simp [Hg]
  | j + 1 => by rw [Hg, Hg, Hg1 x a j]; simp; ring

lemma Hg_sc (x w : ℕ → ℤ) (c : ℤ) (hw : ∀ j, w j = c * x j) a : ∀ k m, Hg w a k m = c ^ m * Hg x a k m
  | 0, 0 => by simp [Hg] | 0, _ + 1 => by rw [Hg, Hg]; ring | _ + 1, 0 => by rw [Hg, Hg]; simp
  | k + 1, m + 1 => by rw [Hg, Hg, Hg_sc x w c hw a k (m + 1), Hg_sc x w c hw a (k + 1) m, hw]; ring

def Gg (y : ℕ → ℤ) (a : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, k, m => Hg y a k m | N + 1, k, 0 => Gg y a N k 0
  | N + 1, k, m + 1 => Gg y a N k (m + 1) - Gg y a N k m

lemma Gg0 (y : ℕ → ℤ) a k : ∀ N, Gg y a N k 0 = 1 | 0 => Hg0 .. | N + 1 => by rw [Gg, Gg0]
lemma Gg_ss (y : ℕ → ℤ) a k : ∀ N m, Gg y a N (k + 1) (m + 1) = Gg y a N k (m + 1) + y (a + k) * Gg y a N (k + 1) m
  | 0, m => by rw [Gg, Gg, Gg, Hg]
  | N + 1, 0 => by have e := Gg_ss y a k N 0; simp only [Gg, Gg0, mul_one] at e ⊢; linear_combination e
  | N + 1, m + 1 => by rw [Gg, Gg, Gg]; linear_combination Gg_ss y a k N (m + 1) - Gg_ss y a k N m
lemma Gg_lt (y : ℕ → ℤ) a : ∀ N m, N < m → Gg y a N 0 m = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => by simp [Gg, Hg]
  | _ + 1, 0, h => by omega
  | N + 1, m + 1, h => by rw [Gg, Gg_lt y a N (m + 1) (by omega), Gg_lt y a N m (by omega)]; ring

lemma Hg_sh (y z : ℕ → ℤ) (hz : ∀ j, z j = y j - 1) a : ∀ k m, Hg z a (k + 1) m = Gg y a (m + k) (k + 1) m
  | 0, 0 => by rw [Gg0, Hg0]
  | 0, m + 1 => by
    have e0 : Hg z a 1 (m + 1) = z a * Hg z a 1 m := by rw [Hg, Hg]; simp
    have e2 := Gg_ss y a 0 m m; simp only [zero_add, add_zero] at e2
    rw [Gg_lt y a m (m + 1) (by omega)] at e2
    rw [Hg_sh y z hz a 0 m, hz] at e0; rw [e0, show m + 1 + 0 = m + 1 by omega, Gg, e2]; ring
  | k + 1, 0 => by rw [Gg0, Hg]
  | k + 1, m + 1 => by
    have ihm := Hg_sh y z hz a (k + 1) m; rw [show m + (k + 1) = m + 1 + k by omega] at ihm
    rw [Hg, Hg_sh y z hz a k (m + 1), ihm, hz, show m + 1 + (k + 1) = m + 1 + k + 1 by omega, Gg, Gg_ss y a (k + 1) (m + 1 + k) m]; ring

lemma Gg_sum (y : ℕ → ℤ) a k : ∀ N m, Gg y a N k m = ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Nat.choose N i : ℤ) * Hg y a k (m - i)
  | 0, m => by rw [Finset.sum_range_succ', Gg]; simp
  | N + 1, 0 => by rw [Gg, Gg_sum y a k N 0]; simp
  | N + 1, m + 1 => by
    rw [Gg, Gg_sum y a k N (m + 1), Gg_sum y a k N m, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
    have h : ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (i + 1) * (Nat.choose (N + 1) (i + 1) : ℤ) * Hg y a k (m + 1 - (i + 1)) =
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (i + 1) * (Nat.choose N (i + 1) : ℤ) * Hg y a k (m + 1 - (i + 1)) -
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Nat.choose N i : ℤ) * Hg y a k (m - i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Nat.choose_succ_succ, Nat.add_sub_add_right]; push_cast; ring
    rw [h]; simp; ring

lemma M_eq (q : ℤ) : ∀ n k, M q n k = Mg (f q) n k
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => rfl | n + 1, k + 1 => by rw [M, Mg, M_eq q n k, M_eq q n (k + 1)]; ring

lemma T_eq (q : ℤ) m k : T q (m + k + 1) (k + 1) = Hg (f q) m (k + 1) m := by
  have hI i (hi : i ≤ m) : I q m i = Jg (f q) m i := by
    have hmat : (Matrix.of fun a b : Fin (m + 1) => Jg (f q) a b) * Mtrunc q (m + 1) = 1 := by
      ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 : ∑ j : Fin (m + 1), Jg (f q) a j * Mtrunc q (m + 1) j b = ∑ j ∈ Finset.range (m + 1), Jg (f q) a j * Mg (f q) j b := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ => by simp [Mtrunc, M_eq]
      have h2 : ∑ j ∈ Finset.range (m + 1), Jg (f q) a j * Mg (f q) j b = ∑ j ∈ Finset.range ((a : ℕ) + 1), Jg (f q) a j * Mg (f q) j b :=
        (Finset.sum_subset (fun j hj => by have := a.isLt; simp only [Finset.mem_range] at hj ⊢; omega)
          fun j _ hj => by simp only [Finset.mem_range] at hj; rw [Jg_lt _ _ _ (by omega)]; ring).symm
      rw [show (∑ j : Fin (m + 1), (Matrix.of fun a b : Fin (m + 1) => Jg (f q) a b) a j * Mtrunc q (m + 1) j b) = _ from h1,
        h2, Jg_Mg (f q) (by simp [f])]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, show (a : ℕ) ≠ b from fun h => hab (Fin.ext h)]
    unfold I; rw [dif_pos hi, Matrix.inv_eq_left_inv hmat]; simp
  unfold T; rw [if_neg (by omega)]
  have hc := conv (f q) (by simp [f]) m k 0; simp only [add_zero] at hc
  rw [show m + k + 1 - (k + 1) = m by omega, show m + k + 1 - 1 = m + k by omega, ← hc]
  exact Finset.sum_congr rfl fun i hi => by rw [Finset.mem_range] at hi; rw [hI i (by omega), M_eq]

lemma qb_lt (q : ℤ) : ∀ n k, n < k → qbinom q n k = 0
  | 0, 0, h => by omega | 0, _ + 1, _ => rfl | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by rw [qbinom, qb_lt q n k (by omega), qb_lt q n (k + 1) (by omega)]; ring
lemma qb_self (q : ℤ) : ∀ n, qbinom q n n = 1
  | 0 => rfl | n + 1 => by rw [qbinom, qb_self q n, qb_lt q n (n + 1) (by omega)]; ring

lemma Hg_pow (q : ℤ) a : ∀ k j, Hg (q ^ ·) a (k + 1) j = q ^ (a * j) * qbinom q (j + k) k
  | 0, j => by rw [Hg1, show qbinom q (j + 0) 0 = 1 by cases j <;> rfl, pow_mul]; ring
  | k + 1, 0 => by rw [Hg, show 0 + (k + 1) = k + 1 by omega, qb_self]; simp
  | k + 1, j + 1 => by
    have e1 : qbinom q (j + 1 + (k + 1)) (k + 1) = qbinom q (j + 1 + k) k + q ^ (k + 1) * qbinom q (j + (k + 1)) (k + 1) := by
      show qbinom q (j + 1 + k + 1) (k + 1) = _; rw [qbinom, show j + 1 + k = j + (k + 1) by omega]
    rw [Hg, Hg_pow q a k (j + 1), Hg_pow q a (k + 1) j, e1]; ring

end OMA.P355282

open OMA.P355282 OMA.S_oeis_a355282 in
theorem OMA.solution : type_of% @OMA.S_oeis_a355282.main := fun q hq =>
  ⟨fun n => by rw [T_eq q n 0, Hg1], fun n k hk hkn => by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - (k + 1), by omega⟩
    have fm j : (q - 1) * f q j = q ^ j - 1 := by
      have h := sub_dvd_pow_sub_pow q 1 j; rw [one_pow] at h; unfold f; rw [mul_comm, Int.ediv_mul_cancel h]
    have h1 := Hg_sc (f q) (fun j => q ^ j - 1) (q - 1) (fun j => (fm j).symm) m (k + 1) m
    have h2 := Hg_sh (q ^ ·) (fun j => q ^ j - 1) (fun _ => rfl) m k m
    have h3 : ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * qbinom q (m + k - i) k * (Nat.choose (m + k) i : ℤ) * q ^ (m * (m - i)) =
        (q - 1) ^ m * T q (m + k + 1) (k + 1) := by
      rw [T_eq, ← h1, h2, Gg_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [Finset.mem_range] at hi; rw [Hg_pow, show m - i + k = m + k - i by omega]; ring
    rw [show m + k + 1 - (k + 1) = m by omega, show m + k + 1 - 1 = m + k by omega, show k + 1 - 1 = k by omega,
      h3, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (sub_ne_zero.2 hq))]⟩
