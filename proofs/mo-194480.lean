import OMAStatements.S_mo_194480
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_194480
open OMA.S_mo_194480 Finset

section
variable {K : Type*} [Field K] (r : K)

lemma mu0 : plancherelMellin r 0 = 1 := by simp [plancherelMellin]

lemma muk (n : ℤ) (k : ℕ) (h : n = k + 1 ∨ n = -(k + 1)) :
    plancherelMellin r n = -(1 - r) / 2 * r ^ k := by
  unfold plancherelMellin
  rw [if_neg (by omega)]
  have : n.natAbs = k + 1 := by omega
  rw [this, Nat.add_sub_cancel]

lemma Icc_succ (k : ℕ) : Icc (-((k : ℤ) + 1)) ((k : ℤ) + 1) =
    insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Icc (-(k : ℤ)) k)) := by
  ext x; simp only [mem_Icc, mem_insert]; omega

lemma sum_Icc_succ (k : ℕ) (f : ℤ → K) :
    ∑ x ∈ Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), f x =
      f (-((k : ℤ) + 1)) + f ((k : ℤ) + 1) + ∑ x ∈ Icc (-(k : ℤ)) k, f x := by
  push_cast
  rw [Icc_succ, sum_insert, sum_insert, add_assoc]
  · simp only [mem_Icc]; omega
  · simp only [mem_insert, mem_Icc]; omega

def V (k : ℕ) (j : ℤ) : K := ∑ l ∈ Icc (-(k : ℤ)) k, plancherelMellin r (j + l)
def U (i : ℕ) (j : ℤ) : K := plancherelMellin r (j + i) + plancherelMellin r (j - i)
def T (n : ℕ) (j : ℤ) : K := ∑ l ∈ Icc (-(n : ℤ)) n, macdonaldCoeff r n l * plancherelMellin r (j + l)

lemma V_succ (k : ℕ) (j : ℤ) : V r (k + 1) j = V r k j + U r (k + 1) j := by
  unfold V U
  rw [sum_Icc_succ]
  push_cast
  rw [show j + -((k : ℤ) + 1) = j - ((k : ℤ) + 1) by ring]
  ring

variable (h2 : (2 : K) ≠ 0)
include h2

lemma part1 (n : ℤ) :
    (1 + r ^ 2) * plancherelMellin r n -
        r * (plancherelMellin r (n - 1) + plancherelMellin r (n + 1)) =
      if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0 := by
  rcases (show n = 0 ∨ n = 1 ∨ n = -1 ∨ 2 ≤ n ∨ n ≤ -2 by omega) with h | h | h | h | h
  · subst h
    rw [if_pos rfl, mu0, muk r (0 - 1) 0 (by omega), muk r (0 + 1) 0 (by omega)]
    field_simp; ring
  · subst h
    rw [if_neg (by omega), if_pos (by rfl), muk r 1 0 (by omega), sub_self, mu0,
      muk r (1 + 1) 1 (by omega)]
    field_simp; ring
  · subst h
    rw [if_neg (by omega), if_pos (by rfl), muk r (-1) 0 (by omega), neg_add_cancel, mu0,
      muk r (-1 - 1) 1 (by omega)]
    field_simp; ring
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, n = (p : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
    rw [if_neg (by omega), if_neg (by omega), muk r ((p : ℤ) + 2) (p + 1) (by omega),
      muk r ((p : ℤ) + 2 - 1) p (by omega), muk r ((p : ℤ) + 2 + 1) (p + 2) (by omega)]
    field_simp; ring
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, n = -((p : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
    rw [if_neg (by omega), if_neg (by omega), muk r (-((p : ℤ) + 2)) (p + 1) (by omega),
      muk r (-((p : ℤ) + 2) - 1) (p + 2) (by omega), muk r (-((p : ℤ) + 2) + 1) p (by omega)]
    field_simp; ring

lemma part3 (N : ℕ) : ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), plancherelMellin r n = r ^ N := by
  induction N with
  | zero => simp [mu0]
  | succ k ih =>
    rw [sum_Icc_succ, ih, muk r (-((k : ℤ) + 1)) k (by omega), muk r ((k : ℤ) + 1) k (by omega)]
    field_simp; ring

lemma Wform (k : ℕ) : (∀ j : ℕ, j ≤ k → (1 - r) * V r k j = (1 - r) / 2 * (r ^ (k - j) + r ^ (k + j))) ∧
    (∀ d : ℕ, (1 - r) * V r k ((k + 1 + d : ℕ) : ℤ) = -(1 - r) / 2 * (r ^ d - r ^ (2 * k + 1 + d))) := by
  induction k with
  | zero =>
    refine ⟨fun j hj => ?_, fun d => ?_⟩
    · have : j = 0 := by omega
      subst this
      simp only [V, Nat.cast_zero, neg_zero, Icc_self, sum_singleton, add_zero, mu0]
      field_simp; ring
    · simp only [V, Nat.cast_zero, neg_zero, Icc_self, sum_singleton, add_zero]
      rw [muk r ((0 + 1 + d : ℕ) : ℤ) d (by push_cast; omega)]
      field_simp; ring
  | succ k ih =>
    refine ⟨fun j hj => ?_, fun d => ?_⟩
    · rw [V_succ, mul_add]
      unfold U
      push_cast
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · rw [ih.1 j (by omega), muk r ((j : ℤ) + ((k : ℤ) + 1)) (j + k) (by omega),
          muk r ((j : ℤ) - ((k : ℤ) + 1)) (k - j) (by omega)]
        rw [show k + 1 - j = (k - j) + 1 by omega, show k + 1 + j = (j + k) + 1 by omega,
          show k + j = j + k by omega]
        field_simp; ring
      · have : j = k + 1 := by omega
        subst this
        push_cast
        have h1 := ih.2 0
        simp only [add_zero] at h1
        push_cast at h1
        rw [h1, muk r (((k : ℤ) + 1) + ((k : ℤ) + 1)) (2 * k + 1) (by omega)]
        rw [sub_self, mu0, Nat.sub_self, show k + 1 + (k + 1) = 2 * k + 2 by omega]
        field_simp; ring
    · rw [V_succ, mul_add]
      unfold U
      have h1 := ih.2 (d + 1)
      rw [show k + 1 + (d + 1) = k + 1 + 1 + d by omega] at h1
      rw [h1]
      push_cast
      rw [muk r ((k : ℤ) + 1 + 1 + d + ((k : ℤ) + 1)) (2 * k + 2 + d) (by omega),
        muk r ((k : ℤ) + 1 + 1 + d - ((k : ℤ) + 1)) d (by omega)]
      rw [show 2 * (k + 1) + 1 + d = 2 * k + 2 + d + 1 by omega,
        show 2 * k + 1 + (d + 1) = 2 * k + 2 + d by omega]
      field_simp; ring

omit h2 in
lemma coeff_edge (k : ℕ) (l : ℤ) (h : l = k + 1 ∨ l = -(k + 1)) : macdonaldCoeff r (k + 1) l = 1 := by
  unfold macdonaldCoeff
  rw [if_neg (by omega), if_pos (by omega)]

omit h2 in
lemma coeff_in (k : ℕ) (l : ℤ) (h : l.natAbs ≤ k) : macdonaldCoeff r (k + 1) l = 1 - r := by
  unfold macdonaldCoeff
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

omit h2 in
lemma coeff_out (n : ℕ) (l : ℤ) (h : n < l.natAbs) : macdonaldCoeff r n l = 0 := by
  unfold macdonaldCoeff
  split_ifs <;> first | rfl | omega

omit h2 in
lemma coeff_neg (n : ℕ) (l : ℤ) : macdonaldCoeff r n (-l) = macdonaldCoeff r n l := by
  unfold macdonaldCoeff
  simp only [Int.natAbs_neg, neg_eq_zero]

omit h2 in
lemma mu_neg (x : ℤ) : plancherelMellin r (-x) = plancherelMellin r x := by
  unfold plancherelMellin
  simp only [Int.natAbs_neg, neg_eq_zero]

omit h2 in
lemma T_succ (k : ℕ) (j : ℤ) : T r (k + 1) j = (1 - r) * V r k j + U r (k + 1) j := by
  unfold T V U
  rw [sum_Icc_succ, coeff_edge r k _ (Or.inr rfl), coeff_edge r k _ (Or.inl rfl), Finset.mul_sum]
  rw [sum_congr rfl (fun l hl => by
    rw [coeff_in r k l (by simp only [mem_Icc] at hl; omega)])]
  push_cast
  rw [show j + -((k : ℤ) + 1) = j - ((k : ℤ) + 1) by ring]
  ring

lemma T_val (k : ℕ) : (∀ j : ℕ, j ≤ k → T r (k + 1) j = 0) ∧
    T r (k + 1) ((k : ℤ) + 1) = (1 + r) / 2 := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [T_succ, (Wform r h2 k).1 j hj]
    unfold U
    push_cast
    rw [muk r ((j : ℤ) + ((k : ℤ) + 1)) (j + k) (by omega),
      muk r ((j : ℤ) - ((k : ℤ) + 1)) (k - j) (by omega), show k + j = j + k by omega]
    field_simp; ring
  · rw [T_succ]
    have h1 := (Wform r h2 k).2 0
    simp only [add_zero] at h1
    push_cast at h1
    rw [h1]
    unfold U
    push_cast
    rw [muk r (((k : ℤ) + 1) + ((k : ℤ) + 1)) (2 * k + 1) (by omega), sub_self, mu0]
    field_simp; ring

omit h2 in
lemma T_symm (n : ℕ) (j : ℤ) : T r n (-j) = T r n j := by
  unfold T
  apply Finset.sum_nbij' (fun l => -l) (fun l => -l)
  · intro a ha; simp only [mem_Icc] at ha ⊢; omega
  · intro a ha; simp only [mem_Icc] at ha ⊢; omega
  · intro a _; simp
  · intro a _; simp
  · intro a _
    rw [coeff_neg, show -j + a = -(j + -a) by ring, mu_neg]

lemma T_zero (n : ℕ) (j : ℤ) (h : j.natAbs < n) : T r n j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, by omega⟩
    exact (T_val r h2 k).1 m (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    rw [T_symm]
    exact (T_val r h2 k).1 m (by omega)

omit h2 in
lemma T0 (j : ℤ) : T r 0 j = (1 + r) * plancherelMellin r j := by
  simp [T, macdonaldCoeff]

omit h2 in
lemma swap (m n : ℕ) :
    plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
      ∑ j ∈ Icc (-(m : ℤ)) m, macdonaldCoeff r m j * T r n j := by
  unfold plancherelPair laurentMul
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp only [mem_Icc] at hj
  unfold T
  rw [Finset.mul_sum]
  have e1 : ∑ l ∈ Icc (-(n : ℤ)) n, macdonaldCoeff r m j * (macdonaldCoeff r n l * plancherelMellin r (j + l)) =
      ∑ k ∈ Icc (j + -(n : ℤ)) (j + n), macdonaldCoeff r m j * macdonaldCoeff r n (k - j) * plancherelMellin r k := by
    rw [← Finset.map_add_left_Icc, sum_map]
    apply sum_congr rfl
    intro l _
    simp only [addLeftEmbedding_apply, add_sub_cancel_left]
    ring
  rw [e1]
  symm
  apply sum_subset
  · intro x hx; simp only [mem_Icc] at hx ⊢; push_cast; omega
  · intro x hx hx'
    simp only [mem_Icc, not_and_or, not_le] at hx hx'
    rw [coeff_out r n (x - j) (by omega)]
    ring

omit h2 in
lemma S_symm (m n : ℕ) : ∑ j ∈ Icc (-(m : ℤ)) m, macdonaldCoeff r m j * T r n j =
    ∑ j ∈ Icc (-(n : ℤ)) n, macdonaldCoeff r n j * T r m j := by
  unfold T
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro j _
  rw [add_comm j l]
  ring

lemma S_lt (m n : ℕ) (h : m < n) : ∑ j ∈ Icc (-(m : ℤ)) m, macdonaldCoeff r m j * T r n j = 0 := by
  apply sum_eq_zero
  intro j hj
  simp only [mem_Icc] at hj
  rw [T_zero r h2 n j (by omega), mul_zero]

lemma part4 (m n : ℕ) :
    plancherelPair r m (macdonaldCoeff r m) = (if m = 0 then 1 + r else 0) ∧
      plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
        if m = n then (if m = 0 then (1 + r) ^ 2 else 1 + r) else 0 := by
  constructor
  · have : plancherelPair r m (macdonaldCoeff r m) = T r m 0 := by
      unfold plancherelPair T; simp only [zero_add]
    rw [this]
    rcases m with _ | k
    · rw [T0, mu0, if_pos rfl]; ring
    · rw [if_neg (by omega), T_zero r h2 _ _ (by simp)]
  · rw [swap]
    rcases lt_trichotomy m n with h | rfl | h
    · rw [if_neg (by omega)]; exact S_lt r h2 m n h
    · rw [if_pos rfl]
      rcases m with _ | k
      · simp [T0, mu0, macdonaldCoeff]; ring
      · rw [if_neg (by omega), sum_Icc_succ]
        rw [sum_eq_zero (fun j hj => by
          simp only [mem_Icc] at hj
          rw [T_zero r h2 _ j (by omega), mul_zero])]
        rw [coeff_edge r k _ (Or.inr rfl), coeff_edge r k _ (Or.inl rfl), T_symm,
          (T_val r h2 k).2]
        field_simp; ring
    · rw [if_neg (by omega), S_symm]; exact S_lt r h2 n m h

end

section Uniq
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

lemma mu_small (r : K) (hr : |r| < 1) :
    ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |plancherelMellin r n| < ε := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one hε hr
  refine ⟨k0 + 1, fun n hn => ?_⟩
  rw [muk r n (n.natAbs - 1) (by omega)]
  have h1 := abs_lt.mp hr
  have ha : |-(1 - r) / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  rw [abs_mul, abs_pow]
  calc |-(1 - r) / 2| * |r| ^ (n.natAbs - 1) ≤ 1 * |r| ^ k0 := by
        apply mul_le_mul ha (pow_le_pow_of_le_one (abs_nonneg r) hr.le (by omega))
          (pow_nonneg (abs_nonneg r) _) zero_le_one
    _ < ε := by rw [one_mul]; exact hk0

lemma part2 (r : K) (hr : |r| < 1) (M : ℤ → K)
    (hrec : ∀ n : ℤ, (1 + r ^ 2) * M n - r * (M (n - 1) + M (n + 1)) =
      if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0)
    (hsmall : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |M n| < ε) (n : ℤ) :
    M n = plancherelMellin r n := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  set D : ℤ → K := fun x => M x - plancherelMellin r x with hDdef
  have hD : ∀ n, (1 + r ^ 2) * D n - r * (D (n - 1) + D (n + 1)) = 0 := by
    intro n
    have a := hrec n
    have b := part1 r h2 n
    simp only [hDdef]
    linear_combination a - b
  have Dsmall : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |D n| < ε := by
    intro ε hε
    obtain ⟨N1, h1⟩ := hsmall (ε / 2) (by linarith)
    obtain ⟨N2, h2'⟩ := mu_small r hr (ε / 2) (by linarith)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have a := h1 n (le_trans (le_max_left _ _) hn)
    have b := h2' n (le_trans (le_max_right _ _) hn)
    calc |D n| ≤ |M n| + |plancherelMellin r n| := abs_sub _ _
      _ < ε := by linarith
  have hr1 : |r| ≤ 1 := hr.le
  have hE : ∀ n, D (n + 1) - r * D n = r * (D (n + 2) - r * D (n + 1)) := by
    intro n
    have := hD (n + 1)
    rw [show n + 1 - 1 = n by ring, show n + 1 + 1 = n + 2 by ring] at this
    linear_combination this
  have hEk : ∀ k : ℕ, ∀ n, D (n + 1) - r * D n = r ^ k * (D (n + k + 1) - r * D (n + k)) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [ih n, hE (n + k)]
      push_cast
      rw [show n + k + 2 = n + (k + 1) + 1 by ring, show n + k + 1 = n + (k + 1) by ring]
      ring
  have E0 : ∀ n, D (n + 1) = r * D n := by
    intro n
    by_contra hne
    have hpos : 0 < |D (n + 1) - r * D n| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := Dsmall (|D (n + 1) - r * D n| / 2) (by linarith)
    have k := hEk (N + n.natAbs) n
    have a := hN (n + ((N + n.natAbs : ℕ) : ℤ) + 1) (by omega)
    have b := hN (n + ((N + n.natAbs : ℕ) : ℤ)) (by omega)
    have c : |D (n + 1) - r * D n| ≤
        |D (n + ((N + n.natAbs : ℕ) : ℤ) + 1)| + |D (n + ((N + n.natAbs : ℕ) : ℤ))| := by
      rw [k, abs_mul, abs_pow]
      calc |r| ^ (N + n.natAbs) * |D (n + ↑(N + n.natAbs) + 1) - r * D (n + ↑(N + n.natAbs))|
          ≤ 1 * |D (n + ↑(N + n.natAbs) + 1) - r * D (n + ↑(N + n.natAbs))| := by
            apply mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg r) hr1) (abs_nonneg _)
        _ ≤ |D (n + ↑(N + n.natAbs) + 1)| + |r * D (n + ↑(N + n.natAbs))| := by
            rw [one_mul]; exact abs_sub _ _
        _ ≤ _ := by
            rw [abs_mul]
            have := mul_le_of_le_one_left (abs_nonneg (D (n + ↑(N + n.natAbs)))) hr1
            linarith
    linarith
  have hDk : ∀ k : ℕ, ∀ n, D n = r ^ k * D (n - k) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [ih n]
      have := E0 (n - k - 1)
      rw [show n - k - 1 + 1 = n - k by ring] at this
      rw [this]
      push_cast
      rw [show n - k - 1 = n - (k + 1) by ring]
      ring
  have D0 : D n = 0 := by
    by_contra hne
    have hpos : 0 < |D n| := abs_pos.mpr hne
    obtain ⟨N, hN⟩ := Dsmall (|D n|) hpos
    have a := hN (n - ((N + n.natAbs : ℕ) : ℤ)) (by omega)
    have c : |D n| ≤ |D (n - ((N + n.natAbs : ℕ) : ℤ))| := by
      rw [hDk (N + n.natAbs) n, abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg r) hr1)
    linarith
  simp only [hDdef] at D0
  linarith

end Uniq

end OMA.P_mo_194480

open OMA.P_mo_194480 in
/-- Closed-form case analysis for the difference equation and partial sums; uniqueness via the
first-order factorization `E n = r E (n+1)` and decay; orthogonality via the closed form of
`∑ c_n(l) μ(j+l)` on `|j| ≤ n` and symmetry of the double sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_194480.main := by
  refine ⟨fun r n => part1 r two_ne_zero n, fun r hr M hrec hsmall n => part2 r hr M hrec hsmall n,
    fun r N => part3 r two_ne_zero N, fun r m n => part4 r two_ne_zero m n⟩
