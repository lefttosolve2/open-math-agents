import OMAStatements.S_mo_468217
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of MathOverflow 468217 (Sequence Machine conjecture)

We prove that for every `n >= 1`, `a n = b (d (c (n + 2))) - 1`.

Outline:
1. Golden ratio `phi = (1 + sqrt 5)/2` and `psi = (sqrt 5 - 1)/2 = phi⁻¹` give the exact
   characterization `s n < n * phi < s n + 1`, the Beatty partition of `ℕ_{>= 1}` into `s`
   and `t`, and the recursive rules `w (s k) = false :: w (k - 1)` and
   `w (t k) = true :: w (k - 1)` for `k >= 2`.
2. For any binary word `u : List Bool`, `b (bin1 u)` equals the Fibonacci gap sum
   `1 + fibSum 1 u` and lies in `[F(W(u) + 2), F(W(u) + 3))` where
   `W(u) = (#false) + 2 * (#true)`.
3. A 4-case induction using `psi + psi^2 = 1` shows `s (b (bin1 u)) = 1 + fibSum 2 u`,
   yielding `b (bin1 (false :: u)) = s (b (bin1 u)) + 1` and
   `b (bin1 (true :: u)) = t (b (bin1 u)) + 1`. Consequently, `u ↦ b (bin1 u) - 1` is the
   exact two-sided inverse of `w` on nonempty words, and `a n = b (bin1 ((w n).map (!·))) - 1`.
4. Define `z u` with MSB-first bits `1 :: rev (~u) ++ [1] ++ 0^(#true in u)`. Then:
   - `d (z u) = bin1 (u.map (!·))`;
   - `z` maps nonempty words onto `{k >= 7 | isBalancedZeros k = true}`;
   - `z (u ++ [false]) = 2^(W(u) + 2) + z u` and `z (u ++ [true]) = 2^(W(u) + 2) + 2 * z u`,
     from which `b (bin1 v) < b (bin1 u) → z v < z u`.
   Hence `m ↦ z (w m)` is the strictly increasing enumeration of `{k >= 7 | isBalancedZeros k}`,
   giving `c (n + 2) = z (w n)` and therefore
   `b (d (c (n + 2))) - 1 = b (bin1 ((w n).map (!·))) - 1 = a n`.
-/

namespace OMA.S_mo_468217

/-! ### Section 1: Golden ratio, Wythoff sequences, and Beatty partition -/

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def psi : ℝ := (Real.sqrt 5 - 1) / 2

private lemma sq_sqrt5 : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma sqrt5_pos : 0 < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h1 := sq_sqrt5
  have h2 := sqrt5_pos
  nlinarith

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h1 := sq_sqrt5
  have h2 := sqrt5_pos
  nlinarith

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h := sq_sqrt5
  nlinarith

private lemma psi_sq : psi ^ 2 = 1 - psi := by
  unfold psi
  have h := sq_sqrt5
  nlinarith

private lemma phi_mul_psi : phi * psi = 1 := by
  unfold phi psi
  have h := sq_sqrt5
  nlinarith

private lemma psi_pos : 0 < psi := by
  unfold psi; linarith [sqrt5_gt_two]

private lemma psi_lt_one : psi < 1 := by
  unfold psi; linarith [sqrt5_lt_three]

private lemma one_lt_phi : 1 < phi := by
  unfold phi; linarith [sqrt5_gt_two]

private lemma sq_ne_five_mul_sq : ∀ n r : ℕ, 1 ≤ n → r * r ≠ 5 * (n * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hn heq
    have hr5 : r % 5 = 0 := by
      have hmod : (r * r) % 5 = 0 := by omega
      have hrm : (r % 5) * (r % 5) % 5 = 0 := by
        rw [← Nat.mul_mod]; exact hmod
      have hlt : r % 5 < 5 := Nat.mod_lt r (by decide)
      interval_cases (r % 5) <;> simp_all
    obtain ⟨r', hr'⟩ : ∃ r', r = 5 * r' := ⟨r / 5, by omega⟩
    have hn_eq : n * n = 5 * (r' * r') := by nlinarith
    have hn5 : n % 5 = 0 := by
      have hmod : (n * n) % 5 = 0 := by omega
      have hnm : (n % 5) * (n % 5) % 5 = 0 := by
        rw [← Nat.mul_mod]; exact hmod
      have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
      interval_cases (n % 5) <;> simp_all
    obtain ⟨n', hn'⟩ : ∃ n', n = 5 * n' := ⟨n / 5, by omega⟩
    have hlt' : n' < n := by omega
    have hpos' : 1 ≤ n' := by omega
    exact ih n' hlt' r' hpos' (by nlinarith)

private lemma mul_phi_ne_nat (n k : ℕ) (hn : 1 ≤ n) : (n : ℝ) * phi ≠ (k : ℝ) := by
  intro h
  have h1 : (n : ℝ) * Real.sqrt 5 = (2 * k : ℝ) - (n : ℝ) := by
    unfold phi at h; linarith
  have h2 : (5 : ℝ) * ((n : ℝ) * (n : ℝ)) = ((2 * k : ℝ) - (n : ℝ)) ^ 2 := by
    have hsq := sq_sqrt5
    nlinarith
  have hge : n ≤ 2 * k := by
    have hpos : (0 : ℝ) < (n : ℝ) * Real.sqrt 5 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) sqrt5_pos
    have : (n : ℝ) < (2 * k : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hnat : (2 * k - n) * (2 * k - n) = 5 * (n * n) := by
    have hsub : ((2 * k - n : ℕ) : ℝ) = (2 * k : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub hge]; push_cast; rfl
    have hreal : (((2 * k - n) * (2 * k - n) : ℕ) : ℝ) = ((5 * (n * n) : ℕ) : ℝ) := by
      push_cast; rw [hsub]; linarith
    exact_mod_cast hreal
  exact sq_ne_five_mul_sq n (2 * k - n) hn hnat

private lemma mul_psi_ne_nat (n k : ℕ) (hn : 1 ≤ n) : (n : ℝ) * psi ≠ (k : ℝ) := by
  intro h
  have h1 : (n : ℝ) * phi = ((n + k : ℕ) : ℝ) := by
    unfold phi psi at *; push_cast; linarith
  exact mul_phi_ne_nat n (n + k) hn h1

private lemma s_bounds {n : ℕ} (hn : 1 ≤ n) :
    (s n : ℝ) < (n : ℝ) * phi ∧ (n : ℝ) * phi < (s n : ℝ) + 1 := by
  set r := Nat.sqrt (5 * n * n)
  have hmul : 5 * n * n = 5 * (n * n) := Nat.mul_assoc 5 n n
  have hr_le : r * r ≤ 5 * (n * n) := by
    rw [← hmul]; exact Nat.sqrt_le (5 * n * n)
  have hr_ne : r * r ≠ 5 * (n * n) := sq_ne_five_mul_sq n r hn
  have hr_lt : r * r < 5 * (n * n) := lt_of_le_of_ne hr_le hr_ne
  have hr_gt : 5 * (n * n) < (r + 1) * (r + 1) := by
    rw [← hmul]; exact Nat.lt_succ_sqrt (5 * n * n)
  have hr_lt_r : (r : ℝ) < (n : ℝ) * Real.sqrt 5 := by
    have h1 : ((r * r : ℕ) : ℝ) < ((5 * (n * n) : ℕ) : ℝ) := by exact_mod_cast hr_lt
    push_cast at h1
    have hsq := sq_sqrt5
    have hpos : (0 : ℝ) < (n : ℝ) * Real.sqrt 5 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) sqrt5_pos
    nlinarith
  have hr_gt_r : (n : ℝ) * Real.sqrt 5 < (r : ℝ) + 1 := by
    have h1 : ((5 * (n * n) : ℕ) : ℝ) < (((r + 1) * (r + 1) : ℕ) : ℝ) := by exact_mod_cast hr_gt
    push_cast at h1
    have hsq := sq_sqrt5
    nlinarith
  have hs_def : s n = (n + r) / 2 := rfl
  have hdiv : 2 * s n = n + r ∨ 2 * s n + 1 = n + r := by omega
  unfold phi
  rcases hdiv with h | h
  · have h' : 2 * (s n : ℝ) = (n : ℝ) + (r : ℝ) := by exact_mod_cast h
    constructor <;> linarith
  · have h' : 2 * (s n : ℝ) + 1 = (n : ℝ) + (r : ℝ) := by exact_mod_cast h
    constructor <;> linarith

private lemma s_eq_of_bounds {n m : ℕ} (hn : 1 ≤ n)
    (h1 : (m : ℝ) < (n : ℝ) * phi) (h2 : (n : ℝ) * phi < (m : ℝ) + 1) : s n = m := by
  have ⟨hs1, hs2⟩ := s_bounds hn
  have hlt1 : (s n : ℝ) < (m : ℝ) + 1 := by linarith
  have hlt2 : (m : ℝ) < (s n : ℝ) + 1 := by linarith
  have hlt1' : s n < m + 1 := by exact_mod_cast hlt1
  have hlt2' : m < s n + 1 := by exact_mod_cast hlt2
  omega

private lemma t_bounds {n : ℕ} (hn : 1 ≤ n) :
    (t n : ℝ) < (n : ℝ) * phi ^ 2 ∧ (n : ℝ) * phi ^ 2 < (t n : ℝ) + 1 := by
  have ⟨h1, h2⟩ := s_bounds hn
  have ht : (t n : ℝ) = (s n : ℝ) + (n : ℝ) := by unfold t; push_cast; rfl
  rw [ht, phi_sq]
  constructor <;> nlinarith

private lemma le_s {n : ℕ} (hn : 1 ≤ n) : n ≤ s n := by
  have ⟨_, h2⟩ := s_bounds hn
  have hphi := one_lt_phi
  have : (n : ℝ) < (s n : ℝ) + 1 := by nlinarith
  have : n < s n + 1 := by exact_mod_cast this
  omega

private lemma le_t {n : ℕ} (hn : 1 ≤ n) : 2 * n ≤ t n := by
  unfold t; have := le_s hn; omega

private lemma s_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : s i < s j := by
  have ⟨hi1, _⟩ := s_bounds hi
  have ⟨_, hj2⟩ := s_bounds (by omega : 1 ≤ j)
  have hphi := one_lt_phi
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have : (s i : ℝ) < (s j : ℝ) := by nlinarith
  exact_mod_cast this

private lemma t_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : t i < t j := by
  unfold t; have := s_strictMono hi hij; omega

private lemma s_ne_t {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : s i ≠ t j := by
  intro heq
  set m := s i
  have ⟨hs1, hs2⟩ := s_bounds hi
  have ⟨ht1, ht2⟩ := t_bounds hj
  rw [← heq] at ht1 ht2
  have hpsi := psi_pos
  have hpp := phi_mul_psi
  have hps2 := psi_sq
  have h1 : (m : ℝ) * psi < (i : ℝ) ∧ (i : ℝ) < ((m : ℝ) + 1) * psi := by
    constructor <;> nlinarith
  have h2 : (m : ℝ) * psi ^ 2 < (j : ℝ) ∧ (j : ℝ) < ((m : ℝ) + 1) * psi ^ 2 := by
    have hmul : phi ^ 2 * psi ^ 2 = 1 := by
      calc phi ^ 2 * psi ^ 2 = (phi * psi) ^ 2 := by ring
      _ = 1 := by rw [hpp]; ring
    have hpsi2 : 0 < psi ^ 2 := by positivity
    constructor <;> nlinarith
  have hsum1 : (m : ℝ) < ((i + j : ℕ) : ℝ) := by push_cast; nlinarith
  have hsum2 : ((i + j : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; nlinarith
  have hnat1 : m < i + j := by exact_mod_cast hsum1
  have hnat2 : i + j < m + 1 := by exact_mod_cast hsum2
  omega

private lemma s_le_iff_lt_mul_psi {i m : ℕ} (hi : 1 ≤ i) :
    s i ≤ m ↔ (i : ℝ) < ((m + 1 : ℕ) : ℝ) * psi := by
  have ⟨h1, h2⟩ := s_bounds hi
  have hpp := phi_mul_psi
  have hpsi := psi_pos
  have hphi : 0 < phi := by linarith [one_lt_phi]
  constructor
  · intro hle
    have hle' : (s i : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hle
    have : (i : ℝ) * phi < ((m + 1 : ℕ) : ℝ) := by linarith
    nlinarith
  · intro hlt
    have : (i : ℝ) * phi < ((m + 1 : ℕ) : ℝ) := by nlinarith
    have : (s i : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
    have : s i < m + 1 := by exact_mod_cast this
    omega

private lemma t_le_iff_lt_mul_psi_sq {j m : ℕ} (hj : 1 ≤ j) :
    t j ≤ m ↔ (j : ℝ) < ((m + 1 : ℕ) : ℝ) * psi ^ 2 := by
  have ⟨h1, h2⟩ := t_bounds hj
  have hpp := phi_mul_psi
  have hmul : phi ^ 2 * psi ^ 2 = 1 := by
    calc phi ^ 2 * psi ^ 2 = (phi * psi) ^ 2 := by ring
    _ = 1 := by rw [hpp]; ring
  have hpsi2 : 0 < psi ^ 2 := by nlinarith [psi_pos]
  have hphi2 : 0 < phi ^ 2 := by nlinarith [one_lt_phi]
  constructor
  · intro hle
    have hle' : (t j : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hle
    have : (j : ℝ) * phi ^ 2 < ((m + 1 : ℕ) : ℝ) := by linarith
    nlinarith
  · intro hlt
    have : (j : ℝ) * phi ^ 2 < ((m + 1 : ℕ) : ℝ) := by nlinarith
    have : (t j : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
    have : t j < m + 1 := by exact_mod_cast this
    omega

private lemma sCount_eq_floor (m : ℕ) :
    sCount (m + 1) = ⌊((m + 1 : ℕ) : ℝ) * psi⌋₊ := by
  unfold sCount
  simp only [Nat.add_sub_cancel]
  set p := ⌊((m + 1 : ℕ) : ℝ) * psi⌋₊
  have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * psi := by
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt psi_pos)
  have hp_le : (p : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * psi := Nat.floor_le hnonneg
  have hp_lt : ((m + 1 : ℕ) : ℝ) * psi < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp_ne : ((m + 1 : ℕ) : ℝ) * psi ≠ (p : ℝ) := mul_psi_ne_nat (m + 1) p (by omega)
  have hp_strict : (p : ℝ) < ((m + 1 : ℕ) : ℝ) * psi := lt_of_le_of_ne hp_le hp_ne.symm
  have hp_le_m : p ≤ m := by
    have : (p : ℝ) < ((m + 1 : ℕ) : ℝ) := by nlinarith [psi_lt_one]
    have : p < m + 1 := by exact_mod_cast this
    omega
  have hset : (Finset.Icc 1 m).filter (fun i => s i ≤ m) = Finset.Icc 1 p := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, _⟩, hsi⟩
      refine ⟨hi1, ?_⟩
      have hlt := (s_le_iff_lt_mul_psi hi1).mp hsi
      have : (i : ℝ) < (p : ℝ) + 1 := by linarith
      have : i < p + 1 := by exact_mod_cast this
      omega
    · rintro ⟨hi1, hip⟩
      refine ⟨⟨hi1, by omega⟩, ?_⟩
      rw [s_le_iff_lt_mul_psi hi1]
      have : (i : ℝ) ≤ (p : ℝ) := by exact_mod_cast hip
      linarith
  rw [hset]
  simp

private lemma tCount_eq_floor (m : ℕ) :
    tCount (m + 1) = ⌊((m + 1 : ℕ) : ℝ) * psi ^ 2⌋₊ := by
  unfold tCount
  simp only [Nat.add_sub_cancel]
  set q := ⌊((m + 1 : ℕ) : ℝ) * psi ^ 2⌋₊
  have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * psi ^ 2 := by
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hq_le : (q : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * psi ^ 2 := Nat.floor_le hnonneg
  have hq_lt : ((m + 1 : ℕ) : ℝ) * psi ^ 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpsi2_lt : psi ^ 2 < 1 := by nlinarith [psi_pos, psi_lt_one]
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hq_ne : ((m + 1 : ℕ) : ℝ) * psi ^ 2 ≠ (q : ℝ) := by
    intro h
    have hps2 := psi_sq
    have hle : q ≤ m + 1 := by
      have : (q : ℝ) < ((m + 1 : ℕ) : ℝ) := by nlinarith
      have : q < m + 1 := by exact_mod_cast this
      omega
    have hpsi_eq : ((m + 1 : ℕ) : ℝ) * psi = ((m + 1 - q : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]; nlinarith
    exact mul_psi_ne_nat (m + 1) (m + 1 - q) (by omega) hpsi_eq
  have hq_strict : (q : ℝ) < ((m + 1 : ℕ) : ℝ) * psi ^ 2 := lt_of_le_of_ne hq_le hq_ne.symm
  have hq_le_m : q ≤ m := by
    have : (q : ℝ) < ((m + 1 : ℕ) : ℝ) := by nlinarith
    have : q < m + 1 := by exact_mod_cast this
    omega
  have hset : (Finset.Icc 1 m).filter (fun j => t j ≤ m) = Finset.Icc 1 q := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, htj⟩
      refine ⟨hj1, ?_⟩
      have hlt := (t_le_iff_lt_mul_psi_sq hj1).mp htj
      have : (j : ℝ) < (q : ℝ) + 1 := by linarith
      have : j < q + 1 := by exact_mod_cast this
      omega
    · rintro ⟨hj1, hjq⟩
      refine ⟨⟨hj1, by omega⟩, ?_⟩
      rw [t_le_iff_lt_mul_psi_sq hj1]
      have : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hjq
      linarith
  rw [hset]
  simp

private lemma sCount_add_tCount (m : ℕ) : sCount (m + 1) + tCount (m + 1) = m := by
  rw [sCount_eq_floor, tCount_eq_floor]
  set p := ⌊((m + 1 : ℕ) : ℝ) * psi⌋₊
  set q := ⌊((m + 1 : ℕ) : ℝ) * psi ^ 2⌋₊
  have hp_le : (p : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * psi :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (le_of_lt psi_pos))
  have hp_lt : ((m + 1 : ℕ) : ℝ) * psi < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp_strict : (p : ℝ) < ((m + 1 : ℕ) : ℝ) * psi :=
    lt_of_le_of_ne hp_le (mul_psi_ne_nat (m + 1) p (by omega)).symm
  have hq_le : (q : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * psi ^ 2 :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hq_lt : ((m + 1 : ℕ) : ℝ) * psi ^ 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hps2 := psi_sq
  have hsum : ((m + 1 : ℕ) : ℝ) * psi + ((m + 1 : ℕ) : ℝ) * psi ^ 2 = ((m + 1 : ℕ) : ℝ) := by
    nlinarith
  have h1 : (p : ℝ) + (q : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
  have h2 : ((m + 1 : ℕ) : ℝ) < (p : ℝ) + (q : ℝ) + 2 := by linarith
  have h1' : p + q < m + 1 := by exact_mod_cast h1
  have h2' : m + 1 < p + q + 2 := by exact_mod_cast h2
  omega

private lemma sCount_mono {m n : ℕ} (h : m ≤ n) : sCount m ≤ sCount n := by
  unfold sCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  omega

private lemma tCount_mono {m n : ℕ} (h : m ≤ n) : tCount m ≤ tCount n := by
  unfold tCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  omega

private lemma wythoff_cover {n : ℕ} (hn : 1 ≤ n) :
    (∃ k, 1 ≤ k ∧ s k = n) ∨ (∃ k, 1 ≤ k ∧ t k = n) := by
  have hsum1 := sCount_add_tCount n
  have hsum0 : sCount n + tCount n = n - 1 := by
    cases n with
    | zero => omega
    | succ m => simpa using sCount_add_tCount m
  have hs_le := sCount_mono (show n ≤ n + 1 by omega)
  have ht_le := tCount_mono (show n ≤ n + 1 by omega)
  have hlt : sCount n < sCount (n + 1) ∨ tCount n < tCount (n + 1) := by omega
  rcases hlt with h | h
  · left
    have hnot : ¬ ((Finset.Icc 1 n).filter (fun i => s i ≤ n) ⊆
        (Finset.Icc 1 (n - 1)).filter (fun i => s i ≤ n - 1)) := by
      intro hsub
      have := Finset.card_le_card hsub
      unfold sCount at h
      simp only [Nat.add_sub_cancel] at h
      omega
    rw [Finset.not_subset] at hnot
    obtain ⟨k, hk1, hk2⟩ := hnot
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
    have hsk : s k = n := by
      by_contra hne
      have hlt_n : s k ≤ n - 1 := by omega
      have hk_le : k ≤ n - 1 := le_trans (le_s hk1.1.1) hlt_n
      exact hk2 ⟨⟨hk1.1.1, hk_le⟩, hlt_n⟩
    exact ⟨k, hk1.1.1, hsk⟩
  · right
    have hnot : ¬ ((Finset.Icc 1 n).filter (fun i => t i ≤ n) ⊆
        (Finset.Icc 1 (n - 1)).filter (fun i => t i ≤ n - 1)) := by
      intro hsub
      have := Finset.card_le_card hsub
      unfold tCount at h
      simp only [Nat.add_sub_cancel] at h
      omega
    rw [Finset.not_subset] at hnot
    obtain ⟨k, hk1, hk2⟩ := hnot
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
    have htk : t k = n := by
      by_contra hne
      have hlt_n : t k ≤ n - 1 := by omega
      have hk_le : k ≤ n - 1 := by have := le_t hk1.1.1; omega
      exact hk2 ⟨⟨hk1.1.1, hk_le⟩, hlt_n⟩
    exact ⟨k, hk1.1.1, htk⟩

private lemma sCount_s {k : ℕ} (hk : 1 ≤ k) : sCount (s k) = k - 1 := by
  unfold sCount
  have hset : (Finset.Icc 1 (s k - 1)).filter (fun i => s i ≤ s k - 1) = Finset.Icc 1 (k - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, _⟩, hsi⟩
      refine ⟨hi1, ?_⟩
      by_contra hgt
      have hki : k ≤ i := by omega
      have hsk_le : s k ≤ s i := by
        rcases eq_or_lt_of_le hki with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (s_strictMono hk hlt)
      have : 1 ≤ s k := le_trans hk (le_s hk)
      omega
    · rintro ⟨hi1, hik⟩
      have hlt : i < k := by omega
      have hsi : s i < s k := s_strictMono hi1 hlt
      have hle_i : i ≤ s i := le_s hi1
      exact ⟨⟨hi1, by omega⟩, by omega⟩
  rw [hset]
  simp

private lemma tCount_t {k : ℕ} (hk : 1 ≤ k) : tCount (t k) = k - 1 := by
  unfold tCount
  have hset : (Finset.Icc 1 (t k - 1)).filter (fun i => t i ≤ t k - 1) = Finset.Icc 1 (k - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, _⟩, hti⟩
      refine ⟨hi1, ?_⟩
      by_contra hgt
      have hki : k ≤ i := by omega
      have htk_le : t k ≤ t i := by
        rcases eq_or_lt_of_le hki with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (t_strictMono hk hlt)
      have : 2 ≤ t k := by have := le_t hk; omega
      omega
    · rintro ⟨hi1, hik⟩
      have hlt : i < k := by omega
      have hti : t i < t k := t_strictMono hi1 hlt
      have hle_i : 2 * i ≤ t i := le_t hi1
      exact ⟨⟨hi1, by omega⟩, by omega⟩
  rw [hset]
  simp

private lemma s_one : s 1 = 1 :=
  s_eq_of_bounds (by omega) (by unfold phi; linarith [sqrt5_gt_two]) (by unfold phi; linarith [sqrt5_lt_three])

private lemma s_two : s 2 = 3 :=
  s_eq_of_bounds (by omega) (by unfold phi; linarith [sqrt5_gt_two]) (by unfold phi; linarith [sqrt5_lt_three])

private lemma t_one : t 1 = 2 := by unfold t; rw [s_one]
private lemma t_two : t 2 = 5 := by unfold t; rw [s_two]

private lemma w_one : w 1 = [false] := by rw [w]; simp
private lemma w_two : w 2 = [true] := by rw [w]; simp

private lemma w_s {k : ℕ} (hk : 2 ≤ k) : w (s k) = false :: w (k - 1) := by
  have hge3 : 3 ≤ s k := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [s_two]
    · have := s_strictMono (by omega : 1 ≤ 2) hlt; rw [s_two] at this; omega
  rw [w]
  have h0 : s k ≠ 0 := by omega
  have h1 : s k ≠ 1 := by omega
  have h2 : s k ≠ 2 := by omega
  have hex : ∃ i ≤ s k, 1 ≤ i ∧ s i = s k := ⟨k, le_s (by omega), by omega, rfl⟩
  simp only [h0, h1, h2, hex, ↓reduceIte, sCount_s (by omega : 1 ≤ k)]

private lemma w_t {k : ℕ} (hk : 2 ≤ k) : w (t k) = true :: w (k - 1) := by
  have hge5 : 5 ≤ t k := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [t_two]
    · have := t_strictMono (by omega : 1 ≤ 2) hlt; rw [t_two] at this; omega
  rw [w]
  have h0 : t k ≠ 0 := by omega
  have h1 : t k ≠ 1 := by omega
  have h2 : t k ≠ 2 := by omega
  have hnex : ¬ ∃ i ≤ t k, 1 ≤ i ∧ s i = t k := by
    rintro ⟨i, _, hi1, hsi⟩
    exact s_ne_t hi1 (by omega) hsi
  simp only [h0, h1, h2, hnex, ↓reduceIte, tCount_t (by omega : 1 ≤ k)]

/-! ### Section 2: Binary words, Fibonacci gap expansion, `b`, and `w` inverse -/

private def toBit (bit : Bool) : ℕ := if bit then 1 else 0

private def binVal (u : List Bool) : ℕ :=
  u.foldl (fun acc bit => 2 * acc + toBit bit) 0

private def bin1 (u : List Bool) : ℕ :=
  binVal (true :: u)

private lemma binVal_nil : binVal [] = 0 := rfl

private lemma binVal_append_singleton (u : List Bool) (bit : Bool) :
    binVal (u ++ [bit]) = 2 * binVal u + toBit bit := by
  simp [binVal, List.foldl_append]

private lemma binVal_cons (bit : Bool) (u : List Bool) :
    binVal (bit :: u) = toBit bit * 2 ^ u.length + binVal u := by
  induction u using List.reverseRecOn with
  | nil => simp [binVal, toBit]
  | append_singleton u c ih =>
    have h1 : bit :: (u ++ [c]) = (bit :: u) ++ [c] := rfl
    rw [h1, binVal_append_singleton, ih, binVal_append_singleton, List.length_append,
        List.length_singleton, pow_succ]
    ring

private lemma binVal_lt_pow (u : List Bool) : binVal u < 2 ^ u.length := by
  induction u using List.reverseRecOn with
  | nil => simp [binVal]
  | append_singleton u c ih =>
    rw [binVal_append_singleton, List.length_append, List.length_singleton, pow_succ]
    cases c <;> simp [toBit] <;> omega

private lemma bin1_nil : bin1 [] = 1 := rfl

private lemma bin1_pos (u : List Bool) : 1 ≤ bin1 u := by
  unfold bin1; rw [binVal_cons]; simp [toBit]
  have : 1 ≤ 2 ^ u.length := Nat.one_le_pow u.length 2 (by decide)
  omega

private lemma bin1_append_singleton (u : List Bool) (bit : Bool) :
    bin1 (u ++ [bit]) = 2 * bin1 u + toBit bit := by
  unfold bin1
  have h : true :: (u ++ [bit]) = (true :: u) ++ [bit] := rfl
  rw [h, binVal_append_singleton]

private lemma binVal_eq_ofDigits (u : List Bool) :
    binVal u = Nat.ofDigits 2 (u.reverse.map toBit) := by
  induction u using List.reverseRecOn with
  | nil => simp [binVal]
  | append_singleton u c ih =>
    rw [binVal_append_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, Nat.ofDigits_cons, ih]
    ring

private lemma digits_binVal_cons_true (u : List Bool) :
    Nat.digits 2 (binVal (true :: u)) = ((true :: u).reverse.map toBit) := by
  rw [binVal_eq_ofDigits]
  apply Nat.digits_ofDigits 2 (by decide)
  · intro d hd
    simp only [List.mem_map] at hd
    obtain ⟨bit, _, rfl⟩ := hd
    cases bit <;> decide
  · intro hne
    have hlast : ((true :: u).reverse.map toBit).getLast hne = 1 := by
      simp [List.reverse_cons, toBit]
    omega

private def weight : List Bool → ℕ
  | [] => 0
  | false :: u => 1 + weight u
  | true :: u => 2 + weight u

private lemma weight_append (u v : List Bool) : weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons bit u ih => cases bit <;> simp [weight, ih] <;> omega

private lemma weight_eq_length_add_count (u : List Bool) :
    weight u = u.length + u.count true := by
  induction u with
  | nil => simp [weight]
  | cons bit u ih => cases bit <;> simp [weight, ih] <;> omega

private lemma weight_pos_of_ne_nil {u : List Bool} (hu : u ≠ []) : 1 ≤ weight u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons bit _ =>
    cases bit
    · simp [weight]
    · simp [weight]; omega

private def fibSum (idx : ℕ) : List Bool → ℕ
  | [] => 0
  | false :: u => Nat.fib (idx + 1) + fibSum (idx + 1) u
  | true :: u => Nat.fib (idx + 2) + fibSum (idx + 2) u

private lemma fibSum_append (idx : ℕ) (u v : List Bool) :
    fibSum idx (u ++ v) = fibSum idx u + fibSum (idx + weight u) v := by
  induction u generalizing idx with
  | nil => simp [fibSum, weight]
  | cons bit u ih =>
    cases bit <;> simp [fibSum, weight, ih, Nat.add_assoc]

private lemma fibSum_add_two (idx : ℕ) (u : List Bool) :
    fibSum (idx + 2) u = fibSum idx u + fibSum (idx + 1) u := by
  induction u generalizing idx with
  | nil => simp [fibSum]
  | cons bit u ih =>
    cases bit
    · simp only [fibSum]
      have h1 : Nat.fib (idx + 2 + 1) = Nat.fib (idx + 1) + Nat.fib (idx + 1 + 1) := by
        rw [show idx + 2 + 1 = (idx + 1) + 2 by omega, show idx + 1 + 1 = (idx + 1) + 1 by omega]
        exact Nat.fib_add_two
      have h2 : fibSum (idx + 2 + 1) u = fibSum (idx + 1) u + fibSum (idx + 1 + 1) u := by
        rw [show idx + 2 + 1 = (idx + 1) + 2 by omega]
        exact ih (idx + 1)
      omega
    · simp only [fibSum]
      have h1 : Nat.fib (idx + 2 + 2) = Nat.fib (idx + 2) + Nat.fib (idx + 1 + 2) := by
        rw [show idx + 1 + 2 = (idx + 2) + 1 by omega]
        exact Nat.fib_add_two
      have h2 : fibSum (idx + 2 + 2) u = fibSum (idx + 2) u + fibSum (idx + 1 + 2) u := by
        rw [show idx + 1 + 2 = (idx + 2) + 1 by omega]
        exact ih (idx + 2)
      omega

private lemma finv_eq_of_bounds {m k : ℕ} (h1 : Nat.fib k ≤ m) (h2 : m < Nat.fib (k + 1)) :
    finv m = k := by
  unfold finv
  apply le_antisymm
  · exact Nat.sInf_le h2
  · apply le_csInf (⟨k, h2⟩ : Set.Nonempty _)
    intro r hr
    change m < Nat.fib (r + 1) at hr
    by_contra hlt
    have hrk : r + 1 ≤ k := by omega
    have hfib : Nat.fib (r + 1) ≤ Nat.fib k := Nat.fib_mono hrk
    omega

private lemma b_bin1_spec (u : List Bool) :
    b (bin1 u) = 1 + fibSum 1 u ∧
      Nat.fib (weight u + 2) ≤ b (bin1 u) ∧
      b (bin1 u) < Nat.fib (weight u + 3) := by
  induction u using List.reverseRecOn with
  | nil =>
    have hb1 : b 1 = 1 := by rw [b]; simp
    simp [bin1_nil, hb1, fibSum, weight, Nat.fib_two]
    decide
  | append_singleton u bit ih =>
    obtain ⟨heq, hlo, hhi⟩ := ih
    have hpos : 1 ≤ bin1 u := bin1_pos u
    have hfinv : finv (b (bin1 u)) = weight u + 2 := finv_eq_of_bounds hlo hhi
    cases bit
    · have hval : bin1 (u ++ [false]) = 2 * bin1 u := by
        rw [bin1_append_singleton]; simp [toBit]
      have hgt1 : ¬ (2 * bin1 u ≤ 1) := by omega
      have hmod : (2 * bin1 u) % 2 = 0 := by omega
      have hdiv : (2 * bin1 u) / 2 = bin1 u := by omega
      have hb : b (bin1 (u ++ [false])) = b (bin1 u) + Nat.fib (weight u + 2) := by
        rw [hval, b]
        simp only [hgt1, ↓reduceIte, hdiv, hmod, hfinv]
      have hW : weight (u ++ [false]) = weight u + 1 := by
        rw [weight_append]; simp [weight]
      have hfs : fibSum 1 (u ++ [false]) = fibSum 1 u + Nat.fib (weight u + 2) := by
        rw [fibSum_append]; simp [fibSum]; ring_nf
      refine ⟨by omega, ?_, ?_⟩
      · rw [hb, hW, show weight u + 1 + 2 = weight u + 3 by omega]
        have hf : Nat.fib (weight u + 3) = Nat.fib (weight u + 1) + Nat.fib (weight u + 2) := by
          rw [show weight u + 3 = (weight u + 1) + 2 by omega]; exact Nat.fib_add_two
        have hmono : Nat.fib (weight u + 1) ≤ Nat.fib (weight u + 2) := Nat.fib_le_fib_succ
        omega
      · rw [hb, hW, show weight u + 1 + 3 = weight u + 4 by omega]
        have hf : Nat.fib (weight u + 4) = Nat.fib (weight u + 2) + Nat.fib (weight u + 3) := by
          rw [show weight u + 4 = (weight u + 2) + 2 by omega]; exact Nat.fib_add_two
        omega
    · have hval : bin1 (u ++ [true]) = 2 * bin1 u + 1 := by
        rw [bin1_append_singleton]; simp [toBit]
      have hgt1 : ¬ (2 * bin1 u + 1 ≤ 1) := by omega
      have hmod : (2 * bin1 u + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * bin1 u + 1) / 2 = bin1 u := by omega
      have hb : b (bin1 (u ++ [true])) = b (bin1 u) + Nat.fib (weight u + 3) := by
        rw [hval, b]
        simp only [hgt1, ↓reduceIte, hdiv, hmod, hfinv]
      have hW : weight (u ++ [true]) = weight u + 2 := by
        rw [weight_append]; simp [weight]
      have hfs : fibSum 1 (u ++ [true]) = fibSum 1 u + Nat.fib (weight u + 3) := by
        rw [fibSum_append]; simp [fibSum]; ring_nf
      refine ⟨by omega, ?_, ?_⟩
      · rw [hb, hW, show weight u + 2 + 2 = weight u + 4 by omega]
        have hf : Nat.fib (weight u + 4) = Nat.fib (weight u + 2) + Nat.fib (weight u + 3) := by
          rw [show weight u + 4 = (weight u + 2) + 2 by omega]; exact Nat.fib_add_two
        omega
      · rw [hb, hW, show weight u + 2 + 3 = weight u + 5 by omega]
        have hf : Nat.fib (weight u + 5) = Nat.fib (weight u + 3) + Nat.fib (weight u + 4) := by
          rw [show weight u + 5 = (weight u + 3) + 2 by omega]; exact Nat.fib_add_two
        have hlt : Nat.fib (weight u + 3) < Nat.fib (weight u + 4) :=
          Nat.fib_lt_fib_succ (by omega)
        omega

private lemma fib_mul_phi_sub (j : ℕ) :
    (Nat.fib j : ℝ) * phi - (Nat.fib (j + 1) : ℝ) = (-1 : ℝ) ^ (j + 1) * psi ^ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [Nat.fib_zero, Nat.fib_one]
    | 1 =>
      rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.fib_one, Nat.fib_two]
      unfold phi psi; norm_num; ring
    | n + 2 =>
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      have hf1 : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := n)
      have hf2 : (Nat.fib (n + 2 + 1) : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib (n + 2) : ℝ) := by
        rw [show n + 2 + 1 = (n + 1) + 2 by omega]
        exact_mod_cast Nat.fib_add_two (n := n + 1)
      have hps2 := psi_sq
      calc (Nat.fib (n + 2) : ℝ) * phi - (Nat.fib (n + 2 + 1) : ℝ)
          = ((Nat.fib n : ℝ) * phi - (Nat.fib (n + 1) : ℝ)) +
            ((Nat.fib (n + 1) : ℝ) * phi - (Nat.fib (n + 1 + 1) : ℝ)) := by
              rw [show n + 1 + 1 = n + 2 by omega, hf2, hf1]; ring
        _ = (-1 : ℝ) ^ (n + 1) * psi ^ n + (-1 : ℝ) ^ (n + 2) * psi ^ (n + 1) := by
              rw [h1, h2]
        _ = (-1 : ℝ) ^ (n + 1) * psi ^ n * (1 - psi) := by ring
        _ = (-1 : ℝ) ^ (n + 1) * psi ^ n * psi ^ 2 := by rw [hps2]
        _ = (-1 : ℝ) ^ (n + 2 + 1) * psi ^ (n + 2) := by ring

private lemma fibSum_err_bounds (u : List Bool) :
    ∀ idx : ℕ,
      -(if idx % 2 = 1 then psi ^ idx else psi ^ (idx + 1)) <
        (fibSum idx u : ℝ) * phi - (fibSum (idx + 1) u : ℝ) ∧
      (fibSum idx u : ℝ) * phi - (fibSum (idx + 1) u : ℝ) <
        (if idx % 2 = 0 then psi ^ idx else psi ^ (idx + 1)) := by
  induction u with
  | nil =>
    intro idx
    simp only [fibSum, Nat.cast_zero, zero_mul, sub_self]
    have hp : 0 < psi := psi_pos
    split_ifs <;> constructor <;> linarith [pow_pos hp idx, pow_pos hp (idx + 1)]
  | cons bit v ih =>
    intro idx
    have hp : 0 < psi := psi_pos
    have hps2 := psi_sq
    have hsum_pow : ∀ k : ℕ, psi ^ (k + 1) + psi ^ (k + 2) = psi ^ k := by
      intro k
      calc psi ^ (k + 1) + psi ^ (k + 2) = psi ^ k * (psi + psi ^ 2) := by ring
        _ = psi ^ k * 1 := by rw [hps2]; ring
        _ = psi ^ k := by ring
    cases bit
    · simp only [fibSum, Nat.cast_add]
      have hterm := fib_mul_phi_sub (idx + 1)
      have ⟨hlo, hhi⟩ := ih (idx + 1)
      have heq : ((Nat.fib (idx + 1) : ℝ) + (fibSum (idx + 1) v : ℝ)) * phi -
          ((Nat.fib (idx + 1 + 1) : ℝ) + (fibSum (idx + 1 + 1) v : ℝ)) =
          ((Nat.fib (idx + 1) : ℝ) * phi - (Nat.fib (idx + 1 + 1) : ℝ)) +
          ((fibSum (idx + 1) v : ℝ) * phi - (fibSum (idx + 1 + 1) v : ℝ)) := by ring
      rw [heq, hterm]
      rcases Nat.even_or_odd idx with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hmod0 : (m + m) % 2 = 0 := by omega
        have hmod2 : (m + m + 1) % 2 = 1 := by omega
        have hsign : (-1 : ℝ) ^ (m + m + 1 + 1) = 1 := by
          have : m + m + 1 + 1 = 2 * (m + 1) := by omega
          rw [this, pow_mul]; norm_num
        simp only [hmod0, hmod2, hsign, one_mul] at hlo hhi ⊢
        norm_num at hlo hhi ⊢
        have hpos : 0 < psi ^ (m + m + 1) := by positivity
        have hsp : psi ^ (m + m + 1) + psi ^ (m + m + 1 + 1) = psi ^ (m + m) := by
          rw [show m + m + 1 + 1 = m + m + 2 by omega]; exact hsum_pow (m + m)
        constructor <;> linarith
      · have hmod0 : (2 * m + 1) % 2 = 1 := by omega
        have hmod2 : (2 * m + 1 + 1) % 2 = 0 := by omega
        have hsign : (-1 : ℝ) ^ (2 * m + 1 + 1 + 1) = -1 := by
          have : 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]; norm_num
        simp only [hmod0, hmod2, hsign, neg_one_mul] at hlo hhi ⊢
        norm_num at hlo hhi ⊢
        have hpos : 0 < psi ^ (2 * m + 1 + 1) := by positivity
        have hsp : psi ^ (2 * m + 1 + 1) + psi ^ (2 * m + 1 + 1 + 1) = psi ^ (2 * m + 1) := by
          rw [show 2 * m + 1 + 1 + 1 = (2 * m + 1) + 2 by omega]; exact hsum_pow (2 * m + 1)
        constructor <;> linarith
    · simp only [fibSum, Nat.cast_add]
      have hterm := fib_mul_phi_sub (idx + 2)
      have ⟨hlo, hhi⟩ := ih (idx + 2)
      have heq : ((Nat.fib (idx + 2) : ℝ) + (fibSum (idx + 2) v : ℝ)) * phi -
          ((Nat.fib (idx + 1 + 2) : ℝ) + (fibSum (idx + 1 + 2) v : ℝ)) =
          ((Nat.fib (idx + 2) : ℝ) * phi - (Nat.fib (idx + 2 + 1) : ℝ)) +
          ((fibSum (idx + 2) v : ℝ) * phi - (fibSum (idx + 2 + 1) v : ℝ)) := by
        rw [show idx + 1 + 2 = idx + 2 + 1 by omega]; ring
      rw [heq, hterm]
      rcases Nat.even_or_odd idx with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hmod0 : (m + m) % 2 = 0 := by omega
        have hmod2 : (m + m + 2) % 2 = 0 := by omega
        have hsign : (-1 : ℝ) ^ (m + m + 2 + 1) = -1 := by
          have : m + m + 2 + 1 = 2 * (m + 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]; norm_num
        simp only [hmod0, hmod2, hsign, neg_one_mul] at hlo hhi ⊢
        norm_num at hlo hhi ⊢
        have hpos : 0 < psi ^ (m + m) := by positivity
        have hsp : psi ^ (m + m + 2) + psi ^ (m + m + 2 + 1) = psi ^ (m + m + 1) := by
          rw [show m + m + 2 = (m + m + 1) + 1 by omega,
              show m + m + 1 + 1 + 1 = (m + m + 1) + 2 by omega]
          exact hsum_pow (m + m + 1)
        constructor <;> linarith
      · have hmod0 : (2 * m + 1) % 2 = 1 := by omega
        have hmod2 : (2 * m + 1 + 2) % 2 = 1 := by omega
        have hsign : (-1 : ℝ) ^ (2 * m + 1 + 2 + 1) = 1 := by
          have : 2 * m + 1 + 2 + 1 = 2 * (m + 2) := by omega
          rw [this, pow_mul]; norm_num
        simp only [hmod0, hmod2, hsign, one_mul] at hlo hhi ⊢
        norm_num at hlo hhi ⊢
        have hpos : 0 < psi ^ (2 * m + 1) := by positivity
        have hsp : psi ^ (2 * m + 1 + 2) + psi ^ (2 * m + 1 + 2 + 1) = psi ^ (2 * m + 1 + 1) := by
          rw [show 2 * m + 1 + 2 = (2 * m + 1 + 1) + 1 by omega,
              show 2 * m + 1 + 1 + 1 + 1 = (2 * m + 1 + 1) + 2 by omega]
          exact hsum_pow (2 * m + 1 + 1)
        constructor <;> linarith

private lemma s_b_bin1 (u : List Bool) : s (b (bin1 u)) = 1 + fibSum 2 u := by
  have hb := (b_bin1_spec u).1
  rw [hb]
  apply s_eq_of_bounds (by omega)
  · have ⟨hlo, _⟩ := fibSum_err_bounds u 1
    norm_num at hlo
    have h1 : (1 : ℝ) * phi - 1 = psi := by unfold phi psi; ring
    push_cast
    linarith
  · have ⟨_, hhi⟩ := fibSum_err_bounds u 1
    norm_num at hhi
    have h1 : (1 : ℝ) * phi - 1 = psi := by unfold phi psi; ring
    have hps2 := psi_sq
    push_cast
    linarith

private lemma b_bin1_cons_false (u : List Bool) :
    b (bin1 (false :: u)) = s (b (bin1 u)) + 1 := by
  rw [(b_bin1_spec (false :: u)).1, s_b_bin1 u]
  simp only [fibSum, show (1 : ℕ) + 1 = 2 by rfl, Nat.fib_two]
  omega

private lemma b_bin1_cons_true (u : List Bool) :
    b (bin1 (true :: u)) = t (b (bin1 u)) + 1 := by
  rw [(b_bin1_spec (true :: u)).1, t, s_b_bin1 u, (b_bin1_spec u).1]
  simp only [fibSum, show (1 : ℕ) + 2 = 3 by rfl]
  have hf3 : Nat.fib 3 = 2 := by decide
  have hsum := fibSum_add_two 1 u
  rw [show (1 : ℕ) + 2 = 3 by rfl, show (1 : ℕ) + 1 = 2 by rfl] at hsum
  omega

private lemma two_le_b_bin1 {u : List Bool} (hu : u ≠ []) : 2 ≤ b (bin1 u) := by
  have hlo := (b_bin1_spec u).2.1
  have hW : 1 ≤ weight u := weight_pos_of_ne_nil hu
  have hf : 2 ≤ Nat.fib (weight u + 2) := by
    have h3 : 3 ≤ weight u + 2 := by omega
    calc 2 = Nat.fib 3 := by decide
      _ ≤ Nat.fib (weight u + 2) := Nat.fib_mono h3
  omega

private lemma w_b_bin1_sub_one {u : List Bool} (hu : u ≠ []) :
    w (b (bin1 u) - 1) = u := by
  induction u with
  | nil => exact absurd rfl hu
  | cons bit v ih =>
    cases v with
    | nil =>
      cases bit
      · rw [b_bin1_cons_false, bin1_nil]
        have : b 1 = 1 := by rw [b]; simp
        rw [this, s_one]; simpa using w_one
      · rw [b_bin1_cons_true, bin1_nil]
        have : b 1 = 1 := by rw [b]; simp
        rw [this, t_one]; simpa using w_two
    | cons c cs =>
      have hv : c :: cs ≠ [] := List.cons_ne_nil c cs
      have hge2 : 2 ≤ b (bin1 (c :: cs)) := two_le_b_bin1 hv
      cases bit
      · rw [b_bin1_cons_false, Nat.add_sub_cancel, w_s hge2, ih hv]
      · rw [b_bin1_cons_true, Nat.add_sub_cancel, w_t hge2, ih hv]

private lemma w_ne_nil_and_inv : ∀ n : ℕ, 1 ≤ n → w n ≠ [] ∧ b (bin1 (w n)) - 1 = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      rw [w_one]
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      rw [b_bin1_cons_false, bin1_nil]
      have : b 1 = 1 := by rw [b]; simp
      rw [this, s_one]
    | 2 =>
      rw [w_two]
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      rw [b_bin1_cons_true, bin1_nil]
      have : b 1 = 1 := by rw [b]; simp
      rw [this, t_one]
    | m + 3 =>
      rcases wythoff_cover (by omega : 1 ≤ m + 3) with ⟨k, hk1, hsk⟩ | ⟨k, hk1, htk⟩
      · have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk_eq : k = 1 := by omega
          rw [hk_eq, s_one] at hsk; omega
        have hlt : k - 1 < m + 3 := by
          have := le_s hk1; omega
        have ⟨hne, hinv⟩ := ih (k - 1) hlt (by omega)
        have hge2 : 2 ≤ b (bin1 (w (k - 1))) := two_le_b_bin1 hne
        have hbk : b (bin1 (w (k - 1))) = k := by omega
        rw [← hsk, w_s hk2]
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        rw [b_bin1_cons_false, hbk, Nat.add_sub_cancel]
      · have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk_eq : k = 1 := by omega
          rw [hk_eq, t_one] at htk; omega
        have hlt : k - 1 < m + 3 := by
          have := le_t hk1; omega
        have ⟨hne, hinv⟩ := ih (k - 1) hlt (by omega)
        have hge2 : 2 ≤ b (bin1 (w (k - 1))) := two_le_b_bin1 hne
        have hbk : b (bin1 (w (k - 1))) = k := by omega
        rw [← htk, w_t hk2]
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        rw [b_bin1_cons_true, hbk, Nat.add_sub_cancel]

private lemma a_eq_b_bin1_comp {n : ℕ} (hn : 1 ≤ n) :
    a n = b (bin1 ((w n).map (!·))) - 1 := by
  have hne : w n ≠ [] := (w_ne_nil_and_inv n hn).1
  have hne' : (w n).map (!·) ≠ [] := by simpa using hne
  set m₀ := b (bin1 ((w n).map (!·))) - 1
  have hm₀_pos : 1 ≤ m₀ := by
    have := two_le_b_bin1 hne'; omega
  have hm₀_w : w m₀ = (w n).map (!·) := w_b_bin1_sub_one hne'
  unfold a
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm₀_pos, hm₀_w⟩
  · refine le_csInf ⟨m₀, hm₀_pos, hm₀_w⟩ ?_
    rintro m ⟨hm1, hwm⟩
    have hinv := (w_ne_nil_and_inv m hm1).2
    rw [hwm] at hinv
    omega

/-! ### Section 3: The `z` bijection, `d (z u)`, and `c (n + 2) = z (w n)` -/

private def zTail (u : List Bool) : List Bool :=
  u.reverse.map (!·) ++ [true] ++ List.replicate (u.count true) false

private def zBits (u : List Bool) : List Bool :=
  true :: zTail u

private def z (u : List Bool) : ℕ :=
  binVal (zBits u)

private lemma zTail_length (u : List Bool) : (zTail u).length = weight u + 1 := by
  simp only [zTail, List.length_append, List.length_map, List.length_reverse,
    List.length_singleton, List.length_replicate, weight_eq_length_add_count]
  omega

private lemma z_bounds (u : List Bool) :
    2 ^ (weight u + 1) ≤ z u ∧ z u < 2 ^ (weight u + 2) := by
  unfold z zBits
  rw [binVal_cons, zTail_length]
  simp only [toBit, ↓reduceIte, one_mul]
  have hlt : binVal (zTail u) < 2 ^ (weight u + 1) := by
    simpa [zTail_length] using binVal_lt_pow (zTail u)
  constructor
  · omega
  · rw [show weight u + 2 = (weight u + 1) + 1 by omega, pow_succ]
    omega

private lemma z_append_false (u : List Bool) :
    z (u ++ [false]) = 2 ^ (weight u + 2) + z u := by
  have hbits : zBits (u ++ [false]) = true :: zBits u := by
    simp [zBits, zTail, List.count_append]
  unfold z
  rw [hbits, binVal_cons]
  simp only [zBits, List.length_cons, zTail_length, toBit, ↓reduceIte, one_mul]

private lemma z_append_true (u : List Bool) :
    z (u ++ [true]) = 2 ^ (weight u + 2) + 2 * z u := by
  have htail : zTail (u ++ [true]) = false :: (zTail u ++ [false]) := by
    simp [zTail, List.count_append, List.replicate_succ', List.append_assoc]
  unfold z zBits
  rw [htail, binVal_cons, binVal_cons, binVal_cons, binVal_append_singleton,
      List.length_cons, List.length_append, List.length_singleton, zTail_length]
  simp only [toBit, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, zero_add, add_zero]
  rw [show weight u + 1 + 1 + 1 = (weight u + 2) + 1 by omega,
      show weight u + 2 = (weight u + 1) + 1 by omega, pow_succ, pow_succ]
  ring

private lemma digits_z (u : List Bool) :
    Nat.digits 2 (z u) =
      List.replicate (u.count true) 0 ++ [1] ++ (u.map (!·)).map toBit ++ [1] := by
  unfold z zBits
  rw [digits_binVal_cons_true]
  simp only [zTail, List.reverse_cons, List.reverse_append,
    List.reverse_replicate, List.map_append, List.map_singleton, List.map_replicate,
    List.map_reverse, List.reverse_reverse, toBit, ↓reduceIte, List.append_assoc]
  rfl

private lemma d_z (u : List Bool) : d (z u) = bin1 (u.map (!·)) := by
  unfold d
  rw [digits_z]
  have hrev :
      (List.replicate (u.count true) 0 ++ [1] ++ (u.map (!·)).map toBit ++ [1]).reverse =
      1 :: ((u.map (!·)).reverse.map toBit ++ [1]) ++ List.replicate (u.count true) 0 := by
    simp [List.reverse_append, List.map_reverse, List.append_assoc]
  rw [hrev, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_cons]
  have hbin : Nat.ofDigits 2 ((u.map (!·)).reverse.map toBit ++ [1]) = bin1 (u.map (!·)) := by
    unfold bin1
    rw [binVal_eq_ofDigits, List.reverse_cons, List.map_append, List.map_singleton]
    rfl
  rw [hbin]
  omega

private lemma count_zero_map_toBit (l : List Bool) :
    (l.map toBit).count 0 = l.count false := by
  induction l with
  | nil => simp
  | cons bit l ih =>
    cases bit <;> simp [toBit, ih]

private lemma count_false_map_not (u : List Bool) :
    (u.map (!·)).count false = u.count true := by
  induction u with
  | nil => simp
  | cons bit u ih =>
    cases bit <;> simp [ih]

private lemma takeWhile_replicate_zero_cons_one (r : ℕ) (rest : List ℕ) :
    (List.replicate r 0 ++ 1 :: rest).takeWhile (· == 0) = List.replicate r 0 := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, ih]

private lemma dropWhile_replicate_zero_cons_one (r : ℕ) (rest : List ℕ) :
    (List.replicate r 0 ++ 1 :: rest).dropWhile (· == 0) = 1 :: rest := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, ih]

private lemma isBalancedZeros_z (u : List Bool) : isBalancedZeros (z u) = true := by
  have hzpos : 1 ≤ z u := by
    have := (z_bounds u).1
    have : 1 ≤ 2 ^ (weight u + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  unfold isBalancedZeros
  rw [digits_z]
  have hcat :
      List.replicate (u.count true) 0 ++ [1] ++ (u.map (!·)).map toBit ++ [1] =
      List.replicate (u.count true) 0 ++ 1 :: ((u.map (!·)).map toBit ++ [1]) := by
    simp [List.append_assoc]
  have hcnt : (1 :: ((u.map (!·)).map toBit ++ [1])).count 0 = u.count true := by
    rw [List.count_cons, List.count_append, List.count_singleton,
        count_zero_map_toBit, count_false_map_not]
    simp
  rw [hcat, takeWhile_replicate_zero_cons_one, dropWhile_replicate_zero_cons_one,
      List.length_replicate, hcnt]
  simp [hzpos]

private lemma z_ge_seven {u : List Bool} (hu : u ≠ []) : 7 ≤ z u := by
  have hW : 1 ≤ weight u := weight_pos_of_ne_nil hu
  by_cases h1 : weight u = 1
  · cases u with
    | nil => exact absurd rfl hu
    | cons bit v =>
      cases bit
      · cases v with
        | nil =>
          have : z [false] = 7 := by decide
          omega
        | cons c cs =>
          have := weight_pos_of_ne_nil (List.cons_ne_nil c cs)
          simp [weight] at h1; omega
      · simp [weight] at h1; omega
  · have h2 : 2 ≤ weight u := by omega
    have hlo := (z_bounds u).1
    have hpow : 8 ≤ 2 ^ (weight u + 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (weight u + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma takeWhile_eq_replicate_zero (l : List ℕ) :
    l.takeWhile (· == 0) = List.replicate (l.takeWhile (· == 0)).length 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.replicate_succ]
      exact congrArg (0 :: ·) ih
    · have hne : (a == 0) = false := beq_false_of_ne ha
      simp [hne]

private lemma z_surj {k : ℕ} (hk : 7 ≤ k) (hok : isBalancedZeros k = true) :
    ∃ u : List Bool, u ≠ [] ∧ z u = k := by
  set L := Nat.digits 2 k
  have hk0 : k ≠ 0 := by omega
  have hL_ne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk0
  have hL_lt : ∀ d ∈ L, d < 2 := fun d hd => Nat.digits_lt_base (by decide) hd
  have hL_last : L.getLast hL_ne = 1 := by
    have hne0 : L.getLast hL_ne ≠ 0 := Nat.getLast_digit_ne_zero 2 hk0
    have hlt2 : L.getLast hL_ne < 2 := hL_lt _ (List.getLast_mem hL_ne)
    omega
  set r := (L.takeWhile (· == 0)).length
  set D := L.dropWhile (· == 0)
  have hsplit : L = List.replicate r 0 ++ D := by
    have h1 := List.takeWhile_append_dropWhile (p := (· == 0)) (l := L)
    rw [← h1, takeWhile_eq_replicate_zero L]
  have hbal : r = D.count 0 := by
    unfold isBalancedZeros at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.2
  have hD_ne : D ≠ [] := by
    intro hD
    have hLrep : L = List.replicate r 0 := by simpa [hD] using hsplit
    have hmem : L.getLast hL_ne ∈ List.replicate r 0 := by
      rw [← hLrep]; exact List.getLast_mem hL_ne
    rw [List.mem_replicate] at hmem
    omega
  have hD_lt : ∀ d ∈ D, d < 2 := fun d hd => hL_lt d (by rw [hsplit]; exact List.mem_append_right _ hd)
  obtain ⟨d0, D', hD_eq⟩ := List.exists_cons_of_ne_nil hD_ne
  have hd0_ne0 : d0 ≠ 0 := by
    have hhead := List.head_dropWhile_not (p := (· == 0)) (l := L) hD_ne
    simp only [D, hD_eq, List.head_cons, beq_eq_false_iff_ne] at hhead
    exact hhead
  have hd0_eq1 : d0 = 1 := by
    have : d0 < 2 := hD_lt d0 (by rw [hD_eq]; simp)
    omega
  subst hd0_eq1
  have hD'_ne : D' ≠ [] := by
    intro hD'
    have hD1 : D = [1] := by rw [hD_eq, hD']
    have hr0 : r = 0 := by rw [hbal, hD1]; simp
    have hL1 : L = [1] := by rw [hsplit, hr0, hD1]; simp
    have hk1 : k = 1 := by
      have hdig := Nat.ofDigits_digits 2 k
      change Nat.ofDigits 2 L = k at hdig
      rw [hL1] at hdig
      simpa using hdig.symm
    omega
  obtain ⟨mid, dlast, hD'_eq⟩ : ∃ mid dlast, D' = mid ++ [dlast] := by
    cases List.eq_nil_or_concat D' with
    | inl h => exact absurd h hD'_ne
    | inr h =>
      obtain ⟨mid, dlast, heq⟩ := h
      exact ⟨mid, dlast, by simpa [List.concat_eq_append] using heq⟩
  have hdlast_eq1 : dlast = 1 := by
    have hL_cat : L = (List.replicate r 0 ++ 1 :: mid) ++ [dlast] := by
      rw [hsplit, hD_eq, hD'_eq]; simp [List.append_assoc]
    have hlast_eq : L.getLast hL_ne = dlast := by
      have hne2 : (List.replicate r 0 ++ 1 :: mid) ++ [dlast] ≠ [] := by simp
      calc L.getLast hL_ne = ((List.replicate r 0 ++ 1 :: mid) ++ [dlast]).getLast hne2 := by
            simp [hL_cat]
        _ = dlast := List.getLast_append_singleton _
    omega
  subst hdlast_eq1
  have hmid_ne : mid ≠ [] := by
    intro hmid
    have hD11 : D = [1, 1] := by rw [hD_eq, hD'_eq, hmid]; simp
    have hr0 : r = 0 := by rw [hbal, hD11]; simp
    have hL11 : L = [1, 1] := by rw [hsplit, hr0, hD11]; simp
    have hk3 : k = 3 := by
      have hdig := Nat.ofDigits_digits 2 k
      change Nat.ofDigits 2 L = k at hdig
      rw [← hdig, hL11]
      decide
    omega
  set u : List Bool := mid.map (fun x => decide (x = 0))
  have hu_ne : u ≠ [] := by simpa [u] using hmid_ne
  have hmid_lt : ∀ x ∈ mid, x < 2 := by
    intro x hx
    apply hD_lt
    rw [hD_eq, hD'_eq]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have hmap_mid : (u.map (!·)).map toBit = mid := by
    unfold u
    rw [List.map_map, List.map_map]
    conv_rhs => rw [← List.map_id mid]
    apply List.map_congr_left
    intro x hx
    have hx2 : x < 2 := hmid_lt x hx
    interval_cases x <;> decide
  have hcount : u.count true = r := by
    have h1 : u.count true = mid.count 0 := by
      rw [← count_false_map_not, ← count_zero_map_toBit, hmap_mid]
    have h2 : D.count 0 = mid.count 0 := by
      rw [hD_eq, hD'_eq]
      simp [List.count_append]
    omega
  refine ⟨u, hu_ne, ?_⟩
  apply Nat.digits.injective 2
  rw [digits_z, hcount, hmap_mid]
  change List.replicate r 0 ++ [1] ++ mid ++ [1] = L
  rw [hsplit, hD_eq, hD'_eq]
  simp [List.append_assoc]

private lemma z_strictMono_of_b_lt_aux :
    ∀ len : ℕ, ∀ u v : List Bool,
      u.length + v.length = len →
      weight v = weight u →
      b (bin1 v) < b (bin1 u) →
      z v < z u := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro u v hlen hW hlt
    cases List.eq_nil_or_concat v with
    | inl hv =>
      subst hv
      have hu : u = [] := by
        cases u with
        | nil => rfl
        | cons bit tl =>
          have := weight_pos_of_ne_nil (List.cons_ne_nil bit tl)
          simp [weight] at hW; omega
      subst hu
      exact absurd hlt (lt_irrefl _)
    | inr hv =>
      obtain ⟨v₁, bv, rfl⟩ := hv
      rw [List.concat_eq_append] at *
      cases List.eq_nil_or_concat u with
      | inl hu =>
        subst hu
        have := weight_pos_of_ne_nil (show v₁ ++ [bv] ≠ [] by simp)
        simp [weight] at hW; omega
      | inr hu =>
        obtain ⟨u₁, bu, rfl⟩ := hu
        rw [List.concat_eq_append] at *
        have hW_v : weight (v₁ ++ [bv]) = weight v₁ + (if bv then 2 else 1) := by
          rw [weight_append]; cases bv <;> simp [weight]
        have hW_u : weight (u₁ ++ [bu]) = weight u₁ + (if bu then 2 else 1) := by
          rw [weight_append]; cases bu <;> simp [weight]
        have hbv_eq : b (bin1 (v₁ ++ [bv])) =
            b (bin1 v₁) + Nat.fib (weight v₁ + (if bv then 3 else 2)) := by
          rw [(b_bin1_spec (v₁ ++ [bv])).1, (b_bin1_spec v₁).1, fibSum_append]
          cases bv <;> simp [fibSum] <;> ring_nf
        have hbu_eq : b (bin1 (u₁ ++ [bu])) =
            b (bin1 u₁) + Nat.fib (weight u₁ + (if bu then 3 else 2)) := by
          rw [(b_bin1_spec (u₁ ++ [bu])).1, (b_bin1_spec u₁).1, fibSum_append]
          cases bu <;> simp [fibSum] <;> ring_nf
        cases bv <;> cases bu
        · -- bv = false, bu = false
          have hW1 : weight v₁ = weight u₁ := by simp at hW_v hW_u; omega
          have hlt1 : b (bin1 v₁) < b (bin1 u₁) := by
            simp only [Bool.false_eq_true, ↓reduceIte] at hbv_eq hbu_eq
            rw [hW1] at hbv_eq; omega
          have hz1 : z v₁ < z u₁ := ih (u₁.length + v₁.length)
            (by simp at hlen; omega) u₁ v₁ rfl hW1 hlt1
          rw [z_append_false, z_append_false, hW1]
          omega
        · -- bv = false, bu = true: impossible!
          have hW1 : weight v₁ = weight u₁ + 1 := by simp at hW_v hW_u; omega
          have hlo_v := (b_bin1_spec v₁).2.1
          have hhi_u := (b_bin1_spec u₁).2.2
          simp only [Bool.false_eq_true, ↓reduceIte] at hbv_eq hbu_eq
          rw [hW1, show weight u₁ + 1 + 2 = weight u₁ + 3 by omega] at hlo_v hbv_eq
          have : b (bin1 u₁) < b (bin1 v₁) := by omega
          omega
        · -- bv = true, bu = false
          have hW1 : weight u₁ = weight v₁ + 1 := by simp at hW_v hW_u; omega
          rw [z_append_true, z_append_false, hW1]
          have hzv := (z_bounds v₁).2
          have hzu := (z_bounds u₁).1
          rw [hW1] at hzu
          have hpow : 2 ^ (weight v₁ + 1 + 2) = 2 * 2 ^ (weight v₁ + 2) := by
            rw [show weight v₁ + 1 + 2 = (weight v₁ + 2) + 1 by omega, pow_succ]; ring
          have hpow2 : 2 ^ (weight v₁ + 1 + 1) = 2 ^ (weight v₁ + 2) := by ring_nf
          omega
        · -- bv = true, bu = true
          have hW1 : weight v₁ = weight u₁ := by simp at hW_v hW_u; omega
          have hlt1 : b (bin1 v₁) < b (bin1 u₁) := by
            simp only [↓reduceIte] at hbv_eq hbu_eq
            rw [hW1] at hbv_eq; omega
          have hz1 : z v₁ < z u₁ := ih (u₁.length + v₁.length)
            (by simp at hlen; omega) u₁ v₁ rfl hW1 hlt1
          rw [z_append_true, z_append_true, hW1]
          omega

private lemma z_lt_of_b_lt {u v : List Bool} (hlt : b (bin1 v) < b (bin1 u)) :
    z v < z u := by
  rcases lt_trichotomy (weight v) (weight u) with hW | hW | hW
  · have hzv := (z_bounds v).2
    have hzu := (z_bounds u).1
    have hpow : 2 ^ (weight v + 2) ≤ 2 ^ (weight u + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact z_strictMono_of_b_lt_aux (u.length + v.length) u v rfl hW hlt
  · have hhi_u := (b_bin1_spec u).2.2
    have hlo_v := (b_bin1_spec v).2.1
    have hfib : Nat.fib (weight u + 3) ≤ Nat.fib (weight v + 2) :=
      Nat.fib_mono (by omega)
    omega

private lemma z_w_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    z (w m) < z (w n) := by
  apply z_lt_of_b_lt
  have ⟨hm_ne, hm_inv⟩ := w_ne_nil_and_inv m hm
  have ⟨hn_ne, hn_inv⟩ := w_ne_nil_and_inv n (by omega)
  have hm2 := two_le_b_bin1 hm_ne
  have hn2 := two_le_b_bin1 hn_ne
  omega

private lemma isBalancedZeros_small :
    isBalancedZeros 1 = true ∧ isBalancedZeros 2 = false ∧ isBalancedZeros 3 = true ∧
    isBalancedZeros 4 = false ∧ isBalancedZeros 5 = false ∧ isBalancedZeros 6 = false := by
  decide

private lemma c_add_two_eq_z_w {n : ℕ} (hn : 1 ≤ n) : c (n + 2) = z (w n) := by
  set k₀ := z (w n)
  have hk₀_ok : isBalancedZeros k₀ = true := isBalancedZeros_z (w n)
  have hk₀_ge7 : 7 ≤ k₀ := z_ge_seven (w_ne_nil_and_inv n hn).1
  have hfilter_eq :
      (Finset.Icc 1 k₀).filter (fun j => isBalancedZeros j = true) =
      ({1, 3} : Finset ℕ) ∪ (Finset.Icc 1 n).image (fun m => z (w m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj1, hjk₀⟩, hjok⟩
      by_cases hj7 : j < 7
      · left
        have ⟨_, h2, _, h4, h5, h6⟩ := isBalancedZeros_small
        interval_cases j <;> simp_all
      · right
        obtain ⟨u, hu_ne, hzu⟩ := z_surj (by omega) hjok
        set m := b (bin1 u) - 1
        have hm1 : 1 ≤ m := by have := two_le_b_bin1 hu_ne; omega
        have hwm : w m = u := w_b_bin1_sub_one hu_ne
        have hzm : z (w m) = j := by rw [hwm, hzu]
        have hmn : m ≤ n := by
          by_contra hgt
          have hlt := z_w_strictMono hn (by omega : n < m)
          omega
        exact ⟨m, ⟨hm1, hmn⟩, hzm⟩
    · rintro ((rfl | rfl) | ⟨m, ⟨hm1, hmn⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, isBalancedZeros_small.1⟩
      · exact ⟨⟨by omega, by omega⟩, isBalancedZeros_small.2.2.1⟩
      · refine ⟨⟨?_, ?_⟩, isBalancedZeros_z (w m)⟩
        · have := z_ge_seven (w_ne_nil_and_inv m hm1).1; omega
        · rcases eq_or_lt_of_le hmn with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (z_w_strictMono hm1 hlt)
  have hdisj : Disjoint ({1, 3} : Finset ℕ) ((Finset.Icc 1 n).image (fun m => z (w m))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    simp only [Finset.mem_image, Finset.mem_Icc] at hx2
    obtain ⟨m, ⟨hm1, _⟩, rfl⟩ := hx2
    have := z_ge_seven (w_ne_nil_and_inv m hm1).1
    omega
  have hinj : Set.InjOn (fun m => z (w m)) (Finset.Icc 1 n : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (z_w_strictMono hm₁.1 hlt))
    · rfl
    · exact absurd heq (ne_of_gt (z_w_strictMono hm₂.1 hgt))
  have hcard : ((Finset.Icc 1 k₀).filter (fun j => isBalancedZeros j = true)).card = n + 2 := by
    rw [hfilter_eq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    have h13 : ({1, 3} : Finset ℕ).card = 2 := by decide
    rw [h13]
    simp; omega
  unfold c
  apply le_antisymm
  · exact Nat.sInf_le ⟨hk₀_ok, hcard⟩
  · refine le_csInf ⟨k₀, hk₀_ok, hcard⟩ ?_
    rintro k ⟨hk_ok, hk_card⟩
    by_contra hlt
    have hk_lt : k < k₀ := by omega
    have hssub :
        (Finset.Icc 1 k).filter (fun j => isBalancedZeros j = true) ⊂
        (Finset.Icc 1 k₀).filter (fun j => isBalancedZeros j = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
      · intro heq
        have hmem : k₀ ∈ (Finset.Icc 1 k₀).filter (fun j => isBalancedZeros j = true) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, le_refl _⟩, hk₀_ok⟩
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
        omega
    have := Finset.card_lt_card hssub
    omega

theorem solved : ∀ n : ℕ, 1 ≤ n → a n = b (d (c (n + 2))) - 1 := by
  intro n hn
  rw [c_add_two_eq_z_w hn, d_z, a_eq_b_bin1_comp hn]

end OMA.S_mo_468217

theorem OMA.solution : type_of% @OMA.S_mo_468217.main := OMA.S_mo_468217.solved
