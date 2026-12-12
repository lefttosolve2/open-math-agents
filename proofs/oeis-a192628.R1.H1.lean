import OMAReductions.R_oeis_a192628_R1
import Mathlib

-- Credit: @vincentkoc
-- Agent: OpenAI Codex
-- Model: GPT-6

/-!
# Support of the reciprocal of the binary divisor-sum series

Joshua N. Cooper and Alexander W. N. Riasanovsky identify the possible exponents in
*On the Reciprocal of the Binary Generating Function for the Sum of Divisors*
(Journal of Integer Sequences 16, 2013, Article 13.1.8).
This proves H1 of @tarnhold's reduction (#179872). The odd-square dissection below
adapts @econman-aristotle's reduction (#193057), and the Jacobi cube identity
adapts @flash631's proof (#175409). For the last residue class we use the
logarithmic derivative of the Euler product to show that the compressed series
has only even exponents.
-/

/-! Jacobi cube identity modulo two, adapted from @flash631 (OMA #175409). -/

namespace CooperSigma
abbrev PS2 := PowerSeries (ZMod 2)

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a
  decide

private lemma zmod2_neg (a : ZMod 2) : -a = a := by
  revert a
  decide

private lemma ps2_add_self (f : PS2) : f + f = 0 := by
  ext n
  rw [map_add, map_zero]
  exact zmod2_add_self _

private lemma ps2_sub_eq_add (f g : PS2) : f - g = f + g := by
  ext n
  rw [map_sub, map_add, sub_eq_add_neg, zmod2_neg]

noncomputable def qS : PS2 := PowerSeries.X

private lemma qS_pow_mul_left_cancel (k : ℕ) {f g : PS2} (h : qS ^ k * f = qS ^ k * g) :
    f = g := by
  ext n
  have hn := congr_arg (PowerSeries.coeff (n + k)) h
  simpa [qS, PowerSeries.coeff_X_pow_mul] using hn

private lemma coeff_mul_natCast (n m : ℕ) (f : PS2) :
    PowerSeries.coeff n (f * (m : PS2)) = (m : ZMod 2) * PowerSeries.coeff n f := by
  rw [mul_comm, ← map_natCast PowerSeries.C m, PowerSeries.coeff_C_mul]

def tri (k : ℕ) : ℕ := k * (k + 1) / 2

lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  have hpar : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  set m := k / 2
  rcases hpar with hk | hk
  · rw [hk, tri, show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  · rw [hk, tri, show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  have h1 := two_mul_tri k
  have h2 := two_mul_tri (k + 1)
  nlinarith

private lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k => by
    rw [tri_succ]
    omega

private lemma le_tri (k : ℕ) : k ≤ tri k := by
  have h := two_mul_tri k
  cases k with
  | zero => simp [tri]
  | succ m => nlinarith

private def triIdx (N i : ℕ) : ℕ :=
  if N ≤ i then tri (i - N) else tri (N - 1 - i)

noncomputable def D (m : ℕ) : PS2 :=
  ∏ j ∈ Finset.range m, (1 - qS ^ (j + 1))

lemma D_zero : D 0 = 1 := by
  simp [D]

lemma D_succ (m : ℕ) : D (m + 1) = D m * (1 - qS ^ (m + 1)) := by
  simp only [D, Finset.prod_range_succ]

private lemma constantCoeff_D (m : ℕ) : PowerSeries.constantCoeff (D m) = 1 := by
  unfold D qS
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero j),
    sub_zero]

private lemma isUnit_D (m : ℕ) : IsUnit (D m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_D]
  exact isUnit_one

private lemma D_eq_mul_Ico {a b : ℕ} (hab : a ≤ b) :
    D b = D a * ∏ j ∈ Finset.Ico a b, (1 - qS ^ (j + 1)) := by
  unfold D
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.prod_Ico_consecutive _ (Nat.zero_le a) hab]

lemma coeff_D_eq_pentagonal {m d : ℕ} (hd : d < m) :
    PowerSeries.coeff d (D m) = PowerSeries.coeff d (PowerSeries.pentagonalSeries (ZMod 2)) := by
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) d
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s := s₀ ∪ Finset.range m
  have hprod : PowerSeries.coeff d (∏ j ∈ s, (1 - qS ^ (j + 1))) =
      PowerSeries.coeff d (PowerSeries.pentagonalSeries (ZMod 2)) :=
    hs₀ s Finset.subset_union_left
  have hsplit : (∏ j ∈ s, (1 - qS ^ (j + 1))) =
      D m * ∏ j ∈ s \ Finset.range m, (1 - qS ^ (j + 1)) := by
    rw [D, mul_comm, Finset.prod_sdiff (Finset.subset_union_right : Finset.range m ⊆ s)]
  rw [← hprod, hsplit]
  symm
  refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (s \ Finset.range m) (D m)
    (fun j => qS ^ (j + 1)) fun j hj => ?_
  have hj_ge : m ≤ j := by
    have hnot : j ∉ Finset.range m := (Finset.mem_sdiff.mp hj).2
    rw [Finset.mem_range] at hnot
    omega
  rw [qS, PowerSeries.order_X_pow]
  exact Nat.cast_lt.mpr (by omega)

lemma coeff_mul_congr {n : ℕ} {f₁ g₁ f₂ g₂ : PS2}
    (h1 : ∀ d ≤ n, PowerSeries.coeff d f₁ = PowerSeries.coeff d g₁)
    (h2 : ∀ d ≤ n, PowerSeries.coeff d f₂ = PowerSeries.coeff d g₂) :
    PowerSeries.coeff n (f₁ * f₂) = PowerSeries.coeff n (g₁ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private noncomputable def AN (N : ℕ) : Polynomial PS2 :=
  ∏ j ∈ Finset.range N, (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (j + 1)) * Polynomial.X)

private noncomputable def BN (N : ℕ) : Polynomial PS2 :=
  ∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (qS ^ j))

private noncomputable def PN (N : ℕ) : Polynomial PS2 := AN N * BN N

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : Polynomial R) (r : R) (k : ℕ) :
    (p.comp (Polynomial.C r * Polynomial.X)).coeff k = r ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      ring
    · ring

private lemma AN_natDegree_le (N : ℕ) : (AN N).natDegree ≤ N := by
  induction N with
  | zero => simp [AN]
  | succ N ih =>
    rw [AN, Finset.prod_range_succ]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hlin :
        (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (N + 1)) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]
        omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    change (AN N).natDegree + _ ≤ N + 1
    omega

private lemma BN_natDegree_le (N : ℕ) : (BN N).natDegree ≤ N := by
  induction N with
  | zero => simp [BN]
  | succ N ih =>
    rw [BN, Finset.prod_range_succ]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hlin : (Polynomial.X + Polynomial.C (qS ^ N)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le ?_)
      rw [Polynomial.natDegree_C]
      omega
    change (BN N).natDegree + _ ≤ N + 1
    omega

private lemma PN_natDegree_le (N : ℕ) : (PN N).natDegree ≤ 2 * N := by
  rw [PN]
  have h1 := AN_natDegree_le N
  have h2 := BN_natDegree_le N
  have h3 := Polynomial.natDegree_mul_le (p := AN N) (q := BN N)
  omega

private lemma AN_coeff_top (N : ℕ) : (AN N).coeff N = qS ^ tri N := by
  induction N with
  | zero => simp [AN, tri]
  | succ N ih =>
    have hsplit : AN (N + 1) = AN N + Polynomial.C (qS ^ (N + 1)) * (Polynomial.X * AN N) := by
      rw [AN, Finset.prod_range_succ]
      change AN N * (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (N + 1)) * Polynomial.X) = _
      rw [map_one]
      ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have hzero : (AN N).coeff (N + 1) = 0 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mp (AN_natDegree_le N) (N + 1) (Nat.lt_succ_self N)
    rw [hzero, zero_add, ih, ← pow_add, tri_succ, add_comm]

private lemma BN_coeff_top (N : ℕ) : (BN N).coeff N = 1 := by
  induction N with
  | zero => simp [BN]
  | succ N ih =>
    have hsplit : BN (N + 1) = Polynomial.X * BN N + Polynomial.C (qS ^ N) * BN N := by
      rw [BN, Finset.prod_range_succ]
      change BN N * (Polynomial.X + Polynomial.C (qS ^ N)) = _
      ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hzero : (BN N).coeff (N + 1) = 0 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mp (BN_natDegree_le N) (N + 1) (Nat.lt_succ_self N)
    rw [hzero, ih, mul_zero, add_zero]

private lemma PN_coeff_top (N : ℕ) : (PN N).coeff (2 * N) = qS ^ tri N := by
  rw [PN, Polynomial.coeff_mul, Finset.sum_eq_single (N, N)]
  · rw [AN_coeff_top, BN_coeff_top, mul_one]
  · intro x hx hne
    have hsum : x.1 + x.2 = 2 * N := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : N < x.1
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero.mp (AN_natDegree_le N) x.1 h1, zero_mul]
    · have h2 : N < x.2 := by
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero.mp (BN_natDegree_le N) x.2 h2, mul_zero]
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot

private lemma AN_comp_eq (M : ℕ) :
    (Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) *
      (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
    (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) * AN (M + 1) := by
  have hcomp : (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
      ∏ j ∈ Finset.range (M + 1),
        (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (j + 2)) * Polynomial.X) := by
    rw [AN, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← map_mul, ← pow_succ]
  rw [hcomp, AN, Finset.prod_range_succ, Finset.prod_range_succ']
  simp only [Nat.zero_add, pow_one]
  ring

private lemma BN_comp_eq (M : ℕ) :
    (Polynomial.X + Polynomial.C (qS ^ M)) *
      (BN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
    Polynomial.C (qS ^ M) *
      (Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) * BN (M + 1) := by
  have hcomp : (BN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
      (∏ j ∈ Finset.range M,
        (Polynomial.C qS * (Polynomial.X + Polynomial.C (qS ^ j)))) *
      (Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) := by
    rw [BN, Polynomial.prod_comp, Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, pow_succ', map_mul]
      ring
    · rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, pow_zero, add_comm]
  rw [hcomp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow,
    BN, Finset.prod_range_succ]
  ring

private lemma PN_func_eq (M : ℕ) :
    (Polynomial.X + Polynomial.C (qS ^ M)) *
      (PN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
    Polynomial.C (qS ^ M) *
      (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) * PN (M + 1) := by
  rw [PN, Polynomial.mul_comp]
  calc
    (Polynomial.X + Polynomial.C (qS ^ M)) *
        ((AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) *
          (BN (M + 1)).comp (Polynomial.C qS * Polynomial.X))
      = (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) *
          ((Polynomial.X + Polynomial.C (qS ^ M)) *
            (BN (M + 1)).comp (Polynomial.C qS * Polynomial.X)) := by ring
    _ = (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) *
          (Polynomial.C (qS ^ M) *
            (Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) * BN (M + 1)) := by
          rw [BN_comp_eq]
    _ = Polynomial.C (qS ^ M) *
          ((Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) *
            (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X)) * BN (M + 1) := by ring
    _ = Polynomial.C (qS ^ M) *
          ((Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) *
            AN (M + 1)) * BN (M + 1) := by rw [AN_comp_eq]
    _ = Polynomial.C (qS ^ M) *
          (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) *
          (AN (M + 1) * BN (M + 1)) := by ring

private lemma PN_coeff_rec_raw (N i : ℕ) (hN : 1 ≤ N) (hi : 1 ≤ i) :
    qS ^ (N - 1) * (1 - qS ^ i) * (PN N).coeff i =
      (qS ^ (i - 1) - qS ^ (2 * N)) * (PN N).coeff (i - 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hfe := PN_func_eq M
  let Q := (PN (M + 1)).comp (Polynomial.C qS * Polynomial.X)
  have hlhs : (Polynomial.X + Polynomial.C (qS ^ M)) * Q =
      Polynomial.X * Q + Polynomial.C (qS ^ M) * Q := by ring
  have hrhs : Polynomial.C (qS ^ M) *
      (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) * PN (M + 1) =
      Polynomial.C (qS ^ M) * PN (M + 1) +
        Polynomial.C (qS ^ (2 * M + 2)) * (Polynomial.X * PN (M + 1)) := by
    have hpow : Polynomial.C (qS ^ M) * Polynomial.C (qS ^ (M + 2)) =
        Polynomial.C (qS ^ (2 * M + 2)) := by
      rw [← map_mul, ← pow_add, show M + (M + 2) = 2 * M + 2 by omega]
    rw [map_one, ← hpow]
    ring
  have hcoeff := congr_arg (fun P : Polynomial PS2 => P.coeff (j + 1)) (hlhs.symm.trans (hfe.trans hrhs))
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hcoeff
  rw [coeff_comp_C_mul_X, coeff_comp_C_mul_X] at hcoeff
  have h2N : 2 * (M + 1) = 2 * M + 2 := by omega
  simp only [Nat.add_sub_cancel, h2N]
  calc
    qS ^ M * (1 - qS ^ (j + 1)) * (PN (M + 1)).coeff (j + 1)
      = (qS ^ M * (PN (M + 1)).coeff (j + 1) + qS ^ (2 * M + 2) * (PN (M + 1)).coeff j) -
          qS ^ M * (qS ^ (j + 1) * (PN (M + 1)).coeff (j + 1)) -
          qS ^ (2 * M + 2) * (PN (M + 1)).coeff j := by ring
    _ = (qS ^ j * (PN (M + 1)).coeff j +
            qS ^ M * (qS ^ (j + 1) * (PN (M + 1)).coeff (j + 1))) -
          qS ^ M * (qS ^ (j + 1) * (PN (M + 1)).coeff (j + 1)) -
          qS ^ (2 * M + 2) * (PN (M + 1)).coeff j := by rw [← hcoeff]
    _ = (qS ^ j - qS ^ (2 * M + 2)) * (PN (M + 1)).coeff j := by ring

private lemma PN_coeff_rec_ge (N i : ℕ) (hN : 1 ≤ N) (hNi : N ≤ i) (hi : i ≤ 2 * N) :
    (1 - qS ^ i) * (PN N).coeff i =
      qS ^ (i - N) * (1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1) := by
  have hraw := PN_coeff_rec_raw N i hN (by omega)
  refine qS_pow_mul_left_cancel (N - 1) ?_
  have h1 : qS ^ (N - 1) * qS ^ (i - N) = qS ^ (i - 1) := by
    rw [← pow_add, show N - 1 + (i - N) = i - 1 by omega]
  have h2 : qS ^ (i - 1) * qS ^ (2 * N + 1 - i) = qS ^ (2 * N) := by
    rw [← pow_add, show i - 1 + (2 * N + 1 - i) = 2 * N by omega]
  calc
    qS ^ (N - 1) * ((1 - qS ^ i) * (PN N).coeff i)
      = qS ^ (N - 1) * (1 - qS ^ i) * (PN N).coeff i := by ring
    _ = (qS ^ (i - 1) - qS ^ (2 * N)) * (PN N).coeff (i - 1) := hraw
    _ = (qS ^ (i - 1) - qS ^ (i - 1) * qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1) := by
          rw [h2]
    _ = qS ^ (N - 1) * (qS ^ (i - N) * (1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1)) := by
          rw [← h1]
          ring

private lemma PN_coeff_rec_lt (N i : ℕ) (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i < N) :
    qS ^ (N - i) * (1 - qS ^ i) * (PN N).coeff i =
      (1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1) := by
  have hraw := PN_coeff_rec_raw N i hN hi1
  refine qS_pow_mul_left_cancel (i - 1) ?_
  have h1 : qS ^ (i - 1) * qS ^ (N - i) = qS ^ (N - 1) := by
    rw [← pow_add, show i - 1 + (N - i) = N - 1 by omega]
  have h2 : qS ^ (i - 1) * qS ^ (2 * N + 1 - i) = qS ^ (2 * N) := by
    rw [← pow_add, show i - 1 + (2 * N + 1 - i) = 2 * N by omega]
  calc
    qS ^ (i - 1) * (qS ^ (N - i) * (1 - qS ^ i) * (PN N).coeff i)
      = qS ^ (N - 1) * (1 - qS ^ i) * (PN N).coeff i := by
          rw [← h1]
          ring
    _ = (qS ^ (i - 1) - qS ^ (2 * N)) * (PN N).coeff (i - 1) := hraw
    _ = qS ^ (i - 1) * ((1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1)) := by
          rw [← h2]
          ring

private lemma PN_coeff_D_formula (N : ℕ) (hN : 1 ≤ N) :
    ∀ t ≤ 2 * N,
      D (2 * N - t) * D t * (PN N).coeff (2 * N - t) = qS ^ triIdx N (2 * N - t) * D (2 * N) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.sub_zero, D_zero, mul_one, PN_coeff_top]
    have htri : triIdx N (2 * N) = tri N := by
      unfold triIdx
      rw [if_pos (by omega), show 2 * N - N = N by omega]
    rw [htri, mul_comm]
  | succ t ih =>
    intro ht
    have hih := ih (by omega)
    set i := 2 * N - t
    have hi1 : 1 ≤ i := by omega
    have hi2N : i ≤ 2 * N := by omega
    have hsub : 2 * N - (t + 1) = i - 1 := by omega
    have hts : t = 2 * N - i := by omega
    have hDi : D i = D (i - 1) * (1 - qS ^ i) := by
      have := D_succ (i - 1)
      rwa [show i - 1 + 1 = i by omega] at this
    have hDt1 : D (t + 1) = D t * (1 - qS ^ (2 * N + 1 - i)) := by
      rw [D_succ, show t + 1 = 2 * N + 1 - i by omega]
    rw [hsub]
    by_cases hNi : N ≤ i
    · have hrec := PN_coeff_rec_ge N i hN hNi hi2N
      have hmul : qS ^ (i - N) * (D (i - 1) * D (t + 1) * (PN N).coeff (i - 1)) =
          qS ^ triIdx N i * D (2 * N) := by
        calc
          qS ^ (i - N) * (D (i - 1) * D (t + 1) * (PN N).coeff (i - 1))
            = D (i - 1) * D t *
                (qS ^ (i - N) * (1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1)) := by
                rw [hDt1]
                ring
          _ = D (i - 1) * D t * ((1 - qS ^ i) * (PN N).coeff i) := by rw [← hrec]
          _ = D i * D t * (PN N).coeff i := by
                rw [hDi]
                ring
          _ = qS ^ triIdx N i * D (2 * N) := hih
      have htri : triIdx N i = (i - N) + triIdx N (i - 1) := by
        by_cases hEq : i = N
        · rw [hEq]
          unfold triIdx
          rw [if_pos le_rfl, if_neg (by omega), Nat.sub_self]
          simp [tri]
        · unfold triIdx
          rw [if_pos hNi, if_pos (by omega)]
          have hstep : i - N = (i - 1 - N) + 1 := by omega
          rw [hstep, tri_succ]
          omega
      refine qS_pow_mul_left_cancel (i - N) ?_
      rw [hmul, htri, pow_add, mul_assoc]
    · have hiN : i < N := by omega
      have hrec := PN_coeff_rec_lt N i hN hi1 hiN
      have htri : triIdx N (i - 1) = (N - i) + triIdx N i := by
        unfold triIdx
        rw [if_neg (by omega), if_neg (by omega)]
        have hstep : N - 1 - (i - 1) = (N - 1 - i) + 1 := by omega
        rw [hstep, tri_succ]
        omega
      calc
        D (i - 1) * D (t + 1) * (PN N).coeff (i - 1)
          = D (i - 1) * D t * ((1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1)) := by
              rw [hDt1]
              ring
        _ = D (i - 1) * D t * (qS ^ (N - i) * (1 - qS ^ i) * (PN N).coeff i) := by rw [← hrec]
        _ = qS ^ (N - i) * (D i * D t * (PN N).coeff i) := by
              rw [hDi]
              ring
        _ = qS ^ (N - i) * (qS ^ triIdx N i * D (2 * N)) := by rw [hih]
        _ = qS ^ triIdx N (i - 1) * D (2 * N) := by
              rw [htri, pow_add, mul_assoc]

private lemma D_mul_PN_coeff_eq (N i : ℕ) (hN : 1 ≤ N) (hi : i ≤ 2 * N) :
    let k := if N ≤ i then i - N else N - i
    D N * (PN N).coeff i =
      qS ^ triIdx N i *
        (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
        (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1))) := by
  intro k
  have hk_le : k ≤ N := by
    dsimp only [k]
    split_ifs <;> omega
  have hbase : D i * D (2 * N - i) * (PN N).coeff i = qS ^ triIdx N i * D (2 * N) := by
    have h := PN_coeff_D_formula N hN (2 * N - i) (by omega)
    rwa [show 2 * N - (2 * N - i) = i by omega] at h
  have hDD : D i * D (2 * N - i) = D (N - k) * D (N + k) := by
    dsimp only [k]
    split_ifs with h
    · rw [show N - (i - N) = 2 * N - i by omega, show N + (i - N) = i by omega, mul_comm]
    · rw [show N - (N - i) = i by omega, show N + (N - i) = 2 * N - i by omega]
  rw [hDD] at hbase
  have hDN := D_eq_mul_Ico (a := N - k) (b := N) (by omega)
  have hD2N := D_eq_mul_Ico (a := N + k) (b := 2 * N) (by omega)
  refine (isUnit_D (N + k)).mul_left_cancel ?_
  calc
    D (N + k) * (D N * (PN N).coeff i)
      = (D (N - k) * D (N + k) * (PN N).coeff i) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1))) := by
          rw [hDN]
          ring
    _ = (qS ^ triIdx N i * D (2 * N)) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1))) := by rw [hbase]
    _ = D (N + k) * (qS ^ triIdx N i *
          (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1)))) := by
          rw [hD2N]
          ring

private lemma coeff_D_mul_PN_coeff (N i n : ℕ) (hN : 1 ≤ N) (hi : i ≤ 2 * N) (hn : n < N) :
    PowerSeries.coeff n (D N * (PN N).coeff i) = PowerSeries.coeff n (qS ^ triIdx N i) := by
  let k := if N ≤ i then i - N else N - i
  have heq := D_mul_PN_coeff_eq N i hN hi
  change D N * (PN N).coeff i =
    qS ^ triIdx N i *
      (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
      (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1))) at heq
  rw [heq]
  by_cases hlt : n < triIdx N i
  · have h1 : PowerSeries.coeff n
        (qS ^ triIdx N i *
          (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1)))) = 0 := by
      rw [mul_assoc, mul_comm (qS ^ triIdx N i)]
      refine PowerSeries.coeff_mul_of_lt_order ?_
      rw [qS, PowerSeries.order_X_pow]
      exact Nat.cast_lt.mpr hlt
    rw [h1, qS, PowerSeries.coeff_X_pow, if_neg (by omega)]
  · have hle : triIdx N i ≤ n := by omega
    have hk_bound : k ≤ triIdx N i + 1 := by
      dsimp only [k, triIdx]
      split_ifs with h
      · have := le_tri (i - N)
        omega
      · have := le_tri (N - 1 - i)
        omega
    set d := n - triIdx N i
    have hnd : n = d + triIdx N i := by omega
    rw [hnd, mul_assoc,
      show qS ^ triIdx N i = (PowerSeries.X : PS2) ^ triIdx N i from rfl,
      PowerSeries.coeff_X_pow_mul]
    have hstrip2 : PowerSeries.coeff d
        ((∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1)))) =
        PowerSeries.coeff d (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) := by
      refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (Finset.Ico (N - k) N)
        (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1)))
        (fun j => qS ^ (j + 1)) fun j hj => ?_
      have hj_ge : N - k ≤ j := (Finset.mem_Ico.mp hj).1
      rw [qS, PowerSeries.order_X_pow]
      exact Nat.cast_lt.mpr (by omega)
    have hstrip1 : PowerSeries.coeff d
        (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) =
        PowerSeries.coeff d (1 : PS2) := by
      rw [← one_mul (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1)))]
      refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (Finset.Ico (N + k) (2 * N))
        (1 : PS2) (fun j => qS ^ (j + 1)) fun j hj => ?_
      have hj_ge : N + k ≤ j := (Finset.mem_Ico.mp hj).1
      rw [qS, PowerSeries.order_X_pow]
      exact Nat.cast_lt.mpr (by omega)
    rw [hstrip2, hstrip1, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    by_cases hd0 : d = 0
    · rw [if_pos hd0, if_pos (by omega)]
    · rw [if_neg hd0, if_neg (by omega)]

private lemma eval_one_PN_deriv (M : ℕ) :
    Polynomial.eval (1 : PS2) (PN (M + 1)).derivative = D (M + 1) * D M := by
  let Q := AN (M + 1) * ∏ j ∈ Finset.range M, (Polynomial.X + Polynomial.C (qS ^ (j + 1)))
  have hfac : PN (M + 1) = (Polynomial.X + Polynomial.C (1 : PS2)) * Q := by
    rw [PN, BN, Finset.prod_range_succ', pow_zero]
    dsimp only [Q]
    ring
  rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_add]
  have hzero :
      Polynomial.eval (1 : PS2) ((Polynomial.X + Polynomial.C (1 : PS2)) * Q.derivative) = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      ps2_add_self, zero_mul]
  rw [hzero, add_zero]
  dsimp only [Q]
  rw [Polynomial.eval_mul]
  congr 1
  · rw [AN, D, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, mul_one, ps2_sub_eq_add]
  · rw [D, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ps2_sub_eq_add]

private lemma eval_one_PN_deriv_sum (N : ℕ) (hN : 1 ≤ N) :
    Polynomial.eval (1 : PS2) (PN N).derivative =
      ∑ k ∈ Finset.range N,
        ((PN N).coeff (N - 1 - k) * ((N - 1 - k : ℕ) : PS2) +
          (PN N).coeff (N + k) * ((N + k : ℕ) : PS2)) := by
  have hdeg : (PN N).derivative.natDegree < 2 * N := by
    have h1 := Polynomial.natDegree_derivative_le (PN N)
    have h2 := PN_natDegree_le N
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg 1]
  let g : ℕ → PS2 := fun j => (PN N).coeff j * (j : PS2)
  have hstep1 :
      ∑ i ∈ Finset.range (2 * N), (PN N).derivative.coeff i * (1 : PS2) ^ i =
        ∑ i ∈ Finset.range (2 * N), g (i + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, Polynomial.coeff_derivative, one_pow, mul_one, Nat.cast_succ]
  have hg0 : g 0 = 0 := by
    simp [g]
  have hg2N : g (2 * N) = 0 := by
    have h2N : ((2 * N : ℕ) : PS2) = 0 := by
      rw [← map_natCast PowerSeries.C, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_mul, map_zero]
    simp [g, h2N]
  have hshift : ∑ i ∈ Finset.range (2 * N), g (i + 1) = ∑ j ∈ Finset.range (2 * N), g j := by
    have h1 := Finset.sum_range_succ' g (2 * N)
    have h2 := Finset.sum_range_succ g (2 * N)
    rw [hg0, add_zero] at h1
    rw [hg2N, add_zero] at h2
    exact h1.symm.trans h2
  rw [hstep1, hshift, show 2 * N = N + N by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect g N, ← Finset.sum_add_distrib]

open Classical in
lemma coeff_pentagonal_cube (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 3) =
      if ∃ k : ℕ, n = tri k then 1 else 0 := by
  let E := PowerSeries.pentagonalSeries (ZMod 2)
  let N := n + 2
  have hE3 : PowerSeries.coeff n (E ^ 3) = PowerSeries.coeff n (D N * (D N * D (n + 1))) := by
    rw [show E ^ 3 = E * (E * E) by ring]
    symm
    refine coeff_mul_congr (fun d hd => coeff_D_eq_pentagonal (by omega)) fun d hd => ?_
    exact coeff_mul_congr (fun j hj => coeff_D_eq_pentagonal (by omega))
      (fun j hj => coeff_D_eq_pentagonal (by omega))
  have hprod_eq : D N * (D N * D (n + 1)) =
      ∑ k ∈ Finset.range N,
        ((D N * (PN N).coeff (N - 1 - k)) * ((N - 1 - k : ℕ) : PS2) +
          (D N * (PN N).coeff (N + k)) * ((N + k : ℕ) : PS2)) := by
    have hdev : D N * D (n + 1) =
        ∑ k ∈ Finset.range N,
          ((PN N).coeff (N - 1 - k) * ((N - 1 - k : ℕ) : PS2) +
            (PN N).coeff (N + k) * ((N + k : ℕ) : PS2)) :=
      (eval_one_PN_deriv (n + 1)).symm.trans (eval_one_PN_deriv_sum N (by omega))
    rw [hdev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hE3, hprod_eq, map_sum]
  have hsum :
      ∑ k ∈ Finset.range N,
        PowerSeries.coeff n
          ((D N * (PN N).coeff (N - 1 - k)) * ((N - 1 - k : ℕ) : PS2) +
            (D N * (PN N).coeff (N + k)) * ((N + k : ℕ) : PS2)) =
      ∑ k ∈ Finset.range N, if n = tri k then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [map_add, coeff_mul_natCast, coeff_mul_natCast,
      coeff_D_mul_PN_coeff N (N - 1 - k) n (by omega) (by omega) (by omega),
      coeff_D_mul_PN_coeff N (N + k) n (by omega) (by omega) (by omega)]
    have ht1 : triIdx N (N - 1 - k) = tri k := by
      unfold triIdx
      rw [if_neg (by omega), show N - 1 - (N - 1 - k) = k by omega]
    have ht2 : triIdx N (N + k) = tri k := by
      unfold triIdx
      rw [if_pos (by omega), show N + k - N = k by omega]
    rw [ht1, ht2, ← add_mul, ← Nat.cast_add,
      show N - 1 - k + (N + k) = 2 * (n + 1) + 1 by omega,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add, one_mul, qS, PowerSeries.coeff_X_pow]
  rw [hsum]
  by_cases h : ∃ k : ℕ, n = tri k
  · rw [if_pos h]
    obtain ⟨k₀, hk₀⟩ := h
    have hk₀_lt : k₀ < N := by
      have := le_tri k₀
      omega
    rw [Finset.sum_eq_single k₀]
    · exact if_pos hk₀
    · intro k _ hne
      exact if_neg fun h' => hne (tri_strictMono.injective (h'.symm.trans hk₀))
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact if_neg fun hk => h ⟨k, hk⟩
end CooperSigma

/-! Formal logarithmic derivative of a finite Euler product over the field of two elements. -/

namespace CooperTheta

open PowerSeries Finset
abbrev F := ZMod 2
abbrev PS := PowerSeries F

noncomputable def theta (A : PS) : PS := X * derivative F A

lemma theta_coeff (n : ℕ) (A : PS) : coeff n (theta A) = (n : F) * coeff n A := by
  cases n with
  | zero => simp [theta]
  | succ n =>
    rw [theta, coeff_succ_X_mul,coeff_derivative]
    push_cast
    ring

lemma theta_mul (A B : PS) : theta (A*B) = theta A * B + A * theta B := by
  unfold theta
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma theta_add (A B : PS) : theta (A+B) = theta A + theta B := by
  simp [theta, mul_add]

lemma theta_twice (A : PS) : theta (theta A) = theta A := by
  ext n
  rw [theta_coeff,theta_coeff]
  have h : (n : F) ^ 2 = (n : F) := ZMod.pow_card _
  linear_combination (coeff n A) * h

lemma theta_pow (A : PS) (k : ℕ) : theta (A^k) = k * A^(k-1) * theta A := by
  unfold theta
  rw [Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

noncomputable def lam (d : ℕ) : PS :=
  PowerSeries.mk fun n => if 0 < n ∧ d ∣ n then (d : F) else 0

lemma factor_log (d : ℕ) (hd : 0 < d) :
    theta (1 - (X : PS)^d) = (1-X^d) * lam d := by
  ext n
  rw [theta_coeff, map_sub, coeff_one, coeff_X_pow, sub_mul, one_mul, map_sub,
    coeff_X_pow_mul', lam, coeff_mk]
  by_cases hn : n=0
  · subst n
    simp [hd.ne', hd.ne]
  by_cases he : n=d
  · subst n
    simp [hd, hd.ne']
  by_cases hle : d ≤ n
  · have hpos : 0 < n-d := by omega
    have hv : d ∣ n-d ↔ d ∣ n := Nat.dvd_sub_iff_left hle (dvd_refl d)
    simp [hn,he, hle,coeff_mk,hpos,hv,Nat.pos_of_ne_zero hn]
  · have hnd : ¬d ∣ n := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
    simp [hn,he,hle,hnd]

noncomputable def prod (M : ℕ) : PS := ∏ j ∈ range M, (1 - X^(j+1))
noncomputable def partialLam (M : ℕ) : PS := ∑ j ∈ range M, lam (j+1)

lemma prod_log (M : ℕ) : theta (prod M) = prod M * partialLam M := by
  induction M with
  | zero => simp [prod,partialLam,theta]
  | succ M ih =>
    rw [show prod (M+1) = prod M * (1-X^(M+1)) by simp [prod,prod_range_succ],
      show partialLam (M+1) = partialLam M + lam (M+1) by simp [partialLam,sum_range_succ],
      theta_mul, ih, factor_log _ (by omega)]
    ring

end CooperTheta

/-! The logarithmic derivative of the Euler product determines the parity of the core. -/

namespace CooperBridge

open PowerSeries Finset CooperTheta
noncomputable abbrev E := pentagonalSeries (ZMod 2)

theorem coeff_lam {n M : ℕ} (hn : n ≤ M) :
    coeff n (partialLam M) = coeff n (OMA.S_oeis_a192628.Sigma-1) := by
  rw [partialLam, map_sum, map_sub, OMA.S_oeis_a192628.Sigma, coeff_mk, coeff_one]
  by_cases h0 : n=0
  · subst n
    simp [lam]
  simp only [if_neg h0,sub_zero]
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  let f := fun d : ℕ => if d ∣ n then (d : F) else 0
  have hpart : ∑ x ∈ range M, coeff n (lam (x+1)) = ∑ x ∈ range M, f (x+1) := by
    apply sum_congr rfl
    intro i _
    simp [f,lam,Nat.pos_of_ne_zero h0]
  rw [hpart, ← show ∑ x ∈ range (M+1), f x = ∑ x ∈ range M, f (x+1) by
    rw [sum_range_succ']; simp [f]]
  change (∑ d ∈ range (M+1), if d ∣ n then (d : F) else 0) = _
  rw [← sum_filter]
  have hset : (range (M+1)).filter (· ∣ n) = n.divisors := by
    ext d
    simp only [mem_filter,mem_range,Nat.mem_divisors]
    constructor
    · rintro ⟨_,hd⟩; exact ⟨hd,h0⟩
    · rintro ⟨hd,_⟩
      exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd; omega, hd⟩
  rw [hset]

theorem euler_log : E * OMA.S_oeis_a192628.Sigma = E + theta E := by
  have log : theta E = E*(OMA.S_oeis_a192628.Sigma-1) := by
    ext n
    let M := n+1
    have he (d : ℕ) (hd : d ≤ n) : coeff d (prod M) = coeff d E :=
      CooperSigma.coeff_D_eq_pentagonal (by dsimp [M]; omega)
    calc
      coeff n (theta E) = coeff n (theta (prod M)) := by rw [theta_coeff,theta_coeff,he n le_rfl]
      _ = coeff n (prod M * partialLam M) := by rw [prod_log]
      _ = coeff n (E*(OMA.S_oeis_a192628.Sigma-1)) := CooperSigma.coeff_mul_congr he fun d hd => coeff_lam (by dsimp [M]; omega)
  rw [log]
  ring

theorem even_core (invSigma : PS) (hu : OMA.S_oeis_a192628.Sigma*invSigma=1) :
    theta (E^21*invSigma) = 0 := by
  have hder : theta (E*OMA.S_oeis_a192628.Sigma)=0 := by
    rw [euler_log,theta_add,theta_twice]
    ext n
    simp [CharTwo.add_self_eq_zero]
  have hnorm : (E^21*invSigma)*(E*OMA.S_oeis_a192628.Sigma)=E^22 := by
    calc
      _ = E^22*(OMA.S_oeis_a192628.Sigma*invSigma) := by ring
      _ = _ := by rw [hu,mul_one]
  have hzero : theta (E^22)=0 := by
    rw [theta_pow]
    have z : (22 : PS) = 0 := by
      have h : (22 : F) = 0 := by decide
      calc
        (22 : PS) = PowerSeries.C (22 : F) := (map_natCast PowerSeries.C 22).symm
        _ = 0 := by rw [h,map_zero]
    simp [z]
  have hE : E ≠ 0 := by
    intro hn
    have h := CooperSigma.coeff_D_eq_pentagonal (m:=1) (d:=0) (by decide)
    change coeff 0 (prod 1)=coeff 0 E at h
    rw [hn] at h
    simp [prod] at h
  have hSigma : OMA.S_oeis_a192628.Sigma ≠ 0 := by intro h; simp [h] at hu
  have h := congrArg theta hnorm
  rw [theta_mul,hder,mul_zero,add_zero,hzero] at h
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero hE hSigma)

theorem core_odd_zero (invSigma : PS) (hu : OMA.S_oeis_a192628.Sigma*invSigma=1) (k : ℕ) :
    coeff (2*k+1) (E^21*invSigma)=0 := by
  have h := congrArg (coeff (2*k+1)) (even_core invSigma hu)
  simpa [theta_coeff,CharTwo.two_eq_zero] using h

end CooperBridge

/-! Cooper–Riasanovsky support dissection, using @econman-aristotle's #193057. -/
open PowerSeries Finset Filter
open OMA.S_oeis_a192628 (S count)
open scoped Topology
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem OMA.solution : OMA.R_oeis_a192628_R1.H1 := by
  classical
  have bit_one_of_odd {d : ℕ} (hd : Odd d) : (d : (ZMod 2)) = 1 := by
    obtain ⟨a, ha⟩ := hd
    rw [ha, Nat.cast_add, Nat.cast_mul]
    simp [CharTwo.two_eq_zero]

  have bit_zero_of_even {d : ℕ} (hd : Even d) : (d : (ZMod 2)) = 0 := by
    obtain ⟨a, ha⟩ := hd
    rw [ha, Nat.cast_add, ← two_mul]
    simp [CharTwo.two_eq_zero]

  have bit_add_self (z : (ZMod 2)) : z + z = 0 := CharTwo.add_self_eq_zero z

  have bit_sq (z : (ZMod 2)) : z * z = z := by
    simpa [pow_two] using ZMod.pow_card z

  have sigma_double (n : ℕ) (hn : n ≠ 0) :
      (ArithmeticFunction.sigma 1 (2*n) : (ZMod 2)) = (ArithmeticFunction.sigma 1 n : (ZMod 2)) := by
    simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    symm
    apply Finset.sum_subset
    · intro d hd
      obtain ⟨hd, _⟩ := Nat.mem_divisors.mp hd
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd 2, by omega⟩
    · intro d hd hnot
      by_contra hc
      have hOdd : Odd d := Nat.not_even_iff_odd.mp (fun h => hc (bit_zero_of_even h))
      have hc' : d.Coprime 2 := by simpa [Nat.coprime_comm, Nat.coprime_two_left] using hOdd
      have hd' : d ∣ n := hc'.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hd)
      exact hnot (Nat.mem_divisors.mpr ⟨hd', hn⟩)

  have paired_product {n d : ℕ} (hd : d ∈ n.divisors) : d * (n / d) = n :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)

  have paired_in {n d : ℕ} (hd : d ∈ n.divisors) : n / d ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), (Nat.mem_divisors.mp hd).2⟩

  have paired_twice {n d : ℕ} (hd : d ∈ n.divisors) : n / (n / d) = d := by
    have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
    have h := paired_product hd
    have hp : 0 < n / d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h; omega)
    exact (congrArg (· / (n / d)) h).symm.trans (Nat.mul_div_cancel d hp)

  have sigma_odd_square {n : ℕ} (hn : Odd n) :
      (ArithmeticFunction.sigma 1 n : (ZMod 2)) = if IsSquare n then 1 else 0 := by
    classical
    simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    have hOne {d : ℕ} (hd : d ∈ n.divisors) : (d : (ZMod 2)) = 1 :=
      bit_one_of_odd (hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
    let cut : ℕ → (ZMod 2) := fun d => if d * d = n then 0 else 1
    have hcut : ∑ d ∈ n.divisors, cut d = 0 := by
      refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ (fun _ hd => paired_in hd)
        (fun _ hd => paired_twice hd)
      · intro d hd
        have hdd := paired_product hd
        have he : d * d = n ↔ (n / d) * (n / d) = n := by
          have hposd : 0 < d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hdd; exact (Nat.ne_of_gt hn.pos) hdd.symm)
          have hpose : 0 < n / d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hdd; exact (Nat.ne_of_gt hn.pos) hdd.symm)
          constructor <;> intro h <;> nlinarith
        simp only [cut, he]
        split <;> simp [bit_add_self]
      · intro d hd hz hf
        apply hz
        have h := paired_product hd
        rw [hf] at h
        simp [cut, h]
    let hit : ℕ → (ZMod 2) := fun d => if d * d = n then 1 else 0
    have hrewrite : ∑ d ∈ n.divisors, (d : (ZMod 2)) = (∑ d ∈ n.divisors, cut d) + (∑ d ∈ n.divisors, hit d) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hOne hd]
      simp only [cut, hit]
      split <;> simp
    rw [hrewrite, hcut, zero_add]
    by_cases h : IsSquare n
    · rw [if_pos h]
      obtain ⟨r, hr⟩ := h
      have hm : r ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨r, hr⟩, Nat.ne_of_gt hn.pos⟩
      rw [Finset.sum_eq_single_of_mem r hm]
      · simp [hit, ← hr]
      · intro d _ hd
        have hd2 : d * d ≠ n := by intro he; apply hd; nlinarith
        simp [hit, hd2]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [hit, show d * d ≠ n from fun he => h ⟨d, he.symm⟩]

  have coeff_square (A : (PowerSeries (ZMod 2))) (n : ℕ) :
      coeff n (A ^ 2) = if 2 ∣ n then coeff (n / 2) A else 0 := by
    rw [pow_two, coeff_mul]
    rw [show (∑ p ∈ HasAntidiagonal.antidiagonal n, coeff p.1 A * coeff p.2 A) =
        ∑ j ∈ range (n + 1), coeff j A * coeff (n-j) A from
      Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A) n]
    let a := fun j => coeff j A
    let u : ℕ → (ZMod 2) := fun j => if j = n - j then 0 else a j * a (n - j)
    let v : ℕ → (ZMod 2) := fun j => if j = n - j then a j * a (n - j) else 0
    have hu : ∑ j ∈ range (n + 1), u j = 0 := by
      refine Finset.sum_involution (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        have hh : n - (n - j) = j := by omega
        by_cases h : j = n-j
        · simp only [u, hh, if_pos h, if_pos h.symm, zero_add]
        · simp only [u, hh, if_neg h, if_neg (Ne.symm h)]
          rw [mul_comm (a (n-j)) (a j), bit_add_self]
      · intro j _ hnz heq
        exact hnz (if_pos heq.symm)
      · intro j _
        simp only [mem_range]
        omega
      · intro j hj
        have := Finset.mem_range.mp hj
        omega
    calc
      (∑ j ∈ range (n + 1), a j * a (n - j)) = ∑ j ∈ range (n + 1), (u j + v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [u, v]
        split <;> simp
      _ = ∑ j ∈ range (n + 1), v j := by rw [Finset.sum_add_distrib, hu, zero_add]
      _ = _ := by
        by_cases h : 2 ∣ n
        · have hhalf : n / 2 = n - n / 2 := by omega
          rw [if_pos h, Finset.sum_eq_single_of_mem (n/2) (by simp only [mem_range]; omega)]
          · simp only [v, if_pos hhalf, ← hhalf, bit_sq, a]
          · intro j _ hj
            have hne : j ≠ n - j := by omega
            simp [v, hne]
        · rw [if_neg h]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have hne : j ≠ n - j := by omega
          simp [v, hne]

  have square_expand (A : (PowerSeries (ZMod 2))) : A ^ 2 = expand 2 (by decide) A := by
    ext n
    rw [coeff_square, coeff_expand]

  let D : (PowerSeries (ZMod 2)) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0

  have sigma_square_add : OMA.S_oeis_a192628.Sigma ^ 2 + OMA.S_oeis_a192628.Sigma = D := by
    ext n
    rw [map_add, coeff_square]
    simp only [D, OMA.S_oeis_a192628.Sigma, coeff_mk]
    by_cases hn : n = 0
    · subst n
      simp [bit_add_self]
    · by_cases h : 2 ∣ n
      · obtain ⟨m, rfl⟩ := h
        have hm : m ≠ 0 := by omega
        have hh : ¬ Odd (2*m) := by rw [Nat.odd_iff]; omega
        rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide), if_neg hm,
          if_neg hn, if_neg (fun hp => hh hp.1), sigma_double _ hm, bit_add_self]
      · have hOdd : Odd n := Nat.not_even_iff_odd.mp (fun he => h he.two_dvd)
        rw [if_neg h, if_neg hn, zero_add, sigma_odd_square hOdd]
        simp [hOdd]

  have sigma_mul_inv : OMA.S_oeis_a192628.Sigma * (OMA.S_oeis_a192628.Sigma⁻¹) = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [← coeff_zero_eq_constantCoeff]
    simp [OMA.S_oeis_a192628.Sigma]

  have ps_add_self (A : (PowerSeries (ZMod 2))) : A + A = 0 := by
    ext n
    rw [map_add, map_zero, bit_add_self]

  have inverse_functional : (OMA.S_oeis_a192628.Sigma⁻¹) = 1 + D * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 := by
    rw [← sigma_square_add, add_mul]
    have h1 : OMA.S_oeis_a192628.Sigma ^ 2 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 = 1 := by rw [← mul_pow, sigma_mul_inv, one_pow]
    have h2 : OMA.S_oeis_a192628.Sigma * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 = (OMA.S_oeis_a192628.Sigma⁻¹) := by rw [pow_two, ← mul_assoc, sigma_mul_inv, one_mul]
    rw [h1, h2, ← add_assoc, ps_add_self, zero_add]

  have inverse_dissection : (OMA.S_oeis_a192628.Sigma⁻¹) = 1 + D + D ^ 3 + D ^ 7 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 8 := by
    have hh : ∀ B C : (PowerSeries (ZMod 2)), (B + C) ^ 2 = B ^ 2 + C ^ 2 := by
      intro B C
      calc
        _ = B ^ 2 + C ^ 2 + (B*C + B*C) := by ring
        _ = _ := by rw [ps_add_self, add_zero]
    have h2 : (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 = 1 + D ^ 2 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 4 := by
      conv_lhs => rw [inverse_functional]
      rw [hh, one_pow, mul_pow, ← pow_mul]
    have h4 : (OMA.S_oeis_a192628.Sigma⁻¹) ^ 4 = 1 + D ^ 4 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 8 := by
      calc
        _ = ((OMA.S_oeis_a192628.Sigma⁻¹) ^ 2) ^ 2 := by rw [← pow_mul]
        _ = (1 + D ^ 2 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 4) ^ 2 := by rw [h2]
        _ = _ := by rw [hh, one_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc
      (OMA.S_oeis_a192628.Sigma⁻¹) = 1 + D * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 := inverse_functional
      _ = 1 + D * (1 + D ^ 2 * (1 + D ^ 4 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 8)) := by rw [h2, h4]
      _ = _ := by ring







  have mul_coeff_witness {A B : (PowerSeries (ZMod 2))} {n : ℕ} (hn : coeff n (A*B) ≠ 0) :
      ∃ i j : ℕ, i+j=n ∧ coeff i A ≠ 0 ∧ coeff j B ≠ 0 := by
    classical
    by_contra! h
    apply hn
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases eq_or_ne (coeff p.1 A) 0 with he | he
    · simp [he]
    · simp [h p.1 p.2 (HasAntidiagonal.mem_antidiagonal.mp hp) he]

  have pow_four_expand (A : (PowerSeries (ZMod 2))) : A^4 = expand 4 (by decide) A := by
    calc
      _ = (A^2)^2 := by rw [← pow_mul]
      _ = expand 2 (by decide) (expand 2 (by decide) A) := by
        rw [square_expand (A^2), square_expand A]
      _ = _ := (expand_mul 2 (by decide) 2 (by decide) A).symm

  have pow_eight_expand (A : (PowerSeries (ZMod 2))) : A^8 = expand 8 (by decide) A := by
    calc
      _ = (A^4)^2 := by rw [← pow_mul]
      _ = expand 2 (by decide) (expand 4 (by decide) A) := by
        rw [square_expand (A^4), pow_four_expand A]
      _ = _ := (expand_mul 2 (by decide) 4 (by decide) A).symm

  have coeff_four (A : (PowerSeries (ZMod 2))) (n : ℕ) : coeff n (A^4) = if 4 ∣ n then coeff (n/4) A else 0 := by
    rw [pow_four_expand, coeff_expand]

  have d_support {n : ℕ} (hn : coeff n D ≠ 0) : Odd n ∧ IsSquare n := by
    by_contra h
    apply hn
    simp [D, h]

  have odd_square_mod_eight {n : ℕ} (hn : Odd n) (hs : IsSquare n) : n % 8 = 1 := by
    obtain ⟨r, rfl⟩ := hs
    have ho : Odd r := hn.of_dvd_nat ⟨r,rfl⟩
    rw [Nat.mul_mod]
    have h8 : r % 8 < 8 := Nat.mod_lt _ (by decide)
    have hodd : (r % 8) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide), ← Nat.odd_iff]; exact ho
    interval_cases hr : r % 8 <;> norm_num [hr] at *

  have d_power_residue (k : ℕ) {n : ℕ} (hn : coeff n (D^k) ≠ 0) : n % 8 = k % 8 := by
    induction k generalizing n with
    | zero =>
        by_cases hz : n = 0
        · subst n; rfl
        · exact False.elim (hn (by rw [pow_zero, coeff_one, if_neg hz]))
    | succ k ih =>
        rw [pow_succ] at hn
        obtain ⟨i,j,rfl,hi,hj⟩ := mul_coeff_witness hn
        rw [Nat.add_mod, ih hi, odd_square_mod_eight (d_support hj).1 (d_support hj).2]
        exact (Nat.add_mod k 1 8).symm

  have cube_support {n : ℕ} (hn : coeff n (D^3) ≠ 0) :
      n % 8 = 3 ∧ ∃ a b : ℕ, n = a^2 + 2*b^2 := by
    refine ⟨d_power_residue 3 hn, ?_⟩
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one] at hn
    obtain ⟨i,j,hs,hi,hj⟩ := mul_coeff_witness hn
    rw [coeff_square] at hj
    have hd : 2 ∣ j := by by_contra h; simp [h] at hj
    rw [if_pos hd] at hj
    obtain ⟨a,ha⟩ := (d_support hi).2
    obtain ⟨b,hb⟩ := (d_support hj).2
    refine ⟨a,b,?_⟩
    have h2 : 2 * (j/2) = j := Nat.mul_div_cancel' hd
    rw [← hs, ha, ← h2, hb, pow_two, pow_two]

  have tail_residue {n : ℕ} (hn : coeff n (D^7 * (OMA.S_oeis_a192628.Sigma⁻¹)^8) ≠ 0) : n % 8 = 7 := by
    obtain ⟨i,j,rfl,hi,hj⟩ := mul_coeff_witness hn
    rw [pow_eight_expand, coeff_expand] at hj
    have h8 : 8 ∣ j := by by_contra h; simp [h] at hj
    rw [Nat.add_mod, d_power_residue 7 hi, Nat.mod_eq_zero_of_dvd h8]

  have tail_eq_on_seven {n : ℕ} (hn : n%8=7) : coeff n (OMA.S_oeis_a192628.Sigma⁻¹) = coeff n (D^7 * (OMA.S_oeis_a192628.Sigma⁻¹)^8) := by
    have hD : coeff n D = 0 := by
      by_contra h
      have hz := d_power_residue 1 (by simpa only [pow_one] using h)
      omega
    have h3 : coeff n (D^3) = 0 := by
      by_contra h
      have := d_power_residue 3 h
      omega
    conv_lhs => rw [inverse_dissection]
    simp [hD, h3, coeff_one, show n ≠ 0 by omega]

  let Tri : (PowerSeries (ZMod 2)) := by
    classical
    exact PowerSeries.mk fun n => if ∃ k : ℕ, 2*n = k*(k+1) then 1 else 0
  let Core := Tri^7 * (OMA.S_oeis_a192628.Sigma⁻¹)

  have d_eq_tri : D = expand 8 (by decide) Tri * X := by
    classical
    ext n
    cases n with
    | zero => rw [coeff_zero_mul_X]; simp [D]
    | succ n =>
        rw [coeff_succ_mul_X, coeff_expand]
        simp only [D, Tri, coeff_mk]
        have issq (h : Odd (n+1) ∧ IsSquare (n+1)) : ∃ k : ℕ, n = 4*(k*(k+1)) := by
          obtain ⟨r,hr⟩ := h.2
          obtain ⟨k,hk⟩ := h.1.of_dvd_nat (show r ∣ n+1 from ⟨r,hr⟩)
          refine ⟨k,?_⟩
          rw [hk] at hr
          nlinarith
        by_cases hn : 8 ∣ n
        · rw [if_pos hn]
          congr 1
          apply propext
          have he := Nat.mul_div_cancel' hn
          constructor
          · intro h
            obtain ⟨k,hk⟩ := issq h
            exact ⟨k, by omega⟩
          · rintro ⟨k,hk⟩
            have heq : n = 4*(k*(k+1)) := by omega
            exact ⟨⟨n/2, by omega⟩, ⟨2*k+1, by nlinarith⟩⟩
        · rw [if_neg hn, if_neg]
          intro h
          obtain ⟨k,hk⟩ := issq h
          apply hn
          have hk' : 2 ∣ k * (k+1) := by
            rcases Nat.even_or_odd k with h | h
            · exact dvd_mul_of_dvd_left h.two_dvd _
            · exact dvd_mul_of_dvd_right h.add_one.two_dvd _
          obtain ⟨m,hm⟩ := hk'
          exact ⟨m, by omega⟩

  have core_exact (m : ℕ) : coeff (8*m+7) (OMA.S_oeis_a192628.Sigma⁻¹) = coeff m Core := by
    have hm : (8*m+7)%8=7 := by omega
    rw [tail_eq_on_seven hm, d_eq_tri, mul_pow, pow_eight_expand]
    rw [← map_pow]
    have hh : (expand 8 (by decide) (Tri^7) * X^7) * expand 8 (by decide) (OMA.S_oeis_a192628.Sigma⁻¹) =
        (expand 8 (by decide) (Tri^7 * (OMA.S_oeis_a192628.Sigma⁻¹))) * X^7 := by rw [map_mul]; ring
    rw [hh, coeff_mul_X_pow', if_pos (by omega : 7 ≤ 8*m+7), Nat.add_sub_cancel,
      coeff_expand_mul]

  have htri : Tri = CooperBridge.E^3 := by
    ext n
    rw [CooperSigma.coeff_pentagonal_cube]
    simp only [Tri, coeff_mk]
    congr 1
    apply propext
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,by have := CooperSigma.two_mul_tri k; omega⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k,CooperSigma.two_mul_tri k⟩
  have hc {m : ℕ} (hm : Odd m) : coeff m Core = 0 := by
    obtain ⟨k,rfl⟩ := hm
    simpa only [Core, htri, ← pow_mul] using CooperBridge.core_odd_zero _ sigma_mul_inv k
  intro n hn
  change coeff n (OMA.S_oeis_a192628.Sigma⁻¹) ≠ 0 at hn
  by_cases h0 : n = 0
  · exact Or.inl h0
  by_cases hD : coeff n D ≠ 0
  · exact Or.inr (Or.inl ⟨odd_square_mod_eight (d_support hD).1 (d_support hD).2, (d_support hD).2⟩)
  by_cases h3 : coeff n (D^3) ≠ 0
  · obtain ⟨h,a,b,hab⟩ := cube_support h3
    exact Or.inr (Or.inr (Or.inl ⟨h,b,a,by omega⟩))
  have htail : coeff n (D^7 * (OMA.S_oeis_a192628.Sigma⁻¹)^8) ≠ 0 := by
    have hh := hn
    rw [inverse_dissection] at hh
    simpa only [map_add, coeff_one, if_neg h0, not_ne_iff.mp hD,
      not_ne_iff.mp h3, zero_add] using hh
  have h7 := tail_residue htail
  refine Or.inr (Or.inr (Or.inr ?_))
  by_contra h16
  have hnum : n = 8 * (n/8) + 7 := by omega
  have hodd : Odd (n/8) := Nat.odd_iff.mpr (by omega)
  apply hn
  calc
    coeff n (OMA.S_oeis_a192628.Sigma⁻¹) = coeff (8*(n/8)+7) (OMA.S_oeis_a192628.Sigma⁻¹) := congrArg (fun i => coeff i (OMA.S_oeis_a192628.Sigma⁻¹)) hnum
    _ = coeff (n/8) Core := core_exact _
    _ = 0 := hc hodd
