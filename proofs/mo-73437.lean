import OMAStatements.S_mo_73437
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Disproof of decay for non-self-adjoint spatially discrete parabolic equations (MO 73437)

We construct explicit uniformly parabolic, spatially varying, non-self-adjoint lattice coefficients
`c = (α, β, γ, δ)` on `ℤ²` taking values in `[1, 2]` (inward-biased nearest-neighbor rates toward
the origin along both coordinate axes) together with an explicit uniformly bounded global smooth
solution `u(t, n, k) = v(t, n) * v(t, k)` (`0 ≤ u(t, n, k) ≤ 1` for all `t ≥ 0`) with compactly
supported `ℓ¹(ℤ²)` initial datum `u(0) = δ_{(0, 0)}` such that `u(t, 0, 0) ≥ 1 / 9` for every
`t ≥ 0`. In particular `u(t, 0, 0)` does not converge to `0` as `t → ∞`, so `u(t)` fails to decay
to zero pointwise (and hence also fails to decay to zero in `ℓᵖ(ℤ²)` for every `1 ≤ p ≤ ∞`).

Each 1D factor `v(t, n) = exp(-6 t) ∑_{j ≥ 0} ((6 t)^j / j!) q_j(n)` is obtained by uniformizing
`L₁ f(n) = a(n)(f(n+1) - f(n)) + b(n)(f(n-1) - f(n))` via the stochastic operator
`P f = f + (1/6) L₁ f`, where `a(n) = 2` for `n < 0` (else `1`) and `b(n) = 2` for `n > 0`
(else `1`). The iterates `q_j = P^j δ_0` remain even, unimodal on `ℤ`, supported in `[-j, j]`, and
preserve the summable detailed-balance pairing `∑_n w(n) q_j(n) = w(0) = 2` for
`w(n) = 2 * (1/2)^|n|` (whose total mass on `ℤ` is `6`), forcing `q_j(0) ≥ 1/3` for all `j : ℕ`
and therefore `v(t, 0) ≥ 1/3` and `u(t, 0, 0) ≥ 1/9` for all `t ≥ 0`.
-/

namespace Mo73437Proof

open Filter Set OMA.S_mo_73437

/-! ## Section 1: Inward-biased 1D and 2D uniformly parabolic coefficients -/

private def a1 (n : ℤ) : ℝ :=
  if n < 0 then 2 else 1

private def b1 (n : ℤ) : ℝ :=
  if 0 < n then 2 else 1

private lemma a1_bounds (n : ℤ) : 1 ≤ a1 n ∧ a1 n ≤ 2 := by
  unfold a1
  split_ifs <;> constructor <;> norm_num

private lemma b1_bounds (n : ℤ) : 1 ≤ b1 n ∧ b1 n ≤ 2 := by
  unfold b1
  split_ifs <;> constructor <;> norm_num

private lemma a1_neg (n : ℤ) : a1 (-n) = b1 n := by
  unfold a1 b1
  have h : (-n < 0) ↔ (0 < n) := neg_lt_zero
  by_cases hn : 0 < n
  · rw [if_pos (h.mpr hn), if_pos hn]
  · rw [if_neg (fun hc => hn (h.mp hc)), if_neg hn]

private lemma b1_neg (n : ℤ) : b1 (-n) = a1 n := by
  have h := a1_neg (-n)
  rw [neg_neg] at h
  exact h.symm

private def inwardCoeffs : LatticeCoeffs where
  α := fun n _ => a1 n
  β := fun n _ => b1 n
  γ := fun _ k => a1 k
  δ := fun _ k => b1 k

private lemma isUniformlyParabolic_inward : IsUniformlyParabolic inwardCoeffs := by
  refine ⟨1, 2, by norm_num, by norm_num, fun n k => ?_⟩
  exact ⟨a1_bounds n, b1_bounds n, a1_bounds k, b1_bounds k⟩

/-! ## Section 2: Uniformized 1D operator `P` and iterates `q` -/

private def opL (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  a1 n * (f (n + 1) - f n) + b1 n * (f (n - 1) - f n)

private noncomputable def opP (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  f n + (1 / 6 : ℝ) * opL f n

private lemma opP_eq_convex (f : ℤ → ℝ) (n : ℤ) :
    opP f n = (1 - (a1 n + b1 n) / 6) * f n + (a1 n / 6) * f (n + 1) + (b1 n / 6) * f (n - 1) := by
  unfold opP opL
  ring

private lemma opP_unit_bounds {f : ℤ → ℝ} (hf : ∀ n : ℤ, 0 ≤ f n ∧ f n ≤ 1) (n : ℤ) :
    0 ≤ opP f n ∧ opP f n ≤ 1 := by
  rw [opP_eq_convex]
  have ha := a1_bounds n
  have hb := b1_bounds n
  have h0 := hf n
  have hp := hf (n + 1)
  have hm := hf (n - 1)
  have hw0 : 0 ≤ 1 - (a1 n + b1 n) / 6 := by linarith
  have hwa : 0 ≤ a1 n / 6 := by linarith
  have hwb : 0 ≤ b1 n / 6 := by linarith
  constructor
  · nlinarith
  · have hle0 : (1 - (a1 n + b1 n) / 6) * f n ≤ 1 - (a1 n + b1 n) / 6 :=
      mul_le_of_le_one_right hw0 h0.2
    have hlea : (a1 n / 6) * f (n + 1) ≤ a1 n / 6 := mul_le_of_le_one_right hwa hp.2
    have hleb : (b1 n / 6) * f (n - 1) ≤ b1 n / 6 := mul_le_of_le_one_right hwb hm.2
    linarith

private noncomputable def qIter : ℕ → ℤ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | j + 1, n => opP (qIter j) n

private lemma qIter_bounds (j : ℕ) (n : ℤ) : 0 ≤ qIter j n ∧ qIter j n ≤ 1 := by
  induction j generalizing n with
  | zero =>
    unfold qIter
    split_ifs <;> constructor <;> norm_num
  | succ j ih =>
    exact opP_unit_bounds ih n

private lemma qIter_abs_le_one (j : ℕ) (n : ℤ) : |qIter j n| ≤ 1 := by
  have h := qIter_bounds j n
  rw [abs_of_nonneg h.1]
  exact h.2

private lemma qIter_eq_zero_of_lt_natAbs (j : ℕ) (n : ℤ) (hn : j < n.natAbs) :
    qIter j n = 0 := by
  induction j generalizing n with
  | zero =>
    unfold qIter
    have hne : n ≠ 0 := by
      intro h0
      rw [h0] at hn
      exact Nat.not_lt_zero 0 hn
    exact if_neg hne
  | succ j ih =>
    change opP (qIter j) n = 0
    rw [opP_eq_convex]
    have h0 : j < n.natAbs := by omega
    have hp : j < (n + 1).natAbs := by omega
    have hm : j < (n - 1).natAbs := by omega
    rw [ih n h0, ih (n + 1) hp, ih (n - 1) hm]
    ring

private lemma qIter_even (j : ℕ) (n : ℤ) : qIter j (-n) = qIter j n := by
  induction j generalizing n with
  | zero =>
    unfold qIter
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg (neg_ne_zero.mpr hn), if_neg hn]
  | succ j ih =>
    change opP (qIter j) (-n) = opP (qIter j) n
    unfold opP opL
    have hp : qIter j (-n + 1) = qIter j (n - 1) := by
      have h := ih (n - 1)
      have heq : -(n - 1) = -n + 1 := by ring
      rwa [heq] at h
    have hm : qIter j (-n - 1) = qIter j (n + 1) := by
      have h := ih (n + 1)
      have heq : -(n + 1) = -n - 1 := by ring
      rwa [heq] at h
    rw [a1_neg, b1_neg, ih n, hp, hm]
    ring

private lemma qIter_antitone_step (j : ℕ) (d : ℕ) :
    qIter j ((d : ℤ) + 1) ≤ qIter j (d : ℤ) := by
  induction j generalizing d with
  | zero =>
    unfold qIter
    have hne : ((d : ℤ) + 1) ≠ 0 := by omega
    rw [if_neg hne]
    split_ifs <;> norm_num
  | succ j ih =>
    change opP (qIter j) ((d : ℤ) + 1) ≤ opP (qIter j) (d : ℤ)
    cases d with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      rw [opP_eq_convex (qIter j) 1, opP_eq_convex (qIter j) 0]
      have ha0 : a1 0 = 1 := by unfold a1; norm_num
      have hb0 : b1 0 = 1 := by unfold b1; norm_num
      have ha1 : a1 1 = 1 := by unfold a1; norm_num
      have hb1 : b1 1 = 2 := by unfold b1; norm_num
      have hneg : qIter j (0 - 1) = qIter j 1 := by
        simpa using qIter_even j 1
      have hd0 : qIter j 1 ≤ qIter j 0 := by simpa using ih 0
      have hd1 : qIter j 2 ≤ qIter j 1 := by
        have h := ih 1
        norm_num at h
        exact h
      rw [ha0, hb0, ha1, hb1, hneg]
      norm_num
      linarith
    | succ m =>
      set z : ℤ := ((m + 1 : ℕ) : ℤ)
      rw [opP_eq_convex (qIter j) (z + 1), opP_eq_convex (qIter j) z]
      have hz_pos : 0 < z := by omega
      have hz1_pos : 0 < z + 1 := by omega
      have haz : a1 z = 1 := by unfold a1; exact if_neg (not_lt.mpr hz_pos.le)
      have hbz : b1 z = 2 := by unfold b1; exact if_pos hz_pos
      have haz1 : a1 (z + 1) = 1 := by unfold a1; exact if_neg (not_lt.mpr hz1_pos.le)
      have hbz1 : b1 (z + 1) = 2 := by unfold b1; exact if_pos hz1_pos
      have h1 : qIter j z ≤ qIter j (z - 1) := by
        have h := ih m
        have he1 : (m : ℤ) + 1 = z := by omega
        have he2 : (m : ℤ) = z - 1 := by omega
        rwa [he1, he2] at h
      have h2 : qIter j (z + 1) ≤ qIter j z := ih (m + 1)
      have h3 : qIter j (z + 2) ≤ qIter j (z + 1) := by
        have h := ih (m + 2)
        have he1 : ((m + 2 : ℕ) : ℤ) + 1 = z + 2 := by omega
        have he2 : ((m + 2 : ℕ) : ℤ) = z + 1 := by omega
        rwa [he1, he2] at h
      have hsub : z + 1 - 1 = z := by ring
      have hadd : z + 1 + 1 = z + 2 := by ring
      rw [haz, hbz, haz1, hbz1, hsub, hadd]
      linarith

private lemma qIter_nat_le_zero (j : ℕ) (d : ℕ) : qIter j (d : ℤ) ≤ qIter j 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ ih
    have heq : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
    rw [heq]
    exact qIter_antitone_step j d

private lemma qIter_le_zero (j : ℕ) (n : ℤ) : qIter j n ≤ qIter j 0 := by
  by_cases hn : 0 ≤ n
  · have heq : ((n.natAbs : ℕ) : ℤ) = n := Int.natAbs_of_nonneg hn
    rw [← heq]
    exact qIter_nat_le_zero j n.natAbs
  · rw [← qIter_even j n]
    have hnn : 0 ≤ -n := by omega
    have heq : (((-n).natAbs : ℕ) : ℤ) = -n := Int.natAbs_of_nonneg hnn
    rw [← heq]
    exact qIter_nat_le_zero j (-n).natAbs

/-! ## Section 3: Detailed-balance invariant weight and `1 / 3 ≤ qIter j 0` -/

private noncomputable def weight (n : ℤ) : ℝ :=
  2 * (1 / 2 : ℝ) ^ n.natAbs

private lemma weight_nonneg (n : ℤ) : 0 ≤ weight n := by
  unfold weight
  positivity

private lemma detailed_balance (n : ℤ) :
    weight n * a1 n = weight (n + 1) * b1 (n + 1) := by
  unfold weight
  by_cases hn0 : 0 ≤ n
  · have ha : a1 n = 1 := by unfold a1; exact if_neg (not_lt.mpr hn0)
    have hb : b1 (n + 1) = 2 := by unfold b1; exact if_pos (by omega)
    have habs : (n + 1).natAbs = n.natAbs + 1 := by omega
    rw [ha, hb, habs, pow_succ]
    ring
  · by_cases hn1 : n = -1
    · subst hn1
      unfold a1 b1
      norm_num
    · have hneg : n < 0 := by omega
      have hneg1 : n + 1 < 0 := by omega
      have ha : a1 n = 2 := by unfold a1; exact if_pos hneg
      have hb : b1 (n + 1) = 1 := by unfold b1; exact if_neg (by omega)
      have habs : n.natAbs = (n + 1).natAbs + 1 := by omega
      rw [ha, hb, habs, pow_succ]
      ring

private noncomputable def box (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma sum_weight_opL_eq_zero {f : ℤ → ℝ} {N : ℕ}
    (hsupp : ∀ n : ℤ, N < n.natAbs → f n = 0) :
    ∑ n ∈ box (N + 1), weight n * opL f n = 0 := by
  have hexp : ∀ n : ℤ, weight n * opL f n =
      (weight (n + 1) * b1 (n + 1) * f (n + 1) - weight n * b1 n * f n) -
      (weight n * a1 n * f n - weight (n - 1) * a1 (n - 1) * f (n - 1)) := by
    intro n
    have h1 := detailed_balance n
    have h2 : weight (n - 1) * a1 (n - 1) = weight n * b1 n := by
      simpa [sub_add_cancel] using detailed_balance (n - 1)
    unfold opL
    have hmul : weight n * (a1 n * (f (n + 1) - f n) + b1 n * (f (n - 1) - f n)) =
        weight n * a1 n * f (n + 1) - weight n * a1 n * f n +
          weight n * b1 n * f (n - 1) - weight n * b1 n * f n := by ring
    rw [hmul, h1, ← h2]
    ring
  have htel : ∀ g : ℤ → ℝ,
      ∑ n ∈ box (N + 1), (g (n + 1) - g n) = g ((N : ℤ) + 2) - g (-(N : ℤ) - 1) := by
    intro g
    let emb : ℕ ↪ ℤ :=
      ⟨fun i : ℕ => -(N : ℤ) - 1 + (i : ℤ), fun i j hij => by dsimp only at hij; omega⟩
    have hrange : box (N + 1) = (Finset.range (2 * N + 3)).map emb := by
      ext z
      simp only [box, Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      constructor
      · intro hz
        refine ⟨(z + (N : ℤ) + 1).toNat, by omega, ?_⟩
        change -(N : ℤ) - 1 + (((z + (N : ℤ) + 1).toNat : ℕ) : ℤ) = z
        omega
      · rintro ⟨i, hi, rfl⟩
        change -(N + 1 : ℤ) ≤ -(N : ℤ) - 1 + (i : ℤ) ∧ -(N : ℤ) - 1 + (i : ℤ) ≤ (N + 1 : ℤ)
        omega
    rw [hrange, Finset.sum_map]
    let h : ℕ → ℝ := fun i => g (-(N : ℤ) - 1 + (i : ℤ))
    have hstep : ∀ i ∈ Finset.range (2 * N + 3),
        g (emb i + 1) - g (emb i) = h (i + 1) - h i := by
      intro i _
      change g (-(N : ℤ) - 1 + (i : ℤ) + 1) - g (-(N : ℤ) - 1 + (i : ℤ)) =
        g (-(N : ℤ) - 1 + ((i + 1 : ℕ) : ℤ)) - g (-(N : ℤ) - 1 + (i : ℤ))
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub h]
    dsimp only [h]
    have he1 : -(N : ℤ) - 1 + ((2 * N + 3 : ℕ) : ℤ) = (N : ℤ) + 2 := by push_cast; ring
    have he0 : -(N : ℤ) - 1 + ((0 : ℕ) : ℤ) = -(N : ℤ) - 1 := by simp
    rw [he1, he0]
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib]
  let g1 : ℤ → ℝ := fun n => weight n * b1 n * f n
  let g2 : ℤ → ℝ := fun n => weight (n - 1) * a1 (n - 1) * f (n - 1)
  have hs1 : ∑ n ∈ box (N + 1),
      (weight (n + 1) * b1 (n + 1) * f (n + 1) - weight n * b1 n * f n) =
      g1 ((N : ℤ) + 2) - g1 (-(N : ℤ) - 1) := htel g1
  have hs2 : ∑ n ∈ box (N + 1),
      (weight n * a1 n * f n - weight (n - 1) * a1 (n - 1) * f (n - 1)) =
      g2 ((N : ℤ) + 2) - g2 (-(N : ℤ) - 1) := by
    have ht := htel g2
    have hcongr : ∀ n ∈ box (N + 1),
        weight n * a1 n * f n - weight (n - 1) * a1 (n - 1) * f (n - 1) = g2 (n + 1) - g2 n := by
      intro n _; dsimp only [g2]; rw [add_sub_cancel_right]
    rw [Finset.sum_congr rfl hcongr, ht]
  rw [hs1, hs2]
  have hf1 : f ((N : ℤ) + 2) = 0 := hsupp _ (by omega)
  have hf2 : f (-(N : ℤ) - 1) = 0 := hsupp _ (by omega)
  have hf3 : f ((N : ℤ) + 2 - 1) = 0 := hsupp _ (by omega)
  have hf4 : f (-(N : ℤ) - 1 - 1) = 0 := hsupp _ (by omega)
  simp [g1, g2, hf1, hf2, hf3, hf4]

private lemma sum_weight_qIter (j : ℕ) :
    ∑ n ∈ box j, weight n * qIter j n = 2 := by
  induction j with
  | zero =>
    simp [box, qIter, weight]
  | succ j ih =>
    have hexpand : ∀ n : ℤ, weight n * qIter (j + 1) n =
        weight n * qIter j n + (1 / 6 : ℝ) * (weight n * opL (qIter j) n) := by
      intro n
      change weight n * (qIter j n + (1 / 6 : ℝ) * opL (qIter j) n) = _
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_weight_opL_eq_zero (qIter_eq_zero_of_lt_natAbs j), mul_zero, add_zero]
    have hsub : box j ⊆ box (j + 1) := by
      intro n hn
      simp only [box, Finset.mem_Icc] at hn ⊢
      push_cast
      omega
    rw [← Finset.sum_subset hsub]
    · exact ih
    · intro n _ hn
      simp only [box, Finset.mem_Icc] at hn
      have hgt : j < n.natAbs := by omega
      rw [qIter_eq_zero_of_lt_natAbs j n hgt, mul_zero]

private lemma sum_weight_box (N : ℕ) :
    ∑ n ∈ box N, weight n = 6 - 4 * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp [box, weight]
    norm_num
  | succ N ih =>
    have hpos_not : ((N + 1 : ℕ) : ℤ) ∉ box N := by
      simp only [box, Finset.mem_Icc]; omega
    have hneg_not : -((N + 1 : ℕ) : ℤ) ∉ insert ((N + 1 : ℕ) : ℤ) (box N) := by
      simp only [Finset.mem_insert, box, Finset.mem_Icc]; omega
    have hbox : box (N + 1) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (box N)) := by
      ext z
      simp only [box, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hbox, Finset.sum_insert hneg_not, Finset.sum_insert hpos_not, ih]
    have hwp : weight ((N + 1 : ℕ) : ℤ) = 2 * (1 / 2 : ℝ) ^ (N + 1) := by
      unfold weight; congr 2
    have hwn : weight (-((N + 1 : ℕ) : ℤ)) = 2 * (1 / 2 : ℝ) ^ (N + 1) := by
      unfold weight; rw [Int.natAbs_neg]; congr 2
    rw [hwp, hwn, pow_succ]
    ring

private lemma one_third_le_qIter_zero (j : ℕ) : (1 / 3 : ℝ) ≤ qIter j 0 := by
  have hmass := sum_weight_qIter j
  have hle : ∑ n ∈ box j, weight n * qIter j n ≤ (∑ n ∈ box j, weight n) * qIter j 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (qIter_le_zero j n) (weight_nonneg n)
  have hbox_le : ∑ n ∈ box j, weight n ≤ 6 := by
    rw [sum_weight_box j]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith
  have hq0 : 0 ≤ qIter j 0 := (qIter_bounds j 0).1
  have h6 : (∑ n ∈ box j, weight n) * qIter j 0 ≤ 6 * qIter j 0 :=
    mul_le_mul_of_nonneg_right hbox_le hq0
  linarith

/-! ## Section 4: Term-by-term differentiation of bounded exponential series -/

private noncomputable def expTerm (j : ℕ) (s : ℝ) : ℝ :=
  s ^ j / (j.factorial : ℝ)

private lemma abs_expTerm_le {s R : ℝ} (hs : |s| ≤ R) (j : ℕ) :
    |expTerm j s| ≤ R ^ j / (j.factorial : ℝ) := by
  unfold expTerm
  have hpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  rw [abs_div, abs_pow, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs j) hpos.le

private lemma pow_taylor_second (m : ℕ) {t h R : ℝ} (ht : |t| ≤ R) (hth : |t + h| ≤ R)
    (hR : 0 ≤ R) :
    |(t + h) ^ (m + 1) - t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * t ^ m * h| ≤
      ((m + 1 : ℕ) : ℝ) * (m : ℝ) * R ^ (m - 1) * |h| ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hid : (t + h) ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * t ^ (k + 1) * h =
        (t + h) * ((t + h) ^ (k + 1) - t ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * t ^ k * h) +
          ((k + 1 : ℕ) : ℝ) * t ^ k * h ^ 2 := by
      push_cast; ring
    rw [hid]
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Nat.cast_one, pow_zero, mul_one, Nat.cast_ofNat]
      have hz : (t + h) ^ 1 - t ^ 1 - 1 * h = 0 := by ring
      have h1 : |1 * h ^ 2| = |h| ^ 2 := by rw [one_mul, abs_pow]
      rw [hz, mul_zero, zero_add, h1]
      norm_num
      nlinarith [sq_nonneg |h|]
    | succ r =>
      have h1 : |(t + h) * ((t + h) ^ (r + 2) - t ^ (r + 2) -
            ((r + 2 : ℕ) : ℝ) * t ^ (r + 1) * h)| ≤
          ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * R ^ (r + 1) * |h| ^ 2 := by
        rw [abs_mul]
        have hih : |(t + h) ^ (r + 2) - t ^ (r + 2) - ((r + 2 : ℕ) : ℝ) * t ^ (r + 1) * h| ≤
            ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * R ^ r * |h| ^ 2 := by
          simpa only [Nat.add_sub_cancel] using ih
        calc
          |t + h| * |(t + h) ^ (r + 2) - t ^ (r + 2) - ((r + 2 : ℕ) : ℝ) * t ^ (r + 1) * h|
            ≤ R * (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * R ^ r * |h| ^ 2) :=
              mul_le_mul hth hih (abs_nonneg _) hR
          _ = ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * R ^ (r + 1) * |h| ^ 2 := by
              rw [pow_succ]; ring
      have h2 : |((r + 2 : ℕ) : ℝ) * t ^ (r + 1) * h ^ 2| ≤
          ((r + 2 : ℕ) : ℝ) * R ^ (r + 1) * |h| ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht (r + 1))
            (Nat.cast_nonneg _))
          (sq_nonneg |h|)
      have htri := abs_add_le
        ((t + h) * ((t + h) ^ (r + 2) - t ^ (r + 2) - ((r + 2 : ℕ) : ℝ) * t ^ (r + 1) * h))
        (((r + 2 : ℕ) : ℝ) * t ^ (r + 1) * h ^ 2)
      have hsum : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * R ^ (r + 1) * |h| ^ 2 +
            ((r + 2 : ℕ) : ℝ) * R ^ (r + 1) * |h| ^ 2 ≤
          ((r + 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) * R ^ (r + 1) * |h| ^ 2 := by
        have hfac : ((r + 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) -
            (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) + ((r + 2 : ℕ) : ℝ)) =
            ((r + 2 : ℕ) : ℝ) := by push_cast; ring
        have hnn : 0 ≤ R ^ (r + 1) * |h| ^ 2 := by positivity
        nlinarith [show (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) from Nat.cast_nonneg _]
      simpa only [Nat.add_sub_cancel] using le_trans htri (le_trans (add_le_add h1 h2) hsum)

private noncomputable def slopeMaj (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (|t| + 1) ^ k / (k.factorial : ℝ)

private lemma expTerm_slope_bound (m : ℕ) {t h : ℝ} (hh0 : h ≠ 0) (hh1 : |h| ≤ 1) :
    |(expTerm (m + 1) (t + h) - expTerm (m + 1) t) / h - expTerm m t| ≤
      slopeMaj t m * |h| := by
  cases m with
  | zero =>
    unfold expTerm slopeMaj
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_zero,
      Nat.factorial_zero, zero_mul]
    have heq : (t + h - t) / h - 1 = 0 := by field_simp [hh0]; ring
    rw [heq, abs_zero]
  | succ k =>
    set R : ℝ := |t| + 1
    have ht : |t| ≤ R := by dsimp only [R]; linarith
    have hth : |t + h| ≤ R := le_trans (abs_add_le t h) (by dsimp only [R]; linarith)
    have hR : 0 ≤ R := le_trans (abs_nonneg t) ht
    have hpt := pow_taylor_second (k + 1) ht hth hR
    simp only [Nat.add_sub_cancel] at hpt
    have hrew : (expTerm (k + 2) (t + h) - expTerm (k + 2) t) / h - expTerm (k + 1) t =
        ((t + h) ^ (k + 2) - t ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * t ^ (k + 1) * h) /
          (((k + 2).factorial : ℝ) * h) := by
      unfold expTerm
      have hf : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfk : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hf]
      field_simp [hh0, hfk, hk2]
    have hfp : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 2))
    have hden : |((k + 2).factorial : ℝ) * h| = ((k + 2).factorial : ℝ) * |h| := by
      rw [abs_mul, abs_of_pos hfp]
    rw [hrew, abs_div, hden]
    have hpos : 0 < ((k + 2).factorial : ℝ) * |h| := mul_pos hfp (abs_pos.mpr hh0)
    rw [div_le_iff₀ hpos]
    have hfac : ((k + 2).factorial : ℝ) =
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      ring
    have hrhs : slopeMaj t (k + 1) * |h| * (((k + 2).factorial : ℝ) * |h|) =
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * R ^ k * |h| ^ 2 := by
      dsimp only [slopeMaj]
      rw [hfac]
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfk]
      rfl
    rwa [hrhs]

private lemma summable_expSeries {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ 1) (s : ℝ) :
    Summable (fun j : ℕ => expTerm j s * c j) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |s|) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |expTerm j s| * |c j| ≤ (|s| ^ j / (j.factorial : ℝ)) * 1 :=
      mul_le_mul (abs_expTerm_le le_rfl j) (hc j) (abs_nonneg _) (by positivity)
    _ = |s| ^ j / (j.factorial : ℝ) := mul_one _

private lemma summable_slopeMaj (t : ℝ) : Summable (slopeMaj t) := by
  rw [← summable_nat_add_iff 1]
  exact Real.summable_pow_div_factorial (|t| + 1)

private lemma slopeMaj_nonneg (t : ℝ) (m : ℕ) : 0 ≤ slopeMaj t m := by
  cases m with
  | zero => simp [slopeMaj]
  | succ k => dsimp only [slopeMaj]; positivity

private lemma expSeries_sub_eq {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ 1) (t h : ℝ) :
    (∑' j : ℕ, expTerm j (t + h) * c j) - (∑' j : ℕ, expTerm j t * c j) =
      ∑' m : ℕ, (expTerm (m + 1) (t + h) - expTerm (m + 1) t) * c (m + 1) := by
  have hs1 := summable_expSeries hc (t + h)
  have hs0 := summable_expSeries hc t
  rw [← hs1.tsum_sub hs0, (hs1.sub hs0).tsum_eq_zero_add]
  have hz : expTerm 0 (t + h) * c 0 - expTerm 0 t * c 0 = 0 := by simp [expTerm]
  rw [hz, zero_add]
  exact tsum_congr fun m => (sub_mul _ _ _).symm

private lemma expSeries_slope_bound {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ 1) (t : ℝ)
    {h : ℝ} (hh0 : h ≠ 0) (hh1 : |h| ≤ 1) :
    |h⁻¹ * ((∑' j : ℕ, expTerm j (t + h) * c j) - (∑' j : ℕ, expTerm j t * c j)) -
      (∑' j : ℕ, expTerm j t * c (j + 1))| ≤ (∑' m : ℕ, slopeMaj t m) * |h| := by
  have hM_sum := summable_slopeMaj t
  have hs1 := (summable_nat_add_iff 1).mpr (summable_expSeries hc (t + h))
  have hs0 := (summable_nat_add_iff 1).mpr (summable_expSeries hc t)
  have hsd := summable_expSeries (fun j => hc (j + 1)) t
  have hdiff_sum : Summable (fun m : ℕ =>
      h⁻¹ * ((expTerm (m + 1) (t + h) - expTerm (m + 1) t) * c (m + 1))) := by
    have hsub : Summable (fun m : ℕ =>
        (expTerm (m + 1) (t + h) - expTerm (m + 1) t) * c (m + 1)) :=
      (hs1.sub hs0).congr fun m => (sub_mul _ _ _).symm
    exact hsub.mul_left h⁻¹
  rw [expSeries_sub_eq hc t h, ← tsum_mul_left, ← hdiff_sum.tsum_sub hsd]
  let term : ℕ → ℝ := fun m =>
    h⁻¹ * ((expTerm (m + 1) (t + h) - expTerm (m + 1) t) * c (m + 1)) -
      expTerm m t * c (m + 1)
  have hterm_le : ∀ m : ℕ, |term m| ≤ slopeMaj t m * |h| := by
    intro m
    have hrew : term m =
        ((expTerm (m + 1) (t + h) - expTerm (m + 1) t) / h - expTerm m t) * c (m + 1) := by
      dsimp only [term, div_eq_mul_inv]; ring
    rw [hrew, abs_mul]
    have hsb : |(expTerm (m + 1) (t + h) - expTerm (m + 1) t) / h - expTerm m t| ≤
        slopeMaj t m * |h| := by
      cases m with
      | zero => simpa only [slopeMaj] using expTerm_slope_bound 0 hh0 hh1
      | succ k => simpa only [slopeMaj] using expTerm_slope_bound (k + 1) hh0 hh1
    exact le_trans
      (mul_le_mul hsb (hc (m + 1)) (abs_nonneg _)
        (mul_nonneg (slopeMaj_nonneg t m) (abs_nonneg h)))
      (mul_one _).le
  have hMr := hM_sum.mul_right |h|
  have hnorm_sum : Summable (fun m : ℕ => ‖term m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => by rw [Real.norm_eq_abs]; exact hterm_le m) hMr
  have h1 : ‖∑' m : ℕ, term m‖ ≤ ∑' m : ℕ, ‖term m‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  rw [Real.norm_eq_abs] at h1
  have h2 : (∑' m : ℕ, ‖term m‖) ≤ (∑' m : ℕ, slopeMaj t m) * |h| := by
    rw [← tsum_mul_right]
    exact Summable.tsum_le_tsum
      (fun m => by rw [Real.norm_eq_abs]; exact hterm_le m) hnorm_sum hMr
  exact le_trans h1 h2

private lemma hasDerivAt_expSeries {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' j : ℕ, expTerm j s * c j)
      (∑' j : ℕ, expTerm j t * c (j + 1)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  let C : ℝ := ∑' m : ℕ, slopeMaj t m
  have htend : Tendsto (fun h : ℝ => C * |h|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hc0 : Continuous (fun h : ℝ => C * |h|) := continuous_const.mul continuous_abs
    have h0 : Tendsto (fun h : ℝ => C * |h|) (nhds (0 : ℝ)) (nhds (C * |(0 : ℝ)|)) :=
      hc0.tendsto 0
    simp only [abs_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ htend
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh hne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
  simpa only [smul_eq_mul, Real.norm_eq_abs] using expSeries_slope_bound hc t hne hh.le

private lemma tsum_expTerm (x : ℝ) : (∑' j : ℕ, expTerm j x) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rfl

/-! ## Section 5: Global 1D and 2D semigroup solutions and failure of decay -/

private noncomputable def gSol (t : ℝ) (n : ℤ) : ℝ :=
  ∑' j : ℕ, expTerm j (6 * t) * qIter j n

private noncomputable def vSol (t : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-6 * t) * gSol t n

private lemma hasDerivAt_gSol (t : ℝ) (n : ℤ) :
    HasDerivAt (fun s : ℝ => gSol s n) (6 * gSol t n + opL (gSol t) n) t := by
  have hcomp : HasDerivAt (fun s : ℝ => gSol s n)
      ((∑' j : ℕ, expTerm j (6 * t) * qIter (j + 1) n) * 6) t := by
    have h1 := hasDerivAt_expSeries (fun j => qIter_abs_le_one j n) (6 * t)
    have h2 : HasDerivAt (fun s : ℝ => 6 * s) 6 t := by
      simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
    exact h1.comp t h2
  refine hcomp.congr_deriv ?_
  have hs0 := summable_expSeries (fun j => qIter_abs_le_one j n) (6 * t)
  have hsp := summable_expSeries (fun j => qIter_abs_le_one j (n + 1)) (6 * t)
  have hsm := summable_expSeries (fun j => qIter_abs_le_one j (n - 1)) (6 * t)
  have hstep : ∀ j : ℕ, expTerm j (6 * t) * qIter (j + 1) n =
      expTerm j (6 * t) * qIter j n +
        (a1 n / 6) * (expTerm j (6 * t) * qIter j (n + 1) - expTerm j (6 * t) * qIter j n) +
        (b1 n / 6) * (expTerm j (6 * t) * qIter j (n - 1) - expTerm j (6 * t) * qIter j n) := by
    intro j
    change expTerm j (6 * t) * opP (qIter j) n = _
    unfold opP opL
    ring
  simp_rw [hstep]
  have hsA := (hsp.sub hs0).mul_left (a1 n / 6)
  have hsB := (hsm.sub hs0).mul_left (b1 n / 6)
  rw [(hs0.add hsA).tsum_add hsB, hs0.tsum_add hsA, tsum_mul_left, tsum_mul_left,
    hsp.tsum_sub hs0, hsm.tsum_sub hs0]
  unfold gSol opL
  ring

private lemma hasDerivAt_vSol (t : ℝ) (n : ℤ) :
    HasDerivAt (fun s : ℝ => vSol s n) (opL (vSol t) n) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-6 * s)) (Real.exp (-6 * t) * (-6)) t := by
    have hlin : HasDerivAt (fun s : ℝ => -6 * s) (-6) t := by
      simpa using (hasDerivAt_id t).const_mul (-6 : ℝ)
    exact (Real.hasDerivAt_exp (-6 * t)).comp t hlin
  have hprod := hexp.mul (hasDerivAt_gSol t n)
  refine hprod.congr_deriv ?_
  unfold vSol opL
  ring

private lemma vSol_zero (n : ℤ) : vSol 0 n = if n = 0 then 1 else 0 := by
  unfold vSol gSol
  simp only [mul_zero, Real.exp_zero, one_mul]
  have hs := summable_expSeries (fun j => qIter_abs_le_one j n) 0
  rw [hs.tsum_eq_zero_add]
  have htail : (∑' m : ℕ, expTerm (m + 1) 0 * qIter (m + 1) n) = 0 := by
    simp [expTerm]
  rw [htail, add_zero]
  simp [expTerm, qIter]

private lemma vSol_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    0 ≤ vSol t n ∧ vSol t n ≤ 1 := by
  have hs := summable_expSeries (fun j => qIter_abs_le_one j n) (6 * t)
  have he : Summable (fun j : ℕ => expTerm j (6 * t)) :=
    Real.summable_pow_div_factorial (6 * t)
  have het_nn : ∀ j : ℕ, 0 ≤ expTerm j (6 * t) := by
    intro j; unfold expTerm; positivity
  have hg_nn : 0 ≤ gSol t n :=
    tsum_nonneg fun j => mul_nonneg (het_nn j) (qIter_bounds j n).1
  have hg_le : gSol t n ≤ Real.exp (6 * t) := by
    rw [← tsum_expTerm (6 * t)]
    exact Summable.tsum_le_tsum
      (fun j => mul_le_of_le_one_right (het_nn j) (qIter_bounds j n).2) hs he
  unfold vSol
  constructor
  · exact mul_nonneg (Real.exp_nonneg _) hg_nn
  · calc
      Real.exp (-6 * t) * gSol t n ≤ Real.exp (-6 * t) * Real.exp (6 * t) :=
        mul_le_mul_of_nonneg_left hg_le (Real.exp_nonneg _)
      _ = Real.exp (-6 * t + 6 * t) := (Real.exp_add _ _).symm
      _ = 1 := by ring_nf; exact Real.exp_zero

private lemma one_third_le_vSol_zero {t : ℝ} (ht : 0 ≤ t) :
    (1 / 3 : ℝ) ≤ vSol t 0 := by
  have hs := summable_expSeries (fun j => qIter_abs_le_one j 0) (6 * t)
  have he : Summable (fun j : ℕ => expTerm j (6 * t)) :=
    Real.summable_pow_div_factorial (6 * t)
  have het_nn : ∀ j : ℕ, 0 ≤ expTerm j (6 * t) := by
    intro j; unfold expTerm; positivity
  have hg_ge : (1 / 3 : ℝ) * Real.exp (6 * t) ≤ gSol t 0 := by
    rw [← tsum_expTerm (6 * t), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_) (he.mul_left (1 / 3 : ℝ)) hs
    rw [mul_comm (1 / 3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (one_third_le_qIter_zero j) (het_nn j)
  unfold vSol
  calc
    (1 / 3 : ℝ) = (1 / 3 : ℝ) * (Real.exp (-6 * t) * Real.exp (6 * t)) := by
      rw [← Real.exp_add]
      have hz : -6 * t + 6 * t = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
    _ = Real.exp (-6 * t) * ((1 / 3 : ℝ) * Real.exp (6 * t)) := by ring
    _ ≤ Real.exp (-6 * t) * gSol t 0 :=
      mul_le_mul_of_nonneg_left hg_ge (Real.exp_nonneg _)

private noncomputable def uSol (t : ℝ) (n k : ℤ) : ℝ :=
  vSol t n * vSol t k

private lemma isBoundedSolution_uSol : IsBoundedSolution inwardCoeffs uSol := by
  refine ⟨⟨1, fun t ht n k => ?_⟩, fun t _ n k => ?_⟩
  · have hn := vSol_bounds ht n
    have hk := vSol_bounds ht k
    unfold uSol
    rw [abs_of_nonneg (mul_nonneg hn.1 hk.1)]
    exact mul_le_one₀ hn.2 hk.1 hk.2
  · have hd := (hasDerivAt_vSol t n).mul (hasDerivAt_vSol t k)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    unfold latticeRHS inwardCoeffs uSol opL
    ring

private lemma inL1_uSol_zero : InL1 (uSol 0) := by
  refine summable_of_ne_finset_zero (s := ({(0, 0)} : Finset (ℤ × ℤ))) fun p hp => ?_
  rw [Finset.mem_singleton] at hp
  unfold uSol
  rw [vSol_zero p.1, vSol_zero p.2]
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    simp [h1, h2]
  · simp [h1]

private lemma one_ninth_le_uSol_origin {t : ℝ} (ht : 0 ≤ t) :
    (1 / 9 : ℝ) ≤ uSol t 0 0 := by
  unfold uSol
  have hv := one_third_le_vSol_zero ht
  nlinarith

private lemma not_tendsto_uSol_origin :
    ¬ Tendsto (fun t : ℝ => uSol t 0 0) atTop (nhds 0) := by
  intro htend
  have hmem : Iio (1 / 9 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by norm_num)
  have hev := htend.eventually hmem
  rw [eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  let t0 : ℝ := max T 0
  have hlt : uSol t0 0 0 < 1 / 9 := hT t0 (le_max_left T 0)
  have hge : (1 / 9 : ℝ) ≤ uSol t0 0 0 := one_ninth_le_uSol_origin (le_max_right T 0)
  linarith

end Mo73437Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73437.main) := by
  intro hmain
  exact Mo73437Proof.not_tendsto_uSol_origin
    (hmain Mo73437Proof.inwardCoeffs Mo73437Proof.uSol
      Mo73437Proof.isUniformlyParabolic_inward
      Mo73437Proof.isBoundedSolution_uSol
      Mo73437Proof.inL1_uSol_zero 0 0)
