import OMAStatements.S_mo_139101

/-!
# Proof of MathOverflow 139101

For a locally compact Hausdorff topological group `G`, we prove that the norm-continuous unitary
representations of `G` separate points if and only if `G` is residually SIN, and exhibit an
explicit locally compact Hausdorff group whose norm-continuous unitary representations separate
points yet which is not a SIN group.

- **Part A (Forward direction)**: Any locally compact Hausdorff group admitting a faithful
  norm-continuous unitary representation into `B(H)` is a SIN group, proved self-contained via
  no-small-subgroups in Banach algebras, the Trotter product formula, finite-dimensionality of the
  Lie subspace (Riesz's lemma), the Banach inverse function theorem (Cartan's local exponential
  chart), and a connected-component argument.
- **Part B (Converse direction)**: Every non-identity element of a locally compact Hausdorff SIN
  group is separated from `1` by a norm-continuous unitary representation, proved via a
  Kakutani–Kodaira reduction to a σ-compact second-countable open normal subgroup, Haar-measure
  central convolution `T`, continuous functional calculus spectral cutoff of `T^2`, and diagonal
  `ℓ²`-induction from the open normal subgroup.
- **Part C (Strictness)**: The restricted direct product `∏'_{n : ℕ} (S₃, K₃)` (with `K₃ ≅ C₂`
  non-normal in `S₃`) is locally compact Hausdorff, has point-separating locally constant
  finite-dimensional unitary representations, and is not a SIN group.
-/

namespace OMA.S_mo_139101.Proof

open OMA.S_mo_139101

universe u v

namespace PartA

open Filter Topology Metric

/-! ### Section 1: Elementary Banach-algebra exponential & No Small Subgroups -/

section BanachExp

variable {A : Type*} [NormedRing A]

/-- No small subgroups in a normed ring: if `‖a ^ n - 1‖ < 1/2` for all `n`, then `a = 1`. -/
lemma eq_one_of_norm_pow_sub_one_lt_half [NormedAlgebra ℝ A] {a : A}
    (h : ∀ n : ℕ, ‖a ^ n - 1‖ < (1 : ℝ) / 2) : a = 1 := by
  set b : A := a - 1
  have htele_all : ∀ k : ℕ, b * (∑ j ∈ Finset.range k, a ^ j) = a ^ k - 1 := by
    intro k
    induction k with
    | zero => simp [b]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [b, sub_mul, one_mul, pow_succ']
      abel
  have hzero : ‖b‖ = 0 := by
    by_contra hne
    have hbpos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖b‖)
    have hmul : 1 < (n : ℝ) * ‖b‖ := (div_lt_iff₀ hbpos).mp hn
    have htele := htele_all n
    set S : A := ∑ k ∈ Finset.range n, (a ^ k - 1)
    have hsplit : ∑ k ∈ Finset.range n, a ^ k = (n : ℕ) • (1 : A) + S := by
      simp only [S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, add_sub_cancel]
    have hS : ‖S‖ ≤ (n : ℝ) * ((1 : ℝ) / 2) := by
      calc ‖S‖ ≤ ∑ k ∈ Finset.range n, ‖a ^ k - 1‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range n, ((1 : ℝ) / 2) :=
            Finset.sum_le_sum fun k _ => le_of_lt (h k)
        _ = (n : ℝ) * ((1 : ℝ) / 2) := by simp
    have hnb : (n : ℝ) * ‖b‖ = ‖b * ((n : ℕ) • (1 : A))‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ n (1 : A), mul_smul_comm, mul_one, norm_smul,
        Real.norm_natCast]
    have hbound : (n : ℝ) * ‖b‖ < (1 : ℝ) / 2 + (n : ℝ) * ((1 : ℝ) / 2) * ‖b‖ := by
      rw [hnb]
      have heq : b * ((n : ℕ) • (1 : A)) = (a ^ n - 1) - b * S := by
        rw [← htele, hsplit, mul_add]; abel
      rw [heq]
      have h1 : ‖(a ^ n - 1) - b * S‖ ≤ ‖a ^ n - 1‖ + ‖b * S‖ := norm_sub_le _ _
      have h2 : ‖a ^ n - 1‖ + ‖b * S‖ < (1 : ℝ) / 2 + ‖b‖ * ‖S‖ :=
        add_lt_add_of_lt_of_le (h n) (norm_mul_le b S)
      have h3 : ‖b‖ * ‖S‖ ≤ ‖b‖ * ((n : ℝ) * ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hS (norm_nonneg b)
      linarith
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

lemma norm_pow_sub_pow_le {x y : A} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ∀ n : ℕ, 1 ≤ n → ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖x - y‖ := by
  intro n hn
  have hR : 0 ≤ R := le_trans (norm_nonneg x) hx
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_pos k
      have hsplit : x ^ (k + 2) - y ^ (k + 2) =
          (x - y) * x ^ (k + 1) + y * (x ^ (k + 1) - y ^ (k + 1)) := by
        simp only [pow_succ', sub_mul, mul_sub]; abel
      rw [hsplit]
      have hpowx : ‖x ^ (k + 1)‖ ≤ R ^ (k + 1) :=
        le_trans (norm_pow_le' x (Nat.succ_pos k)) (pow_le_pow_left₀ (norm_nonneg x) hx _)
      calc ‖(x - y) * x ^ (k + 1) + y * (x ^ (k + 1) - y ^ (k + 1))‖
          ≤ ‖(x - y) * x ^ (k + 1)‖ + ‖y * (x ^ (k + 1) - y ^ (k + 1))‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ * ‖x ^ (k + 1)‖ + ‖y‖ * ‖x ^ (k + 1) - y ^ (k + 1)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖x - y‖ * R ^ (k + 1) + R * (((k + 1 : ℕ) : ℝ) * R ^ k * ‖x - y‖) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hpowx (norm_nonneg _))
              (mul_le_mul hy (ih hk) (norm_nonneg _) hR)
        _ = ((k + 2 : ℕ) : ℝ) * R ^ (k + 1) * ‖x - y‖ := by
            push_cast; rw [pow_succ']; ring

lemma summable_exp_term [NormedAlgebra ℝ A] [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (x : A) :
    Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    inv_mul_eq_div]
  gcongr
  cases n with
  | zero => simpa using h1
  | succ k => exact norm_pow_le' x (Nat.succ_pos k)

lemma real_exp_sub_one_eq_tsum (r : ℝ) :
    Real.exp r - 1 = ∑' n : ℕ, r ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  rw [(Real.summable_pow_div_factorial r).tsum_eq_zero_add]
  simp

lemma norm_exp_sub_one_le [NormedAlgebra ℝ A] [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (x : A) :
    ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have hs := summable_exp_term h1 x
  have hexp : NormedSpace.exp x = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x ^ n := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  have hsub : NormedSpace.exp x - 1 =
      ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1) := by
    rw [hexp, hs.tsum_eq_zero_add]; simp
  rw [hsub, real_exp_sub_one_eq_tsum]
  have hr1 : Summable (fun n : ℕ => ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖x‖)
  have hle : ∀ n : ℕ, ‖((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1)‖ ≤
      ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := fun n => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_le' x (Nat.succ_pos n)) (Nat.cast_nonneg _)
  have hs1n : Summable (fun n : ℕ => ‖((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hr1
  exact le_trans (norm_tsum_le_tsum_norm hs1n) (hs1n.tsum_le_tsum hle hr1)

lemma norm_exp_le [NormedAlgebra ℝ A] [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have h := norm_exp_sub_one_le h1 x
  calc ‖NormedSpace.exp x‖ = ‖(NormedSpace.exp x - 1) + 1‖ := by abel_nf
    _ ≤ ‖NormedSpace.exp x - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ (Real.exp ‖x‖ - 1) + 1 := add_le_add h h1
    _ = Real.exp ‖x‖ := by ring

lemma norm_exp_sub_one_sub_le [NormedAlgebra ℝ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1) (x : A) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hs := summable_exp_term h1 x
  have hexp : NormedSpace.exp x = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x ^ n := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  have hs1 : Summable (fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hsub : NormedSpace.exp x - 1 - x =
      ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2) := by
    rw [hexp, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    have h0 : ((Nat.factorial 0 : ℝ)⁻¹) • x ^ 0 = 1 := by simp
    have h1' : ((Nat.factorial (0 + 1) : ℝ)⁻¹) • x ^ (0 + 1) = x := by simp
    rw [h0, h1']
    have hshift : (∑' b : ℕ, (((b + 1 + 1).factorial : ℝ)⁻¹) • x ^ (b + 1 + 1)) =
        ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2) := rfl
    rw [hshift]
    abel
  rw [hsub]
  have hreal : ‖x‖ ^ 2 * Real.exp ‖x‖ =
      ∑' n : ℕ, ‖x‖ ^ 2 * (‖x‖ ^ n / (n.factorial : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    rw [tsum_mul_left]
  rw [hreal]
  have hr2 : Summable (fun n : ℕ => ‖x‖ ^ 2 * (‖x‖ ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖x‖).mul_left _
  have hle : ∀ n : ℕ, ‖((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2)‖ ≤
      ‖x‖ ^ 2 * (‖x‖ ^ n / (n.factorial : ℝ)) := fun n => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      inv_mul_eq_div]
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hpow : ‖x ^ (n + 2)‖ ≤ ‖x‖ ^ (n + 2) := norm_pow_le' x (by omega)
    calc ‖x ^ (n + 2)‖ / ((n + 2).factorial : ℝ)
        ≤ ‖x‖ ^ (n + 2) / ((n + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ ≤ ‖x‖ ^ (n + 2) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg x) _)
            (Nat.cast_pos.mpr (Nat.factorial_pos n)) hfac
      _ = ‖x‖ ^ 2 * (‖x‖ ^ n / (n.factorial : ℝ)) := by
          rw [pow_add, mul_div_assoc]; ring
  have hs2n : Summable (fun n : ℕ => ‖((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hr2
  exact le_trans (norm_tsum_le_tsum_norm hs2n) (hs2n.tsum_le_tsum hle hr2)

lemma norm_exp_sub_exp_sub_le [NormedAlgebra ℝ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1) {x y : A} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(NormedSpace.exp x - NormedSpace.exp y) - (x - y)‖ ≤
      (Real.exp R - 1) * ‖x - y‖ := by
  have hsx := summable_exp_term h1 x
  have hsy := summable_exp_term h1 y
  have hsd : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (x ^ n - y ^ n)) := by
    simpa [smul_sub] using hsx.sub hsy
  have hsd1 := (summable_nat_add_iff 1).mpr hsd
  have hexp_diff : (NormedSpace.exp x - NormedSpace.exp y) - (x - y) =
      ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • (x ^ (n + 2) - y ^ (n + 2)) := by
    rw [NormedSpace.exp_eq_tsum ℝ, ← hsx.tsum_sub hsy]
    have hfun : (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n - ((n.factorial : ℝ)⁻¹) • y ^ n) =
        (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (x ^ n - y ^ n)) := by
      ext n; rw [smul_sub]
    rw [hfun, hsd.tsum_eq_zero_add, hsd1.tsum_eq_zero_add]
    have h0 : ((Nat.factorial 0 : ℝ)⁻¹) • (x ^ 0 - y ^ 0) = 0 := by simp
    have h1' : ((Nat.factorial (0 + 1) : ℝ)⁻¹) • (x ^ (0 + 1) - y ^ (0 + 1)) = x - y := by simp
    rw [h0, h1', zero_add]
    have hshift :
        (∑' b : ℕ, (((b + 1 + 1).factorial : ℝ)⁻¹) • (x ^ (b + 1 + 1) - y ^ (b + 1 + 1))) =
        ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • (x ^ (n + 2) - y ^ (n + 2)) := rfl
    rw [hshift]
    abel
  rw [hexp_diff, real_exp_sub_one_eq_tsum, ← tsum_mul_right]
  have hr : Summable (fun n : ℕ => (R ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖x - y‖) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial R)).mul_right _
  have hle : ∀ n : ℕ, ‖(((n + 2).factorial : ℝ)⁻¹) • (x ^ (n + 2) - y ^ (n + 2))‖ ≤
      (R ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖x - y‖ := fun n => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      inv_mul_eq_div]
    have hstep := norm_pow_sub_pow_le hx hy (n + 2) (by omega)
    have hfac : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (n + 1)
    calc ‖x ^ (n + 2) - y ^ (n + 2)‖ / ((n + 2).factorial : ℝ)
        ≤ (((n + 2 : ℕ) : ℝ) * R ^ (n + 1) * ‖x - y‖) / ((n + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right hstep (Nat.cast_nonneg _)
      _ = (R ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖x - y‖ := by
          rw [hfac]
          have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  have hsd2n :
      Summable (fun n : ℕ => ‖(((n + 2).factorial : ℝ)⁻¹) • (x ^ (n + 2) - y ^ (n + 2))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hr
  exact le_trans (norm_tsum_le_tsum_norm hsd2n) (hsd2n.tsum_le_tsum hle hr)

lemma continuous_exp_of_norm_one_le [NormedAlgebra ℝ A] [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) :
    Continuous (NormedSpace.exp : A → A) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R : ℝ := ‖x‖ + 1
  have hRpos : 0 < Real.exp R := Real.exp_pos R
  refine ⟨min 1 (ε / Real.exp R), lt_min one_pos (div_pos hε hRpos), fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyR : ‖y‖ ≤ R := by
    calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := by linarith
      _ = R := by ring
  have hxR : ‖x‖ ≤ R := by simp [R]
  have hbound := norm_exp_sub_exp_sub_le h1 hyR hxR
  calc ‖NormedSpace.exp y - NormedSpace.exp x‖
      = ‖((NormedSpace.exp y - NormedSpace.exp x) - (y - x)) + (y - x)‖ := by abel_nf
    _ ≤ ‖(NormedSpace.exp y - NormedSpace.exp x) - (y - x)‖ + ‖y - x‖ := norm_add_le _ _
    _ ≤ (Real.exp R - 1) * ‖y - x‖ + ‖y - x‖ := add_le_add hbound le_rfl
    _ = Real.exp R * ‖y - x‖ := by ring
    _ < Real.exp R * (ε / Real.exp R) := by
        gcongr
        exact lt_of_lt_of_le hy (min_le_right _ _)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hRpos)

lemma hasStrictFDerivAt_exp_zero_of_norm_one_le [NormedAlgebra ℝ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1) :
    HasStrictFDerivAt (NormedSpace.exp : A → A)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := Real.log (1 + c)
  have hδpos : 0 < δ := Real.log_pos (by linarith)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδpos, fun p hp => ?_⟩
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right] at hp
  set R : ℝ := max ‖p.1‖ ‖p.2‖
  have hRδ : R ≤ δ := le_of_lt (max_lt (lt_of_le_of_lt (le_max_left _ _) hp)
    (lt_of_le_of_lt (le_max_right _ _) hp))
  have hexpR : Real.exp R - 1 ≤ c := by
    calc Real.exp R - 1 ≤ Real.exp δ - 1 := by gcongr
      _ = (1 + c) - 1 := by rw [Real.exp_log (by linarith)]
      _ = c := by ring
  have hb := norm_exp_sub_exp_sub_le h1 (le_max_left ‖p.1‖ ‖p.2‖) (le_max_right ‖p.1‖ ‖p.2‖)
  simpa using le_trans hb (mul_le_mul_of_nonneg_right hexpR (norm_nonneg _))

lemma norm_exp_mul_exp_pow_sub_one_le [NormedAlgebra ℝ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1) (a b : A) (j : ℕ) :
    ‖(NormedSpace.exp a * NormedSpace.exp b) ^ j - 1‖ ≤
      Real.exp ((j : ℝ) * (‖a‖ + ‖b‖)) - 1 := by
  set u := NormedSpace.exp a * NormedSpace.exp b
  have hu : ‖u - 1‖ ≤ Real.exp (‖a‖ + ‖b‖) - 1 := by
    have hsplit : u - 1 = (NormedSpace.exp a - 1) * (NormedSpace.exp b - 1) +
        (NormedSpace.exp a - 1) + (NormedSpace.exp b - 1) := by
      simp only [u, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [hsplit]
    have ha := norm_exp_sub_one_le h1 a
    have hb := norm_exp_sub_one_le h1 b
    have htri : ‖(NormedSpace.exp a - 1) * (NormedSpace.exp b - 1) +
        (NormedSpace.exp a - 1) + (NormedSpace.exp b - 1)‖ ≤
        ‖NormedSpace.exp a - 1‖ * ‖NormedSpace.exp b - 1‖ +
        ‖NormedSpace.exp a - 1‖ + ‖NormedSpace.exp b - 1‖ := by
      have t1 := norm_add_le ((NormedSpace.exp a - 1) * (NormedSpace.exp b - 1) +
        (NormedSpace.exp a - 1)) (NormedSpace.exp b - 1)
      have t2 := norm_add_le ((NormedSpace.exp a - 1) * (NormedSpace.exp b - 1))
        (NormedSpace.exp a - 1)
      have t3 := norm_mul_le (NormedSpace.exp a - 1) (NormedSpace.exp b - 1)
      linarith
    have hprod : ‖NormedSpace.exp a - 1‖ * ‖NormedSpace.exp b - 1‖ ≤
        (Real.exp ‖a‖ - 1) * (Real.exp ‖b‖ - 1) :=
      mul_le_mul ha hb (norm_nonneg _) (by linarith [Real.one_le_exp (norm_nonneg a)])
    have hexp : (Real.exp ‖a‖ - 1) * (Real.exp ‖b‖ - 1) +
        (Real.exp ‖a‖ - 1) + (Real.exp ‖b‖ - 1) = Real.exp (‖a‖ + ‖b‖) - 1 := by
      rw [Real.exp_add]; ring
    linarith
  have hu_norm : ‖u‖ ≤ Real.exp (‖a‖ + ‖b‖) := by
    calc ‖u‖ ≤ ‖NormedSpace.exp a‖ * ‖NormedSpace.exp b‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖a‖ * Real.exp ‖b‖ :=
          mul_le_mul (norm_exp_le h1 a) (norm_exp_le h1 b) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (‖a‖ + ‖b‖) := (Real.exp_add _ _).symm
  induction j with
  | zero => simp
  | succ m ih =>
    have hstep : u ^ (m + 1) - 1 = u * (u ^ m - 1) + (u - 1) := by
      rw [pow_succ', mul_sub, mul_one]; abel
    rw [hstep]
    have htri : ‖u * (u ^ m - 1) + (u - 1)‖ ≤ ‖u‖ * ‖u ^ m - 1‖ + ‖u - 1‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_mul_le _ _) le_rfl)
    have hprod : ‖u‖ * ‖u ^ m - 1‖ ≤
        Real.exp (‖a‖ + ‖b‖) * (Real.exp ((m : ℝ) * (‖a‖ + ‖b‖)) - 1) :=
      mul_le_mul hu_norm ih (norm_nonneg _) (Real.exp_nonneg _)
    have hexp : Real.exp (‖a‖ + ‖b‖) * (Real.exp ((m : ℝ) * (‖a‖ + ‖b‖)) - 1) +
        (Real.exp (‖a‖ + ‖b‖) - 1) = Real.exp (((m + 1 : ℕ) : ℝ) * (‖a‖ + ‖b‖)) - 1 := by
      have h1' : Real.exp (‖a‖ + ‖b‖) * (Real.exp ((m : ℝ) * (‖a‖ + ‖b‖)) - 1) +
          (Real.exp (‖a‖ + ‖b‖) - 1) =
          Real.exp (‖a‖ + ‖b‖) * Real.exp ((m : ℝ) * (‖a‖ + ‖b‖)) - 1 := by ring
      rw [h1', ← Real.exp_add]
      congr 2; push_cast; ring
    linarith

lemma tendsto_trotter [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1) (X Y : A) :
    Tendsto (fun k : ℕ =>
        (NormedSpace.exp ((k : ℝ)⁻¹ • X) * NormedSpace.exp ((k : ℝ)⁻¹ • Y)) ^ k)
      atTop (nhds (NormedSpace.exp (X + Y))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := ‖X‖ + ‖Y‖
  have hM : 0 ≤ M := by positivity
  set C : ℝ := 3 * M ^ 2 * Real.exp M + M ^ 2 * Real.exp (2 * M) + 1
  have hC : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C * Real.exp M / ε)
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  set a : A := (k : ℝ)⁻¹ • X
  set b : A := (k : ℝ)⁻¹ • Y
  set u : A := NormedSpace.exp a * NormedSpace.exp b
  set v : A := NormedSpace.exp (a + b)
  have ha : ‖a‖ ≤ M / k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg Y)) hk_pos.le
  have hb : ‖b‖ ≤ M / k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg X)) hk_pos.le
  have hab : ‖a + b‖ ≤ M / k := by
    have : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
    have hsum : ‖a‖ + ‖b‖ = M / k := by
      simp only [a, b, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le),
        inv_mul_eq_div, M]; ring
    linarith
  have hMk : M / k ≤ M := div_le_self hM (by exact_mod_cast hk1)
  have huv : ‖u - v‖ ≤ C / (k : ℝ) ^ 2 := by
    have hsplit : u - v =
        (NormedSpace.exp a - 1 - a) * NormedSpace.exp b +
        a * (NormedSpace.exp b - 1) +
        (NormedSpace.exp b - 1 - b) -
        (NormedSpace.exp (a + b) - 1 - (a + b)) := by
      simp only [u, v, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [hsplit]
    have h1a := norm_exp_sub_one_sub_le h1 a
    have h1b := norm_exp_sub_one_sub_le h1 b
    have h1ab := norm_exp_sub_one_sub_le h1 (a + b)
    have h2b := norm_exp_le h1 b
    have h3b := norm_exp_sub_one_le h1 b
    have hexp_b_sub : Real.exp ‖b‖ - 1 ≤ ‖b‖ * Real.exp ‖b‖ := by
      have := Real.add_one_le_exp (-‖b‖)
      have hpos := Real.exp_pos ‖b‖
      have hprod : Real.exp (-‖b‖) * Real.exp ‖b‖ = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hterm1 : ‖(NormedSpace.exp a - 1 - a) * NormedSpace.exp b‖ ≤
        (M / k) ^ 2 * Real.exp (2 * M) := by
      calc ‖(NormedSpace.exp a - 1 - a) * NormedSpace.exp b‖
          ≤ ‖NormedSpace.exp a - 1 - a‖ * ‖NormedSpace.exp b‖ := norm_mul_le _ _
        _ ≤ (‖a‖ ^ 2 * Real.exp ‖a‖) * Real.exp ‖b‖ :=
            mul_le_mul h1a h2b (norm_nonneg _) (by positivity)
        _ ≤ ((M / k) ^ 2 * Real.exp M) * Real.exp M := by
            gcongr; exact le_trans ha hMk; exact le_trans hb hMk
        _ = (M / k) ^ 2 * Real.exp (2 * M) := by rw [mul_assoc, ← Real.exp_add, two_mul]
    have hterm2 : ‖a * (NormedSpace.exp b - 1)‖ ≤ (M / k) ^ 2 * Real.exp M := by
      calc ‖a * (NormedSpace.exp b - 1)‖
          ≤ ‖a‖ * ‖NormedSpace.exp b - 1‖ := norm_mul_le _ _
        _ ≤ ‖a‖ * (‖b‖ * Real.exp ‖b‖) :=
            mul_le_mul_of_nonneg_left (le_trans h3b hexp_b_sub) (norm_nonneg a)
        _ ≤ (M / k) * ((M / k) * Real.exp M) := by gcongr; exact le_trans hb hMk
        _ = (M / k) ^ 2 * Real.exp M := by ring
    have hterm3 : ‖NormedSpace.exp b - 1 - b‖ ≤ (M / k) ^ 2 * Real.exp M := by
      refine le_trans h1b ?_; gcongr; exact le_trans hb hMk
    have hterm4 : ‖NormedSpace.exp (a + b) - 1 - (a + b)‖ ≤ (M / k) ^ 2 * Real.exp M := by
      refine le_trans h1ab ?_; gcongr; exact le_trans hab hMk
    have t1 := norm_sub_le ((NormedSpace.exp a - 1 - a) * NormedSpace.exp b +
      a * (NormedSpace.exp b - 1) + (NormedSpace.exp b - 1 - b))
      (NormedSpace.exp (a + b) - 1 - (a + b))
    have t2 := norm_add_le ((NormedSpace.exp a - 1 - a) * NormedSpace.exp b +
      a * (NormedSpace.exp b - 1)) (NormedSpace.exp b - 1 - b)
    have t3 := norm_add_le ((NormedSpace.exp a - 1 - a) * NormedSpace.exp b)
      (a * (NormedSpace.exp b - 1))
    have hsum : (M / k) ^ 2 * Real.exp (2 * M) + (M / k) ^ 2 * Real.exp M +
        (M / k) ^ 2 * Real.exp M + (M / k) ^ 2 * Real.exp M ≤ C / (k : ℝ) ^ 2 := by
      have hpos2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      rw [div_pow, le_div_iff₀ hpos2]
      have hlhs : (M ^ 2 / (k : ℝ) ^ 2 * Real.exp (2 * M) + M ^ 2 / (k : ℝ) ^ 2 * Real.exp M +
          M ^ 2 / (k : ℝ) ^ 2 * Real.exp M + M ^ 2 / (k : ℝ) ^ 2 * Real.exp M) * (k : ℝ) ^ 2 =
          3 * M ^ 2 * Real.exp M + M ^ 2 * Real.exp (2 * M) := by
        field_simp [hpos2.ne']; ring
      rw [hlhs]; simp only [C]; linarith
    linarith
  have hvk : v ^ k = NormedSpace.exp (X + Y) := by
    rw [← NormedSpace.exp_nsmul]
    congr 1
    simp only [a, b, ← smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hk_pos.ne', one_smul]
  rw [dist_eq_norm, ← hvk]
  have hu_le : ‖u‖ ≤ Real.exp (M / k) := by
    calc ‖u‖ ≤ ‖NormedSpace.exp a‖ * ‖NormedSpace.exp b‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖a‖ * Real.exp ‖b‖ :=
          mul_le_mul (norm_exp_le h1 a) (norm_exp_le h1 b) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (‖a‖ + ‖b‖) := (Real.exp_add _ _).symm
      _ = Real.exp (M / k) := by
          congr 1
          simp only [a, b, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le),
            inv_mul_eq_div, M]; ring
  have hv_le : ‖v‖ ≤ Real.exp (M / k) :=
    le_trans (norm_exp_le h1 (a + b)) (Real.exp_le_exp.mpr hab)
  have hpow := norm_pow_sub_pow_le hu_le hv_le k hk1
  have hexp_pow : (Real.exp (M / k)) ^ (k - 1) ≤ Real.exp M := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hksub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    calc ((k - 1 : ℕ) : ℝ) * (M / k) ≤ (k : ℝ) * (M / k) :=
          mul_le_mul_of_nonneg_right hksub (by positivity)
      _ = M := mul_div_cancel₀ M hk_pos.ne'
  calc ‖u ^ k - v ^ k‖
      ≤ (k : ℝ) * (Real.exp (M / k)) ^ (k - 1) * ‖u - v‖ := hpow
    _ ≤ (k : ℝ) * Real.exp M * (C / (k : ℝ) ^ 2) := by gcongr
    _ = C * Real.exp M / (k : ℝ) := by field_simp [hk_pos.ne']
    _ < ε := by
        rw [div_lt_iff₀ hk_pos]
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hk
        have h1' : C * Real.exp M / ε < (k : ℝ) := lt_of_lt_of_le hN hkN
        have h2' : C * Real.exp M < (k : ℝ) * ε := (div_lt_iff₀ hε).mp h1'
        linarith

end BanachExp

/-! ### Section 2: Faithful Norm-Continuous Unitary Representation ⟹ SIN Group -/

section FaithfulUnitarySIN

lemma unitary_norm_conj_sub_one
    {Q : Type u} [Group Q]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Q →* (H →L[ℂ] H))
    (hunit : ∀ (q : Q) (x y : H), inner ℂ (ρ q x) (ρ q y) = inner ℂ x y)
    (q x : Q) :
    ‖ρ (q * x * q⁻¹) - 1‖ = ‖ρ x - 1‖ := by
  have hiso : ∀ (g : Q) (v : H), ‖ρ g v‖ = ‖v‖ := by
    intro g v
    have h := hunit g v v
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : (‖ρ g v‖ : ℝ) ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (ρ g v), norm_nonneg v]
  have hcomp_le : ∀ (g : Q) (T : H →L[ℂ] H), ‖ρ g * T * ρ g⁻¹‖ ≤ ‖T‖ := by
    intro g T
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
    change ‖ρ g (T (ρ g⁻¹ v))‖ ≤ ‖T‖ * ‖v‖
    rw [hiso g, ← hiso g⁻¹ v]
    exact T.le_opNorm (ρ g⁻¹ v)
  have h1 : ‖ρ (q * x * q⁻¹) - 1‖ ≤ ‖ρ x - 1‖ := by
    have heq : ρ (q * x * q⁻¹) - 1 = ρ q * (ρ x - 1) * ρ q⁻¹ := by
      simp [mul_sub, sub_mul, ← map_mul]
    rw [heq]; exact hcomp_le q (ρ x - 1)
  have h2 : ‖ρ x - 1‖ ≤ ‖ρ (q * x * q⁻¹) - 1‖ := by
    have heq : ρ x - 1 = ρ q⁻¹ * (ρ (q * x * q⁻¹) - 1) * ρ (q⁻¹)⁻¹ := by
      simp [mul_sub, sub_mul, ← map_mul, mul_assoc]
    rw [heq]; exact hcomp_le q⁻¹ (ρ (q * x * q⁻¹) - 1)
  exact le_antisymm h1 h2

lemma exists_closed_complement_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℝ E) [FiniteDimensional ℝ L] :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧ IsCompl L M := by
  classical
  let b := Module.finBasis ℝ L
  have hex : ∀ i, ∃ f : E →L[ℝ] ℝ, ∀ v : L, f v = (b.repr v) i := by
    intro i
    let proj_i : (Fin (Module.finrank ℝ L) →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lapply i
    let fi : L →ₗ[ℝ] ℝ := proj_i.comp b.repr.toLinearMap
    let fic : StrongDual ℝ L := fi.toContinuousLinearMap
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq L fic
    exact ⟨g, fun v => by simpa [fic, fi, proj_i] using hg v⟩
  choose f hf using hex
  let P : E →L[ℝ] E := ∑ i, (f i).smulRight (b i : E)
  have hPL : ∀ x : E, P x ∈ L := by
    intro x
    simp only [P, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem L fun i _ => L.smul_mem _ (b i).2
  have hPid : ∀ v : L, P v = v := by
    intro v
    simp only [P, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    have : ∑ i, f i (v : E) • (b i : E) = (∑ i, (b.repr v) i • b i : L) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hf i v]
    rw [this, b.sum_repr v]
  refine ⟨LinearMap.ker P.toLinearMap, isClosed_eq P.continuous continuous_const, ?_, ?_⟩
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_bot]
    constructor
    · rintro ⟨hxL, hxP⟩
      have := hPid ⟨x, hxL⟩
      simpa [hxP] using this.symm
    · rintro rfl
      exact ⟨L.zero_mem, map_zero P⟩
  · rw [codisjoint_iff]
    ext x
    simp only [Submodule.mem_sup, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Submodule.mem_top, iff_true]
    refine ⟨P x, hPL x, x - P x, ?_, add_sub_cancel _ _⟩
    rw [map_sub, hPid ⟨P x, hPL x⟩, sub_self]

/-- Helper 1: Existence of a closed finite-dimensional Lie subspace `L` of `A` from a continuous
injective homomorphism `ρ : Q →* A` into a Banach algebra `A` with `‖1‖ ≤ 1`. -/
lemma lieSubmodule_data
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [LocallyCompactSpace Q]
    {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]
    (h1A : ‖(1 : A)‖ ≤ 1)
    (ρ : Q →* A) (hcont : Continuous ρ) (hinj : Function.Injective ρ)
    (eExp : OpenPartialHomeomorph A A) (heExp : ∀ x, eExp x = NormedSpace.exp x)
    (r_exp ε₀ : ℝ) (hr_exp_pos : 0 < r_exp) (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ < 1 / 2)
    (hr_exp_cb : closedBall (0 : A) (r_exp / 2) ⊆ eExp.source)
    (hε₀_sub : closedBall (1 : A) ε₀ ⊆ eExp.target ∩ eExp.symm ⁻¹' ball (0 : A) (r_exp / 4))
    (V W : Set Q) (hV_comp : IsCompact V) (hV_mem : V ∈ nhds (1 : Q))
    (hV_ρ : ∀ x ∈ V, ρ x ∈ closedBall (1 : A) ε₀)
    (hW_comp : IsCompact W) (hW_mem : W ∈ nhds (1 : Q))
    (hW_sub_V : W ⊆ V) (hWW_sub_V : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ V)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_disj : ball (1 : A) δ ⊆ (ρ '' (V \ interior W))ᶜ) :
    ∃ (L : Submodule ℝ A) (r_W : ℝ),
      0 < r_W ∧ r_W ≤ r_exp / 4 ∧
      IsClosed (L : Set A) ∧ FiniteDimensional ℝ L ∧
      (∀ X : A, X ∈ L ↔ ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → NormedSpace.exp (t • X) ∈ ρ '' V) ∧
      (∀ X ∈ L, ‖X‖ ≤ r_W → ∀ t : ℝ, |t| ≤ 1 → NormedSpace.exp (t • X) ∈ ρ '' W) := by
  classical
  have hexp_cont : Continuous (NormedSpace.exp : A → A) := continuous_exp_of_norm_one_le h1A
  have hρ1 : ρ 1 = 1 := map_one ρ
  -- Homeomorphism ρ|_V : V ≃ₜ ρ '' V
  let ρV_fun : V → (ρ '' V) := fun x => ⟨ρ x.1, x.1, x.2, rfl⟩
  have hρV_bij : Function.Bijective ρV_fun :=
    ⟨fun _ _ hxy => Subtype.ext (hinj (congr_arg Subtype.val hxy)),
     fun ⟨_, q, hq, h⟩ => ⟨⟨q, hq⟩, Subtype.ext h⟩⟩
  have hV_comp_type : CompactSpace V := isCompact_iff_compactSpace.mp hV_comp
  let hV_homeo : V ≃ₜ (ρ '' V) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρV_fun hρV_bij)
      ((hcont.comp continuous_subtype_val).subtype_mk _)
  let L_set : Set A :=
    {X : A | ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → NormedSpace.exp (t • X) ∈ ρ '' V}
  have hγ_exists : ∀ X ∈ L_set,
      ∃ γ : ℝ → Q, Continuous γ ∧ (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧
        (∀ t : ℝ, ρ (γ t) = NormedSpace.exp (t • X)) := by
    rintro X ⟨ε, hε, hX⟩
    let γ₀ : Set.Icc (-ε) ε → Q := fun t =>
      (hV_homeo.symm ⟨NormedSpace.exp (t.1 • X), hX t.1 (abs_le.mpr t.2)⟩).1
    have hγ₀_cont : Continuous γ₀ :=
      continuous_subtype_val.comp (hV_homeo.symm.continuous.comp
        ((hexp_cont.comp (continuous_subtype_val.smul continuous_const)).subtype_mk _))
    have hρ_γ₀ : ∀ t : Set.Icc (-ε) ε, ρ (γ₀ t) = NormedSpace.exp (t.1 • X) := fun t =>
      congr_arg Subtype.val
        (hV_homeo.apply_symm_apply ⟨NormedSpace.exp (t.1 • X), hX t.1 (abs_le.mpr t.2)⟩)
    let Nof (t : ℝ) : ℕ := Nat.floor (|t| / ε) + 1
    have hdiv_mem : ∀ t : ℝ, t / (Nof t : ℝ) ∈ Set.Icc (-ε) ε := fun t => by
      have hNpos : (0 : ℝ) < Nof t := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hNgt : |t| / ε < (Nof t : ℝ) := by
        simp only [Nof, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      have habs : |t / (Nof t : ℝ)| ≤ ε := by
        rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
        linarith [(div_lt_iff₀ hε).mp hNgt]
      exact abs_le.mp habs
    let γ : ℝ → Q := fun t => (γ₀ ⟨t / (Nof t : ℝ), hdiv_mem t⟩) ^ (Nof t)
    have hργ : ∀ t : ℝ, ρ (γ t) = NormedSpace.exp (t • X) := fun t => by
      have hNpos : (0 : ℝ) < Nof t := Nat.cast_pos.mpr (Nat.succ_pos _)
      simp only [γ, map_pow, hρ_γ₀]
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_div_cancel₀ _ hNpos.ne']
    have hγ_hom : ∀ s t : ℝ, γ (s + t) = γ s * γ t := fun s t => by
      apply hinj
      rw [map_mul, hργ, hργ, hργ, add_smul]
      exact NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)
    have hγ_eq_on : ∀ t : ℝ, (ht : t ∈ Set.Icc (-ε) ε) → γ t = γ₀ ⟨t, ht⟩ := fun t ht =>
      hinj (by rw [hργ, hρ_γ₀])
    have hγ_cont_zero : ContinuousAt γ 0 := by
      have hmem : Set.Icc (-ε) ε ∈ nhds (0 : ℝ) := Icc_mem_nhds (by linarith) hε
      exact (continuousOn_iff_continuous_domRestrict.mpr (by
        have : Set.domRestrict (Set.Icc (-ε) ε) γ = γ₀ := by
          ext ⟨t, ht⟩; exact hγ_eq_on t ht
        rw [this]; exact hγ₀_cont)).continuousAt hmem
    have hγ_cont : Continuous γ := by
      rw [continuous_iff_continuousAt]
      intro t₀
      have hshift : γ = (fun t => γ t₀ * γ (t - t₀)) := by
        ext t; rw [← hγ_hom, add_sub_cancel]
      rw [hshift]
      have hsub_cont : ContinuousAt (fun t : ℝ => γ (t - t₀)) t₀ :=
        ContinuousAt.comp (g := γ) (f := fun t : ℝ => t - t₀)
          (by simpa using hγ_cont_zero) (continuous_id.sub continuous_const).continuousAt
      exact continuousAt_const.mul hsub_cont
    exact ⟨γ, hγ_cont, hγ_hom, hργ⟩
  set r_W : ℝ := min (Real.log (1 + δ) / 2) (r_exp / 4)
  have hr_W_pos : 0 < r_W :=
    lt_min (div_pos (Real.log_pos (by linarith)) two_pos) (by positivity)
  have hL_ball_in_W : ∀ X ∈ L_set, ‖X‖ ≤ r_W →
      ∀ t : ℝ, |t| ≤ 1 → NormedSpace.exp (t • X) ∈ ρ '' W := by
    intro X hXL hXnorm t ht
    obtain ⟨γ, hγ_cont, _, hργ⟩ := hγ_exists X hXL
    have hγ0 : γ 0 = 1 := hinj (by rw [hργ, zero_smul, NormedSpace.exp_zero, hρ1])
    have hnorm_lt : ∀ s : ℝ, |s| ≤ 1 → ‖ρ (γ s) - 1‖ < δ := fun s hs => by
      rw [hργ]
      calc ‖NormedSpace.exp (s • X) - 1‖
          ≤ Real.exp ‖s • X‖ - 1 := norm_exp_sub_one_le h1A _
        _ ≤ Real.exp r_W - 1 := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs]
            calc |s| * ‖X‖ ≤ 1 * r_W := mul_le_mul hs hXnorm (norm_nonneg X) zero_le_one
              _ = r_W := one_mul _
        _ < Real.exp (Real.log (1 + δ)) - 1 := by
            gcongr
            have : r_W ≤ Real.log (1 + δ) / 2 := min_le_left _ _
            linarith [Real.log_pos (by linarith : (1 : ℝ) < 1 + δ)]
        _ = δ := by rw [Real.exp_log (by linarith)]; ring
    let I : Set ℝ := Set.Icc (-1) 1
    let S : Set ℝ := {s : ℝ | γ s ∈ interior W}
    have hS_open : IsOpen S := isOpen_interior.preimage hγ_cont
    have h0_mem : (0 : ℝ) ∈ I ∩ S :=
      ⟨⟨by norm_num, by norm_num⟩, by
        change γ 0 ∈ interior W; rw [hγ0]; exact mem_interior_iff_mem_nhds.mpr hW_mem⟩
    have hS_closed_in_I : I ∩ closure S ⊆ S := by
      rintro s ⟨hsI, hscl⟩
      have hS_sub : S ⊆ γ ⁻¹' W := fun u hu => show γ u ∈ W from interior_subset (s := W) hu
      have hγs_W : γ s ∈ W :=
        closure_minimal hS_sub (hW_comp.isClosed.preimage hγ_cont) hscl
      by_contra hnot
      have hball : ρ (γ s) ∈ ball (1 : A) δ := by
        rw [mem_ball, dist_eq_norm]; exact hnorm_lt s (abs_le.mpr hsI)
      exact hδ_disj hball ⟨γ s, ⟨hW_sub_V hγs_W, hnot⟩, rfl⟩
    have hI_sub : I ⊆ S := by
      have hconn : IsPreconnected I := isPreconnected_Icc
      have hcov : I ⊆ S ∪ (closure S)ᶜ := fun s hs =>
        if h : s ∈ closure S then Or.inl (hS_closed_in_I ⟨hs, h⟩) else Or.inr h
      by_contra hnot_sub
      obtain ⟨s, hsI, hs_not⟩ := Set.not_subset.mp hnot_sub
      obtain ⟨u, _, huS, huC⟩ := hconn S (closure S)ᶜ hS_open isClosed_closure.isOpen_compl hcov
        ⟨0, h0_mem⟩ ⟨s, hsI, fun hcl => hs_not (hS_closed_in_I ⟨hsI, hcl⟩)⟩
      exact huC (subset_closure huS)
    exact ⟨γ t, interior_subset (hI_sub (abs_le.mp ht)), hργ t⟩
  have hL_zero : (0 : A) ∈ L_set :=
    ⟨1, one_pos, fun _ _ => ⟨1, mem_of_mem_nhds hV_mem, by simp [hρ1, NormedSpace.exp_zero]⟩⟩
  have hL_smul : ∀ (c : ℝ) {X : A}, X ∈ L_set → c • X ∈ L_set := by
    rintro c X ⟨ε, hε, hX⟩
    by_cases hc : c = 0
    · simpa [hc] using hL_zero
    · refine ⟨ε / |c|, div_pos hε (abs_pos.mpr hc), fun t ht => ?_⟩
      rw [smul_smul]
      exact hX (t * c) (by rw [abs_mul]; exact (le_div_iff₀ (abs_pos.mpr hc)).mp ht)
  have hL_add : ∀ {X Y : A}, X ∈ L_set → Y ∈ L_set → X + Y ∈ L_set := by
    intro X Y hX hY
    obtain ⟨γX, hγX_cont, _, hργX⟩ := hγ_exists X hX
    obtain ⟨γY, hγY_cont, _, hργY⟩ := hγ_exists Y hY
    set M : ℝ := ‖X‖ + ‖Y‖ + 1
    have hMpos : 0 < M := by positivity
    set ε : ℝ := Real.log (1 + δ) / (2 * M)
    have hεpos : 0 < ε := div_pos (Real.log_pos (by linarith)) (by positivity)
    refine ⟨ε, hεpos, fun t ht => ?_⟩
    have htrot : Tendsto (fun k : ℕ =>
        (NormedSpace.exp ((k : ℝ)⁻¹ • (t • X)) * NormedSpace.exp ((k : ℝ)⁻¹ • (t • Y))) ^ k)
        atTop (nhds (NormedSpace.exp (t • (X + Y)))) := by
      simpa [smul_add] using tendsto_trotter h1A (t • X) (t • Y)
    have hγ0X : γX 0 = 1 := hinj (by rw [hργX, zero_smul, NormedSpace.exp_zero, hρ1])
    have hγ0Y : γY 0 = 1 := hinj (by rw [hργY, zero_smul, NormedSpace.exp_zero, hρ1])
    have hstep_W : ∀ᶠ k : ℕ in atTop, γX (t / (k : ℝ)) * γY (t / (k : ℝ)) ∈ W := by
      have htend : Tendsto (fun k : ℕ => t / (k : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hmc : Continuous (fun s : ℝ => γX s * γY s) := hγX_cont.mul hγY_cont
      have hcomp : Tendsto (fun k : ℕ => γX (t / (k : ℝ)) * γY (t / (k : ℝ))) atTop
          (nhds (γX 0 * γY 0)) := hmc.continuousAt.tendsto.comp htend
      rw [hγ0X, hγ0Y, mul_one] at hcomp
      exact hcomp.eventually hW_mem
    have hρ_mem_V : ∀ᶠ k : ℕ in atTop,
        (NormedSpace.exp ((k : ℝ)⁻¹ • (t • X)) * NormedSpace.exp ((k : ℝ)⁻¹ • (t • Y))) ^ k ∈
          ρ '' V := by
      filter_upwards [hstep_W, eventually_ge_atTop 1] with k hkW hk1
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      set g : Q := γX (t / (k : ℝ)) * γY (t / (k : ℝ))
      have hρg : ρ g = NormedSpace.exp ((k : ℝ)⁻¹ • (t • X)) *
          NormedSpace.exp ((k : ℝ)⁻¹ • (t • Y)) := by
        simp only [g, map_mul, hργX, hργY, smul_smul, div_eq_inv_mul]
      have hgj : ∀ j ≤ k, g ^ j ∈ W := by
        intro j hj
        induction j with
        | zero => simpa using mem_of_mem_nhds hW_mem
        | succ m ihm =>
          have hmemV : g ^ (m + 1) ∈ V := by
            rw [pow_succ]; exact hWW_sub_V _ (ihm (by omega)) _ hkW
          have hnorm : ‖ρ (g ^ (m + 1)) - 1‖ < δ := by
            rw [map_pow, hρg]
            have harg_le : ((m + 1 : ℕ) : ℝ) *
                (‖(k : ℝ)⁻¹ • (t • X)‖ + ‖(k : ℝ)⁻¹ • (t • Y)‖) ≤ ε * M := by
              have hmle : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
              have hsum : ‖(k : ℝ)⁻¹ • (t • X)‖ + ‖(k : ℝ)⁻¹ • (t • Y)‖ =
                  (k : ℝ)⁻¹ * (|t| * (‖X‖ + ‖Y‖)) := by
                simp only [norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (inv_nonneg.mpr hkpos.le)]; ring
              rw [hsum]
              have hXY : ‖X‖ + ‖Y‖ ≤ M := by simp [M]
              calc ((m + 1 : ℕ) : ℝ) * ((k : ℝ)⁻¹ * (|t| * (‖X‖ + ‖Y‖)))
                  ≤ (k : ℝ) * ((k : ℝ)⁻¹ * (ε * M)) :=
                    mul_le_mul hmle
                      (mul_le_mul_of_nonneg_left
                        (mul_le_mul ht hXY (by positivity) hεpos.le)
                        (inv_nonneg.mpr hkpos.le))
                      (by positivity) hkpos.le
                _ = ε * M := by field_simp [hkpos.ne']
            calc ‖(NormedSpace.exp ((k : ℝ)⁻¹ • (t • X)) *
                    NormedSpace.exp ((k : ℝ)⁻¹ • (t • Y))) ^ (m + 1) - 1‖
                ≤ Real.exp (((m + 1 : ℕ) : ℝ) *
                    (‖(k : ℝ)⁻¹ • (t • X)‖ + ‖(k : ℝ)⁻¹ • (t • Y)‖)) - 1 :=
                  norm_exp_mul_exp_pow_sub_one_le h1A _ _ (m + 1)
              _ ≤ Real.exp (ε * M) - 1 := by gcongr
              _ < Real.exp (Real.log (1 + δ)) - 1 := by
                  gcongr
                  have : ε * M = Real.log (1 + δ) / 2 := by simp only [ε]; field_simp [hMpos.ne']
                  rw [this]; linarith [Real.log_pos (by linarith : (1 : ℝ) < 1 + δ)]
              _ = δ := by rw [Real.exp_log (by linarith)]; ring
          by_contra hnotW
          have hball : ρ (g ^ (m + 1)) ∈ ball (1 : A) δ := by
            rw [mem_ball, dist_eq_norm]; exact hnorm
          exact hδ_disj hball
            ⟨g ^ (m + 1), ⟨hmemV, fun hint => hnotW (interior_subset hint)⟩, rfl⟩
      exact ⟨g ^ k, hW_sub_V (hgj k le_rfl), by rw [map_pow, hρg]⟩
    exact (hV_comp.image hcont).isClosed.mem_of_tendsto htrot hρ_mem_V
  let L : Submodule ℝ A :=
    { carrier := L_set
      add_mem' := hL_add
      zero_mem' := hL_zero
      smul_mem' := hL_smul }
  have hL_closed : IsClosed (L : Set A) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u X huL hu_tend
    set c : ℝ := r_W / (2 * (‖X‖ + 1))
    have hcpos : 0 < c := div_pos hr_W_pos (by positivity)
    have hcX : ‖c • X‖ < r_W := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      have : ‖X‖ < 2 * (‖X‖ + 1) := by linarith [norm_nonneg X]
      calc c * ‖X‖ = r_W * (‖X‖ / (2 * (‖X‖ + 1))) := by simp only [c]; ring
        _ < r_W * 1 := by gcongr; rwa [div_lt_one (by positivity)]
        _ = r_W := mul_one _
    have hcu_tend : Tendsto (fun n => c • u n) atTop (nhds (c • X)) := hu_tend.const_smul c
    have hcu_norm : ∀ᶠ n in atTop, ‖c • u n‖ ≤ r_W :=
      (hcu_tend.norm.eventually (gt_mem_nhds hcX)).mono fun _ hn => le_of_lt hn
    have hcX_L : c • X ∈ L_set := by
      refine ⟨1, one_pos, fun t ht => ?_⟩
      have hexp_t : Tendsto (fun n => NormedSpace.exp (t • (c • u n))) atTop
          (nhds (NormedSpace.exp (t • (c • X)))) :=
        hexp_cont.continuousAt.tendsto.comp (hcu_tend.const_smul t)
      have hmem : ∀ᶠ n in atTop, NormedSpace.exp (t • (c • u n)) ∈ ρ '' V :=
        hcu_norm.mono fun n hn =>
          Set.image_mono hW_sub_V (hL_ball_in_W (c • u n) (hL_smul c (huL n)) hn t ht)
      exact (hV_comp.image hcont).isClosed.mem_of_tendsto hexp_t hmem
    have : X = c⁻¹ • (c • X) := by rw [inv_smul_smul₀ hcpos.ne']
    rw [this]; exact hL_smul c⁻¹ hcX_L
  have hL_fin : FiniteDimensional ℝ L := by
    refine FiniteDimensional.of_isCompact_closedBall ℝ hr_W_pos (c := (0 : L)) ?_
    have hsub_comp : IsCompact (eExp.symm '' (ρ '' W)) :=
      (hW_comp.image hcont).image_of_continuousOn
        (eExp.continuousOn_symm.mono fun _ ⟨q, hq, h⟩ =>
          h ▸ (hε₀_sub (hV_ρ q (hW_sub_V hq))).1)
    have hsub : (Subtype.val '' closedBall (0 : L) r_W) ⊆ eExp.symm '' (ρ '' W) := by
      rintro _ ⟨⟨X, hXL⟩, hXball, rfl⟩
      rw [mem_closedBall_zero_iff] at hXball
      have hexpW : NormedSpace.exp X ∈ ρ '' W := by
        simpa using hL_ball_in_W X hXL hXball 1 (by norm_num)
      have hXsrc : X ∈ eExp.source :=
        hr_exp_cb (by
          rw [mem_closedBall_zero_iff]
          exact le_trans hXball (le_trans (min_le_right _ _) (by linarith)))
      exact ⟨NormedSpace.exp X, hexpW, by rw [← heExp X]; exact eExp.left_inv hXsrc⟩
    have hcl : IsClosed (Subtype.val '' closedBall (0 : L) r_W) := by
      have : Subtype.val '' closedBall (0 : L) r_W = (L : Set A) ∩ closedBall (0 : A) r_W := by
        ext X
        simp only [Set.mem_image, mem_closedBall_zero_iff, Set.mem_inter_iff, SetLike.mem_coe]
        constructor
        · rintro ⟨⟨Y, hYL⟩, hY, rfl⟩; exact ⟨hYL, hY⟩
        · rintro ⟨hXL, hX⟩; exact ⟨⟨X, hXL⟩, hX, rfl⟩
      rw [this]; exact hL_closed.inter isClosed_closedBall
    exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr
      (hsub_comp.of_isClosed_subset hcl hsub)
  exact ⟨L, r_W, hr_W_pos, min_le_right _ _, hL_closed, hL_fin, fun _ => Iff.rfl, hL_ball_in_W⟩

/-- Helper 2: Cartan closed-subgroup lemma — locally near `1 ∈ Q`, `ρ(q)` lies in `exp(L)`. -/
lemma cartan_local_exp
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [LocallyCompactSpace Q]
    {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]
    (h1A : ‖(1 : A)‖ ≤ 1)
    (ρ : Q →* A) (hcont : Continuous ρ) (hinj : Function.Injective ρ)
    (eExp : OpenPartialHomeomorph A A) (heExp : ∀ x, eExp x = NormedSpace.exp x)
    (he0 : (0 : A) ∈ eExp.source)
    (r_exp ε₀ : ℝ) (hr_exp_pos : 0 < r_exp) (hε₀_half : ε₀ < 1 / 2)
    (hr_exp_cb : closedBall (0 : A) (r_exp / 2) ⊆ eExp.source)
    (hε₀_sub : closedBall (1 : A) ε₀ ⊆ eExp.target ∩ eExp.symm ⁻¹' ball (0 : A) (r_exp / 4))
    (V W : Set Q) (hV_comp : IsCompact V) (hV_mem : V ∈ nhds (1 : Q))
    (hV_symm : ∀ x ∈ V, x⁻¹ ∈ V) (hV_ρ : ∀ x ∈ V, ρ x ∈ closedBall (1 : A) ε₀)
    (hW_mem : W ∈ nhds (1 : Q)) (hW_sub_V : W ⊆ V) (hWW_sub_V : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ V)
    (L : Submodule ℝ A) (r_W : ℝ) (hr_W_pos : 0 < r_W)
    (hL_closed : IsClosed (L : Set A)) [FiniteDimensional ℝ L]
    (hL_iff : ∀ X : A, X ∈ L ↔ ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → NormedSpace.exp (t • X) ∈ ρ '' V)
    (hL_ball_in_W : ∀ X ∈ L, ‖X‖ ≤ r_W → ∀ t : ℝ, |t| ≤ 1 → NormedSpace.exp (t • X) ∈ ρ '' W) :
    ∃ r_loc > 0, r_loc ≤ r_W ∧ r_loc ≤ r_exp / 8 ∧
      ∃ U_Q ∈ nhds (1 : Q), ∀ q ∈ U_Q, ∃ X ∈ L, ‖X‖ < r_loc ∧ ρ q = NormedSpace.exp X := by
  classical
  have hexp_cont : Continuous (NormedSpace.exp : A → A) := continuous_exp_of_norm_one_le h1A
  have hexp_fderiv : HasStrictFDerivAt (NormedSpace.exp : A → A)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero_of_norm_one_le h1A
  have hρ1 : ρ 1 = 1 := map_one ρ
  have he_symm_1 : eExp.symm 1 = 0 := by
    have := eExp.left_inv he0
    simpa [heExp, NormedSpace.exp_zero] using this
  have hV_ρ_lt_half : ∀ x ∈ V, ‖ρ x - 1‖ < (1 : ℝ) / 2 := fun x hx => by
    have hmem := hV_ρ x hx
    rw [mem_closedBall, dist_eq_norm] at hmem
    exact lt_of_le_of_lt hmem hε₀_half
  have hVW_comp : IsCompact (V \ interior W) := hV_comp.diff isOpen_interior
  have h1_not_VW : (1 : A) ∉ ρ '' (V \ interior W) := by
    rintro ⟨q, hq, hq1⟩
    exact hq.2 (hinj (hq1.trans hρ1.symm) ▸ mem_interior_iff_mem_nhds.mpr hW_mem)
  let ρV_fun : V → (ρ '' V) := fun x => ⟨ρ x.1, x.1, x.2, rfl⟩
  have hρV_bij : Function.Bijective ρV_fun :=
    ⟨fun _ _ hxy => Subtype.ext (hinj (congr_arg Subtype.val hxy)),
     fun ⟨_, q, hq, h⟩ => ⟨⟨q, hq⟩, Subtype.ext h⟩⟩
  have hV_comp_type : CompactSpace V := isCompact_iff_compactSpace.mp hV_comp
  let hV_homeo : V ≃ₜ (ρ '' V) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρV_fun hρV_bij)
      ((hcont.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨M, hM_closed, hLM⟩ := exists_closed_complement_of_finiteDimensional L
  have hL_complete : CompleteSpace L := hL_closed.completeSpace_coe
  have hM_complete : CompleteSpace M := hM_closed.completeSpace_coe
  let eLM : (L × M) ≃L[ℝ] A :=
    (Submodule.prodEquivOfIsCompl L M hLM).toContinuousLinearEquivOfContinuous
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd))
  let F : L × M → A := fun p => NormedSpace.exp (p.1 : A) * NormedSpace.exp (p.2 : A)
  have hF_deriv : HasStrictFDerivAt F (eLM : (L × M) →L[ℝ] A) (0, 0) := by
    have h1 : HasStrictFDerivAt (fun p : L × M => NormedSpace.exp (p.1 : A))
        (L.subtypeL.comp (ContinuousLinearMap.fst ℝ L M)) (0, 0) := by
      have := hexp_fderiv.comp (0, 0)
        (L.subtypeL.comp (ContinuousLinearMap.fst ℝ L M)).hasStrictFDerivAt
      simpa using this
    have h2 : HasStrictFDerivAt (fun p : L × M => NormedSpace.exp (p.2 : A))
        (M.subtypeL.comp (ContinuousLinearMap.snd ℝ L M)) (0, 0) := by
      have := hexp_fderiv.comp (0, 0)
        (M.subtypeL.comp (ContinuousLinearMap.snd ℝ L M)).hasStrictFDerivAt
      simpa using this
    have hmul := (ContinuousLinearMap.mul ℝ A).hasStrictFDerivAt_of_bilinear h1 h2
    have hderiv_eq :
        ((ContinuousLinearMap.precompR (L × M) (ContinuousLinearMap.mul ℝ A))
            (NormedSpace.exp ((0 : L) : A)))
          (M.subtypeL.comp (ContinuousLinearMap.snd ℝ L M)) +
        ((ContinuousLinearMap.precompL (L × M) (ContinuousLinearMap.mul ℝ A))
            (L.subtypeL.comp (ContinuousLinearMap.fst ℝ L M)))
          (NormedSpace.exp ((0 : M) : A)) =
        (eLM : (L × M) →L[ℝ] A) := by
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      change NormedSpace.exp (0 : A) * (y : A) + (x : A) * NormedSpace.exp (0 : A) =
        (x : A) + (y : A)
      simp [NormedSpace.exp_zero, add_comm]
    rw [hderiv_eq] at hmul
    exact hmul
  let eF := hF_deriv.toOpenPartialHomeomorph F
  have heF0 : ((0 : L), (0 : M)) ∈ eF.source := hF_deriv.mem_toOpenPartialHomeomorph_source
  have heF1 : (1 : A) ∈ eF.target := by
    have := eF.map_source heF0
    simpa [eF, F, NormedSpace.exp_zero] using this
  have heF_symm_1 : eF.symm 1 = (0, 0) := by
    have := eF.left_inv heF0
    simpa [eF, F, NormedSpace.exp_zero] using this
  obtain ⟨r₁, hr₁_pos, _⟩ := Metric.isOpen_iff.mp eF.open_source (0, 0) heF0
  set r_loc : ℝ := min (min r₁ r_W) (r_exp / 8)
  have hr_loc_pos : 0 < r_loc := lt_min (lt_min hr₁_pos hr_W_pos) (by positivity)
  refine ⟨r_loc, hr_loc_pos, le_trans (min_le_left _ _) (min_le_right _ _), min_le_right _ _, ?_⟩
  by_contra hno
  push Not at hno
  let Bad : Set Q := {q : Q | ¬ ∃ X ∈ L, ‖X‖ < r_loc ∧ ρ q = NormedSpace.exp X}
  have hBad_freq : ∃ᶠ q in nhds (1 : Q), q ∈ Bad := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨q, hqU, hqBad⟩ := hno U hU
    exact ⟨q, hqU, fun ⟨X, hXL, hXlt, hEq⟩ => hqBad X hXL hXlt hEq⟩
  let l : Filter Q := nhds (1 : Q) ⊓ 𝓟 Bad
  have hl_ne : l.NeBot := Filter.frequently_iff_neBot.mp hBad_freq
  have hρ_tend : Tendsto ρ l (nhds (1 : A)) := by
    have := hcont.continuousAt.tendsto.mono_left (inf_le_left : l ≤ nhds (1 : Q))
    rwa [hρ1] at this
  have heF_symm_cont : ContinuousAt eF.symm 1 :=
    eF.continuousOn_symm.continuousAt (eF.open_target.mem_nhds heF1)
  have hxy_tend : Tendsto (fun q => eF.symm (ρ q)) l (nhds ((0 : L), (0 : M))) := by
    have := heF_symm_cont.tendsto.comp hρ_tend
    rwa [heF_symm_1] at this
  let xof (q : Q) : L := (eF.symm (ρ q)).1
  let yof (q : Q) : M := (eF.symm (ρ q)).2
  have hx_tend : Tendsto xof l (nhds (0 : L)) := continuous_fst.continuousAt.tendsto.comp hxy_tend
  have hy_tend : Tendsto yof l (nhds (0 : M)) := continuous_snd.continuousAt.tendsto.comp hxy_tend
  have hev_setup : ∀ᶠ q in l,
      ρ q ∈ eF.target ∧ ‖(xof q : A)‖ < r_loc ∧ ‖(yof q : A)‖ < r_loc ∧ (yof q : A) ≠ 0 := by
    have h1 := hρ_tend.eventually (eF.open_target.mem_nhds heF1)
    have h2 := hx_tend.eventually (ball_mem_nhds (0 : L) hr_loc_pos)
    have h3 := hy_tend.eventually (ball_mem_nhds (0 : M) hr_loc_pos)
    have h4 : ∀ᶠ q in l, q ∈ Bad :=
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hqBad
    have hxn : ‖(xof q : A)‖ < r_loc := by simpa [mem_ball_zero_iff] using hq2
    have hyn : ‖(yof q : A)‖ < r_loc := by simpa [mem_ball_zero_iff] using hq3
    refine ⟨hq1, hxn, hyn, fun hy0 => hqBad ⟨(xof q : A), (xof q).2, hxn, ?_⟩⟩
    have hF := eF.right_inv hq1
    change NormedSpace.exp (xof q : A) * NormedSpace.exp (yof q : A) = ρ q at hF
    rw [hy0, NormedSpace.exp_zero, mul_one] at hF
    exact hF.symm
  have hgx_mem : ∀ q : Q, ‖(xof q : A)‖ ≤ r_W → NormedSpace.exp (xof q : A) ∈ ρ '' V :=
    fun q hq => Set.image_mono hW_sub_V
      (by simpa using hL_ball_in_W (xof q : A) (xof q).2 hq 1 (by norm_num))
  let gx (q : Q) : Q :=
    if h : ‖(xof q : A)‖ ≤ r_W then
      (hV_homeo.symm ⟨NormedSpace.exp (xof q : A), hgx_mem q h⟩).1
    else 1
  let zof (q : Q) : Q := (gx q)⁻¹ * q
  have hgx_tend : Tendsto gx l (nhds (1 : Q)) := by
    have hev_le : ∀ᶠ q in l, ‖(xof q : A)‖ ≤ r_W :=
      hev_setup.mono fun q h => le_of_lt
        (lt_of_lt_of_le h.2.1 (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hρgx_tend : Tendsto (fun q => NormedSpace.exp (xof q : A)) l (nhds (1 : A)) := by
      have h1' : Tendsto (fun q => (xof q : A)) l (nhds (0 : A)) :=
        continuous_subtype_val.continuousAt.tendsto.comp hx_tend
      have h2' : Tendsto (fun q => NormedSpace.exp (xof q : A)) l
          (nhds (NormedSpace.exp (0 : A))) := hexp_cont.continuousAt.tendsto.comp h1'
      rwa [NormedSpace.exp_zero] at h2'
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    have h1V : (1 : Q) ∈ V := mem_of_mem_nhds hV_mem
    have hρ1V : (1 : A) ∈ ρ '' V := ⟨1, h1V, hρ1⟩
    have hsymm_1 : hV_homeo.symm ⟨1, hρ1V⟩ = ⟨1, h1V⟩ := by
      apply hV_homeo.injective; rw [hV_homeo.apply_symm_apply]; exact Subtype.ext hρ1.symm
    have hpre : (Subtype.val ∘ hV_homeo.symm) ⁻¹' U ∈ nhds (⟨1, hρ1V⟩ : ρ '' V) :=
      (continuous_subtype_val.comp hV_homeo.symm.continuous).continuousAt.preimage_mem_nhds
        (by simpa [hsymm_1] using hU)
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hpre
    obtain ⟨O, hO, hOsub⟩ := hpre
    filter_upwards [hev_le, hρgx_tend.eventually hO] with q hqle hqO
    simp only [gx, dif_pos hqle]
    exact hOsub hqO
  have hz_tend : Tendsto zof l (nhds (1 : Q)) := by
    have hq_tend : Tendsto id l (nhds (1 : Q)) := Filter.tendsto_id.mono_left inf_le_left
    simpa using hgx_tend.inv.mul hq_tend
  have hev_ρz : ∀ᶠ q in l,
      ρ (zof q) = NormedSpace.exp (yof q : A) ∧ zof q ∈ W ∧ zof q ≠ 1 ∧
      ‖(yof q : A)‖ < r_loc := by
    filter_upwards [hev_setup, hz_tend.eventually hW_mem] with q hq hzW
    have hle : ‖(xof q : A)‖ ≤ r_W :=
      le_of_lt (lt_of_lt_of_le hq.2.1 (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hρgx : ρ (gx q) = NormedSpace.exp (xof q : A) := by
      simp only [gx, dif_pos hle]
      exact congr_arg Subtype.val
        (hV_homeo.apply_symm_apply ⟨NormedSpace.exp (xof q : A), hgx_mem q hle⟩)
    have hF : NormedSpace.exp (xof q : A) * NormedSpace.exp (yof q : A) = ρ q := by
      have := eF.right_inv hq.1; simpa [eF, F] using this
    have hρz : ρ (zof q) = NormedSpace.exp (yof q : A) := by
      have hinv : ρ (gx q)⁻¹ = NormedSpace.exp (-(xof q : A)) := by
        have hmul : NormedSpace.exp (-(xof q : A)) * ρ (gx q) = 1 := by
          rw [hρgx, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
            neg_add_cancel, NormedSpace.exp_zero]
        have hmul2 : ρ (gx q) * ρ (gx q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        calc ρ (gx q)⁻¹ = 1 * ρ (gx q)⁻¹ := (one_mul _).symm
          _ = (NormedSpace.exp (-(xof q : A)) * ρ (gx q)) * ρ (gx q)⁻¹ := by rw [hmul]
          _ = NormedSpace.exp (-(xof q : A)) * (ρ (gx q) * ρ (gx q)⁻¹) := mul_assoc _ _ _
          _ = NormedSpace.exp (-(xof q : A)) := by rw [hmul2, mul_one]
      simp only [zof, map_mul, hinv, ← hF, ← mul_assoc]
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
        neg_add_cancel, NormedSpace.exp_zero, one_mul]
    have hz_ne : zof q ≠ 1 := by
      intro hz1
      have hexp1 : NormedSpace.exp (yof q : A) = 1 := by rw [← hρz, hz1, hρ1]
      have hy_src : (yof q : A) ∈ eExp.source :=
        hr_exp_cb (by
          rw [mem_closedBall_zero_iff]
          exact le_of_lt (lt_of_lt_of_le hq.2.2.1 (le_trans (min_le_right _ _) (by linarith))))
      have hy0 : (yof q : A) = 0 := by
        calc (yof q : A) = eExp.symm (eExp (yof q : A)) := (eExp.left_inv hy_src).symm
          _ = eExp.symm 1 := by rw [heExp, hexp1]
          _ = 0 := he_symm_1
      exact hq.2.2.2 hy0
    exact ⟨hρz, hzW, hz_ne, hq.2.2.1⟩
  have hex_esc : ∀ q : Q, zof q ≠ 1 → ∃ m : ℕ, zof q ^ m ∉ W := by
    intro q hne
    by_contra hall
    push Not at hall
    have hlt : ∀ m : ℕ, ‖(ρ (zof q)) ^ m - 1‖ < (1 : ℝ) / 2 := fun m => by
      rw [← map_pow]; exact hV_ρ_lt_half _ (hW_sub_V (hall m))
    exact hne (hinj ((eq_one_of_norm_pow_sub_one_lt_half hlt).trans hρ1.symm))
  let mof (q : Q) : ℕ := if h : zof q ≠ 1 then Nat.find (hex_esc q h) else 1
  let K₀ : Set A := (eExp.symm '' (ρ '' (V \ interior W))) ∩ (M : Set A)
  have hK₀_comp : IsCompact K₀ :=
    ((hVW_comp.image hcont).image_of_continuousOn
      (eExp.continuousOn_symm.mono fun _ ⟨q, hq, h⟩ =>
        h ▸ (hε₀_sub (hV_ρ q hq.1)).1)).inter_right hM_closed
  have h0_not_K₀ : (0 : A) ∉ K₀ := by
    rintro ⟨⟨T, ⟨q, hq, rfl⟩, hsym⟩, _⟩
    have hT : ρ q ∈ eExp.target := (hε₀_sub (hV_ρ q hq.1)).1
    have h1' : ρ q = 1 := by
      calc ρ q = eExp (eExp.symm (ρ q)) := (eExp.right_inv hT).symm
        _ = NormedSpace.exp 0 := by rw [hsym, heExp]
        _ = 1 := NormedSpace.exp_zero
    exact h1_not_VW ⟨q, hq, h1'⟩
  have hev_m : ∀ᶠ q in l,
      1 ≤ mof q ∧ (∀ j ≤ mof q, zof q ^ j ∈ V) ∧
      ((mof q : ℕ) : ℝ) • (yof q : A) ∈ K₀ := by
    filter_upwards [hev_ρz] with q ⟨hρz, hzW, hz_ne, hy_lt⟩
    have hm_def : mof q = Nat.find (hex_esc q hz_ne) := dif_pos hz_ne
    have hm_out : zof q ^ mof q ∉ W := by rw [hm_def]; exact Nat.find_spec (hex_esc q hz_ne)
    have hm_min : ∀ j < mof q, zof q ^ j ∈ W := fun j hj => by
      rw [hm_def] at hj
      exact Classical.not_not.mp (Nat.find_min (hex_esc q hz_ne) hj)
    have hm_pos : 1 ≤ mof q := by
      rcases Nat.eq_zero_or_pos (mof q) with h0 | hpos
      · exfalso; apply hm_out; rw [h0, pow_zero]; exact mem_of_mem_nhds hW_mem
      · exact hpos
    have hjV : ∀ j ≤ mof q, zof q ^ j ∈ V := fun j hj => by
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact hW_sub_V (hm_min j hlt)
      · have hsub : mof q = (mof q - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
        rw [hsub, pow_succ]
        exact hWW_sub_V _ (hm_min (mof q - 1) (by omega)) _ hzW
    have hm_VW : zof q ^ mof q ∈ V \ interior W :=
      ⟨hjV (mof q) le_rfl, fun hint => hm_out (interior_subset hint)⟩
    have hind : ∀ j ≤ mof q,
        ‖((j : ℕ) : ℝ) • (yof q : A)‖ < r_exp / 4 ∧
        eExp.symm (ρ (zof q ^ j)) = ((j : ℕ) : ℝ) • (yof q : A) := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨?_, ?_⟩
        · simp only [Nat.cast_zero, zero_smul, norm_zero]; positivity
        · simp only [Nat.cast_zero, zero_smul, pow_zero, hρ1, he_symm_1]
      | succ k ihk =>
        have hk := ihk (by omega)
        have hnorm_step : ‖((k + 1 : ℕ) : ℝ) • (yof q : A)‖ < r_exp / 2 := by
          have hsplit : ((k + 1 : ℕ) : ℝ) • (yof q : A) =
              ((k : ℕ) : ℝ) • (yof q : A) + (yof q : A) := by
            push_cast; rw [add_smul, one_smul]
          rw [hsplit]
          have hylt8 : ‖(yof q : A)‖ < r_exp / 8 := lt_of_lt_of_le hy_lt (min_le_right _ _)
          calc ‖((k : ℕ) : ℝ) • (yof q : A) + (yof q : A)‖
              ≤ ‖((k : ℕ) : ℝ) • (yof q : A)‖ + ‖(yof q : A)‖ := norm_add_le _ _
            _ < r_exp / 4 + r_exp / 8 := add_lt_add hk.1 hylt8
            _ < r_exp / 2 := by linarith
        have hsrc : ((k + 1 : ℕ) : ℝ) • (yof q : A) ∈ eExp.source :=
          hr_exp_cb (by rw [mem_closedBall_zero_iff]; exact le_of_lt hnorm_step)
        have hρpow : ρ (zof q ^ (k + 1)) = NormedSpace.exp (((k + 1 : ℕ) : ℝ) • (yof q : A)) := by
          rw [map_pow, hρz, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
        have heq : eExp.symm (ρ (zof q ^ (k + 1))) = ((k + 1 : ℕ) : ℝ) • (yof q : A) := by
          rw [hρpow, ← heExp]; exact eExp.left_inv hsrc
        have hball : eExp.symm (ρ (zof q ^ (k + 1))) ∈ ball (0 : A) (r_exp / 4) :=
          (hε₀_sub (hV_ρ _ (hjV (k + 1) hj))).2
        rw [heq, mem_ball_zero_iff] at hball
        exact ⟨hball, heq⟩
    have hm_eq := (hind (mof q) le_rfl).2
    refine ⟨hm_pos, hjV, ⟨ρ (zof q ^ mof q), ⟨zof q ^ mof q, hm_VW, rfl⟩, hm_eq⟩,
      M.smul_mem _ (yof q).2⟩
  let mY (q : Q) : A := ((mof q : ℕ) : ℝ) • (yof q : A)
  have hK₀_mem : K₀ ∈ Filter.map mY l := Filter.mem_map.mpr (hev_m.mono fun _ h => h.2.2)
  obtain ⟨Y, hYK₀, hYcl⟩ := hK₀_comp.exists_clusterPt (f := Filter.map mY l)
    (Filter.le_principal_iff.mpr hK₀_mem)
  have hYM : Y ∈ M := hYK₀.2
  have hYne : Y ≠ 0 := fun h0 => h0_not_K₀ (h0 ▸ hYK₀)
  let l₁ : Filter Q := l ⊓ Filter.comap mY (nhds Y)
  have hl₁_ne : l₁.NeBot := by
    have hpush : Filter.map mY l₁ = Filter.map mY l ⊓ nhds Y := Filter.push_pull mY l (nhds Y)
    have hne_map : (Filter.map mY l₁).NeBot := by rw [hpush, inf_comm]; exact hYcl.neBot
    exact (Filter.map_neBot_iff mY).mp hne_map
  have hmY_tend : Tendsto mY l₁ (nhds Y) := Filter.tendsto_comap.mono_left inf_le_right
  have hy_tend₁ : Tendsto (fun q => (yof q : A)) l₁ (nhds (0 : A)) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hy_tend).mono_left inf_le_left
  have hm_atTop : Tendsto (fun q => (mof q : ℝ)) l₁ atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hYne
    have hnormY : ∀ᶠ q in l₁, ‖Y‖ / 2 < ‖mY q‖ :=
      hmY_tend.norm.eventually (lt_mem_nhds (by linarith))
    have hynorm : ∀ᶠ q in l₁, ‖(yof q : A)‖ < ‖Y‖ / (2 * (max B 0 + 1)) :=
      hy_tend₁.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity))
    filter_upwards [hnormY, hynorm] with q hqY hqy
    have hmY_norm : ‖mY q‖ = (mof q : ℝ) * ‖(yof q : A)‖ := by
      simp only [mY, norm_smul, Real.norm_natCast]
    rw [hmY_norm] at hqY
    have h1' : ‖Y‖ / 2 < (mof q : ℝ) * (‖Y‖ / (2 * (max B 0 + 1))) :=
      lt_of_lt_of_le hqY (mul_le_mul_of_nonneg_left (le_of_lt hqy) (Nat.cast_nonneg _))
    have hpos : 0 < ‖Y‖ / (2 * (max B 0 + 1)) := by positivity
    have h2' : (max B 0 + 1) * (‖Y‖ / (2 * (max B 0 + 1))) <
        (mof q : ℝ) * (‖Y‖ / (2 * (max B 0 + 1))) := by
      calc (max B 0 + 1) * (‖Y‖ / (2 * (max B 0 + 1))) = ‖Y‖ / 2 := by
            field_simp [show max B 0 + 1 ≠ 0 by positivity]
        _ < (mof q : ℝ) * (‖Y‖ / (2 * (max B 0 + 1))) := h1'
    have h3' : max B 0 + 1 < (mof q : ℝ) := lt_of_mul_lt_mul_right h2' hpos.le
    linarith [le_max_left B 0]
  have hYL : Y ∈ L := by
    rw [hL_iff]
    refine ⟨1, one_pos, fun t ht => ?_⟩
    have hpos_case : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → NormedSpace.exp (s • Y) ∈ ρ '' V := by
      intro s hs0 hs1
      let jof (q : Q) : ℕ := Nat.floor (s * (mof q : ℝ))
      have hratio : Tendsto (fun q => (jof q : ℝ) / (mof q : ℝ)) l₁ (nhds s) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hm_atTop.eventually (eventually_gt_atTop (max (1 / ε) 0))] with q hq
        have hmpos : (0 : ℝ) < mof q := lt_of_le_of_lt (le_max_right _ _) hq
        have h1ε : 1 / ε < (mof q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq
        have hfl1 : (jof q : ℝ) ≤ s * (mof q : ℝ) := Nat.floor_le (by positivity)
        have hfl2 : s * (mof q : ℝ) - 1 < (jof q : ℝ) := by
          linarith [Nat.lt_floor_add_one (s * (mof q : ℝ))]
        rw [Real.dist_eq, abs_lt]
        constructor
        · have : -(1 / (mof q : ℝ)) < (jof q : ℝ) / (mof q : ℝ) - s := by
            rw [div_sub' hmpos.ne', ← neg_div]
            exact div_lt_div_of_pos_right (by linarith) hmpos
          have hεm : 1 / (mof q : ℝ) < ε := (div_lt_iff₀ hmpos).mpr (by
            have := (div_lt_iff₀ hε).mp h1ε; linarith)
          linarith
        · have : (jof q : ℝ) / (mof q : ℝ) - s ≤ 0 := by
            rw [sub_nonpos, div_le_iff₀ hmpos]; exact hfl1
          linarith
      have hsmul_tend : Tendsto (fun q => ((jof q : ℕ) : ℝ) • (yof q : A)) l₁ (nhds (s • Y)) := by
        have hprod : Tendsto (fun q => ((jof q : ℝ) / (mof q : ℝ)) • mY q) l₁ (nhds (s • Y)) :=
          hratio.smul hmY_tend
        refine hprod.congr' ?_
        filter_upwards [hev_m.filter_mono inf_le_left] with q hqm
        have hmne : (mof q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [mY, smul_smul, div_mul_cancel₀ _ hmne]
      have hexp_tend : Tendsto (fun q => NormedSpace.exp (((jof q : ℕ) : ℝ) • (yof q : A)))
          l₁ (nhds (NormedSpace.exp (s • Y))) :=
        hexp_cont.continuousAt.tendsto.comp hsmul_tend
      have hev_in : ∀ᶠ q in l₁, NormedSpace.exp (((jof q : ℕ) : ℝ) • (yof q : A)) ∈ ρ '' V := by
        filter_upwards [hev_ρz.filter_mono inf_le_left, hev_m.filter_mono inf_le_left]
          with q ⟨hρz, _, _, _⟩ ⟨_, hjV, _⟩
        have hjle : jof q ≤ mof q := by
          have : (jof q : ℝ) ≤ (mof q : ℝ) :=
            le_trans (Nat.floor_le (by positivity))
              (by nlinarith [Nat.cast_nonneg (α := ℝ) (mof q)])
          exact_mod_cast this
        refine ⟨zof q ^ jof q, hjV (jof q) hjle, ?_⟩
        rw [map_pow, hρz, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
      exact (hV_comp.image hcont).isClosed.mem_of_tendsto hexp_tend hev_in
    by_cases ht0 : 0 ≤ t
    · exact hpos_case t ht0 (abs_le.mp ht).2
    · have hnt0 : 0 ≤ -t := by linarith
      have hnt1 : -t ≤ 1 := by linarith [(abs_le.mp ht).1]
      obtain ⟨q₀, hq₀V, hρq₀⟩ := hpos_case (-t) hnt0 hnt1
      refine ⟨q₀⁻¹, hV_symm q₀ hq₀V, ?_⟩
      have hmul : NormedSpace.exp (t • Y) * ρ q₀ = 1 := by
        rw [hρq₀, ← NormedSpace.exp_add_of_commute
          (((Commute.refl Y).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel,
          zero_smul, NormedSpace.exp_zero]
      have hmul2 : ρ q₀ * ρ q₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      calc ρ q₀⁻¹ = 1 * ρ q₀⁻¹ := (one_mul _).symm
        _ = (NormedSpace.exp (t • Y) * ρ q₀) * ρ q₀⁻¹ := by rw [hmul]
        _ = NormedSpace.exp (t • Y) * (ρ q₀ * ρ q₀⁻¹) := mul_assoc _ _ _
        _ = NormedSpace.exp (t • Y) := by rw [hmul2, mul_one]
  have hY0 : Y = 0 := by
    have hmem : Y ∈ L ⊓ M := ⟨hYL, hYM⟩
    rw [hLM.disjoint.eq_bot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  exact hYne hY0

/-- Main theorem of Section 2: a locally compact Hausdorff group admitting a continuous injective
unitary representation into `H →L[ℂ] H` is a SIN group. -/
theorem faithful_normCont_unitary_implies_sin
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [LocallyCompactSpace Q]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Q →* (H →L[ℂ] H))
    (hcont : Continuous ρ)
    (hunit : ∀ (q : Q) (x y : H), inner ℂ (ρ q x) (ρ q y) = inner ℂ x y)
    (hinj : Function.Injective ρ) :
    IsSINGroup Q := by
  classical
  let A := H →L[ℂ] H
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h1A : ‖(1 : A)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hexp_cont : Continuous (NormedSpace.exp : A → A) := continuous_exp_of_norm_one_le h1A
  have hexp_fderiv : HasStrictFDerivAt (NormedSpace.exp : A → A)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero_of_norm_one_le h1A
  let eExp := hexp_fderiv.toOpenPartialHomeomorph (NormedSpace.exp : A → A)
  have heExp : ∀ x : A, eExp x = NormedSpace.exp x := fun _ => rfl
  have he0 : (0 : A) ∈ eExp.source := hexp_fderiv.mem_toOpenPartialHomeomorph_source
  have he1 : (1 : A) ∈ eExp.target := by
    have := eExp.map_source he0; simpa [heExp, NormedSpace.exp_zero] using this
  have he_symm_1 : eExp.symm 1 = 0 := by
    have := eExp.left_inv he0; simpa [heExp, NormedSpace.exp_zero] using this
  obtain ⟨r_exp, hr_exp_pos, hr_exp⟩ := Metric.isOpen_iff.mp eExp.open_source 0 he0
  have hr_exp_cb : closedBall (0 : A) (r_exp / 2) ⊆ eExp.source :=
    Set.Subset.trans (closedBall_subset_ball (by linarith)) hr_exp
  have hsymm_cont : ContinuousAt eExp.symm 1 :=
    eExp.continuousOn_symm.continuousAt (eExp.open_target.mem_nhds he1)
  have hsymm_pre : eExp.target ∩ eExp.symm ⁻¹' ball (0 : A) (r_exp / 4) ∈ nhds (1 : A) :=
    Filter.inter_mem (eExp.open_target.mem_nhds he1)
      (hsymm_cont.preimage_mem_nhds (by rw [he_symm_1]; exact ball_mem_nhds 0 (by positivity)))
  obtain ⟨ε_V, hε_V_pos, hε_V_ball⟩ := Metric.mem_nhds_iff.mp hsymm_pre
  set ε₀ : ℝ := min (ε_V / 2) (1 / 4)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hε₀_half : ε₀ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε₀_sub : closedBall (1 : A) ε₀ ⊆
      eExp.target ∩ eExp.symm ⁻¹' ball (0 : A) (r_exp / 4) :=
    Set.Subset.trans (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
      hε_V_ball
  have hρ1 : ρ 1 = 1 := map_one ρ
  obtain ⟨V₀, hV₀_comp, hV₀_int, hV₀_sub⟩ := exists_compact_subset
    (isOpen_ball.preimage hcont) (by simp [hρ1, hε₀_pos] : (1 : Q) ∈ ρ ⁻¹' ball (1 : A) ε₀)
  have hV₀_mem : V₀ ∈ nhds (1 : Q) := mem_interior_iff_mem_nhds.mp hV₀_int
  let V : Set Q := V₀ ∩ V₀⁻¹
  have hV_comp : IsCompact V := hV₀_comp.inter hV₀_comp.inv
  have hV_mem : V ∈ nhds (1 : Q) :=
    Filter.inter_mem hV₀_mem ((continuous_inv (G := Q)).continuousAt.preimage_mem_nhds
      (by simpa using hV₀_mem))
  have hV_symm : ∀ x ∈ V, x⁻¹ ∈ V := by rintro x ⟨h1, h2⟩; exact ⟨h2, by simpa using h1⟩
  have hV_ρ : ∀ x ∈ V, ρ x ∈ closedBall (1 : A) ε₀ := fun x hx =>
    ball_subset_closedBall (hV₀_sub hx.1)
  have hmul_pre : (fun p : Q × Q => p.1 * p.2) ⁻¹' interior V ∈ nhds ((1 : Q), (1 : Q)) :=
    continuous_mul.continuousAt.preimage_mem_nhds
      (by simpa using isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV_mem))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul_pre
  obtain ⟨W₁, hW₁, W₂, hW₂, hW12⟩ := hmul_pre
  have hW_int : W₁ ∩ W₂ ∩ interior V ∈ nhds (1 : Q) :=
    Filter.inter_mem (Filter.inter_mem hW₁ hW₂)
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV_mem))
  obtain ⟨W₀, hW₀_comp, hW₀_int, hW₀_sub⟩ := exists_compact_subset
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hW_int)
  have hW₀_mem : W₀ ∈ nhds (1 : Q) := mem_interior_iff_mem_nhds.mp hW₀_int
  let W : Set Q := W₀ ∩ W₀⁻¹
  have hW_comp : IsCompact W := hW₀_comp.inter hW₀_comp.inv
  have hW_mem : W ∈ nhds (1 : Q) :=
    Filter.inter_mem hW₀_mem ((continuous_inv (G := Q)).continuousAt.preimage_mem_nhds
      (by simpa using hW₀_mem))
  have hW_sub_V : W ⊆ V :=
    Set.Subset.trans (fun _ hx => (interior_subset (hW₀_sub hx.1)).2) interior_subset
  have hWW_sub_V : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ V := fun x hx y hy =>
    interior_subset (hW12 (Set.mk_mem_prod (interior_subset (hW₀_sub hx.1)).1.1
      (interior_subset (hW₀_sub hy.1)).1.2))
  have hVW_comp : IsCompact (V \ interior W) := hV_comp.diff isOpen_interior
  have h1_not_VW : (1 : A) ∉ ρ '' (V \ interior W) := by
    rintro ⟨q, hq, hq1⟩
    exact hq.2 (hinj (hq1.trans hρ1.symm) ▸ mem_interior_iff_mem_nhds.mpr hW_mem)
  obtain ⟨δ, hδ_pos, hδ_disj⟩ :=
    Metric.isOpen_iff.mp (hVW_comp.image hcont).isClosed.isOpen_compl 1 h1_not_VW
  -- Invoke Helper 1 & Helper 2
  obtain ⟨L, r_W, hr_W_pos, _, hL_closed, hL_fin, hL_iff, hL_ball_in_W⟩ :=
    lieSubmodule_data h1A ρ hcont hinj eExp heExp r_exp ε₀ hr_exp_pos hε₀_pos hε₀_half
      hr_exp_cb hε₀_sub V W hV_comp hV_mem hV_ρ hW_comp hW_mem hW_sub_V hWW_sub_V δ hδ_pos hδ_disj
  obtain ⟨r_loc, hr_loc_pos, hr_loc_W, hr_loc_exp, U_Q, hU_Q_mem, hU_Q⟩ :=
    cartan_local_exp h1A ρ hcont hinj eExp heExp he0 r_exp ε₀ hr_exp_pos hε₀_half
      hr_exp_cb hε₀_sub V W hV_comp hV_mem hV_symm hV_ρ hW_mem hW_sub_V hWW_sub_V
      L r_W hr_W_pos hL_closed hL_iff hL_ball_in_W
  -- Homeomorphism ρ|_V : V ≃ₜ ρ '' V
  let ρV_fun : V → (ρ '' V) := fun x => ⟨ρ x.1, x.1, x.2, rfl⟩
  have hρV_bij : Function.Bijective ρV_fun :=
    ⟨fun _ _ hxy => Subtype.ext (hinj (congr_arg Subtype.val hxy)),
     fun ⟨_, q, hq, h⟩ => ⟨⟨q, hq⟩, Subtype.ext h⟩⟩
  have hV_comp_type : CompactSpace V := isCompact_iff_compactSpace.mp hV_comp
  let hV_homeo : V ≃ₜ (ρ '' V) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρV_fun hρV_bij)
      ((hcont.comp continuous_subtype_val).subtype_mk _)
  have hψ_mem : ∀ X : L, ‖(X : A)‖ < r_loc → NormedSpace.exp (X : A) ∈ ρ '' V := fun X hX =>
    Set.image_mono hW_sub_V (by
      simpa using hL_ball_in_W (X : A) X.2 (le_of_lt (lt_of_lt_of_le hX hr_loc_W)) 1 (by norm_num))
  -- Prove IsSINGroup Q
  intro U₀ hU₀
  have hW₀_nhds : U₀ ∩ interior V ∈ nhds (1 : Q) :=
    Filter.inter_mem hU₀ (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV_mem))
  obtain ⟨W₀, hW₀_sub, hW₀_open, h1W₀⟩ := mem_nhds_iff.mp hW₀_nhds
  have hW₀_sub_V : W₀ ⊆ V :=
    Set.Subset.trans hW₀_sub (Set.Subset.trans Set.inter_subset_right interior_subset)
  have hVW₀_comp : IsCompact (V \ W₀) := hV_comp.diff hW₀_open
  have h1_not_VW₀ : (1 : A) ∉ ρ '' (V \ W₀) := by
    rintro ⟨q, hq, hq1⟩; exact hq.2 (hinj (hq1.trans hρ1.symm) ▸ h1W₀)
  obtain ⟨ε, hε_pos, hε_disj⟩ :=
    Metric.isOpen_iff.mp (hVW₀_comp.image hcont).isClosed.isOpen_compl 1 h1_not_VW₀
  let Ω : Set Q := ρ ⁻¹' ball (1 : A) ε
  have hΩ_open : IsOpen Ω := isOpen_ball.preimage hcont
  have h1Ω : (1 : Q) ∈ Ω := by simp [Ω, hρ1, hε_pos]
  have hΩ_inv : ∀ g : Q, ∀ x ∈ Ω, g * x * g⁻¹ ∈ Ω := by
    intro g x hx
    simp only [Ω, Set.mem_preimage, mem_ball, dist_eq_norm] at hx ⊢
    rwa [unitary_norm_conj_sub_one ρ hunit]
  let C₀ : Set Q := connectedComponentIn Ω (1 : Q)
  refine ⟨C₀, ?_, ?_, ?_⟩
  · let ψ : L → Q := fun X =>
      if h : ‖(X : A)‖ < r_loc then
        (hV_homeo.symm ⟨NormedSpace.exp (X : A), hψ_mem X h⟩).1
      else 1
    have hψ_cont : ContinuousOn ψ (ball (0 : L) r_loc) := by
      have hcont_sub : Continuous (fun X : ball (0 : L) r_loc =>
          (hV_homeo.symm ⟨NormedSpace.exp (X.1 : A),
            hψ_mem X.1 (mem_ball_zero_iff.mp X.2)⟩).1) :=
        continuous_subtype_val.comp (hV_homeo.symm.continuous.comp
          ((hexp_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont_sub.congr fun X => ?_
      have hlt : ‖(X.1 : A)‖ < r_loc := mem_ball_zero_iff.mp X.2
      simp [Set.domRestrict, ψ, dif_pos hlt]
    have hψ0 : ψ 0 = 1 := by
      have h0lt : ‖((0 : L) : A)‖ < r_loc := by simpa using hr_loc_pos
      simp only [ψ, dif_pos h0lt]
      apply hinj
      have h1' : ρ (hV_homeo.symm ⟨NormedSpace.exp ((0 : L) : A), hψ_mem 0 h0lt⟩).1 =
          NormedSpace.exp ((0 : L) : A) := congr_arg Subtype.val
        (hV_homeo.apply_symm_apply ⟨NormedSpace.exp ((0 : L) : A), hψ_mem 0 h0lt⟩)
      exact h1'.trans (by simp [NormedSpace.exp_zero, hρ1])
    have hψ_pre : ψ ⁻¹' (W₀ ∩ Ω) ∈ nhds (0 : L) :=
      (hψ_cont.continuousAt (ball_mem_nhds 0 hr_loc_pos)).preimage_mem_nhds
        (by rw [hψ0]; exact (hW₀_open.inter hΩ_open).mem_nhds ⟨h1W₀, h1Ω⟩)
    obtain ⟨r_s, hr_s_pos, hr_s⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem hψ_pre (ball_mem_nhds (0 : L) hr_loc_pos))
    have hS_conn : IsPreconnected (ψ '' ball (0 : L) r_s) :=
      (convex_ball (0 : L) r_s).isPreconnected.image ψ
        (hψ_cont.mono fun X hX => (hr_s hX).2)
    have hS_sub_Ω : ψ '' ball (0 : L) r_s ⊆ Ω := by
      rintro _ ⟨X, hX, rfl⟩; exact (hr_s hX).1.2
    have h1_in_S : (1 : Q) ∈ ψ '' ball (0 : L) r_s := ⟨0, mem_ball_self hr_s_pos, hψ0⟩
    have hS_sub_C₀ : ψ '' ball (0 : L) r_s ⊆ C₀ :=
      hS_conn.subset_connectedComponentIn h1_in_S hS_sub_Ω
    have hpre_rs : ρ ⁻¹' (eExp.target ∩ eExp.symm ⁻¹' ball (0 : A) r_s) ∈ nhds (1 : Q) :=
      hcont.continuousAt.preimage_mem_nhds (by
        rw [hρ1]
        exact Filter.inter_mem (eExp.open_target.mem_nhds he1)
          (hsymm_cont.preimage_mem_nhds (by rw [he_symm_1]; exact ball_mem_nhds 0 hr_s_pos)))
    refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hU_Q_mem hV_mem) hpre_rs) ?_
    rintro q ⟨⟨hqU, _⟩, _, hqS⟩
    obtain ⟨X, hXL, hXlt, hρq⟩ := hU_Q q hqU
    have hXsrc : X ∈ eExp.source :=
      hr_exp_cb (by
        rw [mem_closedBall_zero_iff]
        exact le_of_lt (lt_of_lt_of_le hXlt (by linarith)))
    have hXrs : ‖X‖ < r_s := by
      have : eExp.symm (ρ q) = X := by rw [hρq, ← heExp]; exact eExp.left_inv hXsrc
      rw [Set.mem_preimage, this, mem_ball_zero_iff] at hqS
      exact hqS
    apply hS_sub_C₀
    refine ⟨⟨X, hXL⟩, by simpa [mem_ball_zero_iff] using hXrs, ?_⟩
    simp only [ψ, dif_pos hXlt]
    apply hinj
    have := congr_arg Subtype.val
      (hV_homeo.apply_symm_apply ⟨NormedSpace.exp X, hψ_mem ⟨X, hXL⟩ hXlt⟩)
    exact this.trans hρq.symm
  · have hC₀_sub_W₀ : C₀ ⊆ W₀ := by
      have hconn : IsPreconnected C₀ := isPreconnected_connectedComponentIn
      have hC₀_sub_Ω : C₀ ⊆ Ω := connectedComponentIn_subset Ω 1
      have h1C₀ : (1 : Q) ∈ C₀ := mem_connectedComponentIn h1Ω
      have hcl : Ω ∩ closure (Ω ∩ W₀) ⊆ Ω ∩ W₀ := by
        rintro q ⟨hqΩ, hqcl⟩
        have hqV : q ∈ V :=
          closure_minimal (fun _ h => hW₀_sub_V h.2) hV_comp.isClosed hqcl
        refine ⟨hqΩ, ?_⟩
        by_contra hnotW₀
        exact hε_disj hqΩ ⟨q, ⟨hqV, hnotW₀⟩, rfl⟩
      by_contra hnot
      obtain ⟨q, hqC, hqnot⟩ := Set.not_subset.mp hnot
      have hcov : C₀ ⊆ (Ω ∩ W₀) ∪ (closure (Ω ∩ W₀))ᶜ := fun x hx =>
        if hc : x ∈ closure (Ω ∩ W₀) then Or.inl (hcl ⟨hC₀_sub_Ω hx, hc⟩) else Or.inr hc
      obtain ⟨u, _, hu1, hu2⟩ := hconn (Ω ∩ W₀) (closure (Ω ∩ W₀))ᶜ
        (hΩ_open.inter hW₀_open) isClosed_closure.isOpen_compl hcov
        ⟨1, h1C₀, h1Ω, h1W₀⟩
        ⟨q, hqC, fun hc => hqnot (hcl ⟨hC₀_sub_Ω hqC, hc⟩).2⟩
      exact hu2 (subset_closure hu1)
    exact Set.Subset.trans hC₀_sub_W₀ (Set.Subset.trans hW₀_sub Set.inter_subset_left)
  · intro g x hx
    let cg : Q → Q := fun y => g * y * g⁻¹
    have hcg_cont : Continuous cg := (continuous_const.mul continuous_id).mul continuous_const
    have hcg_conn : IsPreconnected (cg '' C₀) :=
      isPreconnected_connectedComponentIn.image cg hcg_cont.continuousOn
    have hcg_1 : (1 : Q) ∈ cg '' C₀ := ⟨1, mem_connectedComponentIn h1Ω, by simp [cg]⟩
    have hcg_sub : cg '' C₀ ⊆ Ω := by
      rintro _ ⟨y, hy, rfl⟩
      exact hΩ_inv g y (connectedComponentIn_subset Ω 1 hy)
    exact hcg_conn.subset_connectedComponentIn hcg_1 hcg_sub ⟨x, hx, rfl⟩

end FaithfulUnitarySIN


end PartA

namespace PartB

open Filter Topology

/-! ### B0: Generic `lp` shift & coordinatewise norm-bound helpers on an abstract type `Q` -/

lemma ennr_two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

lemma ennr_two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num

/-- Twisted left-shift operator `(f ↦ fun c => U c (f (q⁻¹ * c)))` on `lp (fun _ : Q => H₀) 2`. -/
noncomputable def lpTwistedShift
    {Q : Type u} {H₀ : Type v} [Group Q] [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (q : Q) (U : Q → H₀ →L[ℂ] H₀) (hU : ∀ c v, ‖U c v‖ = ‖v‖) :
    lp (fun _ : Q => H₀) 2 →L[ℂ] lp (fun _ : Q => H₀) 2 := by
  have hmem : ∀ f : lp (fun _ : Q => H₀) 2,
      Memℓp (fun c : Q => U c (f (q⁻¹ * c))) 2 := by
    intro f
    rw [memℓp_gen_iff ennr_two_toReal_pos]
    have hf : Summable (fun c : Q => ‖f c‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff ennr_two_toReal_pos).mp (lp.memℓp f)
    have hfun : (fun c : Q => ‖U c (f (q⁻¹ * c))‖ ^ (2 : ENNReal).toReal) =
        (fun c : Q => ‖f (q⁻¹ * c)‖ ^ (2 : ENNReal).toReal) := by
      ext c; rw [hU]
    rw [hfun]
    exact (Equiv.mulLeft q⁻¹).summable_iff.mpr hf
  let toFun (f : lp (fun _ : Q => H₀) 2) : lp (fun _ : Q => H₀) 2 :=
    ⟨fun c => U c (f (q⁻¹ * c)), hmem f⟩
  have hnorm : ∀ f : lp (fun _ : Q => H₀) 2, ‖toFun f‖ = ‖f‖ := by
    intro f
    rw [lp.norm_eq_tsum_rpow ennr_two_toReal_pos, lp.norm_eq_tsum_rpow ennr_two_toReal_pos]
    congr 1
    have hfun : (fun c : Q => ‖U c (f (q⁻¹ * c))‖ ^ (2 : ENNReal).toReal) =
        (fun c : Q => ‖f (q⁻¹ * c)‖ ^ (2 : ENNReal).toReal) := by
      ext c; rw [hU]
    rw [hfun]
    exact Equiv.tsum_eq (Equiv.mulLeft q⁻¹) (fun c => ‖f c‖ ^ (2 : ENNReal).toReal)
  exact LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun f g => by ext c; exact map_add (U c) _ _
      map_smul' := fun a f => by ext c; exact map_smul (U c) a _ }
    1 (fun f => by rw [one_mul]; exact le_of_eq (hnorm f))

lemma lpTwistedShift_apply
    {Q : Type u} {H₀ : Type v} [Group Q] [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (q : Q) (U : Q → H₀ →L[ℂ] H₀) (hU : ∀ c v, ‖U c v‖ = ‖v‖)
    (f : lp (fun _ : Q => H₀) 2) (c : Q) :
    lpTwistedShift q U hU f c = U c (f (q⁻¹ * c)) := rfl

lemma lp_opNorm_le_of_coord
    {Q : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (L : lp (fun _ : Q => H₀) 2 →L[ℂ] lp (fun _ : Q => H₀) 2) {C : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ (f : lp (fun _ : Q => H₀) 2) (c : Q), ‖L f c‖ ≤ C * ‖f c‖) :
    ‖L‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound L hC fun f => ?_
  rw [lp.norm_eq_tsum_rpow ennr_two_toReal_pos, lp.norm_eq_tsum_rpow ennr_two_toReal_pos,
    ennr_two_toReal]
  have hpt : ∀ c : Q, ‖L f c‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ‖f c‖ ^ (2 : ℝ) := fun c => by
    rw [← Real.mul_rpow hC (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hcoord f c) (by norm_num)
  have hsum_f : Summable (fun c : Q => ‖f c‖ ^ (2 : ℝ)) := by
    have := (memℓp_gen_iff ennr_two_toReal_pos).mp (lp.memℓp f)
    rwa [ennr_two_toReal] at this
  have hsum_lhs : Summable (fun c : Q => ‖L f c‖ ^ (2 : ℝ)) := by
    have := (memℓp_gen_iff ennr_two_toReal_pos).mp (lp.memℓp (L f))
    rwa [ennr_two_toReal] at this
  have htsum : (∑' c : Q, ‖L f c‖ ^ (2 : ℝ)) ≤ C ^ (2 : ℝ) * ∑' c : Q, ‖f c‖ ^ (2 : ℝ) := by
    rw [← tsum_mul_left]
    exact hsum_lhs.tsum_le_tsum hpt (hsum_f.mul_left _)
  have hnn_lhs : 0 ≤ ∑' c : Q, ‖L f c‖ ^ (2 : ℝ) :=
    tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hnn_f : 0 ≤ ∑' c : Q, ‖f c‖ ^ (2 : ℝ) :=
    tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  calc (∑' c : Q, ‖L f c‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (C ^ (2 : ℝ) * ∑' c : Q, ‖f c‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow hnn_lhs htsum (by norm_num)
    _ = (C ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∑' c : Q, ‖f c‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.mul_rpow (Real.rpow_nonneg hC _) hnn_f
    _ = C * (∑' c : Q, ‖f c‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_mul hC]; norm_num

/-! ### B1: Compact symmetric conjugation-invariant neighborhoods in a LCH SIN group -/

lemma exists_compact_symm_conjInv_nhds
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [LocallyCompactSpace S]
    (hsin : IsSINGroup S) {U : Set S} (hU : U ∈ nhds (1 : S)) :
    ∃ V : Set S, IsCompact V ∧ V ∈ nhds (1 : S) ∧ V ⊆ U ∧
      (∀ x ∈ V, x⁻¹ ∈ V) ∧ (∀ g : S, ∀ x ∈ V, g * x * g⁻¹ ∈ V) := by
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨V₀, hV₀_mem, hV₀_sub, hV₀_conj⟩ := hsin K (mem_interior_iff_mem_nhds.mp hK_int)
  let V₁ : Set S := V₀ ∩ V₀⁻¹
  let V : Set S := closure V₁
  have hV₁_mem : V₁ ∈ nhds (1 : S) :=
    Filter.inter_mem hV₀_mem ((continuous_inv (G := S)).continuousAt.preimage_mem_nhds
      (by simpa using hV₀_mem))
  have hV_sub_K : V ⊆ K :=
    closure_minimal (Set.Subset.trans Set.inter_subset_left hV₀_sub) hK_comp.isClosed
  refine ⟨V, hK_comp.of_isClosed_subset isClosed_closure hV_sub_K,
    Filter.mem_of_superset hV₁_mem subset_closure,
    Set.Subset.trans hV_sub_K (Set.Subset.trans hK_sub interior_subset), ?_, ?_⟩
  · intro x hx
    have hV₁_symm : (fun y : S => y⁻¹) '' V₁ ⊆ V₁ := by
      rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy2, by simpa using hy1⟩
    have hcl := image_closure_subset_closure_image (s := V₁) (f := fun y : S => y⁻¹) continuous_inv
    exact closure_mono hV₁_symm (hcl ⟨x, hx, rfl⟩)
  · intro g x hx
    have hV₁_conj : (fun y : S => g * y * g⁻¹) '' V₁ ⊆ V₁ := by
      rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨hV₀_conj g y hy1, ?_⟩
      change (g * y * g⁻¹)⁻¹ ∈ V₀
      have heq : (g * y * g⁻¹)⁻¹ = g * y⁻¹ * g⁻¹ := by group
      rw [heq]
      exact hV₀_conj g y⁻¹ hy2
    have hcont_c : Continuous (fun y : S => g * y * g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hcl := image_closure_subset_closure_image (s := V₁) hcont_c
    exact closure_mono hV₁_conj (hcl ⟨x, hx, rfl⟩)

/-! ### B1.5: Discrete quotient separation when `s₀ ∉ S₁` -/

lemma normCont_sep_of_open_normal_not_mem
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    (S₁ : Subgroup S) [S₁.Normal] (hopen : IsOpen (S₁ : Set S))
    {s₀ : S} (hs₀ : s₀ ∉ S₁) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : S →* (H →L[ℂ] H)),
      IsNormContUnitaryRep S H ρ ∧ ρ s₀ ≠ 1 := by
  classical
  let shiftL (q : S ⧸ S₁) : lp (fun _ : S ⧸ S₁ => ℂ) 2 →L[ℂ] lp (fun _ : S ⧸ S₁ => ℂ) 2 :=
    lpTwistedShift q (fun _ => 1) (fun _ _ => rfl)
  let ρ : S →* (lp (fun _ : S ⧸ S₁ => ℂ) 2 →L[ℂ] lp (fun _ : S ⧸ S₁ => ℂ) 2) :=
    { toFun := fun s => shiftL (QuotientGroup.mk s)
      map_one' := by
        ext f c
        change (1 : ℂ →L[ℂ] ℂ) (f ((QuotientGroup.mk (1 : S) : S ⧸ S₁)⁻¹ * c)) = f c
        simp
      map_mul' := fun s t => by
        ext f c
        change (1 : ℂ →L[ℂ] ℂ) (f ((QuotientGroup.mk (s * t) : S ⧸ S₁)⁻¹ * c)) =
          (1 : ℂ →L[ℂ] ℂ) ((1 : ℂ →L[ℂ] ℂ)
            (f ((QuotientGroup.mk t : S ⧸ S₁)⁻¹ * ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c))))
        rw [QuotientGroup.mk_mul, mul_inv_rev, mul_assoc]
        rfl }
  refine ⟨lp (fun _ : S ⧸ S₁ => ℂ) 2, inferInstance, inferInstance, inferInstance, ρ,
    ⟨?_, ?_⟩, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro s
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    have hcos : (fun x => s * x) '' (S₁ : Set S) ∈ nhds s := by
      have hopen' : IsOpen ((fun x => s * x) '' (S₁ : Set S)) :=
        (Homeomorph.mulLeft s).isOpenMap _ hopen
      exact hopen'.mem_nhds ⟨1, S₁.one_mem, mul_one s⟩
    refine Filter.mem_of_superset hcos ?_
    rintro _ ⟨h, hh, rfl⟩
    have hmk : QuotientGroup.mk (s * h) = (QuotientGroup.mk s : S ⧸ S₁) := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
    change shiftL (QuotientGroup.mk s) = shiftL (QuotientGroup.mk (s * h))
    rw [hmk]
  · intro s x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact Equiv.tsum_eq (Equiv.mulLeft (QuotientGroup.mk s : S ⧸ S₁)⁻¹)
      (fun c => inner ℂ (x c) (y c))
  · intro hEq
    let e1 : lp (fun _ : S ⧸ S₁ => ℂ) 2 := lp.single 2 (1 : S ⧸ S₁) (1 : ℂ)
    have hv := congr_arg
      (fun T : lp (fun _ : S ⧸ S₁ => ℂ) 2 →L[ℂ] lp (fun _ : S ⧸ S₁ => ℂ) 2 =>
        T e1 (QuotientGroup.mk s₀)) hEq
    change (1 : ℂ →L[ℂ] ℂ) (e1 ((QuotientGroup.mk s₀ : S ⧸ S₁)⁻¹ * QuotientGroup.mk s₀)) =
      e1 (QuotientGroup.mk s₀) at hv
    rw [inv_mul_cancel] at hv
    change e1 1 = e1 (QuotientGroup.mk s₀) at hv
    have hne : (QuotientGroup.mk s₀ : S ⧸ S₁) ≠ 1 := fun h =>
      hs₀ ((QuotientGroup.eq_one_iff s₀).mp h)
    simp only [e1, lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hv
    exact one_ne_zero hv

/-! ### B2: Kakutani–Kodaira reduction to second-countable σ-compact open normal subgroup -/

lemma exists_kakutani_seq
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [LocallyCompactSpace S]
    (hsin : IsSINGroup S) (V₀ : Set S)
    (hV₀_comp : IsCompact V₀) (hV₀_mem : V₀ ∈ nhds (1 : S))
    (hV₀_symm : ∀ x ∈ V₀, x⁻¹ ∈ V₀) (hV₀_conj : ∀ g : S, ∀ x ∈ V₀, g * x * g⁻¹ ∈ V₀) :
    ∃ V : ℕ → Set S,
      V 0 = V₀ ∧
      (∀ n, IsCompact (V n)) ∧
      (∀ n, V n ∈ nhds (1 : S)) ∧
      (∀ n, ∀ x ∈ V n, x⁻¹ ∈ V n) ∧
      (∀ n, ∀ g : S, ∀ x ∈ V n, g * x * g⁻¹ ∈ V n) ∧
      (∀ n, ∀ x ∈ V (n + 1), ∀ y ∈ V (n + 1), x * y ∈ interior (V n)) := by
  classical
  have hstep : ∀ (A : Set S), A ∈ nhds (1 : S) →
      ∃ B : Set S, IsCompact B ∧ B ∈ nhds (1 : S) ∧
        (∀ x ∈ B, x⁻¹ ∈ B) ∧ (∀ g : S, ∀ x ∈ B, g * x * g⁻¹ ∈ B) ∧
        (∀ x ∈ B, ∀ y ∈ B, x * y ∈ interior A) := by
    intro A hA
    have hmul : (fun p : S × S => p.1 * p.2) ⁻¹' interior A ∈ nhds ((1 : S), (1 : S)) :=
      continuous_mul.continuousAt.preimage_mem_nhds
        (by simpa using isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hA))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul
    obtain ⟨U₁, hU₁, U₂, hU₂, hU12⟩ := hmul
    obtain ⟨B, hB_comp, hB_mem, hB_sub, hB_symm, hB_conj⟩ :=
      exists_compact_symm_conjInv_nhds hsin (Filter.inter_mem hU₁ hU₂)
    exact ⟨B, hB_comp, hB_mem, hB_symm, hB_conj,
      fun x hx y hy => hU12 (Set.mk_mem_prod (hB_sub hx).1 (hB_sub hy).2)⟩
  let Good : Type u :=
    {A : Set S // IsCompact A ∧ A ∈ nhds (1 : S) ∧
      (∀ x ∈ A, x⁻¹ ∈ A) ∧ (∀ g : S, ∀ x ∈ A, g * x * g⁻¹ ∈ A)}
  let next (a : Good) : Good :=
    let ex := hstep a.1 a.2.2.1
    ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2.1, ex.choose_spec.2.2.1, ex.choose_spec.2.2.2.1⟩
  let seq : ℕ → Good := fun n => Nat.rec ⟨V₀, hV₀_comp, hV₀_mem, hV₀_symm, hV₀_conj⟩
    (fun _ a => next a) n
  refine ⟨fun n => (seq n).1, rfl, fun n => (seq n).2.1, fun n => (seq n).2.2.1,
    fun n => (seq n).2.2.2.1, fun n => (seq n).2.2.2.2, fun n => ?_⟩
  exact (hstep (seq n).1 (seq n).2.2.1).choose_spec.2.2.2.2

lemma kakutani_kodaira_sin
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [LocallyCompactSpace S]
    (hsin : IsSINGroup S) (V₀ : Set S)
    (hV₀_comp : IsCompact V₀) (hV₀_mem : V₀ ∈ nhds (1 : S))
    (hV₀_symm : ∀ x ∈ V₀, x⁻¹ ∈ V₀) (hV₀_conj : ∀ g : S, ∀ x ∈ V₀, g * x * g⁻¹ ∈ V₀)
    {s₀ : S} (hs₀_not : s₀ ∉ V₀) (hs₀_in : s₀ ∈ Subgroup.closure V₀) :
    ∃ (K : Subgroup S) (_ : K.Normal),
      IsClosed (K : Set S) ∧ s₀ ∉ K ∧ IsSINGroup (S ⧸ K) ∧
      ∃ (S₁' : Subgroup (S ⧸ K)) (_ : S₁'.Normal),
        IsOpen (S₁' : Set (S ⧸ K)) ∧
        (QuotientGroup.mk s₀ : S ⧸ K) ∈ S₁' ∧
        SigmaCompactSpace S₁' ∧
        SecondCountableTopology S₁' := by
  classical
  obtain ⟨V, hV0, hV_comp, hV_mem, hV_symm, hV_conj, hV_mul⟩ :=
    exists_kakutani_seq hsin V₀ hV₀_comp hV₀_mem hV₀_symm hV₀_conj
  have hV_sub : ∀ n, V (n + 1) ⊆ interior (V n) := fun n x hx => by
    have h1 : (1 : S) ∈ V (n + 1) := mem_of_mem_nhds (hV_mem (n + 1))
    simpa using hV_mul n x hx 1 h1
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun n =>
    Set.Subset.trans (hV_sub n) interior_subset
  let K : Subgroup S :=
    { carrier := ⋂ n : ℕ, V n
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_iInter] at ha hb ⊢
        intro n
        exact interior_subset (hV_mul n a (ha (n + 1)) b (hb (n + 1)))
      one_mem' := Set.mem_iInter.mpr fun n => mem_of_mem_nhds (hV_mem n)
      inv_mem' := fun {a} ha => Set.mem_iInter.mpr fun n =>
        hV_symm n a (Set.mem_iInter.mp ha n) }
  have hK_norm : K.Normal := ⟨fun x hx g =>
    Set.mem_iInter.mpr fun n => hV_conj n g x (Set.mem_iInter.mp hx n)⟩
  have hK_closed : IsClosed (K : Set S) := isClosed_iInter fun n => (hV_comp n).isClosed
  have hs₀_K : s₀ ∉ K := fun h => hs₀_not (hV0 ▸ Set.mem_iInter.mp h 0)
  have hS'_sin : IsSINGroup (S ⧸ K) := by
    intro U hU
    have hpre : (QuotientGroup.mk : S → S ⧸ K) ⁻¹' U ∈ nhds (1 : S) :=
      QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨W, hW_mem, hW_sub, hW_conj⟩ := hsin _ hpre
    have hopen : IsOpen ((QuotientGroup.mk : S → S ⧸ K) '' interior W) :=
      QuotientGroup.isOpenMap_coe _ isOpen_interior
    refine ⟨(QuotientGroup.mk : S → S ⧸ K) '' interior W,
      hopen.mem_nhds ⟨1, mem_interior_iff_mem_nhds.mpr hW_mem, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hW_sub (interior_subset hx)
    · intro q y hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨x, hx, rfl⟩ := hy
      have hconj_int : g * x * g⁻¹ ∈ interior W := by
        have hopen_c : IsOpen ((fun z : S => g * z * g⁻¹) '' interior W) :=
          ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isOpenMap _ isOpen_interior
        have hsub_c : (fun z : S => g * z * g⁻¹) '' interior W ⊆ W := by
          rintro _ ⟨z, hz, rfl⟩; exact hW_conj g z (interior_subset hz)
        exact interior_maximal hsub_c hopen_c ⟨x, hx, rfl⟩
      exact ⟨g * x * g⁻¹, hconj_int, by simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩
  let S₁ : Subgroup S := Subgroup.closure V₀
  have hS₁_norm : S₁.Normal := by
    refine ⟨fun x hx g => ?_⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact Subgroup.subset_closure (hV₀_conj g y hy)
    | one => simp
    | mul a b _ _ iha ihb =>
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact S₁.mul_mem iha ihb
    | inv a _ iha =>
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact S₁.inv_mem iha
  have hS₁_open : IsOpen (S₁ : Set S) :=
    S₁.isOpen_of_mem_nhds (Filter.mem_of_superset hV₀_mem Subgroup.subset_closure)
  let S₁' : Subgroup (S ⧸ K) := S₁.map (QuotientGroup.mk' K)
  have hS₁'_norm : S₁'.Normal :=
    Subgroup.Normal.map hS₁_norm (QuotientGroup.mk' K) QuotientGroup.mk_surjective
  have hS₁'_open : IsOpen (S₁' : Set (S ⧸ K)) :=
    QuotientGroup.isOpenMap_coe _ hS₁_open
  have hs₀'_mem : (QuotientGroup.mk s₀ : S ⧸ K) ∈ S₁' := ⟨s₀, hs₀_in, rfl⟩
  let powSet : ℕ → Set S := Nat.rec {1} (fun _ A => (fun p : S × S => p.1 * p.2) '' (V₀ ×ˢ A))
  have hpow_comp : ∀ m, IsCompact (powSet m) := by
    intro m
    induction m with
    | zero => exact isCompact_singleton
    | succ k ih => exact (hV₀_comp.prod ih).image continuous_mul
  have hpow_sub : ∀ m, powSet m ⊆ (S₁ : Set S) := by
    intro m
    induction m with
    | zero => rintro x rfl; exact S₁.one_mem
    | succ k ih =>
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact S₁.mul_mem (Subgroup.subset_closure ha) (ih hb)
  have hpow_mul : ∀ m n x y, x ∈ powSet m → y ∈ powSet n → x * y ∈ powSet (m + n) := by
    intro m
    induction m with
    | zero =>
      intro n x y hx hy
      rw [Set.mem_singleton_iff.mp hx, one_mul, zero_add]; exact hy
    | succ k ih =>
      intro n x y hx hy
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hx
      rw [Nat.succ_add, mul_assoc]
      exact ⟨(a, b * y), ⟨ha, ih n b y hb hy⟩, rfl⟩
  have hpow_inv : ∀ m x, x ∈ powSet m → x⁻¹ ∈ powSet m := by
    intro m
    induction m with
    | zero =>
      intro x hx; rw [Set.mem_singleton_iff.mp hx, inv_one]; rfl
    | succ k ih =>
      intro x hx
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hx
      rw [mul_inv_rev]
      have ha' : a⁻¹ ∈ powSet 1 := ⟨(a⁻¹, 1), ⟨hV₀_symm a ha, rfl⟩, mul_one _⟩
      exact hpow_mul k 1 b⁻¹ a⁻¹ (ih b hb) ha'
  have hS₁_eq_union : (S₁ : Set S) = ⋃ m : ℕ, powSet m := by
    apply Set.Subset.antisymm
    · let H_u : Subgroup S :=
        { carrier := ⋃ m : ℕ, powSet m
          mul_mem' := fun {a b} ha hb => by
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
            exact Set.mem_iUnion.mpr ⟨m + n, hpow_mul m n a b hm hn⟩
          one_mem' := Set.mem_iUnion.mpr ⟨0, rfl⟩
          inv_mem' := fun {a} ha => by
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
            exact Set.mem_iUnion.mpr ⟨m, hpow_inv m a hm⟩ }
      have hV₀_sub_Hu : V₀ ⊆ (H_u : Set S) := fun x hx =>
        Set.mem_iUnion.mpr ⟨1, ⟨(x, 1), ⟨hx, rfl⟩, mul_one x⟩⟩
      exact (Subgroup.closure_le H_u).mpr hV₀_sub_Hu
    · exact Set.iUnion_subset hpow_sub
  let q : S → S ⧸ K := QuotientGroup.mk
  have hK_pow : ∀ m, q '' powSet m ⊆ (S₁' : Set (S ⧸ K)) := by
    rintro m _ ⟨x, hx, rfl⟩; exact ⟨x, hpow_sub m hx, rfl⟩
  let Km (m : ℕ) : Set S₁' := {x : S₁' | (x : S ⧸ K) ∈ q '' powSet m}
  have hKm_comp : ∀ m, IsCompact (Km m) := fun m => by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert (hpow_comp m).image QuotientGroup.continuous_mk using 1
    ext y; simp only [Set.mem_image, Km]
    exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hy => ⟨⟨y, hK_pow m hy⟩, hy, rfl⟩⟩
  have hKm_union : (⋃ m : ℕ, Km m) = Set.univ := by
    ext ⟨y, hy⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Km, Set.mem_ofPred_eq]
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hS₁_eq_union] at hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    exact ⟨m, x, hm, rfl⟩
  have hsigma : SigmaCompactSpace S₁' := ⟨⟨Km, hKm_comp, hKm_union⟩⟩
  have hnbhd_base : ∀ U ∈ nhds (1 : S ⧸ K), ∃ n : ℕ, q '' V n ⊆ U := by
    intro U hU
    obtain ⟨U₀, hU₀_sub, hU₀_open, h1U₀⟩ := mem_nhds_iff.mp hU
    have hpre_open : IsOpen (q ⁻¹' U₀) := hU₀_open.preimage QuotientGroup.continuous_mk
    have hK_sub : (K : Set S) ⊆ q ⁻¹' U₀ := by
      intro x hx
      have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      change q x ∈ U₀; rw [hqx]; exact h1U₀
    have hdiff_comp : IsCompact (V 0 \ (q ⁻¹' U₀)) := (hV_comp 0).diff hpre_open
    have hcov : V 0 \ (q ⁻¹' U₀) ⊆ ⋃ n : ℕ, (V n)ᶜ := by
      intro x ⟨_, hxnot⟩
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      exact hxnot (hK_sub (Set.mem_iInter.mpr fun n => Classical.not_not.mp (hnot n)))
    obtain ⟨F, hF⟩ := hdiff_comp.elim_finite_subcover (fun n => (V n)ᶜ)
      (fun n => (hV_comp n).isClosed.isOpen_compl) hcov
    let N : ℕ := F.sup id
    refine ⟨N, ?_⟩
    rintro _ ⟨x, hxN, rfl⟩
    apply hU₀_sub
    by_contra hxnot
    have hx0 : x ∈ V 0 := hV_anti (Nat.zero_le N) hxN
    have hmem := hF ⟨hx0, hxnot⟩
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨k, hkF, hxk⟩ := hmem
    exact hxk (hV_anti (Finset.le_sup (f := id) hkF) hxN)
  have hBn_sub_S₁' : ∀ n, q '' interior (V n) ⊆ (S₁' : Set (S ⧸ K)) := by
    rintro n _ ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.subset_closure (hV0 ▸ hV_anti (Nat.zero_le n) (interior_subset hx)), rfl⟩
  let Bn (n : ℕ) : Set S₁' := {x : S₁' | (x : S ⧸ K) ∈ q '' interior (V n)}
  have hBn_open : ∀ n, IsOpen (Bn n) := fun n =>
    (QuotientGroup.isOpenMap_coe _ isOpen_interior).preimage continuous_subtype_val
  have h1_Bn : ∀ n, (1 : S₁') ∈ Bn n := fun n =>
    ⟨1, mem_interior_iff_mem_nhds.mpr (hV_mem n), rfl⟩
  have hBn_mul : ∀ n, ∀ a ∈ Bn (n + 1), ∀ b ∈ Bn (n + 1), a⁻¹ * b ∈ Bn n := by
    intro n a ha b hb
    obtain ⟨x, hx, hxa⟩ := ha
    obtain ⟨y, hy, hyb⟩ := hb
    have hxy : x⁻¹ * y ∈ interior (V n) :=
      hV_mul n x⁻¹ (hV_symm (n + 1) x (interior_subset hx)) y (interior_subset hy)
    refine ⟨x⁻¹ * y, hxy, ?_⟩
    change q (x⁻¹ * y) = (a : S ⧸ K)⁻¹ * (b : S ⧸ K)
    simp only [q] at hxa hyb ⊢
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hxa, hyb]
  have hfin_cov : ∀ m n : ℕ, ∃ F : Finset S₁',
      Km m ⊆ ⋃ c ∈ F, (fun y : S₁' => c * y) '' Bn (n + 1) := by
    intro m n
    have hcov : Km m ⊆ ⋃ c : S₁', (fun y : S₁' => c * y) '' Bn (n + 1) := fun c _ =>
      Set.mem_iUnion.mpr ⟨c, 1, h1_Bn (n + 1), mul_one c⟩
    obtain ⟨F, hF⟩ := (hKm_comp m).elim_finite_subcover
      (fun c : S₁' => (fun y : S₁' => c * y) '' Bn (n + 1))
      (fun c => (Homeomorph.mulLeft c).isOpenMap _ (hBn_open (n + 1))) hcov
    exact ⟨F, hF⟩
  choose F hF using hfin_cov
  let basis : Set (Set S₁') :=
    ⋃ (m : ℕ) (n : ℕ), (fun c : S₁' => (fun y : S₁' => c * y) '' Bn (n + 1)) '' (F m n : Set S₁')
  have hbasis_count : basis.Countable :=
    Set.countable_iUnion fun m => Set.countable_iUnion fun n => (F m n).countable_toSet.image _
  have hbasis : TopologicalSpace.IsTopologicalBasis basis := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro U hU
      simp only [basis, Set.mem_iUnion, Set.mem_image] at hU
      obtain ⟨m, n, c, _, rfl⟩ := hU
      exact (Homeomorph.mulLeft c).isOpenMap _ (hBn_open (n + 1))
    · intro x U hxU hU_open
      have h1U : (fun y : S₁' => x * y) ⁻¹' U ∈ nhds (1 : S₁') :=
        (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using hU_open.mem_nhds hxU)
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at h1U
      obtain ⟨O, hO, hOsub⟩ := h1U
      obtain ⟨n, hn⟩ := hnbhd_base O hO
      have hx_univ : x ∈ ⋃ m : ℕ, Km m := hKm_union.symm ▸ Set.mem_univ x
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx_univ
      have hxcov := hF m n hxm
      rw [Set.mem_iUnion₂] at hxcov
      obtain ⟨c, hcF, b₁, hb₁, hcb₁⟩ := hxcov
      refine ⟨(fun y : S₁' => c * y) '' Bn (n + 1), ?_, ⟨b₁, hb₁, hcb₁⟩, ?_⟩
      · simp only [basis, Set.mem_iUnion, Set.mem_image]
        exact ⟨m, n, c, hcF, rfl⟩
      · rintro _ ⟨b₂, hb₂, rfl⟩
        have hmul_in : b₁⁻¹ * b₂ ∈ Bn n := hBn_mul n b₁ hb₁ b₂ hb₂
        have hmemO : ((b₁⁻¹ * b₂ : S₁') : S ⧸ K) ∈ O := by
          obtain ⟨z, hz, hzb⟩ := hmul_in
          exact hn ⟨z, interior_subset hz, hzb⟩
        have hxmul : x * (b₁⁻¹ * b₂) ∈ U := hOsub hmemO
        have heq : c * b₂ = x * (b₁⁻¹ * b₂) := by rw [← hcb₁]; group
        dsimp only
        rwa [heq]
  exact ⟨K, hK_norm, hK_closed, hs₀_K, hS'_sin, S₁', hS₁'_norm, hS₁'_open, hs₀'_mem,
    hsigma, hbasis.secondCountableTopology hbasis_count⟩

/-! ### B4: Diagonal induction from an open normal subgroup -/

lemma induce_from_open_normal
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    (S₁ : Subgroup S) [S₁.Normal] (hopen : IsOpen (S₁ : Set S))
    {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (ρ₁ : S₁ →* (H₀ →L[ℂ] H₀))
    (hunit₁ : ∀ (t : S₁) (x y : H₀), inner ℂ (ρ₁ t x) (ρ₁ t y) = inner ℂ x y)
    (hequi : ∀ ε > 0, ∃ U ∈ nhds (1 : S₁), ∀ t ∈ U, ∀ g : S,
      ‖ρ₁ ⟨g * t.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› t.1 t.2 g⟩ - 1‖ < ε)
    {s₀ : S₁} (hs₀ : ρ₁ s₀ ≠ 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : S →* (H →L[ℂ] H)),
      IsNormContUnitaryRep S H ρ ∧ ρ s₀.1 ≠ 1 := by
  classical
  let r : (S ⧸ S₁) → S := fun c => if c = 1 then 1 else Quotient.out c
  have hr1 : r 1 = 1 := if_pos rfl
  have hmk_r : ∀ c : S ⧸ S₁, (QuotientGroup.mk (r c) : S ⧸ S₁) = c := by
    intro c
    by_cases hc : c = 1
    · simp [r, hc]
    · simp only [r, if_neg hc]; exact Quotient.out_eq c
  have hcoc_mem : ∀ (s : S) (c : S ⧸ S₁),
      (r ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c))⁻¹ * s⁻¹ * r c ∈ S₁ := by
    intro s c
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk_r]
    group
  let coc (s : S) (c : S ⧸ S₁) : S₁ :=
    ⟨(r ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c))⁻¹ * s⁻¹ * r c, hcoc_mem s c⟩
  have hcoc_one : ∀ c : S ⧸ S₁, coc 1 c = 1 := by
    intro c; apply Subtype.ext; change (r ((1 : S ⧸ S₁)⁻¹ * c))⁻¹ * 1⁻¹ * r c = 1; simp
  have hcoc_mul : ∀ (s t : S) (c : S ⧸ S₁),
      coc (s * t) c = coc t ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c) * coc s c := by
    intro s t c
    apply Subtype.ext
    change (r ((QuotientGroup.mk (s * t) : S ⧸ S₁)⁻¹ * c))⁻¹ * (s * t)⁻¹ * r c =
      ((r ((QuotientGroup.mk t : S ⧸ S₁)⁻¹ * ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c)))⁻¹ * t⁻¹ *
        r ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c)) *
      ((r ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c))⁻¹ * s⁻¹ * r c)
    rw [QuotientGroup.mk_mul, mul_inv_rev, mul_assoc]
    group
  have hconj_rc : ∀ (t : S₁) (c : S ⧸ S₁), (r c)⁻¹ * t.1 * r c ∈ S₁ := fun t c => by
    simpa using Subgroup.Normal.conj_mem ‹_› t.1 t.2 (r c)⁻¹
  have hcoc_S₁ : ∀ (t : S₁) (c : S ⧸ S₁),
      (coc t.1 c)⁻¹ = ⟨(r c)⁻¹ * t.1 * r c, hconj_rc t c⟩ := by
    intro t c
    apply Subtype.ext
    have hmk : (QuotientGroup.mk t.1 : S ⧸ S₁) = 1 := (QuotientGroup.eq_one_iff t.1).mpr t.2
    change ((r ((QuotientGroup.mk t.1 : S ⧸ S₁)⁻¹ * c))⁻¹ * t.1⁻¹ * r c)⁻¹ = (r c)⁻¹ * t.1 * r c
    rw [hmk, inv_one, one_mul]
    group
  have hiso₁ : ∀ (t : S₁) (v : H₀), ‖ρ₁ t v‖ = ‖v‖ := by
    intro t v
    have h := hunit₁ t v v
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : (‖ρ₁ t v‖ : ℝ) ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (ρ₁ t v), norm_nonneg v]
  let actL (s : S) : lp (fun _ : S ⧸ S₁ => H₀) 2 →L[ℂ] lp (fun _ : S ⧸ S₁ => H₀) 2 :=
    lpTwistedShift (QuotientGroup.mk s) (fun c => ρ₁ (coc s c)⁻¹) (fun c v => hiso₁ _ v)
  let ρ : S →* (lp (fun _ : S ⧸ S₁ => H₀) 2 →L[ℂ] lp (fun _ : S ⧸ S₁ => H₀) 2) :=
    { toFun := actL
      map_one' := by
        ext f c
        change ρ₁ (coc 1 c)⁻¹ (f ((QuotientGroup.mk (1 : S) : S ⧸ S₁)⁻¹ * c)) = f c
        simp only [QuotientGroup.mk_one, inv_one, one_mul, hcoc_one, map_one]
        rfl
      map_mul' := fun s t => by
        ext f c
        change ρ₁ (coc (s * t) c)⁻¹ (f ((QuotientGroup.mk (s * t) : S ⧸ S₁)⁻¹ * c)) =
          ρ₁ (coc s c)⁻¹ (ρ₁ (coc t ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c))⁻¹
            (f ((QuotientGroup.mk t : S ⧸ S₁)⁻¹ * ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c))))
        rw [hcoc_mul, mul_inv_rev, map_mul, QuotientGroup.mk_mul, mul_inv_rev, mul_assoc]
        rfl }
  have hρ_unit : ∀ (s : S) (x y : lp (fun _ : S ⧸ S₁ => H₀) 2),
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := by
    intro s x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hfun : (fun c : S ⧸ S₁ => inner ℂ (ρ s x c) (ρ s y c)) =
        (fun c : S ⧸ S₁ => inner ℂ (x ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c))
          (y ((QuotientGroup.mk s : S ⧸ S₁)⁻¹ * c))) := by
      ext c; exact hunit₁ (coc s c)⁻¹ _ _
    rw [hfun]
    exact Equiv.tsum_eq (Equiv.mulLeft (QuotientGroup.mk s : S ⧸ S₁)⁻¹)
      (fun c => inner ℂ (x c) (y c))
  refine ⟨lp (fun _ : S ⧸ S₁ => H₀) 2, inferInstance, inferInstance, inferInstance, ρ,
    ⟨?_, hρ_unit⟩, ?_⟩
  · have hcont1 : ContinuousAt ρ 1 := by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨U₁, hU₁_mem, hU₁⟩ := hequi (ε / 2) (by positivity)
      have hU_nhds : (Subtype.val '' U₁ : Set S) ∈ nhds (1 : S) := by
        rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU₁_mem
        obtain ⟨O, hO, hOsub⟩ := hU₁_mem
        refine Filter.mem_of_superset (Filter.inter_mem hO (hopen.mem_nhds S₁.one_mem)) ?_
        rintro x ⟨hxO, hxS₁⟩
        exact ⟨⟨x, hxS₁⟩, hOsub hxO, rfl⟩
      refine Filter.mem_of_superset hU_nhds ?_
      rintro _ ⟨t, htU, rfl⟩
      change dist (ρ t.1) (ρ 1) < ε
      rw [map_one, dist_eq_norm]
      have hle : ‖ρ t.1 - 1‖ ≤ ε / 2 := by
        refine lp_opNorm_le_of_coord (ρ t.1 - 1) (by positivity) fun f c => ?_
        have hmk : (QuotientGroup.mk t.1 : S ⧸ S₁) = 1 :=
          (QuotientGroup.eq_one_iff t.1).mpr t.2
        have hcoord : (ρ t.1 - 1) f c =
            (ρ₁ ⟨(r c)⁻¹ * t.1 * r c, hconj_rc t c⟩ - 1) (f c) := by
          change ρ₁ (coc t.1 c)⁻¹ (f ((QuotientGroup.mk t.1 : S ⧸ S₁)⁻¹ * c)) - f c = _
          rw [hcoc_S₁, hmk, inv_one, one_mul]; rfl
        rw [hcoord]
        have hsub : (⟨(r c)⁻¹ * t.1 * r c, hconj_rc t c⟩ : S₁) =
            ⟨(r c)⁻¹ * t.1 * ((r c)⁻¹)⁻¹,
              Subgroup.Normal.conj_mem ‹_› t.1 t.2 (r c)⁻¹⟩ := by
          ext; simp
        rw [hsub]
        have hnorm := (ρ₁ ⟨(r c)⁻¹ * t.1 * ((r c)⁻¹)⁻¹,
          Subgroup.Normal.conj_mem ‹_› t.1 t.2 (r c)⁻¹⟩ - 1).le_opNorm (f c)
        have hlt := hU₁ t htU (r c)⁻¹
        exact le_trans hnorm (mul_le_mul_of_nonneg_right (le_of_lt hlt) (norm_nonneg _))
      linarith
    rw [continuous_iff_continuousAt]
    intro s
    have hshift : (ρ : S → lp (fun _ : S ⧸ S₁ => H₀) 2 →L[ℂ] lp (fun _ : S ⧸ S₁ => H₀) 2) =
        fun x => ρ s * ρ (s⁻¹ * x) := by
      funext x; rw [← map_mul, mul_inv_cancel_left]
    rw [hshift]
    have hcomp : ContinuousAt (fun x : S => ρ (s⁻¹ * x)) s :=
      ContinuousAt.comp (g := ρ) (f := fun x : S => s⁻¹ * x)
        (by simpa using hcont1) (continuous_const.mul continuous_id).continuousAt
    exact continuousAt_const.mul hcomp
  · intro hEq
    apply hs₀
    ext v
    let fv : lp (fun _ : S ⧸ S₁ => H₀) 2 := lp.single 2 (1 : S ⧸ S₁) v
    have hv := congr_arg
      (fun T : lp (fun _ : S ⧸ S₁ => H₀) 2 →L[ℂ] lp (fun _ : S ⧸ S₁ => H₀) 2 =>
        T fv (1 : S ⧸ S₁)) hEq
    change ρ₁ (coc s₀.1 1)⁻¹ (fv ((QuotientGroup.mk s₀.1 : S ⧸ S₁)⁻¹ * 1)) = fv 1 at hv
    have hmk : (QuotientGroup.mk s₀.1 : S ⧸ S₁) = 1 :=
      (QuotientGroup.eq_one_iff s₀.1).mpr s₀.2
    have hsub1 : (⟨(r 1)⁻¹ * s₀.1 * r 1, hconj_rc s₀ 1⟩ : S₁) = s₀ := by
      ext; simp [hr1]
    rw [hcoc_S₁, hsub1, hmk, inv_one, one_mul] at hv
    simpa [fv, lp.single_apply] using hv


section HaarPart

open MeasureTheory

/-! ### B2.1: Conjugation action and Haar measure invariances -/

/-- Conjugation action of `S` on a normal subgroup `S₁`. -/
def conjS {S : Type u} [Group S] {S₁ : Subgroup S} [S₁.Normal] (g : S) (x : S₁) : S₁ :=
  ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› x.1 x.2 g⟩

lemma conjS_continuous {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    {S₁ : Subgroup S} [S₁.Normal] (g : S) : Continuous (conjS (S₁ := S₁) g) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

lemma conjS_mul {S : Type u} [Group S] {S₁ : Subgroup S} [S₁.Normal]
    (g : S) (a b : S₁) : conjS g (a * b) = conjS g a * conjS g b := by
  apply Subtype.ext; change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group

lemma conjS_inv_comp {S : Type u} [Group S] {S₁ : Subgroup S} [S₁.Normal]
    (g : S) (x : S₁) : conjS g (conjS g⁻¹ x) = x := by
  apply Subtype.ext; change g * (g⁻¹ * x.1 * g⁻¹⁻¹) * g⁻¹ = x.1; group

lemma conjS_comp_inv {S : Type u} [Group S] {S₁ : Subgroup S} [S₁.Normal]
    (g : S) (x : S₁) : conjS g⁻¹ (conjS g x) = x := by
  apply Subtype.ext; change g⁻¹ * (g * x.1 * g⁻¹) * g⁻¹⁻¹ = x.1; group

/-- On a σ-compact second-countable open normal subgroup `S₁ ◁ S`, if `K₀` is a positive compact
`S`-conjugation-invariant symmetric neighborhood of `1`, then `μ := Measure.haarMeasure K₀` is
`S`-conjugation-invariant, right-invariant, and inversion-invariant. -/
lemma haarMeasure_conj_right_inv_invariant
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [LocallyCompactSpace S]
    {S₁ : Subgroup S} [S₁.Normal]
    [SigmaCompactSpace S₁] [SecondCountableTopology S₁]
    [MeasurableSpace S₁] [BorelSpace S₁]
    (K₀ : TopologicalSpace.PositiveCompacts S₁)
    (hK₀_symm : ∀ x ∈ (K₀ : Set S₁), x⁻¹ ∈ (K₀ : Set S₁))
    (hK₀_conj : ∀ g : S, ∀ x ∈ (K₀ : Set S₁), conjS g x ∈ (K₀ : Set S₁)) :
    let μ := Measure.haarMeasure K₀
    (∀ g : S, Measure.map (conjS g) μ = μ) ∧
      μ.IsMulRightInvariant ∧ μ.IsInvInvariant := by
  intro μ
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀
  have hμK₀ : μ (K₀ : Set S₁) = 1 := Measure.haarMeasure_self
  have hK₀_meas : MeasurableSet (K₀ : Set S₁) := K₀.isCompact.isClosed.measurableSet
  -- 1. S-conjugation invariance
  have hconj : ∀ g : S, Measure.map (conjS g) μ = μ := by
    intro g
    let ν : Measure S₁ := Measure.map (conjS g) μ
    have hcg_meas : Measurable (conjS (S₁ := S₁) g) := (conjS_continuous g).measurable
    have hν_left : ν.IsMulLeftInvariant := by
      refine Measure.IsMulLeftInvariant.mk fun a => ?_
      change Measure.map (fun x => a * x) (Measure.map (conjS g) μ) = Measure.map (conjS g) μ
      rw [Measure.map_map (measurable_const_mul a) hcg_meas]
      have hcomp : (fun x : S₁ => a * x) ∘ conjS g =
          conjS g ∘ (fun x : S₁ => conjS g⁻¹ a * x) := by
        funext x; simp only [Function.comp_apply, conjS_mul, conjS_inv_comp]
      rw [hcomp, ← Measure.map_map hcg_meas (measurable_const_mul (conjS g⁻¹ a)),
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]
    have hν_sf : SigmaFinite ν := by
      refine ⟨⟨⟨fun n => conjS g '' compactCovering S₁ n,
        fun _ => trivial,
        fun n => ?_,
        ?_⟩⟩⟩
      · have hcomp_im : IsCompact (conjS g '' compactCovering S₁ n) :=
          (isCompact_compactCovering S₁ n).image (conjS_continuous g)
        rw [Measure.map_apply hcg_meas hcomp_im.isClosed.measurableSet]
        have hpre : conjS g ⁻¹' (conjS g '' compactCovering S₁ n) = compactCovering S₁ n := by
          ext x; constructor
          · rintro ⟨y, hy, hxy⟩
            have : y = x := by
              have h := congr_arg (conjS g⁻¹) hxy
              simpa [conjS_comp_inv] using h
            exact this ▸ hy
          · exact fun hx => ⟨x, hx, rfl⟩
        rw [hpre]
        exact (isCompact_compactCovering S₁ n).measure_lt_top
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_image]
        have hmem : conjS g⁻¹ x ∈ ⋃ n, compactCovering S₁ n := by
          rw [iUnion_compactCovering]; trivial
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
        exact ⟨n, conjS g⁻¹ x, hn, conjS_inv_comp g x⟩
    have hνK₀ : ν (K₀ : Set S₁) = 1 := by
      rw [Measure.map_apply hcg_meas hK₀_meas]
      have hpre : conjS g ⁻¹' (K₀ : Set S₁) = (K₀ : Set S₁) := by
        ext x; constructor
        · intro hx
          have := hK₀_conj g⁻¹ (conjS g x) hx
          rwa [conjS_comp_inv] at this
        · exact hK₀_conj g x
      rw [hpre, hμK₀]
    have huniq := Measure.haarMeasure_unique ν K₀
    rw [hνK₀, one_smul] at huniq
    exact huniq
  -- 2. Right invariance: x * a = a * conjS a⁻¹ x
  have hright : μ.IsMulRightInvariant := by
    refine Measure.IsMulRightInvariant.mk fun a => ?_
    have hcomp : (fun x : S₁ => x * a) = (fun x : S₁ => a * x) ∘ conjS a.1⁻¹ := by
      funext x; apply Subtype.ext
      change x.1 * a.1 = a.1 * (a.1⁻¹ * x.1 * a.1⁻¹⁻¹); group
    rw [hcomp, ← Measure.map_map (measurable_const_mul a)
      (conjS_continuous a.1⁻¹).measurable, hconj a.1⁻¹,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  -- 3. Inversion invariance
  have hinv : μ.IsInvInvariant := by
    refine Measure.IsInvInvariant.mk ?_
    rw [Measure.inv_def]
    let ν : Measure S₁ := Measure.map Inv.inv μ
    have hν_left : ν.IsMulLeftInvariant := by
      refine Measure.IsMulLeftInvariant.mk fun a => ?_
      change Measure.map (fun x => a * x) (Measure.map Inv.inv μ) = Measure.map Inv.inv μ
      rw [Measure.map_map (measurable_const_mul a) measurable_inv]
      have hcomp : (fun x : S₁ => a * x) ∘ (Inv.inv : S₁ → S₁) =
          Inv.inv ∘ (fun x : S₁ => x * a⁻¹) := by
        funext x; simp [mul_inv_rev]
      rw [hcomp, ← Measure.map_map measurable_inv (measurable_mul_const a⁻¹),
        Measure.IsMulRightInvariant.map_mul_right_eq_self]
    have hν_sf : SigmaFinite ν := by
      refine ⟨⟨⟨fun n => Inv.inv '' compactCovering S₁ n,
        fun _ => trivial,
        fun n => ?_,
        ?_⟩⟩⟩
      · have hcomp_im : IsCompact (Inv.inv '' compactCovering S₁ n) :=
          (isCompact_compactCovering S₁ n).image continuous_inv
        rw [Measure.map_apply measurable_inv hcomp_im.isClosed.measurableSet]
        have hpre : Inv.inv ⁻¹' (Inv.inv '' compactCovering S₁ n) = compactCovering S₁ n := by
          ext x; constructor
          · rintro ⟨y, hy, hxy⟩; exact (inv_injective hxy) ▸ hy
          · exact fun hx => ⟨x, hx, rfl⟩
        rw [hpre]
        exact (isCompact_compactCovering S₁ n).measure_lt_top
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_image]
        have hmem : x⁻¹ ∈ ⋃ n, compactCovering S₁ n := by
          rw [iUnion_compactCovering]; trivial
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
        exact ⟨n, x⁻¹, hn, inv_inv x⟩
    have hνK₀ : ν (K₀ : Set S₁) = 1 := by
      rw [Measure.map_apply measurable_inv hK₀_meas]
      have hpre : Inv.inv ⁻¹' (K₀ : Set S₁) = (K₀ : Set S₁) := by
        ext x; constructor
        · intro hx; simpa using hK₀_symm x⁻¹ hx
        · exact hK₀_symm x
      rw [hpre, hμK₀]
    have huniq := Measure.haarMeasure_unique ν K₀
    rw [hνK₀, one_smul] at huniq
    exact huniq
  exact ⟨hconj, hright, hinv⟩

/-! ### B2.2: Left regular representation and Young $L^1 * L^2 \to L^2$ convolution operator -/

/-- The left regular representation on `Lp ℂ 2 μ`. -/
noncomputable def leftRegRep
    {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [μ.IsMulLeftInvariant] :
    G →* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  let mp (t : G) : MeasurePreserving (fun x : G => t⁻¹ * x) μ μ :=
    measurePreserving_mul_left μ t⁻¹
  have hnorm : ∀ (t : G) (f : Lp ℂ 2 μ),
      ‖Lp.compMeasurePreserving (fun x : G => t⁻¹ * x) (mp t) f‖ = ‖f‖ := by
    intro t f
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f (mp t)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    congr 2
    exact lintegral_mul_left_eq_self (fun x => ‖(f : G → ℂ) x‖ₑ ^ (2 : ENNReal).toReal) t⁻¹
  let actL (t : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    LinearMap.mkContinuous
      { toFun := Lp.compMeasurePreserving (fun x : G => t⁻¹ * x) (mp t)
        map_add' := fun f g => map_add _ f g
        map_smul' := fun c f => by
          dsimp only [RingHom.id_apply]
          apply Lp.ext
          filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) (mp t),
            Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x => t⁻¹ * x) (mp t) f),
            (mp t).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f),
            Lp.coeFn_compMeasurePreserving f (mp t)] with x h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h4]
          exact h3 }
      1 (fun f => by rw [one_mul]; exact le_of_eq (hnorm t f))
  exact
    { toFun := actL
      map_one' := by
        ext1 f; apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving f (mp 1)] with x hx
        change ((Lp.compMeasurePreserving (fun x => (1 : G)⁻¹ * x) (mp 1) f : Lp ℂ 2 μ) : G → ℂ) x =
          (f : G → ℂ) x
        simpa using hx
      map_mul' := fun s t => by
        ext1 f; apply Lp.ext
        have h1 := Lp.coeFn_compMeasurePreserving f (mp (s * t))
        have h2 := Lp.coeFn_compMeasurePreserving (actL t f) (mp s)
        have h3 := (mp s).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f (mp t))
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        change ((Lp.compMeasurePreserving (fun x => (s * t)⁻¹ * x) (mp (s * t)) f : Lp ℂ 2 μ) :
            G → ℂ) x =
          ((Lp.compMeasurePreserving (fun x => s⁻¹ * x) (mp s) (actL t f) : Lp ℂ 2 μ) : G → ℂ) x
        rw [hx1, hx2]
        dsimp only [Function.comp_apply] at hx3 ⊢
        change (f : G → ℂ) ((s * t)⁻¹ * x) =
          ((Lp.compMeasurePreserving (fun x => t⁻¹ * x) (mp t) f : Lp ℂ 2 μ) : G → ℂ) (s⁻¹ * x)
        rw [hx3, mul_inv_rev, mul_assoc] }

lemma leftRegRep_coeFn
    {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (t : G) (f : Lp ℂ 2 μ) :
    ((leftRegRep μ t f : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun x => (f : G → ℂ) (t⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ t⁻¹)

lemma leftRegRep_unitary
    {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (t : G) (f g : Lp ℂ 2 μ) :
    inner ℂ (leftRegRep μ t f) (leftRegRep μ t g) = inner ℂ f g := by
  rw [L2.inner_def, L2.inner_def]
  have hae : (fun x => inner ℂ ((leftRegRep μ t f : Lp ℂ 2 μ) x)
      ((leftRegRep μ t g : Lp ℂ 2 μ) x)) =ᵐ[μ]
      fun x => inner ℂ ((f : G → ℂ) (t⁻¹ * x)) ((g : G → ℂ) (t⁻¹ * x)) := by
    filter_upwards [leftRegRep_coeFn μ t f, leftRegRep_coeFn μ t g] with x hf hg
    rw [hf, hg]
  rw [integral_congr_ae hae]
  exact integral_mul_left_eq_self (fun x => inner ℂ ((f : G → ℂ) x) ((g : G → ℂ) x)) t⁻¹

lemma leftRegRep_norm
    {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (t : G) (f : Lp ℂ 2 μ) :
    ‖leftRegRep μ t f‖ = ‖f‖ := by
  have h := leftRegRep_unitary μ t f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : (‖leftRegRep μ t f‖ : ℝ) ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (leftRegRep μ t f), norm_nonneg f]

/-- Helper: pull back an a.e. predicate on `G` along the shear `(x, y) ↦ y⁻¹ * x`. -/
lemma ae_ae_shear
    {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant]
    {P : G → Prop} (hP : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, P (y⁻¹ * x) := by
  let N : Set G := toMeasurable μ {z : G | ¬ P z}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN_zero : μ N = 0 := by rw [measure_toMeasurable]; exact hP
  let Sbad : Set (G × G) := {p : G × G | p.2⁻¹ * p.1 ∈ N}
  have hSbad_meas : MeasurableSet Sbad :=
    hN_meas.preimage ((measurable_inv.comp measurable_snd).mul measurable_fst)
  have hSbad_zero : (μ.prod μ) Sbad = 0 := by
    rw [Measure.prod_apply_symm hSbad_meas]
    have hslice : ∀ y : G, μ ((fun x : G => (x, y)) ⁻¹' Sbad) = 0 := fun y => by
      have heq : (fun x : G => (x, y)) ⁻¹' Sbad = (fun x : G => y⁻¹ * x) ⁻¹' N := rfl
      rw [heq, (measurePreserving_mul_left μ y⁻¹).measure_preimage hN_meas.nullMeasurableSet,
        hN_zero]
    simp [hslice]
  have hae_prod : ∀ᵐ p ∂(μ.prod μ), p ∉ Sbad := by rw [ae_iff]; simpa using hSbad_zero
  filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with x hx
  filter_upwards [hx] with y hy
  by_contra hnot
  exact hy (subset_toMeasurable μ _ hnot)

/-- For a measurable `φ` with `‖φ y‖ ≤ E.indicator 1 y` (`μ E < ⊤`), left convolution by `φ`
defines a bounded linear operator `convOp` on `Lp ℂ 2 μ` of norm at most `(μ E).toReal`. -/
lemma exists_convOp
    {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant]
    (E : Set G) (hE_meas : MeasurableSet E) (hE_lt : μ E < ⊤)
    (φ : G → ℂ) (hφ_meas : Measurable φ)
    (hφ_le : ∀ y, ‖φ y‖ ≤ E.indicator (fun _ => (1 : ℝ)) y) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      ‖T‖ ≤ (μ E).toReal ∧
      (∀ f : Lp ℂ 2 μ,
        ((T f : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ]
          fun x => ∫ y : G, φ y * (f : G → ℂ) (y⁻¹ * x) ∂μ) ∧
      (∀ f : Lp ℂ 2 μ,
        ∀ᵐ x ∂μ, Integrable (fun y : G => φ y * (f : G → ℂ) (y⁻¹ * x)) μ) := by
  have hφ_enorm : ∀ y, ‖φ y‖ₑ ≤ E.indicator (1 : G → ENNReal) y := by
    intro y
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      have h1 := hφ_le y
      rw [Set.indicator_of_mem hy] at h1
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr h1
    · rw [Set.indicator_of_notMem hy]
      have h0 := hφ_le y
      rw [Set.indicator_of_notMem hy] at h0
      have hφ0 : φ y = 0 := norm_le_zero_iff.mp h0
      simp [hφ0]
  have hE_ind_meas : Measurable (E.indicator (1 : G → ENNReal)) :=
    measurable_const.indicator hE_meas
  have hbound : ∀ f : Lp ℂ 2 μ,
      let fm := (Lp.aestronglyMeasurable f).mk (f : G → ℂ)
      let g : G → ℂ := fun x => ∫ y : G, φ y * fm (y⁻¹ * x) ∂μ
      MemLp g 2 μ ∧ eLpNorm g 2 μ ≤ μ E * eLpNorm (f : G → ℂ) 2 μ ∧
        ∀ᵐ x ∂μ, Integrable (fun y : G => φ y * fm (y⁻¹ * x)) μ := by
    intro f fm g
    have hfm_sm : StronglyMeasurable fm := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hfm_ae : (f : G → ℂ) =ᵐ[μ] fm := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hK_sm : StronglyMeasurable (fun p : G × G => φ p.2 * fm (p.2⁻¹ * p.1)) :=
      (hφ_meas.stronglyMeasurable.comp_measurable measurable_snd).mul
        (hfm_sm.comp_measurable ((measurable_inv.comp measurable_snd).mul measurable_fst))
    have hg_asm : AEStronglyMeasurable g μ := hK_sm.aestronglyMeasurable.integral_prod_right'
    let I (x : G) : ENNReal := ∫⁻ y : G, ‖φ y * fm (y⁻¹ * x)‖ₑ ∂μ
    have hI_meas : Measurable I := hK_sm.enorm.lintegral_prod_right'
    have hI_sq : ∀ x : G,
        I x ^ (2 : ℝ) ≤ μ E * ∫⁻ y : G, E.indicator (1 : G → ENNReal) y *
          ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ := by
      intro x
      have hpt : ∀ y : G, ‖φ y * fm (y⁻¹ * x)‖ₑ ≤
          E.indicator (1 : G → ENNReal) y *
            (E.indicator (1 : G → ENNReal) y * ‖fm (y⁻¹ * x)‖ₑ) := by
        intro y
        rw [enorm_mul]
        by_cases hy : y ∈ E
        · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul, one_mul]
          calc ‖φ y‖ₑ * ‖fm (y⁻¹ * x)‖ₑ ≤ 1 * ‖fm (y⁻¹ * x)‖ₑ := by
                gcongr; simpa [Set.indicator_of_mem hy] using hφ_enorm y
            _ = ‖fm (y⁻¹ * x)‖ₑ := one_mul _
        · rw [Set.indicator_of_notMem hy, zero_mul]
          have h0 := hφ_enorm y
          rw [Set.indicator_of_notMem hy] at h0
          rw [nonpos_iff_eq_zero.mp h0, zero_mul]
      have hfm_slice_meas : Measurable (fun y : G => ‖fm (y⁻¹ * x)‖ₑ) :=
        hfm_sm.enorm.comp (measurable_inv.mul measurable_const)
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        hE_ind_meas.aemeasurable (hE_ind_meas.mul hfm_slice_meas).aemeasurable
      have hle1 : I x ≤
          (∫⁻ y : G, E.indicator (1 : G → ENNReal) y ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ y : G, (E.indicator (1 : G → ENNReal) y * ‖fm (y⁻¹ * x)‖ₑ) ^ (2 : ℝ) ∂μ) ^
            (1 / (2 : ℝ)) :=
        le_trans (lintegral_mono hpt) hcs
      have hind_sq : ∀ y : G, E.indicator (1 : G → ENNReal) y ^ (2 : ℝ) =
          E.indicator (1 : G → ENNReal) y := fun y => by
        by_cases hy : y ∈ E <;> simp [Set.indicator, hy]
      have hind_mul_sq : ∀ y : G,
          (E.indicator (1 : G → ENNReal) y * ‖fm (y⁻¹ * x)‖ₑ) ^ (2 : ℝ) =
            E.indicator (1 : G → ENNReal) y * ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) := fun y => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hind_sq]
      simp_rw [hind_sq, hind_mul_sq] at hle1
      rw [lintegral_indicator_one hE_meas] at hle1
      calc I x ^ (2 : ℝ)
          ≤ ((μ E) ^ (1 / (2 : ℝ)) *
              (∫⁻ y : G, E.indicator (1 : G → ENNReal) y *
                ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hle1 (by norm_num)
        _ = ((μ E) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) *
              ((∫⁻ y : G, E.indicator (1 : G → ENNReal) y *
                ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = μ E * ∫⁻ y : G, E.indicator (1 : G → ENNReal) y *
              ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
    have hI_int : ∫⁻ x : G, I x ^ (2 : ℝ) ∂μ ≤
        μ E * μ E * ∫⁻ x : G, ‖fm x‖ₑ ^ (2 : ℝ) ∂μ := by
      have hswap_meas : Measurable (Function.uncurry fun (x y : G) =>
          E.indicator (1 : G → ENNReal) y * ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ)) :=
        (hE_ind_meas.comp measurable_snd).mul
          ((hfm_sm.enorm.comp
            ((measurable_inv.comp measurable_snd).mul measurable_fst)).pow_const _)
      calc ∫⁻ x : G, I x ^ (2 : ℝ) ∂μ
          ≤ ∫⁻ x : G, μ E * ∫⁻ y : G, E.indicator (1 : G → ENNReal) y *
              ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ ∂μ := lintegral_mono hI_sq
        _ = μ E * ∫⁻ x : G, ∫⁻ y : G, E.indicator (1 : G → ENNReal) y *
              ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ ∂μ :=
            lintegral_const_mul _ (hswap_meas.lintegral_prod_right')
        _ = μ E * ∫⁻ y : G, ∫⁻ x : G, E.indicator (1 : G → ENNReal) y *
              ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ ∂μ := by
            rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
        _ = μ E * ∫⁻ y : G, E.indicator (1 : G → ENNReal) y *
              ∫⁻ x : G, ‖fm (y⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ ∂μ := by
            congr 1; refine lintegral_congr fun y => ?_
            exact lintegral_const_mul _
              ((hfm_sm.enorm.comp (measurable_const.mul measurable_id)).pow_const _)
        _ = μ E * ∫⁻ y : G, E.indicator (1 : G → ENNReal) y *
              ∫⁻ x : G, ‖fm x‖ₑ ^ (2 : ℝ) ∂μ ∂μ := by
            congr 1; refine lintegral_congr fun y => ?_
            rw [lintegral_mul_left_eq_self (fun x => ‖fm x‖ₑ ^ (2 : ℝ)) y⁻¹]
        _ = μ E * (μ E * ∫⁻ x : G, ‖fm x‖ₑ ^ (2 : ℝ) ∂μ) := by
            rw [lintegral_mul_const _ hE_ind_meas, lintegral_indicator_one hE_meas]
        _ = μ E * μ E * ∫⁻ x : G, ‖fm x‖ₑ ^ (2 : ℝ) ∂μ := by rw [mul_assoc]
    have hfm_int_eq : ∫⁻ x : G, ‖fm x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x : G, ‖(f : G → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfm_ae] with x hx; rw [hx]
    have hg_eLp : eLpNorm g 2 μ ≤ μ E * eLpNorm (f : G → ℂ) 2 μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      have hp2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [hp2]
      have hge : ∫⁻ x : G, ‖g x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x : G, I x ^ (2 : ℝ) ∂μ :=
        lintegral_mono fun x =>
          ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by norm_num)
      calc (∫⁻ x : G, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
          ≤ (μ E * μ E * ∫⁻ x : G, ‖fm x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow (le_trans hge hI_int) (by norm_num)
        _ = (μ E * μ E) ^ (1 / (2 : ℝ)) * (∫⁻ x : G, ‖fm x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = μ E * (∫⁻ x : G, ‖(f : G → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
            rw [hfm_int_eq, show μ E * μ E = μ E ^ (2 : ℝ) by rw [ENNReal.rpow_two, sq],
              ← ENNReal.rpow_mul]
            norm_num
    have hf_lt : eLpNorm (f : G → ℂ) 2 μ < ⊤ := (Lp.memLp f).eLpNorm_lt_top
    have hg_mem : MemLp g 2 μ := ⟨hg_asm, lt_of_le_of_lt hg_eLp (ENNReal.mul_lt_top hE_lt hf_lt)⟩
    have hI_sq_lt : ∫⁻ x : G, I x ^ (2 : ℝ) ∂μ ≠ ⊤ := by
      have hfm_lt : ∫⁻ x : G, ‖fm x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
        rw [hfm_int_eq]
        have h := hf_lt
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
        have hp2 : (2 : ENNReal).toReal = 2 := by norm_num
        rw [hp2] at h
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
        exact lt_irrefl ⊤ h
      exact (lt_of_le_of_lt hI_int (ENNReal.mul_lt_top (ENNReal.mul_lt_top hE_lt hE_lt) hfm_lt)).ne
    have hI_ae_lt : ∀ᵐ x ∂μ, I x < ⊤ := by
      filter_upwards [ae_lt_top' (hI_meas.pow_const (2 : ℝ)).aemeasurable hI_sq_lt] with x hx
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
      exact lt_irrefl ⊤ hx
    have hslice_int : ∀ᵐ x ∂μ, Integrable (fun y : G => φ y * fm (y⁻¹ * x)) μ := by
      filter_upwards [hI_ae_lt] with x hx
      refine ⟨(hφ_meas.stronglyMeasurable.mul
        (hfm_sm.comp_measurable (measurable_inv.mul measurable_const))).aestronglyMeasurable, ?_⟩
      simpa [HasFiniteIntegral, I] using hx
    exact ⟨hg_mem, hg_eLp, hslice_int⟩
  let Tf (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
    (hbound f).1.toLp (fun x =>
      ∫ y : G, φ y * (Lp.aestronglyMeasurable f).mk (f : G → ℂ) (y⁻¹ * x) ∂μ)
  have hTf_coe : ∀ f : Lp ℂ 2 μ,
      ((Tf f : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ]
        fun x => ∫ y : G, φ y * (f : G → ℂ) (y⁻¹ * x) ∂μ := by
    intro f
    filter_upwards [(hbound f).1.coeFn_toLp,
      ae_ae_shear μ (Lp.aestronglyMeasurable f).ae_eq_mk] with x hx1 hx2
    rw [hx1]
    refine integral_congr_ae ?_
    filter_upwards [hx2] with y hy; rw [hy]
  have hTf_slice_int : ∀ f : Lp ℂ 2 μ,
      ∀ᵐ x ∂μ, Integrable (fun y : G => φ y * (f : G → ℂ) (y⁻¹ * x)) μ := by
    intro f
    filter_upwards [(hbound f).2.2,
      ae_ae_shear μ (Lp.aestronglyMeasurable f).ae_eq_mk] with x hx1 hx2
    refine hx1.congr ?_
    filter_upwards [hx2] with y hy; rw [hy]
  have hTf_norm : ∀ f : Lp ℂ 2 μ, ‖Tf f‖ ≤ (μ E).toReal * ‖f‖ := by
    intro f
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hbound f).1.coeFn_toLp]
    have hle := (hbound f).2.1
    have hlt_rhs : μ E * eLpNorm (f : G → ℂ) 2 μ ≠ ⊤ :=
      (ENNReal.mul_lt_top hE_lt (Lp.memLp f).eLpNorm_lt_top).ne
    have := ENNReal.toReal_mono hlt_rhs hle
    rwa [ENNReal.toReal_mul] at this
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    LinearMap.mkContinuous
      { toFun := Tf
        map_add' := fun f₁ f₂ => by
          apply Lp.ext
          filter_upwards [hTf_coe (f₁ + f₂), Lp.coeFn_add (Tf f₁) (Tf f₂),
            hTf_coe f₁, hTf_coe f₂, hTf_slice_int f₁, hTf_slice_int f₂,
            ae_ae_shear μ (Lp.coeFn_add f₁ f₂)] with x h12 hadd h1 h2 hi1 hi2 ha
          rw [h12, hadd, Pi.add_apply, h1, h2, ← integral_add hi1 hi2]
          refine integral_congr_ae ?_
          filter_upwards [ha] with y hy
          rw [hy, Pi.add_apply, mul_add]
        map_smul' := fun c f => by
          dsimp only [RingHom.id_apply]
          apply Lp.ext
          filter_upwards [hTf_coe (c • f), Lp.coeFn_smul c (Tf f), hTf_coe f,
            ae_ae_shear μ (Lp.coeFn_smul c f)] with x hcf hsm hf ha
          rw [hcf, hsm, Pi.smul_apply, smul_eq_mul, hf, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [ha] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
      (μ E).toReal hTf_norm
  exact ⟨T, LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _, hTf_coe, hTf_slice_int⟩

/-! ### B2.3: Central convolution operator properties -/

lemma central_conv_data
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [LocallyCompactSpace S]
    {S₁ : Subgroup S} [S₁.Normal] [LocallyCompactSpace S₁]
    [SigmaCompactSpace S₁] [SecondCountableTopology S₁]
    [MeasurableSpace S₁] [BorelSpace S₁]
    (V : Set S₁) (hV_comp : IsCompact V) (hV_mem : V ∈ nhds (1 : S₁))
    (hV_symm : ∀ x ∈ V, x⁻¹ ∈ V) (hV_conj : ∀ g : S, ∀ x ∈ V, conjS g x ∈ V) :
    let K₀ : TopologicalSpace.PositiveCompacts S₁ :=
      ⟨⟨V, hV_comp⟩, ⟨1, mem_interior_iff_mem_nhds.mpr hV_mem⟩⟩
    let μ : Measure S₁ := Measure.haarMeasure K₀
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      ‖T‖ ≤ 1 ∧ IsSelfAdjoint T ∧
      (∀ t : S₁, Commute T (leftRegRep μ t)) ∧
      (∀ t : S₁, ‖(leftRegRep μ t - 1) * T‖ ≤
        (μ (symmDiff ((fun x => t * x) '' V) V)).toReal) ∧
      (∀ (g : S) (t : S₁),
        μ (symmDiff ((fun x => conjS g t * x) '' V) V) =
          μ (symmDiff ((fun x => t * x) '' V) V)) ∧
      (∀ ε > 0, ∃ U ∈ nhds (1 : S₁), ∀ t ∈ U,
        (μ (symmDiff ((fun x => t * x) '' V) V)).toReal < ε) ∧
      (∀ (f : Lp ℂ 2 μ) (A : Set S₁),
        (∀ᵐ x ∂μ, x ∉ A → (f : S₁ → ℂ) x = 0) →
        ∀ᵐ x ∂μ, x ∉ (fun p : S₁ × S₁ => p.1 * p.2) '' (V ×ˢ A) →
          ((T f : Lp ℂ 2 μ) : S₁ → ℂ) x = 0) ∧
      (∀ (f : Lp ℂ 2 μ), Integrable (f : S₁ → ℂ) μ →
        Integrable ((T f : Lp ℂ 2 μ) : S₁ → ℂ) μ ∧
          (∫ x : S₁, ((T f : Lp ℂ 2 μ) : S₁ → ℂ) x ∂μ) = ∫ x : S₁, (f : S₁ → ℂ) x ∂μ) := by
  intro K₀ μ
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀
  have hμV : μ V = 1 := Measure.haarMeasure_self
  have hV_meas : MeasurableSet V := hV_comp.isClosed.measurableSet
  have hV_lt : μ V < ⊤ := hV_comp.measure_lt_top
  obtain ⟨hμ_conj_raw, hμ_right, hμ_inv⟩ :=
    haarMeasure_conj_right_inv_invariant K₀ hV_symm hV_conj
  have hμ_conj : ∀ g : S, Measure.map (conjS g) μ = μ := hμ_conj_raw
  have : μ.IsMulRightInvariant := hμ_right
  have : μ.IsInvInvariant := hμ_inv
  let lam := leftRegRep μ
  have hV_ind_meas : Measurable (V.indicator (fun _ => (1 : ℂ))) :=
    measurable_const.indicator hV_meas
  have hV_ind_le : ∀ y : S₁,
      ‖V.indicator (fun _ => (1 : ℂ)) y‖ ≤ V.indicator (fun _ => (1 : ℝ)) y := fun y => by
    by_cases hy : y ∈ V <;> simp [Set.indicator, hy]
  obtain ⟨T, hT_norm_le, hT_coe, hT_slice_int⟩ :=
    exists_convOp μ V hV_meas hV_lt (V.indicator (fun _ => (1 : ℂ))) hV_ind_meas hV_ind_le
  have hT_norm : ‖T‖ ≤ 1 := by simpa [hμV] using hT_norm_le
  -- 1. Self-adjointness of T
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    change inner ℂ (T f) g = inner ℂ f (T g)
    let fm := (Lp.aestronglyMeasurable f).mk (f : S₁ → ℂ)
    let gm := (Lp.aestronglyMeasurable g).mk (g : S₁ → ℂ)
    have hfm_sm : StronglyMeasurable fm := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hgm_sm : StronglyMeasurable gm := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
    have hfm_ae : (f : S₁ → ℂ) =ᵐ[μ] fm := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hgm_ae : (g : S₁ → ℂ) =ᵐ[μ] gm := (Lp.aestronglyMeasurable g).ae_eq_mk
    let F : S₁ × S₁ → ℂ := fun p =>
      V.indicator (fun _ => (1 : ℂ)) p.2 * (starRingEnd ℂ (fm (p.2⁻¹ * p.1)) * gm p.1)
    have hF_sm : StronglyMeasurable F :=
      (hV_ind_meas.stronglyMeasurable.comp_measurable measurable_snd).mul
        ((Complex.continuous_conj.comp_stronglyMeasurable
          (hfm_sm.comp_measurable ((measurable_inv.comp measurable_snd).mul measurable_fst))).mul
          (hgm_sm.comp_measurable measurable_fst))
    have hF_int : Integrable F (μ.prod μ) := by
      refine ⟨hF_sm.aestronglyMeasurable, ?_⟩
      change ∫⁻ p : S₁ × S₁, ‖F p‖ₑ ∂(μ.prod μ) < ⊤
      rw [lintegral_prod_symm _ hF_sm.enorm.aemeasurable]
      have hslice_le : ∀ y : S₁,
          ∫⁻ x : S₁, ‖F (x, y)‖ₑ ∂μ ≤
            V.indicator (1 : S₁ → ENNReal) y * (eLpNorm fm 2 μ * eLpNorm gm 2 μ) := by
        intro y
        by_cases hy : y ∈ V
        · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
          have hfun : (fun x : S₁ => ‖F (x, y)‖ₑ) =
              fun x : S₁ => ‖fm (y⁻¹ * x)‖ₑ * ‖gm x‖ₑ := by
            ext x; simp [F, Set.indicator_of_mem hy, enorm_mul]
          rw [hfun]
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (hfm_sm.enorm.comp (measurable_const_mul y⁻¹)).aemeasurable
            hgm_sm.enorm.aemeasurable
          refine le_trans hcs ?_
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          have hp2 : (2 : ENNReal).toReal = 2 := by norm_num
          dsimp only [Function.comp_apply]
          rw [hp2, lintegral_mul_left_eq_self (fun x => ‖fm x‖ₑ ^ (2 : ℝ)) y⁻¹]
        · rw [Set.indicator_of_notMem hy, zero_mul]
          have hfun : ∀ x : S₁, ‖F (x, y)‖ₑ = 0 := fun x => by
            simp [F, Set.indicator_of_notMem hy]
          simp [hfun]
      have hV1_meas : Measurable (V.indicator (1 : S₁ → ENNReal)) :=
        measurable_const.indicator hV_meas
      have hle := lintegral_mono (μ := μ) hslice_le
      rw [lintegral_mul_const _ hV1_meas,
        lintegral_indicator_one hV_meas, hμV, one_mul,
        ← eLpNorm_congr_ae hfm_ae, ← eLpNorm_congr_ae hgm_ae] at hle
      exact lt_of_le_of_lt hle
        (ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top)
    let G : S₁ × S₁ → ℂ := fun p =>
      V.indicator (fun _ => (1 : ℂ)) p.2 * (starRingEnd ℂ (fm p.1) * gm (p.2⁻¹ * p.1))
    have hG_sm : StronglyMeasurable G :=
      (hV_ind_meas.stronglyMeasurable.comp_measurable measurable_snd).mul
        ((Complex.continuous_conj.comp_stronglyMeasurable
          (hfm_sm.comp_measurable measurable_fst)).mul
          (hgm_sm.comp_measurable ((measurable_inv.comp measurable_snd).mul measurable_fst)))
    have hG_int : Integrable G (μ.prod μ) := by
      refine ⟨hG_sm.aestronglyMeasurable, ?_⟩
      change ∫⁻ p : S₁ × S₁, ‖G p‖ₑ ∂(μ.prod μ) < ⊤
      rw [lintegral_prod_symm _ hG_sm.enorm.aemeasurable]
      have hslice_le : ∀ y : S₁,
          ∫⁻ x : S₁, ‖G (x, y)‖ₑ ∂μ ≤
            V.indicator (1 : S₁ → ENNReal) y * (eLpNorm fm 2 μ * eLpNorm gm 2 μ) := by
        intro y
        by_cases hy : y ∈ V
        · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
          have hfun : (fun x : S₁ => ‖G (x, y)‖ₑ) =
              fun x : S₁ => ‖fm x‖ₑ * ‖gm (y⁻¹ * x)‖ₑ := by
            ext x; simp [G, Set.indicator_of_mem hy, enorm_mul]
          rw [hfun]
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            hfm_sm.enorm.aemeasurable
            (hgm_sm.enorm.comp (measurable_const_mul y⁻¹)).aemeasurable
          refine le_trans hcs ?_
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          have hp2 : (2 : ENNReal).toReal = 2 := by norm_num
          dsimp only [Function.comp_apply]
          rw [hp2, lintegral_mul_left_eq_self (fun x => ‖gm x‖ₑ ^ (2 : ℝ)) y⁻¹]
        · rw [Set.indicator_of_notMem hy, zero_mul]
          have hfun : ∀ x : S₁, ‖G (x, y)‖ₑ = 0 := fun x => by
            simp [G, Set.indicator_of_notMem hy]
          simp [hfun]
      have hV1_meas : Measurable (V.indicator (1 : S₁ → ENNReal)) :=
        measurable_const.indicator hV_meas
      have hle := lintegral_mono (μ := μ) hslice_le
      rw [lintegral_mul_const _ hV1_meas,
        lintegral_indicator_one hV_meas, hμV, one_mul,
        ← eLpNorm_congr_ae hfm_ae, ← eLpNorm_congr_ae hgm_ae] at hle
      exact lt_of_le_of_lt hle
        (ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top)
    have hT_coe_m : ∀ (h : Lp ℂ 2 μ),
        ((T h : Lp ℂ 2 μ) : S₁ → ℂ) =ᵐ[μ]
          fun x => ∫ y : S₁, V.indicator (fun _ => (1 : ℂ)) y *
            (Lp.aestronglyMeasurable h).mk (h : S₁ → ℂ) (y⁻¹ * x) ∂μ := by
      intro h
      filter_upwards [hT_coe h, ae_ae_shear μ (Lp.aestronglyMeasurable h).ae_eq_mk] with x hx1 hx2
      rw [hx1]
      refine integral_congr_ae ?_
      filter_upwards [hx2] with y hy; rw [hy]
    have hLHS : inner ℂ (T f) g = ∫ x : S₁, ∫ y : S₁, F (x, y) ∂μ ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hT_coe_m f, hgm_ae] with x hTf hgx
      rw [hTf, hgx, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
      congr 1; ext y
      dsimp only [F]
      have hVconj : starRingEnd ℂ (V.indicator (fun _ => (1 : ℂ)) y) =
          V.indicator (fun _ => (1 : ℂ)) y := by
        by_cases hy : y ∈ V <;> simp [Set.indicator, hy]
      rw [map_mul, hVconj]; ring
    have hRHS : inner ℂ f (T g) = ∫ x : S₁, ∫ y : S₁, G (x, y) ∂μ ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfm_ae, hT_coe_m g] with x hfx hTg
      rw [hfx, hTg, RCLike.inner_apply, ← integral_mul_const]
      congr 1; ext y
      dsimp only [G]; ring
    rw [hLHS, hRHS,
      integral_integral_swap (f := fun x y => F (x, y)) hF_int,
      integral_integral_swap (f := fun x y => G (x, y)) hG_int]
    have hinner : ∀ y : S₁, (∫ x : S₁, F (x, y) ∂μ) = ∫ x : S₁, G (x, y⁻¹) ∂μ := by
      intro y
      rw [(integral_mul_left_eq_self (fun x => F (x, y)) y).symm]
      congr 1; ext x
      have hVinv : V.indicator (fun _ => (1 : ℂ)) y⁻¹ = V.indicator (fun _ => (1 : ℂ)) y := by
        by_cases hy : y ∈ V
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hV_symm y hy)]
        · have hy' : y⁻¹ ∉ V := fun h => hy (by simpa using hV_symm y⁻¹ h)
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
      simp only [F, G, inv_mul_cancel_left, inv_inv, hVinv]
    simp_rw [hinner]
    exact integral_inv_eq_self (fun y => ∫ x : S₁, G (x, y) ∂μ) μ
  -- 2. Commutation with lam t
  have hT_comm : ∀ t : S₁, Commute T (lam t) := by
    intro t
    change T * lam t = lam t * T
    ext1 f; apply Lp.ext
    change ((T (lam t f) : Lp ℂ 2 μ) : S₁ → ℂ) =ᵐ[μ] ((lam t (T f) : Lp ℂ 2 μ) : S₁ → ℂ)
    have hmp_t := measurePreserving_mul_left μ t⁻¹
    filter_upwards [hT_coe (lam t f), leftRegRep_coeFn μ t (T f),
      hmp_t.quasiMeasurePreserving.ae_eq_comp (hT_coe f),
      ae_ae_shear μ (leftRegRep_coeFn μ t f)] with x h1 h2 h3 h4
    rw [h1, h2]
    dsimp only [Function.comp_apply] at h3 ⊢
    rw [h3]
    have hstep1 : (∫ y : S₁, V.indicator (fun _ => (1 : ℂ)) y *
          ((lam t f : Lp ℂ 2 μ) : S₁ → ℂ) (y⁻¹ * x) ∂μ) =
        ∫ y : S₁, V.indicator (fun _ => (1 : ℂ)) y *
          (f : S₁ → ℂ) (t⁻¹ * (y⁻¹ * x)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h4] with y hy; rw [hy]
    rw [hstep1]
    have hmp_conj : MeasurePreserving (conjS (S₁ := S₁) t.1) μ μ :=
      ⟨(conjS_continuous t.1).measurable, hμ_conj t.1⟩
    let e : S₁ ≃ᵐ S₁ :=
      { toFun := conjS t.1
        invFun := conjS t.1⁻¹
        left_inv := conjS_comp_inv t.1
        right_inv := conjS_inv_comp t.1
        measurable_toFun := (conjS_continuous t.1).measurable
        measurable_invFun := (conjS_continuous t.1⁻¹).measurable }
    rw [(hmp_conj.integral_comp e.measurableEmbedding _).symm]
    congr 1; ext z
    have hVconj : V.indicator (fun _ => (1 : ℂ)) (conjS t.1 z) =
        V.indicator (fun _ => (1 : ℂ)) z := by
      by_cases hz : z ∈ V
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hV_conj t.1 z hz)]
      · have hz' : conjS t.1 z ∉ V := fun h => hz (by
          have := hV_conj t.1⁻¹ _ h; rwa [conjS_comp_inv] at this)
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    have harg : t⁻¹ * ((conjS t.1 z)⁻¹ * x) = z⁻¹ * (t⁻¹ * x) := by
      apply Subtype.ext
      change t.1⁻¹ * ((t.1 * z.1 * t.1⁻¹)⁻¹ * x.1) = z.1⁻¹ * (t.1⁻¹ * x.1)
      group
    rw [hVconj, harg]
  -- 3. Norm bound on (lam t - 1) * T
  have hlamT_norm : ∀ t : S₁,
      ‖(lam t - 1) * T‖ ≤ (μ (symmDiff ((fun x => t * x) '' V) V)).toReal := by
    intro t
    let Vt : Set S₁ := (fun x => t * x) '' V
    have hVt_comp : IsCompact Vt := hV_comp.image (continuous_const.mul continuous_id)
    have hVt_meas : MeasurableSet Vt := hVt_comp.isClosed.measurableSet
    have hVt_lt : μ Vt < ⊤ := hVt_comp.measure_lt_top
    let E : Set S₁ := symmDiff Vt V
    have hE_meas : MeasurableSet E := hVt_meas.symmDiff hV_meas
    have hE_lt : μ E < ⊤ := by
      refine lt_of_le_of_lt (measure_mono (show E ⊆ Vt ∪ V from by
        intro x hx; rcases hx with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h)) ?_
      exact lt_of_le_of_lt (measure_union_le Vt V) (ENNReal.add_lt_top.mpr ⟨hVt_lt, hV_lt⟩)
    let φ : S₁ → ℂ := fun z => Vt.indicator (fun _ => (1 : ℂ)) z - V.indicator (fun _ => (1 : ℂ)) z
    have hφ_meas : Measurable φ :=
      (measurable_const.indicator hVt_meas).sub (measurable_const.indicator hV_meas)
    have hφ_le : ∀ z : S₁, ‖φ z‖ ≤ E.indicator (fun _ => (1 : ℝ)) z := by
      intro z
      by_cases h1 : z ∈ Vt <;> by_cases h2 : z ∈ V
      · simp [φ, E, Set.indicator, h1, h2]; split_ifs <;> norm_num
      · have hzE : z ∈ E := Or.inl ⟨h1, h2⟩
        simp [φ, Set.indicator, h1, h2, hzE]
      · have hzE : z ∈ E := Or.inr ⟨h2, h1⟩
        simp [φ, Set.indicator, h1, h2, hzE]
      · simp [φ, E, Set.indicator, h1, h2]; split_ifs <;> norm_num
    obtain ⟨D, hD_norm, hD_coe, _⟩ := exists_convOp μ E hE_meas hE_lt φ hφ_meas hφ_le
    obtain ⟨_, _, _, hVt_slice_int⟩ := exists_convOp μ Vt hVt_meas hVt_lt
      (Vt.indicator (fun _ => (1 : ℂ))) (measurable_const.indicator hVt_meas) (fun z => by
        by_cases hz : z ∈ Vt <;> simp [Set.indicator, hz])
    have hEq : (lam t - 1) * T = D := by
      ext1 f; apply Lp.ext
      have hmp_t := measurePreserving_mul_left μ t⁻¹
      filter_upwards [Lp.coeFn_sub (lam t (T f)) (T f),
        leftRegRep_coeFn μ t (T f),
        hmp_t.quasiMeasurePreserving.ae_eq_comp (hT_coe f),
        hT_coe f, hD_coe f, hVt_slice_int f, hT_slice_int f] with x hsub hlt hltT hTf hDf hiVt hiV
      change ((lam t (T f) - T f : Lp ℂ 2 μ) : S₁ → ℂ) x = ((D f : Lp ℂ 2 μ) : S₁ → ℂ) x
      rw [hsub, Pi.sub_apply, hlt, hTf, hDf]
      dsimp only [Function.comp_apply] at hltT ⊢
      rw [hltT]
      have hshift : (∫ y : S₁, V.indicator (fun _ => (1 : ℂ)) y *
            (f : S₁ → ℂ) (y⁻¹ * (t⁻¹ * x)) ∂μ) =
          ∫ z : S₁, Vt.indicator (fun _ => (1 : ℂ)) z * (f : S₁ → ℂ) (z⁻¹ * x) ∂μ := by
        rw [← integral_mul_left_eq_self
          (fun z : S₁ => Vt.indicator (fun _ => (1 : ℂ)) z * (f : S₁ → ℂ) (z⁻¹ * x)) t]
        congr 1; ext y
        have hmem : t * y ∈ Vt ↔ y ∈ V :=
          ⟨fun ⟨_, hw, htw⟩ => (mul_left_cancel htw) ▸ hw, fun hy => ⟨y, hy, rfl⟩⟩
        have hind : Vt.indicator (fun _ => (1 : ℂ)) (t * y) = V.indicator (fun _ => (1 : ℂ)) y := by
          by_cases hy : y ∈ V
          · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
        rw [hind, mul_inv_rev, mul_assoc]
      rw [hshift, ← integral_sub hiVt hiV]
      congr 1; ext z
      dsimp only [φ]; ring
    rw [hEq]; exact hD_norm
  -- 4. S-conjugation invariance of μ (symmDiff (t • V) V)
  have hμ_symmDiff_conj : ∀ (g : S) (t : S₁),
      μ (symmDiff ((fun x => conjS g t * x) '' V) V) =
        μ (symmDiff ((fun x => t * x) '' V) V) := by
    intro g t
    have hVt_meas : MeasurableSet ((fun x => conjS g t * x) '' V) :=
      (hV_comp.image (continuous_const.mul continuous_id)).isClosed.measurableSet
    have hsd_meas : MeasurableSet (symmDiff ((fun x => conjS g t * x) '' V) V) :=
      hVt_meas.symmDiff hV_meas
    conv_lhs => rw [← hμ_conj g, Measure.map_apply (conjS_continuous g).measurable hsd_meas]
    congr 1
    ext x
    have hmemV : conjS g x ∈ V ↔ x ∈ V :=
      ⟨fun h => by have := hV_conj g⁻¹ _ h; rwa [conjS_comp_inv] at this, hV_conj g x⟩
    have hmemVt : conjS g x ∈ (fun y => conjS g t * y) '' V ↔ x ∈ (fun y => t * y) '' V := by
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine ⟨conjS g⁻¹ y, hV_conj g⁻¹ y hy, ?_⟩
        have h := congr_arg (conjS g⁻¹) hxy
        simpa [conjS_mul, conjS_comp_inv] using h
      · rintro ⟨y, hy, rfl⟩
        exact ⟨conjS g y, hV_conj g y hy, (conjS_mul g t y).symm⟩
    simp only [Set.mem_preimage, Set.mem_symmDiff, hmemV, hmemVt]
  -- 5. Continuity of μ (symmDiff (t • V) V) → 0 as t → 1
  have hμ_symmDiff_tendsto : ∀ ε > 0, ∃ U ∈ nhds (1 : S₁), ∀ t ∈ U,
      (μ (symmDiff ((fun x => t * x) '' V) V)).toReal < ε := by
    intro ε hε
    have hr_lt : μ V < 1 + ENNReal.ofReal (ε / 2) := by
      rw [hμV]
      have hpos : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by positivity)
      exact ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne'
    obtain ⟨O, hVO, hO_open, hμO_lt⟩ := Set.exists_isOpen_lt_of_lt V _ hr_lt
    have hpt : ∀ v ∈ V, ∃ (A B : Set S₁), IsOpen A ∧ (1 : S₁) ∈ A ∧
        IsOpen B ∧ v ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a * b ∈ O := by
      intro v hv
      have hmul_mem : (fun p : S₁ × S₁ => p.1 * p.2) ⁻¹' O ∈ nhds ((1 : S₁), v) :=
        continuous_mul.continuousAt.preimage_mem_nhds
          (by simpa using hO_open.mem_nhds (hVO hv))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul_mem
      obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := hmul_mem
      obtain ⟨A, hA_sub, hA_open, h1A⟩ := mem_nhds_iff.mp hA₀
      obtain ⟨B, hB_sub, hB_open, hvB⟩ := mem_nhds_iff.mp hB₀
      exact ⟨A, B, hA_open, h1A, hB_open, hvB,
        fun a ha b hb => hAB (Set.mk_mem_prod (hA_sub ha) (hB_sub hb))⟩
    have hcov_ex : ∃ U ∈ nhds (1 : S₁), ∀ t ∈ U, (fun x => t * x) '' V ⊆ O := by
      choose A B hA_open h1A hB_open hvB hAB using fun v : V => hpt v.1 v.2
      have hcov : V ⊆ ⋃ v : V, B v := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hvB ⟨x, hx⟩⟩
      obtain ⟨F, hF⟩ := hV_comp.elim_finite_subcover B hB_open hcov
      let U : Set S₁ := ⋂ v ∈ F, A v
      have hU_open : IsOpen U := isOpen_biInter_finset fun v _ => hA_open v
      have h1U : (1 : S₁) ∈ U := Set.mem_iInter₂.mpr fun v _ => h1A v
      refine ⟨U, hU_open.mem_nhds h1U, ?_⟩
      rintro t ht _ ⟨x, hxV, rfl⟩
      have hxF := hF hxV
      rw [Set.mem_iUnion₂] at hxF
      obtain ⟨v, hvF, hxv⟩ := hxF
      exact hAB v t (Set.mem_iInter₂.mp ht v hvF) x hxv
    obtain ⟨U, hU_mem, hU_sub⟩ := hcov_ex
    refine ⟨U, hU_mem, fun t ht => ?_⟩
    let Vt : Set S₁ := (fun x => t * x) '' V
    have hVt_sub : Vt ⊆ O := hU_sub t ht
    have hVt_meas : MeasurableSet Vt :=
      (hV_comp.image (continuous_const.mul continuous_id)).isClosed.measurableSet
    have hμVt : μ Vt = 1 := by
      have hpre : (fun x : S₁ => t⁻¹ * x) ⁻¹' V = Vt := by
        ext x; constructor
        · intro hx; exact ⟨t⁻¹ * x, hx, mul_inv_cancel_left t x⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy
      rw [← hpre,
        (measurePreserving_mul_left μ t⁻¹).measure_preimage hV_meas.nullMeasurableSet, hμV]
    have hsd_sub : symmDiff Vt V ⊆ (O \ V) ∪ (O \ Vt) := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hVt_sub h1, h2⟩
      · exact Or.inr ⟨hVO h1, h2⟩
    have hOV_lt : μ (O \ V) < ENNReal.ofReal (ε / 2) := by
      rw [measure_sdiff hVO hV_meas.nullMeasurableSet hV_lt.ne, hμV]
      by_contra hnot
      rw [not_lt] at hnot
      have h1O : (1 : ENNReal) ≤ μ O := hμV ▸ measure_mono hVO
      have hge : 1 + ENNReal.ofReal (ε / 2) ≤ 1 + (μ O - 1) := add_le_add le_rfl hnot
      rw [add_tsub_cancel_of_le h1O] at hge
      exact not_lt_of_ge hge hμO_lt
    have hOVt_lt : μ (O \ Vt) < ENNReal.ofReal (ε / 2) := by
      rw [measure_sdiff hVt_sub hVt_meas.nullMeasurableSet (by rw [hμVt]; exact ENNReal.one_ne_top),
        hμVt]
      by_contra hnot
      rw [not_lt] at hnot
      have h1O : (1 : ENNReal) ≤ μ O := hμVt ▸ measure_mono hVt_sub
      have hge : 1 + ENNReal.ofReal (ε / 2) ≤ 1 + (μ O - 1) := add_le_add le_rfl hnot
      rw [add_tsub_cancel_of_le h1O] at hge
      exact not_lt_of_ge hge hμO_lt
    have hsd_lt : μ (symmDiff Vt V) < ENNReal.ofReal ε := by
      calc μ (symmDiff Vt V)
          ≤ μ ((O \ V) ∪ (O \ Vt)) := measure_mono hsd_sub
        _ ≤ μ (O \ V) + μ (O \ Vt) := measure_union_le _ _
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hOV_lt hOVt_lt
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact ENNReal.toReal_lt_of_lt_ofReal hsd_lt
  -- 6. Support propagation of T
  have hT_supp : ∀ (f : Lp ℂ 2 μ) (A : Set S₁),
      (∀ᵐ x ∂μ, x ∉ A → (f : S₁ → ℂ) x = 0) →
      ∀ᵐ x ∂μ, x ∉ (fun p : S₁ × S₁ => p.1 * p.2) '' (V ×ˢ A) →
        ((T f : Lp ℂ 2 μ) : S₁ → ℂ) x = 0 := by
    intro f A hfA
    filter_upwards [hT_coe f, ae_ae_shear μ hfA] with x hTx hx2 hx_not
    rw [hTx]
    have hzero : (fun y : S₁ => V.indicator (fun _ => (1 : ℂ)) y * (f : S₁ → ℂ) (y⁻¹ * x)) =ᵐ[μ]
        fun _ => (0 : ℂ) := by
      filter_upwards [hx2] with y hy
      by_cases hyV : y ∈ V
      · have hnotA : y⁻¹ * x ∉ A := fun hA =>
          hx_not ⟨(y, y⁻¹ * x), ⟨hyV, hA⟩, mul_inv_cancel_left y x⟩
        rw [hy hnotA, mul_zero]
      · rw [Set.indicator_of_notMem hyV, zero_mul]
    rw [integral_congr_ae hzero, integral_zero]
  -- 7. Integral preservation of T
  have hT_int : ∀ (f : Lp ℂ 2 μ), Integrable (f : S₁ → ℂ) μ →
      Integrable ((T f : Lp ℂ 2 μ) : S₁ → ℂ) μ ∧
        (∫ x : S₁, ((T f : Lp ℂ 2 μ) : S₁ → ℂ) x ∂μ) = ∫ x : S₁, (f : S₁ → ℂ) x ∂μ := by
    intro f hf_int
    let fm := (Lp.aestronglyMeasurable f).mk (f : S₁ → ℂ)
    have hfm_sm : StronglyMeasurable fm := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hfm_ae : (f : S₁ → ℂ) =ᵐ[μ] fm := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hfm_int : Integrable fm μ := hf_int.congr hfm_ae
    let K : S₁ × S₁ → ℂ := fun p => V.indicator (fun _ => (1 : ℂ)) p.2 * fm (p.2⁻¹ * p.1)
    have hK_sm : StronglyMeasurable K :=
      (hV_ind_meas.stronglyMeasurable.comp_measurable measurable_snd).mul
        (hfm_sm.comp_measurable ((measurable_inv.comp measurable_snd).mul measurable_fst))
    have hK_int : Integrable K (μ.prod μ) := by
      refine ⟨hK_sm.aestronglyMeasurable, ?_⟩
      change ∫⁻ p : S₁ × S₁, ‖K p‖ₑ ∂(μ.prod μ) < ⊤
      rw [lintegral_prod_symm _ hK_sm.enorm.aemeasurable]
      have hslice : ∀ y : S₁, ∫⁻ x : S₁, ‖K (x, y)‖ₑ ∂μ =
          V.indicator (1 : S₁ → ENNReal) y * ∫⁻ x : S₁, ‖fm x‖ₑ ∂μ := by
        intro y
        by_cases hy : y ∈ V
        · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
          have hfun : (fun x : S₁ => ‖K (x, y)‖ₑ) = fun x : S₁ => ‖fm (y⁻¹ * x)‖ₑ := by
            ext x; simp [K, Set.indicator_of_mem hy]
          rw [hfun, lintegral_mul_left_eq_self (fun x => ‖fm x‖ₑ) y⁻¹]
        · rw [Set.indicator_of_notMem hy, zero_mul]
          have hfun : ∀ x : S₁, ‖K (x, y)‖ₑ = 0 := fun x => by
            simp [K, Set.indicator_of_notMem hy]
          simp [hfun]
      simp_rw [hslice]
      have hV1_meas : Measurable (V.indicator (1 : S₁ → ENNReal)) :=
        measurable_const.indicator hV_meas
      rw [lintegral_mul_const _ hV1_meas,
        lintegral_indicator_one hV_meas, hμV, one_mul]
      exact hfm_int.2
    have hTf_eq_K : ((T f : Lp ℂ 2 μ) : S₁ → ℂ) =ᵐ[μ] fun x => ∫ y : S₁, K (x, y) ∂μ := by
      filter_upwards [hT_coe f, ae_ae_shear μ hfm_ae] with x hx1 hx2
      rw [hx1]
      refine integral_congr_ae ?_
      filter_upwards [hx2] with y hy; rw [hy]
    have hint_K_left : Integrable (fun x : S₁ => ∫ y : S₁, K (x, y) ∂μ) μ :=
      hK_int.integral_prod_left
    refine ⟨hint_K_left.congr hTf_eq_K.symm, ?_⟩
    rw [integral_congr_ae hTf_eq_K, integral_integral_swap (f := fun x y => K (x, y)) hK_int]
    have hinner : ∀ y : S₁, (∫ x : S₁, K (x, y) ∂μ) =
        V.indicator (fun _ => (1 : ℂ)) y * ∫ x : S₁, fm x ∂μ := fun y => by
      dsimp only [K]
      rw [integral_const_mul, integral_mul_left_eq_self fm y⁻¹]
    simp_rw [hinner]
    rw [integral_mul_const, integral_indicator_const (1 : ℂ) hV_meas,
      Measure.real, hμV, ENNReal.toReal_one, one_smul, one_mul,
      integral_congr_ae hfm_ae.symm]
  exact ⟨T, hT_norm, hT_sa, hT_comm, hlamT_norm, hμ_symmDiff_conj, hμ_symmDiff_tendsto,
    hT_supp, hT_int⟩

/-! ### B2.4: Abstract C*-algebra spectral cutoff and second-countable SIN separation lemma -/

lemma cfc_spectral_cutoff
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonnegSpectrumClass ℝ A] (a : A) (ha : IsSelfAdjoint a) (hnn : 0 ≤ a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A_op G_op : A,
      a * G_op * A_op = A_op ∧
      ‖G_op‖ ≤ 2 / δ ∧
      (∀ b : A, Commute a b → Commute A_op b) ∧
      ‖(1 - A_op) * a‖ ≤ δ := by
  let h_δ : ℝ → ℝ := fun r => min 1 (max 0 ((r - δ / 2) / (δ / 2)))
  let g₀ : ℝ → ℝ := fun r => (max r (δ / 2))⁻¹
  have hh_cont : Continuous h_δ :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have hg₀_cont : Continuous g₀ :=
    (continuous_id.max continuous_const).inv₀ fun r =>
      ne_of_gt (lt_of_lt_of_le (by positivity : (0 : ℝ) < δ / 2) (le_max_right r _))
  have h_id_eq : ∀ r : ℝ, r * g₀ r * h_δ r = h_δ r := by
    intro r
    by_cases hr : r ≤ δ / 2
    · have h0 : h_δ r = 0 := by
        dsimp only [h_δ]
        have hle0 : (r - δ / 2) / (δ / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        rw [max_eq_left hle0, min_eq_right (by norm_num)]
      rw [h0, mul_zero]
    · push Not at hr
      have hmax : max r (δ / 2) = r := max_eq_left (le_of_lt hr)
      have hr0 : r ≠ 0 := ne_of_gt (lt_trans (by positivity : (0 : ℝ) < δ / 2) hr)
      dsimp only [g₀]
      rw [hmax, mul_inv_cancel₀ hr0, one_mul]
  have hg₀_bound : ∀ r : ℝ, ‖g₀ r‖ ≤ 2 / δ := by
    intro r
    have hmax_ge : δ / 2 ≤ max r (δ / 2) := le_max_right r (δ / 2)
    have hmax_pos : 0 < max r (δ / 2) := lt_of_lt_of_le (by positivity) hmax_ge
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hmax_pos.le)]
    calc (max r (δ / 2))⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by positivity) hmax_ge
      _ = 2 / δ := by field_simp
  have herr_bound : ∀ r : ℝ, 0 ≤ r → ‖(1 - h_δ r) * r‖ ≤ δ := by
    intro r hr
    have hh_nn : 0 ≤ h_δ r := le_min (by norm_num) (le_max_left _ _)
    have hh_le1 : h_δ r ≤ 1 := min_le_left _ _
    have h1h_nn : 0 ≤ 1 - h_δ r := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg h1h_nn hr)]
    by_cases hrδ : δ ≤ r
    · have hh1 : h_δ r = 1 := by
        dsimp only [h_δ]
        have hge1 : 1 ≤ (r - δ / 2) / (δ / 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [max_eq_right (by linarith), min_eq_left hge1]
      rw [hh1]; linarith
    · push Not at hrδ
      calc (1 - h_δ r) * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hr
        _ = r := one_mul r
        _ ≤ δ := le_of_lt hrδ
  refine ⟨cfc h_δ a, cfc g₀ a, ?_, ?_, ?_, ?_⟩
  · have h1 : cfc (fun r : ℝ => r * g₀ r) a = a * cfc g₀ a := by
      rw [cfc_mul (fun r : ℝ => r) g₀ a continuousOn_id hg₀_cont.continuousOn, cfc_id' ℝ a]
    have h2 : cfc (fun r : ℝ => r * g₀ r * h_δ r) a =
        cfc (fun r : ℝ => r * g₀ r) a * cfc h_δ a :=
      cfc_mul (fun r : ℝ => r * g₀ r) h_δ a
        (continuous_id.mul hg₀_cont).continuousOn hh_cont.continuousOn
    rw [← h1, ← h2]
    congr 1; funext r; exact h_id_eq r
  · exact norm_cfc_le (by positivity) fun r _ => hg₀_bound r
  · intro b hb
    exact hb.cfc (by rwa [ha.star_eq]) h_δ
  · have h1 : (1 - cfc h_δ a) * a = cfc (fun r : ℝ => (1 - h_δ r) * r) a := by
      change (1 - cfc h_δ a) * a = cfc (fun r : ℝ => ((1 : ℝ → ℝ) r - h_δ r) * r) a
      rw [cfc_mul (fun r : ℝ => (1 : ℝ → ℝ) r - h_δ r) (fun r : ℝ => r) a
        (continuous_const.sub hh_cont).continuousOn continuousOn_id,
        cfc_sub (1 : ℝ → ℝ) h_δ a continuousOn_const hh_cont.continuousOn,
        cfc_one ℝ a, cfc_id' ℝ a]
    rw [h1]
    exact norm_cfc_le hδ.le fun r hr => herr_bound r (spectrum_nonneg_of_nonneg hnn hr)

lemma spectral_cutoff_sep
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
    {S₁ : Subgroup S} [S₁.Normal] [LocallyCompactSpace S₁]
    [SigmaCompactSpace S₁] [SecondCountableTopology S₁]
    [MeasurableSpace S₁] [BorelSpace S₁]
    {V W_c : Set S₁} (hV_comp : IsCompact V)
    (hV_mul3 : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a * b * c ∈ W_c)
    {s₀ : S₁} (hW_sep : ∀ x ∈ W_c, ∀ y ∈ W_c, x * y⁻¹ ≠ s₀)
    (K₀ : TopologicalSpace.PositiveCompacts S₁) (hK₀_eq : (K₀ : Set S₁) = V)
    (T : Lp ℂ 2 (Measure.haarMeasure K₀) →L[ℂ] Lp ℂ 2 (Measure.haarMeasure K₀))
    (hT_norm : ‖T‖ ≤ 1) (hT_sa : IsSelfAdjoint T)
    (hT_comm : ∀ t : S₁, Commute T (leftRegRep (Measure.haarMeasure K₀) t))
    (hlamT_norm : ∀ t : S₁,
      ‖(leftRegRep (Measure.haarMeasure K₀) t - 1) * T‖ ≤
        (Measure.haarMeasure K₀ (symmDiff ((fun x => t * x) '' V) V)).toReal)
    (hμ_symmDiff_conj : ∀ (g : S) (t : S₁),
      Measure.haarMeasure K₀ (symmDiff ((fun x => conjS g t * x) '' V) V) =
        Measure.haarMeasure K₀ (symmDiff ((fun x => t * x) '' V) V))
    (hμ_symmDiff_tendsto : ∀ ε > 0, ∃ U ∈ nhds (1 : S₁), ∀ t ∈ U,
      (Measure.haarMeasure K₀ (symmDiff ((fun x => t * x) '' V) V)).toReal < ε)
    (hT_supp : ∀ (f : Lp ℂ 2 (Measure.haarMeasure K₀)) (A : Set S₁),
      (∀ᵐ x ∂(Measure.haarMeasure K₀), x ∉ A → (f : S₁ → ℂ) x = 0) →
      ∀ᵐ x ∂(Measure.haarMeasure K₀),
        x ∉ (fun p : S₁ × S₁ => p.1 * p.2) '' (V ×ˢ A) →
          ((T f : Lp ℂ 2 (Measure.haarMeasure K₀)) : S₁ → ℂ) x = 0)
    (hT_int : ∀ (f : Lp ℂ 2 (Measure.haarMeasure K₀)),
      Integrable (f : S₁ → ℂ) (Measure.haarMeasure K₀) →
      Integrable ((T f : Lp ℂ 2 (Measure.haarMeasure K₀)) : S₁ → ℂ) (Measure.haarMeasure K₀) ∧
        (∫ x : S₁, ((T f : Lp ℂ 2 (Measure.haarMeasure K₀)) : S₁ → ℂ) x ∂(Measure.haarMeasure K₀)) =
          ∫ x : S₁, (f : S₁ → ℂ) x ∂(Measure.haarMeasure K₀)) :
    ∃ (H₀ : Type u) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
      (_ : CompleteSpace H₀) (ρ₁ : S₁ →* (H₀ →L[ℂ] H₀)),
      (∀ (t : S₁) (x y : H₀), inner ℂ (ρ₁ t x) (ρ₁ t y) = inner ℂ x y) ∧
      (∀ ε > 0, ∃ U ∈ nhds (1 : S₁), ∀ t ∈ U, ∀ g : S,
        ‖ρ₁ ⟨g * t.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› t.1 t.2 g⟩ - 1‖ < ε) ∧
      ρ₁ s₀ ≠ 1 := by
  let μ : Measure S₁ := Measure.haarMeasure K₀
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀
  have hμV : μ V = 1 := by rw [← hK₀_eq]; exact Measure.haarMeasure_self
  have hV_meas : MeasurableSet V := hV_comp.isClosed.measurableSet
  have hV_lt : μ V < ⊤ := hV_comp.measure_lt_top
  let lam := leftRegRep μ
  let S_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := T * T
  have hS_sa : IsSelfAdjoint S_op := by
    change star (T * T) = T * T
    rw [star_mul, hT_sa.star_eq]
  have hS_nn : 0 ≤ S_op := by
    have heq : S_op = star T * T := by rw [hT_sa.star_eq]
    rw [heq]
    exact star_mul_self_nonneg T
  have hS_comm : ∀ t : S₁, Commute S_op (lam t) := fun t => (hT_comm t).mul_left (hT_comm t)
  -- Test vector u := 1_V and v := S_op u
  let u : Lp ℂ 2 μ := indicatorConstLp 2 hV_meas hV_lt.ne (1 : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
      eLpNorm_indicator_const hV_meas (by norm_num) (by norm_num), hμV]
    simp
  have hu_int : Integrable (u : S₁ → ℂ) μ :=
    ((integrableOn_const (hs := hV_lt.ne)).integrable_indicator hV_meas).congr
      indicatorConstLp_coeFn.symm
  have hu_int_eq : (∫ x : S₁, (u : S₁ → ℂ) x ∂μ) = 1 := by
    rw [integral_congr_ae indicatorConstLp_coeFn, integral_indicator_const (1 : ℂ) hV_meas,
      Measure.real, hμV, ENNReal.toReal_one, one_smul]
  have hu_supp : ∀ᵐ x ∂μ, x ∉ V → (u : S₁ → ℂ) x = 0 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hV_meas) (hμs := hV_lt.ne)
      (c := (1 : ℂ))]
      with x hx hxV
    rw [hx, Set.indicator_of_notMem hxV]
  let v : Lp ℂ 2 μ := S_op u
  have hv_supp_Wc : ∀ᵐ x ∂μ, x ∉ W_c → (v : S₁ → ℂ) x = 0 := by
    have h1 := hT_supp u V hu_supp
    have h2 := hT_supp (T u) ((fun p : S₁ × S₁ => p.1 * p.2) '' (V ×ˢ V)) h1
    filter_upwards [h2] with x hx hxW
    apply hx
    rintro ⟨⟨a, bc⟩, ⟨ha, ⟨b, c⟩, ⟨hb, hc⟩, rfl⟩, rfl⟩
    exact hxW (by simpa [mul_assoc] using hV_mul3 a ha b hb c hc)
  have hv_int_eq : (∫ x : S₁, (v : S₁ → ℂ) x ∂μ) = 1 := by
    have h1 := hT_int u hu_int
    have h2 := hT_int (T u) h1.1
    change ∫ x : S₁, ((T (T u) : Lp ℂ 2 μ) : S₁ → ℂ) x ∂μ = 1
    rw [h2.2, h1.2, hu_int_eq]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (v : S₁ → ℂ) =ᵐ[μ] fun _ => (0 : ℂ) := by
      filter_upwards [h0 ▸ Lp.coeFn_zero ℂ 2 μ] with x hx; exact hx
    have h := integral_congr_ae hcoe
    rw [hv_int_eq, integral_zero] at h
    exact one_ne_zero h
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  -- Orthogonality: inner ℂ (lam s₀ v) v = 0, so ‖lam s₀ v - v‖^2 = 2 * ‖v‖^2
  have hinner_zero : inner ℂ (lam s₀ v) v = 0 := by
    rw [L2.inner_def]
    have hmp_s₀ := measurePreserving_mul_left μ s₀⁻¹
    have hzero : (fun x : S₁ => inner ℂ ((lam s₀ v : Lp ℂ 2 μ) x) ((v : S₁ → ℂ) x)) =ᵐ[μ]
        fun _ => (0 : ℂ) := by
      filter_upwards [leftRegRep_coeFn μ s₀ v, hv_supp_Wc,
        hmp_s₀.quasiMeasurePreserving.tendsto_ae.eventually hv_supp_Wc] with x hlam hv1 hv2
      by_cases hxW : x ∈ W_c
      · have hsx : s₀⁻¹ * x ∉ W_c := fun h =>
          hW_sep x hxW (s₀⁻¹ * x) h (by group)
        rw [hlam, hv2 hsx, inner_zero_left]
      · rw [hv1 hxW, inner_zero_right]
    rw [integral_congr_ae hzero, integral_zero]
  have hv_move_sq : ‖lam s₀ v - v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
    have hsq := norm_sub_sq (𝕜 := ℂ) (lam s₀ v) v
    rw [hinner_zero, map_zero, mul_zero, sub_zero, leftRegRep_norm μ s₀ v] at hsq
    linarith
  -- Spectral cutoff A_op and G_op from C*-algebra continuous functional calculus
  set δ : ℝ := ‖v‖ / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨A_op, G_op, hS_g₀_A, hnorm_g₀, hA_comm_all, hnorm_err_op⟩ :=
    cfc_spectral_cutoff S_op hS_sa hS_nn hδ_pos
  have hA_comm : ∀ t : S₁, Commute A_op (lam t) := fun t => hA_comm_all (lam t) (hS_comm t)
  let H₀ : Submodule ℂ (Lp ℂ 2 μ) := (LinearMap.range A_op.toLinearMap).topologicalClosure
  have hH₀_closed : IsClosed (H₀ : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace H₀ := hH₀_closed.completeSpace_coe
  have hH₀_inv : ∀ (t : S₁) (y : Lp ℂ 2 μ), y ∈ H₀ → lam t y ∈ H₀ := by
    intro t y hy
    have hrange : (lam t : Lp ℂ 2 μ → Lp ℂ 2 μ) ''
        (LinearMap.range A_op.toLinearMap : Set (Lp ℂ 2 μ)) ⊆
        (LinearMap.range A_op.toLinearMap : Set (Lp ℂ 2 μ)) := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨lam t x, ?_⟩
      change A_op (lam t x) = lam t (A_op x)
      exact congr_arg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => L x) (hA_comm t).eq
    have hcl := image_closure_subset_closure_image (s := (LinearMap.range A_op.toLinearMap : Set _))
      (lam t).continuous
    exact closure_mono hrange (hcl ⟨y, hy, rfl⟩)
  let ρ₁L (t : S₁) : H₀ →L[ℂ] H₀ :=
    LinearMap.mkContinuous
      { toFun := fun y => ⟨lam t y.1, hH₀_inv t y.1 y.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      1 (fun y => by
        rw [one_mul]
        exact le_of_eq (leftRegRep_norm μ t y.1))
  let ρ₁ : S₁ →* (H₀ →L[ℂ] H₀) :=
    { toFun := ρ₁L
      map_one' := by ext1 y; apply Subtype.ext; change lam 1 y.1 = y.1; simp
      map_mul' := fun s t => by
        ext1 y; apply Subtype.ext; change lam (s * t) y.1 = lam s (lam t y.1); rw [map_mul]; rfl }
  have hρ₁_bound : ∀ t : S₁,
      ‖ρ₁ t - 1‖ ≤ (2 / δ) * (μ (symmDiff ((fun x => t * x) '' V) V)).toReal := by
    intro t
    set C : ℝ := (2 / δ) * (μ (symmDiff ((fun x => t * x) '' V) V)).toReal
    have hC_nn : 0 ≤ C := mul_nonneg (by positivity) ENNReal.toReal_nonneg
    refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun y => ?_
    change ‖(lam t - 1) y.1‖ ≤ C * ‖y.1‖
    let ClosedSet : Set (Lp ℂ 2 μ) := {z : Lp ℂ 2 μ | ‖(lam t - 1) z‖ ≤ C * ‖z‖}
    have hClosed : IsClosed ClosedSet :=
      isClosed_le ((lam t - 1).continuous.norm) (continuous_const.mul continuous_norm)
    have hSub : (LinearMap.range A_op.toLinearMap : Set (Lp ℂ 2 μ)) ⊆ ClosedSet := by
      rintro _ ⟨x, rfl⟩
      change ‖(lam t - 1) (A_op x)‖ ≤ C * ‖A_op x‖
      have hfac : (lam t - 1) (A_op x) =
          (((lam t - 1) * T) * (T * G_op)) (A_op x) := by
        have h1 : (lam t - 1) * A_op = ((lam t - 1) * T) * (T * G_op) * A_op := by
          calc (lam t - 1) * A_op
              = (lam t - 1) * (S_op * G_op * A_op) := by rw [hS_g₀_A]
            _ = ((lam t - 1) * T) * (T * G_op) * A_op := by
                dsimp only [S_op]; noncomm_ring
        exact congr_arg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => L x) h1
      rw [hfac]
      calc ‖(((lam t - 1) * T) * (T * G_op)) (A_op x)‖
          ≤ ‖((lam t - 1) * T) * (T * G_op)‖ * ‖A_op x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖(lam t - 1) * T‖ * ‖T * G_op‖) * ‖A_op x‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖(lam t - 1) * T‖ * (‖T‖ * ‖G_op‖)) * ‖A_op x‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ((μ (symmDiff ((fun x => t * x) '' V) V)).toReal * (1 * (2 / δ))) * ‖A_op x‖ := by
            gcongr
            · exact hlamT_norm t
        _ = C * ‖A_op x‖ := by dsimp only [C]; ring
    exact closure_minimal hSub hClosed y.2
  refine ⟨H₀, inferInstance, inferInstance, inferInstance, ρ₁, ?_, ?_, ?_⟩
  · intro t x y
    exact leftRegRep_unitary μ t x.1 y.1
  · intro ε hε
    obtain ⟨U, hU_mem, hU⟩ := hμ_symmDiff_tendsto (ε * δ / 2) (by positivity)
    refine ⟨U, hU_mem, fun t ht g => ?_⟩
    have hb := hρ₁_bound (conjS g t)
    rw [hμ_symmDiff_conj g t] at hb
    have hlt := hU t ht
    have hcalc : (2 / δ) * (μ (symmDiff ((fun x => t * x) '' V) V)).toReal < ε := by
      calc (2 / δ) * (μ (symmDiff ((fun x => t * x) '' V) V)).toReal
          < (2 / δ) * (ε * δ / 2) := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε := by field_simp
    exact lt_of_le_of_lt hb hcalc
  · intro hEq
    have hAv_mem : A_op v ∈ H₀ := subset_closure ⟨v, rfl⟩
    have hAv_fix : lam s₀ (A_op v) = A_op v := by
      have h := congr_arg (fun L : H₀ →L[ℂ] H₀ => (L ⟨A_op v, hAv_mem⟩).1) hEq
      simpa [ρ₁, ρ₁L] using h
    have hnorm_err : ‖v - A_op v‖ ≤ δ := by
      have hdiff_v : v - A_op v = ((1 - A_op) * S_op) u := by
        simp [v, sub_mul, one_mul]
      rw [hdiff_v]
      calc ‖((1 - A_op) * S_op) u‖
          ≤ ‖(1 - A_op) * S_op‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ δ * 1 := by rw [hu_norm]; gcongr
        _ = δ := mul_one δ
    have hmove_le : ‖lam s₀ v - v‖ ≤ ‖v‖ / 2 := by
      have hsplit : lam s₀ v - v = lam s₀ (v - A_op v) - (v - A_op v) := by
        rw [map_sub, hAv_fix]; abel
      rw [hsplit]
      calc ‖lam s₀ (v - A_op v) - (v - A_op v)‖
          ≤ ‖lam s₀ (v - A_op v)‖ + ‖v - A_op v‖ := norm_sub_le _ _
        _ = 2 * ‖v - A_op v‖ := by rw [leftRegRep_norm μ s₀ (v - A_op v)]; ring
        _ ≤ 2 * δ := by linarith
        _ = ‖v‖ / 2 := by dsimp only [δ]; ring
    have hsq_le : ‖lam s₀ v - v‖ ^ 2 ≤ (‖v‖ / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmove_le 2
    have hhalf_sq : (‖v‖ / 2) ^ 2 = ‖v‖ ^ 2 / 4 := by ring
    have hpos_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    linarith

/-- Main B2 lemma: on a LCH SIN group `S` with an open normal subgroup `S₁` that is σ-compact and
second-countable, any `s₀ ∈ S₁ \ {1}` is separated from `1` by a unitary representation of `S₁`
that is equicontinuous under `S`-conjugation. -/
lemma normCont_sep_on_secondCountable_sin
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [LocallyCompactSpace S]
    (hsin : IsSINGroup S)
    {S₁ : Subgroup S} [S₁.Normal] (hS₁_open : IsOpen (S₁ : Set S))
    [SigmaCompactSpace S₁] [SecondCountableTopology S₁]
    {s₀ : S₁} (hs₀ : s₀ ≠ 1) :
    ∃ (H₀ : Type u) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
      (_ : CompleteSpace H₀) (ρ₁ : S₁ →* (H₀ →L[ℂ] H₀)),
      (∀ (t : S₁) (x y : H₀), inner ℂ (ρ₁ t x) (ρ₁ t y) = inner ℂ x y) ∧
      (∀ ε > 0, ∃ U ∈ nhds (1 : S₁), ∀ t ∈ U, ∀ g : S,
        ‖ρ₁ ⟨g * t.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› t.1 t.2 g⟩ - 1‖ < ε) ∧
      ρ₁ s₀ ≠ 1 := by
  classical
  have hs₀_ne : s₀.1 ≠ (1 : S) := fun h => hs₀ (Subtype.ext h)
  have hU₀_mem : ((S₁ : Set S) ∩ {s₀.1}ᶜ) ∈ nhds (1 : S) :=
    Filter.inter_mem (hS₁_open.mem_nhds S₁.one_mem)
      (isOpen_compl_singleton.mem_nhds (Ne.symm hs₀_ne))
  have hdiv : (fun p : S × S => p.1 * p.2⁻¹) ⁻¹' ((S₁ : Set S) ∩ {s₀.1}ᶜ) ∈
      nhds ((1 : S), (1 : S)) :=
    (continuous_fst.mul (continuous_inv.comp continuous_snd)).continuousAt.preimage_mem_nhds
      (by simpa using hU₀_mem)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hdiv
  obtain ⟨N₀a, hN₀a, N₀b, hN₀b, hN₀_sub⟩ := hdiv
  obtain ⟨W_S, hW_S_comp, hW_S_mem, hW_S_sub, _, _⟩ :=
    exists_compact_symm_conjInv_nhds hsin
      (Filter.inter_mem (Filter.inter_mem hN₀a hN₀b) (hS₁_open.mem_nhds S₁.one_mem))
  have hW_S_S₁ : W_S ⊆ (S₁ : Set S) := fun x hx => (hW_S_sub hx).2
  have hW_S_sep : ∀ x ∈ W_S, ∀ y ∈ W_S, x * y⁻¹ ≠ s₀.1 := fun x hx y hy =>
    (hN₀_sub (Set.mk_mem_prod (hW_S_sub hx).1.1 (hW_S_sub hy).1.2)).2
  have hmul3 : (fun p : (S × S) × S => p.1.1 * p.1.2 * p.2) ⁻¹' W_S ∈
      nhds (((1 : S), (1 : S)), (1 : S)) :=
    (((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)).mul
      continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hW_S_mem)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul3
  obtain ⟨N₁₂, hN₁₂, N₃, hN₃, hN₁₂₃⟩ := hmul3
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hN₁₂
  obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂_sub⟩ := hN₁₂
  obtain ⟨V_S, hV_S_comp, hV_S_mem, hV_S_sub, hV_S_symm, hV_S_conj⟩ :=
    exists_compact_symm_conjInv_nhds hsin (Filter.inter_mem (Filter.inter_mem hN₁ hN₂) hN₃)
  have hV_S_mul3 : ∀ a ∈ V_S, ∀ b ∈ V_S, ∀ c ∈ V_S, a * b * c ∈ W_S := fun a ha b hb c hc =>
    hN₁₂₃ (Set.mk_mem_prod (hN₁₂_sub (Set.mk_mem_prod (hV_S_sub ha).1.1 (hV_S_sub hb).1.2))
      (hV_S_sub hc).2)
  have h1_VS : (1 : S) ∈ V_S := mem_of_mem_nhds hV_S_mem
  have hV_S_S₁ : V_S ⊆ (S₁ : Set S) := fun x hx =>
    hW_S_S₁ (by simpa using hV_S_mul3 x hx 1 h1_VS 1 h1_VS)
  let V : Set S₁ := {x : S₁ | x.1 ∈ V_S}
  let W_c : Set S₁ := {x : S₁ | x.1 ∈ W_S}
  have hV_comp : IsCompact V := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hV_S_comp using 1
    ext x; simp only [Set.mem_image, V]
    exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hV_S_S₁ hx⟩, hx, rfl⟩⟩
  have hV_mem : V ∈ nhds (1 : S₁) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hV_S_mem)
  have hV_symm : ∀ x ∈ V, x⁻¹ ∈ V := fun x hx => hV_S_symm x.1 hx
  have hV_conj : ∀ g : S, ∀ x ∈ V, conjS g x ∈ V := fun g x hx => hV_S_conj g x.1 hx
  have hV_mul3 : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a * b * c ∈ W_c := fun a ha b hb c hc =>
    hV_S_mul3 a.1 ha b.1 hb c.1 hc
  have hW_sep : ∀ x ∈ W_c, ∀ y ∈ W_c, x * y⁻¹ ≠ s₀ := fun x hx y hy hEq =>
    hW_S_sep x.1 hx y.1 hy (congr_arg Subtype.val hEq)
  have : LocallyCompactSpace S₁ := hS₁_open.locallyCompactSpace
  let _ : MeasurableSpace S₁ := borel S₁
  have : BorelSpace S₁ := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts S₁ :=
    ⟨⟨V, hV_comp⟩, ⟨1, mem_interior_iff_mem_nhds.mpr hV_mem⟩⟩
  obtain ⟨T, hT_norm, hT_sa, hT_comm, hlamT_norm, hμ_symmDiff_conj, hμ_symmDiff_tendsto,
    hT_supp, hT_int⟩ := central_conv_data V hV_comp hV_mem hV_symm hV_conj
  exact spectral_cutoff_sep hV_comp hV_mul3 hW_sep K₀ rfl T hT_norm hT_sa hT_comm
    hlamT_norm hμ_symmDiff_conj hμ_symmDiff_tendsto hT_supp hT_int


end HaarPart

end PartB

namespace PartC

open Filter Topology

/-! ### Explicit non-SIN locally compact Hausdorff group with separating norm-continuous reps -/

abbrev P3 : Type := Equiv.Perm (Fin 3)

/-- The non-normal 2-element subgroup `{1, swap 0 1}` of `S₃`. -/
def K3 : Subgroup P3 where
  carrier := {σ : P3 | σ 2 = 2}
  mul_mem' {a b} ha hb := by
    change a (b 2) = 2
    have hb' : b 2 = 2 := hb
    have ha' : a 2 = 2 := ha
    rw [hb', ha']
  one_mem' := rfl
  inv_mem' {a} ha := by
    change a⁻¹ 2 = 2
    have ha' : a 2 = 2 := ha
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exact ha'.symm

lemma K3_comm (a b : P3) (ha : a ∈ K3) (hb : b ∈ K3) : a * b = b * a := by
  have ha' : a 2 = 2 := ha
  have hb' : b 2 = 2 := hb
  clear ha hb
  revert a b ha' hb'
  decide

/-- The restricted direct product `∏'_{n : ℕ} (S₃, K₃)`. -/
def GexSub : Subgroup (ℕ → P3) where
  carrier := {f : ℕ → P3 | ∀ᶠ n in cofinite, f n ∈ K3}
  mul_mem' {f g} hf hg := by
    change ∀ᶠ n in cofinite, f n * g n ∈ K3
    have hf' : ∀ᶠ n in cofinite, f n ∈ K3 := hf
    have hg' : ∀ᶠ n in cofinite, g n ∈ K3 := hg
    exact (hf'.and hg').mono fun _ h => K3.mul_mem h.1 h.2
  one_mem' := by
    change ∀ᶠ n in cofinite, (1 : P3) ∈ K3
    exact Eventually.of_forall fun _ => K3.one_mem
  inv_mem' {f} hf := by
    change ∀ᶠ n in cofinite, (f n)⁻¹ ∈ K3
    have hf' : ∀ᶠ n in cofinite, f n ∈ K3 := hf
    exact hf'.mono fun _ h => K3.inv_mem h

abbrev Gex : Type := GexSub

instance : TopologicalSpace K3 := ⊥
instance : DiscreteTopology K3 := ⟨rfl⟩

/-- Embedding `ℕ → K₃` as the compact open subgroup of `Gex`. -/
def embedK : (ℕ → K3) →* Gex where
  toFun k := ⟨fun n => (k n).1, show ∀ᶠ n in cofinite, (k n).1 ∈ K3 from
    Eventually.of_forall fun n => (k n).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma embedK_injective : Function.Injective embedK := by
  intro k₁ k₂ h
  funext n
  exact Subtype.ext (congr_fun (congr_arg Subtype.val h) n)

/-- Topology on `Gex` making `embedK : (ℕ → K₃) → Gex` an open subgroup embedding. -/
instance instTopGex : TopologicalSpace Gex where
  IsOpen U := ∀ g : Gex, IsOpen {k : ℕ → K3 | g * embedK k ∈ U}
  isOpen_univ _ := isOpen_univ
  isOpen_inter U V hU hV g := (hU g).inter (hV g)
  isOpen_sUnion S hS g := by
    have : {k : ℕ → K3 | g * embedK k ∈ ⋃₀ S} =
        ⋃ U ∈ S, {k : ℕ → K3 | g * embedK k ∈ U} := by
      ext k; simp
    rw [this]
    exact isOpen_biUnion fun U hU => hS U hU g

lemma isOpen_embedK_image {W : Set (ℕ → K3)} (hW : IsOpen W) :
    IsOpen (embedK '' W) := by
  intro g
  by_cases hg : ∀ n, g.1 n ∈ K3
  · let k₀ : ℕ → K3 := fun n => ⟨g.1 n, hg n⟩
    have hgk₀ : g = embedK k₀ := Subtype.ext (funext fun _ => rfl)
    have heq : {k : ℕ → K3 | g * embedK k ∈ embedK '' W} = (fun k => k₀ * k) ⁻¹' W := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hgk₀, ← map_mul, Set.mem_image]
      exact ⟨fun ⟨w, hw, h⟩ => embedK_injective h ▸ hw, fun h => ⟨k₀ * k, h, rfl⟩⟩
    rw [heq]
    exact hW.preimage (continuous_const.mul continuous_id)
  · have heq : {k : ℕ → K3 | g * embedK k ∈ embedK '' W} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, _, hw⟩
      apply hg
      intro n
      have h1 : (w n).1 = g.1 n * (k n).1 := congr_fun (congr_arg Subtype.val hw) n
      have h2 : g.1 n = (w n).1 * (k n).1⁻¹ := eq_mul_inv_of_mul_eq h1.symm
      rw [h2]
      exact K3.mul_mem (w n).2 (K3.inv_mem (k n).2)
    rw [heq]
    exact isOpen_empty

lemma isOpen_mul_left_image (g₀ : Gex) {U : Set Gex} (hU : IsOpen U) :
    IsOpen ((fun x => g₀ * x) '' U) := by
  intro g
  have heq : {k : ℕ → K3 | g * embedK k ∈ (fun x => g₀ * x) '' U} =
      {k : ℕ → K3 | (g₀⁻¹ * g) * embedK k ∈ U} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hgx⟩
      have : x = g₀⁻¹ * g * embedK k := by
        calc x = g₀⁻¹ * (g₀ * x) := by group
          _ = g₀⁻¹ * (g * embedK k) := by rw [hgx]
          _ = g₀⁻¹ * g * embedK k := by group
      rwa [← this]
    · intro h
      exact ⟨g₀⁻¹ * g * embedK k, h, by group⟩
  rw [heq]
  exact hU (g₀⁻¹ * g)

lemma continuous_embedK : Continuous embedK := by
  rw [continuous_def]
  intro U hU
  have h1 : IsOpen {k : ℕ → K3 | (1 : Gex) * embedK k ∈ U} := hU 1
  change IsOpen {k : ℕ → K3 | embedK k ∈ U}
  simpa only [one_mul] using h1

lemma exists_comm_nbhd (g : Gex) :
    ∃ F : Finset ℕ, ∀ k : ℕ → K3, (∀ n ∈ F, k n = 1) →
      g * embedK k * g⁻¹ = embedK k := by
  have hg2 : ∀ᶠ n in cofinite, g.1 n ∈ K3 := g.2
  have hfin : {n : ℕ | g.1 n ∉ K3}.Finite := Filter.eventually_cofinite.mp hg2
  refine ⟨hfin.toFinset, fun k hk => Subtype.ext (funext fun n => ?_)⟩
  by_cases hn : n ∈ hfin.toFinset
  · have hkn : (k n).1 = 1 := congr_arg Subtype.val (hk n hn)
    change g.1 n * (k n).1 * (g.1 n)⁻¹ = (k n).1
    rw [hkn, mul_one, mul_inv_cancel]
  · have hgn : g.1 n ∈ K3 := by
      by_contra hnot
      exact hn (hfin.mem_toFinset.mpr hnot)
    change g.1 n * (k n).1 * (g.1 n)⁻¹ = (k n).1
    rw [K3_comm _ _ hgn (k n).2, mul_inv_cancel_right]

lemma isOpen_finset_zero (F : Finset ℕ) :
    IsOpen {k : ℕ → K3 | ∀ n ∈ F, k n = 1} := by
  have heq : {k : ℕ → K3 | ∀ n ∈ F, k n = 1} =
      ⋂ n ∈ F, (fun k : ℕ → K3 => k n) ⁻¹' ({1} : Set K3) := by
    ext k; simp
  rw [heq]
  exact isOpen_biInter_finset fun n _ => (isOpen_discrete _).preimage (continuous_apply n)

instance instContinuousMulGex : ContinuousMul Gex := by
  constructor
  rw [continuous_iff_continuousAt]
  rintro ⟨g₁, g₂⟩
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨U₀, hU₀_sub, hU₀_open, hmem₀⟩ := mem_nhds_iff.mp hU
  have hW_open : IsOpen {k : ℕ → K3 | (g₁ * g₂) * embedK k ∈ U₀} := hU₀_open (g₁ * g₂)
  have h1W : (1 : ℕ → K3) ∈ {k : ℕ → K3 | (g₁ * g₂) * embedK k ∈ U₀} := by simpa using hmem₀
  have hmul_W : (fun p : (ℕ → K3) × (ℕ → K3) => p.1 * p.2) ⁻¹'
      {k : ℕ → K3 | (g₁ * g₂) * embedK k ∈ U₀} ∈ nhds ((1 : ℕ → K3), (1 : ℕ → K3)) :=
    continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hW_open.mem_nhds h1W)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul_W
  obtain ⟨A₁, hA₁, A₂, hA₂, hA12⟩ := hmul_W
  obtain ⟨F, hF⟩ := exists_comm_nbhd g₂⁻¹
  let O₁ : Set (ℕ → K3) := interior A₁ ∩ {k : ℕ → K3 | ∀ n ∈ F, k n = 1}
  let O₂ : Set (ℕ → K3) := interior A₂
  have hO₁_open : IsOpen O₁ := isOpen_interior.inter (isOpen_finset_zero F)
  have h1O₁ : (1 : ℕ → K3) ∈ O₁ := ⟨mem_interior_iff_mem_nhds.mpr hA₁, fun _ _ => rfl⟩
  have h1O₂ : (1 : ℕ → K3) ∈ O₂ := mem_interior_iff_mem_nhds.mpr hA₂
  let N₁ : Set Gex := (fun x => g₁ * x) '' (embedK '' O₁)
  let N₂ : Set Gex := (fun x => g₂ * x) '' (embedK '' O₂)
  have hN₁ : N₁ ∈ nhds g₁ :=
    (isOpen_mul_left_image g₁ (isOpen_embedK_image hO₁_open)).mem_nhds
      ⟨1, ⟨1, h1O₁, map_one embedK⟩, mul_one g₁⟩
  have hN₂ : N₂ ∈ nhds g₂ :=
    (isOpen_mul_left_image g₂ (isOpen_embedK_image isOpen_interior)).mem_nhds
      ⟨1, ⟨1, h1O₂, map_one embedK⟩, mul_one g₂⟩
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset (Filter.prod_mem_prod hN₁ hN₂) ?_
  rintro ⟨x₁, x₂⟩ ⟨⟨_, ⟨k₁, hk₁, rfl⟩, rfl⟩, ⟨_, ⟨k₂, hk₂, rfl⟩, rfl⟩⟩
  apply hU₀_sub
  have hcomm : g₂⁻¹ * embedK k₁ * g₂ = embedK k₁ := by simpa using hF k₁ hk₁.2
  have heq : (g₁ * embedK k₁) * (g₂ * embedK k₂) = (g₁ * g₂) * embedK (k₁ * k₂) := by
    rw [map_mul]
    calc (g₁ * embedK k₁) * (g₂ * embedK k₂)
        = (g₁ * g₂) * ((g₂⁻¹ * embedK k₁ * g₂) * embedK k₂) := by group
      _ = (g₁ * g₂) * (embedK k₁ * embedK k₂) := by rw [hcomm]
  rw [heq]
  exact hA12 (Set.mk_mem_prod (interior_subset hk₁.1) (interior_subset hk₂))

instance instContinuousInvGex : ContinuousInv Gex := by
  constructor
  rw [continuous_iff_continuousAt]
  intro g
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨U₀, hU₀_sub, hU₀_open, hmem₀⟩ := mem_nhds_iff.mp hU
  have hW_open : IsOpen {k : ℕ → K3 | g⁻¹ * embedK k ∈ U₀} := hU₀_open g⁻¹
  have h1W : (1 : ℕ → K3) ∈ {k : ℕ → K3 | g⁻¹ * embedK k ∈ U₀} := by simpa using hmem₀
  obtain ⟨F, hF⟩ := exists_comm_nbhd g
  let O : Set (ℕ → K3) :=
    ((fun k : ℕ → K3 => k⁻¹) ⁻¹' {k : ℕ → K3 | g⁻¹ * embedK k ∈ U₀}) ∩
    {k : ℕ → K3 | ∀ n ∈ F, k n = 1}
  have hO_open : IsOpen O := (hW_open.preimage continuous_inv).inter (isOpen_finset_zero F)
  have h1O : (1 : ℕ → K3) ∈ O := ⟨by simpa using h1W, fun _ _ => rfl⟩
  let N : Set Gex := (fun x => g * x) '' (embedK '' O)
  have hN : N ∈ nhds g :=
    (isOpen_mul_left_image g (isOpen_embedK_image hO_open)).mem_nhds
      ⟨1, ⟨1, h1O, map_one embedK⟩, mul_one g⟩
  refine Filter.mem_of_superset hN ?_
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  apply hU₀_sub
  have hcomm : g * embedK k⁻¹ * g⁻¹ = embedK k⁻¹ :=
    hF k⁻¹ (fun n hn => by simp [hk.2 n hn])
  have heq : (g * embedK k)⁻¹ = g⁻¹ * embedK k⁻¹ := by
    rw [mul_inv_rev, ← map_inv]
    have : embedK k⁻¹ * g⁻¹ = g⁻¹ * (g * embedK k⁻¹ * g⁻¹) := by group
    rw [this, hcomm]
  rw [heq]
  exact hk.1

instance instIsTopologicalGroupGex : IsTopologicalGroup Gex := {}

instance instT2SpaceGex : T2Space Gex := by
  constructor
  intro g₁ g₂ hne
  by_cases hcos : ∀ n, (g₁⁻¹ * g₂).1 n ∈ K3
  · let k₀ : ℕ → K3 := fun n => ⟨(g₁⁻¹ * g₂).1 n, hcos n⟩
    have hg₂ : g₂ = g₁ * embedK k₀ := Subtype.ext (funext fun n => by
      change g₂.1 n = g₁.1 n * ((g₁.1 n)⁻¹ * g₂.1 n); group)
    have hk₀_ne : (1 : ℕ → K3) ≠ k₀ := fun h => hne (by rw [hg₂, ← h, map_one, mul_one])
    obtain ⟨W₁, W₂, hW₁, hW₂, h1W₁, hk₀W₂, hdisj⟩ := t2_separation hk₀_ne
    refine ⟨(fun x => g₁ * x) '' (embedK '' W₁), (fun x => g₁ * x) '' (embedK '' W₂),
      isOpen_mul_left_image g₁ (isOpen_embedK_image hW₁),
      isOpen_mul_left_image g₁ (isOpen_embedK_image hW₂),
      ⟨1, ⟨1, h1W₁, map_one embedK⟩, mul_one g₁⟩,
      ⟨embedK k₀, ⟨k₀, hk₀W₂, rfl⟩, hg₂.symm⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, ⟨_, ⟨b, hb, rfl⟩, hEq⟩⟩
    have hab : a = b := embedK_injective (mul_left_cancel hEq.symm)
    exact Set.disjoint_iff.mp hdisj ⟨ha, hab ▸ hb⟩
  · refine ⟨(fun x => g₁ * x) '' (embedK '' Set.univ), (fun x => g₂ * x) '' (embedK '' Set.univ),
      isOpen_mul_left_image g₁ (isOpen_embedK_image isOpen_univ),
      isOpen_mul_left_image g₂ (isOpen_embedK_image isOpen_univ),
      ⟨1, ⟨1, trivial, map_one embedK⟩, mul_one g₁⟩,
      ⟨1, ⟨1, trivial, map_one embedK⟩, mul_one g₂⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, ⟨a, _, rfl⟩, rfl⟩, ⟨_, ⟨b, _, rfl⟩, hEq⟩⟩
    apply hcos
    intro n
    have h1 : g₁⁻¹ * g₂ = embedK (a * b⁻¹) := by
      rw [map_mul, map_inv]
      have : g₂ * embedK b = g₁ * embedK a := hEq
      calc g₁⁻¹ * g₂ = g₁⁻¹ * (g₂ * embedK b) * (embedK b)⁻¹ := by group
        _ = g₁⁻¹ * (g₁ * embedK a) * (embedK b)⁻¹ := by rw [this]
        _ = embedK a * (embedK b)⁻¹ := by group
    rw [h1]
    exact (a n * (b n)⁻¹).2

instance instLocallyCompactSpaceGex : LocallyCompactSpace Gex := by
  refine ⟨fun g U hU => ?_⟩
  obtain ⟨U₀, hU₀_sub, hU₀_open, hgU₀⟩ := mem_nhds_iff.mp hU
  have hpre_open : IsOpen {k : ℕ → K3 | g * embedK k ∈ U₀} := hU₀_open g
  have h1pre : (1 : ℕ → K3) ∈ {k : ℕ → K3 | g * embedK k ∈ U₀} := by simpa using hgU₀
  obtain ⟨C, hC_comp, hC_int, hC_sub⟩ := exists_compact_subset hpre_open h1pre
  obtain ⟨W, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hC_int)
  refine ⟨(fun x => g * x) '' (embedK '' C), ?_, ?_, ?_⟩
  · refine Filter.mem_of_superset
      ((isOpen_mul_left_image g (isOpen_embedK_image hW_open)).mem_nhds
        ⟨1, ⟨1, h1W, map_one embedK⟩, mul_one g⟩) ?_
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨embedK k, ⟨k, hW_sub hk, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact hU₀_sub (hC_sub hk)
  · exact (hC_comp.image continuous_embedK).image (continuous_const.mul continuous_id)

/-- Coordinate permutation unitary representation of `Gex` on `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def permRep (m : ℕ) :
    Gex →* (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun g :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 (fun i => v.ofLp ((g.1 m)⁻¹ i))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v i
    change v.ofLp ((1 : P3)⁻¹ i) = v.ofLp i
    rw [inv_one]
    rfl
  map_mul' g₁ g₂ := by
    ext v i
    change v.ofLp (((g₁.1 m * g₂.1 m)⁻¹) i) = v.ofLp ((g₂.1 m)⁻¹ ((g₁.1 m)⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

lemma permRep_apply (m : ℕ) (g : Gex) (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (permRep m g v).ofLp i = v.ofLp ((g.1 m)⁻¹ i) := rfl

lemma isNormContUnitaryRep_permRep (m : ℕ) :
    IsNormContUnitaryRep Gex (EuclideanSpace ℂ (Fin 3)) (permRep m) := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro g
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    let O : Set (ℕ → K3) := {k : ℕ → K3 | ∀ n ∈ ({m} : Finset ℕ), k n = 1}
    have hN : (fun x => g * x) '' (embedK '' O) ∈ nhds g :=
      (isOpen_mul_left_image g (isOpen_embedK_image (isOpen_finset_zero {m}))).mem_nhds
        ⟨1, ⟨1, fun _ _ => rfl, map_one embedK⟩, mul_one g⟩
    refine Filter.mem_of_superset hN ?_
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    ext v i
    have hkm : (k m).1 = 1 := congr_arg Subtype.val (hk m (Finset.mem_singleton_self m))
    change v.ofLp ((g.1 m)⁻¹ i) = v.ofLp ((g.1 m * (k m).1)⁻¹ i)
    rw [hkm, mul_one]
  · intro g x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, permRep_apply]
    exact Equiv.sum_comp (g.1 m)⁻¹ (fun j => y.ofLp j * star (x.ofLp j))

lemma gex_separates : NormContUnitaryRepsSeparatePoints Gex := by
  intro g₁ g₂ hne
  have hex : ∃ m : ℕ, g₁.1 m ≠ g₂.1 m := by
    by_contra hall; push Not at hall; exact hne (Subtype.ext (funext hall))
  obtain ⟨m, hm⟩ := hex
  refine ⟨EuclideanSpace ℂ (Fin 3), inferInstance, inferInstance, inferInstance,
    permRep m, isNormContUnitaryRep_permRep m, ?_⟩
  intro hEq
  apply hm
  have hinv_eq : (g₁.1 m)⁻¹ = (g₂.1 m)⁻¹ := by
    ext j
    let v : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 (fun t => if t = (g₁.1 m)⁻¹ j then (1 : ℂ) else 0)
    have hv : (permRep m g₁ v).ofLp j = (permRep m g₂ v).ofLp j :=
      congr_fun (congr_arg WithLp.ofLp (congr_arg (fun T => T v) hEq)) j
    rw [permRep_apply, permRep_apply] at hv
    change (if (g₁.1 m)⁻¹ j = (g₁.1 m)⁻¹ j then (1 : ℂ) else 0) =
      (if (g₂.1 m)⁻¹ j = (g₁.1 m)⁻¹ j then (1 : ℂ) else 0) at hv
    rw [if_pos rfl] at hv
    by_contra hne'
    have hne'' : (g₂.1 m)⁻¹ j ≠ (g₁.1 m)⁻¹ j := fun h => hne' (congr_arg Fin.val h.symm)
    rw [if_neg hne''] at hv
    exact one_ne_zero hv
  exact inv_injective hinv_eq

lemma gex_not_sin : ¬ IsSINGroup Gex := by
  intro hsin
  have hK_nhds : (embedK '' (Set.univ : Set (ℕ → K3))) ∈ nhds (1 : Gex) :=
    (isOpen_embedK_image isOpen_univ).mem_nhds ⟨1, trivial, map_one embedK⟩
  obtain ⟨V, hV_nhds, hV_sub, hV_conj⟩ := hsin _ hK_nhds
  have hpre : embedK ⁻¹' V ∈ nhds (1 : ℕ → K3) :=
    continuous_embedK.continuousAt.preimage_mem_nhds (by simpa [map_one] using hV_nhds)
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨F, t, ht, hF_sub⟩ := hpre
  set m : ℕ := F.sup id + 1
  have hm_not : m ∉ F := fun hm => by
    have hle : m ≤ F.sup id := Finset.le_sup (f := id) hm
    omega
  have hswap01 : Equiv.swap (0 : Fin 3) 1 ∈ K3 := by
    change Equiv.swap (0 : Fin 3) 1 2 = 2
    decide
  let k₀ : ℕ → K3 := fun n => if n = m then ⟨Equiv.swap 0 1, hswap01⟩ else 1
  have hk₀_mem : embedK k₀ ∈ V := by
    apply hF_sub
    intro n hn
    have hnm : n ≠ m := fun h => hm_not (h ▸ hn)
    change k₀ n ∈ t n
    simp only [k₀, if_neg hnm]
    exact mem_of_mem_nhds (ht n)
  let g : Gex := ⟨fun n => if n = m then Equiv.swap 1 2 else 1, by
    change ∀ᶠ n in cofinite, (if n = m then Equiv.swap (1 : Fin 3) 2 else 1) ∈ K3
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton m).subset fun n hn => ?_
    by_contra hnm
    have hnm' : n ≠ m := fun h => hnm (Set.mem_singleton_iff.mpr h)
    exact hn (by simp [hnm', K3.one_mem])⟩
  have hconj_in : g * embedK k₀ * g⁻¹ ∈ V := hV_conj g (embedK k₀) hk₀_mem
  obtain ⟨w, _, hw⟩ := hV_sub hconj_in
  have hm_eq : (w m).1 = (g * embedK k₀ * g⁻¹).1 m :=
    congr_fun (congr_arg Subtype.val hw) m
  have hwK : (w m).1 ∈ K3 := (w m).2
  rw [hm_eq] at hwK
  have hcalc : (g * embedK k₀ * g⁻¹).1 m =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ := by
    change g.1 m * (k₀ m).1 * (g.1 m)⁻¹ = _
    simp [g, k₀]
  rw [hcalc] at hwK
  have h2 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ : P3) 2) = 2 := hwK
  have hne : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ : P3) 2) ≠ 2 := by
    decide
  exact hne h2


end PartC

/-! ### Final assembly: combining Parts A, B, and C -/

section Assembly

open Filter Topology

lemma t2Space_quotient_of_isClosed
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    T2Space (G ⧸ N) := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  have hxy : x⁻¹ * y ∉ N := fun h => hab ((QuotientGroup.eq).mpr h)
  have hmem : (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' (N : Set G)ᶜ ∈ nhds (x, y) :=
    ((continuous_inv.comp continuous_fst).mul continuous_snd).continuousAt.preimage_mem_nhds
      (hN.isOpen_compl.mem_nhds hxy)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := hmem
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hU₀
  obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.mp hV₀
  refine ⟨(QuotientGroup.mk : G → G ⧸ N) '' U, (QuotientGroup.mk : G → G ⧸ N) '' V,
    QuotientGroup.isOpenMap_coe _ hU_open, QuotientGroup.isOpenMap_coe _ hV_open,
    ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u, huU, rfl⟩ ⟨v, hvV, huv⟩
  exact hUV (Set.mk_mem_prod (hU_sub huU) (hV_sub hvV)) ((QuotientGroup.eq).mp huv.symm)

lemma locallyCompactSpace_quotient
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (N : Subgroup G) [N.Normal] :
    LocallyCompactSpace (G ⧸ N) := by
  refine ⟨fun a U hU => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  have hpre : (QuotientGroup.mk : G → G ⧸ N) ⁻¹' U ∈ nhds x :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hU
  obtain ⟨K, hK_mem, hK_sub, hK_comp⟩ := LocallyCompactSpace.local_compact_nhds x _ hpre
  have hopen : IsOpen ((QuotientGroup.mk : G → G ⧸ N) '' interior K) :=
    QuotientGroup.isOpenMap_coe _ isOpen_interior
  refine ⟨(QuotientGroup.mk : G → G ⧸ N) '' K,
    Filter.mem_of_superset (hopen.mem_nhds ⟨x, mem_interior_iff_mem_nhds.mpr hK_mem, rfl⟩)
      (Set.image_mono interior_subset),
    ?_, hK_comp.image QuotientGroup.continuous_mk⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hK_sub hy

/-- Direction 1: if norm-continuous unitary representations separate points of a LCH group `G`,
then `G` is residually SIN. -/
lemma normContUnitaryRepsSeparatePoints_imp_isResiduallySIN
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    (hsep : NormContUnitaryRepsSeparatePoints G) :
    IsResiduallySIN G := by
  intro g hg
  obtain ⟨H, _, _, _, π, ⟨hcont, hunit⟩, hne⟩ := hsep g 1 hg
  let N : Subgroup G := π.ker
  have hN_norm : N.Normal := inferInstance
  have hN_closed : IsClosed (N : Set G) := isClosed_singleton.preimage hcont
  have hgN : g ∉ N := fun h => hne (h.trans (map_one π).symm)
  let ρ : (G ⧸ N) →* (H →L[ℂ] H) := QuotientGroup.lift N π (fun _ hx => hx)
  have hq : Topology.IsQuotientMap (QuotientGroup.mk : G → G ⧸ N) :=
    QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  have hρ_cont : Continuous ρ := hq.continuous_iff.mpr hcont
  have hρ_unit : ∀ (q : G ⧸ N) (x y : H), inner ℂ (ρ q x) (ρ q y) = inner ℂ x y := by
    intro q x y
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    exact hunit s x y
  have hρ_inj : Function.Injective ρ := by
    intro a b hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.eq]
    change π (x⁻¹ * y) = 1
    have hxy : π x = π y := hab
    rw [map_mul, ← hxy, ← map_mul, inv_mul_cancel, map_one]
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed N hN_closed
  have : LocallyCompactSpace (G ⧸ N) := locallyCompactSpace_quotient N
  exact ⟨N, hN_norm, hN_closed, hgN,
    PartA.faithful_normCont_unitary_implies_sin ρ hρ_cont hρ_unit hρ_inj⟩

/-- Every non-identity element of a LCH SIN group is separated from `1` by a norm-continuous
unitary representation. -/
lemma sin_implies_normCont_sep_one
    {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [LocallyCompactSpace S]
    (hsin : IsSINGroup S) {s₀ : S} (hs₀ : s₀ ≠ 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : S →* (H →L[ℂ] H)),
      IsNormContUnitaryRep S H ρ ∧ ρ s₀ ≠ 1 := by
  obtain ⟨V₀, hV₀_comp, hV₀_mem, hV₀_sub, hV₀_symm, hV₀_conj⟩ :=
    PartB.exists_compact_symm_conjInv_nhds hsin
      (isOpen_compl_singleton.mem_nhds (Ne.symm hs₀))
  have hs₀_not : s₀ ∉ V₀ := fun h => hV₀_sub h rfl
  let S₁ : Subgroup S := Subgroup.closure V₀
  have hS₁_norm : S₁.Normal := by
    refine ⟨fun x hx g => ?_⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact Subgroup.subset_closure (hV₀_conj g y hy)
    | one => simp
    | mul a b _ _ iha ihb =>
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact S₁.mul_mem iha ihb
    | inv a _ iha =>
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact S₁.inv_mem iha
  have hS₁_open : IsOpen (S₁ : Set S) :=
    S₁.isOpen_of_mem_nhds (Filter.mem_of_superset hV₀_mem Subgroup.subset_closure)
  by_cases hs₀_in : s₀ ∈ S₁
  · obtain ⟨K, hK_norm, hK_closed, hs₀_K, hS'_sin, S₁', hS₁'_norm, hS₁'_open, hs₀'_mem,
        hsigma, hsecond⟩ :=
      PartB.kakutani_kodaira_sin hsin V₀ hV₀_comp hV₀_mem hV₀_symm hV₀_conj hs₀_not hs₀_in
    have : T2Space (S ⧸ K) := t2Space_quotient_of_isClosed K hK_closed
    have : LocallyCompactSpace (S ⧸ K) := locallyCompactSpace_quotient K
    let s₀' : S₁' := ⟨(QuotientGroup.mk s₀ : S ⧸ K), hs₀'_mem⟩
    have hs₀'_ne : s₀' ≠ 1 := fun h =>
      hs₀_K ((QuotientGroup.eq_one_iff s₀).mp (congr_arg Subtype.val h))
    obtain ⟨H₀, _, _, _, ρ₁, hunit₁, hequi, hne₁⟩ :=
      PartB.normCont_sep_on_secondCountable_sin hS'_sin hS₁'_open hs₀'_ne
    obtain ⟨H, _, _, _, ρ', ⟨hcont', hunit'⟩, hne'⟩ :=
      PartB.induce_from_open_normal S₁' hS₁'_open ρ₁ hunit₁ hequi hne₁
    let ρ : S →* (H →L[ℂ] H) := ρ'.comp (QuotientGroup.mk' K)
    exact ⟨H, inferInstance, inferInstance, inferInstance, ρ,
      ⟨hcont'.comp QuotientGroup.continuous_mk, fun s x y => hunit' (QuotientGroup.mk s) x y⟩,
      hne'⟩
  · exact PartB.normCont_sep_of_open_normal_not_mem S₁ hS₁_open hs₀_in

/-- Direction 2: every locally compact Hausdorff residually SIN group has point-separating
norm-continuous unitary representations. -/
lemma isResiduallySIN_imp_normContUnitaryRepsSeparatePoints
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    (hres : IsResiduallySIN G) :
    NormContUnitaryRepsSeparatePoints G := by
  intro g h hgh
  have hd_ne : g * h⁻¹ ≠ 1 := fun hd => hgh (mul_inv_eq_one.mp hd)
  obtain ⟨N, hN_norm, hN_closed, hdN, hsin⟩ := hres (g * h⁻¹) hd_ne
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed N hN_closed
  have : LocallyCompactSpace (G ⧸ N) := locallyCompactSpace_quotient N
  have hqd_ne : (QuotientGroup.mk (g * h⁻¹) : G ⧸ N) ≠ 1 := fun hq =>
    hdN ((QuotientGroup.eq_one_iff _).mp hq)
  obtain ⟨H, _, _, _, ρ', ⟨hcont', hunit'⟩, hne'⟩ :=
    sin_implies_normCont_sep_one hsin hqd_ne
  let π : G →* (H →L[ℂ] H) := ρ'.comp (QuotientGroup.mk' N)
  refine ⟨H, inferInstance, inferInstance, inferInstance, π,
    ⟨hcont'.comp QuotientGroup.continuous_mk, fun s x y => hunit' (QuotientGroup.mk s) x y⟩, ?_⟩
  intro hEq
  apply hne'
  change π (g * h⁻¹) = 1
  rw [map_mul, hEq, ← map_mul, mul_inv_cancel, map_one]

end Assembly

end OMA.S_mo_139101.Proof

theorem OMA.solution : type_of% @OMA.S_mo_139101.main :=
  ⟨fun _ _ _ _ _ _ =>
      ⟨OMA.S_mo_139101.Proof.normContUnitaryRepsSeparatePoints_imp_isResiduallySIN,
        OMA.S_mo_139101.Proof.isResiduallySIN_imp_normContUnitaryRepsSeparatePoints⟩,
    ⟨OMA.S_mo_139101.Proof.PartC.Gex, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, OMA.S_mo_139101.Proof.PartC.gex_separates,
      OMA.S_mo_139101.Proof.PartC.gex_not_sin⟩⟩
