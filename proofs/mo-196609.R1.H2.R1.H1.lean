import OMAReductions.R_mo_196609_R1_H2_R1
import Mathlib

namespace OMAResearch.MO196609Hermite

open scoped BigOperators

/-- The successive falling-binomial factor in the Hermite remainder is at most 4/27. -/
theorem derivative_ratio_le (n : ℕ) :
    27 * (2*n+3) * (4*n+3) * (4*n+5) ≤ 32 * (3*n+3) * (3*n+4) * (3*n+5) := by
  have h :
      32 * (3*n+3) * (3*n+4) * (3*n+5) =
      27 * (2*n+3) * (4*n+3) * (4*n+5) + (432*n^2+1110*n+705) := by ring
  rw [h]
  exact Nat.le_add_right _ _

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open Polynomial

private noncomputable def nodeFactor (n : ℕ) (a : ℝ) : ℝ[X] :=
  (X - C a) ^ (n + 1)

/-- Assemble the three local Taylor polynomials with the other two vanishing factors. -/
noncomputable def assemble (n : ℕ) (a b c : ℝ) (T₁ T₂ T₃ : ℝ[X]) : ℝ[X] :=
  nodeFactor n b * nodeFactor n c * T₁ +
  nodeFactor n a * nodeFactor n c * T₂ +
  nodeFactor n a * nodeFactor n b * T₃

private theorem factor_degree (n : ℕ) (a : ℝ) : (nodeFactor n a).natDegree = n + 1 := by
  unfold nodeFactor
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]

private theorem factor_monic (n : ℕ) (a : ℝ) : (nodeFactor n a).Monic :=
  (monic_X_sub_C a).pow _

private theorem block_degree_and_coeff {n : ℕ} {a b : ℝ} {T : ℝ[X]} (hT : T.natDegree ≤ n) :
    (nodeFactor n a * nodeFactor n b * T).natDegree ≤ 3 * n + 2 ∧
    (nodeFactor n a * nodeFactor n b * T).coeff (3 * n + 2) = T.coeff n := by
  let F := nodeFactor n a * nodeFactor n b
  have hMon : F.Monic := (factor_monic n a).mul (factor_monic n b)
  have hD : F.natDegree = 2 * n + 2 := by
    dsimp [F]
    rw [natDegree_mul (factor_monic n a).ne_zero (factor_monic n b).ne_zero,
      factor_degree, factor_degree]
    omega
  have hC : F.coeff (2 * n + 2) = 1 := by
    rw [← hD]
    exact hMon
  change (F * T).natDegree ≤ 3 * n + 2 ∧ (F * T).coeff (3 * n + 2) = T.coeff n
  constructor
  · exact natDegree_mul_le.trans (by omega)
  · rw [show 3 * n + 2 = (2 * n + 2) + n by omega, coeff_mul_add_eq_of_natDegree_le hD.le hT,
      hC, one_mul]

/-- The combined polynomial has the expected top coefficient even when that coefficient vanishes. -/
theorem assemble_degree_and_coeff {n : ℕ} {a b c : ℝ} {T₁ T₂ T₃ : ℝ[X]}
    (h₁ : T₁.natDegree ≤ n) (h₂ : T₂.natDegree ≤ n) (h₃ : T₃.natDegree ≤ n) :
    (assemble n a b c T₁ T₂ T₃).natDegree ≤ 3 * n + 2 ∧
      (assemble n a b c T₁ T₂ T₃).coeff (3 * n + 2) = T₁.coeff n + T₂.coeff n + T₃.coeff n := by
  have hA := block_degree_and_coeff (a := b) (b := c) h₁
  have hB := block_degree_and_coeff (a := a) (b := c) h₂
  have hC := block_degree_and_coeff (a := a) (b := b) h₃
  unfold assemble
  exact ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hA.1 hB.1) hC.1,
    by rw [coeff_add, coeff_add, hA.2, hB.2, hC.2]⟩

/-- The nonlocal terms vanish to order n+1 at the first node. -/
theorem assemble_first_remainder (n : ℕ) (a b c : ℝ) (T₁ T₂ T₃ : ℝ[X]) :
    (X - C a) ^ (n + 1) ∣ assemble n a b c T₁ T₂ T₃ - nodeFactor n b * nodeFactor n c * T₁ := by
  refine ⟨nodeFactor n c * T₂ + nodeFactor n b * T₃, ?_⟩
  change _ = nodeFactor n a * _
  unfold assemble
  ring

/-- The nonlocal terms vanish to order n+1 at the middle node. -/
theorem assemble_second_remainder (n : ℕ) (a b c : ℝ) (T₁ T₂ T₃ : ℝ[X]) :
    (X - C b) ^ (n + 1) ∣ assemble n a b c T₁ T₂ T₃ - nodeFactor n a * nodeFactor n c * T₂ := by
  refine ⟨nodeFactor n c * T₁ + nodeFactor n a * T₃, ?_⟩
  change _ = nodeFactor n b * _
  unfold assemble
  ring

/-- The nonlocal terms vanish to order n+1 at the third node. -/
theorem assemble_third_remainder (n : ℕ) (a b c : ℝ) (T₁ T₂ T₃ : ℝ[X]) :
    (X - C c) ^ (n + 1) ∣ assemble n a b c T₁ T₂ T₃ - nodeFactor n a * nodeFactor n b * T₃ := by
  refine ⟨nodeFactor n b * T₁ + nodeFactor n a * T₂, ?_⟩
  change _ = nodeFactor n c * _
  unfold assemble
  ring

private theorem iteratedDeriv_eval (m : ℕ) (p : ℝ[X]) :
    iteratedDeriv m p.eval = (derivative^[m] p).eval := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- At the degree bound, the analytic iterated derivative is factorial times the top coefficient. -/
theorem iteratedDeriv_from_degree {m : ℕ} {p : ℝ[X]} (h : p.natDegree ≤ m) (x : ℝ) :
    iteratedDeriv m p.eval x = (m.factorial : ℝ) * p.coeff m := by
  rw [iteratedDeriv_eval]
  have hPoly : derivative^[m] p = C ((m.factorial : ℝ) * p.coeff m) := by
    ext i
    rw [coeff_iterate_derivative]
    cases i with
    | zero => simp [nsmul_eq_mul, Nat.descFactorial_self]
    | succ i =>
      rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i + 1 + m by omega)]
      simp
  simp only [hPoly, eval_C]

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open scoped BigOperators

private noncomputable def halfRise (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, ((i : ℝ) + 1 / 2)

private theorem halfRise_succ (m : ℕ) :
    halfRise (m + 1) = halfRise m * ((m : ℝ) + 1 / 2) := by
  simp only [halfRise, Finset.prod_range_succ]

private theorem halfRise_pos (m : ℕ) : 0 < halfRise m := by
  unfold halfRise
  exact Finset.prod_pos (fun _ _ => by positivity)

private noncomputable def derivativeFactor (n : ℕ) : ℝ :=
  halfRise (n + 1) * halfRise (2 * n + 1) / ((3 * n + 2 : ℕ).factorial : ℝ)

private theorem derivativeFactor_pos (n : ℕ) : 0 < derivativeFactor n := by
  exact div_pos (mul_pos (halfRise_pos _) (halfRise_pos _))
    (by exact_mod_cast Nat.factorial_pos (3 * n + 2))

private theorem derivativeFactor_succ (n : ℕ) :
    derivativeFactor (n + 1) =
      derivativeFactor n *
        (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 5 / 2)) /
        ((3 * (n : ℝ) + 3) * (3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 5)) := by
  unfold derivativeFactor
  rw [show 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 by omega,
    show 3 * (n + 1) + 2 = (((3 * n + 2) + 1) + 1) + 1 by omega,
    halfRise_succ (n + 1), halfRise_succ ((2 * n + 1) + 1), halfRise_succ (2 * n + 1),
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hn : 0 ≤ (n : ℝ) := by positivity
  field_simp
  ring

/-- Absolute falling-binomial factor in the three-node Hermite remainder. -/
theorem derivativeFactor_bound (n : ℕ) :
    derivativeFactor n ≤ (1 / 8 : ℝ) * (4 / 27 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [derivativeFactor, halfRise, Finset.prod_range_succ]
  | succ n ih =>
    let D := (3 * (n : ℝ) + 3) * (3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 5)
    let N := ((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 5 / 2)
    have hD : 0 < D := by dsimp [D]; positivity
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hRatio : N / D ≤ 4 / 27 := (div_le_iff₀ hD).2 (by
      have h := derivative_ratio_le n
      have h' : (27 : ℝ) * (2*(n : ℝ)+3) * (4*(n : ℝ)+3) * (4*(n : ℝ)+5) ≤ 32 *
          (3*(n : ℝ)+3) * (3*(n : ℝ)+4) * (3*(n : ℝ)+5) := by exact_mod_cast h
      dsimp [N, D]
      nlinarith only [h'])
    rw [derivativeFactor_succ, mul_div_assoc]
    change derivativeFactor n * (N / D) ≤ _
    calc
      _ ≤ derivativeFactor n * (4 / 27) :=
        mul_le_mul_of_nonneg_left hRatio (derivativeFactor_pos _).le
      _ ≤ ((1 / 8 : ℝ) * (4 / 27 : ℝ) ^ n) * (4 / 27) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- The local formula for the derivative of a shifted real power on its positive domain. -/
private theorem deriv_shift_pow {A t e : ℝ} (ht : 0 < A + t) :
    deriv (fun x : ℝ => (A + x) ^ e) t = e * (A + t) ^ (e - 1) := by
  have hInner := (hasDerivAt_id t).const_add A
  have hOuter := Real.hasDerivAt_rpow_const (p := e) (Or.inl ht.ne')
  simpa only [Function.comp_def, id_eq, mul_one] using (hOuter.comp t hInner).deriv

theorem iteratedDeriv_shift_pow {A t e : ℝ} (ht : 0 < A + t) (m : ℕ) :
    iteratedDeriv m (fun x : ℝ => (A + x) ^ e) t =
      (∏ i ∈ Finset.range m, (e - (i : ℝ))) * (A + t) ^ (e - (m : ℝ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    let c := ∏ i ∈ Finset.range m, (e - (i : ℝ))
    have hEq : iteratedDeriv m (fun x : ℝ => (A + x) ^ e) =ᶠ[nhds t]
        fun x => c * (A + x) ^ (e - (m : ℝ)) := by
      have hLocal : ∀ᶠ x in nhds t, 0 < A + x :=
        (continuousAt_const.add continuousAt_id).eventually (eventually_gt_nhds ht)
      filter_upwards [hLocal] with x hx
      exact ih hx
    rw [iteratedDeriv_succ, hEq.deriv_eq]
    have hInner := (hasDerivAt_id t).const_add A
    have hOuter := Real.hasDerivAt_rpow_const (p := e - (m : ℝ)) (Or.inl ht.ne')
    have hD := ((hOuter.comp t hInner).const_mul c).deriv
    simp only [Function.comp_def, mul_one] at hD
    rw [hD, Finset.prod_range_succ, Nat.cast_succ]
    change c * ((e - (m : ℝ)) * (A + t) ^ (e - (m : ℝ) - 1)) =
      (c * (e - (m : ℝ))) * (A + t) ^ (e - ((m : ℝ) + 1))
    rw [show e - (m : ℝ) - 1 = e - ((m : ℝ) + 1) by ring, mul_assoc]

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open scoped BigOperators
open Set

noncomputable def normalizedTaylor (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n f x / (n.factorial : ℝ)

/-- The product rule after dividing the derivatives by their factorials. -/
theorem normalizedTaylor_mul {f g : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    normalizedTaylor (f * g) n x =
      ∑ i ∈ Finset.range (n + 1), normalizedTaylor f i x * normalizedTaylor g (n - i) x := by
  unfold normalizedTaylor
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hNat := Nat.choose_mul_factorial_mul_factorial hi'
  have hReal : ((n.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hNat
  rw [← hReal]
  have hChoose : 0 < ((n.choose i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  have hOne : 0 < (i.factorial : ℝ) := by positivity
  have hTwo : 0 < ((n - i).factorial : ℝ) := by positivity
  field_simp

/-- A nonnegative derivative Taylor coefficient at zero is bounded by evaluating
the whole function at one half, provided the required derivatives stay nonnegative. -/
theorem normalizedTaylor_le_half {f : ℝ → ℝ} {n : ℕ}
    (hSmooth : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ContDiffAt ℝ (n + 1 : ℕ) f x)
    (hNonneg : ∀ k ≤ n + 1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ iteratedDeriv k f x) :
    0 ≤ normalizedTaylor f n 0 ∧ normalizedTaylor f n 0 ≤ (2 : ℝ) ^ n * f (1 / 2) := by
  have hOne : (0 : ℝ) < 1 / 2 := by norm_num
  have hZero : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, hOne.le⟩
  constructor
  · exact div_nonneg (hNonneg n (by omega) 0 hZero) (by positivity)
  have hI : uIcc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) := uIcc_of_le hOne.le
  have hSmoothOn : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc (0 : ℝ) (1 / 2)) := by
    rw [hI]
    exact fun x hx => (hSmooth x hx).contDiffWithinAt
  obtain ⟨z, hz, hZ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hOne.ne hSmoothOn
  have hz' : z ∈ Icc (0 : ℝ) (1 / 2) := by
    rw [uIoo_of_lt hOne] at hz
    exact Ioo_subset_Icc_self hz
  have hRemainder : taylorWithinEval f n (uIcc 0 (1 / 2)) 0 (1 / 2) ≤ f (1 / 2) := by
    apply sub_nonneg.mp
    rw [hZ]
    exact div_nonneg (mul_nonneg (hNonneg _ (by omega) z hz') (by positivity)) (by positivity)
  have hExpand : taylorWithinEval f n (uIcc 0 (1 / 2)) 0 (1 / 2) =
      ∑ k ∈ Finset.range (n + 1), normalizedTaylor f k 0 * (1 / 2 : ℝ) ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hDiff : ContDiffAt ℝ (k : ℕ) f 0 := (hSmooth 0 hZero).of_le (by exact_mod_cast (show k ≤ n + 1 by omega))
    have hIt : iteratedDerivWithin k f (uIcc 0 (1 / 2)) 0 = iteratedDeriv k f 0 := by
      rw [hI]
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hOne) hDiff hZero
    rw [hIt]
    simp only [sub_zero, smul_eq_mul, normalizedTaylor, div_eq_mul_inv]
    ring
  have hSelf : normalizedTaylor f n 0 * (1 / 2 : ℝ) ^ n ≤
      ∑ k ∈ Finset.range (n + 1), normalizedTaylor f k 0 * (1 / 2 : ℝ) ^ k := by
    refine Finset.single_le_sum (f := fun k => normalizedTaylor f k 0 * (1 / 2 : ℝ) ^ k)
      ?_ (Finset.self_mem_range_succ n)
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact mul_nonneg (div_nonneg (hNonneg k (by omega) 0 hZero) (by positivity)) (by positivity)
  rw [hExpand] at hRemainder
  have hMultiply := mul_le_mul_of_nonneg_right (hSelf.trans hRemainder) (by positivity : (0 : ℝ) ≤ 2 ^ n)
  calc
    _ = (normalizedTaylor f n 0 * (1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := hMultiply.trans_eq (mul_comm _ _)

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

/-- The one analytic input to the integer H1 bridge. It is the odd-order Hermite
linear-form exclusion with the explicit coefficient and remainder estimates. -/
def OddOrderWindow : Prop :=
  ∀ r x y u : ℤ, 11 ≤ r → 0 < x → 0 ≤ y → 0 ≤ u →
    y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 →
    u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5 →
    ∀ n : ℕ, Odd n →
      10 * r * (25 * r ^ 2) ^ n ≤ x →
      5 ^ n * x ≤ 4 ^ n * r ^ (4 * n + 3) → False

private def overlapsAt (r : ℤ) (n : ℕ) : Prop :=
  (6250 : ℤ) * 125 ^ n ≤ 4 ^ n * r ^ (2 * (n - 1))

private theorem overlap_mono {r : ℤ} (hr : 11 ≤ r) {n m : ℕ} (hn : 1 ≤ n)
    (h : overlapsAt r n) (hm : n ≤ m) : overlapsAt r m := by
  have hr₀ : 0 < r := by omega
  have hA := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 11) hr₀.le).2 hr
  have hB : 125 ≤ 4 * r ^ 2 := by nlinarith only [hA]
  refine Nat.le_induction h (fun k hnₖ hk => ?_) m hm
  unfold overlapsAt at hk ⊢
  have hK : 2 * (k + 1 - 1) = 2 * (k - 1) + 2 := by omega
  calc
    _ = 125 * (6250 * 125 ^ k) := by rw [pow_succ]; ring
    _ ≤ 125 * (4 ^ k * r ^ (2 * (k - 1))) := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ ≤ (4 * r ^ 2) * (4 ^ k * r ^ (2 * (k - 1))) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by rw [hK, pow_add, pow_succ]; ring

private theorem adjacent_windows {r : ℤ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    (h : overlapsAt r n) :
    (5 : ℤ) ^ n * (10 * r * (25 * r ^ 2) ^ (n + 2)) ≤ 4 ^ n * r ^ (4 * n + 3) := by
  unfold overlapsAt at h
  have hExp : 2 * (n - 1) + (2 * n + 5) = 4 * n + 3 := by omega
  calc
    _ = (6250 * 125 ^ n) * r ^ (2 * n + 5) := by
      rw [pow_add (25 * r ^ 2) n 2, mul_pow (25 : ℤ) (r ^ 2) n, ← pow_mul r 2 n,
        show 125 = (5 : ℤ) * 25 by norm_num, mul_pow (5 : ℤ) 25 n, pow_add r (2 * n) 5]
      ring
    _ ≤ (4 ^ n * r ^ (2 * (n - 1))) * r ^ (2 * n + 5) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, hExp]

private theorem some_upper_window {r x : ℤ} (hr : 11 ≤ r) (hx : 0 < x) (start : ℕ) :
    ∃ j : ℕ, (5 : ℤ) ^ (start + 2 * j) * x ≤ 4 ^ (start + 2 * j) * r ^ (4 * (start + 2 * j) + 3) := by
  refine ⟨x.toNat, ?_⟩
  let n := start + 2 * x.toNat
  change (5 : ℤ) ^ n * x ≤ 4 ^ n * r ^ (4 * n + 3)
  have hr₀ : 0 < r := by omega
  have hR4 := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) (show 2 ≤ r by omega) 4
  have h10 : (10 : ℤ) ≤ 4 * r ^ 4 := by norm_num at hR4; linarith only [hR4]
  have hOne : 1 ≤ r ^ 3 := one_le_pow₀ (by omega)
  have hxN : x ≤ (2 : ℤ) ^ n := by
    have hNat : x.toNat ≤ 2 ^ n := (show x.toNat ≤ n by dsimp [n]; omega).trans n.lt_two_pow_self.le
    rw [← Int.toNat_of_nonneg hx.le]
    exact_mod_cast hNat
  calc
    _ ≤ (5 : ℤ) ^ n * 2 ^ n := mul_le_mul_of_nonneg_left hxN (by positivity)
    _ = (10 : ℤ) ^ n := by rw [← mul_pow]; norm_num
    _ ≤ (4 * r ^ 4) ^ n := pow_le_pow_left₀ (by norm_num) h10 n
    _ ≤ (4 * r ^ 4) ^ n * r ^ 3 := le_mul_of_one_le_right (by positivity) hOne
    _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]

private theorem cap_from_odd_windows (hW : OddOrderWindow) {r x y u : ℤ}
    (hr : 11 ≤ r) (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hY : y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3)
    (hU : u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5)
    {start : ℕ} (hOdd : Odd start) (hOver : overlapsAt r start) :
    x < 10 * r * (25 * r ^ 2) ^ start := by
  by_contra! hCap
  have hStart : 1 ≤ start := by obtain ⟨k, hk⟩ := hOdd; omega
  let P (j : ℕ) := (5 : ℤ) ^ (start + 2 * j) * x ≤ 4 ^ (start + 2 * j) * r ^ (4 * (start + 2 * j) + 3)
  have hE : ∃ j, P j := some_upper_window hr hx start
  let j := Nat.find hE
  have hUp : P j := Nat.find_spec hE
  have hOdd' : Odd (start + 2 * j) := by
    obtain ⟨a, ha⟩ := hOdd
    exact ⟨a + j, by omega⟩
  apply hW r x y u hr hx hy hu hY hU _ hOdd' _ hUp
  by_cases hZero : j = 0
  · simpa only [hZero, Nat.mul_zero, Nat.add_zero] using hCap
  let k := j - 1
  have hk : k < j := by dsimp [k]; omega
  have hPrev : ¬ P k := fun H => (not_lt_of_ge (Nat.find_min' hE H)) hk
  have hGeom : overlapsAt r (start + 2 * k) :=
    overlap_mono hr hStart hOver (by omega)
  have hAdj := adjacent_windows (by omega : 0 < r) (by omega : 1 ≤ start + 2 * k) hGeom
  have hNK : start + 2 * k + 2 = start + 2 * j := by dsimp [k]; omega
  rw [hNK] at hAdj
  have hp : 4 ^ (start + 2 * k) * r ^ (4 * (start + 2 * k) + 3) < (5 : ℤ) ^ (start + 2 * k) * x :=
    lt_of_not_ge hPrev
  exact ((mul_lt_mul_iff_right₀ (by positivity : 0 < (5 : ℤ) ^ (start + 2 * k))).mp (hAdj.trans_lt hp)).le

private def midOrder (r : ℤ) : ℕ :=
  if 118 ≤ r then 3 else if 26 ≤ r then 5 else if 16 ≤ r then 7 else if 12 ≤ r then 9 else 11

private def midRatio (r : ℤ) : ℕ × ℕ :=
  if r < 13 then (7, 6) else if r < 17 then (6, 5) else if r < 27 then (5, 4)
  else if r < 84 then (4, 3) else (7, 5)

private def middleCheck (r : ℤ) : Prop :=
  let n := midOrder r
  let d := (midRatio r).1
  let e := (midRatio r).2
  let cap := r * (10 * r * (25 * r ^ 2) ^ n)
  Odd n ∧ overlapsAt r n ∧ e < d ∧
    (17 * r ^ 4) ^ e < (44 * r ^ 2) ^ d * 40 ^ e ∧
    cap ^ (d - e) ≤ (174 * r ^ 4) ^ d

private theorem middle_check_kernel :
    ∀ i : Fin 108, middleCheck (11 + (i.val : ℤ)) := by
  unfold middleCheck overlapsAt
  decide +kernel

private theorem middle_check_all {r : ℤ} (hr : 11 ≤ r) (hu : r < 119) : middleCheck r := by
  let i : Fin 108 := ⟨(r - 11).toNat, by omega⟩
  have hi : 11 + (i.val : ℤ) = r := by dsimp [i]; omega
  rw [← hi]
  exact middle_check_kernel i

private theorem ratio_implication {r x : ℤ} (hr : 11 ≤ r) (hx : 1 ≤ x)
    {n d e m l : ℕ} (he : e < d) (hl : l < m)
    (hCap : x < 10 * r * (25 * r ^ 2) ^ n)
    (hStrict : (17 * r ^ 4) ^ e < (44 * r ^ 2) ^ d * 40 ^ e)
    (hEndpoint : (r * (10 * r * (25 * r ^ 2) ^ n)) ^ (d - e) ≤ (174 * r ^ 4) ^ d)
    (hApprox : (44 * r ^ 2) ^ m * 40 ^ l ≤ (17 * r ^ 4) ^ l) :
    (r * x) ^ (m - l) < (174 * r ^ 4) ^ m := by
  let R : ℝ := r
  let X : ℝ := 44 * R ^ 2
  let T : ℝ := (17 * R ^ 4) / 40
  have hR : 11 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hR₀ : 0 < R := by linarith
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hR₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11) hR 4
  have hT : 1 ≤ T := by norm_num at hR₄; dsimp [T]; linarith only [hR₄]
  have hS : T ^ e < X ^ d := by
    dsimp [T, X, R]
    rw [div_pow]
    exact (div_lt_iff₀ (by positivity)).2 (by exact_mod_cast hStrict)
  have hA : X ^ m ≤ T ^ l := by
    dsimp [T, X, R]
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).2 (by exact_mod_cast hApprox)
  have hRatio : e * m < l * d := by
    by_contra! H
    have hD : m ≠ 0 := by omega
    have hP₂ : T ^ (e * m) < X ^ (d * m) := by
      rw [pow_mul, pow_mul]
      exact pow_lt_pow_left₀ hS (by positivity) hD
    have hP₁ : X ^ (m * d) ≤ T ^ (l * d) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hA d
    have hP : T ^ (l * d) ≤ T ^ (e * m) := pow_le_pow_right₀ hT H
    rw [Nat.mul_comm d m] at hP₂
    exact (not_lt_of_ge (hP₁.trans hP)) hP₂
  have hExp : (m - l) * d ≤ (d - e) * m := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm m d]
    exact Nat.sub_le_sub_left hRatio.le _
  have hRpos : 0 < r := by omega
  have hQ : 1 ≤ r * x := by
    have H := mul_le_mul_of_nonneg_left hx hRpos.le
    rw [mul_one] at H
    omega
  have hQcap := mul_lt_mul_of_pos_left hCap hRpos
  have hPow : ((r * x) ^ (m - l)) ^ d < ((174 * r ^ 4) ^ m) ^ d := by
    rw [← pow_mul, ← pow_mul]
    calc
      _ ≤ (r * x) ^ ((d - e) * m) := pow_le_pow_right₀ hQ hExp
      _ < (r * (10 * r * (25 * r ^ 2) ^ n)) ^ ((d - e) * m) :=
        pow_lt_pow_left₀ hQcap (by omega) (by exact mul_ne_zero (by omega) (by omega))
      _ = ((r * (10 * r * (25 * r ^ 2) ^ n)) ^ (d - e)) ^ m := by rw [pow_mul]
      _ ≤ ((174 * r ^ 4) ^ d) ^ m := pow_le_pow_left₀ (by positivity) hEndpoint m
      _ = _ := by simp only [← pow_mul, Nat.mul_comm]
  by_contra! H
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) H d)) hPow

/-- The exact registered H1 follows from the odd-order Hermite windows. -/
theorem h1_from_odd_windows (hW : OddOrderWindow) :
    ∀ r x y u : ℤ, 11 ≤ r → 16 * r ^ 11 < x → 0 ≤ y → 0 ≤ u →
    y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 →
    u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5 →
    ∀ m l : ℕ, l < m → (44 * r ^ 2) ^ m * 40 ^ l ≤ (17 * r ^ 4) ^ l →
      (r * x) ^ (m - l) < (174 * r ^ 4) ^ m := by
  intro r x y u hr hx hy hu hY hU m l hm hA
  have hr₀ : 0 < r := by omega
  have hx₀ : 0 < x := lt_trans (by positivity) hx
  by_cases hLarge : 119 ≤ r
  · have hPow := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 119) hLarge 4
    have hOL : overlapsAt r 3 := by
      unfold overlapsAt
      exact (by norm_num : (6250 : ℤ) * 125 ^ 3 ≤ 4 ^ 3 * 119 ^ 4).trans
        (mul_le_mul_of_nonneg_left hPow (by norm_num))
    have hCap := cap_from_odd_windows hW hr hx₀ hy hu hY hU (by decide : Odd (3 : ℕ)) hOL
    have hC : 10 * r * (25 * r ^ 2) ^ 3 ≤ 16 * r ^ 11 := by
      calc
        _ = (10 * 25 ^ 3) * r ^ 7 := by ring
        _ ≤ (16 * 119 ^ 4) * r ^ 7 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (16 * r ^ 4) * r ^ 7 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) (by positivity)
        _ = _ := by ring
    exact (not_lt_of_ge (hC.trans hx.le) hCap).elim
  have H := middle_check_all hr (lt_of_not_ge hLarge)
  change Odd (midOrder r) ∧ overlapsAt r (midOrder r) ∧
    (midRatio r).2 < (midRatio r).1 ∧
    (17 * r ^ 4) ^ (midRatio r).2 < (44 * r ^ 2) ^ (midRatio r).1 * 40 ^ (midRatio r).2 ∧
    (r * (10 * r * (25 * r ^ 2) ^ midOrder r)) ^ ((midRatio r).1 - (midRatio r).2) ≤
      (174 * r ^ 4) ^ (midRatio r).1 at H
  exact ratio_implication hr (by omega) H.2.2.1 hm (cap_from_odd_windows hW hr hx₀ hy hu hY hU H.1 H.2.1)
    H.2.2.2.1 H.2.2.2.2 hA

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

private theorem correction_bounds
    {r x y u α β : ℝ} (hr : 3 ≤ r) (hx : 0 < x)
    (hα : r < α) (hβ : (8 / 9 : ℝ) * r < β) (hy : α * x < y) (hu : u < β * x)
    (hu₀ : 0 ≤ u) (hySq : y ^ 2 - (α * x) ^ 2 = r ^ 2 - 3)
    (huSq : (β * x) ^ 2 - u ^ 2 = r ^ 2 - 5) :
    x * (y - α * x) < r / 2 ∧ x * (β * x - u) < (9 / 8 : ℝ) * r := by
  have hr₀ : 0 < r := by linarith
  have hyDiff : 0 < y - α * x := sub_pos.mpr hy
  have huDiff : 0 < β * x - u := sub_pos.mpr hu
  have hySum : 2 * r * x < y + α * x := by
    linarith [mul_lt_mul_of_pos_right hα hx]
  have huSum : (8 / 9 : ℝ) * r * x < β * x + u := by
    linarith [mul_lt_mul_of_pos_right hβ hx]
  constructor
  · have hmul := mul_lt_mul_of_pos_left hySum hyDiff
    have hsame : 2 * r * (x * (y - α * x)) < 2 * r * (r / 2) := by
      nlinarith [hySq, hmul]
    exact lt_of_mul_lt_mul_left hsame (by positivity)
  · have hmul := mul_lt_mul_of_pos_left huSum huDiff
    have hsame : ((8 / 9 : ℝ) * r) * (x * (β * x - u)) <
        ((8 / 9 : ℝ) * r) * ((9 / 8 : ℝ) * r) := by
      nlinarith [huSq, hmul]
    exact lt_of_mul_lt_mul_left hsame (by positivity)

private theorem pell_error_bounds {r x y u : ℝ} (hr : 3 ≤ r) (hx₀ : 0 < x)
    (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hySq : y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3)
    (huSq : u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5) :
    let α := Real.sqrt (r ^ 2 + 1)
    let β := Real.sqrt (r ^ 2 - 1)
    0 < y - α * x ∧ 0 < β * x - u ∧ x * (y - α * x) ≤ r / 2 ∧
      x * (β * x - u) ≤ (9 / 8 : ℝ) * r := by
  have hr₀ : 0 < r := by linarith
  let A := r ^ 2
  have hAge : 9 ≤ A := by
    change 9 ≤ r ^ 2
    have H := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3) hr₀.le).2 hr
    norm_num at H
    exact H
  have hA₀ : 0 < A := by linarith
  let α := Real.sqrt (A + 1)
  let β := Real.sqrt (A - 1)
  have hα₀ : 0 ≤ α := Real.sqrt_nonneg _
  have hβ₀ : 0 ≤ β := Real.sqrt_nonneg _
  have hαSq : α ^ 2 = A + 1 := Real.sq_sqrt (by linarith)
  have hβSq : β ^ 2 = A - 1 := Real.sq_sqrt (by linarith)
  have hαr : r < α := (sq_lt_sq₀ hr₀.le hα₀).1 (by rw [hαSq]; dsimp [A]; linarith)
  have hβr : (8 / 9 : ℝ) * r < β := (sq_lt_sq₀ (by positivity) hβ₀).1 (by
    rw [hβSq]
    change (8 / 9 * r) ^ 2 < r ^ 2 - 1
    have H : 9 ≤ r ^ 2 := hAge
    nlinarith only [H])
  have hαpos : 0 < α := lt_trans hr₀ hαr
  have hβpos : 0 < β := lt_trans (by positivity) hβr
  have hyGap : y ^ 2 - (α * x) ^ 2 = r ^ 2 - 3 := by rw [mul_pow, hαSq, hySq]; dsimp [A]; ring
  have huGap : (β * x) ^ 2 - u ^ 2 = r ^ 2 - 5 := by rw [mul_pow, hβSq, huSq]; dsimp [A]; ring
  have hyg : α * x < y := (sq_lt_sq₀ (by positivity) hy).1 (by linarith [hyGap, show 9 ≤ r ^ 2 from hAge])
  have hug : u < β * x := (sq_lt_sq₀ hu (by positivity)).1 (by linarith [huGap, show 9 ≤ r ^ 2 from hAge])
  obtain ⟨hyErr, huErr⟩ := correction_bounds hr hx₀ hαr hβr hyg hug hu hyGap huGap
  let ey := y - α * x
  let eu := β * x - u
  have hey : 0 < ey := sub_pos.mpr hyg
  have heu : 0 < eu := sub_pos.mpr hug
  change x * ey < r / 2 at hyErr
  change x * eu < (9 / 8 : ℝ) * r at huErr
  exact ⟨hey, heu, hyErr.le, huErr.le⟩

/-- The coefficient bounds produced by a single odd-degree Hermite interpolation. -/
def HermiteCoefficientDatum : Prop :=
  ∀ (r : ℤ) (n : ℕ), 11 ≤ r → Odd n →
    ∃ P Q C : ℤ, 0 ≤ P ∧ 0 ≤ Q ∧ P ≤ 3 * (25 * r ^ 2) ^ n ∧ Q ≤ 3 * (25 * r ^ 2) ^ n ∧
      let α := Real.sqrt ((r : ℝ) ^ 2 + 1)
      let β := Real.sqrt ((r : ℝ) ^ 2 - 1)
      let gap := (P : ℝ) * α - (Q : ℝ) * β - (C : ℝ) * r
      0 < gap ∧ 3 * (4 ^ n * (r : ℝ) ^ (4 * n + 3)) * gap ≤ 5 ^ n

/-- Combine the ideal Hermite form with the two signed Pell approximation errors. -/
theorem odd_windows_from_coefficients (hD : HermiteCoefficientDatum) : OddOrderWindow := by
  intro r x y u hr hx hy hu hY hU n hn hWinLo hWinHi
  obtain ⟨P, Q, C, hP₀, hQ₀, hP₁, hQ₁, hG₀, hG₁⟩ := hD r n hr hn
  let R : ℝ := r
  let X : ℝ := x
  let Y : ℝ := y
  let U : ℝ := u
  let α := Real.sqrt (R ^ 2 + 1)
  let β := Real.sqrt (R ^ 2 - 1)
  let ey := Y - α * X
  let eu := β * X - U
  let gap := (P : ℝ) * α - (Q : ℝ) * β - (C : ℝ) * R
  have hr' : 11 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hx' : 0 < X := by dsimp [X]; exact_mod_cast hx
  have hR₀ : 0 < R := by linarith
  have hY' : Y ^ 2 = (R ^ 2 + 1) * X ^ 2 + R ^ 2 - 3 := by dsimp [R, X, Y]; exact_mod_cast hY
  have hU' : U ^ 2 = (R ^ 2 - 1) * X ^ 2 - R ^ 2 + 5 := by dsimp [R, X, U]; exact_mod_cast hU
  have hY₀ : 0 ≤ Y := by dsimp [Y]; exact_mod_cast hy
  have hU₀ : 0 ≤ U := by dsimp [U]; exact_mod_cast hu
  obtain ⟨hey, heu, hErrY, hErrU⟩ := pell_error_bounds (by linarith : 3 ≤ R) hx' hY₀ hU₀ hY' hU'
  change 0 < ey at hey
  change 0 < eu at heu
  change X * ey ≤ R / 2 at hErrY
  change X * eu ≤ 9 / 8 * R at hErrU
  change 0 < gap at hG₀
  change 3 * (4 ^ n * R ^ (4 * n + 3)) * gap ≤ 5 ^ n at hG₁
  have hP : 0 ≤ (P : ℝ) := by exact_mod_cast hP₀
  have hQ : 0 ≤ (Q : ℝ) := by exact_mod_cast hQ₀
  let B := (25 * R ^ 2) ^ n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hP' : (P : ℝ) ≤ 3 * B := by dsimp [B, R]; exact_mod_cast hP₁
  have hQ' : (Q : ℝ) ≤ 3 * B := by dsimp [B, R]; exact_mod_cast hQ₁
  have hLo : 10 * R * B ≤ X := by dsimp [B, R, X]; exact_mod_cast hWinLo
  have hHi : (5 : ℝ) ^ n * X ≤ 4 ^ n * R ^ (4 * n + 3) := by dsimp [R, X]; exact_mod_cast hWinHi
  have hGap : X * gap ≤ 1 / 3 := by
    have hPos : (0 : ℝ) < 4 ^ n * R ^ (4 * n + 3) := by positivity
    apply (mul_le_mul_iff_left₀ hPos).1
    have h' := mul_le_mul_of_nonneg_left hG₁ hx'.le
    nlinarith only [hHi, h']
  have hErr : (P : ℝ) * ey + (Q : ℝ) * eu ≤ 1 / 2 := by
    apply (mul_le_mul_iff_right₀ hx').1
    calc
      _ = (P : ℝ) * (X * ey) + (Q : ℝ) * (X * eu) := by ring
      _ ≤ (P : ℝ) * (R / 2) + (Q : ℝ) * (9 / 8 * R) :=
        add_le_add (mul_le_mul_of_nonneg_left hErrY hP) (mul_le_mul_of_nonneg_left hErrU hQ)
      _ ≤ (3 * B) * (R / 2) + (3 * B) * (9 / 8 * R) :=
        add_le_add (mul_le_mul_of_nonneg_right hP' (by positivity)) (mul_le_mul_of_nonneg_right hQ' (by positivity))
      _ ≤ _ := by nlinarith only [hLo, mul_nonneg hB hR₀.le]
  let K : ℤ := P * y - Q * u - C * r * x
  have hK : (K : ℝ) = X * gap + (P : ℝ) * ey + (Q : ℝ) * eu := by
    dsimp [K, X, Y, U, R, ey, eu, gap]
    push_cast
    ring
  have hKPos : 0 < (K : ℝ) := by
    rw [hK]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hx' hG₀) (mul_nonneg hP hey.le))
      (mul_nonneg hQ heu.le)
  have hKInt : 0 < K := by exact_mod_cast hKPos
  have hKOne : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  linarith only [hKOne, hK, hGap, hErr]

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open Set Filter
open scoped BigOperators

private def halfInterval : Set ℝ := Icc 0 (1 / 2)

private def positiveJets (f : ℝ → ℝ) (N : ℕ) : Prop :=
  (∀ x ∈ halfInterval, ContDiffAt ℝ (N : ℕ) f x) ∧
    ∀ k ≤ N, ∀ x ∈ halfInterval, 0 ≤ iteratedDeriv k f x

private theorem positiveJets_mul {f g : ℝ → ℝ} {N : ℕ}
    (hf : positiveJets f N) (hg : positiveJets g N) : positiveJets (f * g) N := by
  constructor
  · exact fun x hx => (hf.1 x hx).mul (hg.1 x hx)
  · intro k hk x hx
    rw [iteratedDeriv_mul ((hf.1 x hx).of_le (by exact_mod_cast hk))
      ((hg.1 x hx).of_le (by exact_mod_cast hk))]
    refine Finset.sum_nonneg fun j hj => ?_
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact mul_nonneg (mul_nonneg (by positivity) (hf.2 j (hj'.trans hk) x hx))
      (hg.2 (k - j) ((Nat.sub_le k j).trans hk) x hx)

private theorem positiveJets_add {f g : ℝ → ℝ} {N : ℕ}
    (hf : positiveJets f N) (hg : positiveJets g N) : positiveJets (f + g) N := by
  constructor
  · exact fun x hx => (hf.1 x hx).add (hg.1 x hx)
  · intro k hk x hx
    rw [iteratedDeriv_add ((hf.1 x hx).of_le (by exact_mod_cast hk))
      ((hg.1 x hx).of_le (by exact_mod_cast hk))]
    exact add_nonneg (hf.2 k hk x hx) (hg.2 k hk x hx)

private theorem positiveJets_const {N : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    positiveJets (fun _ : ℝ => c) N := by
  constructor
  · intro x _
    exact contDiffAt_const (c := c)
  · intro k _ x _
    cases k with
    | zero => simpa using hc
    | succ k => rw [iteratedDeriv_const]; simp

private theorem positiveJets_pow {f : ℝ → ℝ} {N : ℕ} (hf : positiveJets f N) (k : ℕ) :
    positiveJets (f ^ k) N := by
  induction k with
  | zero =>
    rw [pow_zero]
    change positiveJets (fun _ : ℝ => 1) N
    exact positiveJets_const (by norm_num)
  | succ k ih => rw [pow_succ]; exact positiveJets_mul ih hf

private theorem iteratedDeriv_down_pow {A x e : ℝ} (hx : 0 < A - x) (m : ℕ) :
    iteratedDeriv m (fun z : ℝ => (A - z) ^ e) x =
      (∏ i ∈ Finset.range m, ((i : ℝ) - e)) * (A - x) ^ (e - (m : ℝ)) := by
  have h := congrFun (iteratedDeriv_comp_const_sub m (fun t : ℝ => t ^ e) A) x
  have hUp := iteratedDeriv_shift_pow (A := 0) (e := e) (by simpa only [zero_add] using hx) m
  simp only [zero_add] at hUp
  rw [h, smul_eq_mul, hUp]
  have hProd : (∏ i ∈ Finset.range m, (e - (i : ℝ))) =
      (-1 : ℝ) ^ m * ∏ i ∈ Finset.range m, ((i : ℝ) - e) := by
    calc
      _ = ∏ i ∈ Finset.range m, (-1 : ℝ) * ((i : ℝ) - e) := by
        exact Finset.prod_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hProd, ← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num

private theorem positiveJets_down_pow {A e : ℝ} {N : ℕ} (hA : 1 / 2 < A) (he : e ≤ 0) :
    positiveJets (fun x : ℝ => (A - x) ^ e) N := by
  constructor
  · intro x hx
    have hX : 0 < A - x := by linarith [hx.2]
    have hInner : ContDiffAt ℝ (N : ℕ) (fun t : ℝ => A - t) x := by fun_prop
    exact (Real.contDiffAt_rpow_const_of_ne hX.ne').comp x hInner
  · intro k _ x hx
    rw [iteratedDeriv_down_pow (by linarith [hx.2])]
    apply mul_nonneg _ (Real.rpow_nonneg (by linarith [hx.2]) _)
    refine Finset.prod_nonneg fun j _ => ?_
    exact sub_nonneg.mpr (he.trans (Nat.cast_nonneg j))

private theorem positiveJets_up_pow {A e : ℝ} {N : ℕ} (hA : 0 < A) (he : (N : ℝ) ≤ e + 1) :
    positiveJets (fun x : ℝ => (A + x) ^ e) N := by
  constructor
  · intro x hx
    have hX : 0 < A + x := by linarith [hx.1]
    have hInner : ContDiffAt ℝ (N : ℕ) (fun t : ℝ => A + t) x := by fun_prop
    exact (Real.contDiffAt_rpow_const_of_ne hX.ne').comp x hInner
  · intro k hk x hx
    rw [iteratedDeriv_shift_pow (by linarith [hx.1])]
    apply mul_nonneg _ (Real.rpow_nonneg (by linarith [hx.1]) _)
    refine Finset.prod_nonneg fun j hj => ?_
    have hJ : j + 1 ≤ N := (Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans hk
    have hJ' : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hJ
    linarith only [hJ', he]

private noncomputable def betaFunction (A : ℝ) (n : ℕ) : ℝ → ℝ :=
  (fun v : ℝ => (A - 1 + v) ^ ((n : ℝ) + 1 / 2)) *
  (fun v : ℝ => (1 - v) ^ (-((n : ℝ) + 1))) *
  fun v : ℝ => (2 - v) ^ (-((n : ℝ) + 1))

private noncomputable def alphaPositive (A : ℝ) (n : ℕ) : ℝ → ℝ :=
  ((fun _ : ℝ => 1) + (fun _ : ℝ => A) * (fun v : ℝ => (1 - v) ^ (-1 : ℝ))) ^ (n + 1) *
  (fun v : ℝ => (A + 1 - v) ^ (-1 / 2 : ℝ)) *
  fun v : ℝ => (2 - v) ^ (-((n : ℝ) + 1))

private theorem beta_positive_jet {A : ℝ} (hA : 25 ≤ A) (n : ℕ) :
    positiveJets (betaFunction A n) (n + 1) := by
  have hN : (0 : ℝ) ≤ n := by positivity
  exact positiveJets_mul
    (positiveJets_mul (positiveJets_up_pow (by linarith) (by push_cast; linarith))
      (positiveJets_down_pow (by norm_num) (by linarith)))
    (positiveJets_down_pow (by norm_num) (by linarith))

private theorem alpha_positive_jet {A : ℝ} (hA : 25 ≤ A) (n : ℕ) :
    positiveJets (alphaPositive A n) (n + 1) := by
  have hN : (0 : ℝ) ≤ n := by positivity
  exact positiveJets_mul
    (positiveJets_mul
      (positiveJets_pow (positiveJets_add (positiveJets_const (by norm_num))
        (positiveJets_mul (positiveJets_const (by linarith))
          (positiveJets_down_pow (by norm_num) (by norm_num)))) _)
      (positiveJets_down_pow (by linarith) (by norm_num)))
    (positiveJets_down_pow (by norm_num) (by linarith))

/-- The two outer Hermite Taylor terms admit nonnegative coefficients and are controlled
by the direct evaluation at one half. The positive node is represented after reversal. -/
theorem outer_taylor_majorization {A : ℝ} (hA : 25 ≤ A) (n : ℕ) :
    (0 ≤ normalizedTaylor (alphaPositive A n) n 0 ∧
      normalizedTaylor (alphaPositive A n) n 0 ≤ (2 : ℝ) ^ n * alphaPositive A n (1 / 2)) ∧
    (0 ≤ normalizedTaylor (betaFunction A n) n 0 ∧
      normalizedTaylor (betaFunction A n) n 0 ≤ (2 : ℝ) ^ n * betaFunction A n (1 / 2)) := by
  have ha := alpha_positive_jet hA n
  have hb := beta_positive_jet hA n
  exact ⟨normalizedTaylor_le_half ha.1 ha.2, normalizedTaylor_le_half hb.1 hb.2⟩

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open Set Filter
open scoped BigOperators

private noncomputable def alphaFunction (A : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (A + 1 + v) ^ ((n : ℝ) + 1 / 2) / ((1 + v) ^ (n + 1) * (2 + v) ^ (n + 1))

private theorem real_neg_succ_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    a ^ (-((n : ℝ) + 1)) = (a⁻¹) ^ (n + 1) := by
  rw [Real.rpow_neg ha, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast, inv_pow]

private theorem half_power_split {a : ℝ} (ha : 0 < a) (n : ℕ) :
    a ^ ((n : ℝ) + 1 / 2) = a ^ n * Real.sqrt a := by
  rw [Real.rpow_add ha, Real.rpow_natCast, Real.sqrt_eq_rpow]

private theorem half_power_sub {a : ℝ} (ha : 0 < a) (n : ℕ) :
    a ^ (n + 1) * a ^ (-1 / 2 : ℝ) = a ^ n * Real.sqrt a := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ha, ← half_power_split ha]
  congr 1
  push_cast
  ring

private theorem alpha_reversal {A v : ℝ} (hA : 25 ≤ A) (hv : v < 1) (n : ℕ) :
    alphaFunction A n (-v) = alphaPositive A n v := by
  have hD : 0 < A + 1 - v := by linarith
  have hB : 0 < 1 - v := by linarith
  have hC : 0 < 2 - v := by linarith
  have hRatio : 1 + A * (1 - v) ^ (-1 : ℝ) = (A + 1 - v) / (1 - v) := by
    rw [Real.rpow_neg_one]
    field_simp
    ring
  change (A + 1 + -v) ^ ((n : ℝ) + 1 / 2) / ((1 + -v) ^ (n + 1) * (2 + -v) ^ (n + 1)) =
    (1 + A * (1 - v) ^ (-1 : ℝ)) ^ (n + 1) * (A + 1 - v) ^ (-1 / 2 : ℝ) *
      (2 - v) ^ (-((n : ℝ) + 1))
  simp only [← sub_eq_add_neg]
  rw [hRatio, div_pow, real_neg_succ_pow _ hC.le]
  calc
    _ = ((A + 1 - v) ^ n * Real.sqrt (A + 1 - v)) / ((1 - v) ^ (n + 1) * (2 - v) ^ (n + 1)) := by
      rw [half_power_split hD]
    _ = _ := by
      rw [← half_power_sub hD, inv_pow]
      field_simp

private theorem alpha_order_sign {A : ℝ} (hA : 25 ≤ A) {n : ℕ} (hn : Odd n) :
    normalizedTaylor (alphaFunction A n) n 0 = - normalizedTaylor (alphaPositive A n) n 0 := by
  have hE : (fun v : ℝ => alphaFunction A n (-v)) =ᶠ[nhds (0 : ℝ)] alphaPositive A n := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with v hv
    exact alpha_reversal hA hv n
  have hEq := (hE.iteratedDeriv n).eq_of_nhds
  rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, hn.neg_one_pow] at hEq
  unfold normalizedTaylor
  rw [← hEq, neg_one_mul, neg_div, neg_neg]

private theorem alpha_eval_half {A : ℝ} (hA : 25 ≤ A) (n : ℕ) :
    alphaPositive A n (1 / 2) = ((4 / 3 : ℝ) ^ (n + 1)) * (A + 1 / 2) ^ n * Real.sqrt (A + 1 / 2) := by
  have hA' : 0 < A + 1 / 2 := by linarith
  change (1 + A * (1 - 1 / 2 : ℝ) ^ (-1 : ℝ)) ^ (n + 1) * (A + 1 - 1 / 2) ^ (-1 / 2 : ℝ) *
    (2 - 1 / 2 : ℝ) ^ (-((n : ℝ) + 1)) = _
  rw [Real.rpow_neg_one, show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num,
    show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num,
    show 1 + A * 2 = 2 * (A + 1 / 2) by ring,
    show A + 1 - 1 / 2 = A + 1 / 2 by ring,
    real_neg_succ_pow _ (by norm_num), show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num,
    mul_pow]
  calc
    _ = (2 : ℝ) ^ (n + 1) * ((A + 1 / 2) ^ (n + 1) * (A + 1 / 2) ^ (-1 / 2 : ℝ)) *
        (2 / 3 : ℝ) ^ (n + 1) := by ring
    _ = (2 : ℝ) ^ (n + 1) * ((A + 1 / 2) ^ n * Real.sqrt (A + 1 / 2)) * (2 / 3 : ℝ) ^ (n + 1) := by
      rw [half_power_sub hA']
    _ = ((2 : ℝ) ^ (n + 1) * (2 / 3 : ℝ) ^ (n + 1)) * (A + 1 / 2) ^ n * Real.sqrt (A + 1 / 2) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

private theorem beta_eval_half {A : ℝ} (hA : 25 ≤ A) (n : ℕ) :
    betaFunction A n (1 / 2) = ((4 / 3 : ℝ) ^ (n + 1)) * (A - 1 / 2) ^ n * Real.sqrt (A - 1 / 2) := by
  have hA' : 0 < A - 1 / 2 := by linarith
  change (A - 1 + 1 / 2) ^ ((n : ℝ) + 1 / 2) *
      (1 - 1 / 2 : ℝ) ^ (-((n : ℝ) + 1)) * (2 - 1 / 2 : ℝ) ^ (-((n : ℝ) + 1)) = _
  rw [show A - 1 + 1 / 2 = A - 1 / 2 by ring,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num,
    real_neg_succ_pow _ (by norm_num), real_neg_succ_pow _ (by norm_num),
    show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num,
    half_power_split hA']
  calc
    _ = ((2 : ℝ) ^ (n + 1) * (2 / 3 : ℝ) ^ (n + 1)) * (A - 1 / 2) ^ n * Real.sqrt (A - 1 / 2) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

private theorem outer_power_bound {A a b : ℝ} (hA : 25 ≤ A) (ha₀ : 0 < a)
    (hal : a ≤ A + 1 / 2) (_hb₀ : 0 < b) (hRat : Real.sqrt a / Real.sqrt b ≤ 9 / 8) (n : ℕ) :
    (2 : ℝ) ^ (3 * n + 1) * ((2 : ℝ) ^ n * ((4 / 3 : ℝ) ^ (n + 1) * a ^ n * Real.sqrt a)) /
      Real.sqrt b ≤ 3 * (25 * A) ^ n := by
  have hProd : (64 / 3 : ℝ) * a ≤ 25 * A := by linarith only [hA, hal]
  have hPow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (64 / 3 : ℝ) * a) hProd n
  have hScale : (2 : ℝ) ^ (3 * n + 1) * 2 ^ n * (4 / 3 : ℝ) ^ (n + 1) =
      (8 / 3 : ℝ) * (64 / 3 : ℝ) ^ n := by
    calc
      _ = (2 * (4 / 3) : ℝ) * (((2 : ℝ) ^ 3) ^ n * 2 ^ n * (4 / 3 : ℝ) ^ n) := by
        rw [pow_succ, pow_mul, pow_succ]
        ring
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  calc
    _ = ((2 : ℝ) ^ (3 * n + 1) * 2 ^ n * (4 / 3 : ℝ) ^ (n + 1)) * a ^ n *
        (Real.sqrt a / Real.sqrt b) := by ring
    _ = (8 / 3 : ℝ) * ((64 / 3 : ℝ) * a) ^ n * (Real.sqrt a / Real.sqrt b) := by
      rw [hScale, mul_pow]
      ring
    _ ≤ (8 / 3 : ℝ) * ((64 / 3 : ℝ) * a) ^ n * (9 / 8) := mul_le_mul_of_nonneg_left hRat (by positivity)
    _ = 3 * ((64 / 3 : ℝ) * a) ^ n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by norm_num)

/-- The real values of the two outer integer-scaled coefficients have the exact H1 signs and bounds. -/
theorem outer_coefficients_signed {A : ℝ} (hA : 25 ≤ A) {n : ℕ} (hn : Odd n) :
    let P := -(2 : ℝ) ^ (3 * n + 1) * normalizedTaylor (alphaFunction A n) n 0 / Real.sqrt (A + 1)
    let Q := (2 : ℝ) ^ (3 * n + 1) * normalizedTaylor (betaFunction A n) n 0 / Real.sqrt (A - 1)
    0 ≤ P ∧ 0 ≤ Q ∧ P ≤ 3 * (25 * A) ^ n ∧ Q ≤ 3 * (25 * A) ^ n := by
  have hAM : 0 < A - 1 := by linarith
  have hAP : 0 < A + 1 := by linarith
  have hAMh : 0 < A - 1 / 2 := by linarith
  have hAPh : 0 < A + 1 / 2 := by linarith
  have hsa : 0 < Real.sqrt (A + 1) := Real.sqrt_pos.2 hAP
  have hsb : 0 < Real.sqrt (A - 1) := Real.sqrt_pos.2 hAM
  have hBounds := outer_taylor_majorization hA n
  have hS := alpha_order_sign hA hn
  dsimp only
  rw [hS, neg_mul_neg]
  refine ⟨div_nonneg (mul_nonneg (by positivity) hBounds.1.1) hsa.le,
    div_nonneg (mul_nonneg (by positivity) hBounds.2.1) hsb.le, ?_, ?_⟩
  · have hR : Real.sqrt (A + 1 / 2) / Real.sqrt (A + 1) ≤ 9 / 8 := by
      calc
        _ ≤ 1 := (div_le_one hsa).2 (Real.sqrt_le_sqrt (by linarith))
        _ ≤ _ := by norm_num
    have hC := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBounds.1.2
      (by positivity : (0 : ℝ) ≤ 2 ^ (3 * n + 1))) hsa.le
    rw [alpha_eval_half hA] at hC
    exact hC.trans (outer_power_bound hA hAPh le_rfl hAP hR n)
  · have hR : Real.sqrt (A - 1 / 2) / Real.sqrt (A - 1) ≤ 9 / 8 := by
      apply (div_le_iff₀ hsb).2
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
      rw [mul_pow, Real.sq_sqrt hAM.le, Real.sq_sqrt hAMh.le]
      linarith only [hA]
    have hC := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBounds.2.2
      (by positivity : (0 : ℝ) ≤ 2 ^ (3 * n + 1))) hsb.le
    rw [beta_eval_half hA] at hC
    exact hC.trans (outer_power_bound hA hAMh (by linarith) hAM hR n)

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open scoped BigOperators

private theorem halfRise_factorial (n : ℕ) :
    (4 : ℝ) ^ n * (n.factorial : ℝ) * halfRise n = ((2 * n : ℕ).factorial : ℝ) := by
  induction n with
  | zero => norm_num [halfRise]
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ, halfRise_succ,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast at *
    calc
      _ = ((4 : ℝ) ^ n * (n.factorial : ℝ) * halfRise n) *
          ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by ring
      _ = _ := by rw [ih]; ring

private theorem catalan_factorial (n : ℕ) :
    (catalan n : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2 =
      ((2 * n : ℕ).factorial : ℝ) := by
  have hC : ((n : ℝ) + 1) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hF := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom] at hF
  have hF' : (n.centralBinom : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
      ((2 * n : ℕ).factorial : ℝ) := by exact_mod_cast hF
  calc
    _ = (((n : ℝ) + 1) * (catalan n : ℝ)) * (n.factorial : ℝ) * (n.factorial : ℝ) := by ring
    _ = _ := by rw [hC, hF']

private theorem Taylor_sqrt_scaled (n : ℕ) :
    (4 : ℝ) ^ (n + 1) * normalizedTaylor (fun v : ℝ => (1 + v) ^ (1 / 2 : ℝ)) (n + 1) 0 =
      2 * (-1 : ℝ) ^ n * (catalan n : ℝ) := by
  unfold normalizedTaylor
  rw [iteratedDeriv_shift_pow (by norm_num : (0 : ℝ) < 1 + 0)]
  simp only [add_zero, Real.one_rpow, mul_one]
  have hSplit : (∏ i ∈ Finset.range (n + 1), ((1 / 2 : ℝ) - (i : ℝ))) =
      (1 / 2 : ℝ) * (-1 : ℝ) ^ n * halfRise n := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
    have hF : (∏ i ∈ Finset.range n, ((1 / 2 : ℝ) - ((i : ℝ) + 1))) =
        (-1 : ℝ) ^ n * halfRise n := by
      calc
        _ = ∏ i ∈ Finset.range n, (-1 : ℝ) * ((i : ℝ) + 1 / 2) :=
          Finset.prod_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, halfRise]
    rw [hF]
    ring
  rw [hSplit, pow_succ, Nat.factorial_succ]
  push_cast
  have hFact : 0 < (n.factorial : ℝ) := by positivity
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hEq : (4 : ℝ) ^ n * halfRise n = (catalan n : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    have H := (halfRise_factorial n).trans (catalan_factorial n).symm
    apply mul_right_cancel₀ hFact.ne'
    nlinarith only [H]
  calc
    _ = 2 * (-1 : ℝ) ^ n * ((4 : ℝ) ^ n * halfRise n / (((n : ℝ) + 1) * (n.factorial : ℝ))) := by ring
    _ = _ := by
      rw [hEq]
      field_simp

private theorem Taylor_sqrt_int (k : ℕ) :
    ∃ z : ℤ, (z : ℝ) = (4 : ℝ) ^ k * normalizedTaylor (fun v : ℝ => (1 + v) ^ (1 / 2 : ℝ)) k 0 := by
  cases k with
  | zero => exact ⟨1, by norm_num [normalizedTaylor]⟩
  | succ k =>
    refine ⟨2 * (-1 : ℤ) ^ k * (catalan k : ℤ), ?_⟩
    push_cast
    exact (Taylor_sqrt_scaled k).symm

private theorem Taylor_one_add_pow (n j : ℕ) :
    normalizedTaylor (fun v : ℝ => (1 + v) ^ n) j 0 = (n.choose j : ℝ) := by
  unfold normalizedTaylor
  rw [iteratedDeriv_comp_const_add j (fun t : ℝ => t ^ n) 1]
  simp only [add_zero, iteratedDeriv_pow, one_pow, mul_one]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

/-- The numerator Taylor coefficients become integers upon multiplying by 4^k. -/
theorem scaled_numerator_integer (n k : ℕ) :
    ∃ z : ℤ,
      (z : ℝ) = (4 : ℝ) ^ k * normalizedTaylor (fun v : ℝ => (1 + v) ^ ((n : ℝ) + 1 / 2)) k 0 := by
  let f : ℝ → ℝ := fun v => (1 + v) ^ n
  let g : ℝ → ℝ := fun v => (1 + v) ^ (1 / 2 : ℝ)
  have hEq : (fun v : ℝ => (1 + v) ^ ((n : ℝ) + 1 / 2)) =ᶠ[nhds 0] f * g := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with v hv
    have hV : 0 < 1 + v := by linarith [show -1 < v from hv]
    change (1 + v) ^ ((n : ℝ) + 1 / 2) = (1 + v) ^ n * (1 + v) ^ (1 / 2 : ℝ)
    rw [Real.rpow_add hV, Real.rpow_natCast]
  have hDeriv := (hEq.iteratedDeriv k).eq_of_nhds
  have hF : ContDiffAt ℝ k f 0 := by dsimp [f]; fun_prop
  have hBase : ContDiffAt ℝ k (fun v : ℝ => 1 + v) 0 := by fun_prop
  have hOuter : ContDiffAt ℝ k (fun w : ℝ => w ^ (1 / 2 : ℝ)) (1 + (0 : ℝ)) :=
    Real.contDiffAt_rpow_const_of_ne (by norm_num)
  have hG : ContDiffAt ℝ k g 0 := hOuter.comp 0 hBase
  classical
  let W (j : ℕ) := Classical.choose (Taylor_sqrt_int j)
  have hW (j : ℕ) : (W j : ℝ) = (4 : ℝ) ^ j * normalizedTaylor g j 0 :=
    Classical.choose_spec (Taylor_sqrt_int j)
  refine ⟨∑ i ∈ Finset.range (k + 1), (4 : ℤ) ^ i * (n.choose i : ℤ) * W (k - i), ?_⟩
  have hC : normalizedTaylor (fun v : ℝ => (1 + v) ^ ((n : ℝ) + 1 / 2)) k 0 = normalizedTaylor (f * g) k 0 := by
    unfold normalizedTaylor
    rw [hDeriv]
  rw [hC, normalizedTaylor_mul hF hG, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hk : (4 : ℝ) ^ k = (4 : ℝ) ^ i * (4 : ℝ) ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  have hZ : normalizedTaylor f i 0 = n.choose i := Taylor_one_add_pow n i
  rw [hW, hk, hZ]
  ring

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open scoped BigOperators

private theorem falling_product (n : ℕ) :
    (∏ j ∈ Finset.range (3*n+2), ((n : ℝ) + 1 / 2 - (j : ℝ))) =
      -(halfRise (n+1) * halfRise (2*n+1)) := by
  have hFirst : (∏ j ∈ Finset.range (n + 1), ((n : ℝ) + 1 / 2 - (j : ℝ))) = halfRise (n + 1) := by
    unfold halfRise
    calc
      _ = ∏ j ∈ Finset.range (n + 1), (((n + 1 - 1 - j : ℕ) : ℝ) + 1 / 2) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [show n + 1 - 1 = n by omega, Nat.cast_sub hj']
        ring
      _ = _ := Finset.prod_range_reflect (fun j : ℕ => (j : ℝ) + 1 / 2) (n + 1)
  have hSecond :
      (∏ j ∈ Finset.range (2 * n + 1), ((n : ℝ) + 1 / 2 - ((n + 1 + j : ℕ) : ℝ))) =
        -halfRise (2 * n + 1) := by
    calc
      _ = ∏ j ∈ Finset.range (2 * n + 1), (-1 : ℝ) * ((j : ℝ) + 1 / 2) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        push_cast
        ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← halfRise]
        have hOdd : Odd (2 * n + 1) := ⟨n, by omega⟩
        rw [hOdd.neg_one_pow, neg_one_mul]
  rw [show 3 * n + 2 = (n + 1) + (2 * n + 1) by omega, Finset.prod_range_add, hFirst, hSecond]
  ring

private theorem normalized_high_derivative {A ξ : ℝ} (hPos : 0 < A + ξ) (n : ℕ) :
    (iteratedDeriv (3*n+2) (fun t : ℝ => (A + t) ^ ((n : ℝ) + 1 / 2)) ξ /
      ((3*n+2 : ℕ).factorial : ℝ)) =
      - derivativeFactor n * (A + ξ) ^ (-(2 * (n : ℝ) + 3 / 2)) := by
  rw [iteratedDeriv_shift_pow hPos, falling_product]
  have hExp : (n : ℝ) + 1 / 2 - ((3 * n + 2 : ℕ) : ℝ) = -(2 * (n : ℝ) + 3 / 2) := by
    push_cast
    ring
  rw [hExp]
  unfold derivativeFactor
  ring

/-- The ideal Hermite form has a positive error with the exact H1 window constant. -/
theorem ideal_gap_from_derivative {R ξ : ℝ} (hR : 11 ≤ R) (hξ : -1 ≤ ξ) (n : ℕ) :
    let gap := - (2 : ℝ) ^ (3*n+1) *
      (iteratedDeriv (3*n+2) (fun t : ℝ => (R ^ 2 + t) ^ ((n : ℝ) + 1 / 2)) ξ /
        ((3*n+2 : ℕ).factorial : ℝ))
    0 < gap ∧ 3 * (4 ^ n * R ^ (4*n+3)) * gap ≤ 5 ^ n := by
  let A := R ^ 2
  let B := A + ξ
  have hR₀ : 0 < R := by linarith
  have hA : 121 ≤ A := by
    have hSq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 11) hR₀.le).2 hR
    norm_num at hSq
    exact hSq
  have hB : 0 < B := by dsimp [B]; linarith only [hA, hξ]
  have hAB : A ≤ (81 / 80 : ℝ) * B := by dsimp [B]; linarith only [hA, hξ]
  have hRoot : R ≤ (9 / 8 : ℝ) * Real.sqrt B := by
    apply (sq_le_sq₀ hR₀.le (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hB.le]
    change A ≤ _
    dsimp [B]
    linarith only [hA, hξ]
  let v := 2 * n + 1
  have hScale : R ^ (4*n+3) ≤
      ((81 / 80 : ℝ) ^ v * (9 / 8)) * (B ^ v * Real.sqrt B) := by
    have hA₀ : 0 ≤ A := by linarith
    have hPow := pow_le_pow_left₀ hA₀ hAB v
    calc
      _ = A ^ v * R := by
        dsimp [A, v]
        rw [← pow_mul, ← pow_succ]
        congr 1
        omega
      _ ≤ ((81 / 80 : ℝ) * B) ^ v * ((9 / 8) * Real.sqrt B) :=
        mul_le_mul hPow hRoot hR₀.le (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hInv : B ^ (-(2 * (n : ℝ) + 3 / 2)) = 1 / (B ^ v * Real.sqrt B) := by
    have hE : (2 * (n : ℝ) + 3 / 2) = (v : ℝ) + 1 / 2 := by dsimp [v]; push_cast; ring
    rw [hE, Real.rpow_neg hB.le, Real.rpow_add hB, Real.rpow_natCast, ← Real.sqrt_eq_rpow, one_div]
  let g := (2 : ℝ) ^ (3*n+1) * derivativeFactor n * B ^ (-(2 * (n : ℝ) + 3 / 2))
  have hG : 0 < g := mul_pos (mul_pos (by positivity) (derivativeFactor_pos n)) (Real.rpow_pos_of_pos hB _)
  have hD := normalized_high_derivative (A := A) (ξ := ξ) hB n
  change 0 < -(2 : ℝ) ^ (3*n+1) *
      (iteratedDeriv (3*n+2) (fun t : ℝ => (A + t) ^ ((n : ℝ) + 1 / 2)) ξ /
        ((3*n+2 : ℕ).factorial : ℝ)) ∧
    3 * (4 ^ n * R ^ (4*n+3)) * (-(2 : ℝ) ^ (3*n+1) *
      (iteratedDeriv (3*n+2) (fun t : ℝ => (A + t) ^ ((n : ℝ) + 1 / 2)) ξ /
        ((3*n+2 : ℕ).factorial : ℝ))) ≤ 5 ^ n
  rw [hD]
  have hReplace : -(2 : ℝ) ^ (3*n+1) *
      (-derivativeFactor n * (A + ξ) ^ (-(2 * (n : ℝ) + 3 / 2))) = g := by
    dsimp [g, B]
    ring
  rw [hReplace]
  refine ⟨hG, ?_⟩
  have hDivide : R ^ (4*n+3) * B ^ (-(2 * (n : ℝ) + 3 / 2)) ≤
      (81 / 80 : ℝ) ^ v * (9 / 8) := by
    rw [hInv, ← div_eq_mul_one_div]
    exact (div_le_iff₀ (by positivity)).2 hScale
  have hMain : g * R ^ (4*n+3) ≤ (1 / 3 : ℝ) * (5 / 4 : ℝ) ^ n := by
    have hLead : ((2 : ℝ) ^ (3*n+1)) * derivativeFactor n ≤
        ((2 : ℝ) ^ (3*n+1)) * ((1 / 8 : ℝ) * (4 / 27 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (derivativeFactor_bound n) (by positivity)
    calc
      _ = ((2 : ℝ) ^ (3*n+1) * derivativeFactor n) *
          (R ^ (4*n+3) * B ^ (-(2 * (n : ℝ) + 3 / 2))) := by dsimp [g]; ring
      _ ≤ ((2 : ℝ) ^ (3*n+1) * ((1 / 8 : ℝ) * (4 / 27 : ℝ) ^ n)) *
          ((81 / 80 : ℝ) ^ v * (9 / 8)) :=
        mul_le_mul hLead hDivide (by positivity) (by positivity)
      _ = ((1 / 4 : ℝ) * (81 / 80) * (9 / 8)) *
          ((32 / 27 : ℝ) * (81 / 80) ^ 2) ^ n := by
        dsimp [v]
        rw [pow_succ (2 : ℝ), pow_succ (81 / 80 : ℝ), pow_mul, pow_mul, mul_pow]
        have hBase : ((2 : ℝ) ^ 3) ^ n * (4 / 27 : ℝ) ^ n = (32 / 27 : ℝ) ^ n := by
          rw [← mul_pow]
          norm_num
        rw [← hBase]
        ring
      _ ≤ _ := by
        exact mul_le_mul (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity) (by norm_num)
  calc
    _ = (3 * (4 : ℝ) ^ n) * (g * R ^ (4*n+3)) := by ring
    _ ≤ (3 * (4 : ℝ) ^ n) * ((1 / 3 : ℝ) * (5 / 4 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hMain (by positivity)
    _ = (4 : ℝ) ^ n * (5 / 4 : ℝ) ^ n := by ring
    _ = _ := by rw [← mul_pow]; norm_num

end OMAResearch.MO196609Hermite


open Set

namespace HermiteRolle

/-- Apply Rolle's theorem on each gap between consecutive zeros. -/
theorem betweenZeros {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (x : Fin (n + 1) → ℝ)
    (hmono : StrictMono x) (hx : ∀ i, x i ∈ Icc a b) (hz : ∀ i, f (x i) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ i, y i ∈ Ioo a b ∧ deriv f (y i) = 0 := by
  have hgap (i : Fin n) : ∃ y ∈ Ioo (x i.castSucc) (x i.succ), deriv f y = 0 :=
    exists_deriv_eq_zero (hmono Fin.castSucc_lt_succ)
      (hf.mono (Icc_subset_Icc (hx i.castSucc).1 (hx i.succ).2))
      ((hz i.castSucc).trans (hz i.succ).symm)
  choose y hy hdy using hgap
  refine ⟨y, ?_, fun i ↦ ⟨⟨(hx i.castSucc).1.trans_lt (hy i).1,
    (hy i).2.trans_le (hx i.succ).2⟩, hdy i⟩⟩
  intro i j hij
  exact (hy i).2.trans_le <| (hmono.monotone (by simpa using hij)).trans (hy j).1.le

/-- Concatenate strictly increasing arrays whose values are separated. -/
private theorem strictMono_append {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hxy : ∀ i j, x i < y j) :
    StrictMono (Fin.append x y) := by
  intro i j
  refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i <;>
    refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
  · intro hij
    change i' < j' at hij
    simpa using hx hij
  · intro _
    simpa using hxy i' j'
  · intro hij
    change m + i'.val < j'.val at hij
    omega
  · simpa [Fin.append_right] using fun hij : i' < j' ↦ hy hij

private theorem strictMono_snoc {n : ℕ} {x : Fin n → ℝ} {b : ℝ}
    (hx : StrictMono x) (hb : ∀ i, x i < b) : StrictMono (Fin.snoc x b) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · exact fun h ↦ (lt_irrefl _ h).elim
  · exact fun h ↦ (not_lt_of_ge (Fin.le_last _) h).elim
  · intro _
    simpa using hb i'
  · simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
    exact fun h ↦ hx h

/-- Repeated endpoint zeros force as many distinct interior zeros as the order of the derivative. -/
theorem zerosFromEndpoints {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (n : ℕ) (hf : ∀ k < n, ContinuousOn (iteratedDeriv k f) (Icc a b))
    (hends : ∀ k < n, iteratedDeriv k f a = 0 ∧ iteratedDeriv k f b = 0) :
    ∃ x : Fin n → ℝ, StrictMono x ∧
      ∀ i, x i ∈ Ioo a b ∧ iteratedDeriv n f (x i) = 0 := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x, hmono, hx⟩ := ih (fun k hk ↦ hf k (by omega)) (fun k hk ↦ hends k (by omega))
    have hend := hends n (Nat.lt_succ_self n)
    let y : Fin (n + 2) → ℝ := Fin.snoc (Fin.cons a x) b
    have hyMono : StrictMono y := strictMono_snoc
      (Fin.strictMono_cons.mpr ⟨fun i ↦ (hx i).1.1, hmono⟩)
      (fun i ↦ Fin.cases (by simpa) (fun j ↦ by simpa using (hx j).1.2) i)
    have hy (i : Fin (n + 2)) : y i ∈ Icc a b ∧ iteratedDeriv n f (y i) = 0 := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [y] using And.intro (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩) hend.2
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simpa [y] using And.intro (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) hend.1
        · have hindex : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
          change y k.castSucc.succ ∈ Icc a b ∧ iteratedDeriv n f (y k.castSucc.succ) = 0
          rw [hindex]
          simp only [y, Fin.snoc_castSucc, Fin.cons_succ]
          exact ⟨Ioo_subset_Icc_self (hx k).1, (hx k).2⟩
    simpa only [iteratedDeriv_succ] using
      betweenZeros (hf n (Nat.lt_succ_self n)) y hyMono (fun i ↦ (hy i).1) (fun i ↦ (hy i).2)

/-- A function with `n + 1` distinct zeros has an interior zero of its `n`th derivative. -/
theorem iteratedZero {a b : ℝ} {f : ℝ → ℝ} (n : ℕ)
    (hf : ∀ k < n, ContinuousOn (iteratedDeriv k f) (Icc a b))
    (x : Fin (n + 1) → ℝ) (hmono : StrictMono x)
    (hx : ∀ i, x i ∈ Ioo a b) (hzero : ∀ i, f (x i) = 0) :
    ∃ t ∈ Ioo a b, iteratedDeriv n f t = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0, hx 0, by simpa using hzero 0⟩
  | succ n ih =>
    obtain ⟨y, hmono', hy⟩ := betweenZeros (f := f) (by simpa using hf 0 (by omega))
      x hmono (fun i ↦ Ioo_subset_Icc_self (hx i)) hzero
    rw [iteratedDeriv_succ']
    exact ih (fun k hk ↦ by simpa only [iteratedDeriv_succ'] using hf (k + 1) (by omega))
      y hmono' (fun i ↦ (hy i).1)
      (fun i ↦ (hy i).2)

private theorem iteratedDeriv_add_apply (m n : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv (m + n) f = iteratedDeriv n (iteratedDeriv m f) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, iteratedDeriv_succ, ih, iteratedDeriv_succ]

/-- Multiplicity `n + 1` at three nodes forces a zero of derivative order `3*n+2`. -/
theorem threeNodes {a c b : ℝ} (hac : a < c) (hcb : c < b) {f : ℝ → ℝ} (n : ℕ)
    (hf : ∀ k < 3 * n + 2, ContinuousOn (iteratedDeriv k f) (Icc a b))
    (hzeros : ∀ k ≤ n, iteratedDeriv k f a = 0 ∧ iteratedDeriv k f c = 0 ∧
       iteratedDeriv k f b = 0) :
    ∃ t ∈ Ioo a b, iteratedDeriv (3 * n + 2) f t = 0 := by
  obtain ⟨x, hxm, hx⟩ := zerosFromEndpoints (f := f) hac n
    (fun k hk ↦ (hf k (by omega)).mono (Icc_subset_Icc_right hcb.le))
    (fun k hk ↦ ⟨(hzeros k hk.le).1, (hzeros k hk.le).2.1⟩)
  obtain ⟨y, hym, hy⟩ := zerosFromEndpoints (f := f) hcb n
    (fun k hk ↦ (hf k (by omega)).mono (Icc_subset_Icc_left hac.le))
    (fun k hk ↦ (hzeros k hk.le).2)
  let z : Fin (n + (n + 1)) → ℝ := Fin.append x (Fin.cons c y)
  have hzm : StrictMono z := strictMono_append hxm
    (Fin.strictMono_cons.mpr ⟨fun i ↦ (hy i).1.1, hym⟩)
    (fun i j ↦ Fin.cases (by simpa using (hx i).1.2)
      (fun k ↦ by simpa using (hx i).1.2.trans (hy k).1.1) j)
  have hz (i : Fin (n + (n + 1))) : z i ∈ Ioo a b ∧ iteratedDeriv n f (z i) = 0 := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [z] using And.intro ⟨(hx j).1.1, (hx j).1.2.trans hcb⟩ (hx j).2
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa [z] using And.intro (show c ∈ Ioo a b from ⟨hac, hcb⟩) (hzeros n le_rfl).2.1
      · simpa [z] using And.intro ⟨hac.trans (hy j).1.1, (hy j).1.2⟩ (hy j).2
  have hab := hac.trans hcb
  let w : Fin (n + (n + 1) + 2) → ℝ := Fin.snoc (Fin.cons a z) b
  have hwm : StrictMono w := strictMono_snoc
    (Fin.strictMono_cons.mpr ⟨fun i ↦ (hz i).1.1, hzm⟩)
    (fun i ↦ Fin.cases (by simpa) (fun j ↦ by simpa using (hz j).1.2) i)
  have hw (i : Fin (n + (n + 1) + 2)) : w i ∈ Icc a b ∧ iteratedDeriv n f (w i) = 0 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [w] using And.intro (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩) (hzeros n le_rfl).2.2
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simpa [w] using And.intro (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) (hzeros n le_rfl).1
      · have hindex : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
        change w k.castSucc.succ ∈ Icc a b ∧ iteratedDeriv n f (w k.castSucc.succ) = 0
        rw [hindex]
        simp only [w, Fin.snoc_castSucc, Fin.cons_succ]
        exact ⟨Ioo_subset_Icc_self (hz k).1, (hz k).2⟩
  obtain ⟨v, hvm, hv⟩ := betweenZeros (hf n (by omega)) w hwm
    (fun i ↦ (hw i).1) (fun i ↦ (hw i).2)
  obtain ⟨t, ht, hdt⟩ := iteratedZero (n + (n + 1)) (f := deriv (iteratedDeriv n f))
    (fun k hk ↦ by rw [← iteratedDeriv_succ, ← iteratedDeriv_add_apply]; apply hf; omega)
    v hvm (fun i ↦ (hv i).1) (fun i ↦ (hv i).2)
  have hindex : 3 * n + 2 = n + 1 + (n + (n + 1)) := by omega
  exact ⟨t, ht, by rw [hindex, iteratedDeriv_add_apply, iteratedDeriv_succ]; exact hdt⟩

end HermiteRolle


namespace OMAResearch.MO196609Hermite

open Polynomial Set Filter
open scoped BigOperators

private noncomputable def jetTerms (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k (normalizedTaylor f k a)

private noncomputable def jetPolynomial (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : ℝ[X] :=
  Polynomial.taylor (-a) (jetTerms n a f)

private theorem jetTerms_coeff {n k : ℕ} (hk : k ≤ n) (a : ℝ) (f : ℝ → ℝ) :
    (jetTerms n a f).coeff k = normalizedTaylor f k a := by
  unfold jetTerms
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  simp only [Nat.lt_succ_of_le hk, if_true]

private theorem jetPolynomial_degree (n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    (jetPolynomial n a f).natDegree ≤ n := by
  rw [jetPolynomial, natDegree_taylor]
  exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private theorem jetPolynomial_top (n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    (jetPolynomial n a f).coeff n = normalizedTaylor f n a := by
  have hd := jetPolynomial_degree n a f
  unfold jetPolynomial at hd ⊢
  rw [natDegree_taylor] at hd
  rw [← jetTerms_coeff le_rfl]
  rcases hd.lt_or_eq with h | h
  · have ht : (Polynomial.taylor (-a) (jetTerms n a f)).natDegree < n := by simpa using h
    rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt ht]
  · calc
      _ = (Polynomial.taylor (-a) (jetTerms n a f)).coeff (jetTerms n a f).natDegree :=
        congrArg ((Polynomial.taylor (-a) (jetTerms n a f)).coeff) h.symm
      _ = (jetTerms n a f).leadingCoeff := coeff_taylor_natDegree _ _
      _ = _ := congrArg (jetTerms n a f).coeff h

private theorem normalizedTaylor_eval_eq_coeff (p : ℝ[X]) (k : ℕ) (a : ℝ) :
    normalizedTaylor p.eval k a = (Polynomial.taylor a p).coeff k := by
  rw [normalizedTaylor, iteratedDeriv_eval, taylor_coeff]
  have hf := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := k)) p
  rw [← hf]
  simp [nsmul_eq_mul, (show (k.factorial : ℝ) ≠ 0 by positivity), mul_div_cancel_left₀]

private theorem jetPolynomial_matches {n k : ℕ} (hk : k ≤ n) (a : ℝ) (f : ℝ → ℝ) :
    normalizedTaylor (jetPolynomial n a f).eval k a = normalizedTaylor f k a := by
  rw [normalizedTaylor_eval_eq_coeff, jetPolynomial, taylor_taylor, add_neg_cancel, taylor_zero,
    jetTerms_coeff hk]

private theorem polynomial_eval_smooth (p : ℝ[X]) (n : ℕ) : ContDiff ℝ n p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add] using hp.add hq
  | monomial k b =>
    simp only [eval_monomial]
    fun_prop

private theorem normalizedTaylor_eq_of_pow_dvd {p q : ℝ[X]} {a : ℝ} {n k : ℕ} (hk : k ≤ n)
    (h : (X - C a) ^ (n + 1) ∣ p - q) :
    normalizedTaylor p.eval k a = normalizedTaylor q.eval k a := by
  obtain ⟨w, hw⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd k h
  have hzero : (derivative^[k] (p - q)).eval a = 0 := by
    rw [hw, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (show n + 1 - k ≠ 0 by omega), zero_mul]
  have hDeriv : iteratedDeriv k (p - q).eval a = 0 := by
    rw [iteratedDeriv_eval]
    exact hzero
  have he : (p - q).eval = p.eval - q.eval := by funext x; simp
  rw [he, iteratedDeriv_sub (polynomial_eval_smooth p k).contDiffAt
    (polynomial_eval_smooth q k).contDiffAt] at hDeriv
  simp only [normalizedTaylor, sub_eq_zero.mp hDeriv]

private theorem normalizedTaylor_local_match {f g : ℝ → ℝ} {D P : ℝ[X]} {n k : ℕ} {a : ℝ}
    (hk : k ≤ n) (hg : ContDiffAt ℝ n g a)
    (he : f =ᶠ[nhds a] D.eval * g)
    (hR : (X - C a) ^ (n + 1) ∣ P - D * jetPolynomial n a g) :
    normalizedTaylor P.eval k a = normalizedTaylor f k a := by
  rw [normalizedTaylor_eq_of_pow_dvd hk hR]
  have he' : (D * jetPolynomial n a g).eval = D.eval * (jetPolynomial n a g).eval := by
    funext x
    simp
  have hf : normalizedTaylor f k a = normalizedTaylor (D.eval * g) k a := by
    unfold normalizedTaylor
    rw [he.iteratedDeriv_eq k]
  rw [he', hf, normalizedTaylor_mul (polynomial_eval_smooth D k).contDiffAt
    (polynomial_eval_smooth (jetPolynomial n a g) k).contDiffAt,
    normalizedTaylor_mul (polynomial_eval_smooth D k).contDiffAt (hg.of_le (by exact_mod_cast hk))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jetPolynomial_matches ((Nat.sub_le k j).trans hk)]

/-- A real function's derivative of order 3n+2 agrees somewhere with the
sum of the three normalized local Taylor coefficients, scaled by the factorial. -/
theorem three_node_leading_derivative {a b c : ℝ} (hab : a < b) (hbc : b < c) (n : ℕ)
    {f g₁ g₂ g₃ : ℝ → ℝ}
    (hf : ∀ k ≤ 3 * n + 2, ∀ x ∈ Icc a c, ContDiffAt ℝ k f x)
    (hc : ∀ k < 3 * n + 2, ContinuousOn (iteratedDeriv k f) (Icc a c))
    (h₁ : ContDiffAt ℝ n g₁ a) (h₂ : ContDiffAt ℝ n g₂ b) (h₃ : ContDiffAt ℝ n g₃ c)
    (he₁ : f =ᶠ[nhds a] (nodeFactor n b * nodeFactor n c).eval * g₁)
    (he₂ : f =ᶠ[nhds b] (nodeFactor n a * nodeFactor n c).eval * g₂)
    (he₃ : f =ᶠ[nhds c] (nodeFactor n a * nodeFactor n b).eval * g₃) :
    ∃ ξ ∈ Ioo a c,
      normalizedTaylor f (3 * n + 2) ξ =
        normalizedTaylor g₁ n a + normalizedTaylor g₂ n b + normalizedTaylor g₃ n c := by
  let T₁ := jetPolynomial n a g₁
  let T₂ := jetPolynomial n b g₂
  let T₃ := jetPolynomial n c g₃
  let P := assemble n a b c T₁ T₂ T₃
  have hK (k : ℕ) (hk : k ≤ 3 * n + 2) (x : ℝ) (hx : x ∈ Icc a c) :
      iteratedDeriv k (f - P.eval) x = iteratedDeriv k f x - iteratedDeriv k P.eval x :=
    iteratedDeriv_sub (hf k hk x hx) (polynomial_eval_smooth P k).contDiffAt
  have hCS (k : ℕ) (hk : k < 3 * n + 2) :
      ContinuousOn (iteratedDeriv k (f - P.eval)) (Icc a c) := by
    apply ContinuousOn.congr ((hc k hk).sub ((polynomial_eval_smooth P k).continuous_iteratedDeriv' k).continuousOn)
    exact fun x hx => hK k hk.le x hx
  have hAC := hab.trans hbc
  have hA : a ∈ Icc a c := ⟨le_rfl, hAC.le⟩
  have hB : b ∈ Icc a c := ⟨hab.le, hbc.le⟩
  have hC : c ∈ Icc a c := ⟨hAC.le, le_rfl⟩
  have hNorm (k : ℕ) (x : ℝ) (h : normalizedTaylor P.eval k x = normalizedTaylor f k x) :
      iteratedDeriv k f x = iteratedDeriv k P.eval x := by
    have hFact : (k.factorial : ℝ) ≠ 0 := by positivity
    exact ((div_left_inj' hFact).mp h).symm
  have hZeros (k : ℕ) (hk : k ≤ n) :
      iteratedDeriv k (f - P.eval) a = 0 ∧ iteratedDeriv k (f - P.eval) b = 0 ∧
        iteratedDeriv k (f - P.eval) c = 0 := by
    rw [hK k (by omega) a hA, hK k (by omega) b hB, hK k (by omega) c hC]
    exact ⟨sub_eq_zero.mpr (hNorm k a (normalizedTaylor_local_match hk h₁ he₁
      (assemble_first_remainder n a b c T₁ T₂ T₃))),
      sub_eq_zero.mpr (hNorm k b (normalizedTaylor_local_match hk h₂ he₂
        (assemble_second_remainder n a b c T₁ T₂ T₃))),
      sub_eq_zero.mpr (hNorm k c (normalizedTaylor_local_match hk h₃ he₃
        (assemble_third_remainder n a b c T₁ T₂ T₃)))⟩
  obtain ⟨ξ, hξ, hD⟩ := HermiteRolle.threeNodes hab hbc n hCS hZeros
  rw [hK _ le_rfl ξ (Ioo_subset_Icc_self hξ)] at hD
  have hDegree := assemble_degree_and_coeff (a := a) (b := b) (c := c) (jetPolynomial_degree n a g₁)
    (jetPolynomial_degree n b g₂) (jetPolynomial_degree n c g₃)
  refine ⟨ξ, hξ, ?_⟩
  rw [normalizedTaylor, sub_eq_zero.mp hD, iteratedDeriv_from_degree hDegree.1,
    mul_div_cancel_left₀ _ (by positivity)]
  rw [hDegree.2, jetPolynomial_top, jetPolynomial_top, jetPolynomial_top]

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open Set Filter
open scoped BigOperators

private def integralJets (f : ℝ → ℝ) (n overhead : ℕ) : Prop :=
  ∀ k ≤ n, ∃ z : ℤ, (z : ℝ) = (2 : ℝ) ^ (overhead + 2 * k) * normalizedTaylor f k 0

private theorem integralJets_mul {f g : ℝ → ℝ} {n a b : ℕ}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0)
    (hF : integralJets f n a) (hG : integralJets g n b) :
    integralJets (f * g) n (a + b) := by
  classical
  intro k hk
  have hfk : ContDiffAt ℝ k f 0 := hf.of_le (by exact_mod_cast hk)
  have hgk : ContDiffAt ℝ k g 0 := hg.of_le (by exact_mod_cast hk)
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      ∃ z : ℤ, (z : ℝ) = 2 ^ (a + b + 2 * k) *
        (normalizedTaylor f i 0 * normalizedTaylor g (k - i) 0) := by
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨p, hp⟩ := hF i (hi'.trans hk)
    obtain ⟨q, hq⟩ := hG (k - i) ((Nat.sub_le k i).trans hk)
    refine ⟨p * q, ?_⟩
    rw [Int.cast_mul, hp, hq,
      show a + b + 2 * k = (a + 2 * i) + (b + 2 * (k - i)) by omega, pow_add]
    ring
  let W (i : ℕ) : ℤ := if hi : i ∈ Finset.range (k + 1) then Classical.choose (hTerm i hi) else 0
  refine ⟨∑ i ∈ Finset.range (k + 1), W i, ?_⟩
  push_cast
  rw [normalizedTaylor_mul hfk hgk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [show W i = Classical.choose (hTerm i hi) by
      change (if h : i ∈ Finset.range (k + 1) then Classical.choose (hTerm i h) else 0) = _
      rw [dif_pos hi]]
    exact Classical.choose_spec (hTerm i hi)

private noncomputable def dividedNumerator (b : ℕ) (n : ℕ) (v : ℝ) : ℝ :=
  ((b : ℝ) + v) ^ ((n : ℝ) + 1 / 2) / Real.sqrt b

private theorem dividedNumerator_smooth (b n : ℕ) (hb : 0 < b) :
    ContDiffAt ℝ n (dividedNumerator b n) 0 := by
  have hBase : ContDiffAt ℝ n (fun v : ℝ => (b : ℝ) + v) 0 := by fun_prop
  have hz : ((b : ℝ) + 0) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  exact ((Real.contDiffAt_rpow_const_of_ne hz).comp 0 hBase).div_const _

private theorem dividedNumerator_integral (b n : ℕ) (hb : 0 < b) :
    integralJets (dividedNumerator b n) n 0 := by
  intro k hk
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.2 hB
  have hFactor : (b : ℝ) ^ ((n : ℝ) + 1 / 2 - (k : ℝ)) = (b : ℝ) ^ (n - k) * Real.sqrt b := by
    have he : (n : ℝ) + 1 / 2 - (k : ℝ) = ((n - k : ℕ) : ℝ) + 1 / 2 := by
      rw [Nat.cast_sub hk]
      ring
    rw [he, Real.rpow_add hB, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hRel : normalizedTaylor (dividedNumerator b n) k 0 =
      (b : ℝ) ^ (n - k) * normalizedTaylor (fun v : ℝ => (1 + v) ^ ((n : ℝ) + 1 / 2)) k 0 := by
    unfold normalizedTaylor dividedNumerator
    rw [iteratedDeriv_div_const,
      iteratedDeriv_shift_pow (by simpa only [add_zero] using hB),
      iteratedDeriv_shift_pow (by norm_num : (0 : ℝ) < 1 + 0)]
    simp only [add_zero, Real.one_rpow, mul_one, hFactor]
    field_simp
  obtain ⟨z, hz⟩ := scaled_numerator_integer n k
  refine ⟨(b : ℤ) ^ (n - k) * z, ?_⟩
  push_cast
  rw [hz, hRel]
  simp only [zero_add, pow_mul]
  norm_num
  ring

private noncomputable def denominatorJet (b : ℕ) (n : ℕ) (rev : Bool) (v : ℝ) : ℝ :=
  ((b : ℝ) - if rev then -v else v) ^ (-((n : ℝ) + 1))

private theorem denominatorJet_smooth (b n : ℕ) (rev : Bool) (hb : 0 < b) :
    ContDiffAt ℝ n (denominatorJet b n rev) 0 := by
  unfold denominatorJet
  have hBase : ContDiffAt ℝ n (fun v : ℝ => (b : ℝ) - if rev then -v else v) 0 := by
    cases rev <;> simp <;> fun_prop
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact (Real.contDiffAt_rpow_const_of_ne (by simp [hb'.ne'])).comp 0 hBase

private theorem denominatorJet_coeff (b n k : ℕ) (rev : Bool) (hb : 0 < b) :
    normalizedTaylor (denominatorJet b n rev) k 0 =
      (if rev then (-1 : ℝ) ^ k else 1) * ((n + k).choose k : ℝ) / (b : ℝ) ^ (n + 1 + k) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hFactor : (b : ℝ) ^ (-((n : ℝ) + 1) - (k : ℝ)) = ((b : ℝ) ^ (n + 1 + k))⁻¹ := by
    rw [show -((n : ℝ) + 1) - (k : ℝ) = -((n + 1 + k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hb'.le, Real.rpow_natCast]
  have hRise : (∏ j ∈ Finset.range k, ((j : ℝ) - (-((n : ℝ) + 1)))) =
      (k.factorial : ℝ) * ((n + k).choose k : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    push_cast
    exact Finset.prod_congr rfl fun i _ => by ring
  have hBasic : iteratedDeriv k (fun v : ℝ => ((b : ℝ) - v) ^ (-((n : ℝ) + 1))) 0 =
      (k.factorial : ℝ) * ((n + k).choose k : ℝ) * ((b : ℝ) ^ (n + 1 + k))⁻¹ := by
    rw [iteratedDeriv_down_pow (by simpa only [sub_zero] using hb')]
    simp only [sub_zero, hRise, hFactor]
  unfold normalizedTaylor denominatorJet
  cases rev
  · simp only [Bool.false_eq_true, if_false, one_mul]
    rw [hBasic]
    field_simp
  · simp only [if_true]
    let F := fun v : ℝ => ((b : ℝ) - v) ^ (-((n : ℝ) + 1))
    change iteratedDeriv k (fun v : ℝ => F (-v)) 0 / (k.factorial : ℝ) = _
    rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
    dsimp only [F]
    rw [hBasic]
    field_simp

private theorem denominatorJet_one_integral (n : ℕ) (rev : Bool) :
    integralJets (denominatorJet 1 n rev) n 0 := by
  intro k _
  refine ⟨(2 : ℤ) ^ (2 * k) * (if rev then (-1 : ℤ) ^ k else 1) * ((n + k).choose k : ℤ), ?_⟩
  rw [denominatorJet_coeff 1 n k rev (by decide)]
  cases rev <;> push_cast <;> norm_num [mul_assoc]

private theorem denominatorJet_two_integral (n : ℕ) (rev : Bool) :
    integralJets (denominatorJet 2 n rev) n (n + 1) := by
  intro k _
  refine ⟨(2 : ℤ) ^ k * (if rev then (-1 : ℤ) ^ k else 1) * ((n + k).choose k : ℤ), ?_⟩
  rw [denominatorJet_coeff 2 n k rev (by decide)]
  have hK : n + 1 + 2 * k = (n + 1 + k) + k := by omega
  cases rev <;> push_cast <;> norm_num <;> rw [hK, pow_add] <;> field_simp

/-- The three factors for an outer local coefficient have integral normalized jets
after scaling by the uniform power of two used in the approximation. -/
theorem scaled_outer_jet_integer (b n : ℕ) (hb : 0 < b) (rev : Bool) :
    ∃ z : ℤ, (z : ℝ) = (2 : ℝ) ^ (3 * n + 1) *
      normalizedTaylor (dividedNumerator b n * denominatorJet 1 n rev * denominatorJet 2 n rev) n 0 := by
  have hF := dividedNumerator_smooth b n hb
  have hG := denominatorJet_smooth 1 n rev (by decide)
  have hH := denominatorJet_smooth 2 n rev (by decide)
  have hFG := integralJets_mul hF hG (dividedNumerator_integral b n hb) (denominatorJet_one_integral n rev)
  have hFGH := integralJets_mul (hF.mul hG) hH hFG (denominatorJet_two_integral n rev)
  obtain ⟨z, hz⟩ := hFGH n le_rfl
  have hExp : 0 + 0 + (n + 1) + 2 * n = 3 * n + 1 := by omega
  rw [hExp] at hz
  exact ⟨z, hz⟩

/-- The center uses just unit denominator factors, so its unscaled offset is even smaller. -/
theorem scaled_center_jet_integer (b n : ℕ) (hb : 0 < b) :
    ∃ z : ℤ, (z : ℝ) = (2 : ℝ) ^ (3 * n + 1) *
      normalizedTaylor (dividedNumerator b n * denominatorJet 1 n false * denominatorJet 1 n true) n 0 := by
  have hF := dividedNumerator_smooth b n hb
  have hG := denominatorJet_smooth 1 n false (by decide)
  have hH := denominatorJet_smooth 1 n true (by decide)
  have hFG := integralJets_mul hF hG (dividedNumerator_integral b n hb) (denominatorJet_one_integral n false)
  have hFGH := integralJets_mul (hF.mul hG) hH hFG (denominatorJet_one_integral n true)
  obtain ⟨z, hz⟩ := hFGH n le_rfl
  let F : ℝ → ℝ := dividedNumerator b n * denominatorJet 1 n false * denominatorJet 1 n true
  simp only [Nat.zero_add] at hz
  change (z : ℝ) = (2 : ℝ) ^ (2 * n) * normalizedTaylor F n 0 at hz
  refine ⟨(2 : ℤ) ^ (n + 1) * z, ?_⟩
  change (((2 : ℤ) ^ (n + 1) * z : ℤ) : ℝ) = (2 : ℝ) ^ (3 * n + 1) * normalizedTaylor F n 0
  have hScale : (2 : ℝ) ^ (3 * n + 1) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [hz, hScale, mul_assoc]

end OMAResearch.MO196609Hermite


namespace OMAResearch.MO196609Hermite

open Polynomial Set Filter

private noncomputable def localJet (b n : ℕ) (center : Bool) (rev : Bool) : ℝ → ℝ :=
  dividedNumerator b n * denominatorJet 1 n rev *
    denominatorJet (if center then 1 else 2) n (if center then !rev else rev)

private noncomputable def rawLocal (b n : ℕ) (center rev : Bool) (v : ℝ) : ℝ :=
  Real.sqrt b * localJet b n center rev v

private theorem localJet_smooth (b n : ℕ) (center rev : Bool) (hb : 0 < b) :
    ContDiffAt ℝ n (localJet b n center rev) 0 := by
  exact ((dividedNumerator_smooth b n hb).mul (denominatorJet_smooth 1 n rev (by decide))).mul
    (denominatorJet_smooth _ n _ (by cases center <;> decide))

private theorem rawLocal_smooth (b n : ℕ) (center rev : Bool) (a : ℝ) (hb : 0 < b) :
    ContDiffAt ℝ n (fun t => rawLocal b n center rev (t - a)) a := by
  have hInner : ContDiffAt ℝ n (fun t : ℝ => t - a) a := by fun_prop
  have hOuter : ContDiffAt ℝ n (localJet b n center rev) (a - a) := by
    rw [sub_self]
    exact localJet_smooth b n center rev hb
  exact contDiffAt_const.mul (ContDiffAt.comp (f := fun t : ℝ => t - a) a hOuter hInner)

private theorem normalized_rawLocal (b n : ℕ) (center rev : Bool) (a : ℝ) :
    normalizedTaylor (fun t => rawLocal b n center rev (t - a)) n a =
      Real.sqrt b * normalizedTaylor (localJet b n center rev) n 0 := by
  unfold normalizedTaylor rawLocal
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const]
  simp only [sub_self]
  ring

private theorem rawLocal_expand (b n : ℕ) (center rev : Bool) (v : ℝ) (hb : 0 < b) :
    rawLocal b n center rev v =
      ((b : ℝ) + v) ^ ((n : ℝ) + 1 / 2) *
        (denominatorJet 1 n rev v * denominatorJet (if center then 1 else 2) n
          (if center then !rev else rev) v) := by
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hS : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.2 hB).ne'
  unfold rawLocal localJet dividedNumerator
  simp only [Pi.mul_apply]
  field_simp

private theorem denom_down (b n : ℕ) (v : ℝ) (hv : v < b) :
    denominatorJet b n false v = (((b : ℝ) - v) ^ (n + 1))⁻¹ := by
  change ((b : ℝ) - v) ^ (-((n : ℝ) + 1)) = _
  rw [real_neg_succ_pow _ (sub_nonneg.mpr hv.le), inv_pow]

private theorem denom_up (b n : ℕ) (v : ℝ) (hv : 0 < (b : ℝ) + v) :
    denominatorJet b n true v = (((b : ℝ) + v) ^ (n + 1))⁻¹ := by
  change ((b : ℝ) - -v) ^ (-((n : ℝ) + 1)) = _
  rw [sub_neg_eq_add, real_neg_succ_pow _ hv.le, inv_pow]

private theorem scale_mul_norm {f g : ℝ → ℝ} (n : ℕ) (c : ℝ)
    (h : (fun v => c * f v) =ᶠ[nhds 0] g) :
    normalizedTaylor g n 0 = c * normalizedTaylor f n 0 := by
  unfold normalizedTaylor
  rw [← h.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
  ring

private theorem alpha_local_eq {A : ℕ} (hA : 25 ≤ A) (n : ℕ) :
    rawLocal (A + 1) n false true =ᶠ[nhds 0] alphaFunction A n := by
  filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with v hv
  have hv' : -1 < v := hv
  rw [rawLocal_expand _ _ _ _ _ (by omega)]
  simp only [Bool.false_eq_true, if_false]
  rw [denom_up 1 n v (by norm_num; linarith only [hv']),
    denom_up 2 n v (by norm_num; linarith only [hv'])]
  unfold alphaFunction
  push_cast
  rw [← mul_inv_rev, mul_comm (((2 : ℝ) + v) ^ (n + 1))]
  exact (div_eq_mul_inv _ _).symm

private theorem beta_local_eq {A : ℕ} (hA : 25 ≤ A) (n : ℕ) :
    rawLocal (A - 1) n false false = betaFunction A n := by
  funext v
  rw [rawLocal_expand _ _ _ _ _ (by omega)]
  simp only [Bool.false_eq_true, if_false, denominatorJet]
  rw [Nat.cast_sub (by omega : 1 ≤ A)]
  push_cast
  unfold betaFunction
  simp only [Pi.mul_apply]
  ring

private theorem localLeft_eventually {A : ℕ} (hA : 25 ≤ A) {n : ℕ} (hn : Odd n) :
    (fun t : ℝ => ((A : ℝ) + t) ^ ((n : ℝ) + 1 / 2)) =ᶠ[nhds (-1 : ℝ)]
      (nodeFactor n 0 * nodeFactor n 1).eval *
        (fun t => rawLocal (A - 1) n false false (t - (-1))) := by
  filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
  have ht' : t < 0 := ht
  simp only [Pi.mul_apply, eval_mul, nodeFactor, eval_pow, eval_sub, eval_X, eval_C]
  rw [rawLocal_expand _ _ _ _ _ (by omega)]
  simp only [Bool.false_eq_true, if_false]
  rw [denom_down 1 n (t - -1) (by norm_num; linarith only [ht']),
    denom_down 2 n (t - -1) (by norm_num; linarith only [ht']), Nat.cast_sub (by omega : 1 ≤ A)]
  push_cast
  have hEven : Even (n + 1) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k + 1, by omega⟩
  have hN : (A : ℝ) - 1 + (t - -1) = (A : ℝ) + t := by ring
  have hD₁ : ((1 : ℝ) - (t - -1)) ^ (n + 1) = t ^ (n + 1) := by
    rw [show (1 : ℝ) - (t - -1) = -t by ring, hEven.neg_pow]
  have hD₂ : ((2 : ℝ) - (t - -1)) ^ (n + 1) = (t - 1) ^ (n + 1) := by
    rw [show (2 : ℝ) - (t - -1) = -(t - 1) by ring, hEven.neg_pow]
  rw [hN, hD₁, hD₂, sub_zero]
  have hT : t ≠ 0 := ht'.ne
  have hU : t - 1 ≠ 0 := by linarith only [ht']
  field_simp

private theorem localRight_eventually {A : ℕ} (n : ℕ) :
    (fun t : ℝ => ((A : ℝ) + t) ^ ((n : ℝ) + 1 / 2)) =ᶠ[nhds (1 : ℝ)]
      (nodeFactor n (-1) * nodeFactor n 0).eval *
        (fun t => rawLocal (A + 1) n false true (t - 1)) := by
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
  have ht' : 0 < t := ht
  simp only [Pi.mul_apply, eval_mul, nodeFactor, eval_pow, eval_sub, eval_X, eval_C]
  rw [rawLocal_expand _ _ _ _ _ (by omega)]
  simp only [Bool.false_eq_true, if_false]
  rw [denom_up 1 n (t - 1) (by norm_num; linarith only [ht']),
    denom_up 2 n (t - 1) (by norm_num; linarith only [ht'])]
  push_cast
  rw [show (A : ℝ) + 1 + (t - 1) = (A : ℝ) + t by ring,
    show (1 : ℝ) + (t - 1) = t by ring,
    show (2 : ℝ) + (t - 1) = t - -1 by ring]
  simp only [sub_zero]
  have hT : t ≠ 0 := (show 0 < t from ht).ne'
  have hU : t - (-1) ≠ 0 := by linarith only [ht']
  field_simp

private theorem localCenter_eventually {A : ℕ} (hA : 25 ≤ A) {n : ℕ} (hn : Odd n) :
    (fun t : ℝ => ((A : ℝ) + t) ^ ((n : ℝ) + 1 / 2)) =ᶠ[nhds (0 : ℝ)]
      (nodeFactor n (-1) * nodeFactor n 1).eval *
        (fun t => rawLocal A n true false (t - 0)) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
  simp only [Pi.mul_apply, eval_mul, nodeFactor, eval_pow, eval_sub, eval_X, eval_C, sub_zero]
  rw [rawLocal_expand _ _ _ _ _ (by omega)]
  simp only [if_true, Bool.not_false]
  rw [denom_up 1 n t (by norm_num; linarith only [ht.1]),
    denom_down 1 n t (by norm_num; exact ht.2)]
  push_cast
  have hEven : Even (n + 1) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k + 1, by omega⟩
  rw [show (1 : ℝ) - t = -(t - 1) by ring, show (1 : ℝ) + t = t - -1 by ring, neg_pow,
    hEven.neg_one_pow, one_mul]
  have hT : t - 1 ≠ 0 := by linarith only [ht.2]
  have hU : t - (-1) ≠ 0 := by linarith only [ht.1]
  field_simp

private theorem shiftedPower_smooth {A : ℝ} (hA : 25 ≤ A) (n k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ k (fun t : ℝ => (A + t) ^ ((n : ℝ) + 1 / 2)) x := by
  have hx' : 0 < A + x := by linarith only [hA, hx.1]
  have hBase : ContDiffAt ℝ k (fun t : ℝ => A + t) x := by fun_prop
  exact (Real.contDiffAt_rpow_const_of_ne hx'.ne').comp x hBase

private theorem shiftedPower_continuous {A : ℝ} (hA : 25 ≤ A) (n k : ℕ) :
    ContinuousOn (iteratedDeriv k (fun t : ℝ => (A + t) ^ ((n : ℝ) + 1 / 2))) (Icc (-1 : ℝ) 1) := by
  have hBase : Continuous (fun t : ℝ => A + t) := by fun_prop
  apply ContinuousOn.congr
    (continuousOn_const.mul (hBase.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (show 0 < A + x by linarith only [hA, hx.1])))))
  intro x hx
  exact iteratedDeriv_shift_pow (by linarith only [hA, hx.1]) k

private theorem normalized_local_sum {A : ℕ} (hA : 25 ≤ A) {n : ℕ} (hn : Odd n) :
    ∃ ξ ∈ Ioo (-1 : ℝ) 1,
      normalizedTaylor (fun t : ℝ => ((A : ℝ) + t) ^ ((n : ℝ) + 1 / 2)) (3 * n + 2) ξ =
        Real.sqrt (A - 1 : ℕ) * normalizedTaylor (localJet (A - 1) n false false) n 0 +
        Real.sqrt A * normalizedTaylor (localJet A n true false) n 0 +
        Real.sqrt (A + 1 : ℕ) * normalizedTaylor (localJet (A + 1) n false true) n 0 := by
  have hA' : (25 : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨ξ, hξ, hξ'⟩ := three_node_leading_derivative (a := (-1 : ℝ)) (b := 0) (c := 1)
    (by norm_num) (by norm_num) n
    (fun k _ x hx => shiftedPower_smooth hA' n k hx) (fun k _ => shiftedPower_continuous hA' n k)
    (rawLocal_smooth (A - 1) n false false (-1) (by omega))
    (rawLocal_smooth A n true false 0 (by omega))
    (rawLocal_smooth (A + 1) n false true 1 (by omega))
    (localLeft_eventually hA hn) (localCenter_eventually hA hn) (localRight_eventually n)
  exact ⟨ξ, hξ, by simpa only [normalized_rawLocal] using hξ'⟩

/-- Construct the signed integral Hermite coefficient datum in every H1 window. -/
theorem hermite_coefficient_datum : HermiteCoefficientDatum := by
  intro r n hr hn
  let R : ℝ := r
  let A : ℕ := r.toNat ^ 2
  let S : ℝ := 2 ^ (3 * n + 1)
  have hR : 11 ≤ R := by
    change 11 ≤ (r : ℝ)
    exact_mod_cast hr
  have hR₀ : 0 < R := by linarith
  have hCast : (A : ℝ) = R ^ 2 := by
    unfold A R
    rw [Nat.cast_pow, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  have hR2 : (121 : ℝ) ≤ R ^ 2 := by
    have hSq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 11) hR₀.le).2 hR
    norm_num at hSq
    exact hSq
  have hA' : (25 : ℝ) ≤ A := by rw [hCast]; linarith only [hR2]
  have hA : 25 ≤ A := by exact_mod_cast hA'
  have hAM : ((A - 1 : ℕ) : ℝ) = R ^ 2 - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ A), hCast]; norm_num
  have hAP : ((A + 1 : ℕ) : ℝ) = R ^ 2 + 1 := by push_cast; rw [hCast]
  obtain ⟨mQ, hQ⟩ := scaled_outer_jet_integer (A - 1) n (by omega) false
  obtain ⟨mC, hC⟩ := scaled_center_jet_integer A n (by omega)
  obtain ⟨mP, hP⟩ := scaled_outer_jet_integer (A + 1) n (by omega) true
  change (mQ : ℝ) = S * normalizedTaylor (localJet (A - 1) n false false) n 0 at hQ
  change (mC : ℝ) = S * normalizedTaylor (localJet A n true false) n 0 at hC
  change (mP : ℝ) = S * normalizedTaylor (localJet (A + 1) n false true) n 0 at hP
  have hAl := scale_mul_norm n (Real.sqrt (A + 1 : ℕ)) (alpha_local_eq hA n)
  have hBe := scale_mul_norm n (Real.sqrt (A - 1 : ℕ)) (Filter.EventuallyEq.of_eq (beta_local_eq hA n))
  have hSigns := outer_coefficients_signed hA' hn
  dsimp only at hSigns
  rw [hAl, hBe, hAP, hAM, hCast] at hSigns
  change 0 ≤ -S * _ / _ ∧ 0 ≤ S * _ / _ ∧ _ ≤ _ ∧ _ ≤ _ at hSigns
  have hSqrtP : Real.sqrt (R ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hSqrtQ : Real.sqrt (R ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 (by linarith only [hR2])).ne'
  have hPP : -S * (Real.sqrt (R ^ 2 + 1) * normalizedTaylor (localJet (A + 1) n false true) n 0) /
      Real.sqrt (R ^ 2 + 1) = -(mP : ℝ) := by
    rw [hP]
    field_simp
  have hQQ : S * (Real.sqrt (R ^ 2 - 1) * normalizedTaylor (localJet (A - 1) n false false) n 0) /
      Real.sqrt (R ^ 2 - 1) = (mQ : ℝ) := by
    rw [hQ]
    field_simp
  rw [hPP, hQQ] at hSigns
  obtain ⟨ξ, hξ, hEq⟩ := normalized_local_sum hA hn
  rw [hAM, hAP, hCast, Real.sqrt_sq hR₀.le] at hEq
  have hGap := ideal_gap_from_derivative hR hξ.1.le n
  change 0 < -S * normalizedTaylor (fun t : ℝ => (R ^ 2 + t) ^ ((n : ℝ) + 1 / 2)) (3 * n + 2) ξ ∧
    3 * (4 ^ n * R ^ (4 * n + 3)) *
      (-S * normalizedTaylor (fun t : ℝ => (R ^ 2 + t) ^ ((n : ℝ) + 1 / 2)) (3 * n + 2) ξ) ≤ 5 ^ n at hGap
  rw [hEq] at hGap
  have hMul :
      -S * (Real.sqrt (R ^ 2 - 1) * normalizedTaylor (localJet (A - 1) n false false) n 0 +
        R * normalizedTaylor (localJet A n true false) n 0 +
        Real.sqrt (R ^ 2 + 1) * normalizedTaylor (localJet (A + 1) n false true) n 0) =
      -(mP : ℝ) * Real.sqrt (R ^ 2 + 1) - (mQ : ℝ) * Real.sqrt (R ^ 2 - 1) - (mC : ℝ) * R := by
    rw [hP, hQ, hC]
    ring
  rw [hMul] at hGap
  refine ⟨-mP, mQ, mC, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hSigns.1
  · exact_mod_cast hSigns.2.1
  · have h := hSigns.2.2.1
    dsimp [R] at h
    exact_mod_cast h
  · have h := hSigns.2.2.2
    dsimp [R] at h
    exact_mod_cast h
  · simpa only [Int.cast_neg] using hGap

theorem exact_h1 : ∀ r x y u : ℤ, 11 ≤ r → 16 * r ^ 11 < x → 0 ≤ y → 0 ≤ u →
    y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 →
    u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5 →
    ∀ m l : ℕ, l < m → (44 * r ^ 2) ^ m * 40 ^ l ≤ (17 * r ^ 4) ^ l →
      (r * x) ^ (m - l) < (174 * r ^ 4) ^ m :=
  h1_from_odd_windows (odd_windows_from_coefficients hermite_coefficient_datum)

end OMAResearch.MO196609Hermite

theorem OMA.solution : OMA.R_mo_196609_R1_H2_R1.H1 := OMAResearch.MO196609Hermite.exact_h1
