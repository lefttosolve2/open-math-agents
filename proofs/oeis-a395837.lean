import OMAStatements.S_oeis_a395837

/-!
# Proof of OEIS A395837: every F(n, x) for n ≥ 2 has a negative coefficient

We prove by contradiction that if all coefficients of F are nonnegative, then:
1. Each coefficient is bounded by the corresponding Catalan number, so the radius of convergence R
   satisfies 1/4 ≤ R ≤ 1, and f(r) ∈ [1, 2], r * f(r)^2 ≤ 1 for all r ∈ [0, R).
2. The Jacobian factor A_r = 1 - 2 r f(r) + 2 n r^n f(r)^(2n-1) is bounded below uniformly by
   c_0 = (1/2)^(n+1) > 0 for all r ∈ (0, R).
3. Expanding F around r ∈ (0, R) gives shifted coefficients a_r(m) satisfying a uniform Catalan
   majorant a_r(m) ≤ B * C_{m-1} * L^m independent of r.
4. Choosing r close enough to R and h = 1 / (8 L) yields r + h > R with convergent power series
   at r + h, contradicting the definition of R.
-/

namespace OMA.S_oeis_a395837_Proof

open scoped BigOperators
open PowerSeries Finset

private lemma catalan_le_four_pow (k : ℕ) : catalan k ≤ 4 ^ k := by
  have h1 : catalan k ≤ Nat.centralBinom k := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_le_self _ _
  have h2 : Nat.centralBinom k ≤ 4 ^ k := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h3 : (2 * k).choose k ≤ 2 ^ (2 * k) := by
      rw [← Nat.sum_range_choose (2 * k)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    calc (2 * k).choose k ≤ 2 ^ (2 * k) := h3
      _ = (2 ^ 2) ^ k := by rw [pow_mul]
      _ = 4 ^ k := by norm_num
  exact h1.trans h2

private lemma catalan_mono_succ (k : ℕ) : catalan k ≤ catalan (k + 1) := by
  rw [catalan_succ']
  have hmem : (0, k) ∈ HasAntidiagonal.antidiagonal k := by simp
  calc catalan k = catalan 0 * catalan k := by simp [catalan_zero]
    _ ≤ ∑ p ∈ HasAntidiagonal.antidiagonal k, catalan p.1 * catalan p.2 :=
      Finset.single_le_sum (f := fun p : ℕ × ℕ => catalan p.1 * catalan p.2)
        (fun _ _ => Nat.zero_le _) hmem

private lemma coeff_mul_nonneg {A B : PowerSeries ℝ}
    (hA : ∀ k, 0 ≤ coeff k A) (hB : ∀ k, 0 ≤ coeff k B) (k : ℕ) :
    0 ≤ coeff k (A * B) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hA p.1) (hB p.2)

private lemma coeff_add_nonneg {A B : PowerSeries ℝ}
    (hA : ∀ k, 0 ≤ coeff k A) (hB : ∀ k, 0 ≤ coeff k B) (k : ℕ) :
    0 ≤ coeff k (A + B) := by
  rw [map_add]
  exact add_nonneg (hA k) (hB k)

private lemma coeff_pow_nonneg {A : PowerSeries ℝ}
    (hA : ∀ k, 0 ≤ coeff k A) (d : ℕ) : ∀ k, 0 ≤ coeff k (A ^ d) := by
  induction d with
  | zero =>
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk]
  | succ d ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg ih hA

private lemma coeff_X_nonneg (k : ℕ) : 0 ≤ coeff k (X : PowerSeries ℝ) := by
  by_cases hk : k = 1
  · subst hk; simp
  · simp [PowerSeries.coeff_X, hk]

private lemma coeff_C_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ coeff k (C a : PowerSeries ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp [ha]
  · simp [PowerSeries.coeff_C, hk]

private lemma coeff_mul_mono {A₁ A₂ B₁ B₂ : PowerSeries ℝ}
    (hA₂ : ∀ k, 0 ≤ coeff k A₂) (hB₁ : ∀ k, 0 ≤ coeff k B₁)
    (hA : ∀ k, coeff k A₁ ≤ coeff k A₂) (hB : ∀ k, coeff k B₁ ≤ coeff k B₂) (k : ℕ) :
    coeff k (A₁ * B₁) ≤ coeff k (A₂ * B₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_le_sum
  intro p _
  calc coeff p.1 A₁ * coeff p.2 B₁
      ≤ coeff p.1 A₂ * coeff p.2 B₁ := mul_le_mul_of_nonneg_right (hA p.1) (hB₁ p.2)
    _ ≤ coeff p.1 A₂ * coeff p.2 B₂ := mul_le_mul_of_nonneg_left (hB p.2) (hA₂ p.1)

private lemma coeff_pow_le_add_pow {A B : PowerSeries ℝ}
    (hA : ∀ k, 0 ≤ coeff k A) (hB : ∀ k, 0 ≤ coeff k B) (d : ℕ) :
    ∀ k, coeff k (A ^ d) ≤ coeff k ((A + B) ^ d) := by
  induction d with
  | zero => intro k; simp
  | succ d ih =>
    intro k
    rw [pow_succ, pow_succ]
    exact coeff_mul_mono
      (coeff_pow_nonneg (coeff_add_nonneg hA hB) d)
      hA ih (fun j => by rw [map_add]; linarith [hB j]) k

private lemma coeff_linear_le_add_pow {A B : PowerSeries ℝ}
    (hA : ∀ k, 0 ≤ coeff k A) (hB : ∀ k, 0 ≤ coeff k B) :
    ∀ d : ℕ, 1 ≤ d → ∀ k,
      coeff k (A ^ d + C (d : ℝ) * (A ^ (d - 1) * B)) ≤ coeff k ((A + B) ^ d) := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      intro k
      simp
    | succ d =>
      intro k
      have ih' := ih (by omega)
      have hAB : ∀ j, 0 ≤ coeff j (A + B) := coeff_add_nonneg hA hB
      have hstep : coeff k ((A ^ (d + 1) + C ((d + 1 : ℕ) : ℝ) * (A ^ d * B)) * (A + B))
          ≤ coeff k ((A + B) ^ (d + 1) * (A + B)) :=
        coeff_mul_mono (coeff_pow_nonneg hAB (d + 1)) hAB ih' (fun _ => le_rfl) k
      have hCd : C ((d + 2 : ℕ) : ℝ) = C ((d + 1 : ℕ) : ℝ) + (1 : PowerSeries ℝ) := by
        rw [show ((d + 2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 by push_cast; ring, map_add, map_one]
      have hexp : (A ^ (d + 1) + C ((d + 1 : ℕ) : ℝ) * (A ^ d * B)) * (A + B) =
          A ^ (d + 2) + C ((d + 2 : ℕ) : ℝ) * (A ^ (d + 1) * B) +
            C ((d + 1 : ℕ) : ℝ) * (A ^ d * B ^ 2) := by
        rw [hCd]
        ring
      have hrem_nonneg : 0 ≤ coeff k (C ((d + 1 : ℕ) : ℝ) * (A ^ d * B ^ 2)) :=
        coeff_mul_nonneg (coeff_C_nonneg (Nat.cast_nonneg _))
          (coeff_mul_nonneg (coeff_pow_nonneg hA d) (coeff_pow_nonneg hB 2)) k
      rw [pow_succ (A + B) (d + 1)]
      calc coeff k (A ^ (d + 2) + C ((d + 2 : ℕ) : ℝ) * (A ^ (d + 1) * B))
          ≤ coeff k (A ^ (d + 2) + C ((d + 2 : ℕ) : ℝ) * (A ^ (d + 1) * B) +
              C ((d + 1 : ℕ) : ℝ) * (A ^ d * B ^ 2)) := by
            rw [map_add (coeff k) (A ^ (d + 2) + C ((d + 2 : ℕ) : ℝ) * (A ^ (d + 1) * B))]
            linarith
        _ = coeff k ((A ^ (d + 1) + C ((d + 1 : ℕ) : ℝ) * (A ^ d * B)) * (A + B)) := by
            rw [hexp]
        _ ≤ coeff k ((A + B) ^ (d + 1) * (A + B)) := hstep

private lemma sum_antidiagonal_choose_mul (k m : ℕ) (A B : ℕ → ℝ) :
    ∑ p ∈ HasAntidiagonal.antidiagonal m, ∑ q ∈ HasAntidiagonal.antidiagonal k,
      ((q.1 + p.1).choose p.1 : ℝ) * ((q.2 + p.2).choose p.2 : ℝ) *
        A (q.1 + p.1) * B (q.2 + p.2) =
    ((k + m).choose m : ℝ) * ∑ s ∈ HasAntidiagonal.antidiagonal (k + m), A s.1 * B s.2 := by
  have hRHS : ((k + m).choose m : ℝ) * ∑ s ∈ HasAntidiagonal.antidiagonal (k + m), A s.1 * B s.2 =
      ∑ p ∈ HasAntidiagonal.antidiagonal m, ∑ s ∈ HasAntidiagonal.antidiagonal (k + m),
        ((s.1.choose p.1 : ℝ) * (s.2.choose p.2 : ℝ) * A s.1 * B s.2) := by
    rw [Finset.mul_sum]
    have h1 : ∀ s ∈ HasAntidiagonal.antidiagonal (k + m),
        ((k + m).choose m : ℝ) * (A s.1 * B s.2) =
        ∑ p ∈ HasAntidiagonal.antidiagonal m,
          ((s.1.choose p.1 : ℝ) * (s.2.choose p.2 : ℝ) * A s.1 * B s.2) := by
      intro s hs
      rw [HasAntidiagonal.mem_antidiagonal] at hs
      have hv : (k + m).choose m =
          ∑ p ∈ HasAntidiagonal.antidiagonal m, s.1.choose p.1 * s.2.choose p.2 := by
        rw [← hs, Nat.add_choose_eq]
      rw [hv, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hRHS]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  refine Finset.sum_of_injOn (fun q : ℕ × ℕ => (q.1 + p.1, q.2 + p.2))
    (fun q₁ _ q₂ _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega))
    (fun q hq => by
      rw [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal] at hq ⊢
      dsimp only
      omega)
    (fun s hs hnot => by
      rw [HasAntidiagonal.mem_antidiagonal] at hs
      by_cases h1 : p.1 ≤ s.1 ∧ p.2 ≤ s.2
      · exfalso
        apply hnot
        refine ⟨(s.1 - p.1, s.2 - p.2), ?_, ?_⟩
        · rw [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal]; dsimp only; omega
        · ext <;> dsimp <;> omega
      · push Not at h1
        by_cases hlt1 : s.1 < p.1
        · simp [Nat.choose_eq_zero_of_lt hlt1]
        · have hlt2 : s.2 < p.2 := by omega
          simp [Nat.choose_eq_zero_of_lt hlt2])
    (fun q _ => rfl)

private def IsShiftable (r : ℝ) (A : PowerSeries ℝ) : Prop :=
  (∀ k, 0 ≤ coeff k A) ∧
    ∀ m, Summable (fun k => ((k + m).choose m : ℝ) * coeff (k + m) A * r ^ k)

private noncomputable def shift (r : ℝ) (A : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => ∑' k, ((k + m).choose m : ℝ) * coeff (k + m) A * r ^ k

private lemma coeff_shift (r : ℝ) (A : PowerSeries ℝ) (m : ℕ) :
    coeff m (shift r A) = ∑' k, ((k + m).choose m : ℝ) * coeff (k + m) A * r ^ k := by
  simp [shift]

private lemma isShiftable_one (r : ℝ) : IsShiftable r 1 := by
  refine ⟨fun k => ?_, fun m => ?_⟩
  · by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk]
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    simp only [Finset.mem_singleton] at hk
    have hkm : k + m ≠ 0 := by omega
    rw [PowerSeries.coeff_one, if_neg hkm]
    ring

private lemma shift_one (r : ℝ) : shift r 1 = 1 := by
  ext m
  rw [coeff_shift]
  by_cases hm : m = 0
  · subst hm
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      rw [Nat.add_zero, PowerSeries.coeff_one, if_neg hk]
      ring
  · have hzero : (fun k => ((k + m).choose m : ℝ) * coeff (k + m) (1 : PowerSeries ℝ) * r ^ k) =
        fun _ => 0 := by
      ext k
      have hkm : k + m ≠ 0 := by omega
      rw [PowerSeries.coeff_one, if_neg hkm]
      ring
    rw [hzero, tsum_zero, PowerSeries.coeff_one, if_neg hm]

private lemma isShiftable_X (r : ℝ) : IsShiftable r X := by
  refine ⟨coeff_X_nonneg, fun m => ?_⟩
  refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hkm : k + m ≠ 1 := by omega
  rw [PowerSeries.coeff_X, if_neg hkm]
  ring

private lemma shift_X (r : ℝ) : shift r X = C r + X := by
  ext m
  rw [coeff_shift, map_add]
  rcases m with _ | _ | m
  · rw [tsum_eq_single 1]
    · simp
    · intro k hk
      rw [Nat.add_zero, PowerSeries.coeff_X, if_neg hk]
      ring
  · rw [tsum_eq_single 0]
    · simp
    · intro k hk
      have hkm : k + 1 ≠ 1 := by omega
      rw [PowerSeries.coeff_X, if_neg hkm]
      ring
  · have hzero : (fun k => ((k + (m + 2)).choose (m + 2) : ℝ) *
        coeff (k + (m + 2)) (X : PowerSeries ℝ) * r ^ k) = fun _ => 0 := by
      ext k
      have hkm : k + (m + 2) ≠ 1 := by omega
      rw [PowerSeries.coeff_X, if_neg hkm]
      ring
    rw [hzero, tsum_zero]
    simp [PowerSeries.coeff_X]

private lemma isShiftable_add {r : ℝ} {A B : PowerSeries ℝ}
    (hA : IsShiftable r A) (hB : IsShiftable r B) :
    IsShiftable r (A + B) := by
  refine ⟨coeff_add_nonneg hA.1 hB.1, fun m => ?_⟩
  have h := (hA.2 m).add (hB.2 m)
  refine h.congr fun k => ?_
  rw [map_add]
  ring

private lemma shift_add {r : ℝ} {A B : PowerSeries ℝ}
    (hA : IsShiftable r A) (hB : IsShiftable r B) :
    shift r (A + B) = shift r A + shift r B := by
  ext m
  rw [coeff_shift, map_add, coeff_shift, coeff_shift, ← (hA.2 m).tsum_add (hB.2 m)]
  congr 1
  ext k
  rw [map_add]
  ring

private lemma hasSum_cauchy_product {f g : ℕ → ℝ}
    (hf : Summable (fun k => ‖f k‖)) (hg : Summable (fun k => ‖g k‖)) :
    HasSum (fun k => ∑ q ∈ HasAntidiagonal.antidiagonal k, f q.1 * g q.2)
      ((∑' k, f k) * (∑' k, g k)) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm.hasSum

private lemma isShiftable_mul_and_shift {r : ℝ} (hr : 0 ≤ r) {A B : PowerSeries ℝ}
    (hA : IsShiftable r A) (hB : IsShiftable r B) :
    IsShiftable r (A * B) ∧ shift r (A * B) = shift r A * shift r B := by
  have hterm : ∀ m, HasSum
      (fun k => ((k + m).choose m : ℝ) * coeff (k + m) (A * B) * r ^ k)
      (coeff m (shift r A * shift r B)) := by
    intro m
    rw [PowerSeries.coeff_mul]
    have hp : ∀ p ∈ HasAntidiagonal.antidiagonal m, HasSum
        (fun k => ∑ q ∈ HasAntidiagonal.antidiagonal k,
          (((q.1 + p.1).choose p.1 : ℝ) * coeff (q.1 + p.1) A * r ^ q.1) *
          (((q.2 + p.2).choose p.2 : ℝ) * coeff (q.2 + p.2) B * r ^ q.2))
        (coeff p.1 (shift r A) * coeff p.2 (shift r B)) := by
      intro p _
      rw [coeff_shift, coeff_shift]
      let f₁ : ℕ → ℝ := fun k => ((k + p.1).choose p.1 : ℝ) * coeff (k + p.1) A * r ^ k
      let f₂ : ℕ → ℝ := fun k => ((k + p.2).choose p.2 : ℝ) * coeff (k + p.2) B * r ^ k
      have hAn : Summable (fun k => ‖f₁ k‖) := by
        refine (hA.2 p.1).congr fun k => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA.1 _)) (pow_nonneg hr _))]
      have hBn : Summable (fun k => ‖f₂ k‖) := by
        refine (hB.2 p.2).congr fun k => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB.1 _)) (pow_nonneg hr _))]
      exact hasSum_cauchy_product (f := f₁) (g := f₂) hAn hBn
    have hsum := hasSum_sum hp
    refine hsum.congr_fun fun k => ?_
    have hk1 : ∑ p ∈ HasAntidiagonal.antidiagonal m, ∑ q ∈ HasAntidiagonal.antidiagonal k,
        (((q.1 + p.1).choose p.1 : ℝ) * coeff (q.1 + p.1) A * r ^ q.1) *
        (((q.2 + p.2).choose p.2 : ℝ) * coeff (q.2 + p.2) B * r ^ q.2) =
        (∑ p ∈ HasAntidiagonal.antidiagonal m, ∑ q ∈ HasAntidiagonal.antidiagonal k,
          ((q.1 + p.1).choose p.1 : ℝ) * ((q.2 + p.2).choose p.2 : ℝ) *
            coeff (q.1 + p.1) A * coeff (q.2 + p.2) B) * r ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      rw [← hq, pow_add]
      ring
    rw [hk1, sum_antidiagonal_choose_mul k m (fun i => coeff i A) (fun i => coeff i B),
      PowerSeries.coeff_mul]
  refine ⟨⟨coeff_mul_nonneg hA.1 hB.1, fun m => (hterm m).summable⟩, ?_⟩
  ext m
  rw [coeff_shift, (hterm m).tsum_eq]

private lemma isShiftable_pow_and_shift {r : ℝ} (hr : 0 ≤ r) {A : PowerSeries ℝ}
    (hA : IsShiftable r A) (d : ℕ) :
    IsShiftable r (A ^ d) ∧ shift r (A ^ d) = (shift r A) ^ d := by
  induction d with
  | zero =>
    simp [isShiftable_one, shift_one]
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have hm := isShiftable_mul_and_shift hr ih.1 hA
    exact ⟨hm.1, by rw [hm.2, ih.2]⟩

private lemma summable_eval_pow {G : PowerSeries ℝ} {x : ℝ}
    (hG : ∀ k, 0 ≤ coeff k G) (hx : 0 ≤ x)
    (hsum : Summable (fun k => coeff k G * x ^ k)) (d : ℕ) :
    HasSum (fun k => coeff k (G ^ d) * x ^ k) ((∑' k, coeff k G * x ^ k) ^ d) := by
  induction d with
  | zero =>
    simp only [pow_zero]
    have h0 : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    refine h0.congr_fun fun k => ?_
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk]
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have h1 : Summable (fun k => ‖coeff k (G ^ d) * x ^ k‖) := by
      refine ih.summable.congr fun k => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (coeff_pow_nonneg hG d k) (pow_nonneg hx k))]
    have h2 : Summable (fun k => ‖coeff k G * x ^ k‖) := by
      refine hsum.congr fun k => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hG k) (pow_nonneg hx k))]
    have hmul := hasSum_cauchy_product h1 h2
    rw [ih.tsum_eq] at hmul
    refine hmul.congr_fun fun k => ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring

private lemma hasSum_X_pow_mul {H : PowerSeries ℝ} {x s : ℝ} (d : ℕ)
    (hH : HasSum (fun k => coeff k H * x ^ k) s) :
    HasSum (fun k => coeff k (X ^ d * H) * x ^ k) (x ^ d * s) := by
  have h1 : HasSum (fun k => x ^ d * (coeff k H * x ^ k)) (x ^ d * s) := hH.mul_left (x ^ d)
  let g : ℕ → ℝ := fun k => if d ≤ k then coeff (k - d) H * x ^ k else 0
  have hsum0 : ∑ i ∈ Finset.range d, g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [g, Nat.not_le.mpr hi]
  have h2 : HasSum g (x ^ d * s) := by
    rw [show x ^ d * s = x ^ d * s + ∑ i ∈ Finset.range d, g i by rw [hsum0, add_zero]]
    rw [← hasSum_nat_add_iff d]
    refine h1.congr_fun fun k => ?_
    have hd : d ≤ k + d := Nat.le_add_left d k
    simp only [g, hd, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  refine h2.congr_fun fun k => ?_
  by_cases hk : d ≤ k
  · simp [g, hk, PowerSeries.coeff_X_pow_mul']
  · simp [g, hk, PowerSeries.coeff_X_pow_mul']

end OMA.S_oeis_a395837_Proof

open scoped BigOperators
open PowerSeries Finset OMA.S_oeis_a395837_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395837.main := by
  intro n hn F hF
  by_contra hneg
  push Not at hneg
  have hFeq : F + X ^ n * F ^ (2 * n) = 1 + X * F ^ 2 := eq_sub_iff_add_eq.mp hF
  let G : PowerSeries ℝ := F.map (Int.castRingHom ℝ)
  have hGeq : G + X ^ n * G ^ (2 * n) = 1 + X * G ^ 2 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℝ)) hFeq
    simpa [G] using h
  let c : ℕ → ℝ := fun k => coeff k G
  have hc_nonneg : ∀ k, 0 ≤ c k := by
    intro k
    change 0 ≤ coeff k (F.map (Int.castRingHom ℝ))
    rw [PowerSeries.coeff_map]
    simp only [Int.coe_castRingHom]
    exact_mod_cast hneg k
  have hc0 : c 0 = 1 := by
    have h0 := congrArg (coeff 0) hGeq
    have hn0 : n ≠ 0 := by omega
    simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hn0, zero_mul, add_zero, map_one] at h0
    simpa [c, PowerSeries.coeff_zero_eq_constantCoeff] using h0
  -- Step 1: Catalan upper bound c k ≤ (catalan k : ℝ) ≤ 4 ^ k
  have hc_cat : ∀ k, c k ≤ (catalan k : ℝ) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases k with _ | k
      · rw [hc0, catalan_zero]; norm_num
      · have hle : c (k + 1) ≤ coeff (k + 1) (1 + X * G ^ 2) := by
          have heq := congrArg (coeff (k + 1)) hGeq
          rw [map_add] at heq
          have hnonneg : 0 ≤ coeff (k + 1) (X ^ n * G ^ (2 * n)) :=
            coeff_mul_nonneg (coeff_pow_nonneg coeff_X_nonneg n)
              (coeff_pow_nonneg hc_nonneg (2 * n)) (k + 1)
          linarith
        have hrhs : coeff (k + 1) (1 + X * G ^ 2) =
            ∑ p ∈ HasAntidiagonal.antidiagonal k, c p.1 * c p.2 := by
          rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
            PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
        rw [hrhs] at hle
        rw [catalan_succ', Nat.cast_sum]
        refine hle.trans (Finset.sum_le_sum fun p hp => ?_)
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        push_cast
        exact mul_le_mul (ih p.1 (by omega)) (ih p.2 (by omega))
          (hc_nonneg p.2) (Nat.cast_nonneg _)
  have hc_pow : ∀ k, c k ≤ (4 : ℝ) ^ k := fun k =>
    (hc_cat k).trans (by exact_mod_cast catalan_le_four_pow k)
  -- Step 2: Radius of convergence R ∈ [1/4, 1]
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ Summable (fun k => c k * x ^ k)}
  have hS_sub : ∀ x : ℝ, 0 ≤ x → x < 1 / 4 → x ∈ S := by
    intro x hx0 hx4
    refine ⟨hx0, ?_⟩
    have hgeom : Summable (fun k : ℕ => (4 * x) ^ k) :=
      summable_geometric_of_lt_one (by linarith) (by linarith)
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hc_nonneg k) (pow_nonneg hx0 k))
      (fun k => ?_) hgeom
    calc c k * x ^ k ≤ (4 : ℝ) ^ k * x ^ k :=
          mul_le_mul_of_nonneg_right (hc_pow k) (pow_nonneg hx0 k)
      _ = (4 * x) ^ k := by rw [mul_pow]
  have hS_nonempty : S.Nonempty := ⟨0, hS_sub 0 le_rfl (by norm_num)⟩
  let f : ℝ → ℝ := fun x => ∑' k, c k * x ^ k
  have hf_eq : ∀ x ∈ S, f x + x ^ n * (f x) ^ (2 * n) = 1 + x * (f x) ^ 2 := by
    intro x ⟨hx0, hxsum⟩
    have hL1 : HasSum (fun k => c k * x ^ k) (f x) := hxsum.hasSum
    have hL2 : HasSum (fun k => coeff k (X ^ n * G ^ (2 * n)) * x ^ k)
        (x ^ n * (f x) ^ (2 * n)) :=
      hasSum_X_pow_mul n (summable_eval_pow hc_nonneg hx0 hxsum (2 * n))
    have hR1 : HasSum (fun k => coeff k (1 : PowerSeries ℝ) * x ^ k) 1 := by
      have h0 : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
      refine h0.congr_fun fun k => ?_
      by_cases hk : k = 0
      · subst hk; simp
      · simp [PowerSeries.coeff_one, hk]
    have hR2 : HasSum (fun k => coeff k (X * G ^ 2) * x ^ k) (x * (f x) ^ 2) := by
      have h := hasSum_X_pow_mul 1 (summable_eval_pow hc_nonneg hx0 hxsum 2)
      simpa [pow_one] using h
    have hLHS := hL1.add hL2
    have hRHS := hR1.add hR2
    have hfun : (fun k => c k * x ^ k + coeff k (X ^ n * G ^ (2 * n)) * x ^ k) =
        (fun k => coeff k (1 : PowerSeries ℝ) * x ^ k + coeff k (X * G ^ 2) * x ^ k) := by
      ext k
      have heq := congrArg (coeff k) hGeq
      rw [map_add, map_add] at heq
      change coeff k G * x ^ k + coeff k (X ^ n * G ^ (2 * n)) * x ^ k =
        coeff k (1 : PowerSeries ℝ) * x ^ k + coeff k (X * G ^ 2) * x ^ k
      rw [← add_mul, ← add_mul, heq]
    rw [hfun] at hLHS
    exact hLHS.unique hRHS
  have hf_bounds : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ 2 ∧ x * (f x) ^ 2 ≤ 1 ∧ x ≤ 1 := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hf1 : 1 ≤ f x := by
      have h0 : c 0 * x ^ 0 ≤ f x :=
        hx.2.le_tsum 0 (fun k _ => mul_nonneg (hc_nonneg k) (pow_nonneg hx0 k))
      simpa [hc0] using h0
    set y : ℝ := x * (f x) ^ 2
    have hy0 : 0 ≤ y := mul_nonneg hx0 (sq_nonneg _)
    have heq : f x = 1 + y - y ^ n := by
      have h := hf_eq x hx
      have hyn : x ^ n * (f x) ^ (2 * n) = y ^ n := by
        dsimp only [y]
        rw [mul_pow, ← pow_mul, mul_comm 2 n]
      linarith
    have hy1 : y ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hyn : y ^ 2 ≤ y ^ n := pow_le_pow_right₀ hgt.le hn
      have hy2 : y < y ^ 2 := by nlinarith
      linarith
    have hf2 : f x ≤ 2 := by
      have hyn0 : 0 ≤ y ^ n := pow_nonneg hy0 n
      linarith
    have hx1 : x ≤ 1 := by
      have hf2' : 1 ≤ (f x) ^ 2 := by nlinarith
      nlinarith
    exact ⟨hf1, hf2, hy1, hx1⟩
  have hS_bdd : BddAbove S := ⟨1, fun x hx => (hf_bounds x hx).2.2.2⟩
  let R : ℝ := sSup S
  have hR_ge : 1 / 4 ≤ R := by
    by_contra hlt
    push Not at hlt
    have hmid : (R + 1 / 4) / 2 ∈ S := hS_sub _ (by
      have h0 : (0 : ℝ) ≤ R := le_csSup hS_bdd (hS_sub 0 le_rfl (by norm_num))
      linarith) (by linarith)
    have hle : (R + 1 / 4) / 2 ≤ R := le_csSup hS_bdd hmid
    linarith
  have hR_le : R ≤ 1 := csSup_le hS_nonempty (fun x hx => (hf_bounds x hx).2.2.2)
  have hmem_S : ∀ r : ℝ, 0 ≤ r → r < R → r ∈ S := by
    intro r hr0 hrR
    obtain ⟨x, hxS, hrx⟩ := exists_lt_of_lt_csSup hS_nonempty hrR
    refine ⟨hr0, Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hc_nonneg k) (pow_nonneg hr0 k))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrx.le k) (hc_nonneg k))
      hxS.2⟩
  -- Step 3: Uniform lower bound c0 on A_r
  let c0 : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hc0_pos : 0 < c0 := by positivity
  have hc0_le_one : c0 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let B : ℝ := c0 / 4
  let L : ℝ := 16 / c0 ^ 2
  have hB_pos : 0 < B := by positivity
  have hL_pos : 0 < L := by positivity
  have hL_ge_one : 1 ≤ L := by
    dsimp only [L]
    rw [le_div_iff₀ (sq_pos_of_pos hc0_pos)]
    nlinarith
  have hAr_bound : ∀ r : ℝ, 0 < r → r < R →
      c0 ≤ 1 - 2 * r * f r + 2 * (n : ℝ) * r ^ n * (f r) ^ (2 * n - 1) := by
    intro r hr0 hrR
    have hrS : r ∈ S := hmem_S r hr0.le hrR
    obtain ⟨hf1, hf2, hy1, _⟩ := hf_bounds r hrS
    set fr := f r
    set yr := r * fr ^ 2
    have hy0 : 0 ≤ yr := mul_nonneg hr0.le (sq_nonneg _)
    have hfr_eq : fr = 1 + yr - yr ^ n := by
      have h := hf_eq r hrS
      have hyn : r ^ n * fr ^ (2 * n) = yr ^ n := by
        dsimp only [yr]
        rw [mul_pow, ← pow_mul, mul_comm 2 n]
      linarith
    have hprod : fr * (1 - 2 * r * fr + 2 * (n : ℝ) * r ^ n * fr ^ (2 * n - 1)) =
        1 - yr + (2 * (n : ℝ) - 1) * yr ^ n := by
      have hpow : fr * fr ^ (2 * n - 1) = fr ^ (2 * n) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hyn : r ^ n * fr ^ (2 * n) = yr ^ n := by
        dsimp only [yr]
        rw [mul_pow, ← pow_mul, mul_comm 2 n]
      have hstep1 : fr * (1 - 2 * r * fr + 2 * (n : ℝ) * r ^ n * fr ^ (2 * n - 1)) =
          fr - 2 * yr + 2 * (n : ℝ) * yr ^ n := by
        calc fr * (1 - 2 * r * fr + 2 * (n : ℝ) * r ^ n * fr ^ (2 * n - 1))
            = fr - 2 * (r * fr ^ 2) + 2 * (n : ℝ) * (r ^ n * (fr * fr ^ (2 * n - 1))) := by ring
          _ = fr - 2 * yr + 2 * (n : ℝ) * yr ^ n := by rw [hpow, hyn]
      rw [hstep1, hfr_eq]
      ring
    have hge_half : (1 / 2 : ℝ) ^ n ≤ 1 - yr + (2 * (n : ℝ) - 1) * yr ^ n := by
      have h2n1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      by_cases hyh : yr ≤ 1 / 2
      · have h1 : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
          have : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          simpa using this
        have h2 : 0 ≤ (2 * (n : ℝ) - 1) * yr ^ n := mul_nonneg (by linarith) (pow_nonneg hy0 n)
        linarith
      · push Not at hyh
        have h1 : (1 / 2 : ℝ) ^ n ≤ yr ^ n := pow_le_pow_left₀ (by norm_num) hyh.le n
        have h2 : yr ^ n ≤ (2 * (n : ℝ) - 1) * yr ^ n :=
          le_mul_of_one_le_left (pow_nonneg hy0 n) h2n1
        linarith
    have hfr_pos : 0 < fr := by linarith
    have hstep : fr * c0 ≤ fr * (1 - 2 * r * fr + 2 * (n : ℝ) * r ^ n * fr ^ (2 * n - 1)) := by
      rw [hprod]
      calc fr * c0 ≤ 2 * ((1 / 2 : ℝ) ^ (n + 1)) := by
            dsimp only [c0]; exact mul_le_mul_of_nonneg_right hf2 (by positivity)
        _ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
        _ ≤ 1 - yr + (2 * (n : ℝ) - 1) * yr ^ n := hge_half
    exact le_of_mul_le_mul_left hstep hfr_pos
  -- Step 4: Shifted coefficients and uniform Cauchy majorant
  have hG_shiftable : ∀ r : ℝ, 0 < r → r < R → IsShiftable r G := by
    intro r hr0 hrR
    refine ⟨hc_nonneg, fun m => ?_⟩
    set r' : ℝ := (r + R) / 2
    have hrr' : r < r' := by dsimp only [r']; linarith
    have hr'R : r' < R := by dsimp only [r']; linarith
    have hr'0 : 0 < r' := by linarith
    have hr'S : r' ∈ S := hmem_S r' hr'0.le hr'R
    have hcbdd : ∀ j, c j * r' ^ j ≤ 2 := fun j =>
      (hr'S.2.le_tsum j (fun i _ => mul_nonneg (hc_nonneg i) (pow_nonneg hr'0.le i))).trans
        (hf_bounds r' hr'S).2.1
    set t : ℝ := (r' - r) / (2 * r)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    set q : ℝ := (1 + t) * (r / r')
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      have : q = (r' + r) / (2 * r') := by
        dsimp only [q, t]
        field_simp
        ring
      rw [this, div_lt_one (by linarith)]
      linarith
    have hgeom : Summable (fun k : ℕ => ((2 / r' ^ m) * ((1 + t) ^ m / t ^ m)) * q ^ k) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc_nonneg _)) (pow_nonneg hr0.le k))
      (fun k => ?_) hgeom
    have hbin : ((k + m).choose m : ℝ) * t ^ m ≤ (1 + t) ^ (k + m) := by
      rw [add_pow]
      have hle := Finset.single_le_sum
        (f := fun i => (1 : ℝ) ^ i * t ^ (k + m - i) * ((k + m).choose i : ℝ))
        (fun i _ => by positivity)
        (show k ∈ Finset.range (k + m + 1) from Finset.mem_range.mpr (by omega))
      simp only [one_pow, one_mul, Nat.add_sub_cancel_left] at hle ⊢
      have hsym : (k + m).choose k = (k + m).choose m := by
        rw [← Nat.choose_symm_add]
      rw [hsym] at hle
      linarith
    have hchoose : ((k + m).choose m : ℝ) ≤ ((1 + t) ^ m / t ^ m) * (1 + t) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht0 m)]
      rw [← pow_add, add_comm m k]
      exact hbin
    have hcr : c (k + m) * r ^ k ≤ (2 / r' ^ m) * (r / r') ^ k := by
      have h1 : c (k + m) * r' ^ (k + m) ≤ 2 := hcbdd (k + m)
      have hr'km : 0 < r' ^ (k + m) := pow_pos hr'0 (k + m)
      have hc_le : c (k + m) ≤ 2 / r' ^ (k + m) := (le_div_iff₀ hr'km).mpr h1
      calc c (k + m) * r ^ k ≤ (2 / r' ^ (k + m)) * r ^ k :=
            mul_le_mul_of_nonneg_right hc_le (pow_nonneg hr0.le k)
        _ = (2 / (r' ^ k * r' ^ m)) * r ^ k := by rw [pow_add]
        _ = (2 / r' ^ m) * (r ^ k / r' ^ k) := by ring
        _ = (2 / r' ^ m) * (r / r') ^ k := by rw [← div_pow]
    calc ((k + m).choose m : ℝ) * c (k + m) * r ^ k
        = ((k + m).choose m : ℝ) * (c (k + m) * r ^ k) := by ring
      _ ≤ (((1 + t) ^ m / t ^ m) * (1 + t) ^ k) * ((2 / r' ^ m) * (r / r') ^ k) :=
          mul_le_mul hchoose hcr (mul_nonneg (hc_nonneg _) (pow_nonneg hr0.le k)) (by positivity)
      _ = ((2 / r' ^ m) * ((1 + t) ^ m / t ^ m)) * q ^ k := by
          dsimp only [q]; rw [mul_pow]; ring
  have ha_bound : ∀ r : ℝ, 0 < r → r < R → ∀ m : ℕ, 1 ≤ m →
      coeff m (shift r G) ≤ B * (catalan (m - 1) : ℝ) * L ^ m := by
    intro r hr0 hrR
    have hrS : r ∈ S := hmem_S r hr0.le hrR
    obtain ⟨hf1, hf2, _, hr1⟩ := hf_bounds r hrS
    have hGs : IsShiftable r G := hG_shiftable r hr0 hrR
    set Gr := shift r G
    set fr := f r
    have hGr0 : coeff 0 Gr = fr := by
      simp only [Gr, coeff_shift, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rfl
    have hGr_nonneg : ∀ m, 0 ≤ coeff m Gr := fun m => by
      rw [coeff_shift]
      exact tsum_nonneg fun k =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc_nonneg _)) (pow_nonneg hr0.le k)
    -- Functional equation for Gr
    have hGreq : Gr + (C r + X) ^ n * Gr ^ (2 * n) = 1 + (C r + X) * Gr ^ 2 := by
      have hX := isShiftable_X r
      have h1 := isShiftable_one r
      have hXn := isShiftable_pow_and_shift hr0.le hX n
      have hG2n := isShiftable_pow_and_shift hr0.le hGs (2 * n)
      have hG2 := isShiftable_pow_and_shift hr0.le hGs 2
      have hLHS_mul := isShiftable_mul_and_shift hr0.le hXn.1 hG2n.1
      have hRHS_mul := isShiftable_mul_and_shift hr0.le hX hG2.1
      have hsh := congrArg (shift r) hGeq
      rw [shift_add hGs hLHS_mul.1, shift_add h1 hRHS_mul.1,
        hLHS_mul.2, hRHS_mul.2, hXn.2, hG2n.2, hG2.2, shift_X, shift_one] at hsh
      exact hsh
    set Δ : PowerSeries ℝ := Gr - C fr
    have hΔ0 : coeff 0 Δ = 0 := by
      simp only [Δ, map_sub, PowerSeries.coeff_C, ↓reduceIte, hGr0, sub_self]
    have hΔm : ∀ m, 1 ≤ m → coeff m Δ = coeff m Gr := by
      intro m hm
      have hm0 : m ≠ 0 := by omega
      simp [Δ, PowerSeries.coeff_C, hm0]
    have hΔ_nonneg : ∀ m, 0 ≤ coeff m Δ := by
      intro m
      rcases m with _ | m
      · rw [hΔ0]
      · rw [hΔm (m + 1) (by omega)]; exact hGr_nonneg _
    have hGr_eq : Gr = C fr + Δ := by simp [Δ]
    -- Key coefficient inequality for m ≥ 1
    have hAr : c0 ≤ 1 - 2 * r * fr + 2 * (n : ℝ) * r ^ n * fr ^ (2 * n - 1) :=
      hAr_bound r hr0 hrR
    have hcoeff_ineq : ∀ m, 1 ≤ m →
        c0 * coeff m Gr ≤ r * coeff m (Δ ^ 2) + coeff (m - 1) ((C fr + Δ) ^ 2) := by
      intro m hm
      have hm0 : m ≠ 0 := by omega
      have h1 : ∀ k, coeff k ((C r) ^ n) ≤ coeff k ((C r + X) ^ n) :=
        coeff_pow_le_add_pow (coeff_C_nonneg hr0.le) coeff_X_nonneg n
      have h2 : ∀ k, coeff k ((C fr) ^ (2 * n) + C ((2 * n : ℕ) : ℝ) * ((C fr) ^ (2 * n - 1) * Δ)) ≤
          coeff k ((C fr + Δ) ^ (2 * n)) :=
        coeff_linear_le_add_pow (coeff_C_nonneg (by linarith)) hΔ_nonneg (2 * n) (by omega)
      have h2_nonneg : ∀ k, 0 ≤ coeff k ((C fr) ^ (2 * n) +
          C ((2 * n : ℕ) : ℝ) * ((C fr) ^ (2 * n - 1) * Δ)) :=
        coeff_add_nonneg (coeff_pow_nonneg (coeff_C_nonneg (by linarith)) (2 * n))
          (coeff_mul_nonneg (coeff_C_nonneg (Nat.cast_nonneg _))
            (coeff_mul_nonneg (coeff_pow_nonneg (coeff_C_nonneg (by linarith)) (2 * n - 1))
              hΔ_nonneg))
      have hprod_le : coeff m ((C r) ^ n * ((C fr) ^ (2 * n) +
            C ((2 * n : ℕ) : ℝ) * ((C fr) ^ (2 * n - 1) * Δ))) ≤
          coeff m ((C r + X) ^ n * Gr ^ (2 * n)) := by
        rw [hGr_eq]
        exact coeff_mul_mono (coeff_pow_nonneg (coeff_add_nonneg (coeff_C_nonneg hr0.le) coeff_X_nonneg) n)
          h2_nonneg h1 h2 m
      have hLHS_simp : coeff m ((C r) ^ n * ((C fr) ^ (2 * n) +
            C ((2 * n : ℕ) : ℝ) * ((C fr) ^ (2 * n - 1) * Δ))) =
          2 * (n : ℝ) * r ^ n * fr ^ (2 * n - 1) * coeff m Gr := by
        rw [mul_add, map_add, ← map_pow, ← map_pow, ← map_pow, ← map_mul,
          PowerSeries.coeff_C, if_neg hm0, zero_add,
          show C (r ^ n) * (C ((2 * n : ℕ) : ℝ) * (C (fr ^ (2 * n - 1)) * Δ)) =
            C (r ^ n * ((2 * n : ℕ) : ℝ) * fr ^ (2 * n - 1)) * Δ by
            simp only [map_mul]; ring,
          PowerSeries.coeff_C_mul, hΔm m hm]
        push_cast
        ring
      have hRHS_simp : coeff m (1 + (C r + X) * Gr ^ 2) =
          2 * r * fr * coeff m Gr + r * coeff m (Δ ^ 2) + coeff (m - 1) ((C fr + Δ) ^ 2) := by
        have hdecomp : 1 + (C r + X) * Gr ^ 2 =
            (1 + C (r * fr ^ 2)) + C (2 * r * fr) * Δ + C r * Δ ^ 2 + X * (C fr + Δ) ^ 2 := by
          rw [hGr_eq]
          have hC1 : C (r * fr ^ 2) = C r * (C fr) ^ 2 := by simp [map_mul, map_pow]
          have hC2 : C (2 * r * fr) = 2 * C r * C fr := by simp [map_mul, map_ofNat]
          rw [hC1, hC2]
          ring
        rw [hdecomp, map_add, map_add, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C,
          if_neg hm0, if_neg hm0, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hΔm m hm]
        have hXm : coeff m (X * (C fr + Δ) ^ 2) = coeff (m - 1) ((C fr + Δ) ^ 2) := by
          rcases m with _ | m
          · omega
          · simp [PowerSeries.coeff_succ_X_mul]
        rw [hXm]
        ring
      have hmeq := congrArg (coeff m) hGreq
      rw [map_add] at hmeq
      rw [hLHS_simp] at hprod_le
      rw [hRHS_simp] at hmeq
      have hAr_mul : (1 - 2 * r * fr + 2 * (n : ℝ) * r ^ n * fr ^ (2 * n - 1)) * coeff m Gr ≤
          r * coeff m (Δ ^ 2) + coeff (m - 1) ((C fr + Δ) ^ 2) := by linarith
      calc c0 * coeff m Gr
          ≤ (1 - 2 * r * fr + 2 * (n : ℝ) * r ^ n * fr ^ (2 * n - 1)) * coeff m Gr :=
            mul_le_mul_of_nonneg_right hAr (hGr_nonneg m)
        _ ≤ r * coeff m (Δ ^ 2) + coeff (m - 1) ((C fr + Δ) ^ 2) := hAr_mul
    -- Strong induction on m ≥ 1
    intro m hm
    induction m using Nat.strongRecOn with
    | ind m ih =>
      have hΔ2_bound : ∀ k, 2 ≤ k → k ≤ m →
          coeff k (Δ ^ 2) ≤ B ^ 2 * (catalan (k - 1) : ℝ) * L ^ k := by
        intro k hk2 hkm
        rw [sq, PowerSeries.coeff_mul]
        have hsum_eq : ∑ q ∈ HasAntidiagonal.antidiagonal (k - 2),
              coeff (q.1 + 1) Gr * coeff (q.2 + 1) Gr =
            ∑ p ∈ HasAntidiagonal.antidiagonal k, coeff p.1 Δ * coeff p.2 Δ := by
          refine Finset.sum_of_injOn (fun q : ℕ × ℕ => (q.1 + 1, q.2 + 1))
            (fun q₁ _ q₂ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega))
            (fun q hq => by rw [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal] at hq ⊢; dsimp only; omega)
            (fun p hp hnot => by
              rw [HasAntidiagonal.mem_antidiagonal] at hp
              by_cases h1 : 1 ≤ p.1 ∧ 1 ≤ p.2
              · exfalso
                apply hnot
                refine ⟨(p.1 - 1, p.2 - 1), ?_, ?_⟩
                · rw [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal]; dsimp only; omega
                · ext <;> dsimp <;> omega
              · push Not at h1
                by_cases hp1 : p.1 = 0
                · simp [hp1, hΔ0]
                · have hp2 : p.2 = 0 := by omega
                  simp [hp2, hΔ0])
            (fun q _ => by rw [hΔm (q.1 + 1) (by omega), hΔm (q.2 + 1) (by omega)])
        rw [← hsum_eq]
        have hcat_eq : (catalan (k - 1) : ℝ) =
            ∑ q ∈ HasAntidiagonal.antidiagonal (k - 2), (catalan q.1 : ℝ) * (catalan q.2 : ℝ) := by
          have hk1 : k - 1 = (k - 2) + 1 := by omega
          rw [hk1, catalan_succ', Nat.cast_sum]
          refine Finset.sum_congr rfl fun q _ => by push_cast; rfl
        rw [hcat_eq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun q hq => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hq
        have h1 := ih (q.1 + 1) (by omega) (by omega)
        have h2 := ih (q.2 + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at h1 h2
        calc coeff (q.1 + 1) Gr * coeff (q.2 + 1) Gr
            ≤ (B * (catalan q.1 : ℝ) * L ^ (q.1 + 1)) * (B * (catalan q.2 : ℝ) * L ^ (q.2 + 1)) :=
              mul_le_mul h1 h2 (hGr_nonneg _) (by positivity)
          _ = B ^ 2 * ((catalan q.1 : ℝ) * (catalan q.2 : ℝ)) * L ^ ((q.1 + 1) + (q.2 + 1)) := by
              rw [pow_add]; ring
          _ = B ^ 2 * ((catalan q.1 : ℝ) * (catalan q.2 : ℝ)) * L ^ k := by
              have : (q.1 + 1) + (q.2 + 1) = k := by omega
              rw [this]
      rcases eq_or_lt_of_le hm with rfl | hm2
      · -- Base case m = 1
        have h1 := hcoeff_ineq 1 le_rfl
        have hΔ1 : coeff 1 (Δ ^ 2) = 0 := by
          rw [sq, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hp
          rcases p with ⟨a, b⟩
          dsimp at hp ⊢
          have : a = 0 ∨ b = 0 := by omega
          rcases this with rfl | rfl <;> simp [hΔ0]
        have h0 : coeff 0 ((C fr + Δ) ^ 2) = fr ^ 2 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add,
            PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff, hΔ0, add_zero]
        rw [hΔ1, mul_zero, zero_add, Nat.sub_self, h0] at h1
        have h4 : fr ^ 2 ≤ 4 := by nlinarith
        have hBL : c0 * (B * (catalan 0 : ℝ) * L ^ 1) = 4 := by
          dsimp only [B, L]
          rw [catalan_zero]
          field_simp
          ring
        exact le_of_mul_le_mul_left (by linarith) hc0_pos
      · -- Inductive step m ≥ 2
        have hm_ge2 : 2 ≤ m := hm2
        have h1 := hcoeff_ineq m hm
        have hterm1 : r * coeff m (Δ ^ 2) ≤ (1 / 4) * c0 * B * (catalan (m - 1) : ℝ) * L ^ m := by
          have hd := hΔ2_bound m hm_ge2 le_rfl
          have hrc : r * coeff m (Δ ^ 2) ≤ 1 * (B ^ 2 * (catalan (m - 1) : ℝ) * L ^ m) :=
            mul_le_mul hr1 hd (coeff_pow_nonneg hΔ_nonneg 2 m) zero_le_one
          have hB2 : B ^ 2 = (1 / 4) * c0 * B := by dsimp only [B]; ring
          linarith [show 1 * (B ^ 2 * (catalan (m - 1) : ℝ) * L ^ m) =
            (1 / 4) * c0 * B * (catalan (m - 1) : ℝ) * L ^ m by rw [hB2]; ring]
        have hsq_exp : coeff (m - 1) ((C fr + Δ) ^ 2) =
            2 * fr * coeff (m - 1) Gr + coeff (m - 1) (Δ ^ 2) := by
          have hexp : (C fr + Δ) ^ 2 = C (fr ^ 2) + C (2 * fr) * Δ + Δ ^ 2 := by
            have hC1 : C (fr ^ 2) = (C fr) ^ 2 := by simp [map_pow]
            have hC2 : C (2 * fr) = 2 * C fr := by simp [map_mul, map_ofNat]
            rw [hC1, hC2]; ring
          have hm1 : m - 1 ≠ 0 := by omega
          rw [hexp, map_add, map_add, PowerSeries.coeff_C, if_neg hm1, zero_add,
            PowerSeries.coeff_C_mul, hΔm (m - 1) (by omega)]
        rw [hsq_exp] at h1
        have hcat_mono : (catalan (m - 2) : ℝ) ≤ (catalan (m - 1) : ℝ) := by
          have hk : m - 1 = (m - 2) + 1 := by omega
          rw [hk]
          exact_mod_cast catalan_mono_succ (m - 2)
        have hterm2 : 2 * fr * coeff (m - 1) Gr ≤ (1 / 4) * c0 * B * (catalan (m - 1) : ℝ) * L ^ m := by
          have hih := ih (m - 1) (by omega) (by omega)
          have hm2eq : m - 1 - 1 = m - 2 := by omega
          rw [hm2eq] at hih
          have h4L : 4 ≤ (1 / 4) * c0 * L := by
            dsimp only [L]
            have : (1 / 4) * c0 * (16 / c0 ^ 2) = 4 / c0 := by field_simp; ring
            rw [this, le_div_iff₀ hc0_pos]
            linarith
          have hpow : L ^ m = L ^ (m - 1) * L := by
            rw [← pow_succ, Nat.sub_add_cancel hm]
          calc 2 * fr * coeff (m - 1) Gr
              ≤ (2 * 2) * (B * (catalan (m - 2) : ℝ) * L ^ (m - 1)) :=
                mul_le_mul (by linarith) hih (hGr_nonneg _) (by positivity)
            _ = 4 * (B * (catalan (m - 2) : ℝ) * L ^ (m - 1)) := by ring
            _ ≤ ((1 / 4) * c0 * L) * (B * (catalan (m - 1) : ℝ) * L ^ (m - 1)) :=
                mul_le_mul h4L (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcat_mono hB_pos.le) (pow_nonneg hL_pos.le _))
                  (by positivity) (by positivity)
            _ = (1 / 4) * c0 * B * (catalan (m - 1) : ℝ) * L ^ m := by rw [hpow]; ring
        have hterm3 : coeff (m - 1) (Δ ^ 2) ≤ (1 / 4) * c0 * B * (catalan (m - 1) : ℝ) * L ^ m := by
          rcases eq_or_lt_of_le hm_ge2 with rfl | hm3
          · have hΔ1 : coeff 1 (Δ ^ 2) = 0 := by
              rw [sq, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun p hp => ?_
              rw [HasAntidiagonal.mem_antidiagonal] at hp
              rcases p with ⟨a, b⟩
              dsimp at hp ⊢
              have : a = 0 ∨ b = 0 := by omega
              rcases this with rfl | rfl <;> simp [hΔ0]
            norm_num [hΔ1]
            positivity
          · have hd := hΔ2_bound (m - 1) (by omega) (by omega)
            have hm2eq : m - 1 - 1 = m - 2 := by omega
            rw [hm2eq] at hd
            have hB2 : B ^ 2 = (1 / 4) * c0 * B := by dsimp only [B]; ring
            have hLpow : L ^ (m - 1) ≤ L ^ m := pow_le_pow_right₀ hL_ge_one (Nat.sub_le m 1)
            calc coeff (m - 1) (Δ ^ 2)
                ≤ B ^ 2 * (catalan (m - 2) : ℝ) * L ^ (m - 1) := hd
              _ = ((1 / 4) * c0 * B) * ((catalan (m - 2) : ℝ) * L ^ (m - 1)) := by rw [hB2]; ring
              _ ≤ ((1 / 4) * c0 * B) * ((catalan (m - 1) : ℝ) * L ^ m) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hcat_mono hLpow (pow_nonneg hL_pos.le _) (Nat.cast_nonneg _))
                    (by positivity)
              _ = (1 / 4) * c0 * B * (catalan (m - 1) : ℝ) * L ^ m := by ring
        have htot : c0 * coeff m Gr ≤ c0 * (B * (catalan (m - 1) : ℝ) * L ^ m) := by
          have : 0 ≤ (1 / 4) * c0 * B * (catalan (m - 1) : ℝ) * L ^ m := by positivity
          linarith
        exact le_of_mul_le_mul_left htot hc0_pos
  -- Step 5: Contradiction at r + h > R
  let M : ℝ := 4 * L
  have hM_pos : 0 < M := by positivity
  let r : ℝ := max (R / 2) (R - 1 / (8 * M))
  have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_lt_R : r < R := max_lt (by linarith) (by
    have : 0 < 1 / (8 * M) := by positivity
    linarith)
  let h : ℝ := 1 / (2 * M)
  have hh_pos : 0 < h := by positivity
  have hrh_gt_R : R < r + h := by
    have h1 : R - 1 / (8 * M) ≤ r := le_max_right _ _
    have h2 : 1 / (8 * M) < 1 / (2 * M) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hGs : IsShiftable r G := hG_shiftable r hr_pos hr_lt_R
  have hrh_sum : Summable (fun k => c k * (r + h) ^ k) := by
    refine summable_of_sum_range_le (c := 2 + 2 * B)
      (fun k => mul_nonneg (hc_nonneg k) (pow_nonneg (by linarith) k)) fun N => ?_
    rcases N with _ | N
    · simp; positivity
    · have hswap : ∑ k ∈ Finset.range (N + 1), c k * (r + h) ^ k =
          ∑ m ∈ Finset.range (N + 1), h ^ m *
            ∑ j ∈ Finset.range (N + 1 - m), ((j + m).choose m : ℝ) * c (j + m) * r ^ j := by
        have hbin : ∀ k ∈ Finset.range (N + 1),
            c k * (r + h) ^ k =
            ∑ m ∈ Finset.range (k + 1), c k * ((k.choose m : ℝ) * h ^ m * r ^ (k - m)) := by
          intro k _
          rw [add_comm r h, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [Finset.sum_congr rfl hbin]
        have hpad : ∀ k ∈ Finset.range (N + 1),
            ∑ m ∈ Finset.range (k + 1), c k * ((k.choose m : ℝ) * h ^ m * r ^ (k - m)) =
            ∑ m ∈ Finset.range (N + 1),
              if m ≤ k then c k * ((k.choose m : ℝ) * h ^ m * r ^ (k - m)) else 0 := by
          intro k hk
          rw [Finset.mem_range] at hk
          symm
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext m
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_of_injOn (fun j => j + m)
          (fun j₁ _ j₂ _ h => by dsimp at h; omega)
          (fun j hj => by rw [Finset.mem_coe, Finset.mem_range] at hj ⊢; dsimp only; omega)
          (fun k hk hnot => by
            rw [Finset.mem_range] at hk
            by_cases hmk : m ≤ k
            · exfalso
              apply hnot
              exact ⟨k - m, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
            · simp [hmk])
          (fun j _ => by
            have hle : m ≤ j + m := Nat.le_add_left m j
            simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
            ring)
      rw [hswap]
      have hle_tsum : ∑ m ∈ Finset.range (N + 1), h ^ m *
            ∑ j ∈ Finset.range (N + 1 - m), ((j + m).choose m : ℝ) * c (j + m) * r ^ j ≤
          ∑ m ∈ Finset.range (N + 1), h ^ m * coeff m (shift r G) := by
        refine Finset.sum_le_sum fun m _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh_pos.le m)
        rw [coeff_shift]
        exact (hGs.2 m).sum_le_tsum (Finset.range (N + 1 - m))
          (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc_nonneg _))
            (pow_nonneg hr_pos.le j))
      refine hle_tsum.trans ?_
      rw [Finset.sum_range_succ']
      have hm0 : h ^ 0 * coeff 0 (shift r G) ≤ 2 := by
        simp only [pow_zero, one_mul, coeff_shift, Nat.add_zero, Nat.choose_zero_right,
          Nat.cast_one, one_mul]
        exact (hf_bounds r (hmem_S r hr_pos.le hr_lt_R)).2.1
      have hrest : ∑ m ∈ Finset.range N, h ^ (m + 1) * coeff (m + 1) (shift r G) ≤ 2 * B := by
        have hterm_le : ∀ m ∈ Finset.range N,
            h ^ (m + 1) * coeff (m + 1) (shift r G) ≤ B * (1 / 2 : ℝ) ^ (m + 1) := by
          intro m _
          have ha := ha_bound r hr_pos hr_lt_R (m + 1) (by omega)
          have hcat : (catalan m : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
            have h1 : catalan m ≤ 4 ^ m := catalan_le_four_pow m
            have h2 : (4 : ℕ) ^ m ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
            exact_mod_cast h1.trans h2
          simp only [Nat.add_sub_cancel] at ha
          have hMpow : M ^ (m + 1) = (4 : ℝ) ^ (m + 1) * L ^ (m + 1) := by
            dsimp only [M]; rw [mul_pow]
          have hha : coeff (m + 1) (shift r G) ≤ B * M ^ (m + 1) := by
            calc coeff (m + 1) (shift r G)
                ≤ B * (catalan m : ℝ) * L ^ (m + 1) := ha
              _ ≤ B * (4 : ℝ) ^ (m + 1) * L ^ (m + 1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hcat hB_pos.le) (pow_nonneg hL_pos.le _)
              _ = B * M ^ (m + 1) := by rw [hMpow]; ring
          have hhM : h * M = 1 / 2 := by
            dsimp only [h]
            field_simp
          calc h ^ (m + 1) * coeff (m + 1) (shift r G)
              ≤ h ^ (m + 1) * (B * M ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left hha (pow_nonneg hh_pos.le _)
            _ = B * (h ^ (m + 1) * M ^ (m + 1)) := by ring
            _ = B * (h * M) ^ (m + 1) := by rw [← mul_pow]
            _ = B * (1 / 2 : ℝ) ^ (m + 1) := by rw [hhM]
        calc ∑ m ∈ Finset.range N, h ^ (m + 1) * coeff (m + 1) (shift r G)
            ≤ ∑ m ∈ Finset.range N, B * (1 / 2 : ℝ) ^ (m + 1) := Finset.sum_le_sum hterm_le
          _ = B * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) := by rw [← Finset.mul_sum]
          _ ≤ B * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) hB_pos.le
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
          _ ≤ B * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
              have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
                summable_geometric_of_lt_one (by norm_num) (by norm_num)
              have hsum_eq : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
                rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                norm_num
              calc ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m
                  ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
                    hgeom.sum_le_tsum (Finset.range N) (fun m _ => by positivity)
                _ = 2 := hsum_eq
          _ = 2 * B := by ring
      linarith
  have hrh_mem : r + h ∈ S := ⟨by linarith, hrh_sum⟩
  have hrh_le_R : r + h ≤ R := le_csSup hS_bdd hrh_mem
  linarith
