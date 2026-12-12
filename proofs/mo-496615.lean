import OMAStatements.S_mo_496615

namespace OMA.P_mo_496615

open OMA.S_mo_496615
open scoped BigOperators

/-! ## Part 1: Continuous-time Dupire functional derivatives and Leibniz rules -/

private lemma vertPert_zero (t : ℝ) (X : ℝ → ℝ) : vertPert t X 0 = X := by
  funext s
  simp only [vertPert]
  split_ifs with hs
  · rw [hs, add_zero]
  · rfl

private lemma vertPert_self (t : ℝ) (X : ℝ → ℝ) (h : ℝ) :
    vertPert t X h t = X t + h := by
  simp [vertPert]

private lemma horizExt_eq_of_le (t : ℝ) (X : ℝ → ℝ) {s : ℝ} (hs : s ≤ t) :
    horizExt t X s = X s := by
  simp [horizExt, hs]

private lemma horizExt_eq_of_ge (t : ℝ) (X : ℝ → ℝ) {s : ℝ} (hs : t ≤ s) :
    horizExt t X s = X t := by
  simp only [horizExt]
  split_ifs with hle
  · have : s = t := le_antisymm hle hs
    rw [this]
  · rfl

private lemma dupireDx_prod (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hf : DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0)
    (hg : DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0) :
    dupireDx (prodFunc f g) t X =
      dupireDx f t X * g t X + f t X * dupireDx g t X := by
  unfold dupireDx prodFunc
  have hmul :
      deriv (fun h => f t (vertPert t X h) * g t (vertPert t X h)) 0 =
        deriv (fun h => f t (vertPert t X h)) 0 * g t (vertPert t X 0) +
        f t (vertPert t X 0) * deriv (fun h => g t (vertPert t X h)) 0 :=
    deriv_mul hf hg
  simpa only [vertPert_zero] using hmul

private lemma hasDerivAt_add_real {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun t => f₁ t + f₂ t) (d₁ + d₂) x := by
  have hsum := HasFDerivAtFilter.add h₁ h₂
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ d₁ +
      ContinuousLinearMap.toSpanSingleton ℝ d₂ =
      ContinuousLinearMap.toSpanSingleton ℝ (d₁ + d₂) := by
    ext; simp
  rw [hclm] at hsum
  exact hsum

private lemma hasDerivAt_comp_const_add {g : ℝ → ℝ} {d c x : ℝ}
    (hg : HasDerivAt g d (c + x)) : HasDerivAt (fun h => g (c + h)) d x := by
  have hadd : HasFDerivAt (fun h : ℝ => c + h) (ContinuousLinearMap.id ℝ ℝ) x :=
    HasFDerivAt.const_add c (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (fun h : ℝ => g (c + h))
      ((ContinuousLinearMap.toSpanSingleton ℝ d).comp (ContinuousLinearMap.id ℝ ℝ)) x :=
    HasFDerivAt.comp x hg hadd
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp

private lemma dupireDxx_prod (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hfh : ∀ h, DifferentiableAt ℝ (fun u => f t (vertPert t (vertPert t X h) u)) 0)
    (hgh : ∀ h, DifferentiableAt ℝ (fun u => g t (vertPert t (vertPert t X h) u)) 0)
    (hf : DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0)
    (hg : DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0)
    (hdf : DifferentiableAt ℝ (fun h => dupireDx f t (vertPert t X h)) 0)
    (hdg : DifferentiableAt ℝ (fun h => dupireDx g t (vertPert t X h)) 0) :
    dupireDxx (prodFunc f g) t X =
      dupireDxx f t X * g t X +
      2 * (dupireDx f t X * dupireDx g t X) +
      f t X * dupireDxx g t X := by
  unfold dupireDxx
  have heq :
      (fun h => dupireDx (prodFunc f g) t (vertPert t X h)) =
      (fun h => dupireDx f t (vertPert t X h) * g t (vertPert t X h) +
                f t (vertPert t X h) * dupireDx g t (vertPert t X h)) := by
    funext h
    exact dupireDx_prod f g t (vertPert t X h) (hfh h) (hgh h)
  rw [heq]
  have hcomb : HasDerivAt
      (fun h => dupireDx f t (vertPert t X h) * g t (vertPert t X h) +
                f t (vertPert t X h) * dupireDx g t (vertPert t X h))
      ((deriv (fun h => dupireDx f t (vertPert t X h)) 0 * g t (vertPert t X 0) +
        dupireDx f t (vertPert t X 0) * deriv (fun h => g t (vertPert t X h)) 0) +
       (deriv (fun h => f t (vertPert t X h)) 0 * dupireDx g t (vertPert t X 0) +
        f t (vertPert t X 0) * deriv (fun h => dupireDx g t (vertPert t X h)) 0)) 0 :=
    hasDerivAt_add_real (hdf.hasDerivAt.mul hg.hasDerivAt) (hf.hasDerivAt.mul hdg.hasDerivAt)
  rw [hcomb.deriv]
  simp only [vertPert_zero]
  change dupireDxx f t X * g t X + dupireDx f t X * dupireDx g t X +
      (dupireDx f t X * dupireDx g t X + f t X * dupireDxx g t X) =
      dupireDxx f t X * g t X + 2 * (dupireDx f t X * dupireDx g t X) + f t X * dupireDxx g t X
  ring

private lemma dupireDt_prod (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hna_f : IsContNonAnticipative f) (hna_g : IsContNonAnticipative g)
    (hf : DifferentiableWithinAt ℝ (fun δ => f (t + δ) (horizExt t X)) (Set.Ioi 0) 0)
    (hg : DifferentiableWithinAt ℝ (fun δ => g (t + δ) (horizExt t X)) (Set.Ioi 0) 0) :
    dupireDt (prodFunc f g) t X =
      dupireDt f t X * g t X + f t X * dupireDt g t X := by
  unfold dupireDt prodFunc
  have hmul :=
    (hf.hasDerivWithinAt.mul hg.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
  have hf0 : f (t + 0) (horizExt t X) = f t X := by
    rw [add_zero]
    exact hna_f t (horizExt t X) X (fun s hs => horizExt_eq_of_le t X hs)
  have hg0 : g (t + 0) (horizExt t X) = g t X := by
    rw [add_zero]
    exact hna_g t (horizExt t X) X (fun s hs => horizExt_eq_of_le t X hs)
  rw [hf0, hg0] at hmul
  exact hmul

/-! ## Part 2: Concrete evaluations on state and delayed functionals -/

private lemma deriv_comp_const_add_zero (g : ℝ → ℝ) (c : ℝ) :
    deriv (fun h => g (c + h)) 0 = deriv g c := by
  by_cases hg : DifferentiableAt ℝ g c
  · have h2 : HasDerivAt g (deriv g c) (c + 0) := by
      simpa [add_zero] using hg.hasDerivAt
    exact (hasDerivAt_comp_const_add h2).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun h => g (c + h)) 0 := by
      intro hd
      have hd0 : HasDerivAt (fun h => g (c + h)) (deriv (fun h => g (c + h)) 0) (-c + c) := by
        simpa [neg_add_cancel] using hd.hasDerivAt
      have hcomp := hasDerivAt_comp_const_add hd0
      have heq : (fun x : ℝ => g (c + (-c + x))) = g := by
        funext x; congr 1; ring
      rw [heq] at hcomp
      exact hg hcomp.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hnd]

private lemma dupireDx_stateFunc (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ) :
    dupireDx (stateFunc φ) t X = deriv (fun x => φ t x) (X t) := by
  unfold dupireDx stateFunc
  have heq : (fun h => φ t (vertPert t X h t)) = (fun h => φ t (X t + h)) := by
    funext h; rw [vertPert_self]
  rw [heq]
  exact deriv_comp_const_add_zero (fun x => φ t x) (X t)

private lemma part2_concrete_evals :
    (∀ (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ),
      dupireDx (stateFunc φ) t X = deriv (fun x => φ t x) (X t) ∧
      dupireDxx (stateFunc φ) t X =
        deriv (fun x => deriv (fun y => φ t y) x) (X t) ∧
      (∀ d : ℝ, HasDerivAt (fun s => φ s (X t)) d t →
        dupireDt (stateFunc φ) t X = d)) ∧
    (∀ (a t : ℝ) (X : ℝ → ℝ) (d : ℝ), 0 < a →
      HasDerivAt X d (t - a) →
      dupireDx (delayFunc a) t X = 0 ∧
      dupireDxx (delayFunc a) t X = 0 ∧
      dupireDt (delayFunc a) t X = d) := by
  constructor
  · intro φ t X
    refine ⟨dupireDx_stateFunc φ t X, ?_, ?_⟩
    · unfold dupireDxx
      have heq :
          (fun h => dupireDx (stateFunc φ) t (vertPert t X h)) =
          (fun h => deriv (fun y => φ t y) (X t + h)) := by
        funext h
        rw [dupireDx_stateFunc, vertPert_self]
      rw [heq]
      exact deriv_comp_const_add_zero (fun x => deriv (fun y => φ t y) x) (X t)
    · intro d hd
      unfold dupireDt stateFunc
      have hshift : HasDerivAt (fun δ : ℝ => φ (t + δ) (X t)) d 0 :=
        hasDerivAt_comp_const_add (c := t) (x := 0) (by simpa [add_zero] using hd)
      have hdw : HasDerivWithinAt (fun δ : ℝ => φ (t + δ) (horizExt t X (t + δ))) d (Set.Ioi 0) 0 := by
        refine hshift.hasDerivWithinAt.congr ?_ ?_
        · intro δ hδ
          have hge : t ≤ t + δ := by
            have hpos : (0 : ℝ) < δ := hδ
            linarith
          rw [horizExt_eq_of_ge t X hge]
        · rw [add_zero, horizExt_eq_of_le t X le_rfl]
      exact hdw.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
  · intro a t X d ha hd
    have hneq : t - a ≠ t := by linarith
    have hdx_any : ∀ Y : ℝ → ℝ, dupireDx (delayFunc a) t Y = 0 := by
      intro Y
      unfold dupireDx delayFunc
      have heq : (fun h => vertPert t Y h (t - a)) = (fun _ => Y (t - a)) := by
        funext h
        simp [vertPert, hneq]
      rw [heq]
      exact deriv_const 0 (Y (t - a))
    refine ⟨hdx_any X, ?_, ?_⟩
    · unfold dupireDxx
      have heq : (fun h => dupireDx (delayFunc a) t (vertPert t X h)) = (fun _ => (0 : ℝ)) := by
        funext h; exact hdx_any (vertPert t X h)
      rw [heq]
      exact deriv_const 0 (0 : ℝ)
    · unfold dupireDt delayFunc
      have hshift : HasDerivAt (fun δ : ℝ => X (t + δ - a)) d 0 := by
        have hbase : HasDerivAt (fun δ : ℝ => X ((t - a) + δ)) d 0 :=
          hasDerivAt_comp_const_add (by simpa [add_zero] using hd)
        have heq : (fun δ : ℝ => X ((t - a) + δ)) = (fun δ : ℝ => X (t + δ - a)) := by
          funext δ; congr 1; ring
        rwa [heq] at hbase
      have hev : (fun δ : ℝ => horizExt t X (t + δ - a)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun δ : ℝ => X (t + δ - a)) := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        rw [Metric.eventually_nhds_iff]
        refine ⟨a, ha, fun δ hδ hpos => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hδ
        exact horizExt_eq_of_le t X (by linarith)
      have h0 : horizExt t X (t + 0 - a) = X (t + 0 - a) :=
        horizExt_eq_of_le t X (by linarith)
      exact (hshift.hasDerivWithinAt.congr_of_eventuallyEq hev h0).derivWithin
        (uniqueDiffWithinAt_Ioi (0 : ℝ))

/-! ## Part 3: Exact discrete Functional Itô formula and martingale vanishing -/

private lemma rwVal_eq_of_bits_eq (h : ℝ) (ω₁ ω₂ : ℕ → Bool) :
    ∀ k, (∀ j < k, ω₁ j = ω₂ j) → rwVal h ω₁ k = rwVal h ω₂ k
  | 0, _ => rfl
  | k + 1, hbits => by
    simp only [rwVal]
    rw [rwVal_eq_of_bits_eq h ω₁ ω₂ k (fun j hj => hbits j (Nat.lt_succ_of_lt hj)),
      hbits k (Nat.lt_succ_self k)]

private lemma rwVal_eq_dStepExt_true (h : ℝ) (ω : ℕ → Bool) (k : ℕ) (hω : ω k = true) :
    ∀ j ≤ k + 1, rwVal h ω j = dStepExt k (rwVal h ω) h j := by
  intro j hj
  simp only [dStepExt]
  split_ifs with hle
  · rfl
  · have hjeq : j = k + 1 := by omega
    subst hjeq
    simp [rwVal, hω]

private lemma rwVal_eq_dStepExt_false (h : ℝ) (ω : ℕ → Bool) (k : ℕ) (hω : ω k = false) :
    ∀ j ≤ k + 1, rwVal h ω j = dStepExt k (rwVal h ω) (-h) j := by
  intro j hj
  simp only [dStepExt]
  split_ifs with hle
  · rfl
  · have hjeq : j = k + 1 := by omega
    subst hjeq
    simp [rwVal, hω]

private lemma isNonAnticipative_dProd {f g : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipative f) (hg : IsNonAnticipative g) :
    IsNonAnticipative (dProd f g) := by
  intro k x y hxy
  simp only [dProd, hf k x y hxy, hg k x y hxy]

private lemma dHorizExt_eq_of_le (k : ℕ) (x y : ℕ → ℝ) (hxy : ∀ j ≤ k, x j = y j) :
    ∀ j ≤ k + 1, dHorizExt k x j = dHorizExt k y j := by
  intro j _
  simp only [dHorizExt]
  split_ifs with hle
  · exact hxy j hle
  · exact hxy k le_rfl

private lemma dStepExt_eq_of_le (k : ℕ) (x y : ℕ → ℝ) (δ : ℝ) (hxy : ∀ j ≤ k, x j = y j) :
    ∀ j ≤ k + 1, dStepExt k x δ j = dStepExt k y δ j := by
  intro j _
  simp only [dStepExt]
  split_ifs with hle
  · exact hxy j hle
  · rw [hxy k le_rfl]

private lemma discrete_ito_step (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hF : IsNonAnticipative F) (ω : ℕ → Bool) (k : ℕ) :
    F (k + 1) (rwVal h ω) - F k (rwVal h ω) =
      dDupireDx h F k (rwVal h ω) * rwInc h ω k +
      dDupireDt h F k (rwVal h ω) * h ^ 2 +
      (1 / 2) * (dDupireDxx h F k (rwVal h ω) * h ^ 2) := by
  cases hω : ω k
  · have hval : F (k + 1) (rwVal h ω) = F (k + 1) (dStepExt k (rwVal h ω) (-h)) :=
      hF (k + 1) _ _ (rwVal_eq_dStepExt_false h ω k hω)
    rw [hval]
    simp only [dDupireDx, dDupireDt, dDupireDxx, rwInc, hω, Bool.false_eq_true, ↓reduceIte]
    field_simp [hh]
    ring
  · have hval : F (k + 1) (rwVal h ω) = F (k + 1) (dStepExt k (rwVal h ω) h) :=
      hF (k + 1) _ _ (rwVal_eq_dStepExt_true h ω k hω)
    rw [hval]
    simp only [dDupireDx, dDupireDt, dDupireDxx, rwInc, hω, ↓reduceIte]
    field_simp [hh]
    ring

private lemma discrete_ito_pathwise (N : ℕ) (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hF : IsNonAnticipative F) (ω : ℕ → Bool) :
    F N (rwVal h ω) - F 0 (rwVal h ω) =
      (∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) +
      (∑ k ∈ Finset.range N, dDupireDt h F k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h F k (rwVal h ω) * h ^ 2) := by
  have htel : F N (rwVal h ω) - F 0 (rwVal h ω) =
      ∑ k ∈ Finset.range N, (F (k + 1) (rwVal h ω) - F k (rwVal h ω)) :=
    (Finset.sum_range_sub (fun k => F k (rwVal h ω)) N).symm
  rw [htel]
  have hstep :
      (∑ k ∈ Finset.range N, (F (k + 1) (rwVal h ω) - F k (rwVal h ω))) =
      ∑ k ∈ Finset.range N,
        ((dDupireDx h F k (rwVal h ω) * rwInc h ω k +
          dDupireDt h F k (rwVal h ω) * h ^ 2) +
          (1 / 2) * (dDupireDxx h F k (rwVal h ω) * h ^ 2)) :=
    Finset.sum_congr rfl fun k _ => discrete_ito_step h F hh hF ω k
  rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma xor_two_pow_lt {N k m : ℕ} (hk : k < N) (hm : m < 2 ^ N) :
    m ^^^ 2 ^ k < 2 ^ N :=
  Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right (by norm_num) hk)

private lemma rwExpectSum_martingale_step_zero (N : ℕ) (h : ℝ) (k : ℕ) (hk : k < N)
    (A : (ℕ → Bool) → ℝ)
    (hA : ∀ ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) → A ω₁ = A ω₂) :
    rwExpectSum N (fun ω => A ω * rwInc h ω k) = 0 := by
  unfold rwExpectSum
  set S := ∑ m ∈ Finset.range (2 ^ N), A (Nat.testBit m) * rwInc h (Nat.testBit m) k
  have hneg : S = -S := by
    have hbij :
        ∑ m ∈ Finset.range (2 ^ N), A (Nat.testBit m) * rwInc h (Nat.testBit m) k =
        ∑ m ∈ Finset.range (2 ^ N),
          A (Nat.testBit (m ^^^ 2 ^ k)) * rwInc h (Nat.testBit (m ^^^ 2 ^ k)) k := by
      refine Finset.sum_bij (fun m _ => m ^^^ 2 ^ k) ?_ ?_ ?_ ?_
      · intro m hm
        exact Finset.mem_range.mpr (xor_two_pow_lt hk (Finset.mem_range.mp hm))
      · intro m₁ _ m₂ _ heq
        have := congrArg (fun x => x ^^^ 2 ^ k) heq
        simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
      · intro m hm
        refine ⟨m ^^^ 2 ^ k, Finset.mem_range.mpr (xor_two_pow_lt hk (Finset.mem_range.mp hm)), ?_⟩
        simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · intro m _; simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hterm :
        ∀ m ∈ Finset.range (2 ^ N),
          A (Nat.testBit (m ^^^ 2 ^ k)) * rwInc h (Nat.testBit (m ^^^ 2 ^ k)) k =
          -(A (Nat.testBit m) * rwInc h (Nat.testBit m) k) := by
      intro m _
      have hAeq : A (Nat.testBit (m ^^^ 2 ^ k)) = A (Nat.testBit m) := by
        apply hA
        intro j hj
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        have hne : k ≠ j := Nat.ne_of_gt hj
        simp [hne]
      have hbit : Nat.testBit (m ^^^ 2 ^ k) k = !(Nat.testBit m k) := by
        rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
        cases Nat.testBit m k <;> rfl
      rw [hAeq]
      simp only [rwInc, hbit]
      cases Nat.testBit m k <;> simp
    calc
      S = ∑ m ∈ Finset.range (2 ^ N),
            A (Nat.testBit (m ^^^ 2 ^ k)) * rwInc h (Nat.testBit (m ^^^ 2 ^ k)) k := hbij
      _ = ∑ m ∈ Finset.range (2 ^ N), -(A (Nat.testBit m) * rwInc h (Nat.testBit m) k) :=
            Finset.sum_congr rfl hterm
      _ = -S := Finset.sum_neg_distrib _
  linarith

private lemma rwExpectSum_martingale_sum_zero (N : ℕ) (h : ℝ)
    (A : ℕ → (ℕ → Bool) → ℝ)
    (hA : ∀ k < N, ∀ ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) → A k ω₁ = A k ω₂) :
    rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, A k ω * rwInc h ω k) = 0 := by
  unfold rwExpectSum
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  exact rwExpectSum_martingale_step_zero N h k (Finset.mem_range.mp hk) (A k)
    (hA k (Finset.mem_range.mp hk))

private lemma dDupireDx_adapted (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hF : IsNonAnticipative F)
    (k : ℕ) (ω₁ ω₂ : ℕ → Bool) (hbits : ∀ j < k, ω₁ j = ω₂ j) :
    dDupireDx h F k (rwVal h ω₁) = dDupireDx h F k (rwVal h ω₂) := by
  have hwalk : ∀ j ≤ k, rwVal h ω₁ j = rwVal h ω₂ j :=
    fun j hj => rwVal_eq_of_bits_eq h ω₁ ω₂ j (fun i hi => hbits i (lt_of_lt_of_le hi hj))
  simp only [dDupireDx,
    hF (k + 1) _ _ (dStepExt_eq_of_le k _ _ h hwalk),
    hF (k + 1) _ _ (dStepExt_eq_of_le k _ _ (-h) hwalk)]

private lemma dHorizExt_eval_adapted (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hF : IsNonAnticipative F)
    (k : ℕ) (ω₁ ω₂ : ℕ → Bool) (hbits : ∀ j < k, ω₁ j = ω₂ j) :
    F (k + 1) (dHorizExt k (rwVal h ω₁)) = F (k + 1) (dHorizExt k (rwVal h ω₂)) := by
  have hwalk : ∀ j ≤ k, rwVal h ω₁ j = rwVal h ω₂ j :=
    fun j hj => rwVal_eq_of_bits_eq h ω₁ ω₂ j (fun i hi => hbits i (lt_of_lt_of_le hi hj))
  exact hF (k + 1) _ _ (dHorizExt_eq_of_le k _ _ hwalk)

private lemma dDupireDxx_adapted (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hF : IsNonAnticipative F)
    (k : ℕ) (ω₁ ω₂ : ℕ → Bool) (hbits : ∀ j < k, ω₁ j = ω₂ j) :
    dDupireDxx h F k (rwVal h ω₁) = dDupireDxx h F k (rwVal h ω₂) := by
  have hwalk : ∀ j ≤ k, rwVal h ω₁ j = rwVal h ω₂ j :=
    fun j hj => rwVal_eq_of_bits_eq h ω₁ ω₂ j (fun i hi => hbits i (lt_of_lt_of_le hi hj))
  simp only [dDupireDxx,
    hF (k + 1) _ _ (dStepExt_eq_of_le k _ _ h hwalk),
    hF (k + 1) _ _ (dHorizExt_eq_of_le k _ _ hwalk),
    hF (k + 1) _ _ (dStepExt_eq_of_le k _ _ (-h) hwalk)]

/-! ## Part 4: Exact backward Itô integral and Δ_x integration by parts -/

private lemma backward_ito_step (h : ℝ) (f : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hf : IsNonAnticipative f) (ω : ℕ → Bool) (k : ℕ) :
    f (k + 1) (rwVal h ω) * rwInc h ω k =
      f (k + 1) (dHorizExt k (rwVal h ω)) * rwInc h ω k +
      dDupireDx h f k (rwVal h ω) * h ^ 2 +
      (1 / 2) * (dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k) := by
  cases hω : ω k
  · have hval : f (k + 1) (rwVal h ω) = f (k + 1) (dStepExt k (rwVal h ω) (-h)) :=
      hf (k + 1) _ _ (rwVal_eq_dStepExt_false h ω k hω)
    rw [hval]
    simp only [dDupireDx, dDupireDxx, rwInc, hω, Bool.false_eq_true, ↓reduceIte]
    field_simp [hh]
    ring
  · have hval : f (k + 1) (rwVal h ω) = f (k + 1) (dStepExt k (rwVal h ω) h) :=
      hf (k + 1) _ _ (rwVal_eq_dStepExt_true h ω k hω)
    rw [hval]
    simp only [dDupireDx, dDupireDxx, rwInc, hω, ↓reduceIte]
    field_simp [hh]
    ring

private lemma backward_ito_pathwise (N : ℕ) (h : ℝ) (f : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hf : IsNonAnticipative f) (ω : ℕ → Bool) :
    dBackwardIto N h f ω =
      dForwardIto N h f ω +
      (∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k) := by
  unfold dBackwardIto dForwardIto
  have hstep :
      (∑ k ∈ Finset.range N, f (k + 1) (rwVal h ω) * rwInc h ω k) =
      ∑ k ∈ Finset.range N,
        ((f (k + 1) (dHorizExt k (rwVal h ω)) * rwInc h ω k +
          dDupireDx h f k (rwVal h ω) * h ^ 2) +
          (1 / 2) * (dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k)) :=
    Finset.sum_congr rfl fun k _ => backward_ito_step h f hh hf ω k
  rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma backward_ito_expect (N : ℕ) (h : ℝ) (f : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hf : IsNonAnticipative f) :
    rwExpectSum N (fun ω => dBackwardIto N h f ω) =
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) := by
  have h1 :
      rwExpectSum N (fun ω => dBackwardIto N h f ω) =
      rwExpectSum N (fun ω => dForwardIto N h f ω) +
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) +
      (1 / 2) * rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, (dDupireDxx h f k (rwVal h ω) * h ^ 2) * rwInc h ω k) := by
    unfold rwExpectSum
    have hcongr :
        (∑ m ∈ Finset.range (2 ^ N), dBackwardIto N h f (Nat.testBit m)) =
        ∑ m ∈ Finset.range (2 ^ N),
          ((dForwardIto N h f (Nat.testBit m) +
            ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h (Nat.testBit m)) * h ^ 2) +
            (1 / 2) * (∑ k ∈ Finset.range N,
              (dDupireDxx h f k (rwVal h (Nat.testBit m)) * h ^ 2) * rwInc h (Nat.testBit m) k)) :=
      Finset.sum_congr rfl fun m _ => backward_ito_pathwise N h f hh hf (Nat.testBit m)
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfwd : rwExpectSum N (fun ω => dForwardIto N h f ω) = 0 :=
    rwExpectSum_martingale_sum_zero N h
      (fun k ω => f (k + 1) (dHorizExt k (rwVal h ω)))
      (fun k _ ω₁ ω₂ hbits => dHorizExt_eval_adapted h f hf k ω₁ ω₂ hbits)
  have hdxx :
      rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, (dDupireDxx h f k (rwVal h ω) * h ^ 2) * rwInc h ω k) = 0 :=
    rwExpectSum_martingale_sum_zero N h
      (fun k ω => dDupireDxx h f k (rwVal h ω) * h ^ 2)
      (fun k _ ω₁ ω₂ hbits => by rw [dDupireDxx_adapted h f hf k ω₁ ω₂ hbits])
  rw [h1, hfwd, hdxx]
  ring

private lemma dDupireDx_dProd (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (k : ℕ) (x : ℕ → ℝ) :
    dDupireDx h (dProd f g) k x =
      dDupireDx h f k x * dVertAvg h g k x + dVertAvg h f k x * dDupireDx h g k x := by
  simp only [dDupireDx, dVertAvg, dProd]
  field_simp [hh]
  ring

private lemma part4_backward_and_dx_ibp (N : ℕ) (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ)
    (hh : h ≠ 0) (hf : IsNonAnticipative f) (hg : IsNonAnticipative g) :
    (∀ ω : ℕ → Bool,
      dBackwardIto N h f ω =
        dForwardIto N h f ω +
        (∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) +
        (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k)) ∧
    rwExpectSum N (fun ω => dBackwardIto N h f ω) =
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) ∧
    rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * dVertAvg h g k (rwVal h ω) * h ^ 2) =
      rwExpectSum N (fun ω => dBackwardIto N h (dProd f g) ω) -
      rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, dVertAvg h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω) * h ^ 2) := by
  refine ⟨backward_ito_pathwise N h f hh hf, backward_ito_expect N h f hh hf, ?_⟩
  have hprod := backward_ito_expect N h (dProd f g) hh (isNonAnticipative_dProd hf hg)
  have hsplit :
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h (dProd f g) k (rwVal h ω) * h ^ 2) =
      rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * dVertAvg h g k (rwVal h ω) * h ^ 2) +
      rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, dVertAvg h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω) * h ^ 2) := by
    unfold rwExpectSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dDupireDx_dProd h f g hh k (rwVal h (Nat.testBit m))]
    ring
  linarith

/-! ## Part 5: Exact Δ_t integration by parts with respect to quadratic variation -/

private lemma dDupireDt_dProd_mul (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (k : ℕ) (x : ℕ → ℝ) :
    dDupireDt h (dProd f g) k x * h ^ 2 =
      dDupireDt h f k x * g k x * h ^ 2 +
      f (k + 1) (dHorizExt k x) * dDupireDt h g k x * h ^ 2 := by
  simp only [dDupireDt, dProd]
  field_simp [hh]
  ring

private lemma dDupireDxx_dProd (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (k : ℕ) (x : ℕ → ℝ) :
    dDupireDxx h (dProd f g) k x =
      dDupireDxx h f k x * g (k + 1) (dHorizExt k x) +
      f (k + 1) (dHorizExt k x) * dDupireDxx h g k x +
      2 * (dDupireDx h f k x * dDupireDx h g k x) +
      (h ^ 2 / 2) * (dDupireDxx h f k x * dDupireDxx h g k x) := by
  simp only [dDupireDxx, dDupireDx, dProd]
  field_simp [hh]
  ring

private lemma part5_dt_ibp (N : ℕ) (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ)
    (hh : h ≠ 0) (hf : IsNonAnticipative f) (hg : IsNonAnticipative g) :
    rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, dDupireDt h f k (rwVal h ω) * g k (rwVal h ω) * h ^ 2) =
      rwExpectSum N (fun ω =>
        f N (rwVal h ω) * g N (rwVal h ω) - f 0 (rwVal h ω) * g 0 (rwVal h ω)) -
      rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N,
          f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDt h g k (rwVal h ω) * h ^ 2) -
      (1 / 2) * rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N,
          (dDupireDxx h f k (rwVal h ω) * g (k + 1) (dHorizExt k (rwVal h ω)) +
           f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDxx h g k (rwVal h ω) +
           2 * (dDupireDx h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω)) +
           (h ^ 2 / 2) * (dDupireDxx h f k (rwVal h ω) * dDupireDxx h g k (rwVal h ω))) * h ^ 2) := by
  have hfg := isNonAnticipative_dProd hf hg
  have hito :
      rwExpectSum N (fun ω =>
        f N (rwVal h ω) * g N (rwVal h ω) - f 0 (rwVal h ω) * g 0 (rwVal h ω)) =
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h (dProd f g) k (rwVal h ω) * rwInc h ω k) +
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDt h (dProd f g) k (rwVal h ω) * h ^ 2) +
      (1 / 2) * rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, dDupireDxx h (dProd f g) k (rwVal h ω) * h ^ 2) := by
    unfold rwExpectSum
    have hcongr :
        (∑ m ∈ Finset.range (2 ^ N),
          (f N (rwVal h (Nat.testBit m)) * g N (rwVal h (Nat.testBit m)) -
           f 0 (rwVal h (Nat.testBit m)) * g 0 (rwVal h (Nat.testBit m)))) =
        ∑ m ∈ Finset.range (2 ^ N),
          ((∑ k ∈ Finset.range N, dDupireDx h (dProd f g) k (rwVal h (Nat.testBit m)) * rwInc h (Nat.testBit m) k) +
           (∑ k ∈ Finset.range N, dDupireDt h (dProd f g) k (rwVal h (Nat.testBit m)) * h ^ 2) +
           (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h (dProd f g) k (rwVal h (Nat.testBit m)) * h ^ 2)) :=
      Finset.sum_congr rfl fun m _ => discrete_ito_pathwise N h (dProd f g) hh hfg (Nat.testBit m)
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmart :
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h (dProd f g) k (rwVal h ω) * rwInc h ω k) = 0 :=
    rwExpectSum_martingale_sum_zero N h
      (fun k ω => dDupireDx h (dProd f g) k (rwVal h ω))
      (fun k _ ω₁ ω₂ hbits => dDupireDx_adapted h (dProd f g) hfg k ω₁ ω₂ hbits)
  have hdt :
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDt h (dProd f g) k (rwVal h ω) * h ^ 2) =
      rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N, dDupireDt h f k (rwVal h ω) * g k (rwVal h ω) * h ^ 2) +
      rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N,
          f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDt h g k (rwVal h ω) * h ^ 2) := by
    unfold rwExpectSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => dDupireDt_dProd_mul h f g hh k (rwVal h (Nat.testBit m))
  have hdxx :
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDxx h (dProd f g) k (rwVal h ω) * h ^ 2) =
      rwExpectSum N (fun ω =>
        ∑ k ∈ Finset.range N,
          (dDupireDxx h f k (rwVal h ω) * g (k + 1) (dHorizExt k (rwVal h ω)) +
           f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDxx h g k (rwVal h ω) +
           2 * (dDupireDx h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω)) +
           (h ^ 2 / 2) * (dDupireDxx h f k (rwVal h ω) * dDupireDxx h g k (rwVal h ω))) * h ^ 2) := by
    unfold rwExpectSum
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    rw [dDupireDxx_dProd h f g hh k (rwVal h (Nat.testBit m))]
  rw [hmart, hdt, hdxx] at hito
  linarith

end OMA.P_mo_496615

theorem OMA.solution : type_of% @OMA.S_mo_496615.main := by
  refine ⟨?_, OMA.P_mo_496615.part2_concrete_evals, ?_, ?_, ?_⟩
  · intro f g t X
    exact ⟨OMA.P_mo_496615.dupireDx_prod f g t X,
      OMA.P_mo_496615.dupireDxx_prod f g t X,
      OMA.P_mo_496615.dupireDt_prod f g t X⟩
  · intro N h F hh hF
    exact ⟨OMA.P_mo_496615.discrete_ito_pathwise N h F hh hF,
      OMA.P_mo_496615.rwExpectSum_martingale_sum_zero N h
        (fun k ω => OMA.S_mo_496615.dDupireDx h F k (OMA.S_mo_496615.rwVal h ω))
        (fun k _ ω₁ ω₂ hbits => OMA.P_mo_496615.dDupireDx_adapted h F hF k ω₁ ω₂ hbits)⟩
  · intro N h f g hh hf hg
    exact OMA.P_mo_496615.part4_backward_and_dx_ibp N h f g hh hf hg
  · intro N h f g hh hf hg
    exact OMA.P_mo_496615.part5_dt_ibp N h f g hh hf hg
