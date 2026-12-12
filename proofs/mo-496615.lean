import OMAStatements.S_mo_496615
import Mathlib

-- Problem: mo-496615
-- Upstream: https://mathoverflow.net/questions/496615
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_496615

theorem OMA.mo496615_vp0 (t : ℝ) (X : ℝ → ℝ) : vertPert t X 0 = X := by
  funext s
  unfold vertPert
  split_ifs with hs
  · rw [hs, add_zero]
  · rfl

theorem OMA.mo496615_dx (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hf : DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0)
    (hg : DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0) :
    dupireDx (prodFunc f g) t X = dupireDx f t X * g t X + f t X * dupireDx g t X := by
  have H := (hf.hasDerivAt.mul hg.hasDerivAt).deriv
  rw [OMA.mo496615_vp0] at H
  exact H

theorem OMA.mo496615_dxx (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (h1 : ∀ h, DifferentiableAt ℝ (fun u => f t (vertPert t (vertPert t X h) u)) 0)
    (h2 : ∀ h, DifferentiableAt ℝ (fun u => g t (vertPert t (vertPert t X h) u)) 0)
    (h3 : DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0)
    (h4 : DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0)
    (h5 : DifferentiableAt ℝ (fun h => dupireDx f t (vertPert t X h)) 0)
    (h6 : DifferentiableAt ℝ (fun h => dupireDx g t (vertPert t X h)) 0) :
    dupireDxx (prodFunc f g) t X =
      dupireDxx f t X * g t X + 2 * (dupireDx f t X * dupireDx g t X) +
        f t X * dupireDxx g t X := by
  have e : (fun h => dupireDx (prodFunc f g) t (vertPert t X h)) = fun h =>
      dupireDx f t (vertPert t X h) * g t (vertPert t X h) +
        f t (vertPert t X h) * dupireDx g t (vertPert t X h) :=
    funext fun h => OMA.mo496615_dx f g t (vertPert t X h) (h1 h) (h2 h)
  have H := HasFDerivAtFilter.add (h5.hasDerivAt.mul h4.hasDerivAt) (h3.hasDerivAt.mul h6.hasDerivAt)
  rw [← ContinuousLinearMap.toSpanSingleton_add] at H
  have H2 : HasDerivAt (fun h => dupireDx f t (vertPert t X h) * g t (vertPert t X h) +
      f t (vertPert t X h) * dupireDx g t (vertPert t X h)) _ 0 := H
  show deriv (fun h => dupireDx (prodFunc f g) t (vertPert t X h)) 0 = _
  rw [e, H2.deriv, OMA.mo496615_vp0]
  simp only [dupireDxx, dupireDx]
  ring

theorem OMA.mo496615_dt (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hf : IsContNonAnticipative f) (hg : IsContNonAnticipative g)
    (h1 : DifferentiableWithinAt ℝ (fun δ => f (t + δ) (horizExt t X)) (Set.Ioi 0) 0)
    (h2 : DifferentiableWithinAt ℝ (fun δ => g (t + δ) (horizExt t X)) (Set.Ioi 0) 0) :
    dupireDt (prodFunc f g) t X = dupireDt f t X * g t X + f t X * dupireDt g t X := by
  have hfX : f (t + 0) (horizExt t X) = f t X := by
    rw [add_zero]
    exact hf t _ _ (fun s hs => by simp [horizExt, hs])
  have hgX : g (t + 0) (horizExt t X) = g t X := by
    rw [add_zero]
    exact hg t _ _ (fun s hs => by simp [horizExt, hs])
  have H := (h1.hasDerivWithinAt.mul h2.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi 0)
  rw [hfX, hgX] at H
  exact H

theorem OMA.mo496615_T0 (F : ℝ → ℝ) (c d x0 : ℝ) (hF : HasDerivAt F d (c + x0)) :
    HasDerivAt (fun x => F (c + x)) d x0 := by
  have ht : HasFDerivAt (fun x : ℝ => c + x) (ContinuousLinearMap.id ℝ ℝ) x0 :=
    (hasFDerivAt_id x0).const_add c
  have hF' : HasFDerivAt F (ContinuousLinearMap.toSpanSingleton ℝ d) (c + x0) := hF.hasFDerivAt
  have H := HasFDerivAt.comp x0 hF' ht
  have H2 := H.hasDerivAt
  simp at H2
  exact H2

theorem OMA.mo496615_T (F : ℝ → ℝ) (c d : ℝ) (hF : HasDerivAt F d c) :
    HasDerivAt (fun x => F (c + x)) d 0 :=
  OMA.mo496615_T0 F c d 0 (by rw [add_zero]; exact hF)

theorem OMA.mo496615_shift (F : ℝ → ℝ) (c : ℝ) : deriv (fun h => F (c + h)) 0 = deriv F c := by
  by_cases hF : DifferentiableAt ℝ F c
  · exact (OMA.mo496615_T F c _ hF.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hF]
    apply deriv_zero_of_not_differentiableAt
    intro hG
    apply hF
    have h4 := OMA.mo496615_T0 (fun h => F (c + h)) (-c) _ c
      (by rw [neg_add_cancel]; exact hG.hasDerivAt)
    simp only [add_neg_cancel_left] at h4
    exact h4.differentiableAt

theorem OMA.mo496615_sdx(φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ) :
    dupireDx (stateFunc φ) t X = deriv (fun x => φ t x) (X t) := by
  have e : (fun h => stateFunc φ t (vertPert t X h)) = fun h => φ t (X t + h) := by
    funext h
    simp [stateFunc, vertPert]
  unfold dupireDx
  rw [e]
  exact OMA.mo496615_shift (φ t) (X t)

theorem OMA.mo496615_sdxx (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ) :
    dupireDxx (stateFunc φ) t X = deriv (fun x => deriv (fun y => φ t y) x) (X t) := by
  have e : (fun h => dupireDx (stateFunc φ) t (vertPert t X h)) =
      fun h => deriv (fun y => φ t y) (X t + h) := by
    funext h
    rw [OMA.mo496615_sdx]
    simp [vertPert]
  unfold dupireDxx
  rw [e]
  exact OMA.mo496615_shift (deriv (fun y => φ t y)) (X t)

theorem OMA.mo496615_sdt (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ) (d : ℝ)
    (hd : HasDerivAt (fun s => φ s (X t)) d t) : dupireDt (stateFunc φ) t X = d := by
  have h1 : HasDerivAt (fun δ => φ (t + δ) (X t)) d 0 :=
    OMA.mo496615_T (fun s => φ s (X t)) t d hd
  have h2 : HasDerivWithinAt (fun δ => stateFunc φ (t + δ) (horizExt t X)) d (Set.Ioi 0) 0 := by
    refine h1.hasDerivWithinAt.congr (fun δ hδ => ?_) ?_
    · simp only [Set.mem_Ioi] at hδ
      simp only [stateFunc, horizExt]
      rw [if_neg (not_le.mpr (by linarith))]
    · simp [stateFunc, horizExt]
  exact h2.derivWithin (uniqueDiffWithinAt_Ioi 0)

theorem OMA.mo496615_ddx0 (a t : ℝ) (ha : 0 < a) (Y : ℝ → ℝ) :
    dupireDx (delayFunc a) t Y = 0 := by
  have hne : t - a ≠ t := by intro h; linarith
  unfold dupireDx delayFunc vertPert
  simp [hne]

theorem OMA.mo496615_ddt (a t : ℝ) (X : ℝ → ℝ) (d : ℝ) (ha : 0 < a)
    (hX : HasDerivAt X d (t - a)) : dupireDt (delayFunc a) t X = d := by
  have h1 : HasDerivAt (fun δ => X (t + δ - a)) d 0 := by
    have := OMA.mo496615_T X (t - a) d hX
    simp only [sub_add_eq_add_sub] at this
    exact this
  have h2 : HasDerivAt (fun δ => delayFunc a (t + δ) (horizExt t X)) d 0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ha] with δ hδ
    simp only [Set.mem_Iio] at hδ
    simp only [delayFunc, horizExt]
    rw [if_pos (by linarith)]
  exact h2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)

theorem OMA.mo496615_mart_k (N k : ℕ) (hk : k < N) (h : ℝ) (G : (ℕ → Bool) → ℝ)
    (hG : ∀ ω ω' : ℕ → Bool, (∀ j < k, ω j = ω' j) → G ω = G ω') :
    ∑ m ∈ Finset.range (2 ^ N), G (Nat.testBit m) * rwInc h (Nat.testBit m) k = 0 := by
  have hb : ∀ m j, Nat.testBit (m ^^^ 2 ^ k) j = (Nat.testBit m j ^^ decide (k = j)) := by
    intro m j
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
  refine Finset.sum_involution (fun m _ => m ^^^ 2 ^ k) ?_ ?_ ?_ ?_
  · intro m _
    have e1 : G (Nat.testBit (m ^^^ 2 ^ k)) = G (Nat.testBit m) :=
      hG _ _ (fun j hj => by rw [hb]; simp [Nat.ne_of_gt hj])
    have e2 : Nat.testBit (m ^^^ 2 ^ k) k = !Nat.testBit m k := by
      rw [hb]
      simp
    simp only [rwInc, e1, e2]
    cases Nat.testBit m k <;> simp
  · intro m _ _ heq
    have := congrArg (fun n => Nat.testBit n k) heq
    simp [hb] at this
  · intro m hm
    rw [Finset.mem_range] at hm ⊢
    exact Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right (by norm_num) hk)
  · intro m _
    simp [Nat.xor_assoc]

theorem OMA.mo496615_mart (N : ℕ) (h : ℝ) (G : ℕ → (ℕ → Bool) → ℝ)
    (hG : ∀ k ω ω', (∀ j < k, ω j = ω' j) → G k ω = G k ω') :
    rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, G k ω * rwInc h ω k) = 0 := by
  simp only [rwExpectSum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero
    (fun k hk => OMA.mo496615_mart_k N k (Finset.mem_range.mp hk) h (G k) (hG k))

theorem OMA.mo496615_rwVal (h : ℝ) (ω ω' : ℕ → Bool) (k : ℕ) (hω : ∀ j < k, ω j = ω' j) :
    ∀ j ≤ k, rwVal h ω j = rwVal h ω' j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [rwVal]
    rw [ih (by omega), hω j (by omega)]

theorem OMA.mo496615_loc (N : ℕ) (h : ℝ) (P : ℕ → (ℕ → ℝ) → ℝ)
    (hP : ∀ k x y, (∀ j ≤ k, x j = y j) → P k x = P k y) :
    rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, P k (rwVal h ω) * rwInc h ω k) = 0 :=
  OMA.mo496615_mart N h (fun k ω => P k (rwVal h ω))
    (fun k ω ω' hω => hP k _ _ (OMA.mo496615_rwVal h ω ω' k hω))

theorem OMA.mo496615_dstep (k : ℕ) (x y : ℕ → ℝ) (hxy : ∀ j ≤ k, x j = y j) (δ : ℝ) :
    dStepExt k x δ = dStepExt k y δ := by
  funext j
  unfold dStepExt
  split_ifs with hj
  · exact hxy j hj
  · rw [hxy k le_rfl]

theorem OMA.mo496615_dhoriz (k : ℕ) (x y : ℕ → ℝ) (hxy : ∀ j ≤ k, x j = y j) :
    dHorizExt k x = dHorizExt k y := by
  funext j
  unfold dHorizExt
  split_ifs with hj
  · exact hxy j hj
  · exact hxy k le_rfl

theorem OMA.mo496615_dxloc (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) :
    ∀ k x y, (∀ j ≤ k, x j = y j) → dDupireDx h F k x = dDupireDx h F k y := by
  intro k x y hxy
  simp only [dDupireDx, OMA.mo496615_dstep k x y hxy]

theorem OMA.mo496615_step (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hF : IsNonAnticipative F)
    (ω : ℕ → Bool) (k : ℕ) :
    F (k + 1) (rwVal h ω) = F (k + 1) (dStepExt k (rwVal h ω) (rwInc h ω k)) := by
  apply hF
  intro j hj
  unfold dStepExt
  split_ifs with hjk
  · rfl
  · have : j = k + 1 := by omega
    subst this
    rfl

theorem OMA.mo496615_prodNA (f g : ℕ → (ℕ → ℝ) → ℝ) (hf : IsNonAnticipative f)
    (hg : IsNonAnticipative g) : IsNonAnticipative (dProd f g) := by
  intro k x y hxy
  unfold dProd
  rw [hf k x y hxy, hg k x y hxy]

theorem OMA.mo496615_ito (N : ℕ) (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hF : IsNonAnticipative F) (ω : ℕ → Bool) :
    F N (rwVal h ω) - F 0 (rwVal h ω) =
      (∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) +
      (∑ k ∈ Finset.range N, dDupireDt h F k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h F k (rwVal h ω) * h ^ 2) := by
  rw [← Finset.sum_range_sub (fun k => F k (rwVal h ω)) N, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [OMA.mo496615_step h F hF ω k]
  unfold dDupireDx dDupireDt dDupireDxx rwInc
  cases ω k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring

theorem OMA.mo496615_back (N : ℕ) (h : ℝ) (f : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hf : IsNonAnticipative f) (ω : ℕ → Bool) :
    dBackwardIto N h f ω =
      dForwardIto N h f ω +
      (∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k) := by
  unfold dBackwardIto dForwardIto
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [OMA.mo496615_step h f hf ω k]
  unfold dDupireDx dDupireDxx rwInc
  cases ω k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring

theorem OMA.mo496615_eback (N : ℕ) (h : ℝ) (f : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hf : IsNonAnticipative f) :
    rwExpectSum N (fun ω => dBackwardIto N h f ω) =
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) := by
  have h1 : rwExpectSum N (fun ω => dForwardIto N h f ω) = 0 :=
    OMA.mo496615_loc N h (fun k x => f (k + 1) (dHorizExt k x))
      (fun k x y hxy => by simp only [OMA.mo496615_dhoriz k x y hxy])
  have h2 : rwExpectSum N (fun ω => ∑ k ∈ Finset.range N,
      dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k) = 0 :=
    OMA.mo496615_loc N h (fun k x => dDupireDxx h f k x * h ^ 2)
      (fun k x y hxy => by
        simp only [dDupireDxx, OMA.mo496615_dstep k x y hxy, OMA.mo496615_dhoriz k x y hxy])
  simp only [rwExpectSum] at h1 h2 ⊢
  simp only [OMA.mo496615_back N h f hh hf, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem OMA.mo496615_p3 (h : ℝ) (hh : h ≠ 0) (f g : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x : ℕ → ℝ) :
    dDupireDx h (dProd f g) k x * h ^ 2 =
      dDupireDx h f k x * dVertAvg h g k x * h ^ 2 +
        dVertAvg h f k x * dDupireDx h g k x * h ^ 2 := by
  unfold dDupireDx dVertAvg dProd
  field_simp
  ring

theorem OMA.mo496615_p1 (h : ℝ) (hh : h ≠ 0) (f g : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x : ℕ → ℝ) :
    dDupireDt h (dProd f g) k x * h ^ 2 =
      dDupireDt h f k x * g k x * h ^ 2 +
        f (k + 1) (dHorizExt k x) * dDupireDt h g k x * h ^ 2 := by
  unfold dDupireDt dProd
  field_simp
  ring

theorem OMA.mo496615_p2 (h : ℝ) (hh : h ≠ 0) (f g : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x : ℕ → ℝ) :
    dDupireDxx h (dProd f g) k x * h ^ 2 =
      (dDupireDxx h f k x * g (k + 1) (dHorizExt k x) +
        f (k + 1) (dHorizExt k x) * dDupireDxx h g k x +
        2 * (dDupireDx h f k x * dDupireDx h g k x) +
        (h ^ 2 / 2) * (dDupireDxx h f k x * dDupireDxx h g k x)) * h ^ 2 := by
  unfold dDupireDxx dDupireDx dProd
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_496615.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g t X
    exact ⟨OMA.mo496615_dx f g t X,
      fun h1 h2 h3 h4 h5 h6 => OMA.mo496615_dxx f g t X h1 h2 h3 h4 h5 h6,
      fun hf hg h1 h2 => OMA.mo496615_dt f g t X hf hg h1 h2⟩
  · refine ⟨fun φ t X => ⟨OMA.mo496615_sdx φ t X, OMA.mo496615_sdxx φ t X,
      fun d hd => OMA.mo496615_sdt φ t X d hd⟩, fun a t X d ha hX => ⟨?_, ?_, ?_⟩⟩
    · exact OMA.mo496615_ddx0 a t ha X
    · unfold dupireDxx
      simp [OMA.mo496615_ddx0 a t ha]
    · exact OMA.mo496615_ddt a t X d ha hX
  · intro N h F hh hF
    exact ⟨fun ω => OMA.mo496615_ito N h F hh hF ω,
      OMA.mo496615_loc N h (dDupireDx h F) (OMA.mo496615_dxloc h F)⟩
  · intro N h f g hh hf hg
    refine ⟨fun ω => OMA.mo496615_back N h f hh hf ω, OMA.mo496615_eback N h f hh hf, ?_⟩
    rw [OMA.mo496615_eback N h (dProd f g) hh (OMA.mo496615_prodNA f g hf hg)]
    simp only [rwExpectSum, OMA.mo496615_p3 h hh, Finset.sum_add_distrib]
    ring
  · intro N h f g hh hf hg
    have hM : rwExpectSum N (fun ω => ∑ k ∈ Finset.range N,
        dDupireDx h (dProd f g) k (rwVal h ω) * rwInc h ω k) = 0 :=
      OMA.mo496615_loc N h _ (OMA.mo496615_dxloc h (dProd f g))
    have hI := fun ω => OMA.mo496615_ito N h (dProd f g) hh (OMA.mo496615_prodNA f g hf hg) ω
    simp only [OMA.mo496615_p1 h hh, OMA.mo496615_p2 h hh, Finset.sum_add_distrib] at hI
    simp only [dProd] at hI
    simp only [rwExpectSum] at hM ⊢
    simp only [hI, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
