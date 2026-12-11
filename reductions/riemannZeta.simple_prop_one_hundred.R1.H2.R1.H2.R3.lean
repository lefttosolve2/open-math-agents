import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

-- Reduction riemannZeta.simple_prop_one_hundred.R1.H2.R1.H2.R3 of step riemannZeta.simple_prop_one_hundred.R1.H2.R1.H2
-- Credit: @zainhash

/-!
# Detecting coincident zeta zeros at positive heat time

Each initially coincident adjacent pair remains within a uniform distance
of order the square root of heat time. A bound for short pairs at small
positive time therefore bounds the initial multiplicity excess.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R3

open Filter Finset Set MeasureTheory ZetaZeros

/-- Track a full packet of dyadic zeros into the real zero set of the heat deformation.
The initial coordinate is twice the zero ordinate, with each copy included.
The real-zero dynamics and the coarse count of the deformed zeros provide a route
under RH. The adjacent-gap derivative bound comes from the two mutual terms and
the nonpositive contribution of each exterior root.
See Csordas–Smith–Varga, Lemma 2.4, and Polymath, Theorem 1.5(iv), arXiv:1904.12438. -/
def H1 : Prop :=
  let Φ (u : ℝ) : ℝ :=
    ∑' n : ℕ, (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
      3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) *
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))
  let H (t z : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u * Real.cos (z * u)
  ∀ a : ℝ, 0 < a → a < 1 → ∀ᶠ T : ℝ in atTop,
    0 < N riemannZeta T (2 * T) →
    let τ := a / (Real.log T)^2
    ∃ (n : ℕ) (x : ℕ → ℝ → ℝ),
      n + 1 = N riemannZeta T (2 * T) ∧
      ((range (n + 1)).image fun i => x i 0).card = Nd riemannZeta T (2 * T) ∧
      (∀ i ≤ n, ∀ j ≤ n, i ≤ j → x i 0 ≤ x j 0) ∧
      (∀ i ≤ n, ∀ j ≤ n, i < j → x i τ < x j τ) ∧
      (∀ i < n, let g := fun t => x (i + 1) t - x i t
        ContinuousOn g (Icc 0 τ) ∧ (∀ t ∈ Ioo 0 τ, 0 < g t) ∧
          ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ g t ∧ deriv g t ≤ 4 / g t) ∧
      (∀ i ≤ n, ∃ z ∈ nontrivialZeros riemannZeta T (2 * T), x i 0 = 2 * z.im) ∧
      (∀ i ≤ n, ∀ t ∈ Icc 0 τ, H t (x i t) = 0) ∧
      ∀ i ≤ n, x i τ ∈ Icc T (5 * T)

/-- Bound the short ordered pairs of real zeros at a small positive heat time.
The spacing cutoff is a uniform upper bound for the distance an initially
coincident adjacent pair can attain. The time varies with the observation height. -/
def H2 : Prop :=
  let Φ (u : ℝ) : ℝ :=
    ∑' n : ℕ, (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
      3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) *
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))
  let H (t z : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u * Real.cos (z * u)
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ᶠ T : ℝ in atTop,
    let τ := a / (Real.log T)^2
    ∀ s : Finset ℝ, (∀ v ∈ s, v ∈ Icc T (5 * T) ∧ H τ v = 0) →
      (((s.product s).filter fun p => p.1 < p.2 ∧ (p.2 - p.1)^2 ≤ 8 * τ).card : ℝ) ≤
        ε * (N riemannZeta T (2 * T) : ℝ)

theorem gap_square_le {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hCont : ContinuousOn g (Icc 0 τ))
    (hPos : ∀ t ∈ Ioo 0 τ, 0 < g t)
    (hDeriv : ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ g t ∧ deriv g t ≤ 4 / g t) :
    g τ ^ 2 ≤ g 0 ^ 2 + 8 * τ := by
  let f (t : ℝ) := g t ^ 2 - 8 * t
  have hf : ContinuousOn f (Icc 0 τ) := (hCont.pow 2).sub (continuous_const.mul continuous_id).continuousOn
  have hfd (t : ℝ) (ht : t ∈ interior (Icc 0 τ)) :
      HasDerivWithinAt f (2 * g t * deriv g t - 8) (interior (Icc 0 τ)) t := by
    rw [interior_Icc] at ht
    have hgt := (hDeriv t ht).1.hasDerivAt
    have hd : HasDerivAt f (2 * g t * deriv g t - 8) t := by
      have hp := (hgt.pow 2).sub ((hasDerivAt_id t).const_mul 8)
      have hf' : (g ^ 2 - fun y => 8 * id y) = f := by
        ext y
        rfl
      rw [← hf']
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hp
    exact hd.hasDerivWithinAt
  have hnonpos (t : ℝ) (ht : t ∈ interior (Icc 0 τ)) : 2 * g t * deriv g t - 8 ≤ 0 := by
    rw [interior_Icc] at ht
    have hg := hPos t ht
    have ht' := (le_div_iff₀ hg).mp (hDeriv t ht).2
    linarith only [ht', mul_comm (g t) (deriv g t)]
  have hAnti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) τ) hf hfd hnonpos
  have hBound := hAnti ⟨le_refl 0, hτ⟩ ⟨hτ, le_refl τ⟩ hτ
  dsimp [f] at hBound
  linarith only [hBound]

theorem card_equal_neighbors (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ i ≤ n, ∀ j ≤ n, i ≤ j → a i ≤ a j) :
    ((range n).filter fun i => a i = a (i+1)).card + ((range (n+1)).image a).card = n+1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih fun i hi j hj hij => ha i (by omega) j (by omega) hij
    have hEq : a (n+1) ∈ (range (n+1)).image a ↔ a n = a (n+1) := by
      constructor
      · intro hm
        obtain ⟨i, hi, hval⟩ := mem_image.mp hm
        have hin : i ≤ n := by have := mem_range.mp hi; omega
        have h₁ := ha i (by omega) n (by omega) hin
        have h₂ := ha n (by omega) (n+1) le_rfl (by omega)
        linarith
      · intro h
        exact mem_image.mpr ⟨n, mem_range.mpr (by omega), h⟩
    rw [range_add_one (n := n.succ), image_insert]
    conv_lhs => lhs; rw [range_add_one, filter_insert]
    by_cases h : a n = a (n+1)
    · rw [if_pos h, Finset.insert_eq_of_mem (hEq.mpr h), card_insert_of_notMem]
      · omega
      · simp
    · rw [if_neg h, card_insert_of_notMem (fun hm => h (hEq.mp hm))]
      omega

theorem packet_short_pairs (x : ℕ → ℝ → ℝ) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hOrder : ∀ i ≤ n, ∀ j ≤ n, i ≤ j → x i 0 ≤ x j 0)
    (hFinal : ∀ i ≤ n, ∀ j ≤ n, i < j → x i τ < x j τ)
    (hFlow : ∀ i < n, let g := fun t => x (i+1) t - x i t
      ContinuousOn g (Icc 0 τ) ∧ (∀ t ∈ Ioo 0 τ, 0 < g t) ∧
        ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ g t ∧ deriv g t ≤ 4 / g t)
    (s : Finset ℝ) (hMem : ∀ i ≤ n, x i τ ∈ s) :
    n+1 ≤ ((range (n+1)).image fun i => x i 0).card +
      ((s.product s).filter fun p => p.1 < p.2 ∧ (p.2 - p.1)^2 ≤ 8 * τ).card := by
  classical
  let d := (range n).filter fun i => x i 0 = x (i+1) 0
  let short := (s.product s).filter fun p => p.1 < p.2 ∧ (p.2 - p.1)^2 ≤ 8 * τ
  let pair (i : ℕ) := (x i τ, x (i+1) τ)
  have hd : d.card + ((range (n+1)).image fun i => x i 0).card = n+1 :=
    card_equal_neighbors (fun i => x i 0) n hOrder
  have hImage : d.image pair ⊆ short := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    have hlt := mem_range.mp hi₁
    obtain ⟨hc, hp, hDeriv⟩ := hFlow i hlt
    have hg := gap_square_le hτ.le hc hp hDeriv
    change (x (i+1) τ - x i τ)^2 ≤ (x (i+1) 0 - x i 0)^2 + 8*τ at hg
    rw [hi₂, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hg
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hMem i (by omega), hMem (i+1) (by omega)⟩,
      hFinal i (by omega) (i+1) (by omega) (by omega), hg⟩
  have hInj : Set.InjOn pair d := by
    intro i hi j hj hij
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have he := congrArg Prod.fst hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hFinal i hi'.le j hj'.le h).ne he |>.elim
    · exact h
    · exact (hFinal j hj'.le i hi'.le h).ne he.symm |>.elim
  have hCard := Finset.card_le_card hImage
  rw [card_image_of_injOn hInj] at hCard
  change n+1 ≤ _ + short.card
  omega

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1.H2 := by
  classical
  intro hTrack hShort k hk
  let q : ℝ := (k : ℝ) + 1
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨a, ha, ha₁, haT⟩ := hShort q⁻¹ (inv_pos.mpr hq)
  apply eventually_atTop.mp
  filter_upwards [hTrack a ha ha₁, haT, eventually_gt_atTop (1 : ℝ)] with T hTrackT hBound hT
  by_cases hN : N riemannZeta T (2 * T) = 0
  · simp [hN]
  obtain ⟨n, x, hn, hd, ho, hf, hFlow, _, hZeros, hv⟩ := hTrackT (Nat.pos_of_ne_zero hN)
  let τ := a / (Real.log T)^2
  have ht : 0 < τ := div_pos ha (sq_pos_of_pos (Real.log_pos hT))
  let s := (range (n+1)).image fun i => x i τ
  have hMem (i : ℕ) (hi : i ≤ n) : x i τ ∈ s :=
    mem_image_of_mem _ (mem_range.mpr (by omega))
  have hs := hBound s (by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hi' : i ≤ n := by have := mem_range.mp hi; omega
    exact ⟨hv i hi', hZeros i hi' τ ⟨ht.le, le_rfl⟩⟩)
  have hc := packet_short_pairs x n ht ho hf hFlow s hMem
  have hc' : (N riemannZeta T (2 * T) : ℝ) ≤ (Nd riemannZeta T (2 * T) : ℝ) +
      (((s.product s).filter fun p => p.1 < p.2 ∧ (p.2-p.1)^2 ≤ 8*τ).card : ℝ) := by
    rw [← hn, ← hd]
    exact_mod_cast hc
  have hDefect : (N riemannZeta T (2 * T) : ℝ) - Nd riemannZeta T (2 * T) ≤
      q⁻¹ * (N riemannZeta T (2 * T) : ℝ) := by
    linarith only [hc', hs]
  have hScaled := mul_le_mul_of_nonneg_left hDefect hq.le
  rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at hScaled
  have hRatio : (k : ℝ) * N riemannZeta T (2 * T) ≤
      ((k : ℝ)+1) * Nd riemannZeta T (2 * T) := by
    dsimp [q] at hScaled
    linarith only [hScaled]
  exact_mod_cast hRatio

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R3
