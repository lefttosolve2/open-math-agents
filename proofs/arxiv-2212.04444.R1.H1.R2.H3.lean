import OMAReductions.R_arxiv_2212_04444_R1_H1_R2

/-!
# Quantitative separation of consecutive odd planar phase transitions

Use the doubled-angle coordinates and a four-moment lower bound on entropy.
At nh ≥ 7/10 every strict competitor admits a deletion gaining more than
99/(1000 m), where n = 2m+1. A three-direction frame limits the relevant
exponents. A Lipschitz bound transfers the strict gain to a smaller exponent.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/247596 (via LTS Wiki)

section

open OMA.S_arxiv_2212_04444
open scoped BigOperators Topology

namespace FrameTransition

private noncomputable def momentX {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ((X i 0)^2 - (X i 1)^2)

private noncomputable def momentY {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, 2 * X i 0 * X i 1

namespace FrameCore

private def x₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  (X i 0)^2 - (X i 1)^2

private def y₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  2 * X i 0 * X i 1

private def dot {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  X i 0 * X j 0 + X i 1 * X j 1

private def dot₂ {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  x₂ X i * x₂ X j + y₂ X i * y₂ X j

private theorem unit {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (X i 0)^2 + (X i 1)^2 = 1 := by
  simpa only [Fin.sum_univ_two] using hX i

private theorem unit₂ {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (x₂ X i)^2 + (y₂ X i)^2 = 1 := by
  calc
    _ = ((X i 0)^2 + (X i 1)^2)^2 := by unfold x₂ y₂; ring
    _ = _ := by rw [unit hX i]; norm_num

private theorem dot_sq_le_one {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot X i j ^ 2 ≤ 1 := by
  let c := X i 0 * X j 1 - X i 1 * X j 0
  calc
    _ ≤ dot X i j ^ 2 + c^2 := le_add_of_nonneg_right (sq_nonneg c)
    _ = ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by unfold dot c; ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private theorem dot₂_eq {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot₂ X i j = 2 * dot X i j ^ 2 - 1 := by
  calc
    _ = 2 * dot X i j ^ 2 - ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by
      unfold dot₂ dot x₂ y₂
      ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private noncomputable def momentSq {N : ℕ} (X : Configuration N) : ℝ :=
  momentX X ^ 2 + momentY X ^ 2

private noncomputable def defectSum {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, dot X i j ^ 2 * (1 - dot X i j ^ 2)

private theorem defectSum_nonneg {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    0 ≤ defectSum X := by
  unfold defectSum
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dot_sq_le_one hX i j))

private theorem sum_dot₂ {N : ℕ} (X : Configuration N) (i : Fin N) :
    (∑ j, dot₂ X i j) = x₂ X i * momentX X + y₂ X i * momentY X := by
  change (∑ j, (x₂ X i * x₂ X j + y₂ X i * y₂ X j)) =
    x₂ X i * (∑ j, x₂ X j) + y₂ X i * (∑ j, y₂ X j)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_sum_dot₂ {N : ℕ} (X : Configuration N) :
    (∑ i, ∑ j, dot₂ X i j) = momentSq X := by
  simp only [sum_dot₂, Finset.sum_add_distrib, ← Finset.sum_mul, momentSq, pow_two]
  rfl

/-- Every list of an odd number of sign choices has a nonzero signed sum.
Replacing bounded real numbers by their signs bounds the loss in their first moment. -/
private theorem odd_sign_defect (k : ℕ) (d : Fin (2*k+1) → ℝ)
    (hd : ∀ j, (d j)^2 ≤ 1) : 1 - (∑ j, d j)^2 ≤ 2 * ∑ j, (1 - (d j)^2) := by
  classical
  let bit (j : Fin (2*k+1)) : ℤ := if 0 ≤ d j then 1 else 0
  let sign (j : Fin (2*k+1)) : ℤ := 2 * bit j - 1
  let σ (j : Fin (2*k+1)) : ℝ := sign j
  have hcount : (∑ j, sign j) = 2 * (∑ j, bit j) - ((2*k+1 : ℕ) : ℤ) := by
    simp [sign, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsign : 1 ≤ |∑ j, σ j| := by
    have hne : (∑ j, sign j) ≠ 0 := by
      intro hz
      push_cast at hcount
      omega
    have h : (1 : ℤ) ≤ |∑ j, sign j| := by
      rcases lt_or_gt_of_ne hne with hn | hp
      · rw [abs_of_neg hn]; omega
      · rw [abs_of_pos hp]; omega
    change (1 : ℝ) ≤ |∑ j, (sign j : ℝ)|
    exact_mod_cast h
  have herror (j : Fin (2*k+1)) : |σ j - d j| ≤ 1 - (d j)^2 := by
    have ha : |d j| ≤ 1 := by nlinarith [hd j, sq_abs (d j), abs_nonneg (d j)]
    have hs : (d j)^2 ≤ |d j| := by
      nlinarith [sq_abs (d j), mul_nonneg (abs_nonneg (d j)) (sub_nonneg.mpr ha)]
    by_cases h : 0 ≤ d j
    · have h' : d j ≤ 1 := abs_le.mp ha |>.2
      have hσ : σ j = 1 := by norm_num [σ, sign, bit, h]
      rw [hσ, abs_of_nonneg (sub_nonneg.mpr h')]
      rw [abs_of_nonneg h] at hs
      linarith
    · have h' : -1 ≤ d j := abs_le.mp ha |>.1
      have hσ : σ j = -1 := by simp [σ, sign, bit, h]
      rw [hσ, abs_of_nonpos (by linarith : -1 - d j ≤ 0)]
      rw [abs_of_neg (lt_of_not_ge h)] at hs
      linarith
  have herr := (Finset.abs_sum_le_sum_abs (fun j => σ j - d j) Finset.univ).trans
    (Finset.sum_le_sum fun j _ => herror j)
  rw [Finset.sum_sub_distrib] at herr
  have htri : |∑ j, σ j| ≤ |(∑ j, σ j) - ∑ j, d j| + |∑ j, d j| := by
    calc
      _ = |((∑ j, σ j) - (∑ j, d j)) + ∑ j, d j| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have habs : 1 - |∑ j, d j| ≤ ∑ j, (1 - (d j)^2) := by linarith
  nlinarith only [habs, sq_abs (∑ j, d j), sq_nonneg (|∑ j, d j| - 1)]

private theorem defect_estimate (k : ℕ) {X : Configuration (2*k+1)} (hX : UnitConfiguration X) :
    ((2*k+1 : ℕ) : ℝ) * (1 - momentSq X) ≤ 8 * defectSum X := by
  have hrow (i : Fin (2*k+1)) :
      1 - momentSq X ≤ 8 * ∑ j, dot X i j ^ 2 * (1 - dot X i j ^ 2) := by
    have hs (j : Fin (2*k+1)) : (dot₂ X i j)^2 ≤ 1 := by
      rw [dot₂_eq hX]
      nlinarith only [dot_sq_le_one hX i j, sq_nonneg (dot X i j),
        mul_nonneg (sq_nonneg (dot X i j)) (sub_nonneg.mpr (dot_sq_le_one hX i j))]
    have hproj : (∑ j, dot₂ X i j)^2 ≤ momentSq X := by
      rw [sum_dot₂]
      let c := x₂ X i * momentY X - y₂ X i * momentX X
      calc
        _ ≤ (x₂ X i * momentX X + y₂ X i * momentY X)^2 + c^2 :=
          le_add_of_nonneg_right (sq_nonneg c)
        _ = ((x₂ X i)^2 + (y₂ X i)^2) * momentSq X := by unfold c momentSq; ring
        _ = _ := by rw [unit₂ hX i, one_mul]
    have hpoly (j : Fin (2*k+1)) :
        1 - (dot₂ X i j)^2 = 4 * (dot X i j ^ 2 * (1 - dot X i j ^ 2)) := by
      rw [dot₂_eq hX]
      ring
    have h := odd_sign_defect k (dot₂ X i) hs
    simp_rw [hpoly, ← Finset.mul_sum] at h
    linarith
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*k+1)))) fun i _ => hrow i
  simpa only [defectSum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using h

private noncomputable def total (p : ℝ) {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, Real.rpow |dot X i j| p

private theorem potential_add_card (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) : framePotential p X + (N : ℝ) = total p X := by
  have hc : (∑ _ : Fin N, (1 : ℝ)) = N := by simp
  unfold framePotential total
  simp only [Fin.sum_univ_two]
  change (∑ i, ∑ j ∈ Finset.univ.erase i, Real.rpow |dot X i j| p) + (N : ℝ) =
    ∑ i, ∑ j, Real.rpow |dot X i j| p
  rw [← hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hdiag : Real.rpow |dot X i i| p = 1 := by
    have h : dot X i i = 1 := by
      unfold dot
      rw [← pow_two, ← pow_two, unit hX i]
    rw [h, abs_one]
    exact Real.one_rpow _
  rw [← hdiag]
  exact Finset.sum_erase_add _ _ hi

private theorem dot_rpow_two {N : ℕ} (X : Configuration N) (i j : Fin N) :
    Real.rpow |dot X i j| 2 = dot X i j ^ 2 := by
  calc
    _ = |dot X i j| ^ (2 : ℕ) := Real.rpow_natCast _ _
    _ = _ := sq_abs _

private theorem total_two {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    total 2 X = ((N : ℝ)^2 + momentSq X) / 2 := by
  have hpow (i j : Fin N) : Real.rpow |dot X i j| 2 = (1 + dot₂ X i j) / 2 := by
    rw [dot_rpow_two, dot₂_eq hX]
    ring
  have hterm (i : Fin N) :
      (∑ j, Real.rpow |dot X i j| 2) = ((N : ℝ) + ∑ j, dot₂ X i j) / 2 := by
    simp only [hpow, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [total, hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_sum_dot₂]
  simp [nsmul_eq_mul, pow_two]

private theorem power_gain (t p : ℝ) (ht : 0 ≤ t) (htsq : t^2 ≤ 1) (hp : 0 < p)
    (hp' : p ≤ 2) : t^2 + ((2-p)/2) * (t^2 * (1-t^2)) ≤ Real.rpow t p := by
  by_cases hz : t = 0
  · simp [hz, Real.zero_rpow hp.ne']
  have ha : 0 < t^2 := (sq_pos_of_pos (lt_of_le_of_ne ht (Ne.symm hz)))
  let δ : ℝ := (2-p)/2
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hb : (t^2 : ℝ) ^ δ ≤ 1 - δ * (1-t^2) := by
    have h := rpow_one_add_le_one_add_mul_self (s := t^2 - 1)
      (by linarith only [sq_nonneg t]) hδ₀ hδ₁
    rw [show 1 + (t^2 - 1) = t^2 by ring] at h
    convert h using 1 <;> ring
  have haq : t^2 ≤ (t^2 : ℝ) ^ (p/2) := by
    calc
      _ = (t^2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha htsq (by linarith)
  have hfactor : (t^2 : ℝ) ^ (p/2) * (t^2 : ℝ) ^ δ = t^2 := by
    rw [← Real.rpow_add ha, show p/2 + δ = 1 by unfold δ; ring, Real.rpow_one]
  have hg := mul_le_mul haq (show δ * (1-t^2) ≤ 1 - (t^2 : ℝ)^δ by linarith)
    (mul_nonneg hδ₀ (sub_nonneg.mpr htsq)) (Real.rpow_nonneg ha.le _)
  have hr : (t^2 : ℝ) ^ (p/2) * (1 - (t^2 : ℝ) ^ δ) =
      (t^2 : ℝ) ^ (p/2) - t^2 := by rw [mul_sub, mul_one, hfactor]
  rw [hr] at hg
  have hpow : (t^2 : ℝ) ^ (p/2) = Real.rpow t p := by
    rw [← Real.rpow_natCast_mul ht 2]
    congr 1 <;> push_cast <;> ring
  rw [hpow] at hg
  dsimp [δ] at hg
  calc
    _ = t^2 + t^2 * ((2-p)/2 * (1-t^2)) := by ring
    _ ≤ t^2 + (Real.rpow t p - t^2) := add_le_add_right hg _
    _ = _ := by ring

private theorem total_gain (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) (hp : 0 < p) (hp' : p ≤ 2) :
    total 2 X + ((2-p)/2) * defectSum X ≤ total p X := by
  have h (i j : Fin N) :
      Real.rpow |dot X i j| 2 + ((2-p)/2) * (dot X i j ^ 2 * (1 - dot X i j ^ 2))
        ≤ Real.rpow |dot X i j| p := by
    have hterm := power_gain |dot X i j| p (abs_nonneg _) (by rw [sq_abs]; exact dot_sq_le_one hX i j) hp hp'
    rw [sq_abs] at hterm
    simpa only [dot_rpow_two] using hterm
  have hsum : (∑ i, ∑ j, (Real.rpow |dot X i j| 2 +
      ((2-p)/2) * (dot X i j ^ 2 * (1 - dot X i j ^ 2)))) ≤ total p X := by
    unfold total
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simpa only [total, defectSum, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

end FrameCore
private theorem axis_pointX (k : ℕ) (i : Fin (2*k+1)) :
    (repeatedAxes k i 0)^2 - (repeatedAxes k i 1)^2 =
      (if i.val ≤ k then (1:ℝ) else -1) := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_pointY (k : ℕ) (i : Fin (2*k+1)) :
    2 * repeatedAxes k i 0 * repeatedAxes k i 1 = 0 := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_unit (k : ℕ) : UnitConfiguration (repeatedAxes k) := by
  intro i
  by_cases h : i.val ≤ k <;> simp [repeatedAxes, h]

private theorem axis_momentX (k : ℕ) : momentX (repeatedAxes k) = 1 := by
  unfold momentX
  simp_rw [axis_pointX]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ k then (1:ℝ) else -1)]
  rw [show 2*k+1=(k+1)+k by omega, Finset.sum_range_add]
  have hl (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (if i ≤ k then (1:ℝ) else -1) = 1 :=
    if_pos (by have := Finset.mem_range.mp hi; omega)
  have hr (i : ℕ) : ¬ k+1+i ≤ k := by omega
  rw [Finset.sum_congr rfl hl]
  simp [hr, nsmul_eq_mul]

private theorem axis_momentY (k : ℕ) : momentY (repeatedAxes k) = 0 := by
  simp [momentY,axis_pointY]

private theorem axis_power (k : ℕ) {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes k) = framePotential 2 (repeatedAxes k) := by
  unfold framePotential
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k <;>
    simp [repeatedAxes, hi, hj, Real.zero_rpow hp.ne']

private theorem tight_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Configuration (2*k+1), UnitConfiguration X ∧ momentX X = 0 ∧ momentY X = 0 := by
  let a : Fin (2*k+1) := ⟨0,by omega⟩
  let b : Fin (2*k+1) := ⟨1,by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
  have ha : a.val ≤ k := by simp [a]
  have hb : b.val ≤ k := by simpa [b] using hk
  let X : Configuration (2*k+1) := fun i c =>
    if i = a then (if c = 0 then Real.sqrt 3 / 2 else 1/2)
    else if i = b then (if c = 0 then Real.sqrt 3 / 2 else -(1/2))
    else repeatedAxes k i c
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hx (i : Fin (2*k+1)) : (X i 0)^2-(X i 1)^2 =
      ((repeatedAxes k i 0)^2-(repeatedAxes k i 1)^2) -
      (if i=a then (1/2:ℝ) else 0) - (if i=b then (1/2:ℝ) else 0) := by
    by_cases h : i=a
    · subst i; simp [X,hab,axis_pointX,ha] <;> nlinarith only [sq]
    by_cases h' : i=b
    · subst i; simp [X,hab.symm,axis_pointX,hb] <;> nlinarith only [sq]
    · simp [X,h,h']
  have hy (i : Fin (2*k+1)) : 2*X i 0*X i 1 =
      (if i=a then Real.sqrt 3/2 else 0) - (if i=b then Real.sqrt 3/2 else 0) := by
    by_cases h : i=a
    · subst i; simp [X,hab] <;> ring
    by_cases h' : i=b
    · subst i; simp [X,hab.symm] <;> ring
    · simp [X,h,h',axis_pointY]
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = a
    · subst i; simp [X,Fin.sum_univ_two] <;> nlinarith only [sq]
    by_cases h' : i = b
    · subst i; simp [X,hab.symm,Fin.sum_univ_two] <;> nlinarith only [sq]
    · simpa only [X, if_neg h, if_neg h'] using axis_unit k i
  · unfold momentX
    simp_rw [hx]
    simp only [Finset.sum_sub_distrib]
    have haxis := axis_momentX k
    simp only [momentX, Finset.sum_sub_distrib] at haxis
    rw [haxis]
    simp <;> ring
  · unfold momentY
    simp_rw [hy]
    simp [Finset.sum_sub_distrib]
/-- The first transition lies in a uniform interval of width O(1/k). -/
private theorem transition_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 - 8 / (((2*k+1 : ℕ) : ℝ)) ≤ transition k ∧ transition k ≤ 2 := by
  let S : Set ℝ := {p₀ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2*k+1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X}
  change _ ≤ sSup S ∧ sSup S ≤ _
  let N : ℝ := ((2*k+1 : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have axis₂ : framePotential 2 (repeatedAxes k) + N = (N^2+1) / 2 := by
    rw [FrameCore.potential_add_card 2 (axis_unit k), FrameCore.total_two (axis_unit k)]
    simp [FrameCore.momentSq, axis_momentX, axis_momentY, N]
  have hupper : ∀ b ∈ S, b ≤ 2 := by
    intro b hb
    by_contra! h
    obtain ⟨X, hX, hx, hy⟩ := tight_exists k hk
    have hX₂ : framePotential 2 X + N = N^2/2 := by
      rw [FrameCore.potential_add_card 2 hX, FrameCore.total_two hX]
      simp [FrameCore.momentSq, hx, hy, N]
    have hle := hb 2 (by norm_num) h X hX
    linarith only [axis₂, hX₂, hle]
  have hmem : 2 - 8/N ∈ S := by
    intro p hp hlim X hX
    have hp₂ : p ≤ 2 := by linarith [div_nonneg (show (0:ℝ) ≤ 8 by norm_num) hN.le]
    have hδ : 4/N ≤ (2-p)/2 := by
      linarith only [hlim, show 8/N = 2*(4/N) by ring]
    have hd := FrameCore.defectSum_nonneg hX
    have hpairs : N * (1 - FrameCore.momentSq X) ≤ 8 * FrameCore.defectSum X :=
      FrameCore.defect_estimate k hX
    have hg : (1 - FrameCore.momentSq X) / 2 ≤ ((2-p)/2) * FrameCore.defectSum X := by
      calc
        _ ≤ (4 * FrameCore.defectSum X) / N := by
          apply (le_div_iff₀ hN).2
          nlinarith only [hpairs]
        _ = (4/N) * FrameCore.defectSum X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hδ hd
    have hX₂ : FrameCore.total 2 X = (N^2 + FrameCore.momentSq X)/2 :=
      FrameCore.total_two hX
    have hXₚ : framePotential p X + N = FrameCore.total p X :=
      FrameCore.potential_add_card p hX
    rw [axis_power k hp]
    linarith only [hg, FrameCore.total_gain p hX hp hp₂, hX₂, hXₚ, axis₂]
  exact ⟨le_csSup ⟨2, hupper⟩ hmem, csSup_le ⟨2 - 8/N, hmem⟩ hupper⟩

end FrameTransition

end


section

open scoped BigOperators

namespace FrameCompetitor

theorem exp_gain_le {t : ℝ} (ht : t < 1) :
    Real.exp t - 1 ≤ t / (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hexp : Real.exp t ≤ Real.exp (-Real.log (1 - t)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log hpos] at hexp
  calc
    _ ≤ (1 - t)⁻¹ - 1 := sub_le_sub_right hexp _
    _ = _ := by field_simp [hpos.ne'] <;> ring

theorem log_hundred_thousand_lt_twelve : Real.log 100000 < 12 := by
  have hlog2 : Real.log 2 < 7 / 10 := by
    linarith only [Real.log_two_lt_d9]
  have hx : Real.log (100000 : ℝ) < Real.log ((2 : ℝ) ^ (17 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hx
  norm_num at hx
  linarith

theorem scaled_log_lt {n : ℝ} (hn : 100001 ≤ n) : Real.log (n - 1) / n < 1 / 1000 := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n - 1) / 100000 by positivity)
  have heq : n - 1 = 100000 * ((n - 1) / 100000) := by ring
  have hlog' : Real.log (n - 1) = Real.log 100000 + Real.log ((n - 1) / 100000) := by
    conv_lhs => rw [heq]
    rw [Real.log_mul (by norm_num) (by positivity)]
  rw [div_lt_iff₀ hn₀]
  linarith [log_hundred_thousand_lt_twelve]

theorem log_cross_term {n : ℝ} (hn : 100001 ≤ n) :
    -Real.log ((1 - 1 / (n - 1)) / 2) < 701 / 1000 := by
  have hn₁ : 0 < n - 1 := by linarith
  have hn₂ : 0 < n - 2 := by linarith
  have hlog2 : Real.log 2 < 7 / 10 := by
    linarith only [Real.log_two_lt_d9]
  have hrsmall : 1 / (n - 1) < 1 := (div_lt_iff₀ hn₁).mpr (by linarith)
  have hb₀ : 0 < (1 - 1 / (n - 1)) / 2 := by linarith
  have hb_inv : 1 / ((1 - 1 / (n - 1)) / 2) = 2 * (1 + 1 / (n - 2)) := by
    apply (div_eq_iff hb₀.ne').mpr
    field_simp [hn₁.ne', hn₂.ne']
    <;> ring
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 1 / (n - 2) by positivity)
  have hfrac : 1 / (n - 2) ≤ 1 / 99999 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  calc
    -Real.log ((1 - 1 / (n - 1)) / 2) =
        Real.log (1 / ((1 - 1 / (n - 1)) / 2)) := by
          simpa only [one_div] using (Real.log_inv ((1-1/(n-1))/2)).symm
    _ = Real.log 2 + Real.log (1 + 1 / (n - 2)) := by
      rw [hb_inv, Real.log_mul (by norm_num) (by positivity)]
    _ < 701 / 1000 := by linarith

theorem first_correction {n x : ℝ} (hn : 100001 ≤ n) (hx₀ : 0 ≤ x)
    (hx : x < (7/10) * (701 / 1000) / n) :
    (n - 2) * (Real.exp x - 1) < 496 / 1000 := by
  have hn₀ : 0 < n := by linarith
  have hn₂ : 0 < n - 2 := by linarith
  have hx_small : x < 46 / 10000 := by
    apply hx.trans_le
    rw [div_le_iff₀ hn₀]
    linarith
  have hx_lt_one : x < 1 := by linarith
  have hx_denom : (1 - 46 / 10000 : ℝ) ≤ 1 - x := by linarith
  have hx_ratio : x / (1 - x) ≤ x / (1 - 46 / 10000) :=
    div_le_div_of_nonneg_left hx₀ (by norm_num) hx_denom
  have hx_prod : (n - 2) * x ≤ (7/10) * (701 / 1000) := by
    have hx_mul : x * n < (7/10) * (701 / 1000) := (lt_div_iff₀ hn₀).mp hx
    linarith
  calc
    _ ≤ (n - 2) * (x / (1 - x)) :=
      mul_le_mul_of_nonneg_left (exp_gain_le hx_lt_one) hn₂.le
    _ ≤ (n - 2) * (x / (1 - 46 / 10000)) := mul_le_mul_of_nonneg_left hx_ratio hn₂.le
    _ = ((n - 2) * x) / (1 - 46 / 10000) := by ring
    _ ≤ ((7/10) * (701 / 1000)) / (1 - 46 / 10000) :=
      div_le_div_of_nonneg_right hx_prod (by norm_num)
    _ < _ := by norm_num

theorem second_correction {y : ℝ} (hy : y < 2/1000) :
    (Real.exp y - 1) / 2 < 4 / 1000 := by
  have hy_one : y < 1 := by linarith
  have hy_ratio : y / (1 - y) < (2/1000) / (1 - 2/1000) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith only [exp_gain_le hy_one, hy_ratio]

theorem threeDirection_inequality {n : ℝ} (hn : 100001 ≤ n) :
    let r : ℝ := 1 / (n - 1)
    let b := (1 - r) / 2
    let q := 1 - (7/10) / n
    2 * b ^ q + (n - 1) / 2 * r ^ (2 * q) < 1 := by
  let r : ℝ := 1 / (n - 1)
  let b : ℝ := (1 - r) / 2
  let q : ℝ := 1 - (7/10) / n
  change 2 * b ^ q + (n - 1) / 2 * r ^ (2 * q) < 1
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by dsimp [r]; rw [div_lt_iff₀ hn₁]; linarith
  have hb₀ : 0 < b := by dsimp [b]; linarith
  have hb₁ : b ≤ 1 := by dsimp [b]; linarith
  have hr_cancel : (n - 1) * r = 1 := by dsimp [r]; field_simp [hn₁.ne']
  have hb_cancel : (n - 1) * (2 * b) = n - 2 := by
    dsimp [b]
    nlinarith only [hr_cancel]
  let x : ℝ := (7/10) * (-Real.log b) / n
  let y : ℝ := (7/5) * Real.log (n - 1) / n
  have hx₀ : 0 ≤ x := by
    have hlog := Real.log_nonpos hb₀.le hb₁
    exact div_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hlog)) hn₀.le
  have hx_bound : x < (7/10) * (701 / 1000) / n := by
    dsimp [x]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (log_cross_term hn) (by norm_num)) hn₀
  have hy_small : y < 2/1000 := by
    have hy := mul_lt_mul_of_pos_left (scaled_log_lt hn) (show (0 : ℝ) < 7/5 by norm_num)
    calc
      y = (7/5)*(Real.log (n-1)/n) := by dsimp [y]; ring
      _ < (7/5)*(1/1000) := hy
      _ < 2/1000 := by norm_num
  have hfirst := first_correction hn hx₀ hx_bound
  have hsecond := second_correction hy_small
  have hbp : b ^ q = b * Real.exp x := by
    rw [Real.rpow_def_of_pos hb₀]
    have heq : Real.log b * q = Real.log b + x := by dsimp [q, x]; ring
    rw [heq, Real.exp_add, Real.exp_log hb₀]
  have hrp : r ^ (2 * q) = r ^ (2 : ℕ) * Real.exp y := by
    have hsq : r ^ (2 : ℕ) = Real.exp (Real.log r * 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr₀] <;> norm_num
    have hrl : Real.log r = -Real.log (n - 1) := by dsimp [r]; simp [one_div, Real.log_inv]
    have heq : Real.log r * (2 * q) = Real.log r * (2 : ℝ) + y := by
      rw [hrl]
      dsimp [q, y]
      ring
    rw [hsq, Real.rpow_def_of_pos hr₀, heq, Real.exp_add]
  apply (mul_lt_mul_iff_right₀ hn₁).mp
  rw [mul_one, hbp, hrp]
  have hcross : (n - 1) * ((n - 1) / 2 * r ^ (2 : ℕ)) = 1 / 2 := by
    calc
      _ = ((n - 1) * r) ^ 2 / 2 := by ring
      _ = 1 / 2 := by rw [hr_cancel]; norm_num
  calc
    _ = (n - 2) * Real.exp x + Real.exp y / 2 := by
      calc
        _ = ((n - 1) * (2 * b)) * Real.exp x +
             ((n - 1) * ((n - 1) / 2 * r ^ (2 : ℕ))) * Real.exp y := by ring
        _ = _ := by rw [hb_cancel, hcross]; ring
    _ < n - 1 := by nlinarith only [hfirst, hsecond]

end FrameCompetitor

namespace FrameTransition
open OMA.S_arxiv_2212_04444

private abbrev CompetitorIndex (m : ℕ) := Fin 1 ⊕ (Fin m ⊕ Fin m)

private def competitorIndexEquiv (m : ℕ) : Fin (2 * m + 1) ≃ CompetitorIndex m :=
  ((Equiv.sumCongr (Equiv.refl (Fin 1))
    (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m))).trans
      ((finSumFinEquiv : Fin 1 ⊕ Fin (m + m) ≃ Fin (1 + (m + m))).trans
        (finCongr (by omega)))).symm

private def competitorRow {m : ℕ} (a c : ℝ) : CompetitorIndex m → Fin 2 → ℝ
  | Sum.inl _ => ![1, 0]
  | Sum.inr (Sum.inl _) => ![a, c]
  | Sum.inr (Sum.inr _) => ![a, -c]

private def competitorDot {m : ℕ} (a c : ℝ) (i j : CompetitorIndex m) : ℝ :=
  competitorRow a c i 0 * competitorRow a c j 0 +
  competitorRow a c i 1 * competitorRow a c j 1

private theorem competitor_axes (m : ℕ) {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes m) = 2 * (m : ℝ) ^ 2 := by
  rw [axis_power m hp]
  have h := (FrameCore.potential_add_card 2 (axis_unit m)).trans
    (FrameCore.total_two (axis_unit m))
  simp [FrameCore.momentSq, axis_momentX, axis_momentY, Nat.cast_add, Nat.cast_mul] at h
  nlinarith only [h]

private theorem competitor_total {m : ℕ} {a c r p : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (ha2 : a ^ 2 = (1 - r) / 2)
    (hc2 : c ^ 2 = (1 + r) / 2) :
    (∑ i : CompetitorIndex m, ∑ j : CompetitorIndex m,
      Real.rpow |competitorDot a c i j| p) =
    1 + 2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) * a ^ p + 2 * (m : ℝ) ^ 2 * r ^ p := by
  have hn : a * a + c * c = 1 := by nlinarith only [ha2, hc2]
  have hm : a * a + -c * -c = 1 := by nlinarith only [ha2, hc2]
  have hcross₁ : a * a + c * -c = -r := by nlinarith only [ha2, hc2]
  have hcross₂ : a * a + -c * c = -r := by nlinarith only [ha2, hc2]
  have hcrossSq : a ^ 2 - c ^ 2 = -r := by linarith only [ha2, hc2]
  have hcrossVal : |a ^ 2 - c ^ 2| = r := by rw [hcrossSq, abs_neg, abs_of_nonneg hr]
  simp only [Fintype.sum_sum_type, competitorDot, competitorRow]
  simp [hn, hm, hcross₁, hcross₂, abs_of_nonneg ha, abs_of_nonneg hr,
    hcrossVal, nsmul_eq_mul, Real.one_rpow]
  <;> ring_nf <;> rw [hcrossVal]

set_option maxHeartbeats 1000000 in
private theorem configuration_energy (m : ℕ) {p r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∃ X : Configuration (2 * m + 1), UnitConfiguration X ∧
      framePotential p X = 2 * (m : ℝ) * ((m : ℝ) - 1) +
        4 * (m : ℝ) * ((1 - r) / 2) ^ (p / 2) + 2 * (m : ℝ) ^ 2 * r ^ p := by
  let a := Real.sqrt ((1 - r) / 2)
  let c := Real.sqrt ((1 + r) / 2)
  let e := competitorIndexEquiv m
  let X : Configuration (2 * m + 1) := fun i => competitorRow a c (e i)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  have hc2 : c ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hunit : UnitConfiguration X := by
    intro i
    change (∑ j, (competitorRow a c (e i) j) ^ 2) = 1
    rw [Fin.sum_univ_two]
    rcases e i with _ | (_ | _) <;>
      simp [competitorRow] <;> nlinarith only [ha2, hc2]
  have hb : a ^ p = ((1 - r) / 2) ^ (p / 2) := by
    calc
      _ = a ^ (2 * (p / 2)) := by rw [show (2 : ℝ) * (p / 2) = p by ring]
      _ = (a ^ (2 : ℕ)) ^ (p / 2) := by rw [Real.rpow_mul ha, show (2 : ℝ) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      _ = _ := by rw [ha2]
  have hunfold : FrameCore.total p X =
      ∑ i : CompetitorIndex m, ∑ j : CompetitorIndex m,
        Real.rpow |competitorDot a c i j| p := by
    change (∑ i, ∑ j, Real.rpow |competitorDot a c (e i) (e j)| p) = _
    calc
      _ = ∑ i, ∑ j : CompetitorIndex m, Real.rpow |competitorDot a c (e i) j| p := by
        exact Finset.sum_congr rfl fun i _ =>
          e.sum_comp (fun j : CompetitorIndex m => Real.rpow |competitorDot a c (e i) j| p)
      _ = _ := e.sum_comp (fun i : CompetitorIndex m =>
        ∑ j : CompetitorIndex m, Real.rpow |competitorDot a c i j| p)
  refine ⟨X, hunit, ?_⟩
  have h := (FrameCore.potential_add_card p hunit).trans
    (hunfold.trans (competitor_total ha hr ha2 hc2))
  rw [hb] at h
  simp [Nat.cast_add, Nat.cast_mul] at h
  nlinarith only [h]

theorem explicit_competitor : ∀ k : ℕ, 49999 ≤ k →
    ∃ X : Configuration (2 * (k + 1) + 1), UnitConfiguration X ∧
      framePotential (2 - (7/5) / (2 * (k : ℝ) + 3)) X <
      framePotential (2 - (7/5) / (2 * (k : ℝ) + 3)) (repeatedAxes (k + 1)) := by
  intro k hk
  let m := k + 1
  let n : ℝ := 2 * (k : ℝ) + 3
  let r : ℝ := 1 / (n - 1)
  let b : ℝ := (1 - r) / 2
  let q : ℝ := 1 - (7/10) / n
  let p : ℝ := 2 - (7/5) / n
  have hn : 100001 ≤ n := by
    have hk' : (49999 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [n]
    linarith
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by dsimp [r]; rw [div_le_iff₀ hn₁]; linarith
  have hp : 0 < p := by
    dsimp [p]
    rw [sub_pos, div_lt_iff₀ hn₀]
    linarith
  have hm : (m : ℝ) = (n - 1) / 2 := by
    dsimp [m, n]
    push_cast
    ring
  have hhalf : p / 2 = q := by dsimp [p, q]; ring
  have hq : p = 2 * q := by linarith only [hhalf]
  have hgain : 2 * b ^ q + (m : ℝ) * r ^ (2 * q) < 1 := by
    rw [hm]
    exact FrameCompetitor.threeDirection_inequality hn
  obtain ⟨X, hX, hE⟩ := configuration_energy m (p := p) hr₀ hr₁
  refine ⟨X, hX, ?_⟩
  change framePotential p X < framePotential p (repeatedAxes m)
  rw [hE, competitor_axes m hp, hhalf, hq]
  change 2 * (m : ℝ) * ((m : ℝ) - 1) + 4 * (m : ℝ) * b ^ q +
    2 * (m : ℝ) ^ 2 * r ^ (2 * q) < 2 * (m : ℝ) ^ 2
  have hm₀ : (0 : ℝ) < 2 * (m : ℝ) := by dsimp [m]; positivity
  nlinarith only [mul_lt_mul_of_pos_left hgain hm₀]

end FrameTransition

end


section

open scoped BigOperators

namespace FrameDeletion

noncomputable def entropy (d : ℝ) : ℝ :=
  -(1 + d) * Real.log ((1 + d) / 2)

noncomputable def correction (h d : ℝ) : ℝ :=
  2 * (((1 + d) / 2) ^ (1 - h) - (1 + d) / 2)

theorem row_entropy {d : ℝ} (hd : -1 ≤ d) :
    Real.log 2 - d ^ 2 - (1 - Real.log 2) * d ≤ entropy d := by
  by_cases he : d = -1
  · subst d
    norm_num [entropy]
    <;> ring
  have hdpos : 0 < 1 + d := by
    have hlt : -1 < d := lt_of_le_of_ne hd (Ne.symm he)
    linarith
  have hlog : Real.log (1 + d) ≤ d := by
    simpa using Real.log_le_sub_one_of_pos hdpos
  have hmul := mul_le_mul_of_nonneg_left hlog hdpos.le
  unfold entropy
  rw [Real.log_div hdpos.ne' (by norm_num)]
  nlinarith only [hmul]

theorem correction_entropy {h d : ℝ} (hd : -1 ≤ d) (hh : h < 1) :
    h * entropy d ≤ correction h d := by
  by_cases he : d = -1
  · subst d
    have hp : (1 - h : ℝ) ≠ 0 := (sub_pos.mpr hh).ne'
    norm_num [entropy, correction, Real.zero_rpow hp]
  let t : ℝ := (1 + d) / 2
  have ht : 0 < t := by
    have hlt : -1 < d := lt_of_le_of_ne hd (Ne.symm he)
    dsimp [t]
    linarith
  have hgain := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h * Real.log t)) ht.le
  have hpower : t ^ (1 - h) = t * Real.exp (-h * Real.log t) := by
    rw [Real.rpow_def_of_pos ht, show Real.log t * (1 - h) = Real.log t + (-h * Real.log t) by ring,
      Real.exp_add, Real.exp_log ht]
  have hT : 1 + d = 2 * t := by dsimp [t]; ring
  change h * (-(1 + d) * Real.log t) ≤ 2 * (t ^ (1 - h) - t)
  rw [hpower, hT]
  nlinarith only [hgain]

theorem row_correction {ι : Type*} (indices : Finset ι) (d : ι → ℝ)
    {h ρ : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h < 1)
    (hd : ∀ i ∈ indices, -1 ≤ d i) (hs : (∑ i ∈ indices, d i) ≤ ρ - 1) :
    h * ((indices.card : ℝ) * Real.log 2 - (∑ i ∈ indices, (d i) ^ 2) +
      (1 - Real.log 2) * (1 - ρ)) ≤ ∑ i ∈ indices, correction h (d i) := by
  have hL : 0 ≤ 1 - Real.log 2 := by linarith only [Real.log_two_lt_d9]
  have hterm (i : ι) (hi : i ∈ indices) :
      h * (Real.log 2 - (d i) ^ 2 - (1 - Real.log 2) * d i) ≤ correction h (d i) :=
    (mul_le_mul_of_nonneg_left (row_entropy (hd i hi)) hh₀).trans (correction_entropy (hd i hi) hh₁)
  have hpoly :
      (∑ i ∈ indices, (Real.log 2 - (d i) ^ 2 - (1 - Real.log 2) * d i)) =
        (indices.card : ℝ) * Real.log 2 - (∑ i ∈ indices, (d i) ^ 2) -
        (1 - Real.log 2) * (∑ i ∈ indices, d i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul]
  calc
    _ ≤ h * (∑ i ∈ indices, (Real.log 2 - (d i) ^ 2 - (1 - Real.log 2) * d i)) := by
      rw [hpoly]
      apply mul_le_mul_of_nonneg_left _ hh₀
      have h := mul_le_mul_of_nonneg_left hs hL
      linarith
    _ = ∑ i ∈ indices, h * (Real.log 2 - (d i) ^ 2 - (1 - Real.log 2) * d i) :=
      Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum hterm

end FrameDeletion

open scoped BigOperators

namespace FrameDeletion

def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

noncomputable def quadraticChange (s u v : ℝ × ℝ) : ℝ :=
  -s.1 * (u.1 + v.1) - s.2 * (u.2 + v.2) +
    ((u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2) / 2

noncomputable def vectorSum {k : ℕ} (u : Fin k → ℝ × ℝ) : ℝ × ℝ :=
  (∑ i, (u i).1, ∑ i, (u i).2)

theorem sum_change {k : ℕ} (s : ℝ × ℝ) (u v : Fin k → ℝ × ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ j, dot (v j) (v j) = 1) :
    (∑ i, ∑ j, quadraticChange s (u i) (v j)) =
      -(k : ℝ) * (dot s (vectorSum u) + dot s (vectorSum v)) +
      (k : ℝ) ^ 2 + dot (vectorSum u) (vectorSum v) := by
  have hpoint (i j : Fin k) :
      quadraticChange s (u i) (v j) =
        -(s.1 * (u i).1) - s.2 * (u i).2 - s.1 * (v j).1 - s.2 * (v j).2 +
          1 + (u i).1 * (v j).1 + (u i).2 * (v j).2 := by
    have hui := hu i
    have hvj := hv j
    unfold dot at hui hvj
    unfold quadraticChange
    nlinarith only [hui, hvj]
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, dot, vectorSum]
  ring

theorem sum_change_upper {k : ℕ} (hk : 1 ≤ k)
    {s e : ℝ × ℝ} (u v : Fin k → ℝ × ℝ) {D ρ : ℝ}
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ j, dot (v j) (v j) = 1)
    (he : dot e e = 1)
    (hs₁ : s.1 = (vectorSum u).1 + (vectorSum v).1 + e.1)
    (hs₂ : s.2 = (vectorSum u).2 + (vectorSum v).2 + e.2)
    (hρ : dot s e ≤ ρ)
    (hD : 2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) * D ≤
      dot (vectorSum u) (vectorSum u) + dot (vectorSum v) (vectorSum v)) :
    (∑ i, ∑ j, quadraticChange s (u i) (v j)) ≤
      (k : ℝ) * (D + ρ - dot s s) + (1 + dot s s - 2 * ρ) / 2 := by
  have hsum_id : dot (vectorSum u) (vectorSum u) + dot (vectorSum v) (vectorSum v) +
      2 * dot (vectorSum u) (vectorSum v) = 1 + dot s s - 2 * dot s e := by
    unfold dot at he ⊢
    rw [hs₁, hs₂]
    nlinarith only [he]
  have hsproj : dot s (vectorSum u) + dot s (vectorSum v) = dot s s - dot s e := by
    unfold dot
    rw [hs₁, hs₂]
    ring
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ' := mul_nonneg (sub_nonneg.mpr hkR) (sub_nonneg.mpr hρ)
  rw [sum_change s u v hu hv, hsproj]
  nlinarith only [hD, hsum_id, hρ']

theorem pair_from_total {k : ℕ} (hk : 1 ≤ k) {s : ℝ × ℝ} (u v : Fin k → ℝ × ℝ)
    (g₁ g₂ : Fin k → ℝ)
    (htotal : (∑ i, ∑ j, quadraticChange s (u i) (v j)) + (k:ℝ)*(99/1000) <
      (k : ℝ) * ((∑ i, g₁ i) + (∑ j, g₂ j))) :
    ∃ i j, quadraticChange s (u i) (v j) + (99/1000)/(k:ℝ) < g₁ i + g₂ j := by
  by_contra! h
  have hsum : (∑ i, ∑ j, (g₁ i + g₂ j)) ≤
      ∑ i, ∑ j, (quadraticChange s (u i) (v j) + (99/1000)/(k:ℝ)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  have hgain : (∑ i, ∑ j, (g₁ i + g₂ j)) =
      (k : ℝ) * ((∑ i, g₁ i) + (∑ j, g₂ j)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have he : (∑ i, ∑ j, (quadraticChange s (u i) (v j) + (99/1000)/(k:ℝ))) =
      (∑ i, ∑ j, quadraticChange s (u i) (v j)) + (k:ℝ)*(99/1000) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hk0] <;> ring
  rw [hgain,he] at hsum
  exact (not_lt_of_ge hsum) htotal

end FrameDeletion

namespace FrameDeletion

theorem exists_pair_from_entropy {k : ℕ} (hk : 1 ≤ k)
    {s e : ℝ × ℝ} (u v : Fin k → ℝ × ℝ) {D ρ h : ℝ}
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ j, dot (v j) (v j) = 1)
    (he : dot e e = 1) (hh₀ : 0 ≤ h) (hh₁ : h < 1)
    (hs₁ : s.1 = (vectorSum u).1 + (vectorSum v).1 + e.1)
    (hs₂ : s.2 = (vectorSum u).2 + (vectorSum v).2 + e.2)
    (hρ : dot s e ≤ ρ)
    (hD : 2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) * D ≤
      dot (vectorSum u) (vectorSum u) + dot (vectorSum v) (vectorSum v))
    (hmargin : (k : ℝ) * (D + ρ - dot s s) + (1 + dot s s - 2 * ρ) / 2 + (k:ℝ)*(99/1000) <
      (k : ℝ) * (h * (2 * (k : ℝ) * Real.log 2 -
        ((∑ i, (dot e (u i)) ^ 2) + (∑ j, (dot e (v j)) ^ 2)) +
        (1 - Real.log 2) * (1 - ρ)))) :
    ∃ i j, quadraticChange s (u i) (v j) + (99/1000)/(k:ℝ) <
      correction h (dot e (u i)) + correction h (dot e (v j)) := by
  have hlower (w : ℝ × ℝ) (hw : dot w w = 1) : -1 ≤ dot e w := by
    unfold dot at he hw ⊢
    nlinarith only [he, hw, sq_nonneg (e.1 + w.1), sq_nonneg (e.2 + w.2)]
  let d : Fin k ⊕ Fin k → ℝ := Sum.elim (fun i => dot e (u i)) (fun j => dot e (v j))
  have hsum : (∑ i : Fin k ⊕ Fin k, d i) ≤ ρ - 1 := by
    rw [Fintype.sum_sum_type]
    have hid : (∑ i, dot e (u i)) + (∑ j, dot e (v j)) = dot s e - 1 := by
      simp only [dot, vectorSum, Finset.sum_add_distrib, ← Finset.mul_sum] at he hs₁ hs₂ ⊢
      rw [hs₁, hs₂]
      nlinarith only [he]
    simpa [d, hid] using (sub_le_sub_right hρ 1)
  have hrow := row_correction (Finset.univ : Finset (Fin k ⊕ Fin k)) d hh₀ hh₁
    (fun i _ => by cases i with
      | inl a => exact hlower (u a) (hu a)
      | inr b => exact hlower (v b) (hv b)) hsum
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type,
    Nat.cast_add, d, Sum.elim_inl, Sum.elim_inr] at hrow
  have hcard : (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) := by ring
  rw [hcard] at hrow
  have hquad := sum_change_upper hk u v hu hv he hs₁ hs₂ hρ hD
  exact pair_from_total hk u v (fun i => correction h (dot e (u i)))
    (fun j => correction h (dot e (v j)))
    ((add_le_add_left hquad _).trans_lt (hmargin.trans_le (mul_le_mul_of_nonneg_left hrow (by positivity))))

end FrameDeletion

namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameTransition

def doubled {n : ℕ} (X : Configuration n) (i : Fin n) : ℝ × ℝ :=
  ((X i 0)^2-(X i 1)^2,2*X i 0*X i 1)

theorem doubled_unit {n : ℕ} {X : Configuration n} (hX : UnitConfiguration X) (i : Fin n) :
    dot (doubled X i) (doubled X i)=1 := by
  simpa only [dot,doubled,FrameCore.x₂,FrameCore.y₂,pow_two] using FrameCore.unit₂ hX i

theorem doubled_inner {n : ℕ} {X : Configuration n} (hX : UnitConfiguration X) (i j : Fin n) :
    dot (doubled X i) (doubled X j) = 2*(∑ c,X i c*X j c)^2-1 := by
  simpa only [Fin.sum_univ_two,dot,doubled,FrameCore.dot₂,FrameCore.x₂,FrameCore.y₂,FrameCore.dot]
    using FrameCore.dot₂_eq hX i j

private theorem quadraticChange_sum {n : ℕ} (u : Fin n → ℝ × ℝ) (i j : Fin n) :
    quadraticChange (vectorSum u) (u i) (u j) =
      -(∑ t,(dot (u t) (u i)+dot (u t) (u j)))+
      (dot (u i) (u i)+2*dot (u i) (u j)+dot (u j) (u j))/2 := by
  simp only [quadraticChange,vectorSum,dot, Finset.sum_add_distrib,← Finset.sum_mul]
  ring

theorem quadraticChange_congr {n : ℕ} (u v : Fin n → ℝ × ℝ)
    (h : ∀ i j,dot (u i) (u j)=dot (v i) (v j)) (i j : Fin n) :
    quadraticChange (vectorSum u) (u i) (u j)=quadraticChange (vectorSum v) (v i) (v j) := by
  rw [quadraticChange_sum u,quadraticChange_sum v]
  simp only [h]

private noncomputable def gainAt {n : ℕ} (p : ℝ) (X : Configuration n) (i j : Fin n) : ℝ :=
  Real.rpow |FrameCore.dot X i j| p - (FrameCore.dot X i j)^2

private theorem gainAt_nonneg {n : ℕ} (p : ℝ) (hp : 0≤p) (hp2 : p≤2)
    {X : Configuration n} (hX : UnitConfiguration X) (i j : Fin n) : 0≤gainAt p X i j := by
  have ha : |FrameCore.dot X i j|≤1 := by
    nlinarith only [FrameCore.dot_sq_le_one hX i j,sq_abs (FrameCore.dot X i j),
      abs_nonneg (FrameCore.dot X i j)]
  have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ha hp hp2
  change Real.rpow |FrameCore.dot X i j| 2 ≤ Real.rpow |FrameCore.dot X i j| p at hh
  rw [FrameCore.dot_rpow_two] at hh
  exact sub_nonneg.mpr hh

private theorem gainAt_symm {n : ℕ} (p : ℝ) (X : Configuration n) (i j : Fin n) :
    gainAt p X i j=gainAt p X j i := by
  rw [gainAt,gainAt,show FrameCore.dot X i j=FrameCore.dot X j i by unfold FrameCore.dot; ring]

private theorem correction_eq_gain {n : ℕ} (p : ℝ) {X : Configuration n}
    (hX : UnitConfiguration X) (i j : Fin n) :
    correction (1-p/2) (dot (doubled X i) (doubled X j))=2*gainAt p X i j := by
  have h : dot (doubled X i) (doubled X j)=2*(FrameCore.dot X i j)^2-1 :=
    FrameCore.dot₂_eq hX i j
  have hsq : ((1+dot (doubled X i) (doubled X j))/2)=(FrameCore.dot X i j)^2 := by rw [h];ring
  unfold correction gainAt
  rw [hsq,show 1-(1-p/2)=p/2 by ring]
  have hr : ((FrameCore.dot X i j)^2)^(p/2)=|FrameCore.dot X i j|^p := by
    rw [← sq_abs (FrameCore.dot X i j),← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1 <;> push_cast <;> ring
  change 2 * (((FrameCore.dot X i j)^2)^(p/2)-(FrameCore.dot X i j)^2) =
    2 * (|FrameCore.dot X i j|^p-(FrameCore.dot X i j)^2)
  rw [hr]

private theorem discrepancy (k : ℕ) {p : ℝ} (hp : 0<p) (X : Configuration (2*k+1))
    (hX : UnitConfiguration X) :
    framePotential p X-framePotential p (repeatedAxes k) =
      (∑ i,∑ j,gainAt p X i j) +
      (dot (vectorSum (doubled X)) (vectorSum (doubled X))-1)/2 := by
  have hg : (∑ i,∑ j,gainAt p X i j) = FrameCore.total p X-FrameCore.total 2 X := by
    simp only [gainAt,FrameCore.total, FrameCore.dot_rpow_two, Finset.sum_sub_distrib]
  have hv : dot (vectorSum (doubled X)) (vectorSum (doubled X))=FrameCore.momentSq X := by
    simp only [dot,vectorSum,doubled,FrameCore.momentSq,momentX,momentY,pow_two]
  have haxis : FrameCore.momentSq (repeatedAxes k)=1 := by
    simp [FrameCore.momentSq,axis_momentX,axis_momentY]
  have hpX := FrameCore.potential_add_card p hX
  have h₂X := FrameCore.total_two hX
  have hpA := FrameCore.potential_add_card 2 (axis_unit k)
  have h₂A := FrameCore.total_two (axis_unit k)
  rw [haxis] at h₂A
  rw [axis_power k hp,hg,hv]
  linarith only [hpX,h₂X,hpA,h₂A]

/-- A strict competitor has moment norm below one and its total correction
is strictly below the moment defect. -/
theorem strict_competitor_correction (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p≤2)
    (X : Configuration (2*k+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes k)) :
    let s := vectorSum (doubled X)
    let C := ∑ i,∑ j,correction (1-p/2) (dot (doubled X i) (doubled X j))
    0≤C ∧ C < 1-dot s s ∧ dot s s < 1 := by
  intro s C
  have hg : 0≤∑ i,∑ j,gainAt p X i j := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => gainAt_nonneg p hp.le hp2 hX i j
  have hc : C=2*(∑ i,∑ j,gainAt p X i j) := by
    simp only [C,correction_eq_gain p hX,← Finset.mul_sum]
  have hd := discrepancy k hp X hX
  change _ = _ + (dot s s-1)/2 at hd
  constructor
  · linarith only [hg,hc]
  constructor <;> linarith only [hbad,hd,hc,hg]

private theorem split_sum {n : ℕ} (A : Finset (Fin n)) (g : Fin n → Fin n → ℝ) :
    (∑ i,∑ j,g i j)=
      (∑ i∈A,∑ j∈A,g i j)+(∑ i∈A,∑ j∈Aᶜ,g i j)+
      (∑ i∈Aᶜ,∑ j∈A,g i j)+(∑ i∈Aᶜ,∑ j∈Aᶜ,g i j) := by
  classical
  have hh (i : Fin n) : (∑ j,g i j)=(∑ j∈A,g i j)+∑ j∈Aᶜ,g i j :=
    (Finset.sum_add_sum_compl A (g i)).symm
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j,g i j)]
  simp only [hh,Finset.sum_add_distrib]
  ring

private theorem four_incidences {n : ℕ} (g : Fin n → Fin n → ℝ) (gn : ∀ i j,0≤g i j)
    (gs : ∀ i j,g i j=g j i) (e i j : Fin n) (hij : i≠j) (hei : e≠i) (hej : e≠j) :
    let A : Finset (Fin n) := {i,j}
    (∑ u∈Aᶜ,∑ v∈Aᶜ,g u v)+2*g e i+2*g e j ≤ ∑ u,∑ v,g u v := by
  classical
  intro A
  have he : e ∈ Aᶜ := by simp [A,hei,hej]
  have left (u : Fin n) : g u e ≤ ∑ v∈Aᶜ,g u v :=
    Finset.single_le_sum (fun v _ => gn u v) he
  have ab : g i e+g j e ≤ ∑ u∈A,∑ v∈Aᶜ,g u v := by
    rw [show (∑ u∈A,∑ v∈Aᶜ,g u v)=(∑ v∈Aᶜ,g i v)+∑ v∈Aᶜ,g j v by
      simp [A,hij] <;> ring]
    exact add_le_add (left i) (left j)
  have ba : g e i+g e j ≤ ∑ u∈Aᶜ,∑ v∈A,g u v := by
    have h := Finset.single_le_sum (f:=fun u => ∑ v∈A,g u v)
      (fun u _ => Finset.sum_nonneg fun v _ => gn u v) he
    simpa [A,hij] using h
  have aa : 0≤∑ u∈A,∑ v∈A,g u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => gn u v
  rw [gs i e,gs j e] at ab
  rw [split_sum A g]
  linarith only [aa,ab,ba]

theorem transport_chosen (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p≤2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (e i j : Fin (2*(k+1)+1)) (hij : i≠j) (hei : e≠i) (hej : e≠j)
    (hbad : framePotential p X < framePotential p (repeatedAxes (k+1)))
    (hpair : quadraticChange (vectorSum (doubled X)) (doubled X i) (doubled X j) + (99/1000)/((k:ℝ)+1) <
      correction (1-p/2) (dot (doubled X e) (doubled X i))+
      correction (1-p/2) (dot (doubled X e) (doubled X j))) :
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y + (99/1000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  classical
  let A : Finset (Fin (2*(k+1)+1)) := {i,j}
  let R := Aᶜ
  have hc : R.card=2*k+1 := by
    simp only [R,A,Finset.card_compl,Finset.card_pair hij,Fintype.card_fin]
    omega
  let equiv : Fin (2*k+1) ≃ ↥R := Fintype.equivOfCardEq (by simpa using hc.symm)
  let f (z : Fin (2*k+1)) : Fin (2*(k+1)+1) := (equiv z).val
  let Y : Configuration (2*k+1) := fun z => X (f z)
  have hY : UnitConfiguration Y := fun z => hX (f z)
  refine ⟨Y,hY,?_⟩
  have reindex (v : Fin (2*(k+1)+1) → ℝ) : (∑ z,v (f z))=∑ u∈R,v u := by
    calc
      _ = ∑ z : ↥R,v z.val := equiv.sum_comp (fun z : ↥R => v z.val)
      _ = _ := Finset.sum_attach R v
  have coord (v : Fin (2*(k+1)+1) → ℝ) : (∑ z,v (f z))=(∑ u,v u)-v i-v j := by
    have hsum := Finset.sum_add_sum_compl A v
    have hA : (∑ u∈A,v u)=v i+v j := by simp [A,hij]
    rw [hA] at hsum
    rw [reindex]
    dsimp [R]
    linarith only [hsum]
  let s := vectorSum (doubled X)
  let s' := vectorSum (doubled Y)
  have sx : s'.1=s.1-(doubled X i).1-(doubled X j).1 := coord (fun u => (doubled X u).1)
  have sy : s'.2=s.2-(doubled X i).2-(doubled X j).2 := coord (fun u => (doubled X u).2)
  have hd : (dot s' s'-dot s s)/2=quadraticChange s (doubled X i) (doubled X j) := by
    unfold dot quadraticChange
    rw [sx,sy];ring
  have both : (∑ a,∑ b,gainAt p Y a b) = ∑ u∈R,∑ v∈R,gainAt p X u v := by
    change (∑ a,∑ b,gainAt p X (f a) (f b))=_
    calc
      _ = ∑ a,∑ v∈R,gainAt p X (f a) v := Finset.sum_congr rfl fun a _ =>
        reindex (fun v => gainAt p X (f a) v)
      _ = _ := reindex (fun u => ∑ v∈R,gainAt p X u v)
  have hfour := four_incidences (gainAt p X) (gainAt_nonneg p hp.le hp2 hX)
    (gainAt_symm p X) e i j hij hei hej
  change (∑ u∈R,∑ v∈R,gainAt p X u v)+2*gainAt p X e i+2*gainAt p X e j ≤ _ at hfour
  rw [correction_eq_gain p hX,correction_eq_gain p hX] at hpair
  have hy := discrepancy k hp Y hY
  have hx := discrepancy (k+1) hp X hX
  change _ = _ + (dot s' s'-1)/2 at hy
  change _ = _ + (dot s s-1)/2 at hx
  change quadraticChange s (doubled X i) (doubled X j) + (99/1000)/((k:ℝ)+1) < _ at hpair
  linarith only [hx,hy,hbad,hpair,hfour,both,hd]

end FrameDeletion

end


section

namespace FrameHermite

theorem planar_gram_power_sum {n : ℕ} (a b : Fin n → ℝ) (m : ℕ) :
    0 ≤ ∑ i,∑ j,(a i * a j+b i * b j)^m := by
  let w (k : ℕ) (i : Fin n) := (a i)^k*(b i)^(m-k)
  let g (k : ℕ) (i j : Fin n) := (m.choose k:ℝ)*(w k i*w k j)
  have he (i j : Fin n) :
      (a i*a j+b i*b j)^m=∑ k ∈ Finset.range (m+1),g k i j := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [g,w]
    rw [mul_pow,mul_pow]
    ring
  have hs (k : ℕ) : (∑ i,∑ j,g k i j)=(m.choose k:ℝ)*(∑ i,w k i)^2 := by
    simp only [g,← Finset.mul_sum,← Finset.sum_mul]
    ring
  calc
    0 ≤ ∑ k ∈ Finset.range (m+1),(m.choose k:ℝ)*(∑ i,w k i)^2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    _ = ∑ k ∈ Finset.range (m+1),∑ i,∑ j,g k i j := by simp only [hs]
    _ = ∑ i,∑ k ∈ Finset.range (m+1),∑ j,g k i j := Finset.sum_comm
    _ = ∑ i,∑ j,∑ k ∈ Finset.range (m+1),g k i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [he]


end FrameHermite

end


section

namespace FrameUniformCertificate

structure Box where
  sl : ℚ
  sh : ℚ
  zl : ℚ
  zh : ℚ
  rl : ℚ
  rh : ℚ
  ml : ℚ
  mh : ℚ

def grid : Nat := 8192
def Nmin : ℚ := 101
def gainScale : ℚ := 7/10
def logLower : ℚ := 693 / 1000
def margin : ℚ := 1/10

def sqrtLower (x : ℚ) : ℚ :=
  let k := Nat.sqrt ((x.num.natAbs * grid ^ 2) / x.den)
  (k : ℚ) / grid

def sqrtUpper (x : ℚ) : ℚ :=
  let l := sqrtLower x
  if l ^ 2 = x then l else l + 1 / grid

def clip (b : Box) : Box :=
  let sl := max b.sl b.zl
  let zh := min b.zh b.sh
  let mh := min b.mh (17 / 10)
  let tl := b.rl * (2 - b.rl)
  let g := max 0 (max (b.zl + b.rl - 1) (1 - zh - b.rh))
  let ml := max b.ml (max (2 / 25)
    (max (1 - b.sh ^ 2) (max ((2 - b.rh) * (1 - zh)) (tl + g * (2 - g)))))
  { b with sl, zh, ml, mh }

def infeasible (b : Box) : Bool :=
  decide (b.sh < b.zl ∨ (clip b).mh < (clip b).ml)

def lowerEnergy (b : Box) : ℚ :=
  let tl := b.rl * (2 - b.rl)
  let th := b.rh * (2 - b.rh)
  let ul := max 0 (b.ml - th)
  let uh := max 0 (b.mh - tl)
  let b₀ := 2 * b.ml * (1 - b.mh / Nmin)
  let J := max 0 (max ((1 - th) * b.ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let b₁ := max 0 (max ((1 - 2 * b.mh) * b₀) (2 * (1 - 4 * b.mh / Nmin) * J))
  let br := max 0 (b₀ - 2 * (b.mh / Nmin + th))
  let f := max 0 (1 - 2 * uh)
  gainScale * (logLower * b₀ + (193 / 1000) * max b₁ (br * f) +
    (109 / 1000) * br * f ^ 2 + (76 / 1000) * br * f ^ 3 -
    (182 / 1000) * b.sh ^ 2 / Nmin)

def energyTest (unclipped : Box) : Bool :=
  let b := clip unclipped
  decide (1 - b.sl ^ 2 ≤ lowerEnergy b)

def tLower (b : Box) : ℚ := b.rl * (2 - b.rl)

def tUpper (b : Box) : ℚ := b.rh * (2 - b.rh)

def upperU (b : Box) : ℚ := max 0 (b.mh - tLower b)

def upperRho (b : Box) : ℚ :=
  min b.sh ((1 - b.rl) * b.zh +
    sqrtUpper (tUpper b) * sqrtUpper (max 0 (b.sh ^ 2 - b.zl ^ 2)))

def lowerRow (b : Box) : ℚ :=
  gainScale * (logLower * (1 - 1 / Nmin) - (1 - tLower b + b.mh / Nmin))

def upperDisplacement (b : Box) : ℚ :=
  upperU b / (1 + sqrtLower (1 - upperU b))

def upperLoss (b : Box) : ℚ :=
  upperRho b - b.sl ^ 2 +
    max 0 (1 + b.sl ^ 2 - 2 * upperRho b) / (Nmin - 1) + upperDisplacement b

def removalTest (unclipped : Box) : Bool :=
  let b := clip unclipped
  decide (upperU b < 1 ∧ b.zh + 1 - b.rl + upperU b < 2 ∧
    lowerRow b ≥ upperLoss b + margin)

inductive Certificate where
  | empty
  | energy
  | removal
  | splitS (x : ℚ) (left right : Certificate)
  | splitZ (x : ℚ) (left right : Certificate)
  | splitR (x : ℚ) (left right : Certificate)
  | splitM (x : ℚ) (left right : Certificate)

def check (b : Box) : Certificate → Bool
  | .empty => infeasible b
  | .energy => energyTest b
  | .removal => removalTest b
  | .splitS x left right =>
      check { b with sh := min b.sh x } left && check { b with sl := max b.sl x } right
  | .splitZ x left right =>
      check { b with zh := min b.zh x } left && check { b with zl := max b.zl x } right
  | .splitR x left right =>
      check { b with rh := min b.rh x } left && check { b with rl := max b.rl x } right
  | .splitM x left right =>
      check { b with mh := min b.mh x } left && check { b with ml := max b.ml x } right

def rootBox : Box := ⟨0, 1, 0, 1, 0, 1, 0, 2⟩

def Box.contains (b : Box) (s z r μ : ℝ) : Prop :=
  ((b.sl : ℝ) ≤ s ∧ s ≤ b.sh) ∧ ((b.zl : ℝ) ≤ z ∧ z ≤ b.zh) ∧
  ((b.rl : ℝ) ≤ r ∧ r ≤ b.rh) ∧ ((b.ml : ℝ) ≤ μ ∧ μ ≤ b.mh)

def Box.insideUnit (b : Box) : Prop :=
  0 ≤ b.sl ∧ b.sh ≤ 1 ∧ 0 ≤ b.zl ∧ b.zh ≤ 1 ∧ 0 ≤ b.rl ∧ b.rh ≤ 1

theorem coordinate_left {a b x : ℝ} (hb : x ≤ b) (ha : x ≤ a) : x ≤ min b a :=
  le_min hb ha

theorem coordinate_right {a b x : ℝ} (hb : b ≤ x) (ha : ¬ x ≤ a) : max b a ≤ x :=
  max_le hb (le_of_not_ge ha)

theorem cover {s z r μ : ℝ} (c : Certificate) (b : Box)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : check b c = true) :
    ∃ cell : Box, cell.insideUnit ∧ cell.contains s z r μ ∧
      (infeasible cell = true ∨ energyTest cell = true ∨ removalTest cell = true) := by
  induction c generalizing b with
  | empty => exact ⟨b, hb, hp, Or.inl hc⟩
  | energy => exact ⟨b, hb, hp, Or.inr (Or.inl hc)⟩
  | removal => exact ⟨b, hb, hp, Or.inr (Or.inr hc)⟩
  | splitS x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : s ≤ (x : ℝ)
    · apply ha { b with sh := min b.sh x } _ _ hc.1
      · exact ⟨s₀, (min_le_left _ _).trans s₁, z₀, z₁, r₀, r₁⟩
      · exact ⟨⟨hp.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.1.2 h⟩, hp.2⟩
    · apply hcc { b with sl := max b.sl x } _ _ hc.2
      · exact ⟨s₀.trans (le_max_left _ _), s₁, z₀, z₁, r₀, r₁⟩
      · exact ⟨⟨by simpa only [Rat.cast_max] using coordinate_right hp.1.1 h, hp.1.2⟩, hp.2⟩
  | splitZ x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : z ≤ (x : ℝ)
    · apply ha { b with zh := min b.zh x } _ _ hc.1
      · exact ⟨s₀, s₁, z₀, (min_le_left _ _).trans z₁, r₀, r₁⟩
      · exact ⟨hp.1, ⟨hp.2.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.1.2 h⟩,
          hp.2.2⟩
    · apply hcc { b with zl := max b.zl x } _ _ hc.2
      · exact ⟨s₀, s₁, z₀.trans (le_max_left _ _), z₁, r₀, r₁⟩
      · exact ⟨hp.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.1.1 h, hp.2.1.2⟩, hp.2.2⟩
  | splitR x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : r ≤ (x : ℝ)
    · apply ha { b with rh := min b.rh x } _ _ hc.1
      · exact ⟨s₀, s₁, z₀, z₁, r₀, (min_le_left _ _).trans r₁⟩
      · exact ⟨hp.1, hp.2.1,
          ⟨hp.2.2.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.2.1.2 h⟩,
          hp.2.2.2⟩
    · apply hcc { b with rl := max b.rl x } _ _ hc.2
      · exact ⟨s₀, s₁, z₀, z₁, r₀.trans (le_max_left _ _), r₁⟩
      · exact ⟨hp.1, hp.2.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.2.1.1 h, hp.2.2.1.2⟩,
          hp.2.2.2⟩
  | splitM x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : μ ≤ (x : ℝ)
    · exact ha { b with mh := min b.mh x } hb
        ⟨hp.1, hp.2.1, hp.2.2.1,
          ⟨hp.2.2.2.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.2.2.2 h⟩⟩
        hc.1
    · exact hcc { b with ml := max b.ml x } hb
        ⟨hp.1, hp.2.1, hp.2.2.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.2.2.1 h, hp.2.2.2.2⟩⟩
        hc.2

structure Geometry (s z r μ : ℝ) : Prop where
  hs : 0 ≤ s
  hs₁ : s ≤ 1
  hz : 0 ≤ z
  hzs : z ≤ s
  hr : 0 ≤ r
  hr₁ : r ≤ 1
  lower : 2 / 25 ≤ μ
  upper : μ ≤ 17 / 10
  defect : 1 - s ^ 2 ≤ μ
  product : (2 - r) * (1 - z) ≤ μ
  parity : r * (2 - r) + |z + r - 1| * (2 - |z + r - 1|) ≤ μ

theorem interval_square {s lo hi : ℝ} (h₀ : 0 ≤ lo) (hL : lo ≤ s) (hU : s ≤ hi) :
    lo ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ hi ^ 2 :=
  ⟨pow_le_pow_left₀ h₀ hL _, pow_le_pow_left₀ (h₀.trans hL) hU _⟩

theorem quadratic_mono {l x : ℝ} (hlx : l ≤ x) (hx : x ≤ 1) :
    l * (2 - l) ≤ x * (2 - x) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlx) (show 0 ≤ 2 - x - l by linarith)]

theorem clip_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) :
    (clip b).contains s z r μ := by
  have hzUpper : z ≤ min (b.zh : ℝ) (b.sh : ℝ) :=
    le_min hp.2.1.2 (domain.hzs.trans hp.1.2)
  have hzUpper₁ : min (b.zh : ℝ) (b.sh : ℝ) ≤ 1 := by
    exact (min_le_left _ _).trans (by exact_mod_cast hb.2.2.2.1)
  have hrUpper₁ : (b.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hdefect : 1 - (b.sh : ℝ) ^ 2 ≤ μ := by
    have h := pow_le_pow_left₀ domain.hs hp.1.2 2
    linarith only [h, domain.defect]
  have hproduct : (2 - (b.rh : ℝ)) * (1 - min (b.zh : ℝ) (b.sh : ℝ)) ≤ μ := by
    apply (mul_le_mul _ _ (sub_nonneg.mpr hzUpper₁) (by linarith [domain.hr₁])).trans domain.product
    · linarith [hp.2.2.1.2]
    · linarith
  let g : ℝ := max 0 (max ((b.zl : ℝ) + (b.rl : ℝ) - 1)
    (1 - min (b.zh : ℝ) (b.sh : ℝ) - (b.rh : ℝ)))
  have hg : g ≤ |z + r - 1| := by
    apply max_le (abs_nonneg _)
    apply max_le
    · exact (show (b.zl : ℝ) + (b.rl : ℝ) - 1 ≤ z + r - 1 by
        linarith [hp.2.1.1, hp.2.2.1.1]).trans (le_abs_self _)
    · exact (show 1 - min (b.zh : ℝ) (b.sh : ℝ) - (b.rh : ℝ) ≤ -(z + r - 1) by
        linarith [hp.2.2.1.2]).trans (neg_le_abs _)
  have hg₁ : |z + r - 1| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [domain.hz, domain.hr],
      by linarith [domain.hzs, domain.hs₁, domain.hr₁]⟩
  have hparity : (b.rl : ℝ) * (2 - (b.rl : ℝ)) + g * (2 - g) ≤ μ :=
    (add_le_add (quadratic_mono hp.2.2.1.1 domain.hr₁) (quadratic_mono hg hg₁)).trans domain.parity
  have hleft : ((clip b).ml : ℝ) ≤ μ := by
    unfold clip
    dsimp
    push_cast
    exact max_le hp.2.2.2.1 (max_le domain.lower (max_le hdefect (max_le hproduct hparity)))
  have hright : μ ≤ ((clip b).mh : ℝ) := by
    unfold clip
    dsimp
    push_cast
    exact le_min hp.2.2.2.2 domain.upper
  refine ⟨⟨?_, hp.1.2⟩, ⟨hp.2.1.1, ?_⟩, hp.2.2.1, ⟨hleft, hright⟩⟩
  · simpa only [clip, Rat.cast_max] using max_le hp.1.1 (hp.2.1.1.trans domain.hzs)
  · simpa only [clip, Rat.cast_min] using hzUpper

theorem feasible_for_point {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) :
    infeasible b = false := by
  apply decide_eq_false_iff_not.mpr
  intro h
  rcases h with hz | hμ
  · have hlt : (b.sh : ℝ) < (b.zl : ℝ) := by exact_mod_cast hz
    exact (not_lt_of_ge (hp.2.1.1.trans (domain.hzs.trans hp.1.2))) hlt
  · have hlt : ((clip b).mh : ℝ) < ((clip b).ml : ℝ) := by exact_mod_cast hμ
    have hclip := clip_sound domain hb hp
    exact (not_lt_of_ge (hclip.2.2.2.1.trans hclip.2.2.2.2)) hlt

end FrameUniformCertificate


namespace FrameUniformCertificate

noncomputable def realLowerEnergy (sh rl rh ml mh : ℝ) : ℝ :=
  let tl := rl * (2 - rl)
  let th := rh * (2 - rh)
  let ul := max 0 (ml - th)
  let uh := max 0 (mh - tl)
  let b₀ := 2 * ml * (1 - mh / 101)
  let J := max 0 (max ((1 - th) * ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let b₁ := max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 101) * J))
  let br := max 0 (b₀ - 2 * (mh / 101 + th))
  let f := max 0 (1 - 2 * uh)
  (7/10) * ((693 / 1000) * b₀ + (193 / 1000) * max b₁ (br * f) +
    (109 / 1000) * br * f ^ 2 + (76 / 1000) * br * f ^ 3 -
    (182 / 1000) * sh ^ 2 / 101)

theorem cast_lowerEnergy (b : Box) :
    ((lowerEnergy b : ℚ) : ℝ) = realLowerEnergy b.sh b.rl b.rh b.ml b.mh := by
  simp [lowerEnergy, realLowerEnergy, gainScale, logLower, Nmin,
    Rat.cast_max, Rat.cast_min]

theorem concave_min {l x h : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    min (l * (1 - l)) (h * (1 - h)) ≤ x * (1 - x) := by
  by_cases hb : x ≤ 1 / 2
  · apply (min_le_left _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1 - x - l by linarith)]
  · apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h + x - 1 by linarith)]

theorem relaxed_first_moment {a b μ h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hμ : μ ≤ h) :
    max 0 ((1 - 2 * h) * a) ≤ max 0 ((1 - 2 * μ) * b) := by
  by_cases hx : 0 ≤ 1 - 2 * h
  · exact max_le_max le_rfl (mul_le_mul (by linarith) hab ha (by linarith))
  · have hx' : (1 - 2 * h) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) ha
    exact max_le (le_max_left _ _) (hx'.trans (le_max_left _ _))

theorem realLowerEnergy_le {s r μ sh rl rh ml mh : ℝ}
    (hs : 0 ≤ s) (hS : s ≤ sh) (hRl : rl ≤ r) (hRh : r ≤ rh) (hR : rh ≤ 1)
    (hm₀ : 0 ≤ ml) (hmL : ml ≤ μ) (hmH : μ ≤ mh) (hm₁ : mh ≤ 17 / 10) :
    realLowerEnergy sh rl rh ml mh ≤ realLowerEnergy s r r μ μ := by
  let tl := rl * (2 - rl)
  let th := rh * (2 - rh)
  let t := r * (2 - r)
  let ul := max 0 (ml - th)
  let uh := max 0 (mh - tl)
  let u := max 0 (μ - t)
  let b₀ := 2 * ml * (1 - mh / 101)
  let B₀ := 2 * μ * (1 - μ / 101)
  let J := max 0 (max ((1 - th) * ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let JJ := max 0 (max ((1 - t) * μ) (t * (1 - t) + u * (1 - u)))
  let b₁ := max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 101) * J))
  let B₁ := max 0 (max ((1 - 2 * μ) * B₀) (2 * (1 - 4 * μ / 101) * JJ))
  let br := max 0 (b₀ - 2 * (mh / 101 + th))
  let BR := max 0 (B₀ - 2 * (μ / 101 + t))
  let f := max 0 (1 - 2 * uh)
  let F := max 0 (1 - 2 * u)
  have htL : tl ≤ t := quadratic_mono hRl (hRh.trans hR)
  have htH : t ≤ th := quadratic_mono hRh hR
  have ht₁ : th ≤ 1 := by dsimp [th]; nlinarith only [sq_nonneg (rh - 1)]
  have huL : ul ≤ u := max_le_max le_rfl (sub_le_sub hmL htH)
  have huH : u ≤ uh := max_le_max le_rfl (sub_le_sub hmH htL)
  have hb₀ : 0 ≤ b₀ := by
    dsimp [b₀]
    exact mul_nonneg (by positivity) (by linarith)
  have hB : b₀ ≤ B₀ := by
    dsimp [b₀, B₀]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hJ : J ≤ JJ := by
    apply max_le_max le_rfl
    apply max_le_max
    · exact mul_le_mul (sub_le_sub_left htH 1) hmL hm₀
        (sub_nonneg.mpr (htH.trans ht₁))
    · exact add_le_add (concave_min htL htH) (concave_min huL huH)
  have hMoment : b₁ ≤ B₁ := by
    change max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 101) * J)) ≤ B₁
    apply max_le (le_max_left _ _)
    apply max_le
    · have h := relaxed_first_moment hb₀ hB hmH
      refine (le_max_right (0 : ℝ) _).trans (h.trans ?_)
      exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    · have h : 2 * (1 - 4 * mh / 101) * J ≤ 2 * (1 - 4 * μ / 101) * JJ :=
        mul_le_mul (by linarith) hJ (le_max_left _ _) (by linarith)
      exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRest : br ≤ BR := by
    apply max_le_max le_rfl
    linarith only [hB, htH, hmH]
  have hFactor : f ≤ F := by
    apply max_le_max le_rfl
    linarith only [huH]
  have hf₀ : 0 ≤ f := le_max_left _ _
  have hBR₀ : 0 ≤ BR := le_max_left _ _
  have h1 := mul_le_mul hRest hFactor hf₀ hBR₀
  have h2 := mul_le_mul hRest (pow_le_pow_left₀ hf₀ hFactor 2) (sq_nonneg f) hBR₀
  have h3 := mul_le_mul hRest (pow_le_pow_left₀ hf₀ hFactor 3) (pow_nonneg hf₀ 3) hBR₀
  have hmax := max_le_max hMoment h1
  have hs2 := pow_le_pow_left₀ hs hS 2
  simp only [realLowerEnergy, min_self]
  change (7/10) * ((693 / 1000) * b₀ + (193 / 1000) * max b₁ (br * f) +
    (109 / 1000) * br * f ^ 2 + (76 / 1000) * br * f ^ 3 -
    (182 / 1000) * sh ^ 2 / 101) ≤
    (7/10) * ((693 / 1000) * B₀ + (193 / 1000) * max B₁ (BR * F) +
    (109 / 1000) * BR * F ^ 2 + (76 / 1000) * BR * F ^ 3 -
    (182 / 1000) * s ^ 2 / 101)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [hB, hmax, h2, h3, hs2]

theorem energyTest_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : energyTest b = true) :
    1 - s ^ 2 ≤ realLowerEnergy s r r μ μ := by
  let a := clip b
  have ha := clip_sound domain hb hp
  have hsl₀ : (0 : ℝ) ≤ a.sl := by
    have hq : (0 : ℚ) ≤ a.sl := hb.1.trans (le_max_left _ _)
    exact_mod_cast hq
  have hml₀ : (0 : ℝ) ≤ a.ml := by
    have hq : (0 : ℚ) ≤ a.ml :=
      (show (0 : ℚ) ≤ 2 / 25 by norm_num).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact_mod_cast hq
  have hrh₁ : (a.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hmh₁ : (a.mh : ℝ) ≤ 17 / 10 := by
    have h : (a.mh : ℝ) ≤ ((17 / 10 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (show a.mh ≤ (17 / 10 : ℚ) from min_le_right _ _)
    simpa using h
  have hq : 1 - a.sl ^ 2 ≤ lowerEnergy a := of_decide_eq_true hc
  have hr : 1 - (a.sl : ℝ) ^ 2 ≤ realLowerEnergy a.sh a.rl a.rh a.ml a.mh := by
    have hc' : ((1 - a.sl ^ 2 : ℚ) : ℝ) ≤ ((lowerEnergy a : ℚ) : ℝ) := Rat.cast_le.mpr hq
    simpa [cast_lowerEnergy] using hc'
  exact (sub_le_sub_left (pow_le_pow_left₀ hsl₀ ha.1.1 2) 1).trans
    (hr.trans (realLowerEnergy_le domain.hs ha.1.2 ha.2.2.1.1 ha.2.2.1.2 hrh₁
      hml₀ ha.2.2.2.1 ha.2.2.2.2 hmh₁))

end FrameUniformCertificate


namespace FrameUniformCertificate

theorem floor_squares {x : ℚ} (hx : 0 ≤ x) :
    ((sqrtLower x : ℝ)) ^ 2 ≤ (x : ℝ) ∧
      (x : ℝ) < ((sqrtLower x : ℝ) + 1 / (grid : ℝ)) ^ 2 := by
  let a := x.num.natAbs * grid ^ 2
  let k := Nat.sqrt (a / x.den)
  have hd : 0 < x.den := x.den_pos
  have hlo : k ^ 2 * x.den ≤ a := by
    calc
      _ ≤ (a / x.den) * x.den := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
      _ ≤ _ := Nat.div_mul_le_self _ _
  have hhi : a < (k + 1) ^ 2 * x.den := by
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  have hnum : ((x.num.natAbs : ℕ) : ℝ) = (x.num : ℝ) := by
    have h : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simpa only [Int.cast_natCast] using h'
  have hloR : (k : ℝ) ^ 2 * x.den ≤ (x.num : ℝ) * (grid : ℝ) ^ 2 := by
    rw [← hnum]
    exact_mod_cast hlo
  have hhiR : (x.num : ℝ) * (grid : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 2 * x.den := by
    rw [← hnum]
    exact_mod_cast hhi
  have hD : (0 : ℝ) < x.den := by exact_mod_cast hd
  have hG : (0 : ℝ) < grid := by norm_num [grid]
  have hk : (sqrtLower x : ℝ) = (k : ℝ) / grid := by
    simp [sqrtLower, k, a]
  rw [hk, Rat.cast_def]
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_le_div_iff₀ (pow_pos hG _) hD]
    exact hloR
  · rw [← add_div, div_pow, div_lt_div_iff₀ hD (pow_pos hG _)]
    exact hhiR

theorem sqrt_lower_le {x : ℚ} (hx : 0 ≤ x) :
    (sqrtLower x : ℝ) ≤ Real.sqrt (x : ℝ) := by
  have hz : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  by_contra! h
  have hs := mul_self_lt_mul_self (Real.sqrt_nonneg (x : ℝ)) h
  nlinarith only [hs, Real.sq_sqrt hz, (floor_squares hx).1]

theorem sqrt_le_upper {x : ℚ} (hx : 0 ≤ x) :
    Real.sqrt (x : ℝ) ≤ (sqrtUpper x : ℝ) := by
  have hz : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hl : (0 : ℝ) ≤ (sqrtLower x : ℝ) := by simp [sqrtLower]; positivity
  change Real.sqrt (x : ℝ) ≤
    ((if (sqrtLower x) ^ 2 = x then sqrtLower x else sqrtLower x + 1 / grid : ℚ) : ℝ)
  split
  · rename_i h
    have h' : (sqrtLower x : ℝ) ^ 2 = (x : ℝ) := by exact_mod_cast h
    by_contra! hc
    have hs := mul_self_lt_mul_self hl hc
    nlinarith only [hs, h', Real.sq_sqrt hz]
  · push_cast
    have hG : (0 : ℝ) < grid := by norm_num [grid]
    by_contra! hc
    have hs := mul_self_lt_mul_self (show (0 : ℝ) ≤ (sqrtLower x : ℝ) + 1 / grid by positivity) hc
    nlinarith only [hs, Real.sq_sqrt hz, (floor_squares hx).2]

noncomputable def exceptionalProjection (s z r : ℝ) : ℝ :=
  min s ((1 - r) * z + Real.sqrt (r * (2 - r)) * Real.sqrt (s ^ 2 - z ^ 2))

noncomputable def lossLinear (rho ss : ℝ) : ℝ :=
  rho - ss + max 0 (1 + ss - 2 * rho) / 100

theorem lossLinear_mono {rho rho' ss ss' : ℝ} (hr : rho ≤ rho') (hs : ss' ≤ ss) :
    lossLinear rho ss ≤ lossLinear rho' ss' := by
  have h (x y : ℝ) : x - y + max 0 (1 + y - 2 * x) / 100 =
      max (x - y) ((98 * x - 99 * y + 1) / 100) := by
    by_cases h : 0 ≤ 1 + y - 2 * x
    · rw [max_eq_right h, max_eq_right (by linarith : x - y ≤ (98 * x - 99 * y + 1) / 100)]
      ring
    · rw [max_eq_left (le_of_not_ge h),
        max_eq_left (by linarith : (98 * x - 99 * y + 1) / 100 ≤ x - y)]
      ring
  unfold lossLinear
  rw [h, h]
  exact max_le_max (by linarith) (by linarith)

theorem loss_n_le {n rho ss : ℝ} (hn : 101 ≤ n) :
    rho - ss + (1 + ss - 2 * rho) / (n - 1) ≤ lossLinear rho ss := by
  unfold lossLinear
  apply add_le_add_right
  by_cases h : 0 ≤ 1 + ss - 2 * rho
  · rw [max_eq_right h]
    exact div_le_div_of_nonneg_left h (by norm_num) (by linarith)
  · have h₀ : (1 + ss - 2 * rho) / (n - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by linarith)
    exact h₀.trans (div_nonneg (le_max_left _ _) (by norm_num))

theorem removalTest_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : removalTest b = true) :
    let t := r * (2 - r)
    let u := μ - t
    0 ≤ u ∧ u < 1 ∧ z + 1 - r + u < 2 ∧
      lossLinear (exceptionalProjection s z r) (s ^ 2) +
        u / (1 + Real.sqrt (1 - u)) + 1/10 ≤
      (7/10) * ((693 / 1000) * (1 - 1 / 101) - (1 - t + μ / 101)) := by
  let a := clip b
  let t := r * (2 - r)
  let u := μ - t
  have ha := clip_sound domain hb hp
  have hq : upperU a < 1 ∧ a.zh + 1 - a.rl + upperU a < 2 ∧
      upperLoss a + margin ≤ lowerRow a := of_decide_eq_true hc
  have hrl₀ : (0 : ℝ) ≤ a.rl := by exact_mod_cast hb.2.2.2.2.1
  have hrh₁ : (a.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hsh₀ : (0 : ℝ) ≤ a.sh := domain.hs.trans ha.1.2
  have hsl₀ : (0 : ℝ) ≤ a.sl := by
    exact_mod_cast (show (0 : ℚ) ≤ a.sl from hb.1.trans (le_max_left _ _))
  have hzl₀ : (0 : ℝ) ≤ a.zl := by exact_mod_cast hb.2.2.1
  have htL : (tLower a : ℝ) ≤ t := by
    simpa [tLower] using quadratic_mono ha.2.2.1.1 domain.hr₁
  have htH : t ≤ (tUpper a : ℝ) := by
    simpa [tUpper] using quadratic_mono ha.2.2.1.2 hrh₁
  have ht₀ : 0 ≤ t := mul_nonneg domain.hr (by linarith [domain.hr₁])
  have hu₀ : 0 ≤ u := by
    have hAbs : |z + r - 1| ≤ 1 := abs_le.mpr ⟨by linarith [domain.hz, domain.hr],
      by linarith [domain.hzs, domain.hs₁, domain.hr₁]⟩
    have h := mul_nonneg (abs_nonneg (z + r - 1)) (show 0 ≤ 2 - |z + r - 1| by linarith)
    dsimp [u, t]
    linarith only [domain.parity, h]
  have huH : u ≤ (upperU a : ℝ) := by
    have h : u ≤ (a.mh : ℝ) - (tLower a : ℝ) := sub_le_sub ha.2.2.2.2 htL
    exact h.trans (by simp [upperU, Rat.cast_max])
  have hu₁ : (upperU a : ℝ) < 1 := by exact_mod_cast hq.1
  have hzsum : (a.zh : ℝ) + 1 - (a.rl : ℝ) + (upperU a : ℝ) < 2 := by
    exact_mod_cast hq.2.1
  refine ⟨hu₀, huH.trans_lt hu₁, ?_, ?_⟩
  · linarith only [ha.2.1.2, ha.2.2.1.1, huH, hzsum]
  have hProjection : exceptionalProjection s z r ≤ (upperRho a : ℝ) := by
    unfold exceptionalProjection upperRho
    push_cast
    apply min_le_min ha.1.2
    apply add_le_add
    · exact mul_le_mul (by linarith only [ha.2.2.1.1]) ha.2.1.2 domain.hz
        (by linarith only [ha.2.2.1.1, domain.hr₁])
    · have hA₀ : 0 ≤ tUpper a := by exact_mod_cast ht₀.trans htH
      have hB₀ : (0 : ℚ) ≤ max 0 (a.sh ^ 2 - a.zl ^ 2) := le_max_left _ _
      have hA := (Real.sqrt_le_sqrt htH).trans (sqrt_le_upper hA₀)
      have hB' : s ^ 2 - z ^ 2 ≤ ((max 0 (a.sh ^ 2 - a.zl ^ 2) : ℚ) : ℝ) := by
        push_cast
        exact (sub_le_sub (pow_le_pow_left₀ domain.hs ha.1.2 2)
          (pow_le_pow_left₀ hzl₀ ha.2.1.1 2)).trans (le_max_right _ _)
      have hB := (Real.sqrt_le_sqrt hB').trans (sqrt_le_upper hB₀)
      exact mul_le_mul hA hB (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hA)
  have hDisp : u / (1 + Real.sqrt (1 - u)) ≤ (upperDisplacement a : ℝ) := by
    have hq₀ : (0 : ℚ) ≤ 1 - upperU a := sub_nonneg.mpr hq.1.le
    have hrad : ((1 - upperU a : ℚ) : ℝ) ≤ 1 - u := by push_cast; linarith only [huH]
    have hD := (sqrt_lower_le hq₀).trans (Real.sqrt_le_sqrt hrad)
    have hl₀ : (0 : ℝ) ≤ (sqrtLower (1 - upperU a) : ℝ) := by simp [sqrtLower]; positivity
    simp only [upperDisplacement, Rat.cast_div, Rat.cast_add, Rat.cast_one]
    exact div_le_div₀ (hu₀.trans huH) huH (by linarith) (by linarith only [hD])
  have hLoss : lossLinear (exceptionalProjection s z r) (s ^ 2) +
      u / (1 + Real.sqrt (1 - u)) ≤ (upperLoss a : ℝ) := by
    have h := lossLinear_mono hProjection (pow_le_pow_left₀ hsl₀ ha.1.1 2)
    simpa [upperLoss, lossLinear, Nmin, show (101 : ℝ) - 1 = 100 by norm_num] using
      add_le_add h hDisp
  have hRow : (lowerRow a : ℝ) ≤
      (7/10) * ((693 / 1000) * (1 - 1 / 101) - (1 - t + μ / 101)) := by
    simp [lowerRow, gainScale, logLower, Nmin]
    linarith only [htL, ha.2.2.2.2]
  have hfin : (upperLoss a : ℝ) + 1/10 ≤ (lowerRow a : ℝ) := by
    have h : ((upperLoss a + margin : ℚ) : ℝ) ≤ (lowerRow a : ℝ) := Rat.cast_le.mpr hq.2.2
    simpa [margin] using h
  exact (add_le_add_left hLoss _).trans (hfin.trans hRow)

end FrameUniformCertificate


namespace FrameUniformCertificate

theorem defect_le_distance_to_even {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℤ) :
    |(|a| - |b|)| ≤ |a - b - 2 * (k : ℝ)| := by
  have h₀ : |(|a| - |b|)| ≤ |a - b| := by
    rw [abs_le]
    constructor
    · have h := abs_add_le (b - a) a
      rw [sub_add_cancel, abs_sub_comm b a] at h
      linarith only [h]
    · have h := abs_add_le (a - b) b
      rw [sub_add_cancel] at h
      linarith only [h]
  have h₂ : |(|a| - |b|)| ≤ 2 - |a - b| := by
    have h := abs_sub a b
    rcases le_total |a| |b| with h₁ | h₁
    · rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith only [hb, h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith only [ha, h]
  obtain rfl | hk := eq_or_ne k 0
  · simpa using h₀
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h : (1 : ℤ) ≤ |k| := by
      rcases le_total 0 k with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast h
  have hterm : 2 * |(k : ℝ)| ≤ |a - b - 2 * (k : ℝ)| + |a - b| := by
    have h := abs_add_le (2 * (k : ℝ) - (a - b)) (a - b)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_sub_comm (2 * (k : ℝ)) (a - b)] at h
    exact h
  linarith only [h₂, hk₁, hterm]

theorem rest_parity {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (j : Fin n) (heven : Even (n - 1)) (hX : |∑ i, x i| ≤ 1) :
    let g := |(|∑ i, x i| - |x j|)|
    g * (2 - g) ≤ ∑ i ∈ Finset.univ.erase j, (1 - (x i)^2) := by
  classical
  let rest : Finset (Fin n) := Finset.univ.erase j
  let X := ∑ i, x i
  let g := |(|X| - |x j|)|
  let d (i : Fin n) := 1 - |x i|
  let D := ∑ i ∈ rest, d i
  let sign (i : Fin n) : ℤ := if 0 ≤ x i then 1 else -1
  let bit (i : Fin n) : ℤ := if 0 ≤ x i then 1 else 0
  have hsign (i : Fin n) : sign i = 2 * bit i - 1 := by
    by_cases h : 0 ≤ x i <;> simp [sign, bit, h]
  have hc : rest.card = n - 1 := by simp [rest]
  obtain ⟨k, hk⟩ := heven
  have hsum : (∑ i ∈ rest, sign i) = 2 * ((∑ i ∈ rest, bit i) - (k : ℤ)) := by
    simp only [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hc, hk]
    push_cast
    ring
  have hrem : (∑ i ∈ rest, x i) + x j = X :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hdist (i : Fin n) : |x i - (sign i : ℝ)| = d i := by
    rw [abs_sub_comm]
    by_cases hz : 0 ≤ x i
    · simp [sign, d, hz, abs_of_nonneg hz, abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (hx i)).2)]
    · have ht := (abs_le.mp (hx i)).1
      simp [sign, d, hz, abs_of_neg (lt_of_not_ge hz),
        abs_of_nonpos (show -1 - x i ≤ 0 by linarith), add_comm]
  have herr := Finset.abs_sum_le_sum_abs (fun i => x i - (sign i : ℝ)) rest
  simp only [Finset.sum_sub_distrib, hdist] at herr
  have hcast : ((∑ i ∈ rest, sign i : ℤ) : ℝ) =
      2 * (((∑ i ∈ rest, bit i) - (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsum
  push_cast only [Int.cast_sum] at hcast
  rw [hcast, show (∑ i ∈ rest, x i) = X - x j by linarith only [hrem]] at herr
  have hg : g ≤ D :=
    (defect_le_distance_to_even hX (hx j) ((∑ i ∈ rest, bit i) - (k : ℤ))).trans herr
  have hd (i : Fin n) : 0 ≤ d i := sub_nonneg.mpr (hx i)
  have hg₁ : g ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by linarith only [hx j, abs_nonneg X], by linarith only [hX, abs_nonneg (x j)]⟩
  have hterm (i : Fin n) : 1 - (x i)^2 = d i * (2 - d i) := by
    dsimp [d]
    nlinarith only [sq_abs (x i)]
  have hsum' : (∑ i ∈ rest, (1 - (x i)^2)) = 2 * D - ∑ i ∈ rest, (d i)^2 := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using
      (Finset.sum_congr (s₁ := rest) rfl fun i _ => by rw [hterm]; ring :
        (∑ i ∈ rest, (1 - (x i)^2)) = ∑ i ∈ rest, (2 * d i - (d i)^2))
  change g * (2 - g) ≤ _
  by_cases hD : 1 ≤ D
  · have hle : D ≤ ∑ i ∈ rest, (1 - (x i)^2) := Finset.sum_le_sum fun i _ => by
      rw [hterm]
      have h : d i ≤ 1 := by dsimp [d]; linarith only [abs_nonneg (x i)]
      nlinarith only [mul_nonneg (hd i) (sub_nonneg.mpr h)]
    nlinarith only [hD, hle, sq_nonneg (g - 1)]
  · have hpoint (i : Fin n) (hi : i ∈ rest) : (d i)^2 ≤ d i * D := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hd j) hi) (hd i)
    have hs : (∑ i ∈ rest, (d i)^2) ≤ D ^ 2 := by
      simpa only [← Finset.sum_mul, pow_two] using (Finset.sum_le_sum hpoint)
    rw [hsum']
    have h := quadratic_mono hg (le_of_not_ge hD)
    nlinarith only [h, hs]

end FrameUniformCertificate


namespace FrameUniformCertificate

/-- A passing rational tree gives either the energy estimate or the sign
conditions and a positive quantitative margin for deleting a pair. -/
theorem verified_geometry {s z r μ : ℝ} (domain : Geometry s z r μ)
    {certificate : Certificate} (hcheck : check rootBox certificate = true) :
    1 - s ^ 2 ≤ realLowerEnergy s r r μ μ ∨
      let t := r * (2 - r)
      let u := μ - t
      0 ≤ u ∧ u < 1 ∧ z + 1 - r + u < 2 ∧
        lossLinear (exceptionalProjection s z r) (s ^ 2) +
          u / (1 + Real.sqrt (1 - u)) + 1/10 ≤
        (7/10) * ((693 / 1000) * (1 - 1 / 101) - (1 - t + μ / 101)) := by
  have hr : rootBox.insideUnit := by norm_num [rootBox, Box.insideUnit]
  have hp : rootBox.contains s z r μ := by
    norm_num [rootBox, Box.contains]
    exact ⟨⟨domain.hs, domain.hs₁⟩, ⟨domain.hz, domain.hzs.trans domain.hs₁⟩,
      ⟨domain.hr, domain.hr₁⟩, ⟨by linarith only [domain.lower], by linarith only [domain.upper]⟩⟩
  obtain ⟨b, hb, hpoint, hempty | henergy | hremoval⟩ := cover certificate rootBox hr hp hcheck
  · have hf := feasible_for_point domain hb hpoint
    rw [hempty] at hf
    contradiction
  · exact Or.inl (energyTest_sound domain hb hpoint henergy)
  · exact Or.inr (removalTest_sound domain hb hpoint hremoval)

end FrameUniformCertificate

end


section

namespace FrameUniformCertificate

def gram {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  x i * x j + y i * y j

noncomputable def momentOn {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (h : ℕ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, gram x y i j ^ (2 * h) * (1 - gram x y i j ^ 2)

theorem gram_det_identity {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (i j : Fin n) :
    gram x y i j ^ 2 + (x i * y j - x j * y i)^2 = 1 := by
  calc
    _ = ((x i)^2 + (y i)^2) * ((x j)^2 + (y j)^2) := by unfold gram; ring
    _ = _ := by simp [hu]

theorem gram_det_le_on {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) :
    1 - gram x y i j ^ 2 ≤ 2 * ∑ k ∈ A, (y k)^2 := by
  have hg := gram_det_identity x y hu i j
  by_cases hij : i = j
  · subst j
    nlinarith only [hg, Finset.sum_nonneg (s := A) fun k _ => sq_nonneg (y k)]
  · have hy : (y i)^2 + (y j)^2 ≤ ∑ k ∈ A, (y k)^2 := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset (Fin n)), (y k)^2 := by simp [hij]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
          (fun k _ _ => sq_nonneg (y k))
    have hxi : (x i)^2 ≤ 1 := by linarith only [hu i, sq_nonneg (y i)]
    have hxj : (x j)^2 ≤ 1 := by linarith only [hu j, sq_nonneg (y j)]
    nlinarith only [hg, hy, sq_nonneg (x i * y j + x j * y i),
      mul_nonneg (sub_nonneg.mpr hxi) (sq_nonneg (y j)),
      mul_nonneg (sub_nonneg.mpr hxj) (sq_nonneg (y i))]

theorem moment_lower_on {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (h : ℕ) :
    momentOn A x y 0 * (max 0 (1 - 2 * ∑ k ∈ A, (y k)^2)) ^ h ≤
      momentOn A x y h := by
  let F : ℝ := max 0 (1 - 2 * ∑ k ∈ A, (y k)^2)
  have bound (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A) :
      (1 - gram x y i j ^ 2) * F ^ h ≤
        gram x y i j ^ (2 * h) * (1 - gram x y i j ^ 2) := by
    have hbase : F ≤ gram x y i j ^ 2 :=
      max_le (sq_nonneg _) (by linarith only [gram_det_le_on A x y hu hi hj])
    have hdefect : 0 ≤ 1 - gram x y i j ^ 2 := by
      linarith only [gram_det_identity x y hu i j, sq_nonneg (x i * y j - x j * y i)]
    unfold F at hbase
    rw [mul_comm (1 - gram x y i j ^ 2), pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) hbase h) hdefect
  unfold momentOn
  simp only [mul_zero, pow_zero, one_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => bound i j hi hj

theorem moment_zero_principal {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0) :
    let μ := ∑ i, (y i)^2
    momentOn Finset.univ x y 0 = 2 * μ * ((n : ℝ) - μ) := by
  intro μ
  have trace : (∑ i, (x i)^2) + μ = (n : ℝ) := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hu i
    simpa [μ, Finset.sum_add_distrib] using he
  have he (i j : Fin n) : gram x y i j ^ 2 =
      (x i)^2 * (x j)^2 + 2 * ((x i * y i) * (x j * y j)) + (y i)^2 * (y j)^2 := by
    unfold gram
    ring
  simp only [momentOn, mul_zero, pow_zero, one_mul, he, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
  rw [show (∑ i, (x i)^2) = (n : ℝ) - μ by linarith only [trace]]
  change (n : ℝ) * ((n : ℝ) * (1 : ℝ)) - _ = _
  dsimp [μ]
  ring

theorem moment_one_covariance {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0) :
    let μ := ∑ i, (y i)^2
    let J := ∑ i, (x i * y i)^2
    2 * ((n : ℝ) - 4 * μ) * J ≤ momentOn Finset.univ x y 1 := by
  intro μ J
  let K := ∑ i, (x i * y i) * (y i)^2
  let a (i : Fin n) := (x i)^2 - (y i)^2
  let b (i : Fin n) := 2 * x i * y i
  let c (i : Fin n) := (a i)^2 - (b i)^2
  let d (i : Fin n) := 2 * a i * b i
  have hdouble {A B C D : ℝ} (h₁ : A^2 + B^2 = 1) (h₂ : C^2 + D^2 = 1) :
      (A^2 - B^2) * (C^2 - D^2) + (2*A*B) * (2*C*D) =
        2*(A*C+B*D)^2 - 1 := by
    linear_combination -(A^2+B^2) * h₂ - h₁
  have hnorm (i : Fin n) : (a i)^2 + (b i)^2 = 1 := by
    calc
      _ = ((x i)^2 + (y i)^2)^2 := by dsimp [a,b]; ring
      _ = _ := by rw [hu]; norm_num
  have hpair (i j : Fin n) : 1 - (c i * c j + d i * d j) =
      8 * (gram x y i j ^ 2 * (1 - gram x y i j ^ 2)) := by
    have h₁ := hdouble (hu i) (hu j)
    change a i * a j + b i * b j = 2 * gram x y i j ^ 2 - 1 at h₁
    have h₂ := hdouble (hnorm i) (hnorm j)
    change c i * c j + d i * d j = 2 * (a i * a j + b i * b j)^2 - 1 at h₂
    rw [h₁] at h₂
    rw [h₂]
    ring
  have hc' (i : Fin n) : c i = 1 - 8*(x i*y i)^2 := by
    have h := hnorm i
    dsimp [b] at h
    dsimp [c, b]
    nlinarith only [h]
  have hd' (i : Fin n) : d i = 4*(x i*y i) - 8*((x i*y i)*(y i)^2) := by
    dsimp [a,b,d]
    linear_combination (4 * x i * y i) * hu i
  have hcs : (∑ i, c i) = (n : ℝ) - 8*J := by
    simp [hc', Finset.sum_sub_distrib, ← Finset.mul_sum, J]
  have hds : (∑ i, d i) = -8*K := by
    simp [hd', Finset.sum_sub_distrib, ← Finset.mul_sum, hc, K]
  have hexpand :
      8 * momentOn Finset.univ x y 1 = (n : ℝ)^2 - (∑ i, c i)^2 - (∑ i, d i)^2 := by
    calc
      _ = ∑ i, ∑ j, 8 * (gram x y i j ^ 2 * (1 - gram x y i j ^ 2)) := by
        simp only [momentOn, mul_one, Finset.mul_sum]
      _ = ∑ i, ∑ j, (1 - (c i * c j + d i * d j)) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hpair i j).symm
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hK : K^2 ≤ J * (μ - J) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin n => x i * y i) (g := fun i : Fin n => (y i)^2)
    have hyt (i : Fin n) : ((y i)^2)^2 = (y i)^2 - (x i * y i)^2 := by
      linear_combination ((y i)^2) * hu i
    simpa only [hyt, Finset.sum_sub_distrib, K, J, μ] using hcs
  rw [hcs,hds] at hexpand
  nlinarith only [hexpand, hK]

theorem small_mass_of_violation {n h μ C : ℝ} (hn : 101 ≤ n) (hμ : 0 ≤ μ)
    (hminor : μ ≤ n / 2) (hscale : 7/10 ≤ n*h)
    (hcorrection : h*μ*(n-μ) ≤ C) (hbad : C < 1) :
    μ < 17/10 := by
  have hn₀ : 0 < n := by linarith
  have hx : μ/n ≤ 1/2 := by
    rw [div_le_iff₀ hn₀]
    linarith only [hminor]
  have hf : 0 ≤ μ*(1-μ/n) := mul_nonneg hμ (by linarith only [hx])
  have hident : (n*h)*(μ*(1-μ/n)) = h*μ*(n-μ) := by
    field_simp [hn₀.ne'] <;> ring
  have hmain : (7/10)*(μ*(1-μ/n)) < 1 :=
    ((mul_le_mul_of_nonneg_right hscale hf).trans (hident.le.trans hcorrection)).trans_lt hbad
  have hfirst : μ < 25/8 := by
    have hpos := mul_nonneg hμ (show 0 ≤ 1/2-μ/n by linarith only [hx])
    nlinarith only [hmain, hpos]
  have hxd : μ/n ≤ (25/8)/101 :=
    div_le_div₀ (by norm_num) hfirst.le (by norm_num) hn
  have hm := mul_nonneg hμ (show 0 ≤ (25/8)/101-μ/n by linarith only [hxd])
  nlinarith only [hmain, hm]

end FrameUniformCertificate

namespace FrameUniformCertificate

/-- Convert the normalized moment bounds into the exact real expression used
by the rational energy boxes. The maximums remove any negative lower terms. -/
theorem energy_from_moments {s r μ n b₀ b₁ b₂ b₃ : ℝ} (hn : 101 ≤ n)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 17 / 10) (ht : r * (2-r) ≤ μ)
    (hb₀ : b₀ = 2*μ*(1-μ/n)) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hweak : (1-2*μ)*b₀ ≤ b₁)
    (hcov : 2*(1-4*μ/n)*max ((1-r*(2-r))*μ)
      ((r*(2-r))*(1-r*(2-r))+(μ-r*(2-r))*(1-(μ-r*(2-r)))) ≤ b₁)
    (h₁ : (b₀-2*(μ/n+r*(2-r))) * (max 0 (1-2*(μ-r*(2-r)))) ≤ b₁)
    (h₂ : (b₀-2*(μ/n+r*(2-r))) * (max 0 (1-2*(μ-r*(2-r))))^2 ≤ b₂)
    (h₃ : (b₀-2*(μ/n+r*(2-r))) * (max 0 (1-2*(μ-r*(2-r))))^3 ≤ b₃) :
    realLowerEnergy s r r μ μ ≤ (7/10) * ((693/1000)*b₀ + (193/1000)*b₁ +
      (109/1000)*b₂ + (76/1000)*b₃ - (182/1000)*s^2/n) := by
  let t := r * (2-r)
  let b := 2*μ*(1-μ/101)
  let u := μ-t
  let f := max 0 (1-2*u)
  let B := b₀-2*(μ/n+t)
  let bR := max 0 (b-2*(μ/101+t))
  let J := max 0 (max ((1-t)*μ) (t*(1-t)+u*(1-u)))
  have hn₀ : 0 < n := by linarith
  have hd : μ/n ≤ μ/101 := div_le_div_of_nonneg_left hμ (by norm_num) hn
  have hb : b ≤ b₀ := by
    rw [hb₀]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hd 1) (by positivity)
  have hb₀' : 0 ≤ b := by
    exact mul_nonneg (by positivity) (by linarith only [hμ₁])
  have hB : b-2*(μ/101+t) ≤ B := by
    dsimp [B]
    linarith only [hb, hd]
  have hf : 0 ≤ f := le_max_left _ _
  have scaled {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (h : B*a ≤ z) :
      bR*a ≤ z := by
    dsimp [bR]
    by_cases hsg : 0 ≤ b-2*(μ/101+t)
    · rw [max_eq_right hsg]
      exact (mul_le_mul_of_nonneg_right hB ha).trans h
    · rw [max_eq_left (le_of_not_ge hsg), zero_mul]
      exact hz
  have hR₁ : bR*f ≤ b₁ := scaled hf hb₁ h₁
  have hR₂ : bR*f^2 ≤ b₂ := scaled (sq_nonneg f) hb₂ h₂
  have hR₃ : bR*f^3 ≤ b₃ := scaled (pow_nonneg hf 3) hb₃ h₃
  have hm : (1-2*μ)*b ≤ b₁ := by
    by_cases h : 0 ≤ 1 - 2*μ
    · exact (mul_le_mul_of_nonneg_left hb h).trans hweak
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hb₀').trans hb₁
  have hJ : 2*(1-4*μ/101)*J ≤ b₁ := by
    have hd4 : 4*μ/n ≤ 4*μ/101 := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4)
    dsimp [J]
    by_cases h : 0 ≤ max ((1-t)*μ) (t*(1-t)+u*(1-u))
    · rw [max_eq_right h]
      apply le_trans _ hcov
      exact mul_le_mul_of_nonneg_right (by linarith only [hd4]) h
    · rw [max_eq_left (le_of_not_ge h), mul_zero]
      exact hb₁
  have hFirst : max (max 0 (max ((1-2*μ)*b) (2*(1-4*μ/101)*J))) (bR*f) ≤ b₁ :=
    max_le (max_le hb₁ (max_le hm hJ)) hR₁
  have hpenalty : s^2/n ≤ s^2/101 :=
    div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) hn
  simp only [realLowerEnergy, min_self, max_eq_right (sub_nonneg.mpr ht)]
  change (7/10) * ((693/1000)*b + (193/1000) *
    max (max 0 (max ((1-2*μ)*b) (2*(1-4*μ/101)*J))) (bR*f) +
    (109/1000)*bR*f^2 + (76/1000)*bR*f^3 - (182/1000)*s^2/101) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_div_assoc (182/1000 : ℝ) (s^2) 101, mul_div_assoc (182/1000 : ℝ) (s^2) n]
  linarith only [hb, hFirst, hR₂, hR₃, hpenalty]

theorem energy_contradicts_competitor {s E n h C : ℝ} (hn : 0 < n) (hs : 0 ≤ s)
    (hs₁ : s ≤ 1) (hscale : 7/10 ≤ n*h) (htangent : h*E ≤ C)
    (hbad : C < 1-s^2) (henergy : 1-s^2 ≤ (7/10)*(E/n)) : False := by
  have hdefect : 0 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁) (show 0 ≤ 1+s by linarith only [hs])]
  have hE : 0 ≤ E/n := by linarith only [hdefect.trans henergy]
  have hscaled := mul_le_mul_of_nonneg_right hscale hE
  have heq : n*h*(E/n) = h*E := by field_simp [hn.ne']
  rw [heq] at hscaled
  exact (not_lt_of_ge (henergy.trans (hscaled.trans htangent))) hbad

end FrameUniformCertificate

namespace FrameUniformCertificate

theorem entropy_tangent {d : ℝ} (hd : -1 ≤ d) :
    (1 - d^2)/2 ≤ FrameDeletion.entropy d := by
  by_cases he : d = -1
  · subst d
    norm_num [FrameDeletion.entropy]
  let t := (1+d)/2
  have hp := lt_of_le_of_ne hd (Ne.symm he)
  have ht : 0 < t := by dsimp [t]; linarith only [hp]
  have hl := Real.log_le_sub_one_of_pos ht
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+d by linarith)
  change (1-d^2)/2 ≤ -(1+d)*Real.log t
  dsimp [t] at hm
  nlinarith only [hm]

theorem principal_defect_correction {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0)
    {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h < 1) :
    let μ := ∑ i, (y i)^2
    h * μ * ((n : ℝ) - μ) ≤ ∑ i, ∑ j, FrameDeletion.correction h (gram x y i j) := by
  intro μ
  have point (i j : Fin n) : h/2 * (1-(gram x y i j)^2) ≤
      FrameDeletion.correction h (gram x y i j) := by
    have hg : -1 ≤ gram x y i j := by
      have h := gram_det_identity x y hu i j
      by_contra! hbad
      have hs := mul_self_lt_mul_self (show (0 : ℝ) ≤ 1 by norm_num) (show 1 < -gram x y i j by linarith)
      nlinarith only [h, hs, sq_nonneg (x i * y j - x j * y i)]
    have h := (mul_le_mul_of_nonneg_left (entropy_tangent hg) hh₀).trans
      (FrameDeletion.correction_entropy hg hh₁)
    linarith only [h]
  have hsum : h/2 * momentOn Finset.univ x y 0 ≤
      ∑ i, ∑ j, FrameDeletion.correction h (gram x y i j) := by
    simpa only [momentOn, mul_zero, pow_zero, one_mul, Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => point i j)
  rw [moment_zero_principal x y hu hc] at hsum
  nlinarith only [hsum]

end FrameUniformCertificate

namespace FrameUniformCertificate

theorem covariance_mass_bounds {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (e : Fin n)
    (hy : ∀ i, (y i)^2 ≤ (y e)^2) :
    let μ := ∑ i, (y i)^2
    let t := (y e)^2
    let u := μ-t
    max ((1-t)*μ) (t*(1-t)+u*(1-u)) ≤ ∑ i, (x i * y i)^2 := by
  intro μ t u
  have term (i : Fin n) : (x i*y i)^2 = (y i)^2 * (1-(y i)^2) := by
    linear_combination ((y i)^2) * hu i
  apply max_le
  · dsimp [μ]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [term]
      have h := mul_nonneg (sq_nonneg (y i)) (sub_nonneg.mpr (hy i))
      dsimp [t]
      nlinarith only [h]
  · let A : Finset (Fin n) := Finset.univ.erase e
    have hrem : (∑ i ∈ A, (y i)^2) + (y e)^2 = μ :=
      Finset.sum_erase_add _ _ (Finset.mem_univ e)
    have hU : (∑ i ∈ A, (y i)^2) = u := by dsimp [u,t]; linarith only [hrem]
    have hpt (i : Fin n) (hi : i ∈ A) : ((y i)^2)^2 ≤ (y i)^2*u := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (fun j _ => sq_nonneg (y j)) hi).trans hU.le) (sq_nonneg _)
    have hSq : (∑ i ∈ A, ((y i)^2)^2) ≤ u^2 := by
      have h := Finset.sum_le_sum hpt
      rw [← Finset.sum_mul, hU] at h
      simpa only [pow_two] using h
    have hres : u*(1-u) ≤ ∑ i ∈ A, (x i * y i)^2 := by
      simp only [term, mul_sub, mul_one, ← pow_two, Finset.sum_sub_distrib, hU]
      nlinarith only [hSq]
    have hsum : (∑ i ∈ A, (x i * y i)^2) + (x e * y e)^2 = ∑ i, (x i * y i)^2 :=
      Finset.sum_erase_add _ _ (Finset.mem_univ e)
    rw [term e] at hsum
    dsimp [t]
    linarith only [hsum,hres]

theorem moment_mono_domain {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (x y : Fin n → ℝ) (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (h : ℕ) :
    momentOn A x y h ≤ momentOn B x y h := by
  have hnonneg (i j : Fin n) : 0 ≤
      gram x y i j ^ (2*h) * (1 - gram x y i j ^ 2) := by
    rw [pow_mul]
    apply mul_nonneg (pow_nonneg (sq_nonneg _) _)
    linarith only [gram_det_identity x y hu i j, sq_nonneg (x i*y j-x j*y i)]
  unfold momentOn
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, gram x y i j ^ (2*h) * (1-gram x y i j^2) :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hAB fun j _ _ => hnonneg i j
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAB fun i _ _ =>
      Finset.sum_nonneg fun j _ => hnonneg i j

theorem moment_zero_erase {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (e : Fin n) :
    momentOn (Finset.univ.erase e) x y 0 = momentOn Finset.univ x y 0 -
      2 * ∑ j, (1 - (gram x y e j)^2) := by
  let A : Finset (Fin n) := Finset.univ.erase e
  let f (i j : Fin n) := 1 - (gram x y i j)^2
  have hsym (i j : Fin n) : f i j = f j i := by
    dsimp [f, gram]
    ring
  have hdiag : f e e = 0 := by
    have h : gram x y e e = 1 := by simpa [gram, pow_two] using hu e
    simp [f, h]
  have hrow : (∑ j ∈ A, f e j) + f e e = ∑ j, f e j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ e)
  have hcol : (∑ i ∈ A, f i e) = ∑ j, f e j := by
    rw [hdiag, add_zero] at hrow
    calc
      _ = ∑ i ∈ A, f e i := Finset.sum_congr rfl fun i _ => hsym i e
      _ = _ := hrow
  have heach (i : Fin n) : (∑ j ∈ A, f i j) + f i e = ∑ j, f i j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ e)
  have hinner : (∑ i ∈ A, ∑ j ∈ A, f i j) + (∑ i ∈ A, f i e) =
      ∑ i ∈ A, ∑ j, f i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => heach i
  have houter : (∑ i ∈ A, ∑ j, f i j) + (∑ j, f e j) =
      ∑ i, ∑ j, f i j := Finset.sum_erase_add _ _ (Finset.mem_univ e)
  simp only [momentOn, mul_zero, pow_zero, one_mul]
  change (∑ i ∈ A, ∑ j ∈ A, f i j) = (∑ i, ∑ j, f i j) - 2 * (∑ j, f e j)
  linarith only [houter,hinner,hcol]

end FrameUniformCertificate

namespace FrameUniformCertificate

theorem moment_zero_row {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0) (e : Fin n) :
    let μ := ∑ i, (y i)^2
    ∑ j, (1 - (gram x y e j)^2) = μ + ((n : ℝ) - 2*μ)*(y e)^2 := by
  intro μ
  have tr : (∑ i, (x i)^2) + μ = (n : ℝ) := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hu i
    simpa [μ, Finset.sum_add_distrib] using he
  have hint (j : Fin n) :
      gram x y e j ^ 2 = (x e)^2*(x j)^2 + (2*x e*y e)*(x j*y j) + (y e)^2*(y j)^2 := by
    simp only [gram]
    ring
  simp only [hint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
  rw [show (∑ i, (x i)^2) = (n : ℝ)-μ by linarith only [tr]]
  rw [show (∑ i, (y i)^2) = μ from rfl]
  linear_combination -(↑n-μ) * hu e

theorem principal_normalized_energy {n : ℕ} (x y : Fin n → ℝ)
    (hn : 101 ≤ (n : ℝ)) (hu : ∀ i, (x i)^2 + (y i)^2 = 1)
    (hc : (∑ i,x i*y i) = 0) (e : Fin n) (hy : ∀ i, (y i)^2 ≤ (y e)^2)
    {s r : ℝ} (ht : r*(2-r) = (y e)^2) (hμMax : (∑ i, (y i)^2) ≤ 17/10) :
    let M (j : ℕ) := momentOn Finset.univ x y j / (n : ℝ)
    realLowerEnergy s r r (∑ i, (y i)^2) (∑ i, (y i)^2) ≤
      (7/10)*((693/1000)*M 0+(193/1000)*M 1+
        (109/1000)*M 2+(76/1000)*M 3-(182/1000)*s^2/(n : ℝ)) := by
  intro M
  let N := (n : ℝ)
  let μ := ∑ i, (y i)^2
  let t := (y e)^2
  let u := μ-t
  let A : Finset (Fin n) := Finset.univ.erase e
  have hN : 0 < N := by linarith
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have hT : t ≤ μ := Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ e)
  have h₀ : M 0 = 2*μ*(1-μ/N) := by
    dsimp [M]
    rw [moment_zero_principal x y hu hc]
    change 2*μ*(N-μ)/N = _
    field_simp [hN.ne'] <;> ring
  have hM (j : ℕ) : 0 ≤ M j := by
    have h := moment_mono_domain (A := (∅ : Finset (Fin n))) (B := Finset.univ)
      (Finset.empty_subset _) x y hu j
    simp [momentOn] at h
    exact div_nonneg h hN.le
  have hWeak : (1-2*μ)*M 0 ≤ M 1 := by
    have h := (div_le_div_iff_of_pos_right hN).mpr (moment_lower_on Finset.univ x y hu 1)
    change momentOn Finset.univ x y 0 * (max 0 (1-2*μ))^1/N ≤ M 1 at h
    rw [pow_one] at h
    rw [mul_comm (momentOn Finset.univ x y 0), mul_div_assoc] at h
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (hM 0)).trans h
  have hCov : 2*(1-4*μ/N)*max ((1-t)*μ) (t*(1-t)+u*(1-u)) ≤ M 1 := by
    let J := max ((1-t)*μ) (t*(1-t)+u*(1-u))
    have hJ := covariance_mass_bounds x y hu e hy
    have hcoef : 0 ≤ 2*(N-4*μ) := by linarith only [hn,hμMax]
    have h := (mul_le_mul_of_nonneg_left hJ hcoef).trans (moment_one_covariance x y hu hc)
    change 2*(N-4*μ)*J ≤ momentOn Finset.univ x y 1 at h
    apply (le_div_iff₀ hN).mpr
    change (2*(1-4*μ/N)*J)*N ≤ momentOn Finset.univ x y 1
    have he : (2*(1-4*μ/N)*J)*N = 2*(N-4*μ)*J := by
      field_simp [hN.ne'] <;> ring
    rw [he]
    exact h
  have hU : (∑ i ∈ A, (y i)^2) = u := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := fun i : Fin n => (y i)^2)
      (Finset.mem_univ e)
    dsimp [u,t,μ]
    linarith only [h]
  have hRest : M 0 - 2*(μ/N+t) ≤ momentOn A x y 0 / N := by
    dsimp [A]
    rw [moment_zero_erase x y hu e, moment_zero_row x y hu hc e]
    change M 0 - 2*(μ/N+t) ≤ (momentOn Finset.univ x y 0 - 2*(μ+(N-2*μ)*t))/N
    rw [sub_div, mul_div_assoc]
    have hd : (μ+(N-2*μ)*t)/N ≤ μ/N+t := by
      rw [div_le_iff₀ hN]
      have he : (μ/N+t)*N = μ+N*t := by field_simp [hN.ne'] <;> ring
      rw [he]
      nlinarith only [mul_nonneg hμ (sq_nonneg (y e))]
    change M 0 - 2*(μ/N+t) ≤ M 0 - 2*((μ+(N-2*μ)*t)/N)
    linarith only [hd]
  have hHigher (j : ℕ) : (M 0 - 2*(μ/N+t))*max 0 (1-2*u)^j ≤ M j := by
    have h := (moment_lower_on A x y hu j).trans
      (moment_mono_domain (Finset.subset_univ A) x y hu j)
    rw [hU] at h
    have hdiv := (div_le_div_iff_of_pos_right hN).mpr h
    rw [mul_comm (momentOn A x y 0), mul_div_assoc, mul_comm] at hdiv
    exact (mul_le_mul_of_nonneg_right hRest (pow_nonneg (le_max_left _ _) _)).trans hdiv
  apply energy_from_moments hn hμ hμMax (ht.trans_le hT) h₀ (hM 1) (hM 2) (hM 3) hWeak
  · rw [ht]
    exact hCov
  · rw [ht]
    simpa only [pow_one] using hHigher 1
  · rw [ht]
    exact hHigher 2
  · rw [ht]
    exact hHigher 3

end FrameUniformCertificate

end


section

open scoped BigOperators

namespace FrameDeletion

open OMA.S_arxiv_2212_04444

/-- The squared length of the vector sum is the sum of all Gram entries. -/
theorem sum_norm_gram {n : ℕ} (u : Fin n → ℝ × ℝ) :
    dot (vectorSum u) (vectorSum u)=∑ i,∑ j,dot (u i) (u j) := by
  simp only [dot,vectorSum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]

/-- The strict correction and moment inequalities after an arbitrary orthogonal
change of coordinates on the doubled vectors. -/
theorem strict_competitor_gram (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*k+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes k))
    (V : Fin (2*k+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j)) :
    let s := vectorSum V
    let c := ∑ i,∑ j,correction (1-p/2) (dot (V i) (V j))
    0 ≤ c ∧ c<1-dot s s ∧ dot s s<1 := by
  simpa only [sum_norm_gram,gram] using
    (strict_competitor_correction k hp hp2 X hX hbad)

private theorem correction_on_unit {e u : ℝ × ℝ} {h : ℝ}
    (he : dot e e=1) (hu : dot u u=1) (h0 : 0 ≤ h) (h1 : h<1) :
    0 ≤ correction h (dot e u) := by
  have hlo : -1 ≤ dot e u := by
    unfold dot at he hu ⊢
    nlinarith only [he,hu,sq_nonneg (e.1+u.1),sq_nonneg (e.2+u.2)]
  have hhi : dot e u ≤ 1 := by
    unfold dot at he hu ⊢
    nlinarith only [he,hu,sq_nonneg (e.1-u.1),sq_nonneg (e.2-u.2)]
  let t := (1+dot e u)/2
  have h := Real.rpow_le_rpow_of_exponent_ge' (show 0 ≤ t by dsimp [t]; linarith)
    (show t ≤ 1 by dsimp [t]; linarith) (show 0 ≤ 1-h by linarith) (show 1-h ≤ 1 by linarith)
  rw [Real.rpow_one] at h
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)

/-- Convert the normalized rational deletion test to the exact strict
averaging inequality. The positive part handles boxes with negative row bound. -/
theorem uniform_margin {m h s2 ρ D t μ H : ℝ} (hm : 50 ≤ m) (hh : 0 ≤ h)
    (hn : 7/10 ≤ (2*m+1)*h) (hρ : ρ ≤ 1)
    (hH : H ≤ (2*m+1)*(1-t+μ/101))
    (hbox : D+ρ-s2+max 0 (1+s2-2*ρ)/100+1/10 ≤
      (7/10)*((693/1000)*(1-1/101)-(1-t+μ/101))) :
    m*(D+ρ-s2)+(1+s2-2*ρ)/2 + m*(99/1000) <
      max 0 (m*(h*(2*m*Real.log 2-H+(1-Real.log 2)*(1-ρ)))) := by
  let n := 2*m+1
  let B := (693/1000)*(1-1/101)-(1-t+μ/101)
  let G := 2*m*Real.log 2-H+(1-Real.log 2)*(1-ρ)
  have hm₀ : 0 < m := by linarith
  have hLB : n*B ≤ G := by
    dsimp [n,B,G]
    nlinarith only [hH,hm,
      mul_nonneg hm₀.le (show 0 ≤ Real.log 2-693/1000 by linarith only [Real.log_two_gt_d9]),
      mul_nonneg (show 0 ≤ 1-Real.log 2 by linarith only [Real.log_two_lt_d9]) (sub_nonneg.mpr hρ)]
  have hquad : (1+s2-2*ρ)/2 ≤ m*(max 0 (1+s2-2*ρ)/100) := by
    by_cases hx : 0 ≤ 1+s2-2*ρ
    · rw [max_eq_right hx]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm) hx]
    · rw [max_eq_left (le_of_not_ge hx)]
      linarith
  have hmB : m*(D+ρ-s2)+(1+s2-2*ρ)/2 + m*(99/1000) < m*((7/10)*B) := by
    dsimp [B]
    nlinarith only [hquad,mul_le_mul_of_nonneg_left hbox hm₀.le,hm₀]
  by_cases hB : 0 ≤ B
  · apply hmB.trans_le
    apply le_trans _ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ hm₀.le
    change (7/10)*B ≤ h*G
    have hn' : 7/10 ≤ n*h := hn
    nlinarith only [mul_nonneg hB (sub_nonneg.mpr hn'),mul_nonneg hh (sub_nonneg.mpr hLB)]
  · apply hmB.trans_le
    apply le_trans _ (le_max_left _ _)
    exact mul_nonpos_of_nonneg_of_nonpos hm₀.le
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hB))

/-- Rotate the doubled vectors, group their directions into two blocks of
equal size and a remaining point, then remove a pair supplied by the
averaged entropy margin. Only pairwise Gram values need to be preserved. -/
theorem transport_entropy_groups (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j))
    (σ : ((Fin (k+1) ⊕ Fin (k+1)) ⊕ Unit) ≃ Fin (2*(k+1)+1))
    (D ρ : ℝ) :
    let s := vectorSum V
    let e := V (σ (.inr ()))
    let u : Fin (k+1) → ℝ × ℝ := fun i => V (σ (.inl (.inl i)))
    let v : Fin (k+1) → ℝ × ℝ := fun j => V (σ (.inl (.inr j)))
    let m : ℝ := k+1
    dot s e ≤ ρ →
    2*m^2-2*m*D ≤ dot (vectorSum u) (vectorSum u)+dot (vectorSum v) (vectorSum v) →
    m*(D+ρ-dot s s)+(1+dot s s-2*ρ)/2 + m*(99/1000) <
      max 0 (m*((1-p/2)*(2*m*Real.log 2-((∑ i,(dot e (u i))^2)+(∑ j,(dot e (v j))^2))
          +(1-Real.log 2)*(1-ρ)))) →
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y + (99/1000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  intro s e u v m hρ hD hm
  have hunit (i : Fin (2*(k+1)+1)) : dot (V i) (V i)=1 :=
    (gram i i).trans (doubled_unit hX i)
  have coord (f : Fin (2*(k+1)+1) → ℝ) :
      (∑ i,f i)=(∑ i : Fin (k+1),f (σ (.inl (.inl i))))+
        (∑ j : Fin (k+1),f (σ (.inl (.inr j))))+f (σ (.inr ())) := by
    calc
      _ = ∑ z,f (σ z) := (σ.sum_comp f).symm
      _ = _ := by simp [Fintype.sum_sum_type]
  have hs₁ : s.1=(vectorSum u).1+(vectorSum v).1+e.1 := coord (fun i => (V i).1)
  have hs₂ : s.2=(vectorSum u).2+(vectorSum v).2+e.2 := coord (fun i => (V i).2)
  have hcast : ((k+1:ℕ):ℝ)=m := by simp [m]
  have hD' : 2*((k+1:ℕ):ℝ)^2-2*((k+1:ℕ):ℝ)*D ≤
      dot (vectorSum u) (vectorSum u)+dot (vectorSum v) (vectorSum v) := by rw [hcast]; exact hD
  let row := m*((1-p/2)*(2*m*Real.log 2-((∑ i,(dot e (u i))^2)+(∑ j,(dot e (v j))^2))
          +(1-Real.log 2)*(1-ρ)))
  change _ < max 0 row at hm
  have hh₀ : 0 ≤ 1-p/2 := by linarith
  have hh₁ : 1-p/2<1 := by linarith
  have exists_pair : ∃ i j,quadraticChange s (u i) (v j) + (99/1000)/((k+1:ℕ):ℝ) <
      correction (1-p/2) (dot e (u i))+correction (1-p/2) (dot e (v j)) := by
    by_cases hr : 0 ≤ row
    · rw [max_eq_right hr] at hm
      exact exists_pair_from_entropy (k:=k+1) (by omega) u v
        (fun i => hunit _) (fun j => hunit _) (hunit _) hh₀ hh₁
        hs₁ hs₂ hρ hD' (by rw [hcast]; exact hm)
    · rw [max_eq_left (le_of_not_ge hr)] at hm
      have hquad := sum_change_upper (k:=k+1) (by omega) u v
        (fun i => hunit _) (fun j => hunit _) (hunit _) hs₁ hs₂ hρ hD'
      rw [hcast] at hquad
      apply pair_from_total (by omega) u v (fun i => correction (1-p/2) (dot e (u i)))
        (fun j => correction (1-p/2) (dot e (v j)))
      rw [hcast]
      apply ((add_le_add_left hquad (m*(99/1000))).trans_lt hm).trans_le
      exact mul_nonneg (by positivity) (add_nonneg
        (Finset.sum_nonneg fun i _ => correction_on_unit (hunit _) (hunit _) hh₀ hh₁)
        (Finset.sum_nonneg fun j _ => correction_on_unit (hunit _) (hunit _) hh₀ hh₁))
  obtain ⟨i,j,hij⟩ := exists_pair
  let a := σ (Sum.inl (Sum.inl i))
  let b := σ (Sum.inl (Sum.inr j))
  let c := σ (Sum.inr ())
  have hab : a≠b := fun h => by simpa [a,b] using σ.injective h
  have hca : c≠a := fun h => by simpa [c,a] using σ.injective h
  have hcb : c≠b := fun h => by simpa [c,b] using σ.injective h
  apply transport_chosen k hp hp2 X hX c a b hab hca hcb hbad
  change quadraticChange (vectorSum V) (V a) (V b) + (99/1000)/((k+1:ℕ):ℝ) <
    correction (1-p/2) (dot (V c) (V a))+correction (1-p/2) (dot (V c) (V b)) at hij
  simpa only [quadraticChange_congr V (doubled X) gram,gram,Nat.cast_add,Nat.cast_one] using hij

end FrameDeletion


namespace FramePowerFive

open Set

def gram {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i*a j+b i*b j

private theorem gram_abs {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1)
    (i j : Fin n) : |gram a b i j| ≤ 1 := by
  have he : (gram a b i j)^2+(a i*b j-b i*a j)^2=1 := by
    calc
      _ = ((a i)^2+(b i)^2)*((a j)^2+(b j)^2) := by unfold gram; ring
      _ = _ := by simp [h]
  nlinarith only [he,sq_nonneg (a i*b j-b i*a j), sq_abs (gram a b i j),
    abs_nonneg (gram a b i j)]

private theorem gram_first {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, gram a b i j := by
  simp only [gram, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i, a i), sq_nonneg (∑ i, b i)]

private theorem gram_cubic {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1) :
    3*(∑ i,∑ j,gram a b i j) ≤ 4*(∑ i,∑ j,(gram a b i j)^3) := by
  let x (i : Fin n) := (a i)^3-3*a i*(b i)^2
  let y (i : Fin n) := 3*(a i)^2*b i-(b i)^3
  have hp (i j : Fin n) : 4*(gram a b i j)^3-3*gram a b i j=gram x y i j := by
    calc
      _ = 4*(gram a b i j)^3-3*gram a b i j*((a i)^2+(b i)^2)*((a j)^2+(b j)^2) := by simp [h]
      _ = _ := by dsimp [gram,x,y]; ring
  have hh : 0 ≤ ∑ i, ∑ j, (4*(gram a b i j)^3-3*gram a b i j) := by
    simpa only [hp] using (gram_first x y)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  linarith only [hh]



end FramePowerFive

namespace FramePowerFive

open Set

private noncomputable def tailWeight : ℝ := 319/420-Real.log 2
private noncomputable def logTaylor (x : ℝ) : ℝ := x-x^2/2+x^3/3-x^4/4+x^5/5-x^6/6+x^7/7
private noncomputable def logGap (x : ℝ) := logTaylor x-tailWeight*x^8-Real.log (1+x)
private noncomputable def gapSlope (x : ℝ) := x^7*(1-8*tailWeight*(1+x))/(1+x)

private theorem tail_pos : 0<tailWeight := by
  dsimp [tailWeight]; linarith only [Real.log_two_lt_d9]

private theorem tail_small : 8*tailWeight<1 := by
  dsimp [tailWeight]; linarith only [Real.log_two_gt_d9]

private theorem logGap_deriv {x : ℝ} (hx : -1<x) : HasDerivAt logGap (gapSlope x) x := by
  have h2 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2))
  have h3 := h2.add ((hasDerivAt_pow 3 x).div_const 3)
  have h4 := h3.sub ((hasDerivAt_pow 4 x).div_const 4)
  have h5 := h4.add ((hasDerivAt_pow 5 x).div_const 5)
  have h6 := h5.sub ((hasDerivAt_pow 6 x).div_const 6)
  have h7 := h6.add ((hasDerivAt_pow 7 x).div_const 7)
  have h8 := h7.sub ((hasDerivAt_pow 8 x).const_mul tailWeight)
  have hlin : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
  have hn : (1+x:ℝ)≠0 := by linarith
  have ht := h8.sub ((Real.hasDerivAt_log hn).comp x hlin)
  convert! ht using 1 <;> try rfl
  dsimp [gapSlope]
  field_simp [hn] <;> ring

private theorem logGap_between {a b : ℝ} (ha : -1<a) (hab : a<b) :
    ∃ c∈Ioo a b,logGap b-logGap a=gapSlope c*(b-a) := by
  have hc : ContinuousOn logGap (Icc a b) := fun x hx =>
    (logGap_deriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c,hc',h⟩ := exists_hasDerivAt_eq_slope logGap gapSlope hab hc
    (fun x hx => logGap_deriv (ha.trans hx.1))
  exact ⟨c,hc',(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h |>.symm⟩

/-- A degree-eight upper bound for the logarithm anchored at both 0 and 1.
Its error derivative has at most one zero in (0,1). -/
theorem log_minorant_gap {x : ℝ} (hx : -1<x) (hx1 : x ≤ 1) : 0 ≤ logGap x := by
  have h₀ : logGap 0=0 := by norm_num [logGap,logTaylor]
  have h₁ : logGap 1=0 := by norm_num [logGap,logTaylor,tailWeight] <;> ring
  rcases lt_trichotomy x 0 with hn|hz|hp
  · obtain ⟨c,hc,he⟩ := logGap_between hx hn
    have hpow : c^7 ≤ 0 := by
      rw [show c^7=(c^3)^2*c by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc.2.le
    have hbr : 0 ≤ 1-8*tailWeight*(1+c) := by
      nlinarith only [tail_small,mul_nonpos_of_nonneg_of_nonpos tail_pos.le hc.2.le]
    have hs : gapSlope c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hpow hbr) (by linarith only [hx,hc.1])
    linarith only [he,h₀,mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hn.le)]
  · rw [hz,h₀]
  · rcases hx1.eq_or_lt with he|hl
    · rw [he,h₁]
    by_cases h : 0 ≤ 1-8*tailWeight*(1+x)
    · obtain ⟨c,hc,he⟩ := logGap_between (by norm_num : (-1:ℝ)<0) hp
      have hbr : 0 ≤ 1-8*tailWeight*(1+c) := by
        nlinarith only [h,mul_nonneg tail_pos.le (sub_nonneg.mpr hc.2.le)]
      have hs : 0 ≤ gapSlope c := div_nonneg
        (mul_nonneg (pow_nonneg hc.1.le _) hbr) (by linarith only [hc.1])
      linarith only [he,h₀,mul_nonneg hs (sub_nonneg.mpr hp.le)]
    · obtain ⟨c,hc,he⟩ := logGap_between hx hl
      have hbr : 1-8*tailWeight*(1+c) ≤ 0 := by
        nlinarith only [le_of_not_ge h,mul_nonneg tail_pos.le (sub_nonneg.mpr hc.1.le)]
      have hs : gapSlope c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hp.trans hc.1).le _) hbr)
        (by linarith only [hp,hc.1])
      linarith only [he,h₁,mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hl.le)]

private noncomputable def entropyPoly (d : ℝ) : ℝ :=
  Real.log 2*(1-d^2)+(Real.log 2-1/2)*(d^2*(1-d^2))+
  (Real.log 2-7/12)*(d^4*(1-d^2))+(Real.log 2-37/60)*(d^6*(1-d^2))+
  (Real.log 2-1)*d+(1/6)*d^3+(1/20)*d^5+(1/42)*d^7+tailWeight*d^9

theorem entropy_pointwise {d : ℝ} (hd : d∈Icc (-1) 1) :
    entropyPoly d ≤ FrameDeletion.entropy d := by
  rcases hd.1.eq_or_lt with he|hl
  · rw [← he]
    norm_num [entropyPoly,FrameDeletion.entropy,tailWeight] <;> ring_nf <;> norm_num
  · have hh := log_minorant_gap hl hd.2
    dsimp [logGap] at hh
    have hpos : 0<1+d := by linarith only [hl]
    have heq : entropyPoly d=(1+d)*(Real.log 2-logTaylor d+tailWeight*d^8) := by
      dsimp [entropyPoly,logTaylor,tailWeight]; ring
    rw [heq,FrameDeletion.entropy,Real.log_div hpos.ne' (by norm_num)]
    nlinarith only [mul_nonneg hpos.le hh]

noncomputable def evenMoment {n : ℕ} (a b : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i,∑ k,(gram a b i k)^(2*j)*(1-(gram a b i k)^2)

/-- Four entropy moments with the rational constants in the uniform deletion
certificate, valid for every size and planar unit configuration. -/
theorem uniform_entropy_lower {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i,(a i)^2+(b i)^2=1) :
    (693/1000)*evenMoment a b 0+(193/1000)*evenMoment a b 1+
      (109/1000)*evenMoment a b 2+(76/1000)*evenMoment a b 3-
      (182/1000)*(∑ i,∑ j,gram a b i j) ≤ ∑ i,∑ j,FrameDeletion.entropy (gram a b i j) := by
  let M := evenMoment a b
  let S := ∑ i,∑ j,gram a b i j
  let E := ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
  have hM (j : ℕ) : 0 ≤ M j := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    rw [pow_mul]
    apply mul_nonneg (pow_nonneg (sq_nonneg _) _)
    have ha := abs_le.mp (gram_abs a b h i k)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 1+gram a b i k by linarith only [ha.1])]
  have hS : 0 ≤ S := gram_first a b
  let T (m : ℕ) := ∑ i,∑ j,(gram a b i j)^m
  have h₃ : 3*S ≤ 4*T 3 := gram_cubic a b h
  have h₅ : 0 ≤ T 5 := FrameHermite.planar_gram_power_sum a b 5
  have h₇ : 0 ≤ T 7 := FrameHermite.planar_gram_power_sum a b 7
  have h₉ : 0 ≤ T 9 := FrameHermite.planar_gram_power_sum a b 9
  have hsum : (∑ i,∑ j,entropyPoly (gram a b i j)) ≤ E := Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => entropy_pointwise (abs_le.mp (gram_abs a b h i j))
  have hdec : Real.log 2*M 0+(Real.log 2-1/2)*M 1+
      (Real.log 2-7/12)*M 2+(Real.log 2-37/60)*M 3+
      (Real.log 2-1)*S+(1/6)*T 3+(1/20)*T 5+(1/42)*T 7+tailWeight*T 9 ≤ E := by
    simpa only [entropyPoly,Finset.sum_add_distrib,← Finset.mul_sum,M,evenMoment,S,T,
      Nat.reduceMul,pow_zero,one_mul] using hsum
  change (693/1000)*M 0+(193/1000)*M 1+(109/1000)*M 2+(76/1000)*M 3-(182/1000)*S ≤ E
  have w (i : ℕ) (u v : ℝ) (hu : u ≤ v) : u*M i ≤ v*M i := mul_le_mul_of_nonneg_right hu (hM i)
  nlinarith only [hdec,h₃,h₅,h₇,mul_nonneg tail_pos.le h₉,
    w 0 (693/1000) (Real.log 2) (by linarith only [Real.log_two_gt_d9]),
    w 1 (193/1000) (Real.log 2-1/2) (by linarith only [Real.log_two_gt_d9]),
    w 2 (109/1000) (Real.log 2-7/12) (by linarith only [Real.log_two_gt_d9]),
    w 3 (76/1000) (Real.log 2-37/60) (by linarith only [Real.log_two_gt_d9]),
    mul_nonneg (show 0 ≤ Real.log 2-7/8+182/1000 by linarith only [Real.log_two_gt_d9]) hS]

end FramePowerFive


namespace FrameDeletion

/-- Once the exceptional row is removed, an even number of regular vectors
with rounded horizontal sum of absolute value below two split equally. -/
theorem regular_partition (m : ℕ) (x y : Fin (2*m) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u)
    (hbalance : |∑ i,x i|+u<2) :
    ∃ σ : (Fin m ⊕ Fin m) ≃ Fin (2*m),
      (∀ i,0 ≤ x (σ (.inl i))) ∧ (∀ j,x (σ (.inr j)) ≤ 0) := by
  classical
  let A := Finset.univ.filter fun i => 0 ≤ x i
  let sign (i : Fin (2*m)) : ℝ := if i∈A then 1 else -1
  have mem (i : Fin (2*m)) : i∈A ↔ 0 ≤ x i := by simp [A]
  have point (i : Fin (2*m)) : |sign i-x i| ≤ (y i)^2 := by
    have hab : |x i| ≤ 1 := abs_le_of_sq_le_sq
      (by nlinarith only [unit i,sq_nonneg (y i)]) (by norm_num)
    have hl := abs_le.mp hab
    have hs : |sign i-x i|=1-|x i| := by
      by_cases hi : i∈A
      · simp [sign,hi,abs_of_nonneg ((mem i).mp hi),abs_of_nonneg (sub_nonneg.mpr hl.2)]
      · have hn : x i<0 := lt_of_not_ge (fun h => hi ((mem i).mpr h))
        simp [sign,hi,abs_of_neg hn,abs_of_nonpos (show -1-x i ≤ 0 by linarith),add_comm]
    rw [hs]
    nlinarith only [unit i,sq_abs (x i),mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr hab)]
  have herr := (Finset.abs_sum_le_sum_abs (fun i => sign i-x i) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i)
  rw [Finset.sum_sub_distrib,hu] at herr
  have hsign : |∑ i,sign i|<2 := by
    have h := abs_add_le ((∑ i,sign i)-(∑ i,x i)) (∑ i,x i)
    rw [sub_add_cancel] at h
    linarith only [h,herr,hbalance]
  have he : (∑ i,sign i)=(A.card:ℝ)-Aᶜ.card := by
    rw [← Finset.sum_add_sum_compl A sign]
    have hp (i : Fin (2*m)) (hi : i∈A) : sign i=1 := if_pos hi
    have hn (i : Fin (2*m)) (hi : i∈Aᶜ) : sign i= -1 := if_neg (Finset.mem_compl.mp hi)
    simp [Finset.sum_congr rfl hp,Finset.sum_congr rfl hn] <;> ring
  rw [he,abs_lt] at hsign
  have ha : A.card<Aᶜ.card+2 := by
    exact_mod_cast (show (A.card:ℝ)<Aᶜ.card+2 by linarith only [hsign.2])
  have hb : Aᶜ.card<A.card+2 := by
    exact_mod_cast (show (Aᶜ.card:ℝ)<A.card+2 by linarith only [hsign.1])
  have hc : A.card+Aᶜ.card=2*m := by simp
  have hA : A.card=m := by omega
  let L : Fin m ≃ {i : Fin (2*m) // i∈A} := Fintype.equivOfCardEq (by simp [hA])
  let R : Fin m ≃ {i : Fin (2*m) // i∉A} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,hA,Fintype.card_fin,Fintype.card_fin]
    omega)
  let σ := (Equiv.sumCongr L R).trans (Equiv.sumCompl (fun i => i∈A))
  refine ⟨σ,fun i => (mem (L i).val).mp (L i).property,?_⟩
  intro j
  exact le_of_not_ge (fun h => (R j).property ((mem (R j).val).mpr h))

/-- Uniform displacement bound supplied by the total squared transverse coordinate. -/
theorem regular_displacement {n : ℕ} (x y : Fin n → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u) :
    (∑ i,(1-|x i|)) ≤ u/(1+Real.sqrt (1-u)) := by
  let b := Real.sqrt (1-u)
  have hb : 0<b+1 := by dsimp [b]; positivity
  have h (i : Fin n) : (1-|x i|)*(1+b) ≤ (y i)^2 := by
    have hiy : (y i)^2 ≤ u := by
      rw [← hu]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    have hab : |x i| ≤ 1 := abs_le_of_sq_le_sq
      (by nlinarith only [unit i,sq_nonneg (y i)]) (by norm_num)
    have hmin : b ≤ |x i| := (Real.sqrt_le_left (abs_nonneg _)).mpr
      (by nlinarith only [unit i,hiy,sq_abs (x i)])
    nlinarith only [unit i,sq_abs (x i),
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hmin)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [← Finset.sum_mul,hu] at hsum
  exact (le_div_iff₀ (by dsimp [b] at hb; linarith : 0<1+Real.sqrt (1-u))).mpr hsum

/-- Sum of squared group resultants, with the exact displacement input
consumed by the deletion averaging theorem. -/
theorem regular_group_projection (m : ℕ) (x y : Fin (2*m) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u)
    (σ : (Fin m ⊕ Fin m) ≃ Fin (2*m))
    (hP : ∀ i,0 ≤ x (σ (.inl i))) (hQ : ∀ j,x (σ (.inr j)) ≤ 0) :
    let P (i : Fin m) := (x (σ (.inl i)),y (σ (.inl i)))
    let Q (j : Fin m) := (x (σ (.inr j)),y (σ (.inr j)))
    2*(m:ℝ)^2-2*(m:ℝ)*(u/(1+Real.sqrt (1-u))) ≤
      dot (vectorSum P) (vectorSum P)+dot (vectorSum Q) (vectorSum Q) := by
  intro P Q
  have he : (∑ i,(1-|x i|))=((m:ℝ)-(vectorSum P).1)+((m:ℝ)+(vectorSum Q).1) := by
    rw [← σ.sum_comp (fun i => 1-|x i|),Fintype.sum_sum_type]
    simp only [abs_of_nonneg (hP _),abs_of_nonpos (hQ _),Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,P,Q,vectorSum,sub_neg_eq_add]
  have hdis := regular_displacement x y unit u hu
  rw [he] at hdis
  have hm := mul_le_mul_of_nonneg_left hdis (show 0 ≤ 2*(m:ℝ) by positivity)
  unfold dot
  nlinarith only [hm,sq_nonneg ((m:ℝ)-(vectorSum P).1),sq_nonneg ((m:ℝ)+(vectorSum Q).1),
    sq_nonneg (vectorSum P).2,sq_nonneg (vectorSum Q).2]

/-- Keep a chosen exceptional index fixed, partition the remaining original
indices, and furnish the squared resultants used by the averaging proof. -/
theorem exceptional_partition (m : ℕ) (V : Fin (2*m+1) → ℝ × ℝ)
    (unit : ∀ i,dot (V i) (V i)=1) (e : Fin (2*m+1)) (u : ℝ)
    (hu : (∑ i : Fin (2*m),((V (e.succAbove i)).2)^2)=u)
    (hbalance : |(vectorSum V).1|+|(V e).1|+u<2) :
    ∃ π : ((Fin m ⊕ Fin m) ⊕ Unit) ≃ Fin (2*m+1),
      π (.inr ())=e ∧
      let P (i : Fin m) := V (π (.inl (.inl i)))
      let Q (j : Fin m) := V (π (.inl (.inr j)))
      2*(m:ℝ)^2-2*(m:ℝ)*(u/(1+Real.sqrt (1-u))) ≤
        dot (vectorSum P) (vectorSum P)+dot (vectorSum Q) (vectorSum Q) := by
  let x (i : Fin (2*m)) := (V (e.succAbove i)).1
  let y (i : Fin (2*m)) := (V (e.succAbove i)).2
  have hr (i : Fin (2*m)) : (x i)^2+(y i)^2=1 := by
    simpa only [x,y,dot,pow_two] using unit (e.succAbove i)
  have hsum : (vectorSum V).1=(V e).1+∑ i,x i := by
    change (∑ i,(V i).1)=_
    calc
      _ = ∑ z : Option (Fin (2*m)),(V ((finSuccEquiv' e).symm z)).1 :=
        ((finSuccEquiv' e).symm.sum_comp (fun i => (V i).1)).symm
      _ = _ := by simp [Fintype.sum_option,x] <;> ring
  have hab : |∑ i,x i|+u<2 := by
    have ht := abs_sub (vectorSum V).1 (V e).1
    rw [show (vectorSum V).1-(V e).1=(∑ i,x i) by linarith only [hsum]] at ht
    linarith only [ht,hbalance]
  obtain ⟨σ,hP,hQ⟩ := regular_partition m x y hr u hu hab
  let π := ((Equiv.sumCongr σ (Equiv.refl Unit)).trans
    (Equiv.optionEquivSumPUnit (Fin (2*m))).symm).trans (finSuccEquiv' e).symm
  refine ⟨π,by simp [π],?_⟩
  simpa only [π,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.optionEquivSumPUnit_symm_inl,finSuccEquiv'_symm_some,x,y,Prod.mk.eta] using
    regular_group_projection m x y hr u hu σ hP hQ

end FrameDeletion



namespace FramePowerFive
private theorem cross_unit_bound {u v w z : ℝ} (hu : u^2+v^2=1)
    (hw : w^2+z^2=1) (hs : u*w ≤ 0) (hh : v^2+z^2 ≤ 1) :
    1+u*w+v*z ≤ v^2+z^2 := by
  have hid : (u*w)^2-(v*z)^2 = 1-v^2-z^2 := by
    calc
      _ = (u^2)*(w^2) - (v*z)^2 := by ring
      _ = _ := by rw [show u^2=1-v^2 by linarith, show w^2=1-z^2 by linarith]; ring
  have h₁ : v*z ≤ -(u*w) := by
    by_contra! bad
    have hpos : 0 < (v*z - (-(u*w))) * (v*z + (-(u*w))) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hpos,hid,hh]
  have h₂ : -(u*w)+v*z ≤ 1 := by
    nlinarith only [hu,hw,sq_nonneg (u+w),sq_nonneg (v-z)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),hid]


private theorem generic_partition (m : ℕ) (x y : Fin (2*m+1) → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (hμ : (∑ i,(y i)^2) < 1) :
    ∃ A : Finset (Fin (2*m+1)), A.card=m ∧ ∀ i ∈ A, ∀ j ∈ Aᶜ, x i*x j ≤ 0 := by
  classical
  let A := Finset.univ.filter fun i => 0 ≤ x i
  let σ (i : Fin (2*m+1)) : ℝ := if i ∈ A then 1 else -1
  have mem (i : Fin (2*m+1)) : i ∈ A ↔ 0 ≤ x i := by simp [A]
  have mem' (i : Fin (2*m+1)) : i ∈ Aᶜ ↔ x i < 0 := by simp [A]
  have hx (i : Fin (2*m+1)) : |x i| ≤ 1 := by
    exact abs_le_of_sq_le_sq (by nlinarith only [h i,sq_nonneg (y i)]) (by norm_num)
  have hm (i : Fin (2*m+1)) : |σ i - x i| ≤ (y i)^2 := by
    have hb := abs_le.mp (hx i)
    have he : |σ i - x i| = 1 - |x i| := by
      by_cases hp : i ∈ A
      · simp [σ,hp,abs_of_nonneg ((mem i).mp hp), abs_of_nonneg (sub_nonneg.mpr hb.2)]
      · have hn := (mem' i).mp (Finset.mem_compl.mpr hp)
        simp [σ,hp,abs_of_neg hn,abs_of_nonpos (show -1-x i ≤ 0 by linarith),add_comm]
    rw [he]
    nlinarith only [h i,sq_abs (x i),
      mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr (hx i))]
  have herr := (Finset.abs_sum_le_sum_abs (fun i => σ i - x i) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hm i)
  rw [Finset.sum_sub_distrib] at herr
  have hb : |∑ i, x i| ≤ s := abs_le_of_sq_le_sq
    (by nlinarith only [hs2,sq_nonneg (∑ i,y i)]) hs
  have ha : |∑ i, σ i| < 2 := by
    have ht := abs_add_le ((∑ i,σ i)-(∑ i,x i)) (∑ i,x i)
    rw [sub_add_cancel] at ht
    linarith only [ht,herr,hμ,hb,hs1]
  have e : (∑ i,σ i) = (A.card:ℝ) - Aᶜ.card := by
    rw [← Finset.sum_add_sum_compl A σ]
    have ep (i : Fin (2*m+1)) (hi : i ∈ A) : σ i=1 := if_pos hi
    have en (i : Fin (2*m+1)) (hi : i ∈ Aᶜ) : σ i= -1 := if_neg (Finset.mem_compl.mp hi)
    simp [Finset.sum_congr rfl ep,Finset.sum_congr rfl en]
    <;> ring
  rw [e, abs_lt] at ha
  have hp : A.card < Aᶜ.card + 2 := by
    exact_mod_cast (show (A.card:ℝ) < Aᶜ.card+2 by linarith only [ha.2])
  have hn : Aᶜ.card < A.card + 2 := by
    exact_mod_cast (show (Aᶜ.card:ℝ) < A.card+2 by linarith only [ha.1])
  have hc : A.card + Aᶜ.card = 2*m+1 := by simp
  by_cases hh : A.card=m
  · exact ⟨A,hh,fun i hi j hj => mul_nonpos_of_nonneg_of_nonpos
      ((mem i).mp hi) ((mem' j).mp hj).le⟩
  · refine ⟨Aᶜ,by omega,?_⟩
    intro i hi j hj
    have hj' : j ∈ A := by simpa using hj
    exact mul_nonpos_of_nonpos_of_nonneg ((mem' i).mp hi).le ((mem j).mp hj')


private theorem generic_cross (m : ℕ) (x y : Fin (2*m+1) → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (A : Finset (Fin (2*m+1))) (hA : A.card=m) :
    (m:ℝ)*(1-s) ≤ (∑ i ∈ A, ∑ j ∈ Aᶜ, (1+gram x y i j)/2) +
      ∑ i ∈ Aᶜ, ∑ j ∈ A, (1+gram x y i j)/2 := by
  classical
  let ax := ∑ i ∈ A, x i
  let ay := ∑ i ∈ A, y i
  let X := ∑ i,x i
  let Y := ∑ i,y i
  have he (S U : Finset (Fin (2*m+1))) : (∑ i ∈ S, ∑ j ∈ U, gram x y i j) =
      (∑ i ∈ S, x i)*(∑ j ∈ U, x j) + (∑ i ∈ S,y i)*(∑ j ∈ U,y j) := by
    simp only [gram,Finset.sum_add_distrib, Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_comm
  have hnorm : ax^2+ay^2 ≤ (m:ℝ)^2 := by
    change (∑ i ∈ A,x i)^2+(∑ i ∈ A,y i)^2 ≤ (m:ℝ)^2
    rw [sq,sq,← he]
    have hh := Finset.sum_le_sum (s:=A) fun i _ =>
      Finset.sum_le_sum (s:=A) fun j _ => (abs_le.mp (gram_abs x y h i j)).2
    simpa [hA,pow_two] using hh
  have hdet : (X*ax+Y*ay)^2 + (X*ay-Y*ax)^2 = s^2*(ax^2+ay^2) := by
    change _ = _ * _
    rw [hs2]
    dsimp [X,Y]
    ring
  have hdot : -((m:ℝ)*s) ≤ X*ax+Y*ay := (abs_le_of_sq_le_sq'
      (by nlinarith only [hdet,sq_nonneg (X*ay-Y*ax),
                  mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hnorm)] :
        (X*ax+Y*ay)^2 ≤ ((m:ℝ)*s)^2) (mul_nonneg (Nat.cast_nonneg _) hs)).1
  have hx : (∑ i ∈ Aᶜ, x i) = X-ax := by
    have := Finset.sum_add_sum_compl A x
    dsimp [X,ax]; linarith
  have hy : (∑ i ∈ Aᶜ, y i) = Y-ay := by
    have := Finset.sum_add_sum_compl A y
    dsimp [Y,ay]; linarith
  have hc : Aᶜ.card=m+1 := by
    have hn : A.card + Aᶜ.card = 2*m+1 := by simp
    omega
  have e (U V : Finset (Fin (2*m+1))) :
      (∑ i ∈ U, ∑ j ∈ V, (1+gram x y i j)/2) =
      ((U.card:ℝ)*V.card + (∑ i ∈ U,x i)*(∑ j ∈ V,x j)
        + (∑ i ∈ U,y i)*(∑ j ∈ V,y j))/2 := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul,he]
    ring
  rw [e,e,hA,hc,hx,hy]
  push_cast
  nlinarith only [hnorm,hdot]


private theorem small_split {n : ℕ} (A : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f i j) =
      (∑ i ∈ A, ∑ j ∈ A, f i j) + (∑ i ∈ A, ∑ j ∈ Aᶜ, f i j) +
      (∑ i ∈ Aᶜ, ∑ j ∈ A, f i j) + (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j) := by
  classical
  have hh (i : Fin n) : (∑ j, f i j) = (∑ j ∈ A, f i j) + ∑ j ∈ Aᶜ, f i j :=
    (Finset.sum_add_sum_compl A (f i)).symm
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j, f i j)]
  simp only [hh, Finset.sum_add_distrib]
  ring


private theorem log_twentyfive : (317/100:ℝ) ≤ Real.log 25 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4)
  norm_num only [inv_div,one_div] at h
  have h5 : Real.log 5=2*Real.log 2+Real.log (5/4) := by
    calc
      _ = Real.log ((2:ℝ)^2*(5/4)) := by norm_num
      _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have h25 : Real.log 25=2*Real.log 5 := by
    rw [show (25:ℝ)=5^2 by norm_num,Real.log_pow]; norm_num
  linarith only [h25,h5,h,Real.log_two_gt_d9]

private theorem small_entropy_scalar {d h : ℝ} (hd : -1 ≤ d) (ht : (1+d)/2 ≤ 1/25)
    (hh : 0 ≤ h) (hh1 : h<1) :
    2*(317/100)*h*((1+d)/2) ≤ FrameDeletion.correction h d := by
  have hpos : 0 ≤ (1+d)/2 := by linarith only [hd]
  by_cases he : (1+d)/2=0
  · have hd' : d= -1 := by linarith only [he]
    subst d; norm_num [FrameDeletion.correction,Real.zero_rpow (by linarith : 1-h≠0)]
  have h₀ : 0<(1+d)/2 := lt_of_le_of_ne hpos (Ne.symm he)
  have hlog := Real.log_le_log h₀ ht
  rw [show Real.log (1/25:ℝ)= -Real.log 25 by rw [one_div,Real.log_inv]] at hlog
  have hH : (317/100)*(1+d) ≤ FrameDeletion.entropy d := by
    unfold FrameDeletion.entropy
    nlinarith only [mul_nonneg (show 0 ≤ 1+d by linarith only [hd])
      (show 0 ≤ -Real.log ((1+d)/2)-317/100 by linarith only [hlog,log_twentyfive])]
  have hc := FrameDeletion.correction_entropy hd hh1
  nlinarith only [hc,mul_le_mul_of_nonneg_left hH hh]

/-- Every strict competitor in the uniform exponent range has vertical
principal-coordinate mass strictly greater than 2/25. -/
theorem lower_mass_of_violation (m : ℕ) (hm : 50 ≤ m) (x y : Fin (2*m+1) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (s h : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hs₂ : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (h₀ : 0 ≤ h) (h₁ : h<1) (hη : 7/10 ≤ (2*(m:ℝ)+1)*h)
    (hbad : (∑ i,∑ j,FrameDeletion.correction h (gram x y i j))<1-s^2) :
    2/25<∑ i,(y i)^2 := by
  classical
  by_contra! hμ
  let T (i j : Fin (2*m+1)) := (1+gram x y i j)/2
  let G (i j : Fin (2*m+1)) := FrameDeletion.correction h (gram x y i j)
  let L : ℝ := 2*(317/100)*h
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcoef : 1+s ≤ L*(m:ℝ) := by
    have hm' : (50:ℝ) ≤ m := by exact_mod_cast hm
    by_contra! hh
    have hmH : 634*(m:ℝ)*h<200 := by dsimp [L] at hh; nlinarith only [hh,hs1]
    have hp : h ≤ 2/317 := by
      nlinarith only [hmH,mul_nonneg (sub_nonneg.mpr hm') h₀]
    nlinarith only [hη,hmH,hp]
  have small : (∑ i,(y i)^2)<1 := by linarith only [hμ]
  obtain ⟨A,hA,hopp⟩ := generic_partition m x y unit s hs hs1 hs₂ small
  have gg (i j : Fin (2*m+1)) : 0 ≤ G i j := by
    have hd := abs_le.mp (gram_abs x y unit i j)
    have hT : 0 ≤ T i j := by dsimp [T]; linarith only [hd.1]
    have hT1 : T i j ≤ 1 := by dsimp [T]; linarith only [hd.2]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.self_le_rpow_of_le_one hT hT1
      (by linarith : 1-h ≤ 1)))
  have cross (i j : Fin (2*m+1)) (hij : i≠j) (ho : x i*x j ≤ 0) : L*T i j ≤ G i j := by
    have hy : (y i)^2+(y j)^2 ≤ ∑ t,(y t)^2 := by
      calc
        _ = ∑ t∈({i,j}:Finset (Fin (2*m+1))),(y t)^2 := by simp [hij]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => sq_nonneg _)
    have bh := cross_unit_bound (unit i) (unit j) ho (hy.trans small.le)
    exact small_entropy_scalar (abs_le.mp (gram_abs x y unit i j)).1
      (by dsimp [gram]; linarith only [bh,hy,hμ]) h₀ h₁
  have sumCross (U V : Finset (Fin (2*m+1))) (hd : ∀ i∈U,∀ j∈V,i≠j ∧ x i*x j ≤ 0) :
      L*(∑ i∈U,∑ j∈V,T i j) ≤ ∑ i∈U,∑ j∈V,G i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      cross i j (hd i hi j hj).1 (hd i hi j hj).2
  have dis (i : Fin (2*m+1)) (hi : i∈A) (j : Fin (2*m+1)) (hj : j∈Aᶜ) : i≠j :=
    fun e => Finset.mem_compl.mp hj (e ▸ hi)
  have hab := sumCross A Aᶜ (fun i hi j hj => ⟨dis i hi j hj,hopp i hi j hj⟩)
  have hba := sumCross Aᶜ A (fun i hi j hj =>
    ⟨(dis j hj i hi).symm,by rw [mul_comm]; exact hopp j hj i hi⟩)
  have hmass := mul_le_mul_of_nonneg_left (generic_cross m x y unit s hs hs₂ A hA) hL
  change L*((m:ℝ)*(1-s)) ≤ L*((∑ i∈A,∑ j∈Aᶜ,T i j)+(∑ i∈Aᶜ,∑ j∈A,T i j)) at hmass
  have self (S : Finset (Fin (2*m+1))) : 0 ≤ ∑ i∈S,∑ j∈S,G i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gg i j
  change (∑ i,∑ j,G i j)<1-s^2 at hbad
  rw [small_split A G] at hbad
  nlinarith only [hbad,hmass,hab,hba,self A,self Aᶜ,mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hs1)]

end FramePowerFive

namespace FramePowerFive

/-- Convert four lower bounds on moments per vector into precisely the
normalized energy comparison used by the rational certificate. -/
theorem correction_from_moments {n : ℕ} (a b : Fin n → ℝ)
    (unit : ∀ i,(a i)^2+(b i)^2=1) (h s2 b0 b1 b2 b3 : ℝ)
    (hn : 101 ≤ (n:ℝ)) (h₀ : 0 ≤ h) (h₁ : h<1) (hη : 7/10 ≤ (n:ℝ)*h)
    (hs : 0 ≤ s2) (hS : (∑ i,∑ j,gram a b i j)=s2)
    (hb0 : (n:ℝ)*b0 ≤ evenMoment a b 0) (hb1 : (n:ℝ)*b1 ≤ evenMoment a b 1)
    (hb2 : (n:ℝ)*b2 ≤ evenMoment a b 2) (hb3 : (n:ℝ)*b3 ≤ evenMoment a b 3) :
    (7/10)*((693/1000)*b0+(193/1000)*b1+(109/1000)*b2+(76/1000)*b3-
      (182/1000)*s2/n) ≤ ∑ i,∑ j,FrameDeletion.correction h (gram a b i j) := by
  let C := ∑ i,∑ j,FrameDeletion.correction h (gram a b i j)
  let E := ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
  let Q : ℝ := (693/1000)*b0+(193/1000)*b1+(109/1000)*b2+(76/1000)*b3-
      (182/1000)*s2/n
  have hl := uniform_entropy_lower a b unit
  rw [hS] at hl
  have hQ : (n:ℝ)*Q ≤ E := by
    change (n:ℝ)*Q ≤ ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
    dsimp [Q]
    have pen : (n:ℝ)*((182/1000)*s2/n)=((182/1000)*s2) := by
      field_simp [show (n:ℝ)≠0 by linarith only [hn]]
    nlinarith only [hl,hb0,hb1,hb2,hb3,pen]
  have hE : h*E ≤ C := by
    simp only [C,E,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      FrameDeletion.correction_entropy (abs_le.mp (gram_abs a b unit i j)).1 h₁
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    let t := (1+gram a b i j)/2
    have hd := abs_le.mp (gram_abs a b unit i j)
    have ht : 0 ≤ t := by dsimp [t]; linarith only [hd.1]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hd.2]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.self_le_rpow_of_le_one ht ht1
      (by linarith : 1-h ≤ 1)))
  change (7/10)*Q ≤ C
  by_cases h : 0 ≤ Q
  · nlinarith only [mul_nonneg h (sub_nonneg.mpr hη),mul_le_mul_of_nonneg_left hQ h₀,hE]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge h)).trans hC

end FramePowerFive


namespace FrameDeletion
private theorem coordinate_rounding (k : ℕ) (d : Fin (2*k+1) → ℝ) (hd : ∀ i, (d i)^2 ≤ 1) :
    (1 - |∑ i, d i| ≤ ∑ i, (1 - |d i|)) ∧ (1 - (∑ i, d i)^2 ≤ ∑ i, (1 - (d i)^2)) := by
  classical
  let r (i : Fin (2*k+1)) := 1 - |d i|
  let sign (i : Fin (2*k+1)) : ℤ := if 0 ≤ d i then 1 else -1
  let σ (i : Fin (2*k+1)) : ℝ := sign i
  have ha (i : Fin (2*k+1)) : |d i| ≤ 1 := by
    nlinarith only [hd i, sq_abs (d i), abs_nonneg (d i)]
  have hr (i : Fin (2*k+1)) : 0 ≤ r i := sub_nonneg.mpr (ha i)
  have he (i : Fin (2*k+1)) : |σ i - d i| = r i := by
    by_cases h : 0 ≤ d i
    · have h' := (abs_le.mp (ha i)).2
      simp [σ, sign, r, h, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr h')]
    · have h' := (abs_le.mp (ha i)).1
      simp [σ, sign, r, h, abs_of_neg (lt_of_not_ge h),
        abs_of_nonpos (show -1 - d i ≤ 0 by linarith), add_comm]
  have hs : 1 ≤ |∑ i, σ i| := by
    let bit (i : Fin (2*k+1)) : ℤ := if 0 ≤ d i then 1 else 0
    have hid (i : Fin (2*k+1)) : sign i = 2 * bit i - 1 := by
      by_cases h : 0 ≤ d i <;> simp [bit, sign, h]
    have hcnt : (∑ i, sign i) = 2 * (∑ i, bit i) - ((2*k+1:ℕ):ℤ) := by
      simp [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hh : (1:ℤ) ≤ |∑ i, sign i| := by
      rw [hcnt]
      push_cast
      by_cases h : 0 ≤ 2 * (∑ i, bit i) - (2*(k:ℤ)+1)
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (lt_of_not_ge h)]; omega
    change (1:ℝ) ≤ |∑ i, (sign i : ℝ)|
    exact_mod_cast hh
  have herr := Finset.abs_sum_le_sum_abs (fun i => σ i - d i) Finset.univ
  simp only [Finset.sum_sub_distrib, he] at herr
  have htri : |∑ i, σ i| ≤ |(∑ i, σ i) - ∑ i, d i| + |∑ i, d i| := by
    calc
      _ = |((∑ i, σ i) - ∑ i, d i) + ∑ i, d i| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have hD : 1 - |∑ i, d i| ≤ ∑ i, r i := by linarith
  refine ⟨hD, ?_⟩
  have hterm (i : Fin (2*k+1)) : 1 - (d i)^2 = 2*r i - (r i)^2 := by
    unfold r
    nlinarith only [sq_abs (d i)]
  have hsum : (∑ i, (1 - (d i)^2)) = 2*(∑ i, r i) - ∑ i, (r i)^2 := by
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hbig : 1 ≤ ∑ i, r i
  · have leterm (i : Fin (2*k+1)) : r i ≤ 1 - (d i)^2 := by
      unfold r
      nlinarith only [sq_abs (d i), mul_nonneg (abs_nonneg (d i)) (sub_nonneg.mpr (ha i))]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => leterm i
    nlinarith only [hh, hbig, sq_nonneg (∑ i, d i)]
  · have hsq : (∑ i, (r i)^2) ≤ (∑ i, r i)^2 := by
      have hte (i : Fin (2*k+1)) : (r i)^2 ≤ r i*(∑ j, r j) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hr j)
          (Finset.mem_univ i)) (hr i)
      simpa only [← Finset.sum_mul, pow_two] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hte i)
    have hsq2 := mul_self_le_mul_self (show 0 ≤ 1 - ∑ i, r i by linarith)
      (show 1 - ∑ i, r i ≤ |∑ i, d i| by linarith)
    rw [hsum]
    nlinarith only [hsq2, hsq, sq_abs (∑ i, d i)]


end FrameDeletion

namespace FrameDeletion

/-- Choose one exceptional point and realize every geometric constraint of the
rational certificate. The only external size estimates here are the two
numerical bounds on the smaller principal eigenvalue. -/
theorem principal_geometry (k : ℕ) (V : Fin (2*k+1) → ℝ × ℝ)
    (unit : ∀ i,dot (V i) (V i)=1) (s μ : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hs2 : s^2=dot (vectorSum V) (vectorSum V))
    (hμ : (∑ i,((V i).2)^2)=μ) (hlo : 2/25 ≤ μ) (hhi : μ ≤ 17/10) :
    ∃ (e : Fin (2*k+1)) (z r : ℝ),FrameUniformCertificate.Geometry s z r μ ∧
      z=|(vectorSum V).1| ∧ |(V e).1|=1-r ∧ ((V e).2)^2=r*(2-r) ∧
      ∀ i,((V i).2)^2 ≤ r*(2-r) := by
  classical
  let x (i : Fin (2*k+1)) := (V i).1
  let y (i : Fin (2*k+1)) := (V i).2
  let z := |∑ i,x i|
  let d (i : Fin (2*k+1)) := 1-|x i|
  have h (i : Fin (2*k+1)) : (x i)^2+(y i)^2=1 := by
    simpa only [x,y,dot,pow_two] using unit i
  have hx (i : Fin (2*k+1)) : |x i| ≤ 1 := abs_le_of_sq_le_sq
    (by nlinarith only [h i,sq_nonneg (y i)]) (by norm_num)
  have hd (i : Fin (2*k+1)) : 0 ≤ d i := sub_nonneg.mpr (hx i)
  have hd' (i : Fin (2*k+1)) : d i ≤ 1 := by dsimp [d]; linarith only [abs_nonneg (x i)]
  obtain ⟨e,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2*k+1))) d
    Finset.univ_nonempty
  let r := d e
  have hmax' (i : Fin (2*k+1)) : d i ≤ r := hmax i (Finset.mem_univ _)
  have hy2 (i : Fin (2*k+1)) : (y i)^2=d i*(2-d i) := by
    dsimp [d]; nlinarith only [h i,sq_abs (x i)]
  have hr' : |x e|=1-r := by dsimp [r,d]; ring
  have hSq : s^2=(∑ i,x i)^2+(∑ i,y i)^2 := by
    simpa only [dot,vectorSum,x,y,pow_two] using hs2
  have hzr : z ≤ s := abs_le_of_sq_le_sq
    (by nlinarith only [hSq,sq_nonneg (∑ i,y i)]) hs
  have hround := coordinate_rounding k x (fun i => by nlinarith only [h i,sq_nonneg (y i)])
  have htrace : (∑ i,(1-(x i)^2))=μ := by
    rw [← hμ]; exact Finset.sum_congr rfl fun i _ => by linarith only [h i]
  have hdelta : 1-s^2 ≤ μ := by
    linarith only [hround.2,htrace,hSq,sq_nonneg (∑ i,y i)]
  have hprod : (2-r)*(1-z) ≤ μ := by
    calc
      _ ≤ (2-r)*(∑ i,d i) := mul_le_mul_of_nonneg_left hround.1 (by linarith only [hd' e])
      _ = ∑ i,(2-r)*d i := Finset.mul_sum ..
      _ ≤ ∑ i,(y i)^2 := Finset.sum_le_sum fun i _ => by
        rw [hy2]; nlinarith only [mul_nonneg (hd i) (sub_nonneg.mpr (hmax' i))]
      _ = _ := hμ
  have hp := FrameUniformCertificate.rest_parity x hx e (by exact ⟨k,by omega⟩) (hzr.trans hs1)
  have hrest := Finset.sum_erase_add (Finset.univ : Finset (Fin (2*k+1)))
    (fun i => 1-(x i)^2) (Finset.mem_univ e)
  have hxye : 1-(x e)^2=r*(2-r) := by rw [← hy2 e]; linarith only [h e]
  rw [htrace,hxye] at hrest
  change abs (z-abs (x e))*(2-abs (z-abs (x e))) ≤ _ at hp
  rw [hr',show z-(1-r)=z+r-1 by ring] at hp
  have hpar : r * (2-r) + abs (z+r-1) * (2-abs (z+r-1)) ≤ μ := by
    linarith only [hp,hrest]
  refine ⟨e,z,r,⟨hs,hs1,abs_nonneg _,hzr,hd e,hd' e,hlo,hhi,hdelta,hprod,hpar⟩,
    rfl,hr',hy2 e,?_⟩
  intro i
  rw [show ((V i).2)^2=(y i)^2 by rfl,hy2 i]
  exact FrameUniformCertificate.quadratic_mono (hmax' i) (hd' e)

end FrameDeletion


namespace FrameDeletion

open OMA.S_arxiv_2212_04444

private theorem sum_without {n : ℕ} (f : Fin (n+1) → ℝ) (e : Fin (n+1)) :
    (∑ i : Fin n,f (e.succAbove i))=(∑ i,f i)-f e := by
  have h : (∑ i,f i)=f e+∑ i : Fin n,f (e.succAbove i) := by
    calc
      _ = ∑ z : Option (Fin n),f ((finSuccEquiv' e).symm z) :=
        ((finSuccEquiv' e).symm.sum_comp f).symm
      _ = _ := by simp [Fintype.sum_option] <;> ring
  linarith only [h]

/-- Diagonalization of the covariance gives the exact squared Gram mass in
any chosen row, including its diagonal entry. -/
theorem pca_row_square {n : ℕ} (V : Fin n → ℝ × ℝ)
    (unit : ∀ i,dot (V i) (V i)=1) (μ : ℝ)
    (hm : (∑ i,((V i).2)^2)=μ) (hxy : (∑ i,(V i).1*(V i).2)=0) (e : Fin n) :
    (∑ i, (dot (V e) (V i))^2) = (n:ℝ)-μ-((n:ℝ)-2*μ)*((V e).2)^2 := by
  have hu (i : Fin n) : ((V i).1)^2+((V i).2)^2=1 := by
    simpa only [dot,pow_two] using unit i
  have hx : (∑ i,((V i).1)^2)=(n:ℝ)-μ := by
    have h : (∑ i,(((V i).1)^2+((V i).2)^2))=n := by simp [hu]
    rw [Finset.sum_add_distrib,hm] at h
    linarith
  have term (i : Fin n) : (dot (V e) (V i))^2=
      ((V e).1)^2*((V i).1)^2+(2*(V e).1*(V e).2)*((V i).1*(V i).2)+
      ((V e).2)^2*((V i).2)^2 := by unfold dot; ring
  simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,hx,hm,hxy,mul_zero,add_zero]
  linear_combination ((n:ℝ)-μ)*(hu e)

private theorem projection_bound (S e : ℝ × ℝ) {s z r t : ℝ} (hs : 0 ≤ s)
    (hs₂ : s^2=dot S S) (he : dot e e=1)
    (hz : z=|S.1|) (hr : |e.1|=1-r) (ht : e.2^2=t) :
    dot S e ≤ min s ((1-r)*z+Real.sqrt t*Real.sqrt (s^2-z^2)) := by
  have hdet : (dot S e)^2+(S.1*e.2-S.2*e.1)^2=dot S S*dot e e := by
    unfold dot; ring
  rw [← hs₂,he,mul_one] at hdet
  have hs' : dot S e ≤ s := (abs_le_of_sq_le_sq'
    (by nlinarith only [hdet,sq_nonneg (S.1*e.2-S.2*e.1)] : (dot S e)^2 ≤ s^2) hs).2
  apply le_min hs'
  have hy : s^2-z^2=S.2^2 := by
    rw [hz,sq_abs,hs₂]; unfold dot; ring
  rw [hy,← ht,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,← hr,hz]
  unfold dot
  have h1 := le_abs_self (S.1*e.1)
  have h2 := le_abs_self (S.2*e.2)
  rw [abs_mul] at h1 h2
  nlinarith only [h1,h2]

/-- The deletion half of the uniform certificate: its strict loss comparison,
the principal-axis data, and its balance test produce an actual smaller frame. -/
theorem transport_of_uniform_removal (k : ℕ) (hk : 49 ≤ k) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X<framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j))
    (e : Fin (2*(k+1)+1)) (s z r t μ u : ℝ)
    (hs : 0 ≤ s) (hs₂ : s^2=dot (vectorSum V) (vectorSum V))
    (hz : z=|(vectorSum V).1|) (hr : |(V e).1|=1-r) (ht : ((V e).2)^2=t)
    (hm : (∑ i,((V i).2)^2)=μ) (hxy : (∑ i,(V i).1*(V i).2)=0) (hu : u=μ-t)
    (hη : 7/10 ≤ (2*(k:ℝ)+3)*(1-p/2)) (hbal : z+1-r+u<2) :
    let ρ := min s ((1-r)*z+Real.sqrt t*Real.sqrt (s^2-z^2))
    ρ-s^2+max 0 (1+s^2-2*ρ)/100+u/(1+Real.sqrt (1-u))+1/10 ≤
      (7/10)*((693/1000)*(1-1/101)-(1-t+μ/101)) →
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y + (99/1000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  intro ρ hbox
  let m := k+1
  let D := u/(1+Real.sqrt (1-u))
  let n : ℝ := 2*(m:ℝ)+1
  have hN : 101 ≤ n := by
    dsimp [n,m]; push_cast
    linarith only [show (49:ℝ) ≤ k by exact_mod_cast hk]
  have hη' : 7/10 ≤ n*(1-p/2) := by
    dsimp [n,m]; push_cast; linarith only [hη]
  have hV (i : Fin (2*m+1)) : dot (V i) (V i)=1 := (gram i i).trans (doubled_unit hX i)
  have hreg : (∑ i : Fin (2*m),((V (e.succAbove i)).2)^2)=u := by
    rw [sum_without (fun i => ((V i).2)^2),hm,ht,hu]
  obtain ⟨π,he,hproj⟩ := exceptional_partition m V hV e u hreg (by
    rw [← hz,hr]; linarith only [hbal])
  have hrho : dot (vectorSum V) (V e) ≤ ρ := projection_bound _ _ hs hs₂ (hV e) hz hr ht
  have hstrict := (strict_competitor_gram (k+1) hp hp2 X hX hbad V gram).2.2
  have hrho₁ : ρ ≤ 1 := (min_le_left _ _).trans (by nlinarith only [hs₂,hstrict])
  have hμ : 0 ≤ μ := by rw [← hm]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht1 : t ≤ 1 := by
    have h := hV e
    unfold dot at h
    nlinarith only [ht,h,sq_nonneg (V e).1]
  let H := (∑ i : Fin m,(dot (V e) (V (π (.inl (.inl i)))))^2)+
    (∑ j : Fin m,(dot (V e) (V (π (.inl (.inr j)))))^2)
  have hH : H ≤ n*(1-t+μ/101) := by
    have hrow := pca_row_square V hV μ hm hxy e
    rw [← π.sum_comp (fun i => (dot (V e) (V i))^2)] at hrow
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,he,hV,one_pow] at hrow
    have hcast : ((2*m+1:ℕ):ℝ)=n := by simp [n]
    rw [hcast,ht] at hrow
    change H+1=_ at hrow
    nlinarith only [hrow,mul_nonneg hμ (sub_nonneg.mpr ht1),
      mul_nonneg hμ (sub_nonneg.mpr hN)]
  apply transport_entropy_groups k hp hp2 X hX hbad V gram π D ρ
  · simpa only [he] using hrho
  · simpa only [m,Nat.cast_succ,D] using hproj
  · have hmargin := uniform_margin (m:=(m:ℝ)) (h:=1-p/2) (s2:=s^2) (ρ:=ρ) (D:=D)
        (t:=t) (μ:=μ) (H:=H) (by exact_mod_cast (show 50 ≤ m by dsimp [m]; omega))
        (by linarith) hη' hrho₁ hH (by dsimp [D]; linarith only [hbox])
    simpa only [he,Nat.cast_succ,m,hs₂,H] using hmargin

end FrameDeletion


namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

/-- The quadratic entropy term controls the size of the smaller principal eigenvalue. -/
theorem correction_quadratic {d h : ℝ} (hd : -1 ≤ d) (hh : 0 ≤ h) (hh1 : h<1) :
    h/2*(1-d^2) ≤ correction h d := by
  have hr := correction_entropy hd hh1
  rcases hd.eq_or_lt with he|hl
  · rw [← he] at hr ⊢
    norm_num [entropy] at hr ⊢
    exact hr
  · have ht : 0<(1+d)/2 := by linarith only [hl]
    have hlog := Real.log_le_sub_one_of_pos ht
    have hG : (1-d^2)/2 ≤ entropy d := by
      unfold entropy
      nlinarith only [mul_nonneg (show 0 ≤ 1+d by linarith only [hl]) (sub_nonneg.mpr hlog)]
    nlinarith only [mul_le_mul_of_nonneg_left hG hh,hr]

/-- Given the entropy estimate on principal coordinates and the checked finite
tree, transport each strict competitor through the actual deletion branch. -/
theorem transport_of_uniform_certificate (k : ℕ) (hk : 49 ≤ k) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X<framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j)) (μ : ℝ)
    (hm : (∑ i,((V i).2)^2)=μ) (hxy : (∑ i,(V i).1*(V i).2)=0)
    (hμhi : μ ≤ 17/10)
    (hη : 7/10 ≤ (2*(k:ℝ)+3)*(1-p/2))
    {certificate : Certificate} (hcheck : check rootBox certificate=true)
    (energy : ∀ (e : Fin (2*(k+1)+1)) (s r : ℝ),0 ≤ s →
      s^2=dot (vectorSum V) (vectorSum V) → |(V e).1|=1-r →
      ((V e).2)^2=r*(2-r) → (∀ i,((V i).2)^2 ≤ r*(2-r)) →
      realLowerEnergy s r r μ μ ≤
        ∑ i,∑ j,correction (1-p/2) (dot (V i) (V j))) :
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y + (99/1000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  let m := k+1
  let S := vectorSum V
  let s := Real.sqrt (dot S S)
  let h := 1-p/2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=dot S S := Real.sq_sqrt (by
    change 0 ≤ S.1*S.1+S.2*S.2
    nlinarith only [sq_nonneg S.1,sq_nonneg S.2])
  have hstrict := strict_competitor_gram (k+1) hp hp2 X hX hbad V gram
  have hS : dot S S<1 := hstrict.2.2
  have hs1 : s ≤ 1 := by nlinarith only [hS,hs2]
  have hV (i : Fin (2*m+1)) : dot (V i) (V i)=1 := (gram i i).trans (doubled_unit hX i)
  have hunit (i : Fin (2*m+1)) : ((V i).1)^2+((V i).2)^2=1 := by
    simpa only [dot,pow_two] using hV i
  have hs' : s^2=(∑ i,(V i).1)^2+(∑ i,(V i).2)^2 := by
    simpa only [S,dot,vectorSum,pow_two] using hs2
  have hη' : 7/10 ≤ (2*(m:ℝ)+1)*h := by
    dsimp [m,h]; push_cast; linarith only [hη]
  have hlo := FramePowerFive.lower_mass_of_violation m (by dsimp [m]; omega)
    (fun i => (V i).1) (fun i => (V i).2) hunit s h hs hs1 hs'
    (by dsimp [h]; linarith) (by dsimp [h]; linarith) hη' (by
      change (∑ i,∑ j,correction (1-p/2) (dot (V i) (V j)))<1-s^2
      rw [hs2]; exact hstrict.2.1)
  rw [hm] at hlo
  obtain ⟨e,z,r,hgeom,hz,hr,ht,hmax⟩ :=
    principal_geometry (k+1) V hV s μ hs hs1 hs2 hm hlo.le hμhi
  rcases verified_geometry hgeom hcheck with hpass|hremove
  · have he := (hpass.trans (energy e s r hs hs2 hr ht hmax)).trans_lt hstrict.2.1
    rw [hs2] at he
    exact (lt_irrefl _ he).elim
  · obtain ⟨_,_,hbal,hbox⟩ := hremove
    apply transport_of_uniform_removal k hk hp hp2 X hX hbad V gram e s z r (r*(2-r))
      (μ) (μ-r*(2-r)) hs hs2 hz hr ht hm hxy rfl hη hbal
    exact hbox

end FrameDeletion

end


section

open scoped BigOperators

namespace FramePowerFive

/-- A unit rotation simultaneously diagonalizes a planar symmetric matrix and
places the greater diagonal coefficient on the first axis. -/
private theorem principal_pair (A B : ℝ) :
    ∃ c t : ℝ, c^2+t^2=1 ∧ (c^2-t^2)*B-2*c*t*A=0 ∧
      0 ≤ (c^2-t^2)*A+2*c*t*B := by
  by_cases hb : B=0
  · subst B
    by_cases ha : 0 ≤ A
    · exact ⟨1,0,by norm_num,by ring,by simpa using ha⟩
    · exact ⟨0,1,by norm_num,by ring,by simpa using (le_of_not_ge ha)⟩
  let R := Real.sqrt (A^2+B^2)
  let u := R+A
  let W := Real.sqrt (u^2+B^2)
  have hr : R^2=A^2+B^2 := Real.sq_sqrt (by positivity)
  have hb2 : 0 < B^2 := sq_pos_of_ne_zero hb
  have hu : 0 ≤ u := by
    have hr' : -A ≤ R := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg B])
    dsimp [u]; linarith only [hr']
  have hw : 0 < W := Real.sqrt_pos.2 (by linarith only [sq_nonneg u,hb2])
  have hw2 : W^2=u^2+B^2 := Real.sq_sqrt (by positivity)
  have hsub : u^2-B^2=2*A*u := by dsimp [u]; nlinarith only [hr]
  refine ⟨u/W,B/W,?_,?_,?_⟩
  · field_simp [hw.ne']; nlinarith only [hw2]
  · have hh : (u^2-B^2)*B-2*u*B*A=0 := by rw [hsub]; ring
    field_simp [hw.ne']; nlinarith only [hh]
  · have hh : 0 ≤ (u^2-B^2)*A+2*u*B*B := by
      rw [hsub]
      nlinarith only [mul_nonneg hu (add_nonneg (sq_nonneg A) (sq_nonneg B))]
    calc
      0 ≤ ((u^2-B^2)*A+2*u*B*B)/W^2 := div_nonneg hh (sq_nonneg _)
      _ = _ := by field_simp [hw.ne']

theorem exists_principal_coordinates {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i, (a i)^2+(b i)^2=1) :
    ∃ x y : Fin n → ℝ, (∀ i, (x i)^2+(y i)^2=1) ∧
      (∀ i j, gram x y i j=gram a b i j) ∧
      (∑ i, x i*y i)=0 ∧ (∑ i, (y i)^2) ≤ ∑ i, (x i)^2 := by
  let A := (∑ i, (a i)^2) - ∑ i, (b i)^2
  let B := 2*∑ i, a i*b i
  obtain ⟨c,t,hct,hcross,hdiag⟩ := principal_pair A B
  let x (i : Fin n) := c*a i+t*b i
  let y (i : Fin n) := c*b i-t*a i
  have hg (i j : Fin n) : gram x y i j=gram a b i j := by
    calc
      _ = (c^2+t^2)*gram a b i j := by dsimp [gram,x,y]; ring
      _ = _ := by rw [hct,one_mul]
  refine ⟨x,y,?_,hg,?_,?_⟩
  · intro i
    simpa only [gram, ← sq] using (hg i i).trans (by simpa only [gram, ← sq] using h i)
  · have refl (i : Fin n) : 2*(x i*y i) =
        (2*(c^2-t^2))*(a i*b i) - (2*c*t)*((a i)^2-(b i)^2) := by
      dsimp [x,y]; ring
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => refl i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
    dsimp [A,B] at hcross
    nlinarith only [he,hcross]
  · have refl (i : Fin n) : (x i)^2-(y i)^2 =
        (c^2-t^2)*((a i)^2-(b i)^2) + (4*c*t)*(a i*b i) := by
      dsimp [x,y]; ring
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => refl i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at he
    dsimp [A,B] at hdiag
    nlinarith only [he,hdiag]

end FramePowerFive

namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

/-- In the official large-size transport statement, only the validity of the
explicit finite rational certificate remains as an assumption. -/
theorem gain_of_checked (certificate : Certificate) (checked : check rootBox certificate=true) :
    ∀ k : ℕ, 49 ≤ k → ∀ p : ℝ, 0 < p → p ≤ 2 - (7/5) / (2 * (k : ℝ) + 3) →
    (∃ X : Configuration (2 * (k + 1) + 1), UnitConfiguration X ∧
      framePotential p X < framePotential p (repeatedAxes (k + 1))) →
    ∃ Y : Configuration (2*k+1), UnitConfiguration Y ∧
      framePotential p Y + (99/1000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  intro k hk p hp hceiling hbad
  obtain ⟨X,hX,hbad⟩ := hbad
  let m := k+1
  let n := 2*m+1
  let N := (n:ℝ)
  let h := 1-p/2
  have hN : 101 ≤ N := by
    change (101:ℝ) ≤ ((2*(k+1)+1:ℕ):ℝ)
    exact_mod_cast (show 101 ≤ 2*(k+1)+1 by omega)
  have hN₀ : 0<N := by linarith
  have hNc : N=2*(k:ℝ)+3 := by dsimp [N,n,m]; push_cast; ring
  have hsel : (7/5)/N≤2-p := by rw [hNc]; linarith only [hceiling]
  have hmult := (div_le_iff₀ hN₀).mp hsel
  have hη : (7/10:ℝ) ≤ N*h := by dsimp [h]; nlinarith only [hmult]
  have hp2 : p ≤ 2 := by
    have x : 0<(7/5:ℝ)/N := by positivity
    linarith only [x,hsel]
  have hh₀ : 0 ≤ h := by dsimp [h]; linarith
  have hh₁ : h<1 := by dsimp [h]; linarith
  let a (i : Fin n) := (doubled X i).1
  let b (i : Fin n) := (doubled X i).2
  have unit₀ (i : Fin n) : (a i)^2+(b i)^2=1 := by
    simpa only [a,b,dot,pow_two] using doubled_unit hX i
  obtain ⟨x,y,unit,hgram,hxy,hminor⟩ := FramePowerFive.exists_principal_coordinates a b unit₀
  let V (i : Fin n) := (x i,y i)
  let μ := ∑ i,(y i)^2
  let C := ∑ i,∑ j,correction h (dot (V i) (V j))
  have gram' (i j : Fin n) : dot (V i) (V j)=dot (doubled X i) (doubled X j) := hgram i j
  have hμ₀ : 0 ≤ μ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have htrace : (∑ i,(x i)^2)+μ=N := by
    have H := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => unit i
    simpa [μ,N,Finset.sum_add_distrib] using H
  have hμsmall : μ ≤ N/2 := by
    change μ ≤ ∑ i,(x i)^2 at hminor
    linarith only [hminor,htrace]
  have ht := strict_competitor_gram (k+1) hp hp2 X hX hbad V gram'
  have hC : C<1 := by
    have hpos : 0 ≤ dot (vectorSum V) (vectorSum V) := by
      unfold dot
      nlinarith only [sq_nonneg (vectorSum V).1,sq_nonneg (vectorSum V).2]
    have hlt : C<1-dot (vectorSum V) (vectorSum V) := ht.2.1
    linarith only [hpos,hlt]
  have hcor : h*μ*(N-μ) ≤ C := principal_defect_correction x y unit hxy hh₀ hh₁
  have hμMax : μ ≤ 17/10 := (small_mass_of_violation hN hμ₀ hμsmall hη hcor hC).le
  apply transport_of_uniform_certificate k hk hp hp2 X hX hbad V gram' μ rfl hxy hμMax
    (by simpa only [hNc,h] using hη) checked
  intro e s r hs hs₂ _ hr hmax
  let M (j : ℕ) := momentOn Finset.univ x y j/N
  have hmax' (i : Fin n) : (y i)^2 ≤ (y e)^2 := (hmax i).trans hr.symm.le
  have henergy := principal_normalized_energy x y hN unit hxy e hmax' hr.symm hμMax (s:=s)
  have hM (j : ℕ) : N*M j ≤ FramePowerFive.evenMoment x y j := by
    calc
      _ = momentOn Finset.univ x y j := by dsimp [M]; field_simp [hN₀.ne']
      _ ≤ FramePowerFive.evenMoment x y j := le_rfl
  have hsum : (∑ i,∑ j, FramePowerFive.gram x y i j)=s^2 :=
    (sum_norm_gram V).symm.trans hs₂.symm
  exact henergy.trans (FramePowerFive.correction_from_moments x y unit h (s^2)
    (M 0) (M 1) (M 2) (M 3) hN hh₀ hh₁ hη (sq_nonneg _) hsum
    (hM 0) (hM 1) (hM 2) (hM 3))

end FrameDeletion

end

namespace FrameTransition

open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

/-- Decreasing the exponent by d increases each summand by at most d,
provided that the smaller exponent is at least one. -/
private theorem summand_shift {a p d : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 1 ≤ p-d) (hd : 0 ≤ d) : a ^ (p-d) ≤ a ^ p + d := by
  rcases ha.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow (by linarith : p-d ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
    linarith
  have ha' : a ^ (p-d) ≤ a := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' ha ha1 (by norm_num : (0:ℝ) ≤ 1) hp
  have hlog : a * (-Real.log a) ≤ 1 := by
    have e := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at e
    have he := mul_le_mul_of_nonneg_left e ha
    rw [mul_sub,mul_inv_cancel₀ h.ne'] at he
    linarith
  have hprod : a ^ (p-d) * (-Real.log a) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha' (neg_nonneg.mpr (Real.log_nonpos ha ha1))).trans hlog
  have hgain := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log a*d))
    (Real.rpow_nonneg ha (p-d))
  have he : a ^ (p-d) * Real.exp (Real.log a*d) = a ^ p := by
    rw [Real.rpow_def_of_pos h,Real.rpow_def_of_pos h,← Real.exp_add]
    congr 1
    ring
  rw [he] at hgain
  nlinarith only [hgain,mul_le_mul_of_nonneg_right hprod hd]

private theorem potential_shift {N : ℕ} {Y : Configuration N} (hY : UnitConfiguration Y)
    {p d : ℝ} (hp : 1 ≤ p-d) (hd : 0 ≤ d) :
    framePotential (p-d) Y ≤ framePotential p Y + (N:ℝ)^2*d := by
  have hterm (i j : Fin N) : |FrameCore.dot Y i j| ^ (p-d) ≤ |FrameCore.dot Y i j| ^ p + d := by
    apply summand_shift (abs_nonneg _) _ hp hd
    exact abs_le.mpr (by constructor <;> nlinarith only [FrameCore.dot_sq_le_one hY i j])
  have ht : FrameCore.total (p-d) Y ≤ FrameCore.total p Y + (N:ℝ)^2*d := by
    calc
      _ ≤ ∑ i,∑ j,(|FrameCore.dot Y i j| ^ p + d) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = _ := by
        simp only [FrameCore.total,Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.rpow_eq_pow]
        ring
  rw [← FrameCore.potential_add_card (p-d) hY,← FrameCore.potential_add_card p hY] at ht
  linarith only [ht]

private theorem bound_by_violation (k : ℕ) {p : ℝ} (hp : 0 < p)
    (hbad : ∃ X : Configuration (2*k+1), UnitConfiguration X ∧
      framePotential p X < framePotential p (repeatedAxes k)) :
    transition k ≤ p := by
  obtain ⟨X,hX,hbad⟩ := hbad
  apply csSup_le
  · exact ⟨0,fun _ ha hb => (lt_asymm ha hb).elim⟩
  intro b hb
  by_contra! h
  exact (not_lt_of_ge (hb p hp h X hX)) hbad

private theorem quantitative_tail (certificate : Certificate)
    (verified : check rootBox certificate = true) : OMA.R_arxiv_2212_04444_R1_H1_R2.H3 := by
  intro k hk
  let n := 2*(k:ℝ)+3
  let d := (39/200:ℝ)/n^3
  let cap := 2 - (7/5)/n
  have hn : 100001 ≤ n := by
    have hk' : (49999:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [n]; linarith
  have hn0 : 0 < n := by linarith
  have hn3 : 1 ≤ n^3 := one_le_pow₀ (by linarith)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d < 1/4 := by dsimp [d]; rw [div_lt_iff₀ (by positivity : 0 < n^3)]; linarith
  have hc : 3/2 ≤ cap := by
    have h : (7/5)/n ≤ 1/2 := (div_le_iff₀ hn0).mpr (by linarith)
    dsimp [cap]; linarith
  have hL : 3/2 ≤ transition (k+1) := by
    have h := (transition_bounds (k+1) (by omega)).1
    have he : (((2*(k+1)+1:ℕ):ℝ))=n := by dsimp [n]; push_cast; ring
    rw [he] at h
    have h8 : 8/n ≤ 1/2 := (div_le_iff₀ hn0).mpr (by linarith)
    linarith
  have hcost : (((2*k+1:ℕ):ℝ))^2*d ≤ (99/1000)/((k:ℝ)+1) := by
    have hsize : ((2*k+1:ℕ):ℝ) ≤ n := by dsimp [n]; push_cast; linarith
    calc
      _ ≤ n^2*d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsize 2) hd.le
      _ = (39/200)/n := by dsimp [d]; field_simp [hn0.ne']
      _ ≤ _ := by
        rw [div_le_div_iff₀ hn0 (by positivity : 0 < (k:ℝ)+1)]
        dsimp [n]; linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have push (p : ℝ) (hp : 3/2 ≤ p) (hcap : p ≤ cap)
      (bad : ∃ X : Configuration (2*(k+1)+1), UnitConfiguration X ∧
        framePotential p X < framePotential p (repeatedAxes (k+1))) :
      transition k + d ≤ p := by
    obtain ⟨Y,hY,hbad⟩ := FrameDeletion.gain_of_checked certificate verified k (by omega)
      p (by linarith) hcap bad
    have hpd : 1 ≤ p-d := by linarith
    have hstrict : framePotential (p-d) Y < framePotential (p-d) (repeatedAxes k) := by
      rw [axis_power k (by linarith : 0 < p-d),← axis_power k (by linarith : 0 < p)]
      exact (potential_shift hY hpd hd.le).trans_lt ((add_le_add_right hcost _).trans_lt hbad)
    have h := bound_by_violation k (p:=p-d) (by linarith) ⟨Y,hY,hstrict⟩
    linarith
  have hcap := push cap hc le_rfl (explicit_competitor k hk)
  have hg : transition k + d ≤ transition (k+1) := by
    by_contra! h
    let p := (transition k + d + transition (k+1))/2
    have h₁ : transition (k+1)<p := by dsimp [p]; linarith
    have h₂ : p<transition k+d := by dsimp [p]; linarith
    have hp : 3/2 ≤ p := hL.trans h₁.le
    have hbad : ∃ X : Configuration (2*(k+1)+1), UnitConfiguration X ∧
        framePotential p X < framePotential p (repeatedAxes (k+1)) := by
      by_contra! hnobad
      have hgood : p ≤ transition (k+1) := by
        apply le_csSup
        · refine ⟨cap,?_⟩
          intro b hb
          by_contra! hh
          obtain ⟨Z,hZ,hz⟩ := explicit_competitor k hk
          exact (not_lt_of_ge (hb cap (by linarith) hh Z hZ)) hz
        intro q hq hqp X hX
        rw [axis_power _ hq, ← axis_power _ (by linarith : 0 < p)]
        apply (hnobad X hX).trans
        unfold framePotential
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) _ hq.le hqp.le
        rw [Fin.sum_univ_two]
        exact abs_le.mpr (by
          have ht := FrameCore.dot_sq_le_one hX i j
          unfold FrameCore.dot at ht
          constructor <;> nlinarith only [ht])
      exact (not_lt_of_ge hgood) h₁
    exact (not_lt_of_ge (push p hp (h₂.le.trans hcap) hbad)) h₂
  have hgap : (19/100:ℝ)/n^3 < d :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  change (19/100:ℝ)/n^3 < transition (k+1) - transition k
  linarith only [hgap,hg]

end FrameTransition

namespace FrameUniformCertificate

def subtree000 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree000_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree000 = true := by
  decide +kernel

def subtree001 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree001_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree001 = true := by
  decide +kernel

def subtree002 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree002_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree002 = true := by
  decide +kernel

def subtree003 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree003_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree003 = true := by
  decide +kernel

def subtree004 : Certificate :=
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (3072 / 8192)
  .empty
  (.splitM (5120 / 8192)
  .empty
  (.splitS (3584 / 8192)
  .empty
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (3584 / 8192)
  .empty
  (.splitM (5632 / 8192)
  .empty
  (.splitS (3840 / 8192)
  .empty
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .empty
  (.splitM (5888 / 8192)
  .empty
  (.splitS (3968 / 8192)
  .empty
  .energy)))))))))))))

set_option maxHeartbeats 2000000 in
theorem subtree004_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree004 = true := by
  decide +kernel

def subtree005 : Certificate :=
  (.splitS (3072 / 8192)
  .energy
  (.splitZ (3072 / 8192)
  .energy
  (.splitR (3072 / 8192)
  .energy
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .energy
  (.splitZ (3584 / 8192)
  .energy
  (.splitR (3584 / 8192)
  .energy
  (.splitM (6656 / 8192)
  (.splitS (3840 / 8192)
  .energy
  (.splitZ (3840 / 8192)
  .energy
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6400 / 8192)
  (.splitS (3968 / 8192)
  .energy
  .energy)
  .energy))))
  .energy))))
  .energy))))

set_option maxHeartbeats 2000000 in
theorem subtree005_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree005 = true := by
  decide +kernel

def subtree006 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree006_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩ subtree006 = true := by
  decide +kernel

def subtree007 : Certificate :=
  (.splitZ (2048 / 8192)
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  .empty
  (.splitS (1024 / 8192)
  .empty
  (.splitZ (1024 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .empty
  (.splitM (7168 / 8192)
  .empty
  (.splitS (1536 / 8192)
  .empty
  (.splitZ (1536 / 8192)
  .empty
  (.splitR (5632 / 8192)
  .energy
  .removal))))))))
  .removal)
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  .empty
  (.splitS (1024 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  (.splitR (5120 / 8192)
  .empty
  .removal)
  .empty)))
  .removal))

set_option maxHeartbeats 2000000 in
theorem subtree007_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree007 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree008 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  (.splitZ (1024 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .empty
  (.splitM (7168 / 8192)
  .empty
  (.splitS (2560 / 8192)
  (.splitZ (1536 / 8192)
  .empty
  (.splitR (5632 / 8192)
  .energy
  .removal))
  .energy))))
  .energy))
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  (.splitZ (1024 / 8192)
  (.splitR (7168 / 8192)
  .energy
  .energy)
  (.splitR (7168 / 8192)
  (.splitM (7168 / 8192)
  .empty
  (.splitS (2560 / 8192)
  .removal
  .energy))
  .energy))
  .energy)))

set_option maxHeartbeats 2000000 in
theorem subtree008_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree008 = true := by
  decide +kernel

def subtree009 : Certificate :=
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (5120 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (3584 / 8192)
  .empty
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (4608 / 8192)
  (.splitM (5632 / 8192)
  .empty
  (.splitS (3840 / 8192)
  .empty
  (.splitZ (3840 / 8192)
  .empty
  .removal)))
  .empty))))
  .empty)))

set_option maxHeartbeats 2000000 in
theorem subtree009_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree009 = true := by
  decide +kernel

def subtree010 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (2560 / 8192)
  .empty
  (.splitZ (2560 / 8192)
  .empty
  (.splitR (4608 / 8192)
  .empty
  (.splitM (6656 / 8192)
  .empty
  (.splitS (2816 / 8192)
  .empty
  (.splitZ (2816 / 8192)
  .empty
  .removal))))))
  (.splitS (2560 / 8192)
  .energy
  (.splitZ (2560 / 8192)
  .energy
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (2816 / 8192)
  .energy
  (.splitZ (2816 / 8192)
  .energy
  (.splitR (4864 / 8192)
  .energy
  .removal)))
  .energy)))))

set_option maxHeartbeats 2000000 in
theorem subtree010_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree010 = true := by
  decide +kernel

def subtree011 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (2560 / 8192)
  .empty
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  .empty
  .empty)
  .removal))
  (.splitS (2560 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (2304 / 8192)
  .empty
  .removal)
  (.splitS (2304 / 8192)
  .energy
  .energy))
  .removal)
  .removal)
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (2816 / 8192)
  (.splitZ (2304 / 8192)
  .empty
  .removal)
  .energy)
  .energy)
  (.splitM (7680 / 8192)
  .removal
  .energy))
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (2816 / 8192)
  .removal
  .removal)
  .energy)
  .removal))))

set_option maxHeartbeats 2000000 in
theorem subtree011_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree011 = true := by
  decide +kernel

def subtree012 : Certificate :=
  .removal

set_option maxHeartbeats 2000000 in
theorem subtree012_valid : check ⟨2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree012 = true := by
  decide +kernel

def subtree013 : Certificate :=
  (.splitR (5120 / 8192)
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  .empty
  (.splitR (4608 / 8192)
  .empty
  (.splitM (6656 / 8192)
  .empty
  (.splitS (3328 / 8192)
  (.splitZ (2816 / 8192)
  .empty
  (.splitR (4864 / 8192)
  .empty
  .removal))
  .energy))))
  .energy)
  .energy)
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  .empty
  .empty)
  (.splitR (5632 / 8192)
  (.splitM (6656 / 8192)
  .empty
  (.splitS (3328 / 8192)
  .removal
  .energy))
  .empty))
  .energy)
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  .energy
  .energy)
  (.splitR (5632 / 8192)
  .energy
  .energy))
  .energy)))

set_option maxHeartbeats 2000000 in
theorem subtree013_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree013 = true := by
  decide +kernel

def subtree014 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (3328 / 8192)
  .empty
  (.splitZ (3328 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .empty
  .removal)))
  (.splitS (3328 / 8192)
  .energy
  (.splitZ (3328 / 8192)
  .energy
  (.splitR (4352 / 8192)
  .energy
  (.splitM (6912 / 8192)
  (.splitS (3456 / 8192)
  .energy
  .energy)
  .energy)))))
  (.splitM (6656 / 8192)
  (.splitS (3328 / 8192)
  .empty
  (.splitZ (3328 / 8192)
  .empty
  .removal))
  (.splitS (3328 / 8192)
  .removal
  (.splitZ (3328 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  .removal))))
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree014_valid : check ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree014 = true := by
  decide +kernel

def subtree015 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (4608 / 8192)
  .energy
  .energy)
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (3840 / 8192)
  (.splitZ (3840 / 8192)
  (.splitR (4352 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (3712 / 8192)
  .empty
  .energy)
  (.splitS (3712 / 8192)
  .energy
  .energy))
  .removal)
  .energy)
  (.splitZ (3840 / 8192)
  (.splitR (4352 / 8192)
  .energy
  .energy)
  (.splitR (4352 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (3968 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree015_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree015 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree016 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree016_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree016 = true := by
  decide +kernel

def subtree017 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .removal
  .energy)
  (.splitS (3584 / 8192)
  (.splitZ (3584 / 8192)
  (.splitR (5632 / 8192)
  .energy
  .empty)
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree017_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree017 = true := by
  decide +kernel

def subtree018 : Certificate :=
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  (.splitZ (3072 / 8192)
  (.splitR (7168 / 8192)
  (.splitM (7168 / 8192)
  .empty
  (.splitS (2560 / 8192)
  .removal
  .energy))
  .empty)
  .empty)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree018_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree018 = true := by
  decide +kernel

def subtree019 : Certificate :=
  (.splitR (4096 / 8192)
  .energy
  .removal)

set_option maxHeartbeats 2000000 in
theorem subtree019_valid : check ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ subtree019 = true := by
  decide +kernel

def subtree020 : Certificate :=
  (.splitR (4096 / 8192)
  .energy
  (.splitM (4096 / 8192)
  .empty
  (.splitS (6144 / 8192)
  (.splitZ (2048 / 8192)
  (.splitR (6144 / 8192)
  .energy
  .energy)
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  (.splitS (5120 / 8192)
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .energy
  .empty))
  .energy)
  (.splitS (5120 / 8192)
  (.splitZ (3072 / 8192)
  .energy
  (.splitR (5120 / 8192)
  .energy
  .energy))
  .energy))
  .energy))
  .energy)))

set_option maxHeartbeats 2000000 in
theorem subtree020_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ subtree020 = true := by
  decide +kernel

def subtree021 : Certificate :=
  (.splitM (2048 / 8192)
  .empty
  (.splitS (5120 / 8192)
  .empty
  (.splitZ (5120 / 8192)
  .empty
  (.splitR (1024 / 8192)
  (.splitM (3072 / 8192)
  .empty
  (.splitS (5632 / 8192)
  .empty
  .energy))
  (.splitM (3072 / 8192)
  .empty
  (.splitS (5632 / 8192)
  .empty
  (.splitZ (5632 / 8192)
  .empty
  (.splitR (1536 / 8192)
  (.splitM (3584 / 8192)
  .empty
  (.splitS (5888 / 8192)
  .empty
  .energy))
  (.splitM (3584 / 8192)
  (.splitS (5888 / 8192)
  .empty
  .energy)
  (.splitS (5888 / 8192)
  .energy
  .energy))))))))))

set_option maxHeartbeats 2000000 in
theorem subtree021_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ subtree021 = true := by
  decide +kernel

def subtree022 : Certificate :=
  (.splitM (2048 / 8192)
  .empty
  (.splitS (5120 / 8192)
  .empty
  (.splitZ (5120 / 8192)
  .empty
  (.splitR (3072 / 8192)
  (.splitM (3072 / 8192)
  .empty
  (.splitS (5632 / 8192)
  .empty
  (.splitZ (5632 / 8192)
  .empty
  (.splitR (2560 / 8192)
  (.splitM (3584 / 8192)
  (.splitS (5888 / 8192)
  .empty
  .energy)
  (.splitS (5888 / 8192)
  .energy
  .energy))
  .empty))))
  .empty))))

set_option maxHeartbeats 2000000 in
theorem subtree022_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree022 = true := by
  decide +kernel

def subtree023 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree023_valid : check ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree023 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree024 : Certificate :=
  (.splitR (2048 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree024_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree024 = true := by
  decide +kernel

def subtree025 : Certificate :=
  (.splitR (1024 / 8192)
  (.splitM (1024 / 8192)
  .empty
  (.splitS (6656 / 8192)
  .empty
  (.splitZ (6656 / 8192)
  .empty
  (.splitR (512 / 8192)
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  .energy))
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  (.splitZ (6912 / 8192)
  .empty
  (.splitR (768 / 8192)
  .energy
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  .energy))))))))))
  (.splitM (1024 / 8192)
  .empty
  (.splitS (6656 / 8192)
  .empty
  (.splitZ (6656 / 8192)
  .empty
  (.splitR (1536 / 8192)
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  (.splitZ (6912 / 8192)
  .empty
  (.splitR (1280 / 8192)
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  .energy))
  .empty))))
  .empty)))))

set_option maxHeartbeats 2000000 in
theorem subtree025_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree025 = true := by
  decide +kernel

def subtree026 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree026_valid : check ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree026 = true := by
  decide +kernel

def subtree027 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree027_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree027 = true := by
  decide +kernel

def subtree028 : Certificate :=
  (.splitR (512 / 8192)
  (.splitM (512 / 8192)
  .empty
  (.splitS (7424 / 8192)
  .empty
  (.splitZ (7424 / 8192)
  .empty
  (.splitR (256 / 8192)
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  .energy))
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  (.splitZ (7552 / 8192)
  .empty
  (.splitR (384 / 8192)
  .energy
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  .energy))))))))))
  (.splitM (512 / 8192)
  .empty
  (.splitS (7424 / 8192)
  .empty
  (.splitZ (7424 / 8192)
  .empty
  (.splitR (768 / 8192)
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  (.splitZ (7552 / 8192)
  .empty
  (.splitR (640 / 8192)
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  .energy))
  .empty))))
  .empty)))))

set_option maxHeartbeats 2000000 in
theorem subtree028_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree028 = true := by
  decide +kernel

def subtree029 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree029_valid : check ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree029 = true := by
  decide +kernel

def subtree030 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree030_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree030 = true := by
  decide +kernel

def subtree031 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree031_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩ subtree031 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree032 : Certificate :=
  (.splitM (768 / 8192)
  (.splitS (7808 / 8192)
  (.splitZ (7808 / 8192)
  (.splitR (128 / 8192)
  .energy
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  .energy)))
  .energy)
  .energy)
  (.splitS (7808 / 8192)
  (.splitZ (7808 / 8192)
  (.splitR (128 / 8192)
  .energy
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree032_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192⟩ subtree032 = true := by
  decide +kernel

def subtree033 : Certificate :=
  (.splitM (768 / 8192)
  (.splitS (7808 / 8192)
  (.splitZ (7808 / 8192)
  (.splitR (384 / 8192)
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  .energy))
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  .energy)))
  .energy)
  .energy)
  (.splitS (7808 / 8192)
  (.splitZ (7808 / 8192)
  (.splitR (384 / 8192)
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree033_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree033 = true := by
  decide +kernel

def subtree034 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree034_valid : check ⟨7680 / 8192, 7936 / 8192, 7936 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree034 = true := by
  decide +kernel

def subtree035 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree035_valid : check ⟨7936 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree035 = true := by
  decide +kernel

def subtree036 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree036_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree036 = true := by
  decide +kernel

def subtree037 : Certificate :=
  (.splitM (1536 / 8192)
  (.splitS (7424 / 8192)
  (.splitZ (7424 / 8192)
  (.splitR (256 / 8192)
  .energy
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7424 / 8192)
  .energy
  (.splitR (256 / 8192)
  (.splitM (1280 / 8192)
  (.splitS (7552 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1280 / 8192)
  (.splitS (7552 / 8192)
  .energy
  (.splitZ (7552 / 8192)
  .energy
  (.splitR (384 / 8192)
  .energy
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  .energy
  .energy)
  .energy))))
  .energy))))
  (.splitS (7424 / 8192)
  (.splitZ (7424 / 8192)
  (.splitR (256 / 8192)
  (.splitM (1792 / 8192)
  .energy
  .energy)
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree037_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree037 = true := by
  decide +kernel

def subtree038 : Certificate :=
  (.splitS (7424 / 8192)
  (.splitZ (7424 / 8192)
  (.splitR (768 / 8192)
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  .energy))
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7424 / 8192)
  .energy
  (.splitR (768 / 8192)
  (.splitM (1280 / 8192)
  (.splitS (7552 / 8192)
  (.splitZ (7552 / 8192)
  (.splitR (640 / 8192)
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  .energy))
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7552 / 8192)
  .energy
  (.splitR (640 / 8192)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  .energy)
  .energy)))

set_option maxHeartbeats 2000000 in
theorem subtree038_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree038 = true := by
  decide +kernel

def subtree039 : Certificate :=
  (.splitS (7424 / 8192)
  (.splitZ (7424 / 8192)
  (.splitR (768 / 8192)
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree039_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree039 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree040 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree040_valid : check ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree040 = true := by
  decide +kernel

def subtree041 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree041_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree041 = true := by
  decide +kernel

def subtree042 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree042_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree042 = true := by
  decide +kernel

def subtree043 : Certificate :=
  (.splitM (3072 / 8192)
  (.splitS (6656 / 8192)
  (.splitZ (6656 / 8192)
  (.splitR (512 / 8192)
  .energy
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6656 / 8192)
  .energy
  (.splitR (512 / 8192)
  (.splitM (2560 / 8192)
  (.splitS (6912 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (2560 / 8192)
  (.splitS (6912 / 8192)
  .energy
  .energy)
  .energy))))
  (.splitS (6656 / 8192)
  (.splitZ (6656 / 8192)
  (.splitR (512 / 8192)
  .energy
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree043_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree043 = true := by
  decide +kernel

def subtree044 : Certificate :=
  (.splitZ (6656 / 8192)
  (.splitR (1536 / 8192)
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  (.splitZ (6400 / 8192)
  .empty
  (.splitR (1280 / 8192)
  .energy
  (.splitM (2816 / 8192)
  (.splitS (6528 / 8192)
  .empty
  .energy)
  .energy)))))
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  (.splitZ (6400 / 8192)
  .empty
  (.splitR (1792 / 8192)
  (.splitM (2816 / 8192)
  (.splitS (6528 / 8192)
  .empty
  .energy)
  .energy)
  .empty)))))
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree044_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree044 = true := by
  decide +kernel

def subtree045 : Certificate :=
  (.splitZ (6656 / 8192)
  .energy
  (.splitR (1536 / 8192)
  (.splitM (2560 / 8192)
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (1280 / 8192)
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  .energy))
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  .energy)))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree045_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree045 = true := by
  decide +kernel

def subtree046 : Certificate :=
  (.splitS (6656 / 8192)
  (.splitZ (6656 / 8192)
  (.splitR (1536 / 8192)
  (.splitM (3584 / 8192)
  (.splitS (6400 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (3584 / 8192)
  (.splitS (6400 / 8192)
  (.splitZ (6400 / 8192)
  (.splitR (1792 / 8192)
  .energy
  .energy)
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree046_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree046 = true := by
  decide +kernel

def subtree047 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree047_valid : check ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree047 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree048 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree048_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree048 = true := by
  decide +kernel

def subtree049 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree049_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree049 = true := by
  decide +kernel

def subtree050 : Certificate :=
  (.splitM (6144 / 8192)
  (.splitS (5120 / 8192)
  (.splitZ (5120 / 8192)
  (.splitR (1024 / 8192)
  .energy
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (5120 / 8192)
  .energy
  (.splitR (1024 / 8192)
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  (.splitZ (5632 / 8192)
  (.splitR (1536 / 8192)
  .energy
  .energy)
  .energy)
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree050_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree050 = true := by
  decide +kernel

def subtree051 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (2560 / 8192)
  .empty
  (.splitM (4608 / 8192)
  .empty
  (.splitS (4864 / 8192)
  .empty
  .energy)))))
  (.splitS (4608 / 8192)
  .energy
  (.splitZ (4608 / 8192)
  .energy
  (.splitR (2560 / 8192)
  .energy
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  .energy
  .energy)
  .energy)))))

set_option maxHeartbeats 2000000 in
theorem subtree051_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree051 = true := by
  decide +kernel

def subtree052 : Certificate :=
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (3584 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (4864 / 8192)
  .empty
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (3328 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (4992 / 8192)
  .empty
  .energy))
  .empty))))
  .empty)))

set_option maxHeartbeats 2000000 in
theorem subtree052_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree052 = true := by
  decide +kernel

def subtree053 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4352 / 8192)
  .empty
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3328 / 8192)
  .empty
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4480 / 8192)
  .empty
  .energy)))))
  (.splitS (4352 / 8192)
  .energy
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree053_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree053 = true := by
  decide +kernel

def subtree054 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4352 / 8192)
  .empty
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3840 / 8192)
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4480 / 8192)
  .empty
  .energy))
  .empty)))
  (.splitS (4352 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4224 / 8192)
  .empty
  .energy)
  (.splitS (4224 / 8192)
  .energy
  .energy))
  (.splitM (5888 / 8192)
  (.splitS (4224 / 8192)
  .empty
  .energy)
  (.splitS (4224 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitZ (4352 / 8192)
  .energy
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .energy
  .energy)
  .energy)
  .energy))))

set_option maxHeartbeats 2000000 in
theorem subtree054_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree054 = true := by
  decide +kernel

def subtree055 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree055_valid : check ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree055 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree056 : Certificate :=
  (.splitZ (4608 / 8192)
  (.splitR (3584 / 8192)
  .energy
  .energy)
  (.splitR (3584 / 8192)
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  (.splitZ (4864 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  .energy
  .energy)
  (.splitM (5376 / 8192)
  (.splitS (4736 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree056_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree056 = true := by
  decide +kernel

def subtree057 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree057_valid : check ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree057 = true := by
  decide +kernel

def subtree058 : Certificate :=
  (.splitZ (5120 / 8192)
  (.splitR (3072 / 8192)
  .energy
  .energy)
  (.splitR (3072 / 8192)
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  (.splitZ (5632 / 8192)
  (.splitR (2560 / 8192)
  (.splitM (4608 / 8192)
  (.splitS (5376 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (4608 / 8192)
  (.splitS (5376 / 8192)
  .empty
  .energy)
  (.splitS (5376 / 8192)
  .energy
  .energy)))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree058_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree058 = true := by
  decide +kernel

def subtree059 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree059_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree059 = true := by
  decide +kernel

def subtree060 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree060_valid : check ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree060 = true := by
  decide +kernel

def subtree061 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree061_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree061 = true := by
  decide +kernel

def subtree062 : Certificate :=
  (.splitM (4096 / 8192)
  .empty
  (.splitS (6144 / 8192)
  (.splitZ (6144 / 8192)
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  (.splitS (5120 / 8192)
  (.splitZ (5120 / 8192)
  (.splitR (5120 / 8192)
  .energy
  .empty)
  .empty)
  .energy)
  (.splitS (5120 / 8192)
  (.splitZ (5120 / 8192)
  (.splitR (5120 / 8192)
  .energy
  .empty)
  .energy)
  .energy))
  .empty)
  .empty)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree062_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ subtree062 = true := by
  decide +kernel

def subtree063 : Certificate :=
  (.splitS (4096 / 8192)
  (.splitZ (4096 / 8192)
  (.splitR (4096 / 8192)
  .energy
  (.splitM (12288 / 8192)
  (.splitS (2048 / 8192)
  (.splitZ (2048 / 8192)
  (.splitR (6144 / 8192)
  (.splitM (10240 / 8192)
  (.splitS (1024 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (10240 / 8192)
  (.splitS (1024 / 8192)
  .removal
  (.splitZ (1024 / 8192)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (1536 / 8192)
  .removal
  .energy)
  .energy)
  (.splitM (9216 / 8192)
  .removal
  .energy))
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (1536 / 8192)
  .removal
  .energy)
  .energy)
  (.splitM (9216 / 8192)
  .removal
  .energy))))
  .energy))
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree063_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ subtree063 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

deriving instance DecidableEq for Box

private theorem checked_at {actual documented : Box} {certificate : Certificate}
    (h : check documented certificate = true) (e : actual = documented) :
    check actual certificate = true := by
  cases e
  exact h

private theorem checked_splitS (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with sh := min b.sh x } left = true)
    (hr : check { b with sl := max b.sl x } right = true) :
    check b (.splitS x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitZ (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with zh := min b.zh x } left = true)
    (hr : check { b with zl := max b.zl x } right = true) :
    check b (.splitZ x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitR (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with rh := min b.rh x } left = true)
    (hr : check { b with rl := max b.rl x } right = true) :
    check b (.splitR x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitM (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with mh := min b.mh x } left = true)
    (hr : check { b with ml := max b.ml x } right = true) :
    check b (.splitM x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private def join000 : Certificate := .splitM (6144 / 8192) subtree004 subtree005

private theorem join000_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join000 = true := by
  exact checked_splitM ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree004 subtree005
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree004_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree005_valid (by decide +kernel))

private def join001 : Certificate := .splitR (2048 / 8192) subtree003 join000

private theorem join001_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join001 = true := by
  exact checked_splitR ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree003 join000
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree003_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join000_valid (by decide +kernel))

private def join002 : Certificate := .splitZ (2048 / 8192) subtree002 join001

private theorem join002_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join002 = true := by
  exact checked_splitZ ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree002 join001
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree002_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join001_valid (by decide +kernel))

private def join003 : Certificate := .splitS (2048 / 8192) subtree001 join002

private theorem join003_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join003 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree001 join002
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree001_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join002_valid (by decide +kernel))

private def join004 : Certificate := .splitM (4096 / 8192) subtree000 join003

private theorem join004_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ join004 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree000 join003
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree000_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join003_valid (by decide +kernel))

private def join005 : Certificate := .splitR (5120 / 8192) subtree010 subtree011

private theorem join005_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join005 = true := by
  exact checked_splitR ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) subtree010 subtree011
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree010_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree011_valid (by decide +kernel))

private def join006 : Certificate := .splitZ (3072 / 8192) join005 subtree012

private theorem join006_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join006 = true := by
  exact checked_splitZ ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) join005 subtree012
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join005_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree012_valid (by decide +kernel))

private def join007 : Certificate := .splitS (3584 / 8192) subtree014 subtree015

private theorem join007_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join007 = true := by
  exact checked_splitS ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree014 subtree015
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree014_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree015_valid (by decide +kernel))

private def join008 : Certificate := .splitM (7168 / 8192) join007 subtree016

private theorem join008_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join008 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join007 subtree016
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join007_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree016_valid (by decide +kernel))

private def join009 : Certificate := .splitR (5120 / 8192) join008 subtree017

private theorem join009_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join009 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join008 subtree017
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join008_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree017_valid (by decide +kernel))

private def join010 : Certificate := .splitZ (3072 / 8192) subtree013 join009

private theorem join010_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join010 = true := by
  exact checked_splitZ ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree013 join009
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree013_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join009_valid (by decide +kernel))

private def join011 : Certificate := .splitS (3072 / 8192) join006 join010

private theorem join011_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join011 = true := by
  exact checked_splitS ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) join006 join010
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join006_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join010_valid (by decide +kernel))

private def join012 : Certificate := .splitM (6144 / 8192) subtree009 join011

private theorem join012_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ join012 = true := by
  exact checked_splitM ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree009 join011
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree009_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join011_valid (by decide +kernel))

private def join013 : Certificate := .splitR (6144 / 8192) join012 subtree018

private theorem join013_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join013 = true := by
  exact checked_splitR ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join012 subtree018
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩) join012_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree018_valid (by decide +kernel))

private def join014 : Certificate := .splitZ (2048 / 8192) subtree008 join013

private theorem join014_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join014 = true := by
  exact checked_splitZ ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree008 join013
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree008_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join013_valid (by decide +kernel))

private def join015 : Certificate := .splitS (2048 / 8192) subtree007 join014

private theorem join015_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join015 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree007 join014
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree007_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join014_valid (by decide +kernel))

private def join016 : Certificate := .splitM (4096 / 8192) subtree006 join015

private theorem join016_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join016 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree006 join015
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩) subtree006_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join015_valid (by decide +kernel))

private def join017 : Certificate := .splitR (4096 / 8192) join004 join016

private theorem join017_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join017 = true := by
  exact checked_splitR ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join004 join016
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩) join004_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join016_valid (by decide +kernel))

private def join018 : Certificate := .splitZ (4096 / 8192) join017 subtree019

private theorem join018_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join018 = true := by
  exact checked_splitZ ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join017 subtree019
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join017_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) subtree019_valid (by decide +kernel))

private def join019 : Certificate := .splitR (2048 / 8192) subtree021 subtree022

private theorem join019_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join019 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) subtree021 subtree022
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩) subtree021_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree022_valid (by decide +kernel))

private def join020 : Certificate := .splitZ (6144 / 8192) join019 subtree023

private theorem join020_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join020 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) join019 subtree023
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join019_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree023_valid (by decide +kernel))

private def join021 : Certificate := .splitZ (7168 / 8192) subtree025 subtree026

private theorem join021_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join021 = true := by
  exact checked_splitZ ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) subtree025 subtree026
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree025_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree026_valid (by decide +kernel))

private def join022 : Certificate := .splitZ (7680 / 8192) subtree028 subtree029

private theorem join022_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join022 = true := by
  exact checked_splitZ ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) subtree028 subtree029
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree028_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree029_valid (by decide +kernel))

private def join023 : Certificate := .splitR (256 / 8192) subtree032 subtree033

private theorem join023_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join023 = true := by
  exact checked_splitR ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (256 / 8192) subtree032 subtree033
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192⟩) subtree032_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree033_valid (by decide +kernel))

private def join024 : Certificate := .splitZ (7936 / 8192) join023 subtree034

private theorem join024_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join024 = true := by
  exact checked_splitZ ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (7936 / 8192) join023 subtree034
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join023_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7936 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree034_valid (by decide +kernel))

private def join025 : Certificate := .splitS (7936 / 8192) join024 subtree035

private theorem join025_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join025 = true := by
  exact checked_splitS ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (7936 / 8192) join024 subtree035
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join024_valid (by decide +kernel))
    (checked_at (documented := ⟨7936 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree035_valid (by decide +kernel))

private def join026 : Certificate := .splitM (512 / 8192) subtree031 join025

private theorem join026_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ join026 = true := by
  exact checked_splitM ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) subtree031 join025
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩) subtree031_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join025_valid (by decide +kernel))

private def join027 : Certificate := .splitR (512 / 8192) join026 subtree036

private theorem join027_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join027 = true := by
  exact checked_splitR ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) join026 subtree036
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩) join026_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree036_valid (by decide +kernel))

private def join028 : Certificate := .splitZ (7680 / 8192) subtree030 join027

private theorem join028_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join028 = true := by
  exact checked_splitZ ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) subtree030 join027
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree030_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join027_valid (by decide +kernel))

private def join029 : Certificate := .splitS (7680 / 8192) join022 join028

private theorem join029_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join029 = true := by
  exact checked_splitS ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) join022 join028
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join022_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join028_valid (by decide +kernel))

private def join030 : Certificate := .splitM (1536 / 8192) subtree038 subtree039

private theorem join030_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join030 = true := by
  exact checked_splitM ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (1536 / 8192) subtree038 subtree039
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree038_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree039_valid (by decide +kernel))

private def join031 : Certificate := .splitR (512 / 8192) subtree037 join030

private theorem join031_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join031 = true := by
  exact checked_splitR ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (512 / 8192) subtree037 join030
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree037_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join030_valid (by decide +kernel))

private def join032 : Certificate := .splitZ (7680 / 8192) join031 subtree040

private theorem join032_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join032 = true := by
  exact checked_splitZ ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (7680 / 8192) join031 subtree040
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join031_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree040_valid (by decide +kernel))

private def join033 : Certificate := .splitS (7680 / 8192) join032 subtree041

private theorem join033_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join033 = true := by
  exact checked_splitS ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (7680 / 8192) join032 subtree041
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join032_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree041_valid (by decide +kernel))

private def join034 : Certificate := .splitM (1024 / 8192) join029 join033

private theorem join034_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ join034 = true := by
  exact checked_splitM ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) join029 join033
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join029_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join033_valid (by decide +kernel))

private def join035 : Certificate := .splitR (1024 / 8192) join034 subtree042

private theorem join035_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join035 = true := by
  exact checked_splitR ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) join034 subtree042
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩) join034_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree042_valid (by decide +kernel))

private def join036 : Certificate := .splitZ (7168 / 8192) subtree027 join035

private theorem join036_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join036 = true := by
  exact checked_splitZ ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) subtree027 join035
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree027_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join035_valid (by decide +kernel))

private def join037 : Certificate := .splitS (7168 / 8192) join021 join036

private theorem join037_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join037 = true := by
  exact checked_splitS ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) join021 join036
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join021_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join036_valid (by decide +kernel))

private def join038 : Certificate := .splitS (6656 / 8192) subtree044 subtree045

private theorem join038_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join038 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) subtree044 subtree045
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree044_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree045_valid (by decide +kernel))

private def join039 : Certificate := .splitM (3072 / 8192) join038 subtree046

private theorem join039_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join039 = true := by
  exact checked_splitM ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) join038 subtree046
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join038_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree046_valid (by decide +kernel))

private def join040 : Certificate := .splitR (1024 / 8192) subtree043 join039

private theorem join040_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join040 = true := by
  exact checked_splitR ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (1024 / 8192) subtree043 join039
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree043_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join039_valid (by decide +kernel))

private def join041 : Certificate := .splitZ (7168 / 8192) join040 subtree047

private theorem join041_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join041 = true := by
  exact checked_splitZ ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (7168 / 8192) join040 subtree047
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join040_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree047_valid (by decide +kernel))

private def join042 : Certificate := .splitS (7168 / 8192) join041 subtree048

private theorem join042_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join042 = true := by
  exact checked_splitS ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (7168 / 8192) join041 subtree048
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join041_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree048_valid (by decide +kernel))

private def join043 : Certificate := .splitM (2048 / 8192) join037 join042

private theorem join043_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ join043 = true := by
  exact checked_splitM ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) join037 join042
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join037_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join042_valid (by decide +kernel))

private def join044 : Certificate := .splitR (2048 / 8192) join043 subtree049

private theorem join044_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join044 = true := by
  exact checked_splitR ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) join043 subtree049
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩) join043_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree049_valid (by decide +kernel))

private def join045 : Certificate := .splitZ (6144 / 8192) subtree024 join044

private theorem join045_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join045 = true := by
  exact checked_splitZ ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) subtree024 join044
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree024_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join044_valid (by decide +kernel))

private def join046 : Certificate := .splitS (6144 / 8192) join020 join045

private theorem join046_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join046 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) join020 join045
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join020_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join045_valid (by decide +kernel))

private def join047 : Certificate := .splitR (3584 / 8192) subtree053 subtree054

private theorem join047_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join047 = true := by
  exact checked_splitR ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (3584 / 8192) subtree053 subtree054
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree053_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree054_valid (by decide +kernel))

private def join048 : Certificate := .splitZ (4608 / 8192) join047 subtree055

private theorem join048_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join048 = true := by
  exact checked_splitZ ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) join047 subtree055
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join047_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree055_valid (by decide +kernel))

private def join049 : Certificate := .splitS (4608 / 8192) join048 subtree056

private theorem join049_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join049 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) join048 subtree056
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join048_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree056_valid (by decide +kernel))

private def join050 : Certificate := .splitM (5120 / 8192) subtree052 join049

private theorem join050_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join050 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree052 join049
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree052_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join049_valid (by decide +kernel))

private def join051 : Certificate := .splitR (3072 / 8192) subtree051 join050

private theorem join051_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join051 = true := by
  exact checked_splitR ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (3072 / 8192) subtree051 join050
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree051_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join050_valid (by decide +kernel))

private def join052 : Certificate := .splitZ (5120 / 8192) join051 subtree057

private theorem join052_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join052 = true := by
  exact checked_splitZ ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join051 subtree057
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join051_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree057_valid (by decide +kernel))

private def join053 : Certificate := .splitS (5120 / 8192) join052 subtree058

private theorem join053_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join053 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join052 subtree058
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join052_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree058_valid (by decide +kernel))

private def join054 : Certificate := .splitM (6144 / 8192) join053 subtree059

private theorem join054_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join054 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join053 subtree059
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join053_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree059_valid (by decide +kernel))

private def join055 : Certificate := .splitR (2048 / 8192) subtree050 join054

private theorem join055_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join055 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree050 join054
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree050_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join054_valid (by decide +kernel))

private def join056 : Certificate := .splitZ (6144 / 8192) join055 subtree060

private theorem join056_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join056 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join055 subtree060
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join055_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree060_valid (by decide +kernel))

private def join057 : Certificate := .splitS (6144 / 8192) join056 subtree061

private theorem join057_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join057 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join056 subtree061
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join056_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree061_valid (by decide +kernel))

private def join058 : Certificate := .splitM (4096 / 8192) join046 join057

private theorem join058_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ join058 = true := by
  exact checked_splitM ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join046 join057
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join046_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join057_valid (by decide +kernel))

private def join059 : Certificate := .splitR (4096 / 8192) join058 subtree062

private theorem join059_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join059 = true := by
  exact checked_splitR ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join058 subtree062
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩) join058_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) subtree062_valid (by decide +kernel))

private def join060 : Certificate := .splitZ (4096 / 8192) subtree020 join059

private theorem join060_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join060 = true := by
  exact checked_splitZ ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree020 join059
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) subtree020_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join059_valid (by decide +kernel))

private def join061 : Certificate := .splitS (4096 / 8192) join018 join060

private theorem join061_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join061 = true := by
  exact checked_splitS ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join018 join060
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join018_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join060_valid (by decide +kernel))

private def join062 : Certificate := .splitM (8192 / 8192) join061 subtree063

private theorem join062_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 16384 / 8192⟩ join062 = true := by
  exact checked_splitM ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 16384 / 8192⟩ (8192 / 8192) join061 subtree063
    (checked_at (documented := ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join061_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) subtree063_valid (by decide +kernel))

def uniformCertificate : Certificate := join062

theorem uniform_certificate_valid : check rootBox uniformCertificate = true := by
  exact checked_at join062_valid (by decide +kernel)


end FrameUniformCertificate

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1_H1_R2.H3 :=
  FrameTransition.quantitative_tail FrameUniformCertificate.uniformCertificate
    FrameUniformCertificate.uniform_certificate_valid
