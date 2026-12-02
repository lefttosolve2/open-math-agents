import OMAStatements.S_mo_489275

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace MO489275

-- Each interval lies far beyond its predecessor and has a very small mass.
def position (n : ℕ) : ℝ := 2 ^ ((n + 3) ^ 2)
def width (n : ℕ) : ℝ := (2 ^ (4 * (n + 3) ^ 2))⁻¹
def edge (n : ℕ) : ℝ := position n + width n
def block (n : ℕ) : Set ℝ := Icc (position n) (edge n)

lemma position_pos (n : ℕ) : 0 < position n := by unfold position; positivity
lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma position_one_le (n : ℕ) : 1 ≤ position n := by
  unfold position
  exact one_le_pow₀ (by norm_num)
lemma width_le_one (n : ℕ) : width n ≤ 1 := by
  unfold width
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
lemma width_eq (n : ℕ) : width n = (position n ^ 4)⁻¹ := by
  simp [width, position, ← pow_mul, Nat.mul_comm]
lemma width_sq_lt (n : ℕ) : width n ^ 2 < width (n+1) := by
  simp only [width, inv_pow, ← pow_mul]
  apply inv_strictAnti₀ (by positivity)
  apply pow_lt_pow_right₀ (by norm_num)
  nlinarith [Nat.zero_le (n*n), Nat.zero_le n]
lemma position_step (n : ℕ) : 4 * position n ≤ position (n+1) := by
  unfold position
  rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.zero_le n])
lemma position_mono : Monotone position :=
  monotone_nat_of_le_succ fun n => by linarith [position_step n, position_pos n]
lemma edge_gap (n : ℕ) : edge n + 1 ≤ position (n+1) := by
  unfold edge
  linarith [width_le_one n, position_one_le n, position_step n]
lemma edge_lt_position {i j : ℕ} (h : i < j) : edge i < position j :=
  lt_of_lt_of_le (by linarith [edge_gap i]) (position_mono h)
lemma position_pow_le (n : ℕ) : (2:ℝ)^n ≤ position n := by
  unfold position
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith
lemma moment_bound (n : ℕ) : edge n ^ 2 * width n ≤ 4 * (1 / 2 : ℝ)^n := by
  have ha := position_one_le n
  have hp := position_pos n
  have he : edge n ^ 2 ≤ 4 * position n ^ 2 := by
    have h : edge n ≤ 2 * position n := by unfold edge; linarith [width_le_one n]
    have hedge : 0 ≤ edge n := (add_pos hp (width_pos n)).le
    nlinarith [pow_le_pow_left₀ hedge h 2]
  calc
    _ ≤ (4 * position n ^ 2) * width n := mul_le_mul_of_nonneg_right he (width_pos n).le
    _ = 4 * (position n ^ 2)⁻¹ := by rw [width_eq]; field_simp
    _ ≤ 4 * ((2:ℝ)^n)⁻¹ := by
      gcongr
      exact (position_pow_le n).trans (by nlinarith)
    _ = _ := by rw [one_div, inv_pow]

end MO489275
namespace MO489275

def piece (n : ℕ) : Measure ℝ := volume.restrict (block n)
def raw : Measure ℝ := Measure.sum piece
def law : Measure ℝ := (raw univ)⁻¹ • raw

lemma support_piece (n : ℕ) : ∀ᵐ x ∂piece n, x ∈ block n :=
  ae_restrict_mem measurableSet_Icc

lemma piece_mass (n : ℕ) : piece n univ = ENNReal.ofReal (width n) := by
  simp [piece, block, edge, Real.volume_Icc]

instance (n : ℕ) : IsFiniteMeasure (piece n) :=
  ⟨by rw [piece_mass]; exact ENNReal.ofReal_lt_top⟩

lemma piece_real (n : ℕ) : (piece n).real univ = width n := by
  rw [measureReal_def, piece_mass, ENNReal.toReal_ofReal (width_pos n).le]

lemma raw_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ n x, x ∈ block n → ‖f x‖ ≤ edge n ^ 2) : Integrable f raw := by
  apply integrable_sum_measure
  · intro n
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  · apply ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num)).mul_left 4).of_nonneg_of_le
    · intro n
      exact integral_nonneg fun _ => norm_nonneg _
    · intro n
      refine le_trans ?_ (moment_bound n)
      have hi : Integrable f (piece n) := hf.continuousOn.integrableOn_compact isCompact_Icc
      calc
        (∫ x, ‖f x‖ ∂piece n) ≤ ∫ _, edge n ^ 2 ∂piece n :=
          integral_mono_ae hi.norm (integrable_const _) ((support_piece n).mono (hb n))
        _ = _ := by rw [integral_const, piece_real]; simp [mul_comm]

lemma raw_integrable_const : Integrable (fun _ : ℝ => (1 : ℝ)) raw := by
  apply raw_integrable continuous_const
  intro n x hx
  simp only [norm_one]
  have h : 1 ≤ edge n := le_trans (position_one_le n) (le_add_of_nonneg_right (width_pos n).le)
  nlinarith

lemma raw_integrable_id : Integrable (fun x : ℝ => x) raw := by
  apply raw_integrable continuous_id
  intro n x hx
  have h : 1 ≤ x := (position_one_le n).trans hx.1
  have he : 1 ≤ edge n := h.trans hx.2
  change ‖x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith [hx.2]

lemma raw_integrable_sq : Integrable (fun x : ℝ => x ^ 2) raw := by
  apply raw_integrable (continuous_id.pow 2)
  intro n x hx
  have h : 0 ≤ x := (position_pos n).le.trans hx.1
  change ‖x^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg x)]
  exact pow_le_pow_left₀ h hx.2 2

instance : IsFiniteMeasure raw := by
  exact ⟨by simpa [HasFiniteIntegral] using raw_integrable_const.hasFiniteIntegral⟩

lemma raw_tail_pos (b : ℝ) : 0 < raw (Ioi b) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hnp : (n : ℝ) ≤ position n := by
    exact (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le :
      (n : ℝ) ≤ (2:ℝ)^n).trans (position_pow_le n)
  have hsub : block n ⊆ Ioi b := fun x hx => hn.trans_le (hnp.trans hx.1)
  have heq : piece n (Ioi b) = piece n univ := by
    rw [piece, Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, inter_eq_right.mpr hsub]
  have hmass : 0 < piece n (Ioi b) := by
    rw [heq, piece_mass, ENNReal.ofReal_pos]
    exact width_pos n
  exact hmass.trans_le (Measure.le_sum piece n (Ioi b))

lemma raw_mass_ne_zero : raw univ ≠ 0 :=
  (lt_of_lt_of_le (raw_tail_pos 0) (measure_mono (subset_univ _))).ne'

lemma raw_mass_ne_top : raw univ ≠ ⊤ := measure_ne_top _ _

instance : IsProbabilityMeasure law := by
  constructor
  simp [law, Measure.smul_apply, ENNReal.inv_mul_cancel raw_mass_ne_zero raw_mass_ne_top]

instance : NullSingletonClass law := by
  constructor
  intro x
  simp [law, raw, Measure.sum_apply, piece, Measure.restrict_apply]

lemma law_tail_pos (b : ℝ) : 0 < law (Ioi b) := by
  rw [law, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr raw_mass_ne_top, raw_tail_pos b⟩

lemma law_pos : ∀ᵐ x ∂law, 0 < x := by
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro n
  exact (support_piece n).mono fun x hx => (position_pos n).trans_le hx.1

lemma law_integrable {f : ℝ → ℝ} (hf : Integrable f raw) : Integrable f law :=
  hf.smul_measure (by simpa using raw_mass_ne_zero)

end MO489275
namespace MO489275

lemma above_block_raw (n : ℕ) (s : Set ℝ) (hs : MeasurableSet s)
    (hnext : block (n+1) ⊆ s) (hearly : ∀ i < n, s ∩ block i = ∅) :
    0 < ∫ x in s, x - edge n ∂raw := by
  let μ := fun i => (piece i).restrict s
  let g := fun x : ℝ => x - edge n
  let a := fun i => ∫ x, g x ∂μ i
  have hi : Integrable g raw := raw_integrable_id.sub (integrable_const _)
  have hr : raw.restrict s = Measure.sum μ := Measure.restrict_sum piece hs
  have hint : Integrable g (Measure.sum μ) := hr ▸ hi.restrict
  have ha : Summable a := (hasSum_integral_measure hint).summable
  -- Only the current interval can contribute negatively.
  have hmin : -(width n)^2 ≤ a n := by
    have hmono := integral_mono_ae (μ := μ n)
      (integrable_const (-width n)) (hi.mono_measure ((Measure.restrict_le_self).trans
        (Measure.le_sum piece n))) ((support_piece n).filter_mono ae_restrict_le |>.mono
        (fun x hx => show -width n ≤ g x by
          have := hx.1
          dsimp [g, edge]
          linarith))
    have hm : (μ n).real univ ≤ width n := by
      rw [show μ n = (piece n).restrict s by rfl, measureReal_restrict_apply_univ, ← piece_real]
      exact measureReal_mono (subset_univ _)
    rw [integral_const] at hmono
    have hmul := mul_le_mul_of_nonpos_right hm (neg_nonpos.mpr (width_pos n).le)
    change -(width n)^2 ≤ (∫ x, g x ∂μ n)
    change (μ n).real univ * (-width n) ≤ (∫ x, g x ∂μ n) at hmono
    linarith
  have hgain : width (n+1) ≤ a (n+1) := by
    have heq : μ (n+1) = piece (n+1) := by
      simp only [μ, piece, Measure.restrict_restrict hs, inter_eq_right.mpr hnext]
    change width (n+1) ≤ ∫ x, g x ∂μ (n+1)
    rw [heq, ← piece_real, ← mul_one ((piece (n+1)).real univ)]
    rw [show (piece (n+1)).real univ * 1 = ∫ _ : ℝ, (1:ℝ) ∂piece (n+1) by
      simp [integral_const]]
    apply integral_mono_ae (integrable_const _) (hi.mono_measure (Measure.le_sum piece (n+1)))
    exact (support_piece (n+1)).mono fun x hx => by
      have h := hx.1
      dsimp [g]
      linarith [edge_gap n]
  have hrest : ∀ i : ↥(({n, n+1} : Finset ℕ)ᶜ : Set ℕ), 0 ≤ a i := by
    intro i
    have hine : (i : ℕ) ≠ n ∧ (i : ℕ) ≠ n+1 := by
      have h := i.property
      simpa using h
    by_cases hlt : (i : ℕ) < n
    · change 0 ≤ ∫ x, g x ∂μ i
      simp [μ, piece, Measure.restrict_restrict hs, hearly _ hlt]
    · apply integral_nonneg_of_ae
      exact ((support_piece i).filter_mono ae_restrict_le).mono fun x hx => by
        have h := hx.1
        dsimp [g]
        linarith [edge_lt_position (show n < (i:ℕ) by omega)]
  change 0 < ∫ x, g x ∂raw.restrict s
  rw [hr, integral_sum_measure hint]
  change 0 < ∑' i, a i
  rw [← ha.sum_add_tsum_subtype_compl ({n, n+1} : Finset ℕ)]
  rw [Finset.sum_pair (by omega : n ≠ n+1)]
  have hrem : 0 ≤ ∑' i : ↥(({n, n+1} : Finset ℕ)ᶜ : Set ℕ), a i :=
    tsum_nonneg hrest
  change 0 < a n + a (n+1) + (∑' i : ↥(({n, n+1} : Finset ℕ)ᶜ : Set ℕ), a i)
  linarith only [width_sq_lt n, hmin, hgain, hrem]

lemma above_block_law (n : ℕ) (s : Set ℝ) (hs : MeasurableSet s)
    (hnext : block (n+1) ⊆ s) (hearly : ∀ i < n, s ∩ block i = ∅) :
    edge n * (law s).toReal < ∫ x in s, x ∂law := by
  have hr := above_block_raw n s hs hnext hearly
  have hp : 0 < ∫ x in s, x - edge n ∂law := by
    rw [law, Measure.restrict_smul, integral_smul_measure]
    exact mul_pos (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr raw_mass_ne_top)
      (ENNReal.inv_ne_top.mpr raw_mass_ne_zero)) hr
  rw [integral_sub (law_integrable raw_integrable_id).restrict (integrable_const _),
    integral_const, measureReal_restrict_apply_univ] at hp
  simpa [smul_eq_mul, mul_comm, measureReal_def] using sub_pos.mp hp

lemma tail_lower (n : ℕ) : edge n < OMA.S_mo_489275.tailMean law n := by
  induction n with
  | zero =>
    simpa [OMA.S_mo_489275.tailMean] using
      (above_block_law 0 univ MeasurableSet.univ (subset_univ _) (by simp))
  | succ n ih =>
    let t := OMA.S_mo_489275.tailMean law n
    have ht : edge n < t := ih
    have hmass : 0 < (law (Ici t)).toReal :=
      ENNReal.toReal_pos ((law_tail_pos t).trans_le
        (measure_mono Ioi_subset_Ici_self)).ne' (measure_ne_top _ _)
    simp only [OMA.S_mo_489275.tailMean]
    change edge (n+1) < (∫ x in Ici t, x ∂law) / (law (Ici t)).toReal
    apply (lt_div_iff₀ hmass).mpr
    by_cases h : t ≤ edge (n+1)
    · apply above_block_law (n+1) (Ici t) measurableSet_Ici
      · intro x hx
        show t ≤ x
        linarith [edge_gap (n+1), hx.1]
      · intro i hi
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hle : edge i ≤ edge n := by
          rcases lt_or_eq_of_le (show i ≤ n by omega) with h' | rfl
          · exact (edge_lt_position h').le.trans (le_add_of_nonneg_right (width_pos n).le)
          · exact le_rfl
        exact (not_le_of_gt ht) (hx.1.trans (hx.2.2.trans hle))
    · calc
        edge (n+1) * (law (Ici t)).toReal < t * (law (Ici t)).toReal :=
          mul_lt_mul_of_pos_right (lt_of_not_ge h) hmass
        _ = ∫ _ in Ici t, t ∂law := by
          rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, measureReal_def, mul_comm]
        _ ≤ ∫ x in Ici t, x ∂law :=
          integral_mono_ae (integrable_const _) (law_integrable raw_integrable_id).restrict
            (ae_restrict_mem measurableSet_Ici)

end MO489275

open MO489275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489275.main) := by
  intro h
  have hmoment : Integrable (fun x : ℝ => |x| ^ (1 + (1 : ℝ))) law := by
    convert law_integrable raw_integrable_sq using 1
    ext x
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  obtain ⟨C, hC⟩ := h law law_pos law_tail_pos (law_integrable raw_integrable_id)
    ⟨1, zero_lt_one, hmoment⟩
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C / l))
  have hnpos : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hCl : C < (n : ℝ) * l := (div_lt_iff₀ hl).mp ((le_max_right _ _).trans_lt hn)
  have hbound := Real.log_le_log (position_pos n)
    ((le_add_of_nonneg_right (width_pos n).le).trans (tail_lower n).le)
  rw [position, Real.log_pow] at hbound
  have hnle : (n : ℝ) * (n : ℝ) ≤ (((n + 3) ^ 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hleft := mul_lt_mul_of_pos_right hCl hnpos
  have hright := mul_le_mul_of_nonneg_right hnle hl.le
  have hCn := hC n (by exact_mod_cast hnpos)
  change (((n + 3) ^ 2 : ℕ) : ℝ) * l ≤ _ at hbound
  nlinarith
