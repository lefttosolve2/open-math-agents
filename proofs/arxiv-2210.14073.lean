import OMAStatements.S_arxiv_2210_14073

open Filter

private lemma rpow_mvt_bounds {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    let g : ℝ → ℝ := fun t => (1 / (b - 1)) * t ^ (1 - b)
    1 / (x + 1) ^ b ≤ g x - g (x + 1) ∧ g x - g (x + 1) ≤ 1 / x ^ b := by
  intro g
  have hb1 : b - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hb)
  have hderiv_at : ∀ t : ℝ, 0 < t → HasDerivAt g (-(1 / t ^ b)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s ^ (1 - b)) ((1 - b) * t ^ (1 - b - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    have h2 : HasDerivAt g ((1 / (b - 1)) * ((1 - b) * t ^ (1 - b - 1))) t :=
      h1.const_mul (1 / (b - 1))
    convert h2 using 1
    have hexp : 1 - b - 1 = -b := by ring
    rw [hexp, Real.rpow_neg (le_of_lt ht), one_div]
    field_simp [hb1]
    ring
  have hcont : ContinuousOn g (Set.Icc x (x + 1)) := by
    intro t ht
    exact (hderiv_at t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt g (-(1 / t ^ b)) t := by
    intro t ht
    exact hderiv_at t (lt_trans hx ht.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => -(1 / t ^ b))
    (by linarith) hcont hderiv
  have heq : g x - g (x + 1) = 1 / c ^ b := by
    have hden : x + 1 - x = 1 := by ring
    rw [hden, div_one] at hslope
    linarith
  rw [heq]
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 < c := lt_trans hx hc.1
  have hx1 : 0 < x + 1 := by linarith
  have hle1 : x ^ b ≤ c ^ b := Real.rpow_le_rpow (le_of_lt hx) (le_of_lt hc.1) hb0
  have hle2 : c ^ b ≤ (x + 1) ^ b := Real.rpow_le_rpow (le_of_lt hc0) (le_of_lt hc.2) hb0
  have hpx : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have hpc : 0 < c ^ b := Real.rpow_pos_of_pos hc0 b
  exact ⟨one_div_le_one_div_of_le hpc hle2, one_div_le_one_div_of_le hpx hle1⟩

private lemma telescope_sub (h : ℕ → ℝ) (N : ℕ) :
    Finset.sum (Finset.range N) (fun j => h j - h (j + 1)) = h 0 - h N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  refine ⟨1 + 1 / (b - 1), by positivity, ?_⟩
  intro k
  dsimp only
  set f : ℕ → ℝ := fun j => 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)
  set g : ℝ → ℝ := fun t => (1 / (b - 1)) * t ^ (1 - b)
  have hsum_base : Summable (fun n : ℕ => ((n : ℝ) ^ b)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hb
  have hsum : Summable f := by
    have hshift : Summable (fun j : ℕ => (((j + (k + 1) : ℕ) : ℝ) ^ b)⁻¹) :=
      (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ b)⁻¹) (k + 1)).mpr hsum_base
    refine hshift.congr fun j => ?_
    simp only [f, one_div, add_assoc]
  have hf_nonneg : ∀ j : ℕ, 0 ≤ f j := by
    intro j
    positivity
  have hg_tendsto : Tendsto (fun N : ℕ => g ((N : ℝ) + (k : ℝ) + 1)) atTop (nhds 0) := by
    have hnat : Tendsto (fun N : ℕ => (N : ℝ) + ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hrpow : Tendsto (fun N : ℕ => ((N : ℝ) + ((k : ℝ) + 1)) ^ (-(b - 1))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp hnat
    have hmul : Tendsto (fun N : ℕ => (1 / (b - 1)) * ((N : ℝ) + ((k : ℝ) + 1)) ^ (-(b - 1)))
        atTop (nhds ((1 / (b - 1)) * 0)) := hrpow.const_mul (1 / (b - 1))
    rw [mul_zero] at hmul
    refine hmul.congr fun N => ?_
    simp only [g]
    have h1 : (N : ℝ) + (k : ℝ) + 1 = (N : ℝ) + ((k : ℝ) + 1) := by ring
    have h2 : 1 - b = -(b - 1) := by ring
    rw [h1, h2]
  constructor
  · have hstep : ∀ N : ℕ, g ((k : ℝ) + 1) - g ((N : ℝ) + (k : ℝ) + 1) ≤ ∑' j : ℕ, f j := by
      intro N
      have htele := telescope_sub (fun j => g ((j : ℝ) + (k : ℝ) + 1)) N
      have h0 : g ((0 : ℕ) + (k : ℝ) + 1) = g ((k : ℝ) + 1) := by simp
      rw [h0] at htele
      have hle : Finset.sum (Finset.range N) (fun j => g ((j : ℝ) + (k : ℝ) + 1) -
          g (((j + 1 : ℕ) : ℝ) + (k : ℝ) + 1)) ≤ Finset.sum (Finset.range N) f := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hx : (0 : ℝ) < (j : ℝ) + (k : ℝ) + 1 := by positivity
        have hm := (rpow_mvt_bounds hb hx).2
        have hcast1 : (((j + 1 : ℕ) : ℝ) + (k : ℝ) + 1) = ((j : ℝ) + (k : ℝ) + 1) + 1 := by
          push_cast; ring
        have hcast2 : (((j + k + 1 : ℕ) : ℝ)) = (j : ℝ) + (k : ℝ) + 1 := by
          push_cast; ring
        rw [hcast1]
        simpa only [f, hcast2] using hm
      have htsum : Finset.sum (Finset.range N) f ≤ ∑' j : ℕ, f j :=
        hsum.sum_le_tsum (Finset.range N) (fun j _ => hf_nonneg j)
      linarith
    have htend : Tendsto (fun N : ℕ => g ((k : ℝ) + 1) - g ((N : ℝ) + (k : ℝ) + 1))
        atTop (nhds (g ((k : ℝ) + 1) - 0)) :=
      tendsto_const_nhds.sub hg_tendsto
    rw [sub_zero] at htend
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  · rw [hsum.tsum_eq_zero_add]
    have hsum1 : Summable (fun j : ℕ => f (j + 1)) :=
      (summable_nat_add_iff (f := f) 1).mpr hsum
    have h0 : f 0 ≤ ((k : ℝ) + 1) ^ (1 - b) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hcast : (((0 + k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simp only [f, hcast, one_div]
      rw [← Real.rpow_neg (le_of_lt hpos)]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have htail1 : ∑' j : ℕ, f (j + 1) ≤ g ((k : ℝ) + 1) := by
      have hpart : ∀ N : ℕ, Finset.sum (Finset.range N) (fun j => f (j + 1)) ≤ g ((k : ℝ) + 1) := by
        intro N
        have hle : Finset.sum (Finset.range N) (fun j => f (j + 1)) ≤
            Finset.sum (Finset.range N) (fun j => g ((j : ℝ) + (k : ℝ) + 1) -
              g (((j + 1 : ℕ) : ℝ) + (k : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hx : (0 : ℝ) < (j : ℝ) + (k : ℝ) + 1 := by positivity
          have hm := (rpow_mvt_bounds hb hx).1
          have hcast1 : (((j + 1 : ℕ) : ℝ) + (k : ℝ) + 1) = ((j : ℝ) + (k : ℝ) + 1) + 1 := by
            push_cast; ring
          have hcast2 : (((j + 1 + k + 1 : ℕ) : ℝ)) = ((j : ℝ) + (k : ℝ) + 1) + 1 := by
            push_cast; ring
          rw [hcast1]
          simpa only [f, hcast2] using hm
        have htele := telescope_sub (fun j => g ((j : ℝ) + (k : ℝ) + 1)) N
        have hz : g ((0 : ℕ) + (k : ℝ) + 1) = g ((k : ℝ) + 1) := by simp
        rw [hz] at htele
        have hg_nonneg : 0 ≤ g ((N : ℝ) + (k : ℝ) + 1) := by
          simp only [g]
          positivity
        linarith
      exact le_of_tendsto hsum1.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
    have hcomb : ((k : ℝ) + 1) ^ (1 - b) + g ((k : ℝ) + 1) =
        (1 + 1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b) := by
      simp only [g]
      ring
    linarith
