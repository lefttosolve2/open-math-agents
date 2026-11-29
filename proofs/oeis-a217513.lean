import OMAStatements.S_oeis_a217513

/-!
# Proof of OEIS A217513 asymptotics

We prove that `a(n) ~ pi * (16 * n)^(3/2) / 48` as `n -> infinity`, where
`a(n) = 2 * #{(x, y, z) in Z^3 : (4x + 1)^2 + (4y + 1)^2 + (4z + 1)^2 <= 16n + 3, x + y + z even}`.

Method:
1. Identify the lattice condition with `dist (x, y, z) (-1/4, -1/4, -1/4) <= r_n`,
   where `r_n = sqrt(16n + 3) / 4`, and verify that every solution lies in the box
   `|x|, |y|, |z| <= n + 1`.
2. Pair even-parity and odd-parity lattice points using the unit shift `(x, y, z) |-> (x + 1, y, z)`
   to sandwich `a(n)` between the total lattice point counts in balls of radii `r_n - 1` and `r_n + 1`.
3. Cover each lattice point by a unit half-open cube of volume `1` and diameter `sqrt(3)` in
   `EuclideanSpace R (Fin 3)`, sandwiching the lattice point count between the volumes of
   Euclidean 3-balls of radii `r - sqrt(3)` and `r + sqrt(3)`.
4. Apply the squeeze theorem as `n -> infinity`.
-/

namespace OMA.P_oeis_a217513

open MeasureTheory Metric Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

private def coord (p : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![p.1, p.2.1, p.2.2]

private def pt (p : ℤ × ℤ × ℤ) : E :=
  WithLp.toLp 2 (fun i : Fin 3 => (coord p i : ℝ))

private noncomputable def center : E :=
  WithLp.toLp 2 (fun _ : Fin 3 => (-1 / 4 : ℝ))

private def B (r : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {p | dist (pt p) center ≤ r}

private def B_even (r : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {p ∈ B r | Even (p.1 + p.2.1 + p.2.2)}

private def B_odd (r : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {p ∈ B r | ¬ Even (p.1 + p.2.1 + p.2.2)}

private def shift (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.1 + 1, p.2.1, p.2.2)

private def Q (p : ℤ × ℤ × ℤ) : Set E :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun i : Fin 3 => Set.Ico (coord p i : ℝ) ((coord p i : ℝ) + 1))

private lemma dist_pt_center_sq (p : ℤ × ℤ × ℤ) :
    dist (pt p) center ^ 2 =
      ((4 * (p.1 : ℝ) + 1) ^ 2 + (4 * (p.2.1 : ℝ) + 1) ^ 2 + (4 * (p.2.2 : ℝ) + 1) ^ 2) / 16 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_three, pt, center, coord, Real.dist_eq, sq_abs]
  ring

private lemma mem_B_sqrt_iff (n : ℕ) (p : ℤ × ℤ × ℤ) :
    p ∈ B (Real.sqrt (16 * (n : ℝ) + 3) / 4) ↔
      (4 * p.1 + 1) ^ 2 + (4 * p.2.1 + 1) ^ 2 + (4 * p.2.2 + 1) ^ 2 ≤ 16 * (n : ℤ) + 3 := by
  have hr : 0 ≤ Real.sqrt (16 * (n : ℝ) + 3) / 4 := by positivity
  have hsq : (Real.sqrt (16 * (n : ℝ) + 3) / 4) ^ 2 = (16 * (n : ℝ) + 3) / 16 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  change dist (pt p) center ≤ Real.sqrt (16 * (n : ℝ) + 3) / 4 ↔ _
  rw [← sq_le_sq₀ dist_nonneg hr, dist_pt_center_sq, hsq]
  constructor
  · intro h
    have h' : (4 * (p.1 : ℝ) + 1) ^ 2 + (4 * (p.2.1 : ℝ) + 1) ^ 2 + (4 * (p.2.2 : ℝ) + 1) ^ 2 ≤
        16 * (n : ℝ) + 3 := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (4 * (p.1 : ℝ) + 1) ^ 2 + (4 * (p.2.1 : ℝ) + 1) ^ 2 + (4 * (p.2.2 : ℝ) + 1) ^ 2 ≤
        16 * (n : ℝ) + 3 := by exact_mod_cast h
    linarith

private lemma B_finite (r : ℝ) : (B r).Finite := by
  let M : ℤ := ⌈max r 0⌉ + 2
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-M) M ×ˢ (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M)
  refine Set.Finite.subset box.finite_toSet ?_
  intro p hp
  have hle : dist (pt p) center ≤ max r 0 := le_trans hp (le_max_left _ _)
  have hsq : dist (pt p) center ^ 2 ≤ (max r 0) ^ 2 :=
    sq_le_sq₀ dist_nonneg (le_max_right _ _) |>.mpr hle
  rw [dist_pt_center_sq] at hsq
  have hM : max r 0 ≤ (⌈max r 0⌉ : ℝ) := Int.le_ceil _
  have hcoord : ∀ x : ℤ, (4 * (x : ℝ) + 1) ^ 2 / 16 ≤ (max r 0) ^ 2 → x ∈ Finset.Icc (-M) M := by
    intro x hx
    have hx' : |4 * (x : ℝ) + 1| ≤ 4 * max r 0 := by
      have : (4 * (x : ℝ) + 1) ^ 2 ≤ (4 * max r 0) ^ 2 := by linarith
      exact abs_le_of_sq_le_sq this (by positivity)
    rw [abs_le] at hx'
    rw [Finset.mem_Icc]
    have h1 : (-M : ℝ) ≤ (x : ℝ) := by
      simp only [M, Int.cast_add, Int.cast_ofNat]
      linarith
    have h2 : (x : ℝ) ≤ (M : ℝ) := by
      simp only [M, Int.cast_add, Int.cast_ofNat]
      linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  simp only [box, Finset.coe_product, Set.mem_prod, Finset.mem_coe]
  refine ⟨hcoord p.1 ?_, hcoord p.2.1 ?_, hcoord p.2.2 ?_⟩
  · nlinarith [sq_nonneg (4 * (p.2.1 : ℝ) + 1), sq_nonneg (4 * (p.2.2 : ℝ) + 1)]
  · nlinarith [sq_nonneg (4 * (p.1 : ℝ) + 1), sq_nonneg (4 * (p.2.2 : ℝ) + 1)]
  · nlinarith [sq_nonneg (4 * (p.1 : ℝ) + 1), sq_nonneg (4 * (p.2.1 : ℝ) + 1)]

private lemma a_eq_two_mul_ncard (n : ℕ) :
    OMA.S_oeis_a217513.a n = 2 * (B_even (Real.sqrt (16 * (n : ℝ) + 3) / 4)).ncard := by
  unfold OMA.S_oeis_a217513.a
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    B_even, Set.mem_ofPred_eq, mem_B_sqrt_iff]
  constructor
  · rintro ⟨_, hle, hev⟩
    exact ⟨hle, hev⟩
  · rintro ⟨hle, hev⟩
    refine ⟨?_, hle, hev⟩
    have hbound : ∀ x : ℤ, (4 * x + 1) ^ 2 ≤ 16 * (n : ℤ) + 3 →
        -((n : ℤ) + 1) ≤ x ∧ x ≤ (n : ℤ) + 1 := by
      intro x hx
      constructor <;> nlinarith
    exact ⟨hbound p.1 (by nlinarith [sq_nonneg (4 * p.2.1 + 1), sq_nonneg (4 * p.2.2 + 1)]),
      hbound p.2.1 (by nlinarith [sq_nonneg (4 * p.1 + 1), sq_nonneg (4 * p.2.2 + 1)]),
      hbound p.2.2 (by nlinarith [sq_nonneg (4 * p.1 + 1), sq_nonneg (4 * p.2.1 + 1)])⟩

private lemma shift_injective : Function.Injective shift := by
  intro p q h
  rcases p with ⟨x1, y1, z1⟩
  rcases q with ⟨x2, y2, z2⟩
  simp only [shift, Prod.mk.injEq] at h ⊢
  omega

private lemma dist_pt_shift (p : ℤ × ℤ × ℤ) : dist (pt (shift p)) (pt p) = 1 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_three, pt, shift, coord, WithLp.ofLp_toLp, Real.dist_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Int.cast_add, Int.cast_one]
  norm_num

private lemma parity_bounds (r : ℝ) :
    (B (r - 1)).ncard ≤ 2 * (B_even r).ncard ∧ 2 * (B_even r).ncard ≤ (B (r + 1)).ncard := by
  have hB_union : ∀ s : ℝ, B s = B_even s ∪ B_odd s := by
    intro s; ext p; simp only [B_even, B_odd, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hB_disj : ∀ s : ℝ, Disjoint (B_even s) (B_odd s) := by
    intro s
    rw [Set.disjoint_left]
    intro p h1 h2
    exact h2.2 h1.2
  have hfin_e : ∀ s : ℝ, (B_even s).Finite := fun s => (B_finite s).subset (fun _ h => h.1)
  have hfin_o : ∀ s : ℝ, (B_odd s).Finite := fun s => (B_finite s).subset (fun _ h => h.1)
  have hcard_split : ∀ s : ℝ, (B s).ncard = (B_even s).ncard + (B_odd s).ncard := by
    intro s
    rw [hB_union s, Set.ncard_union_eq (hB_disj s) (hfin_e s) (hfin_o s)]
  have hmono_e : ∀ s t : ℝ, s ≤ t → (B_even s).ncard ≤ (B_even t).ncard := by
    intro s t hst
    exact Set.ncard_le_ncard (fun p hp => ⟨le_trans hp.1 hst, hp.2⟩) (hfin_e t)
  have hshift_oe : ∀ s : ℝ, (B_odd (s - 1)).ncard ≤ (B_even s).ncard := by
    intro s
    rw [← Set.ncard_image_of_injective (B_odd (s - 1)) shift_injective]
    refine Set.ncard_le_ncard ?_ (hfin_e s)
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · have hdist : dist (pt p) center ≤ s - 1 := hp.1
      calc dist (pt (shift p)) center
          ≤ dist (pt (shift p)) (pt p) + dist (pt p) center := dist_triangle _ _ _
        _ = 1 + dist (pt p) center := by rw [dist_pt_shift]
        _ ≤ 1 + (s - 1) := by linarith
        _ = s := by ring
    · have : (shift p).1 + (shift p).2.1 + (shift p).2.2 = (p.1 + p.2.1 + p.2.2) + 1 := by
        simp [shift]; ring
      rw [this, Int.even_add_one]
      exact hp.2
  have hshift_eo : ∀ s : ℝ, (B_even s).ncard ≤ (B_odd (s + 1)).ncard := by
    intro s
    rw [← Set.ncard_image_of_injective (B_even s) shift_injective]
    refine Set.ncard_le_ncard ?_ (hfin_o (s + 1))
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · have hdist : dist (pt p) center ≤ s := hp.1
      calc dist (pt (shift p)) center
          ≤ dist (pt (shift p)) (pt p) + dist (pt p) center := dist_triangle _ _ _
        _ = 1 + dist (pt p) center := by rw [dist_pt_shift]
        _ ≤ 1 + s := by linarith
        _ = s + 1 := by ring
    · have : (shift p).1 + (shift p).2.1 + (shift p).2.2 = (p.1 + p.2.1 + p.2.2) + 1 := by
        simp [shift]; ring
      rw [this, Int.even_add_one, not_not]
      exact hp.2
  constructor
  · rw [hcard_split (r - 1)]
    have h1 := hmono_e (r - 1) r (by linarith)
    have h2 := hshift_oe r
    omega
  · rw [hcard_split (r + 1)]
    have h1 := hmono_e r (r + 1) (by linarith)
    have h2 := hshift_eo r
    omega

private lemma measurableSet_Q (p : ℤ × ℤ × ℤ) : MeasurableSet (Q p) := by
  exact MeasurableSet.preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable

private lemma volume_Q (p : ℤ × ℤ × ℤ) : volume (Q p) = 1 := by
  rw [Q, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma pairwise_disjoint_Q : Pairwise (Function.onFun Disjoint Q) := by
  intro p q hpq
  change Disjoint (Q p) (Q q)
  rw [Set.disjoint_left]
  intro v hvp hvq
  apply hpq
  have hci : ∀ i : Fin 3, coord p i = coord q i := by
    intro i
    have h1 : (coord p i : ℝ) ≤ v i ∧ v i < (coord p i : ℝ) + 1 := hvp i (Set.mem_univ i)
    have h2 : (coord q i : ℝ) ≤ v i ∧ v i < (coord q i : ℝ) + 1 := hvq i (Set.mem_univ i)
    have hp_fl : ⌊v i⌋ = coord p i := Int.floor_eq_iff.mpr h1
    have hq_fl : ⌊v i⌋ = coord q i := Int.floor_eq_iff.mpr h2
    exact hp_fl.symm.trans hq_fl
  have h0 := hci 0
  have h1 := hci 1
  have h2 := hci 2
  simp only [coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
  rcases p with ⟨x1, y1, z1⟩
  rcases q with ⟨x2, y2, z2⟩
  simp_all

private lemma dist_le_sqrt_three_of_mem_Q {p : ℤ × ℤ × ℤ} {v : E} (hv : v ∈ Q p) :
    dist v (pt p) ≤ Real.sqrt 3 := by
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  have hterm : ∀ i : Fin 3, dist (v i) (pt p i) ^ 2 ≤ 1 := by
    intro i
    have hi : (coord p i : ℝ) ≤ v i ∧ v i < (coord p i : ℝ) + 1 := hv i (Set.mem_univ i)
    rw [Real.dist_eq]
    simp only [pt, WithLp.ofLp_toLp]
    nlinarith [abs_of_nonneg (sub_nonneg.mpr hi.1)]
  calc ∑ i : Fin 3, dist (v i) (pt p i) ^ 2
      ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
    _ = 3 := by norm_num

private lemma volume_ball_bounds (r : ℝ) :
    (Real.sqrt 3 ≤ r → (r - Real.sqrt 3) ^ 3 * (Real.pi * 4 / 3) ≤ ((B r).ncard : ℝ)) ∧
    (0 ≤ r → ((B r).ncard : ℝ) ≤ (r + Real.sqrt 3) ^ 3 * (Real.pi * 4 / 3)) := by
  let F : Finset (ℤ × ℤ × ℤ) := (B_finite r).toFinset
  have hF_card : (F.card : ℕ) = (B r).ncard := by
    rw [Set.ncard_eq_toFinset_card (B r) (B_finite r)]
  have hU_vol : volume (⋃ p ∈ F, Q p) = ((B r).ncard : ENNReal) := by
    rw [measure_biUnion_finset (fun p _ q _ hpq => pairwise_disjoint_Q hpq)
      (fun p _ => measurableSet_Q p)]
    simp [volume_Q, hF_card]
  have hpi_nonneg : 0 ≤ Real.pi * 4 / 3 := by positivity
  constructor
  · intro hr
    have hsub : Metric.ball center (r - Real.sqrt 3) ⊆ ⋃ p ∈ F, Q p := by
      intro v hv
      let p : ℤ × ℤ × ℤ := (⌊v 0⌋, ⌊v 1⌋, ⌊v 2⌋)
      have hvQ : v ∈ Q p := by
        intro i _
        fin_cases i
        · exact ⟨Int.floor_le (v 0), Int.lt_floor_add_one (v 0)⟩
        · exact ⟨Int.floor_le (v 1), Int.lt_floor_add_one (v 1)⟩
        · exact ⟨Int.floor_le (v 2), Int.lt_floor_add_one (v 2)⟩
      have hpB : p ∈ B r := by
        have hv_dist : dist v center < r - Real.sqrt 3 := Metric.mem_ball.mp hv
        have hpv : dist (pt p) v ≤ Real.sqrt 3 := by
          rw [dist_comm]; exact dist_le_sqrt_three_of_mem_Q hvQ
        calc dist (pt p) center
            ≤ dist (pt p) v + dist v center := dist_triangle _ _ _
          _ ≤ Real.sqrt 3 + (r - Real.sqrt 3) := by linarith
          _ = r := by ring
      exact Set.mem_biUnion ((B_finite r).mem_toFinset.mpr hpB) hvQ
    have hvol := measure_mono (μ := volume) hsub
    rw [EuclideanSpace.volume_ball_fin_three, hU_vol] at hvol
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hr), ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr) 3),
      ← ENNReal.ofReal_natCast] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hvol
  · intro hr
    have hsub : (⋃ p ∈ F, Q p) ⊆ Metric.closedBall center (r + Real.sqrt 3) := by
      intro v hv
      rcases Set.mem_iUnion₂.mp hv with ⟨p, hpF, hvQ⟩
      have hpB : p ∈ B r := (B_finite r).mem_toFinset.mp hpF
      rw [Metric.mem_closedBall]
      calc dist v center
          ≤ dist v (pt p) + dist (pt p) center := dist_triangle _ _ _
        _ ≤ Real.sqrt 3 + r := add_le_add (dist_le_sqrt_three_of_mem_Q hvQ) hpB
        _ = r + Real.sqrt 3 := add_comm _ _
    have hvol := measure_mono (μ := volume) hsub
    rw [EuclideanSpace.volume_closedBall_fin_three, hU_vol] at hvol
    have hpos : 0 ≤ r + Real.sqrt 3 := by positivity
    rw [← ENNReal.ofReal_pow hpos, ← ENNReal.ofReal_mul (pow_nonneg hpos 3),
      ← ENNReal.ofReal_natCast] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hpos 3) hpi_nonneg)).mp hvol

private lemma target_eq (n : ℕ) :
    Real.pi * (16 * (n : ℝ)) ^ ((3 : ℝ) / 2) / 48 =
      (Real.sqrt (n : ℝ)) ^ 3 * (Real.pi * 4 / 3) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h16 : (16 : ℝ) ^ ((3 : ℝ) / 2) = 64 := by
    have : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hsqrt : (n : ℝ) ^ ((3 : ℝ) / 2) = (Real.sqrt (n : ℝ)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn]
    norm_num
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hn, h16, hsqrt]
  ring

private lemma tendsto_radius_ratio (c : ℝ) :
    Tendsto (fun n : ℕ => ((Real.sqrt (16 * (n : ℝ) + 3) / 4 + c) / Real.sqrt (n : ℝ)) ^ 3)
      atTop (nhds 1) := by
  have h_one : Tendsto (fun n : ℕ => Real.sqrt (1 + 3 / (16 * (n : ℝ))) + c / Real.sqrt (n : ℝ))
      atTop (nhds 1) := by
    have h_inv : Tendsto (fun n : ℕ => (3 : ℝ) / (16 * (n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (16 : ℝ) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h1
    have h_sq : Tendsto (fun n : ℕ => Real.sqrt (1 + 3 / (16 * (n : ℝ)))) atTop (nhds 1) := by
      have h_add : Tendsto (fun n : ℕ => 1 + 3 / (16 * (n : ℝ))) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add h_inv
      simpa using h_add.sqrt
    have h_c : Tendsto (fun n : ℕ => c / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h_sq.add h_c
  have h_pow : Tendsto (fun n : ℕ => (Real.sqrt (1 + 3 / (16 * (n : ℝ))) + c / Real.sqrt (n : ℝ)) ^ 3)
      atTop (nhds 1) := by
    simpa using h_one.pow 3
  refine h_pow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdiv : Real.sqrt (16 * (n : ℝ) + 3) / 4 / Real.sqrt (n : ℝ) =
      Real.sqrt (1 + 3 / (16 * (n : ℝ))) := by
    rw [div_div, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
    ring
  rw [add_div, hdiv]

end OMA.P_oeis_a217513

theorem OMA.solution : type_of% @OMA.S_oeis_a217513.main := by
  open Filter OMA.P_oeis_a217513 in
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h_low := tendsto_radius_ratio (-(1 + Real.sqrt 3))
    have h_high := tendsto_radius_ratio (1 + Real.sqrt 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
    · filter_upwards [eventually_ge_atTop 9] with n hn
      dsimp only [Pi.div_apply]
      rw [target_eq, a_eq_two_mul_ncard]
      set r := Real.sqrt (16 * (n : ℝ) + 3) / 4
      have hr : 1 + Real.sqrt 3 ≤ r := by
        have h1 : (1 + Real.sqrt 3) ^ 2 ≤ 9 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sqrt_nonneg 3, sq_nonneg (Real.sqrt 3 - 2)]
        have h2 : (3 : ℝ) ≤ r := by
          have : (144 : ℝ) ≤ 16 * (n : ℝ) + 3 := by
            have : (9 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have hsq : (12 : ℝ) ≤ Real.sqrt (16 * (n : ℝ) + 3) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
            exact Real.sqrt_le_sqrt (by linarith)
          dsimp only [r]
          linarith
        nlinarith [Real.sqrt_nonneg 3]
      have hpar : ((B (r - 1)).ncard : ℝ) ≤ ((2 * (B_even r).ncard : ℕ) : ℝ) := by
        exact_mod_cast (parity_bounds r).1
      have hvol : (r - 1 - Real.sqrt 3) ^ 3 * (Real.pi * 4 / 3) ≤ ((B (r - 1)).ncard : ℝ) :=
        (volume_ball_bounds (r - 1)).1 (by linarith)
      have hden_pos : 0 < (Real.sqrt (n : ℝ)) ^ 3 * (Real.pi * 4 / 3) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpi : 0 < Real.pi := Real.pi_pos
        positivity
      rw [le_div_iff₀ hden_pos]
      have hring : ((r + -(1 + Real.sqrt 3)) / Real.sqrt (n : ℝ)) ^ 3 *
          ((Real.sqrt (n : ℝ)) ^ 3 * (Real.pi * 4 / 3)) =
          (r - 1 - Real.sqrt 3) ^ 3 * (Real.pi * 4 / 3) := by
        have hne : Real.sqrt (n : ℝ) ≠ 0 := by
          exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
        field_simp
        ring
      rw [hring]
      exact le_trans hvol hpar
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [Pi.div_apply]
      rw [target_eq, a_eq_two_mul_ncard]
      set r := Real.sqrt (16 * (n : ℝ) + 3) / 4
      have hr : 0 ≤ r + 1 := by positivity
      have hpar : ((2 * (B_even r).ncard : ℕ) : ℝ) ≤ ((B (r + 1)).ncard : ℝ) := by
        exact_mod_cast (parity_bounds r).2
      have hvol : ((B (r + 1)).ncard : ℝ) ≤ (r + 1 + Real.sqrt 3) ^ 3 * (Real.pi * 4 / 3) :=
        (volume_ball_bounds (r + 1)).2 hr
      have hden_pos : 0 < (Real.sqrt (n : ℝ)) ^ 3 * (Real.pi * 4 / 3) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpi : 0 < Real.pi := Real.pi_pos
        positivity
      rw [div_le_iff₀ hden_pos]
      have hring : ((r + (1 + Real.sqrt 3)) / Real.sqrt (n : ℝ)) ^ 3 *
          ((Real.sqrt (n : ℝ)) ^ 3 * (Real.pi * 4 / 3)) =
          (r + 1 + Real.sqrt 3) ^ 3 * (Real.pi * 4 / 3) := by
        have hne : Real.sqrt (n : ℝ) ≠ 0 := by
          exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
        field_simp
        ring
      rw [hring]
      exact le_trans hpar hvol
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [target_eq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
