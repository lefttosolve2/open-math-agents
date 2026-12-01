import OMAStatements.S_oeis_a396695

namespace OMA.S_oeis_a396695

open Filter Finset Matrix
open scoped Topology BigOperators

private theorem prime_p (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i

private theorem p_pos (i : ℕ) : 0 < (p i : ℝ) := by
  exact_mod_cast (prime_p i).pos

private noncomputable def weight (i : ℕ) : ℝ := 1 / (p i : ℝ)

private noncomputable def diag (i : ℕ) : ℝ := ((p i : ℝ) - 1) / (p i : ℝ)^2

private theorem gap_pos {x : ℝ} (hx : 1 / 4 < x) (i : ℕ) : 0 < x - diag i := by
  have h : diag i ≤ 1 / 4 := by
    unfold diag
    apply (div_le_iff₀ (sq_pos_of_pos (p_pos i))).2
    nlinarith only [sq_nonneg ((p i : ℝ) - 2)]
  linarith

private theorem weight_pos (i : ℕ) : 0 < weight i := one_div_pos.mpr (p_pos i)

private noncomputable def secular (x : ℝ) (i : ℕ) : ℝ :=
  weight i ^ 2 / (x - diag i)

private theorem secular_eq (x : ℝ) (i : ℕ) :
    secular x i = 1 / (x * (p i : ℝ)^2 - (p i : ℝ) + 1) := by
  have hp := (p_pos i).ne'
  have h : x * (p i : ℝ)^2 - (p i : ℝ) + 1 = (x - diag i) * (p i : ℝ)^2 := by
    unfold diag
    field_simp
    ring
  rw [h]
  unfold secular weight
  field_simp

private noncomputable def lcmMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => 1 / (Nat.lcm (p i) (p j) : ℝ)

private theorem lcmMatrix_decomp (k : ℕ) :
    lcmMatrix k =
      Matrix.diagonal (fun i : Fin k => diag i) +
        Matrix.vecMulVec (fun i : Fin k => weight i) (fun i : Fin k => weight i) := by
  ext i j
  by_cases h : i = j
  · subst j
    have hp := (p_pos (i : ℕ)).ne'
    simp [lcmMatrix, diag, weight, Matrix.vecMulVec]
    field_simp
    ring
  · have hp : p i ≠ p j := by
      intro he
      apply h
      exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he)
    have hl := ((Nat.coprime_primes (prime_p i) (prime_p j)).2 hp).lcm_eq_mul
    simp [lcmMatrix, Matrix.diagonal_apply_ne _ h, Matrix.vecMulVec, hl, weight, Nat.cast_mul,
      one_div, mul_comm]

private noncomputable def quad {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → ℝ) : ℝ := u ⬝ᵥ (A *ᵥ u)

private theorem quad_sum {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    quad A u = ∑ i, ∑ j, u i * A i j * u j := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private theorem quad_lcmMatrix {k : ℕ} (u : Fin k → ℝ) :
    quad (lcmMatrix k) u =
      (∑ i : Fin k, diag i * u i ^ 2) + (∑ i : Fin k, weight i * u i) ^ 2 := by
  rw [lcmMatrix_decomp, quad, Matrix.add_mulVec, dotProduct_add,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul]
  rw [dotProduct_comm u (fun i => weight i), smul_eq_mul, ← pow_two]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply sum_congr rfl
  intro i _
  ring

private noncomputable def floorRatio (N d : ℕ) : ℝ := ((N / d : ℕ) : ℝ) / (N : ℝ)

private theorem floorRatio_bounds {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    floorRatio N d ≤ 1 / (d : ℝ) ∧
      1 / (d : ℝ) - 1 / (N : ℝ) ≤ floorRatio N d := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : ((N / d : ℕ) : ℝ) * (d : ℝ) + (N % d : ℕ) = N := by
    exact_mod_cast (Nat.div_add_mod' N d)
  have hm : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
  have hid : 1 / (d : ℝ) - floorRatio N d = ((N % d : ℕ) : ℝ) / ((d : ℝ) * N) := by
    apply (eq_div_iff (by positivity)).2
    unfold floorRatio
    calc
      _ = (N : ℝ) - ((N / d : ℕ) : ℝ) * (d : ℝ) := by field_simp
      _ = _ := by linarith
  have h0 : 0 ≤ ((N % d : ℕ) : ℝ) / ((d : ℝ) * N) := by positivity
  have h1 : ((N % d : ℕ) : ℝ) / ((d : ℝ) * N) ≤ 1 / (N : ℝ) := by
    calc
      _ ≤ (d : ℝ) / ((d : ℝ) * N) := div_le_div_of_nonneg_right hm.le (by positivity)
      _ = _ := by field_simp
  constructor <;> linarith

private noncomputable def approx (N k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => floorRatio N (Nat.lcm (p i) (p j))

private theorem lcm_p_pos (i j : ℕ) : 0 < Nat.lcm (p i) (p j) :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (prime_p i).ne_zero (prime_p j).ne_zero)

private theorem approx_nonneg (N k : ℕ) (i j : Fin k) : 0 ≤ approx N k i j := by
  change 0 ≤ floorRatio N _
  unfold floorRatio
  positivity

private theorem approx_le {N : ℕ} (hN : 0 < N) (k : ℕ) (i j : Fin k) :
    approx N k i j ≤ lcmMatrix k i j :=
  (floorRatio_bounds hN (lcm_p_pos i j)).1

private theorem quad_approx_eq (N : ℕ) (u : Fin (Nat.primeCounting N) → ℝ) :
    quad (approx N (Nat.primeCounting N)) u = quad (W N) u / (N : ℝ) := by
  simp only [quad_sum, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change u i * (((N / Nat.lcm (p i) (p j) : ℕ) : ℝ) / (N : ℝ)) * u j = _
  change _ = (u i * ((N / Nat.lcm (p i) (p j) : ℕ) : ℝ) * u j) / (N : ℝ)
  ring

private theorem dot_self_pos {k : ℕ} {u : Fin k → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  -- adapted from `dot_pos` in proofs/mo-256385.lean
  simpa using (Matrix.PosDef.one (n := Fin k) (R := ℝ)).dotProduct_mulVec_pos hu

private theorem spectrum_vector {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {z : ℝ}
    (hz : z ∈ spectrum ℝ A) : ∃ u : Fin k → ℝ, u ≠ 0 ∧ A *ᵥ u = z • u := by
  -- adapted from `spectral_vec` in proofs/mo-256385.lean
  rw [← Matrix.spectrum_toLin'] at hz
  obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  exact ⟨u, hu.2, Module.End.mem_eigenspace_iff.mp hu.1⟩

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem quad_le_top {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian)
    (u : Fin k → ℝ) : quad A u ≤ sSup (spectrum ℝ A) * (u ⬝ᵥ u) := by
  -- adapted from `shifted_nonneg` in proofs/mo-256385.lean
  let t := sSup (spectrum ℝ A)
  have hspec : BddAbove (spectrum ℝ A) := A.finite_real_spectrum.bddAbove
  have h : (t • (1 : Matrix (Fin k) (Fin k) ℝ) - A).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    apply (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _
      ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all t)).sub hA)).mpr
    intro z hz
    have hz' : t - z ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_smul]
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz
      have he : (t • (1 : Matrix (Fin k) (Fin k) ℝ) - z • 1) - A =
          -(z • 1 - (t • 1 - A)) := by abel
      rw [he]
      simpa only [IsUnit.neg_iff] using hz
    have hb : t - z ≤ t := le_csSup hspec hz'
    linarith
  simpa only [quad, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using h.dotProduct_mulVec_nonneg u

private theorem W_hermitian (N : ℕ) : (W N).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  change ((N / Nat.lcm (p j) (p i) : ℕ) : ℝ) = ((N / Nat.lcm (p i) (p j) : ℕ) : ℝ)
  rw [Nat.lcm_comm]

private theorem quad_approx_le_top {N : ℕ} (hN : 0 < N)
    (u : Fin (Nat.primeCounting N) → ℝ) :
    quad (approx N (Nat.primeCounting N)) u ≤ (lamMax N / (N : ℝ)) * (u ⬝ᵥ u) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [quad_approx_eq, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (quad_le_top (W N) (W_hermitian N) u) hN'.le

private theorem secular_nonneg {x : ℝ} (hx : 1 / 4 < x) (i : ℕ) : 0 ≤ secular x i :=
  div_nonneg (sq_nonneg _) (gap_pos hx i).le

private theorem sum_secular_le {x : ℝ} (hx : 1 / 4 < x) (hs : HasSum (secular x) 1) (k : ℕ) :
    (∑ i : Fin k, secular x i) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range, ← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun i _ => secular_nonneg hx i)

private theorem quad_lcmMatrix_le {x : ℝ} (hx : 1 / 4 < x) (hs : HasSum (secular x) 1)
    {k : ℕ} (u : Fin k → ℝ) : quad (lcmMatrix k) u ≤ x * (u ⬝ᵥ u) := by
  have hcs : (∑ i : Fin k, weight i * u i) ^ 2 ≤
      (∑ i : Fin k, secular x i) * ∑ i : Fin k, (x - diag i) * u i ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _
      exact secular_nonneg hx i
    · intro i _
      exact mul_nonneg (gap_pos hx i).le (sq_nonneg _)
    · intro i _
      unfold secular
      have hg := (gap_pos hx (i : ℕ)).ne'
      apply le_of_eq
      field_simp
  have hsum : 0 ≤ ∑ i : Fin k, (x - diag i) * u i ^ 2 :=
    sum_nonneg (fun i _ => mul_nonneg (gap_pos hx i).le (sq_nonneg _))
  have hb := hcs.trans (mul_le_of_le_one_left hsum (sum_secular_le hx hs k))
  rw [quad_lcmMatrix]
  calc
    _ ≤ (∑ i : Fin k, diag i * u i ^ 2) + ∑ i : Fin k, (x - diag i) * u i ^ 2 :=
      add_le_add_right hb _
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      simp only [dotProduct, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring

private theorem quad_approx_le {x : ℝ} (hx : 1 / 4 < x) (hs : HasSum (secular x) 1)
    {N : ℕ} (hN : 0 < N) {k : ℕ} (u : Fin k → ℝ) : quad (approx N k) u ≤ x * (u ⬝ᵥ u) := by
  have h : quad (approx N k) u ≤ quad (lcmMatrix k) (fun i => |u i|) := by
    rw [quad_sum, quad_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    calc
      _ ≤ |u i * approx N k i j * u j| := le_abs_self _
      _ = |u i| * approx N k i j * |u j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (approx_nonneg N k i j)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (approx_le hN k i j) (abs_nonneg _)) (abs_nonneg _)
  refine h.trans ((quad_lcmMatrix_le hx hs (fun i => |u i|)).trans_eq ?_)
  simp only [dotProduct, ← pow_two, sq_abs]

private theorem normalized_top_le {x : ℝ} (hx : 1 / 4 < x) (hs : HasSum (secular x) 1)
    {N : ℕ} (hN : 0 < N) (hsize : 0 < Nat.primeCounting N) : lamMax N / (N : ℝ) ≤ x := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (div_le_iff₀ hN').2
  unfold lamMax
  apply csSup_le
  · exact ⟨_, (W_hermitian N).eigenvalues_mem_spectrum_real ⟨0, hsize⟩⟩
  intro z hz
  obtain ⟨u, hu, he⟩ := spectrum_vector hz
  have hb := quad_approx_le hx hs hN u
  rw [quad_approx_eq, quad, he, dotProduct_smul, smul_eq_mul] at hb
  have hb' := (div_le_iff₀ hN').1 hb
  apply (mul_le_mul_iff_of_pos_right (dot_self_pos hu)).1
  calc
    z * (u ⬝ᵥ u) ≤ x * (u ⬝ᵥ u) * (N : ℝ) := hb'
    _ = (x * (N : ℝ)) * (u ⬝ᵥ u) := by ring


private theorem floorRatio_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N => floorRatio N d) atTop (𝓝 (1 / (d : ℝ))) := by
  have hinv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlower : Tendsto (fun N : ℕ => 1 / (d : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / (d : ℝ))).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN using (floorRatio_bounds hN hd).2
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN using (floorRatio_bounds hN hd).1

private theorem quad_approx_tendsto {k : ℕ} (u : Fin k → ℝ) :
    Tendsto (fun N => quad (approx N k) u) atTop (𝓝 (quad (lcmMatrix k) u)) := by
  simp only [quad_sum]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (tendsto_const_nhds.mul (floorRatio_tendsto (lcm_p_pos i j))).mul tendsto_const_nhds

private noncomputable def secularVector (x : ℝ) (i : ℕ) : ℝ :=
  weight i / (x - diag i)

private theorem secularVector_pos {x : ℝ} (hx : 1 / 4 < x) (i : ℕ) :
    0 < secularVector x i :=
  div_pos (weight_pos i) (gap_pos hx i)

private theorem truncated_deficit {x : ℝ} (hx : 1 / 4 < x) (k : ℕ) :
    let u : Fin k → ℝ := fun i => secularVector x i
    let S := ∑ i : Fin k, secular x i
    x * (u ⬝ᵥ u) - quad (lcmMatrix k) u = S - S ^ 2 := by
  dsimp only
  rw [quad_lcmMatrix]
  have h₁ : (∑ i : Fin k, weight i * secularVector x i) = ∑ i : Fin k, secular x i := by
    apply sum_congr rfl
    intro i _
    unfold secularVector secular
    ring
  have h₂ : x * ((fun i : Fin k => secularVector x i) ⬝ᵥ (fun i => secularVector x i)) -
      (∑ i : Fin k, diag i * secularVector x i ^ 2) = ∑ i : Fin k, secular x i := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hgap := (gap_pos hx (i : ℕ)).ne'
    unfold secularVector secular
    field_simp
  rw [h₁]
  linarith

private theorem exists_truncation {x y : ℝ} (hx : 1 / 4 < x) (hy : y < x)
    (hs : HasSum (secular x) 1) :
    ∃ (k : ℕ) (u : Fin k → ℝ), 0 < u ⬝ᵥ u ∧ y * (u ⬝ᵥ u) < quad (lcmMatrix k) u := by
  have hS : Tendsto (fun k => ∑ i : Fin k, secular x i) atTop (𝓝 1) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hs.tendsto_sum_nat
  have hgap : Tendsto (fun k => (∑ i : Fin k, secular x i) - (∑ i : Fin k, secular x i) ^ 2)
      atTop (𝓝 0) := by
    simpa only [one_pow, sub_self] using hS.sub (hS.pow 2)
  have hc : 0 < (x - y) * secularVector x 0 ^ 2 :=
    mul_pos (sub_pos.mpr hy) (sq_pos_of_pos (secularVector_pos hx 0))
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hgap.eventually_lt_const hc)
  let k := m + 1
  let u : Fin k → ℝ := fun i => secularVector x i
  let i₀ : Fin k := ⟨0, Nat.succ_pos m⟩
  have hnorm : secularVector x 0 ^ 2 ≤ u ⬝ᵥ u := by
    have hsingle : u i₀ ^ 2 ≤ ∑ i : Fin k, u i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (mem_univ i₀)
    simpa only [dotProduct, pow_two] using hsingle
  refine ⟨k, u, (sq_pos_of_pos (secularVector_pos hx 0)).trans_le hnorm, ?_⟩
  have hdef := truncated_deficit hx k
  change x * (u ⬝ᵥ u) - quad (lcmMatrix k) u = _ at hdef
  have hsmall := hm k (by dsimp [k]; omega)
  have hmul := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hy.le)
  linarith only [hdef, hsmall, hmul]

private theorem sum_castLE {k m : ℕ} (h : k ≤ m) (f : Fin m → ℝ)
    (hf : ∀ i : Fin m, k ≤ (i : ℕ) → f i = 0) :
    (∑ i, f i) = ∑ i : Fin k, f (Fin.castLE h i) := by
  change (∑ i, f i) = ∑ i : Fin k, f (Fin.castLEEmb h i)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hf
  by_contra! hlt
  apply hi
  exact Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private theorem pad_vector {k m : ℕ} (h : k ≤ m) (u : Fin k → ℝ) (N : ℕ) :
    ∃ v : Fin m → ℝ, v ⬝ᵥ v = u ⬝ᵥ u ∧ quad (approx N m) v = quad (approx N k) u := by
  let v (i : Fin m) := if hi : (i : ℕ) < k then u ⟨i, hi⟩ else 0
  have h0 (i : Fin m) (hi : k ≤ (i : ℕ)) : v i = 0 := dif_neg (not_lt.mpr hi)
  have he (i : Fin k) : v (Fin.castLE h i) = u i := dif_pos i.isLt
  refine ⟨v, ?_, ?_⟩
  · simp only [dotProduct]
    rw [sum_castLE h _ (fun i hi => by simp [h0 i hi])]
    simp only [he]
  · simp only [quad_sum]
    rw [sum_castLE h _ (fun i hi => by simp [h0 i hi])]
    apply sum_congr rfl
    intro i _
    rw [sum_castLE h _ (fun j hj => by simp [h0 j hj])]
    apply sum_congr rfl
    intro j _
    rw [he, he]
    rfl

private theorem eventually_normalized_top_gt {x y : ℝ} (hx : 1 / 4 < x) (hy : y < x)
    (hs : HasSum (secular x) 1) : ∀ᶠ N in atTop, y < lamMax N / (N : ℝ) := by
  obtain ⟨k, u, hu, hl⟩ := exists_truncation hx hy hs
  have hk : ∀ᶠ N in atTop, k ≤ Nat.primeCounting N :=
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop k)
  filter_upwards [hk, eventually_gt_atTop (0 : ℕ), (quad_approx_tendsto u).eventually_const_lt hl]
    with N hNsize hN hquad
  obtain ⟨v, hv, hq⟩ := pad_vector hNsize u N
  apply (mul_lt_mul_iff_of_pos_right hu).1
  calc
    y * (u ⬝ᵥ u) < quad (approx N k) u := hquad
    _ = quad (approx N (Nat.primeCounting N)) v := hq.symm
    _ ≤ (lamMax N / (N : ℝ)) * (v ⬝ᵥ v) := quad_approx_le_top hN v
    _ = _ := by rw [hv]

private theorem convergence (x : ℝ) (hx : 1 / 4 < x) (hs : HasSum (secular x) 1) :
    Tendsto (fun N => lamMax N / (N : ℝ)) atTop (𝓝 x) := by
  apply tendsto_order.2
  refine ⟨fun y hy => eventually_normalized_top_gt hx hy hs, ?_⟩
  intro y hy
  have hsize : ∀ᶠ N in atTop, 0 < Nat.primeCounting N :=
    Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hsize] with N hN hNsize
  exact (normalized_top_le hx hs hN hNsize).trans_lt hy

end OMA.S_oeis_a396695

open OMA.S_oeis_a396695

theorem OMA.solution : type_of% @OMA.S_oeis_a396695.main := by
  intro x hx hs
  apply convergence x hx
  rw [show secular x = _ from funext (secular_eq x)]
  exact hs
