import OMAStatements.S_mo_17712

namespace OMA.P_mo_17712

open OMA.S_mo_17712

private lemma quartic_smul {N : ℕ} (A : Coeff N) (t : ℝ) (x : Fin N → ℝ) :
    quartic A (t • x) = t ^ 4 * quartic A x := by
  dsimp only [quartic]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma hasDerivAt_quartic_line {N : ℕ} {A : Coeff N} (hsym : TotallySymmetric A)
    (x v : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => quartic A (x + t • v))
      (4 * ∑ i, v i * (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l)) 0 := by
  have h1 : ∀ i j k l : Fin N,
      HasDerivAt (fun t : ℝ => A i j k l * (x i + t * v i) * (x j + t * v j) *
          (x k + t * v k) * (x l + t * v l))
        (A i j k l * (v i * x j * x k * x l + x i * v j * x k * x l +
          x i * x j * v k * x l + x i * x j * x k * v l)) 0 := by
    intro i j k l
    have hcoord : ∀ m : Fin N, HasDerivAt (fun t : ℝ => x m + t * v m) (v m) 0 := fun m => by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v m)).const_add (x m)
      exact h.congr_deriv (by simp)
    have hd := ((((hasDerivAt_const (0 : ℝ) (A i j k l)).fun_mul (hcoord i)).fun_mul
      (hcoord j)).fun_mul (hcoord k)).fun_mul (hcoord l)
    exact hd.congr_deriv (by simp only [zero_mul, add_zero]; ring)
  have hsum : HasDerivAt (fun t : ℝ => ∑ i, ∑ j, ∑ k, ∑ l,
      A i j k l * (x i + t * v i) * (x j + t * v j) * (x k + t * v k) * (x l + t * v l))
      (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (v i * x j * x k * x l + x i * v j * x k * x l +
        x i * x j * v k * x l + x i * x j * x k * v l)) 0 :=
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun i _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun j _ =>
        HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ =>
          HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun l _ => h1 i j k l
  have hfun_eq : (fun t : ℝ => quartic A (x + t • v)) =
      fun t : ℝ => ∑ i, ∑ j, ∑ k, ∑ l,
        A i j k l * (x i + t * v i) * (x j + t * v j) * (x k + t * v k) * (x l + t * v l) :=
    funext fun t => by simp [quartic, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun_eq]
  refine hsum.congr_deriv (by
    have hsym_ij : ∀ i j k l, A i j k l = A j i k l := fun i j k l => (hsym i j k l).1
    have hsym_jk : ∀ i j k l, A i j k l = A i k j l := fun i j k l => (hsym i j k l).2.1
    have hsym_kl : ∀ i j k l, A i j k l = A i j l k := fun i j k l => (hsym i j k l).2.2
    have hsym_ik : ∀ i j k l, A i j k l = A k j i l := fun i j k l => by
      rw [hsym_ij, hsym_jk, hsym_ij]
    have hsym_il : ∀ i j k l, A i j k l = A l j k i := fun i j k l => by
      rw [hsym_ik, hsym_kl, hsym_ik]
    let S := ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * v i * x j * x k * x l
    have hS1 : ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * v j * x k * x l = S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hsym_ij]; ring
    have hS2 : ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x j * v k * x l = S := by
      calc ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x j * v k * x l
          = ∑ i, ∑ k, ∑ j, ∑ l, A i j k l * x i * x j * v k * x l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ∑ l, A i j k l * x i * x j * v k * x l := Finset.sum_comm
        _ = ∑ k, ∑ j, ∑ i, ∑ l, A i j k l * x i * x j * v k * x l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = S := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
            rw [hsym_ik]; ring
    have hS3 : ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x j * x k * v l = S := by
      calc ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x j * x k * v l
          = ∑ i, ∑ j, ∑ l, ∑ k, A i j k l * x i * x j * x k * v l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ l, ∑ j, ∑ k, A i j k l * x i * x j * x k * v l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ j, ∑ k, A i j k l * x i * x j * x k * v l := Finset.sum_comm
        _ = ∑ l, ∑ j, ∑ i, ∑ k, A i j k l * x i * x j * x k * v l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l, ∑ j, ∑ k, ∑ i, A i j k l * x i * x j * x k * v l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = S := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hsym_il]; ring
    have hsplit : (∑ i, ∑ j, ∑ k, ∑ l,
        A i j k l * (v i * x j * x k * x l + x i * v j * x k * x l +
          x i * x j * v k * x l + x i * x j * x k * v l)) = 4 * S := by
      have hexp : ∀ i j k l,
          A i j k l * (v i * x j * x k * x l + x i * v j * x k * x l +
            x i * x j * v k * x l + x i * x j * x k * v l) =
          A i j k l * v i * x j * x k * x l + A i j k l * x i * v j * x k * x l +
            A i j k l * x i * x j * v k * x l + A i j k l * x i * x j * x k * v l :=
        fun _ _ _ _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib]
      rw [hS1, hS2, hS3]
      ring
    rw [hsplit]
    congr 1
    dsimp only [S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring)

theorem solution : type_of% @OMA.S_mo_17712.main := by
  intro N A hsym
  constructor
  · rintro ⟨b, hb⟩ r ⟨x, hx_unit, hx_eig⟩
    have hqx : quartic A x = r := by
      dsimp only [quartic]
      have h1 : ∀ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x j * x k * x l =
          x i * (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) := fun i => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [h1, hx_eig]
      have h2 : ∑ i, x i * (r * x i) = r * ∑ i, x i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2, hx_unit, mul_one]
    by_contra hr_neg
    push Not at hr_neg
    -- Choose t large enough that t ^ 4 * r < b
    let t : ℝ := max 1 (|b| / (-r) + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_gt : |b| / (-r) < t := by
      have : |b| / (-r) + 1 ≤ t := le_max_right _ _
      linarith
    have hpow : t ≤ t ^ 4 := by
      have h2 : t ≤ t ^ 2 := by nlinarith
      have h4 : t ^ 2 ≤ t ^ 4 := by nlinarith
      linarith
    have hbd : b ≤ quartic A (t • x) := hb (t • x)
    rw [quartic_smul, hqx] at hbd
    have hnr : 0 < -r := by linarith
    have hmul : |b| < t * (-r) := (div_lt_iff₀ hnr).mp ht_gt
    have : t ^ 4 * r < b := by nlinarith [le_abs_self (-b), abs_neg b]
    linarith
  · intro heig
    refine ⟨0, fun x => ?_⟩
    by_cases hx0 : (∑ i : Fin N, x i ^ 2) = 0
    · have hzero : x = 0 := by
        funext i
        have hle : x i ^ 2 ≤ ∑ j : Fin N, x j ^ 2 :=
          Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq0 : x i ^ 2 = 0 := le_antisymm (hle.trans hx0.le) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      rw [hzero]
      simp [quartic]
    · have hsq_pos : 0 < ∑ i : Fin N, x i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx0)
      let S : Set (Fin N → ℝ) := {y | (∑ i : Fin N, y i ^ 2) = 1}
      have hS_ne : S.Nonempty := by
        let s : ℝ := Real.sqrt (∑ i : Fin N, x i ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
        refine ⟨s⁻¹ • x, ?_⟩
        dsimp only [S]
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt hsq_pos.le, inv_mul_cancel₀ hsq_pos.ne']
      have hS_compact : IsCompact S := by
        have hclosed : IsClosed S :=
          isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
        have hbdd : Bornology.IsBounded S := by
          rw [Metric.isBounded_iff_subset_closedBall 0]
          refine ⟨1, fun y hy => ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          rw [Real.norm_eq_abs]
          have hle : y i ^ 2 ≤ 1 := by
            have := Finset.single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            linarith [show (∑ j : Fin N, y j ^ 2) = 1 from hy]
          nlinarith [sq_abs (y i), abs_nonneg (y i)]
        exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
      have hq_cont : Continuous (quartic A) := by
        unfold quartic
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
            ((((continuous_const.mul (continuous_apply i)).mul (continuous_apply j)).mul
              (continuous_apply k)).mul (continuous_apply l))
      obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hS_compact.exists_isMinOn hS_ne hq_cont.continuousOn
      let r : ℝ := quartic A y₀
      have hr_eig : IsRealUnitEigenvalue A r := by
        refine ⟨y₀, hy₀_mem, fun m => ?_⟩
        -- Minimize g(t) = quartic A (y₀ + t • e_m) / (∑ i, (y₀ i + t * e_m i) ^ 2) ^ 2 at t = 0
        let v : Fin N → ℝ := Pi.single m 1
        let num : ℝ → ℝ := fun t => quartic A (y₀ + t • v)
        let den : ℝ → ℝ := fun t => (∑ i : Fin N, (y₀ i + t * v i) ^ 2) ^ 2
        let g : ℝ → ℝ := fun t => num t / den t
        have hden0 : den 0 = 1 := by
          dsimp only [den]
          simp [show (∑ i : Fin N, y₀ i ^ 2) = 1 from hy₀_mem]
        have hden_pos_near : ∀ᶠ t in nhds (0 : ℝ), 0 < ∑ i : Fin N, (y₀ i + t * v i) ^ 2 := by
          have hcont : Continuous (fun t : ℝ => ∑ i : Fin N, (y₀ i + t * v i) ^ 2) :=
            continuous_finsetSum _ fun i _ => (continuous_const.add (continuous_id.mul continuous_const)).pow 2
          have h0 : (0 : ℝ) < ∑ i : Fin N, (y₀ i + 0 * v i) ^ 2 := by
            simp [show (∑ i : Fin N, y₀ i ^ 2) = 1 from hy₀_mem]
          exact hcont.continuousAt.eventually (Ioi_mem_nhds h0)
        have hmin_g : IsLocalMin g 0 := by
          filter_upwards [hden_pos_near] with t ht
          dsimp only [g]
          rw [hden0, div_one]
          dsimp only [num, den]
          simp only [zero_smul, add_zero]
          let s : ℝ := Real.sqrt (∑ i : Fin N, (y₀ i + t * v i) ^ 2)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
          let z : Fin N → ℝ := s⁻¹ • (y₀ + t • v)
          have hz_mem : z ∈ S := by
            dsimp only [S, z]
            simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_pow,
              ← Finset.mul_sum]
            rw [inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
          have hqz : quartic A y₀ ≤ quartic A z := hy₀_min hz_mem
          have hqz_eq : quartic A z = quartic A (y₀ + t • v) / (∑ i : Fin N, (y₀ i + t * v i) ^ 2) ^ 2 := by
            dsimp only [z]
            rw [quartic_smul, inv_pow, div_eq_inv_mul]
            congr 2
            have h4 : s ^ 4 = (s ^ 2) ^ 2 := by ring
            rw [h4, Real.sq_sqrt ht.le]
          rw [← hqz_eq]
          exact hqz
        have hnum_deriv : HasDerivAt num (4 * ∑ j, ∑ k, ∑ l, A m j k l * y₀ j * y₀ k * y₀ l) 0 := by
          have h := hasDerivAt_quartic_line hsym y₀ v
          convert h using 1
          congr 1
          simp [v, Pi.single_apply]
        have hden_deriv : HasDerivAt den (4 * y₀ m) 0 := by
          have hinner : HasDerivAt (fun t : ℝ => ∑ i : Fin N, (y₀ i + t * v i) ^ 2) (2 * y₀ m) 0 := by
            have hterm : ∀ i : Fin N, HasDerivAt (fun t : ℝ => (y₀ i + t * v i) ^ 2) (2 * y₀ i * v i) 0 := fun i => by
              have h1 : HasDerivAt (fun t : ℝ => y₀ i + t * v i) (v i) 0 := by
                have := ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y₀ i)
                exact this.congr_deriv (by simp)
              exact (h1.pow 2).congr_deriv (by simp)
            have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
            exact hsum_d.congr_deriv (by simp [v, Pi.single_apply])
          have hp := hinner.pow 2
          exact hp.congr_deriv (by
            simp only [zero_mul, add_zero, show (∑ i : Fin N, y₀ i ^ 2) = 1 from hy₀_mem]
            ring)
        have hg_deriv : HasDerivAt g
            (4 * (∑ j, ∑ k, ∑ l, A m j k l * y₀ j * y₀ k * y₀ l) - r * (4 * y₀ m)) 0 := by
          have h := hnum_deriv.fun_div hden_deriv (by rw [hden0]; norm_num)
          refine h.congr_deriv ?_
          have hnum0 : num 0 = r := by simp [num, r]
          rw [hden0, hnum0]
          ring
        have hzero : 4 * (∑ j, ∑ k, ∑ l, A m j k l * y₀ j * y₀ k * y₀ l) - r * (4 * y₀ m) = 0 :=
          hmin_g.hasDerivAt_eq_zero hg_deriv
        linarith
      have hr_nn : 0 ≤ r := heig r hr_eig
      -- Scale x to unit sphere
      let s : ℝ := Real.sqrt (∑ i : Fin N, x i ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
      let u : Fin N → ℝ := s⁻¹ • x
      have hu_mem : u ∈ S := by
        dsimp only [S, u]
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt hsq_pos.le, inv_mul_cancel₀ hsq_pos.ne']
      have hx_eq : x = s • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      rw [hx_eq, quartic_smul]
      exact mul_nonneg (pow_nonneg hs_pos.le 4) (hr_nn.trans (hy₀_min hu_mem))

end OMA.P_mo_17712

theorem OMA.solution : type_of% @OMA.S_mo_17712.main :=
  OMA.P_mo_17712.solution
