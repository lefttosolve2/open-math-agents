import OMAStatements.S_mo_117420
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Disproof of mo-117420

Refutes `OMA.S_mo_117420.main` using the punctured plane `U = {z : ℂ | z ≠ 0}`,
symplectic weight `f z = (z.re ^ 2 + z.im ^ 2)⁻¹`, circle rotation `ρ t z = exp (t * I) * z`,
proper moment map `μ z = -(1 / 2) * log (z.re ^ 2 + z.im ^ 2)`, and basepoint `x = 1`.
Any homotopy `H` of the unit circle loop to `1` in `U` yields `Re(H q / H p) > 0` on a
sufficiently fine `N × N` grid by uniform continuity and positive compactness lower bound;
summing `Complex.arg (H q / H p)` around every grid cell gives `0` per cell while the
telescoping boundary sum evaluates to `2π`, contradiction.
-/

namespace OMA.Proof.mo_117420

open OMA.S_mo_117420 Set Complex

private lemma arg_inv_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    Complex.arg u⁻¹ = -Complex.arg u := by
  have hpi : Complex.arg u ≠ Real.pi := by
    have habs : |Complex.arg u| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
    linarith [Real.pi_pos, abs_lt.mp habs]
  rw [Complex.arg_inv, if_neg hpi]

private lemma arg_pos_re_bound {u v : ℂ} (hu : u ≠ 0) (_hv : v ≠ 0)
    (hclose : ‖v - u‖ < ‖u‖) :
    0 < (v / u).re ∧ |Complex.arg (v / u)| < Real.pi / 2 := by
  have hnorm : ‖v / u - 1‖ < 1 := by
    rw [show v / u - 1 = (v - u) / u by field_simp [hu], norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hu)).mpr hclose
  have hre_sub : |(v / u - 1).re| ≤ ‖v / u - 1‖ := Complex.abs_re_le_norm _
  have hre : 0 < (v / u).re := by
    have h1 : (v / u - 1).re = (v / u).re - 1 := by simp
    linarith [(abs_lt.mp (lt_of_le_of_lt hre_sub hnorm)).1]
  exact ⟨hre, Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩

private lemma arg_quad_zero {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : 0 < (b / a).re) (h2 : 0 < (c / b).re) (h3 : 0 < (d / c).re) (h4 : 0 < (a / d).re) :
    Complex.arg (b / a) + Complex.arg (c / b) + Complex.arg (d / c) + Complex.arg (a / d) = 0 := by
  set u1 := b / a
  set u2 := c / b
  set u3 := d / c
  set u4 := a / d
  have hu1 : u1 ≠ 0 := div_ne_zero hb ha
  have hu2 : u2 ≠ 0 := div_ne_zero hc hb
  have hu3 : u3 ≠ 0 := div_ne_zero hd hc
  have hu4 : u4 ≠ 0 := div_ne_zero ha hd
  have hb1 : |Complex.arg u1| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1)
  have hb2 : |Complex.arg u2| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2)
  have hb3 : |Complex.arg u3| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h3)
  have hb4 : |Complex.arg u4| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h4)
  let S := Complex.arg u1 + Complex.arg u2 + Complex.arg u3 + Complex.arg u4
  have hS_bound : |S| < 2 * Real.pi := by
    have h12 := abs_add_le (Complex.arg u1) (Complex.arg u2)
    have h34 := abs_add_le (Complex.arg u3) (Complex.arg u4)
    have h1234 : |S| ≤ |Complex.arg u1 + Complex.arg u2| + |Complex.arg u3 + Complex.arg u4| := by
      simpa [S, add_assoc] using
        abs_add_le (Complex.arg u1 + Complex.arg u2) (Complex.arg u3 + Complex.arg u4)
    linarith
  have hexp_u : ∀ z : ℂ, z ≠ 0 → Complex.exp (Complex.arg z * Complex.I) = z / (‖z‖ : ℂ) := by
    intro z hz
    have h := Complex.norm_mul_exp_arg_mul_I z
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    calc
      Complex.exp (Complex.arg z * Complex.I)
          = ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) / (‖z‖ : ℂ) := by
              field_simp [hnz]
      _ = z / (‖z‖ : ℂ) := by rw [h]
  have hprod_one : u1 * u2 * u3 * u4 = 1 := by
    dsimp [u1, u2, u3, u4]
    field_simp [ha, hb, hc, hd]
  have hnorm_one : (‖u1‖ : ℂ) * (‖u2‖ : ℂ) * (‖u3‖ : ℂ) * (‖u4‖ : ℂ) = 1 := by
    norm_cast
    rw [← norm_mul, ← norm_mul, ← norm_mul, hprod_one, norm_one]
  have hexp_one : Complex.exp (S * Complex.I) = 1 := by
    have hadd : S * Complex.I = Complex.arg u1 * Complex.I + Complex.arg u2 * Complex.I +
        Complex.arg u3 * Complex.I + Complex.arg u4 * Complex.I := by
      dsimp [S]; push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      hexp_u u1 hu1, hexp_u u2 hu2, hexp_u u3 hu3, hexp_u u4 hu4]
    calc
      (u1 / (‖u1‖ : ℂ)) * (u2 / (‖u2‖ : ℂ)) * (u3 / (‖u3‖ : ℂ)) * (u4 / (‖u4‖ : ℂ))
          = (u1 * u2 * u3 * u4) / ((‖u1‖ : ℂ) * (‖u2‖ : ℂ) * (‖u3‖ : ℂ) * (‖u4‖ : ℂ)) := by ring
      _ = 1 / 1 := by rw [hprod_one, hnorm_one]
      _ = 1 := by norm_num
  rw [Complex.exp_eq_one_iff] at hexp_one
  rcases hexp_one with ⟨k, hk⟩
  have hSr : S = k * (2 * Real.pi) := by
    have h1 := congrArg (fun z : ℂ => z / Complex.I) hk
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero] at h1
    have h2 := congrArg Complex.re h1
    simpa [S] using h2
  have hk0 : k = 0 := by
    rw [hSr] at hS_bound
    rcases (abs_lt.mp hS_bound) with ⟨hl, hr⟩
    have hpi : 0 < 2 * Real.pi := by positivity
    have hkl : (-1 : ℝ) < k := by nlinarith
    have hkr : (k : ℝ) < 1 := by nlinarith
    have hki : (-1 : ℤ) < k := by exact_mod_cast hkl
    have hki2 : k < (1 : ℤ) := by exact_mod_cast hkr
    omega
  change S = 0
  rw [hSr, hk0]
  simp

private lemma nz_normSq_pos {z : ℂ} (hz : z ≠ 0) : 0 < z.re ^ 2 + z.im ^ 2 := by
  by_contra h
  have hle : z.re ^ 2 + z.im ^ 2 ≤ 0 := le_of_not_gt h
  have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact hz (Complex.ext hre him)

private lemma sum_grid_telescope (N : ℕ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (a i j + b (i + 1) j - a i (j + 1) - b i j) =
      (∑ i ∈ Finset.range N, a i 0) - (∑ i ∈ Finset.range N, a i N) +
        (∑ j ∈ Finset.range N, b N j) - (∑ j ∈ Finset.range N, b 0 j) := by
  have h1 : ∀ i, ∑ j ∈ Finset.range N, (a i j - a i (j + 1)) = a i 0 - a i N := by
    intro i
    simpa using Finset.sum_range_sub' (fun j => a i j) N
  have h2 : ∀ j, ∑ i ∈ Finset.range N, (b (i + 1) j - b i j) = b N j - b 0 j := by
    intro j
    exact Finset.sum_range_sub (fun i => b i j) N
  calc
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (a i j + b (i + 1) j - a i (j + 1) - b i j)
        = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (a i j - a i (j + 1))) +
          (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, (b (i + 1) j - b i j)) := by
            rw [Finset.sum_comm (s := Finset.range N) (t := Finset.range N)
              (f := fun j i => b (i + 1) j - b i j)]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    _ = (∑ i ∈ Finset.range N, (a i 0 - a i N)) +
          (∑ j ∈ Finset.range N, (b N j - b 0 j)) := by
            simp_rw [h1, h2]
    _ = (∑ i ∈ Finset.range N, a i 0) - (∑ i ∈ Finset.range N, a i N) +
          (∑ j ∈ Finset.range N, b N j) - (∑ j ∈ Finset.range N, b 0 j) := by
            simp only [Finset.sum_sub_distrib]
            ring

private lemma arg_exp_mul_I_of_mem {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hre : 0 < z.re := by
    have : z.re = Real.cos θ := by dsimp [z]; exact Complex.exp_ofReal_mul_I_re θ
    rw [this]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have harg_b : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hexp : Complex.exp (((Complex.arg z - θ : ℝ) : ℂ) * Complex.I) = 1 := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul] at h1
    rw [ofReal_sub, sub_mul, Complex.exp_sub, h1]
    exact div_self (Complex.exp_ne_zero _)
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hdiff : Complex.arg z - θ = k * (2 * Real.pi) := by
    have h1 := congrArg (fun w : ℂ => w / Complex.I) hk
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero] at h1
    have h2 := congrArg Complex.re h1
    simpa using h2
  have hbd : |Complex.arg z - θ| < Real.pi := by
    have := abs_sub_le (Complex.arg z) 0 θ
    rw [sub_zero, zero_sub, abs_neg, abs_of_pos h0] at this
    linarith [abs_lt.mp harg_b]
  have hk0 : k = 0 := by
    rw [hdiff] at hbd
    have hp : 0 < Real.pi := Real.pi_pos
    have hbd' := abs_lt.mp hbd
    have h1 : (-1 : ℝ) < k := by nlinarith [hbd'.1]
    have h2 : (k : ℝ) < 1 := by nlinarith [hbd'.2]
    have h1i : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2i : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hdiff
  change Complex.arg z = θ
  linarith

end OMA.Proof.mo_117420

open OMA.Proof.mo_117420 OMA.S_mo_117420 Set Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117420.main) := by
  intro hmain
  let U : Set ℂ := {z : ℂ | z ≠ 0}
  have hU : IsOpen U := isOpen_ne
  let f : ℂ → ℝ := fun z => (z.re ^ 2 + z.im ^ 2)⁻¹
  have hf_smooth : ContDiffOn ℝ ⊤ f U := by
    refine ContDiffOn.inv ?_ (fun z hz => (nz_normSq_pos hz).ne')
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2) |>.contDiffOn
  have hf_pos : ∀ z ∈ U, 0 < f z := fun z hz => inv_pos.mpr (nz_normSq_pos hz)
  let ρ : ℝ → ℂ → ℂ := fun t z => Complex.exp ((t : ℂ) * Complex.I) * z
  have hρ : IsCircleAction U ρ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z _; simp [ρ]
    · intro s t z _; dsimp [ρ]; rw [ofReal_add, add_mul, Complex.exp_add, mul_assoc]
    · intro z _
      dsimp [ρ]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [h2pi, Complex.exp_two_pi_mul_I, one_mul]
    · intro t z hz; exact mul_ne_zero (Complex.exp_ne_zero _) hz
    · have h1 : ContDiff ℝ ⊤ (fun q : ℝ × ℂ => Complex.exp ((q.1 : ℂ) * Complex.I) * q.2) := by
        have hre : ContDiff ℝ ⊤ (fun q : ℝ × ℂ => (q.1 : ℂ) * Complex.I) :=
          (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
        exact hre.cexp.mul contDiff_snd
      exact h1.contDiffOn
  let μ : ℂ → ℝ := fun z => -(1 / 2 : ℝ) * Real.log (z.re ^ 2 + z.im ^ 2)
  have hderiv_ρ : ∀ z : ℂ, deriv (fun t : ℝ => ρ t z) 0 = Complex.I * z := by
    intro z
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have he := (ht.cexp.mul_const z)
    simpa [ρ] using he.deriv
  have hμ : IsHamiltonianProper U f ρ μ := by
    refine ⟨?_, ?_, ?_⟩
    · have hg : ContDiffOn ℝ ⊤ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) U :=
        ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffOn
      exact contDiffOn_const.mul (hg.log (fun z hz => (nz_normSq_pos hz).ne'))
    · intro z hz v
      have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
      have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
      have hg := (hre.pow 2).add (him.pow 2)
      have hlog := (Real.hasDerivAt_log (nz_normSq_pos hz).ne').comp_hasFDerivAt z hg
      have hmu := hlog.const_mul (-(1 / 2 : ℝ))
      have hfd := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hmu.fderiv
      simp only [add_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat] at hfd
      change (fderiv ℝ (fun y => -(1 / 2) * (Real.log ∘ ((fun x => x.re ^ 2) + fun x => x.im ^ 2)) y) z) v = _
      rw [hfd, hderiv_ρ z]
      have hre_I : (Complex.I * z).re = -z.im := by simp
      have him_I : (Complex.I * z).im = z.re := by simp
      rw [hre_I, him_I]
      dsimp [f]
      have hpos : z.re ^ 2 + z.im ^ 2 ≠ 0 := (nz_normSq_pos hz).ne'
      field_simp [hpos]
      ring
    · intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      let T : Set ℂ := {z : ℂ | Real.exp (-2 * R) ≤ z.re ^ 2 + z.im ^ 2 ∧
        z.re ^ 2 + z.im ^ 2 ≤ Real.exp (2 * R)}
      have hT_closed : IsClosed T := by
        have hc : Continuous (fun z : ℂ => z.re ^ 2 + z.im ^ 2) :=
          (Complex.reCLM.continuous.pow 2).add (Complex.imCLM.continuous.pow 2)
        exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
      have hT_bdd : Bornology.IsBounded T := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨Real.sqrt (Real.exp (2 * R)), fun z hz => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        exact (Real.le_sqrt_of_sq_le (by rw [hns]; exact hz.2))
      have hT_comp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
      have hsub : {z | z ∈ U ∧ μ z ∈ K} ⊆ T := by
        intro z ⟨hzU, hzK⟩
        have hdist := hR hzK
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hdist
        have habs := abs_le.mp hdist
        have hpos : 0 < z.re ^ 2 + z.im ^ 2 := nz_normSq_pos hzU
        have h1 : -2 * R ≤ Real.log (z.re ^ 2 + z.im ^ 2) := by dsimp [μ] at habs; linarith
        have h2 : Real.log (z.re ^ 2 + z.im ^ 2) ≤ 2 * R := by dsimp [μ] at habs; linarith
        exact ⟨by simpa [Real.exp_le_exp, Real.exp_log hpos] using Real.exp_le_exp.mpr h1,
               by simpa [Real.exp_le_exp, Real.exp_log hpos] using Real.exp_le_exp.mpr h2⟩
      have hTU : T ⊆ U := fun z hz => by
        intro h0
        have hpos : 0 < Real.exp (-2 * R) := Real.exp_pos _
        have hle : Real.exp (-2 * R) ≤ 0 := by simpa [h0] using hz.1
        linarith
      have hμ_cont : ContinuousOn μ T := by
        have hc : Continuous (fun z : ℂ => z.re ^ 2 + z.im ^ 2) :=
          (Complex.reCLM.continuous.pow 2).add (Complex.imCLM.continuous.pow 2)
        refine continuousOn_const.mul (ContinuousOn.log hc.continuousOn fun z hz => ?_)
        exact (nz_normSq_pos (hTU hz)).ne'
      have hEq : {z | z ∈ U ∧ μ z ∈ K} = T ∩ μ ⁻¹' K := by
        ext z
        constructor
        · intro hz; exact ⟨hsub hz, hz.2⟩
        · intro ⟨hzT, hzK⟩; exact ⟨hTU hzT, hzK⟩
      have hEq2 : T ∩ μ ⁻¹' K = T ∩ (T ∩ μ ⁻¹' K) := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
      rw [hEq, hEq2]
      exact hT_comp.inter_right (hμ_cont.preimage_isClosed_of_isClosed hT_closed hK.isClosed)
  obtain ⟨H, hHcont, hHmap, hH0, hH1, hHbnd⟩ :=
    hmain U hU f hf_smooth hf_pos ρ hρ μ hμ 1 (by simp [U])
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, 0), by simp [S]⟩
  have hnorm_cont : ContinuousOn (fun p : ℝ × ℝ => ‖H p‖) S := hHcont.norm
  obtain ⟨p0, hp0_mem, hp0_min⟩ := hS_comp.exists_isMinOn hS_ne hnorm_cont
  let δ : ℝ := ‖H p0‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hHmap hp0_mem)
  have hunif := hS_comp.uniformContinuousOn_of_continuous hHcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη_pos, hη⟩ := hunif δ hδ
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (5 : ℝ) (2 / η))
  have hN5 : 5 ≤ N := by
    have : (5 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_step : 1 / (N : ℝ) < η := by
    have h2 : 2 / η < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have hlt2 : 2 / (N : ℝ) < η := (div_lt_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ hη_pos).mp h2])
    have h12 : 1 / (N : ℝ) < 2 / (N : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hN_pos]
      norm_num
    linarith
  let pt : ℕ → ℕ → ℝ × ℝ := fun i j => ((i : ℝ) / N, (j : ℝ) / N)
  have hpt_mem : ∀ i j, i ≤ N → j ≤ N → pt i j ∈ S := fun i j hi hj => by
    refine ⟨⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) hN_pos.le⟩,
            ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hN_pos.le⟩⟩
  have hpt_nz : ∀ i j, i ≤ N → j ≤ N → H (pt i j) ≠ 0 :=
    fun i j hi hj => hHmap (hpt_mem i j hi hj)
  have hre_step : ∀ p q, p ∈ S → q ∈ S → dist p q < η →
      0 < (H q / H p).re := by
    intro p q hp hq hpq
    have hnorm : ‖H q - H p‖ < δ := by
      simpa [dist_eq_norm] using hη q hq p hp (by simpa [dist_comm] using hpq)
    have hmin : δ ≤ ‖H p‖ := hp0_min hp
    exact (arg_pos_re_bound (hHmap hp) (hHmap hq) (lt_of_lt_of_le hnorm hmin)).1
  have hdist_h : ∀ i j, dist (pt (i + 1) j) (pt i j) < η := fun i j => by
    have hd : dist (pt (i + 1) j) (pt i j) = 1 / (N : ℝ) := by
      simp only [pt, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hsub : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / N := by push_cast; ring
      rw [hsub, abs_of_pos (by positivity), max_eq_left (by positivity)]
    rw [hd]; exact hN_step
  have hdist_v : ∀ i j, dist (pt i (j + 1)) (pt i j) < η := fun i j => by
    have hd : dist (pt i (j + 1)) (pt i j) = 1 / (N : ℝ) := by
      simp only [pt, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hsub : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by push_cast; ring
      rw [hsub, abs_of_pos (by positivity), max_eq_right (by positivity)]
    rw [hd]; exact hN_step
  let a : ℕ → ℕ → ℝ := fun i j => Complex.arg (H (pt (i + 1) j) / H (pt i j))
  let b : ℕ → ℕ → ℝ := fun i j => Complex.arg (H (pt i (j + 1)) / H (pt i j))
  have hcell : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      a i j + b (i + 1) j - a i (j + 1) - b i j = 0 := by
    intro i hi j hj
    have hiN : i < N := Finset.mem_range.mp hi
    have hjN : j < N := Finset.mem_range.mp hj
    have h1 := hre_step (pt i j) (pt (i + 1) j) (hpt_mem i j hiN.le hjN.le)
      (hpt_mem (i + 1) j hiN hjN.le) (by simpa [dist_comm] using hdist_h i j)
    have h2 := hre_step (pt (i + 1) j) (pt (i + 1) (j + 1)) (hpt_mem (i + 1) j hiN hjN.le)
      (hpt_mem (i + 1) (j + 1) hiN hjN) (by simpa [dist_comm] using hdist_v (i + 1) j)
    have h3re := hre_step (pt i (j + 1)) (pt (i + 1) (j + 1)) (hpt_mem i (j + 1) hiN.le hjN)
      (hpt_mem (i + 1) (j + 1) hiN hjN) (by simpa [dist_comm] using hdist_h i (j + 1))
    have h4re := hre_step (pt i j) (pt i (j + 1)) (hpt_mem i j hiN.le hjN.le)
      (hpt_mem i (j + 1) hiN.le hjN) (by simpa [dist_comm] using hdist_v i j)
    have h3 : 0 < (H (pt i (j + 1)) / H (pt (i + 1) (j + 1))).re := by
      have := hre_step (pt (i + 1) (j + 1)) (pt i (j + 1)) (hpt_mem (i + 1) (j + 1) hiN hjN)
        (hpt_mem i (j + 1) hiN.le hjN) (hdist_h i (j + 1))
      exact this
    have h4 : 0 < (H (pt i j) / H (pt i (j + 1))).re :=
      hre_step (pt i (j + 1)) (pt i j) (hpt_mem i (j + 1) hiN.le hjN)
        (hpt_mem i j hiN.le hjN.le) (hdist_v i j)
    have hinv3 : Complex.arg (H (pt i (j + 1)) / H (pt (i + 1) (j + 1))) = -a i (j + 1) := by
      dsimp [a]
      rw [← inv_div (H (pt (i + 1) (j + 1))) (H (pt i (j + 1)))]
      exact arg_inv_of_re_pos h3re
    have hinv4 : Complex.arg (H (pt i j) / H (pt i (j + 1))) = -b i j := by
      dsimp [b]
      rw [← inv_div (H (pt i (j + 1))) (H (pt i j))]
      exact arg_inv_of_re_pos h4re
    have hq := arg_quad_zero (hpt_nz i j hiN.le hjN.le) (hpt_nz (i + 1) j hiN hjN.le)
      (hpt_nz (i + 1) (j + 1) hiN hjN) (hpt_nz i (j + 1) hiN.le hjN) h1 h2 h3 h4
    rw [hinv3, hinv4] at hq
    linarith
  have hsum_zero : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (a i j + b (i + 1) j - a i (j + 1) - b i j) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => hcell i hi j hj
  rw [sum_grid_telescope] at hsum_zero
  have ha0 : ∀ i ∈ Finset.range N, a i 0 = 0 := fun i hi => by
    have hiN : i < N := Finset.mem_range.mp hi
    have hb1 := (hHbnd ((i : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hiN.le) hN_pos.le⟩).1
    have hb2 := (hHbnd (((i + 1 : ℕ) : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hiN) hN_pos.le⟩).1
    have hpt1 : pt i 0 = ((i : ℝ) / N, 0) := by simp [pt]
    have hpt2 : pt (i + 1) 0 = (((i + 1 : ℕ) : ℝ) / N, 0) := by simp [pt]
    dsimp [a]
    rw [hpt1, hpt2, hb1, hb2, div_one, Complex.arg_one]
  have haN : ∀ i ∈ Finset.range N, a i N = 0 := fun i hi => by
    have hiN : i < N := Finset.mem_range.mp hi
    have hb1 := (hHbnd ((i : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hiN.le) hN_pos.le⟩).2
    have hb2 := (hHbnd (((i + 1 : ℕ) : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hiN) hN_pos.le⟩).2
    have hpt1 : pt i N = ((i : ℝ) / N, 1) := by simp [pt, div_self hN_pos.ne']
    have hpt2 : pt (i + 1) N = (((i + 1 : ℕ) : ℝ) / N, 1) := by simp [pt, div_self hN_pos.ne']
    dsimp [a]
    rw [hpt1, hpt2, hb1, hb2, div_one, Complex.arg_one]
  have hbN : ∀ j ∈ Finset.range N, b N j = 0 := fun j hj => by
    have hjN : j < N := Finset.mem_range.mp hj
    have hb1 := hH1 ((j : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hjN.le) hN_pos.le⟩
    have hb2 := hH1 (((j + 1 : ℕ) : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hjN) hN_pos.le⟩
    have hpt1 : pt N j = (1, (j : ℝ) / N) := by simp [pt, div_self hN_pos.ne']
    have hpt2 : pt N (j + 1) = (1, ((j + 1 : ℕ) : ℝ) / N) := by simp [pt, div_self hN_pos.ne']
    dsimp [b]
    rw [hpt1, hpt2, hb1, hb2, div_one, Complex.arg_one]
  have hb0 : ∀ j ∈ Finset.range N, b 0 j = 2 * Real.pi / N := fun j hj => by
    have hjN : j < N := Finset.mem_range.mp hj
    have hb1 := hH0 ((j : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hjN.le) hN_pos.le⟩
    have hb2 := hH0 (((j + 1 : ℕ) : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hjN) hN_pos.le⟩
    have hpt1 : pt 0 j = (0, (j : ℝ) / N) := by simp [pt]
    have hpt2 : pt 0 (j + 1) = (0, ((j + 1 : ℕ) : ℝ) / N) := by simp [pt]
    dsimp [b]
    rw [hpt1, hpt2, hb1, hb2]
    dsimp [ρ]
    simp only [mul_one, ← Complex.exp_sub]
    have hexp : (((2 * Real.pi * (((j + 1 : ℕ) : ℝ) / N) : ℝ) : ℂ) * Complex.I -
        ((2 * Real.pi * ((j : ℝ) / N) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp]
    refine arg_exp_mul_I_of_mem (by positivity) ?_
    have h5 : (5 : ℝ) ≤ N := by exact_mod_cast hN5
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [Finset.sum_eq_zero ha0, Finset.sum_eq_zero haN, Finset.sum_eq_zero hbN] at hsum_zero
  simp only [sub_zero, zero_add, zero_sub] at hsum_zero
  have hsum_b0 : ∑ j ∈ Finset.range N, b 0 j = 2 * Real.pi := by
    rw [Finset.sum_congr rfl hb0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  rw [hsum_b0] at hsum_zero
  linarith [Real.pi_pos]

