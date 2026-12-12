import OMAStatements.S_mo_379999
import Mathlib


open Complex Filter Topology
open scoped UpperHalfPlane ModularForm MatrixGroups OnePoint Manifold Pointwise

open OMA.S_mo_379999

lemma mo_sin_eq (x : ℂ) : sin x = (exp (x * I) - exp (-x * I)) / (2 * I) := by
  rw [Complex.sin]
  field_simp
  ring_nf
  rw [pow_two, Complex.I_mul_I]
  ring

lemma mo_sigmaOdd_add (k n : ℕ) :
    sigmaOdd k n + (if Even n then 2 ^ k * (∑ d ∈ (n / 2).divisors, d ^ k) else 0)
      = ∑ d ∈ n.divisors, d ^ k := by
  have hsplit : sigmaOdd k n + ∑ d ∈ n.divisors.filter Even, d ^ k
      = ∑ d ∈ n.divisors, d ^ k := by
    have h := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => Odd d)
      (fun d => d ^ k)
    have hnot : n.divisors.filter (fun d => ¬ Odd d) = n.divisors.filter Even := by
      apply Finset.filter_congr
      intro d _
      simp only [Nat.even_iff, Nat.odd_iff]
      omega
    rw [hnot] at h
    simp only [sigmaOdd]
    omega
  rw [← hsplit]
  congr 1
  by_cases hn : Even n
  · rw [if_pos hn]
    obtain ⟨m, hm⟩ := hn
    have hnm : n / 2 = m := by omega
    have hn2 : n = 2 * m := by omega
    rw [hnm, hn2, Finset.mul_sum]
    apply Finset.sum_bij (fun e _ => 2 * e)
    · intro e he
      rw [Nat.mem_divisors] at he
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, by omega⟩, ⟨e, by ring⟩⟩
      exact mul_dvd_mul_left 2 he.1
    · intro e _ e' _ h
      exact Nat.mul_left_cancel (by norm_num) h
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨h1, h2⟩, t, ht⟩ := hd
      refine ⟨t, ?_, by omega⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      obtain ⟨s, hs⟩ := h1
      use s
      have h2 : 2 * m = 2 * (t * s) := by
        rw [hs, ht]
        ring
      exact Nat.mul_left_cancel (by norm_num) h2
    · intro e _
      rw [mul_pow]
  · rw [if_neg hn]
    have hempty : n.divisors.filter Even = ∅ := by
      rw [Finset.filter_false_of_mem]
      intro d hd
      rw [Nat.mem_divisors] at hd
      intro hdvd
      obtain ⟨t, ht⟩ := hd.1
      obtain ⟨s, hs⟩ := hdvd
      apply hn
      use s * t
      rw [ht, hs]
      ring
    rw [hempty, Finset.sum_empty]

lemma mo_inv_sin (w : ℍ) (n : ℕ+) :
    (sin (Real.pi * (w : ℂ) * (n : ℂ)))⁻¹
      = (-2 * I) * ∑' m : ℕ, (exp ((Real.pi * (w : ℂ) * (n : ℂ)) * I)) ^ (2 * m + 1) := by
  set x : ℂ := Real.pi * (w : ℂ) * (n : ℂ) with hx
  set a : ℂ := exp (x * I) with ha
  have ha0 : a ≠ 0 := exp_ne_zero _
  have hxIm : (0:ℝ) < x.im := by
    have hxeq : x.im = Real.pi * ((n : ℕ) : ℝ) * w.im := by
      simp [hx, Complex.mul_im, UpperHalfPlane.coe_im]
      ring
    rw [hxeq]
    exact mul_pos (mul_pos Real.pi_pos (by exact_mod_cast n.pos)) (UpperHalfPlane.im_pos w)
  have hanorm : ‖a‖ < 1 := by
    rw [ha, Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have hre : (x * I).re = -x.im := by simp
    rw [hre]
    linarith
  have ha2norm : ‖a ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg a) hanorm (by norm_num)
  have ha2ne : (1 : ℂ) - a ^ 2 ≠ 0 := by
    intro h
    have h1 : a ^ 2 = 1 := by linear_combination -h
    have : ‖a ^ 2‖ = 1 := by rw [h1]; simp
    linarith
  have hdiffne : a - a⁻¹ ≠ 0 := by
    intro h
    have h1 : a ^ 2 = 1 := by
      have h2 := congrArg (fun y => y * a) h
      simp only [sub_mul, zero_mul] at h2
      rw [inv_mul_cancel₀ ha0] at h2
      linear_combination h2
    have : ‖a ^ 2‖ = 1 := by rw [h1]; simp
    linarith
  have hseries : ∑' m : ℕ, a ^ (2 * m + 1) = a * (1 - a ^ 2)⁻¹ := by
    have hterm : ∀ m : ℕ, a ^ (2 * m + 1) = a * (a ^ 2) ^ m := by
      intro m
      rw [pow_succ, ← pow_mul]
      ring
    rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one ha2norm]
  have hsin : sin x = (a - a⁻¹) / (2 * I) := by
    rw [mo_sin_eq]
    congr 1
    rw [ha]
    have heneg : exp (-x * I) = (exp (x * I))⁻¹ := by
      rw [show (-x * I) = -(x * I) by ring, exp_neg]
    rw [heneg]
  have ha2ne' : (-1 + a ^ 2 : ℂ) ≠ 0 := by
    intro h
    apply ha2ne
    linear_combination -h
  rw [hsin, hseries]
  rw [inv_div, div_eq_iff hdiffne]
  field_simp [ha0, ha2ne, ha2ne']
  ring

set_option maxHeartbeats 1600000 in
lemma mo_prod_summable_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ+ × ℕ => r ^ (p.1 : ℕ) * (r ^ 2) ^ p.2) := by
  have hr2 : r ^ 2 < 1 := by
    have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hr1.le hr1 hr0 (by norm_num)
    simpa [pow_two] using h
  have hgeom2 : Summable fun m : ℕ => (r ^ 2) ^ m :=
    summable_geometric_of_lt_one (by positivity) hr2
  have houter : Summable fun n : ℕ+ => r ^ (n : ℕ) := by
    have hnat : Summable fun n : ℕ => r ^ n :=
      summable_geometric_of_lt_one hr0 hr1
    exact hnat.subtype _
  have heq2 : ∀ n : ℕ+, (∑' m : ℕ, r ^ (n : ℕ) * (r ^ 2) ^ m)
      = (∑' m : ℕ, (r ^ 2) ^ m) * r ^ (n : ℕ) := by
    intro n
    rw [tsum_mul_left]
    ring
  apply (summable_prod_of_nonneg (f := fun p : ℕ+ × ℕ => r ^ (p.1 : ℕ) * (r ^ 2) ^ p.2)
    (fun p => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (pow_nonneg hr0 _) _))).mpr
  constructor
  · intro n
    exact hgeom2.mul_left (r ^ (n : ℕ))
  · exact (houter.mul_left (∑' m : ℕ, (r ^ 2) ^ m)).congr (fun n => (heq2 n).symm)

lemma mo_fk_qexp (k : ℕ) (z : ℍ) :
    fk k (shift z) / (2 * I)
      = ∑' n : ℕ+, ((sigmaOdd k (n : ℕ) : ℂ) / (n : ℂ) ^ k) *
          exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ) := by
  set q : ℂ := exp (2 * Real.pi * I * (z : ℂ)) with hq
  set U : ℕ+ × ℕ → ℂ := fun p => ((p.1 : ℂ) ^ k)⁻¹ * q ^ ((p.1 : ℕ) * (2 * p.2 + 1)) with hU
  have hr : ‖q‖ < 1 := by
    rw [hq]
    exact UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hr0 : (0:ℝ) ≤ ‖q‖ := norm_nonneg _
  have hUbound : ∀ p : ℕ+ × ℕ, ‖U p‖ ≤ ‖q‖ ^ (p.1 : ℕ) * (‖q‖ ^ 2) ^ p.2 := by
    intro p
    obtain ⟨n, m⟩ := p
    have hn1 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hcoef : ‖((n : ℂ) ^ k)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_pow, Complex.norm_natCast]
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ hn1
    have hexp : (n : ℕ) ≤ (n : ℕ) * (2 * m + 1) := by
      calc (n : ℕ) = (n : ℕ) * 1 := by ring
        _ ≤ (n : ℕ) * (2 * m + 1) := by
            apply Nat.mul_le_mul_left
            omega
    have hexp2 : (n : ℕ) + 2 * m ≤ (n : ℕ) * (2 * m + 1) := by
      have hnm : m ≤ (n : ℕ) * m := Nat.le_mul_of_pos_left m n.pos
      nlinarith [hnm]
    have hpow : ‖q‖ ^ ((n : ℕ) * (2 * m + 1)) ≤ ‖q‖ ^ (n : ℕ) * (‖q‖ ^ 2) ^ m := by
      have hle : ‖q‖ ^ ((n : ℕ) * (2 * m + 1)) ≤ ‖q‖ ^ ((n : ℕ) + 2 * m) :=
        pow_le_pow_of_le_one hr0 hr.le hexp2
      refine hle.trans_eq ?_
      rw [pow_add, pow_mul]
    calc ‖U (n, m)‖ = ‖((n : ℂ) ^ k)⁻¹‖ * ‖q‖ ^ ((n : ℕ) * (2 * m + 1)) := by
          simp [hU, norm_mul, norm_pow]
      _ ≤ 1 * (‖q‖ ^ (n : ℕ) * (‖q‖ ^ 2) ^ m) := by
          apply mul_le_mul hcoef hpow (by positivity) (by norm_num)
      _ = ‖q‖ ^ (n : ℕ) * (‖q‖ ^ 2) ^ m := by ring
  have hUsum : Summable U :=
    Summable.of_norm_bounded (mo_prod_summable_bound hr0 hr) hUbound
  have hinner : ∀ n : ℕ+, (∑' m : ℕ, U (n, m))
      = (((-1 : ℂ) ^ ((n : ℕ) + 1)) / ((n : ℂ) ^ k * sin (Real.pi * ((shift z : ℍ) : ℂ) * (n : ℂ)))) / (2 * I) := by
    intro n
    set a : ℂ := exp ((Real.pi * ((shift z : ℍ) : ℂ) * (n : ℂ)) * I) with ha
    have hshift : ((shift z : ℍ) : ℂ) = 2 * (z : ℂ) + 1 := rfl
    have ha_pow : ∀ m : ℕ, a ^ (2 * m + 1)
        = (-1 : ℂ) ^ ((n : ℕ) * (2 * m + 1)) * q ^ ((n : ℕ) * (2 * m + 1)) := by
      intro m
      have hexp : a ^ (2 * m + 1)
          = exp (((2 * m + 1 : ℕ) : ℂ) * ((Real.pi * ((shift z : ℍ) : ℂ) * (n : ℂ)) * I)) := by
        rw [ha, ← exp_nat_mul]
      rw [hexp, hshift]
      have harg : (((2 * m + 1 : ℕ) : ℂ) * ((Real.pi * (2 * (z : ℂ) + 1) * (n : ℂ)) * I))
          = (((n : ℕ) * (2 * m + 1) : ℕ) : ℂ) * (2 * Real.pi * I * (z : ℂ))
            + (((n : ℕ) * (2 * m + 1) : ℕ) : ℂ) * (Real.pi * I) := by
        push_cast
        ring
      rw [harg, exp_add, ← exp_nat_mul]
      have hB : exp ((((n : ℕ) * (2 * m + 1) : ℕ) : ℂ) * (Real.pi * I))
          = (-1 : ℂ) ^ ((n : ℕ) * (2 * m + 1)) := by
        rw [exp_nat_mul, exp_pi_mul_I]
      rw [hB]
      ring
    have hsign : ∀ m : ℕ, -((-1 : ℂ) ^ ((n : ℕ) + 1)) * (-1 : ℂ) ^ ((n : ℕ) * (2 * m + 1)) = 1 := by
      intro m
      have h1 : -((-1 : ℂ) ^ ((n : ℕ) + 1)) = (-1 : ℂ) ^ (n : ℕ) := by
        rw [pow_succ]
        ring
      rw [h1, ← pow_add]
      apply Even.neg_one_pow
      refine ⟨(n : ℕ) * (m + 1), by ring⟩
    have hterm_eq : ∀ m : ℕ, -((-1 : ℂ) ^ ((n : ℕ) + 1)) * (((n : ℂ) ^ k)⁻¹ * a ^ (2 * m + 1))
        = U (n, m) := by
      intro m
      rw [ha_pow m]
      have hrearr : -((-1 : ℂ) ^ ((n : ℕ) + 1)) * (((n : ℂ) ^ k)⁻¹
          * ((-1 : ℂ) ^ ((n : ℕ) * (2 * m + 1)) * q ^ ((n : ℕ) * (2 * m + 1))))
          = (-((-1 : ℂ) ^ ((n : ℕ) + 1)) * (-1 : ℂ) ^ ((n : ℕ) * (2 * m + 1)))
            * (((n : ℂ) ^ k)⁻¹ * q ^ ((n : ℕ) * (2 * m + 1))) := by ring
      rw [hrearr, hsign m, one_mul]
    have hinv := mo_inv_sin (shift z) n
    have hsum_eq : (∑' m : ℕ, a ^ (2 * m + 1))
        = ((-2 * I)⁻¹) * (sin (Real.pi * ((shift z : ℍ) : ℂ) * (n : ℂ)))⁻¹ := by
      rw [hinv, ← mul_assoc, inv_mul_cancel₀ (show (-2 * I) ≠ 0 by norm_num), one_mul]
    calc (∑' m : ℕ, U (n, m))
        = ∑' m : ℕ, -((-1 : ℂ) ^ ((n : ℕ) + 1)) * (((n : ℂ) ^ k)⁻¹ * a ^ (2 * m + 1)) :=
          tsum_congr fun m => (hterm_eq m).symm
      _ = ((-((-1 : ℂ) ^ ((n : ℕ) + 1))) * ((n : ℂ) ^ k)⁻¹) * ∑' m : ℕ, a ^ (2 * m + 1) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro m
          ring
      _ = ((-((-1 : ℂ) ^ ((n : ℕ) + 1))) * ((n : ℂ) ^ k)⁻¹)
            * (((-2 * I)⁻¹) * (sin (Real.pi * ((shift z : ℍ) : ℂ) * (n : ℂ)))⁻¹) := by
          rw [hsum_eq]
      _ = (((-1 : ℂ) ^ ((n : ℕ) + 1)) / ((n : ℂ) ^ k * sin (Real.pi * ((shift z : ℍ) : ℂ) * (n : ℂ)))) / (2 * I) := by
          have hT : (((-1 : ℂ) ^ ((n : ℕ) + 1)) / ((n : ℂ) ^ k * sin (Real.pi * ((shift z : ℍ) : ℂ) * (n : ℂ)))) / (2 * I)
              = ((-1 : ℂ) ^ ((n : ℕ) + 1)) * ((n : ℂ) ^ k)⁻¹
                * (sin (Real.pi * ((shift z : ℍ) : ℂ) * (n : ℂ)))⁻¹ * (2 * I)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv_rev]
            ring
          rw [hT]
          have hinv2 : (-2 * I)⁻¹ = -((2 * I)⁻¹) := by
            rw [show (-2 * I) = -(2 * I) by ring, inv_neg]
          rw [hinv2]
          ring
  have hfk : fk k (shift z) / (2 * I) = ∑' p : ℕ+ × ℕ, U p := by
    simp only [fk]
    rw [← tsum_div_const, hUsum.tsum_prod]
    exact tsum_congr fun n => (hinner n).symm
  set gmap : ℕ+ × ℕ → ℕ+ := fun p => ⟨(p.1 : ℕ) * (2 * p.2 + 1), by positivity⟩ with hgmap
  have hfiber : ∀ N : ℕ+, (∑' x : ↑(gmap ⁻¹' {N}), U ↑x)
      = ((sigmaOdd k (N : ℕ) : ℂ) / ((N : ℕ) : ℂ) ^ k) * q ^ (N : ℕ) := by
    intro N
    have hmem : ∀ x : ↑(gmap ⁻¹' {N}), (x.1.1 : ℕ) * (2 * x.1.2 + 1) = (N : ℕ) := by
      intro x
      have hx := x.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      have h2 := congrArg (fun t : ℕ+ => (t : ℕ)) hx
      simpa [hgmap] using h2
    have hdivsum : ∀ (kk nn : ℕ), nn ≠ 0 →
        (∑ d ∈ nn.divisors.filter (fun d => Odd (nn / d)), (((d : ℂ)) ^ kk)⁻¹)
          = (sigmaOdd kk nn : ℂ) / (nn : ℂ) ^ kk := by
      intro kk nn hnn
      have hdivdiv : ∀ d ∈ nn.divisors, nn / (nn / d) = d := by
        intro d hd
        obtain ⟨t, ht⟩ := (Nat.mem_divisors.mp hd).1
        have ht0 : 0 < t := by
          by_contra hcon
          push_neg at hcon
          interval_cases t
          simp at ht
          exact hnn ht
        rw [ht, Nat.mul_div_cancel_left t (Nat.pos_of_mem_divisors hd),
          Nat.mul_div_cancel d ht0]
      have hrhs : (sigmaOdd kk nn : ℂ) / (nn : ℂ) ^ kk
          = ∑ e ∈ nn.divisors.filter Odd, ((e : ℂ) ^ kk) / (nn : ℂ) ^ kk := by
        rw [show (sigmaOdd kk nn : ℂ) = ∑ e ∈ nn.divisors.filter Odd, ((e : ℂ) ^ kk) by
          simp [sigmaOdd], Finset.sum_div]
      rw [hrhs]
      apply Finset.sum_bij (fun d _ => nn / d)
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        obtain ⟨⟨hdvd, hn0⟩, hod⟩ := hd
        refine ⟨⟨?_, hn0⟩, hod⟩
        exact ⟨d, (Nat.div_mul_cancel hdvd).symm⟩
      · intro d hd d' hd' h
        have e1 := hdivdiv d ((Finset.mem_filter.mp hd).1)
        have e2 := hdivdiv d' ((Finset.mem_filter.mp hd').1)
        rw [← e1, ← e2, h]
      · intro e he
        simp only [Finset.mem_filter, Nat.mem_divisors] at he
        obtain ⟨⟨hedvd, hnn0⟩, heodd⟩ := he
        refine ⟨nn / e, ?_, hdivdiv e (by
          rw [Nat.mem_divisors]
          exact ⟨hedvd, hnn0⟩)⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨e, (Nat.div_mul_cancel hedvd).symm⟩, hnn0⟩, ?_⟩
        rwa [hdivdiv e (by
          rw [Nat.mem_divisors]
          exact ⟨hedvd, hnn0⟩)]
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdvd, hn0⟩, hod⟩ := hd
        have hdpos : (0:ℝ) < (d : ℝ) := by
          exact_mod_cast Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hnn)
        have hmul : ((nn / d : ℕ) : ℂ) * (d : ℂ) = (nn : ℂ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have heq : ((nn / d : ℕ) : ℂ) = (nn : ℂ) / (d : ℂ) := by
          rw [eq_div_iff (by exact_mod_cast ne_of_gt hdpos)]
          exact hmul
        rw [heq, div_pow]
        field_simp
    let e : ↥(gmap ⁻¹' {N}) ≃ ↥((N : ℕ).divisors.filter (fun d => Odd ((N : ℕ) / d))) :=
      { toFun := fun x => ⟨(x.1.1 : ℕ), by
          rw [Finset.mem_filter, Nat.mem_divisors]
          refine ⟨⟨⟨2 * x.1.2 + 1, (hmem x).symm⟩, by exact_mod_cast N.pos.ne'⟩, ?_⟩
          have h1 : (N : ℕ) / (x.1.1 : ℕ) = 2 * x.1.2 + 1 := by
            rw [← hmem x]
            exact Nat.mul_div_cancel_left _ x.1.1.pos
          rw [h1]
          exact ⟨x.1.2, rfl⟩⟩
        invFun := fun y => ⟨Prod.mk (⟨y.1, by
            exact Nat.pos_of_mem_divisors (Finset.mem_filter.mp y.2).1⟩ : ℕ+)
            (((N : ℕ) / y.1) / 2), by
          have hy := y.2
          rw [Finset.mem_filter] at hy
          obtain ⟨hymem, hodd⟩ := hy
          obtain ⟨t, ht⟩ := hodd
          have hdvd : y.1 ∣ (N : ℕ) := (Nat.mem_divisors.mp hymem).1
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          apply PNat.coe_injective
          show y.1 * (2 * (((N : ℕ) / y.1) / 2) + 1) = (N : ℕ)
          have hdiv2 : ((N : ℕ) / y.1) / 2 = t := by omega
          rw [hdiv2, ← ht]
          exact Nat.mul_div_cancel' hdvd⟩
        left_inv := fun x => by
          apply Subtype.ext
          apply Prod.ext
          · apply PNat.coe_injective
            rfl
          · have h1 : (N : ℕ) / (x.1.1 : ℕ) = 2 * x.1.2 + 1 := by
              rw [← hmem x]
              exact Nat.mul_div_cancel_left _ x.1.1.pos
            show ((N : ℕ) / (x.1.1 : ℕ)) / 2 = x.1.2
            omega
        right_inv := fun y => Subtype.ext rfl }
    have hfactor : (∑' x : ↑(gmap ⁻¹' {N}), U ↑x)
        = (∑' x : ↑(gmap ⁻¹' {N}), (((x.1.1 : ℂ)) ^ k)⁻¹) * q ^ (N : ℕ) := by
      rw [← tsum_mul_right]
      apply tsum_congr
      intro x
      simp only [hU]
      rw [hmem x]
    have hcoeff : (∑' x : ↑(gmap ⁻¹' {N}), (((x.1.1 : ℂ)) ^ k)⁻¹)
        = (sigmaOdd k (N : ℕ) : ℂ) / ((N : ℕ) : ℂ) ^ k := by
      have hcast : ∀ x : ↑(gmap ⁻¹' {N}), (((x.1.1 : ℂ)) ^ k)⁻¹
          = (((e x).1 : ℂ) ^ k)⁻¹ := by
        intro x
        rfl
      rw [tsum_congr hcast, e.tsum_eq (fun d : ↥((N : ℕ).divisors.filter (fun d => Odd ((N : ℕ) / d))) => (((d : ℕ) : ℂ) ^ k)⁻¹), tsum_fintype, Finset.univ_eq_attach]
      rw [Finset.sum_attach (f := fun d : ℕ => ((d : ℂ) ^ k)⁻¹)]
      exact hdivsum k (N : ℕ) (by exact_mod_cast N.pos.ne')
    rw [hfactor, hcoeff]
  have hfiberHasSum := hUsum.hasSum.tsum_fiberwise gmap
  have hfinal : (∑' N : ℕ+, ((sigmaOdd k (N : ℕ) : ℂ) / ((N : ℕ) : ℂ) ^ k) * q ^ (N : ℕ))
      = ∑' p : ℕ+ × ℕ, U p := by
    have hcong := hfiberHasSum.congr_fun (g := fun N : ℕ+ =>
      ((sigmaOdd k (N : ℕ) : ℂ) / ((N : ℕ) : ℂ) ^ k) * q ^ (N : ℕ)) (fun N => (hfiber N).symm)
    exact hcong.tsum_eq
  rw [hfk, ← hfinal]

noncomputable def moA (k n : ℕ) : ℂ :=
  (sigmaOdd k n : ℂ) / (n : ℂ) ^ k

lemma moA_zero (k : ℕ) : moA k 0 = 0 := by
  simp [moA, sigmaOdd]

lemma moA_norm_le (k n : ℕ) (hn : 1 ≤ n) : ‖moA k n‖ ≤ (n : ℝ) := by
  have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbound : sigmaOdd k n ≤ n * n ^ k := by
    calc sigmaOdd k n ≤ ∑ _d ∈ n.divisors.filter Odd, n ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          have hdvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          exact Nat.pow_le_pow_left (Nat.le_of_dvd hn hdvd) k
      _ = (n.divisors.filter Odd).card * n ^ k := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * n ^ k := by
          apply Nat.mul_le_mul_right
          exact (Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self n)
  rw [moA, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (n : ℝ) ^ k)]
  have hboundR : (sigmaOdd k n : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ k := by
    exact_mod_cast hbound
  calc (sigmaOdd k n : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ k := hboundR
    _ = (n : ℝ) * ((n : ℝ) ^ k) := rfl

lemma moA_bigO (k : ℕ) :
    (fun n : ℕ => moA k n) =O[atTop] (fun n : ℕ => ((n : ℝ)) ^ 1) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hnorm1 : ‖((n : ℝ)) ^ 1‖ = (n : ℝ) := by
    rw [pow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  simp only [one_mul, hnorm1]
  exact moA_norm_le k n hn

lemma moA_mul_pow (k n : ℕ) (hn : n ≠ 0) :
    moA k n * (n : ℂ) ^ k = (sigmaOdd k n : ℂ) := by
  rw [moA, div_mul_cancel₀ _ (pow_ne_zero k (by exact_mod_cast hn : ((n : ℂ)) ≠ 0))]

lemma mo_exp_iter (j n : ℕ) (w : ℂ) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    iteratedDerivWithin j (fun t : ℂ => exp (2 * Real.pi * I * t) ^ n)
        UpperHalfPlane.upperHalfPlaneSet w
      = (2 * Real.pi * I * (n : ℂ)) ^ j * exp (2 * Real.pi * I * w) ^ n := by
  have hfun : (fun t : ℂ => exp (2 * Real.pi * I * t) ^ n)
      = fun t : ℂ => exp ((2 * Real.pi * I * (n : ℂ)) * t) := by
    funext t
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hfun, iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hw,
    iteratedDeriv_cexp_const_mul]
  have hexp : exp ((2 * Real.pi * I * (n : ℂ)) * w) = exp (2 * Real.pi * I * w) ^ n := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hexp]

lemma mo_term_iter (k j n : ℕ) (w : ℂ) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    iteratedDerivWithin j (fun t : ℂ => moA k n * exp (2 * Real.pi * I * t) ^ n)
        UpperHalfPlane.upperHalfPlaneSet w
      = moA k n * (2 * Real.pi * I * (n : ℂ)) ^ j * exp (2 * Real.pi * I * w) ^ n := by
  have hcont : ContDiffWithinAt ℂ (j : ℕ∞) (fun t : ℂ => exp (2 * Real.pi * I * t) ^ n)
      UpperHalfPlane.upperHalfPlaneSet w := by
    have hcd : ContDiff ℂ (j : ℕ∞) (fun t : ℂ => exp (2 * Real.pi * I * t) ^ n) := by
      fun_prop
    exact hcd.contDiffWithinAt
  rw [iteratedDerivWithin_const_mul hw UpperHalfPlane.isOpen_upperHalfPlaneSet.uniqueDiffOn (moA k n) hcont,
    mo_exp_iter j n w hw]
  ring

lemma mo_euler (k : ℕ) (z : ℍ) :
    iteratedDerivWithin k (gExp k) UpperHalfPlane.upperHalfPlaneSet (z : ℂ)
      = (2 * Real.pi * I) ^ k * thetaSeries k z := by
  have hzmem : (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := z.2
  have hsumm_at : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet,
      Summable fun n : ℕ => moA k n * exp (2 * Real.pi * I * w) ^ n := by
    intro w hw
    have hloc := summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 1 (p := 1)
      one_pos (moA_bigO k)
    have hs := hloc.summable hw
    apply hs.congr
    intro n
    simp [iteratedDerivWithin_zero]
  have hgExp_eqOn : Set.EqOn (gExp k)
      (fun w : ℂ => ∑' n : ℕ, moA k n * exp (2 * Real.pi * I * w) ^ n) UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    have h := tsum_zero_pnat_eq_tsum_nat (f := fun n : ℕ => moA k n * exp (2 * Real.pi * I * w) ^ n)
      (hsumm_at w hw)
    simp only [moA_zero, zero_mul, zero_add] at h
    show (∑' n : ℕ+, ((sigmaOdd k (n : ℕ) : ℂ) / (n : ℂ) ^ k)
        * exp (2 * Real.pi * I * w) ^ (n : ℕ))
      = ∑' n : ℕ, moA k n * exp (2 * Real.pi * I * w) ^ n
    exact h
  have hloc_all : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      SummableLocallyUniformlyOn
        (fun n : ℕ => iteratedDerivWithin j (fun t : ℂ => moA k n * exp (2 * Real.pi * I * t) ^ n)
          UpperHalfPlane.upperHalfPlaneSet) UpperHalfPlane.upperHalfPlaneSet := by
    intro j _ _
    have hloc := summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp j 1 (p := 1)
      one_pos (moA_bigO k)
    apply SummableLocallyUniformlyOn_congr _ hloc
    intro n w hw
    rw [mo_term_iter k j n w hw]
    simp only [Pi.smul_apply, Complex.ofReal_one, div_one, smul_eq_mul, mo_exp_iter j n w hw]
    ring
  have hderiv_tsum : iteratedDerivWithin k
        (fun w : ℂ => ∑' n : ℕ, moA k n * exp (2 * Real.pi * I * w) ^ n)
        UpperHalfPlane.upperHalfPlaneSet (z : ℂ)
      = ∑' n : ℕ, moA k n * (2 * Real.pi * I * (n : ℂ)) ^ k * exp (2 * Real.pi * I * (z : ℂ)) ^ n := by
    rw [iteratedDerivWithin_tsum k UpperHalfPlane.isOpen_upperHalfPlaneSet hzmem hsumm_at hloc_all]
    · apply tsum_congr
      intro n
      exact mo_term_iter k k n (z : ℂ) hzmem
    · intro n j r _ hr
      have heq : Set.EqOn (iteratedDerivWithin j
          (fun t : ℂ => moA k n * exp (2 * Real.pi * I * t) ^ n) UpperHalfPlane.upperHalfPlaneSet)
          (fun w : ℂ => moA k n * (2 * Real.pi * I * (n : ℂ)) ^ j * exp (2 * Real.pi * I * w) ^ n)
          UpperHalfPlane.upperHalfPlaneSet :=
        fun w hw => mo_term_iter k j n w hw
      have hdiffR : DifferentiableAt ℂ
          (fun w : ℂ => moA k n * (2 * Real.pi * I * (n : ℂ)) ^ j * exp (2 * Real.pi * I * w) ^ n) r := by
        fun_prop
      exact hdiffR.congr_of_eventuallyEq
        (heq.eventuallyEq_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hr))
  calc iteratedDerivWithin k (gExp k) UpperHalfPlane.upperHalfPlaneSet (z : ℂ)
      = iteratedDerivWithin k (fun w : ℂ => ∑' n : ℕ, moA k n * exp (2 * Real.pi * I * w) ^ n)
          UpperHalfPlane.upperHalfPlaneSet (z : ℂ) :=
        iteratedDerivWithin_congr hgExp_eqOn hzmem
    _ = ∑' n : ℕ, moA k n * (2 * Real.pi * I * (n : ℂ)) ^ k * exp (2 * Real.pi * I * (z : ℂ)) ^ n :=
        hderiv_tsum
    _ = (2 * Real.pi * I) ^ k * thetaSeries k z := by
        have hsummL : Summable fun n : ℕ =>
            moA k n * (2 * Real.pi * I * (n : ℂ)) ^ k * exp (2 * Real.pi * I * (z : ℂ)) ^ n := by
          by_cases hk : k = 0
          · subst hk
            apply (hsumm_at (z : ℂ) hzmem).congr
            intro n
            simp
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
            have hs := (hloc_all k hk1 le_rfl).summable hzmem
            apply hs.congr
            intro n
            exact mo_term_iter k k n (z : ℂ) hzmem
        have hnat := tsum_zero_pnat_eq_tsum_nat hsummL
        simp only [moA_zero, zero_mul, zero_add] at hnat
        rw [← hnat, thetaSeries, ← tsum_mul_left]
        apply tsum_congr
        intro n
        have hn0 : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.pos.ne'
        calc moA k (n : ℕ) * (2 * Real.pi * I * ((n : ℕ) : ℂ)) ^ k
              * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ)
            = (moA k (n : ℕ) * ((n : ℕ) : ℂ) ^ k)
              * ((2 * Real.pi * I) ^ k * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ)) := by
              rw [mul_pow]
              ring
          _ = (sigmaOdd k (n : ℕ) : ℂ)
              * ((2 * Real.pi * I) ^ k * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ)) := by
              rw [moA_mul_pow k (n : ℕ) n.pos.ne']
          _ = (2 * Real.pi * I) ^ k
              * ((sigmaOdd k (n : ℕ) : ℂ) * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ)) := by
              ring


open UpperHalfPlane in
def moDbl (z : ℍ) : ℍ :=
  ⟨2 * (z : ℂ), by
    simp only [Complex.mul_im, UpperHalfPlane.coe_im]
    norm_num
    linarith [UpperHalfPlane.im_pos z]⟩

lemma moDbl_coe (z : ℍ) : ((moDbl z : ℍ) : ℂ) = 2 * (z : ℂ) := rfl

noncomputable def moG2 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℝ), 0; 0, 1] (by norm_num [Matrix.det_fin_two])

noncomputable def moG2q : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℚ), 0; 0, 1] (by norm_num [Matrix.det_fin_two])

lemma moG2_val : (moG2 : Matrix (Fin 2) (Fin 2) ℝ) = !![(2 : ℝ), 0; 0, 1] := rfl

lemma moG2q_val : (moG2q : Matrix (Fin 2) (Fin 2) ℚ) = !![(2 : ℚ), 0; 0, 1] := rfl

lemma moG2_eq_map : moG2 = Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) moG2q := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [moG2_val, moG2q_val, Matrix.GeneralLinearGroup.map_apply]

lemma moG2_det : (moG2.det : ℝ) = 2 := by
  simp [Matrix.GeneralLinearGroup.det, moG2_val, Matrix.det_fin_two]

lemma moG2_inv_val : ((moG2⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    = !![(1 / 2 : ℝ), 0; 0, 1] := by
  rw [Matrix.GeneralLinearGroup.coe_inv, moG2_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two] <;> norm_num

lemma moGamma0_le_SL :
    ((CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ))) ≤ 𝒮ℒ := by
  intro γ hγ
  have hγ' : γ ∈ (CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ) := hγ
  obtain ⟨A, _, rfl⟩ := Subgroup.mem_map.mp hγ'
  exact ⟨A, rfl⟩

lemma moGamma0_le_conj :
    ((CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)))
      ≤ ConjAct.toConjAct moG2⁻¹ • 𝒮ℒ := by
  intro γ hγ
  have hγ' : γ ∈ (CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ) := hγ
  obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hγ'
  have hc2 : (2 : ℤ) ∣ A 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hA)
  obtain ⟨c', hc'⟩ := hc2
  have hc'2 : A 1 0 = 2 * c' := by
    have := hc'
    push_cast at this
    exact this
  have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.2
    rwa [Matrix.det_fin_two] at h
  set A' : SL(2, ℤ) := ⟨!![A 0 0, 2 * A 0 1; c', A 1 1], by
    simp only [Matrix.det_fin_two]
    simp
    linear_combination hdetA + A 0 1 * hc'2⟩ with hA'
  have hmat : moG2 * (Matrix.SpecialLinearGroup.mapGL ℝ A) * moG2⁻¹
      = Matrix.SpecialLinearGroup.mapGL ℝ A' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have hcR : (A 1 0 : ℝ) = 2 * (c' : ℝ) := by exact_mod_cast hc'2
    have hA'00 : A' 0 0 = A 0 0 := rfl
    have hA'01 : A' 0 1 = 2 * A 0 1 := rfl
    have hA'10 : A' 1 0 = c' := rfl
    have hA'11 : A' 1 1 = A 1 1 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [moG2_val, moG2_inv_val, Matrix.GeneralLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.vecMul,
        dotProduct, Matrix.map_apply, hA'00, hA'01, hA'10, hA'11, hcR] <;> ring
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [map_inv, inv_inv, ConjAct.toConjAct_smul]
  rw [hmat]
  exact ⟨A', rfl⟩

noncomputable def moMod_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (h : Γ' ≤ Γ) {w : ℤ}
    (f : ModularForm Γ w) : ModularForm Γ' w where
  toSlashInvariantForm := ⟨(f : ℍ → ℂ), fun γ hγ => f.slash_action_eq' γ (h hγ)⟩
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (IsCusp.mono h hc)

lemma moMod_apply_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (h : Γ' ≤ Γ) {w : ℤ}
    (f : ModularForm Γ w) (z : ℍ) : moMod_restrict h f z = f z := rfl

lemma moG2_smul (z : ℍ) : moG2 • z = moDbl z := by
  apply UpperHalfPlane.coe_inj.mp
  have h := UpperHalfPlane.coe_smul_of_det_pos (g := moG2) (by rw [moG2_det]; norm_num) z
  simpa [UpperHalfPlane.num, UpperHalfPlane.denom, moG2_val, moDbl_coe] using h

lemma mo_coe_smul_SL (B : SL(2, ℤ)) (w : ℍ) : ((B • w : ℍ) : ℂ)
    = (((B 0 0 : ℤ) : ℂ) * (w : ℂ) + ((B 0 1 : ℤ) : ℂ))
      / (((B 1 0 : ℤ) : ℂ) * (w : ℂ) + ((B 1 1 : ℤ) : ℂ)) := by
  have hdet1 : (0:ℝ) < (((B : SL(2, ℤ)) : GL (Fin 2) ℝ).det : ℝ) := by
    simp [Matrix.SpecialLinearGroup.det_mapGL]
  have h := UpperHalfPlane.coe_smul_of_det_pos hdet1 w
  simpa [UpperHalfPlane.num, UpperHalfPlane.denom] using h

lemma moMod_rescale {w : ℤ} (f : ModularForm 𝒮ℒ w) :
    ∃ R : ModularForm ((CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ))) w,
      ∀ z : ℍ, R z = f (moDbl z) := by
  set Rraw := ModularForm.translate f moG2 with hRraw
  set R0 := moMod_restrict moGamma0_le_conj Rraw with hR0
  have hfun : ∀ z : ℍ, Rraw z = (2 : ℂ) ^ (w - 1) * f (moDbl z) := by
    intro z
    have hcoe : (Rraw : ℍ → ℂ) = (f : ℍ → ℂ) ∣[w] moG2 := by
      rw [hRraw]
      exact ModularForm.coe_translate f moG2
    rw [hcoe, ModularForm.slash_apply]
    have hdet : ((moG2.det : ℝ)) = 2 := moG2_det
    have hσ : (UpperHalfPlane.σ moG2) (f (moG2 • z)) = f (moG2 • z) := by
      simp [UpperHalfPlane.σ, hdet]
    have hdenom : UpperHalfPlane.denom moG2 z = 1 := by
      simp [UpperHalfPlane.denom, moG2_val]
    rw [hσ, hdenom, moG2_smul]
    simp [hdet]
    ring
  refine ⟨((2 : ℝ) ^ (-(w - 1))) • R0, fun z => ?_⟩
  have hR0z : R0 z = Rraw z := rfl
  simp only [FunLike.coe_smul, Pi.smul_apply, Complex.real_smul]
  rw [hR0z, hfun z]
  have hcast : Complex.ofReal ((2 : ℝ) ^ (-(w - 1))) = (2 : ℂ) ^ (-(w - 1)) := by push_cast; ring
  rw [hcast, ← mul_assoc, ← zpow_add₀ (show (2 : ℂ) ≠ 0 by norm_num)]
  simp


lemma moD2_bounded (γ : SL(2, ℤ)) :
    UpperHalfPlane.IsBoundedAtImInfty (EisensteinSeries.D2 γ) := by
  by_cases hc : γ 1 0 = 0
  · have hz : EisensteinSeries.D2 γ = 0 := by
      funext z
      simp [EisensteinSeries.D2, hc]
    rw [hz]
    exact UpperHalfPlane.zero_form_isBoundedAtImInfty
  · rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨2 * Real.pi * |(γ 1 0 : ℝ)|, 1, fun z hz => ?_⟩
    have hdenne : UpperHalfPlane.denom γ (z : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
    have hdenform : UpperHalfPlane.denom γ (z : ℂ) = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
      simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    have hγ10ge1 : (1:ℝ) ≤ |(γ 1 0 : ℝ)| := by
      have h1 : 1 ≤ |γ 1 0| := Int.one_le_abs hc
      exact_mod_cast h1
    have him : ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)).im = (γ 1 0 : ℝ) * z.im := by
      simp [Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im]
    have hnormge : (1:ℝ) ≤ ‖UpperHalfPlane.denom γ (z : ℂ)‖ := by
      rw [hdenform]
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [him, abs_mul, abs_of_pos (UpperHalfPlane.im_pos z)]
      calc (1:ℝ) = 1 * 1 := by ring
        _ ≤ |(γ 1 0 : ℝ)| * z.im :=
          mul_le_mul hγ10ge1 hz (by norm_num) (abs_nonneg _)
    have hnum : ‖(2 * (Real.pi : ℂ) * I * (γ 1 0 : ℂ))‖ = 2 * Real.pi * |(γ 1 0 : ℝ)| := by
      simp [norm_mul, Complex.norm_real, Real.pi_nonneg, abs_mul]
    calc ‖EisensteinSeries.D2 γ z‖
        = ‖(2 * (Real.pi : ℂ) * I * (γ 1 0 : ℂ))‖ / ‖UpperHalfPlane.denom γ (z : ℂ)‖ := by
          simp [EisensteinSeries.D2, norm_div]
      _ = (2 * Real.pi * |(γ 1 0 : ℝ)|) / ‖UpperHalfPlane.denom γ (z : ℂ)‖ := by
          rw [hnum]
      _ ≤ 2 * Real.pi * |(γ 1 0 : ℝ)| := by
          rw [div_le_iff₀ (norm_pos_iff.mpr hdenne)]
          calc 2 * Real.pi * |(γ 1 0 : ℝ)|
              = (2 * Real.pi * |(γ 1 0 : ℝ)|) * 1 := by ring
            _ ≤ (2 * Real.pi * |(γ 1 0 : ℝ)|) * ‖UpperHalfPlane.denom γ (z : ℂ)‖ :=
                mul_le_mul_of_nonneg_left hnormge (by positivity)

lemma mo_mapGL_coe (B : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ B = ((B : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

lemma moE2_slash_bounded_rat (δ : GL (Fin 2) ℝ) (hdet : (δ.det : ℝ) = 1)
    (hcu : ∃ σ : SL(2, ℤ), Matrix.SpecialLinearGroup.mapGL ℝ σ • (∞ : OnePoint ℝ) = δ • (∞ : OnePoint ℝ)) :
    UpperHalfPlane.IsBoundedAtImInfty (EisensteinSeries.E2 ∣[(2 : ℤ)] δ) := by
  obtain ⟨σ, hσ⟩ := hcu
  set τ : GL (Fin 2) ℝ := (Matrix.SpecialLinearGroup.mapGL ℝ σ)⁻¹ * δ with hτ
  have hτ10 : ((τ : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 0 := by
    have hτinf : τ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
      rw [hτ, mul_smul, ← hσ, ← mul_smul, inv_mul_cancel, one_smul]
    exact OnePoint.smul_infty_eq_self_iff.mp hτinf
  have hD2s : UpperHalfPlane.IsBoundedAtImInfty
      ((1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 σ) :=
    (moD2_bounded σ).const_smul_left _
  have hGbound : UpperHalfPlane.IsBoundedAtImInfty
      (EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 σ) := by
    rw [sub_eq_add_neg]
    exact EisensteinSeries.isBoundedAtImInfty_E2.add (Filter.BoundedAtFilter.neg hD2s)
  have heq : EisensteinSeries.E2 ∣[(2 : ℤ)] δ
      = (EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 σ) ∣[(2 : ℤ)] τ := by
    have hδ : δ = (Matrix.SpecialLinearGroup.mapGL ℝ σ) * τ := by
      rw [hτ]
      exact (mul_inv_cancel_left _ _).symm
    rw [hδ, SlashAction.slash_mul, mo_mapGL_coe, ← ModularForm.SL_slash, EisensteinSeries.E2_slash_action]
  rw [heq]
  exact UpperHalfPlane.IsBoundedAtImInfty.slash 2 hτ10 hGbound

lemma mo_delta_smul_rat (γ : SL(2, ℤ)) :
    ∃ σ : SL(2, ℤ), Matrix.SpecialLinearGroup.mapGL ℝ σ • (∞ : OnePoint ℝ)
      = (moG2 * Matrix.SpecialLinearGroup.mapGL ℝ γ * moG2⁻¹) • (∞ : OnePoint ℝ) := by
  have hinv10 : ((moG2⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
    rw [moG2_inv_val]
    simp
  have hinvInf : moG2⁻¹ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) :=
    OnePoint.smul_infty_eq_self_iff.mpr hinv10
  have hdeltaInf : (moG2 * Matrix.SpecialLinearGroup.mapGL ℝ γ * moG2⁻¹) • (∞ : OnePoint ℝ)
      = moG2 • (Matrix.SpecialLinearGroup.mapGL ℝ γ • (∞ : OnePoint ℝ)) := by
    rw [mul_smul, mul_smul, hinvInf]
  have hcuspγ : IsCusp (Matrix.SpecialLinearGroup.mapGL ℝ γ • (∞ : OnePoint ℝ)) 𝒮ℒ :=
    isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩
  obtain ⟨p, hp⟩ := isCusp_SL2Z_iff.mp hcuspγ
  have hmap : moG2 • (Matrix.SpecialLinearGroup.mapGL ℝ γ • (∞ : OnePoint ℝ))
      = OnePoint.map Rat.cast (moG2q • p) := by
    rw [← hp, moG2_eq_map]
    simp only [← Rat.coe_castHom]
    rw [← OnePoint.map_smul]
  have hcuspδ : IsCusp
      ((moG2 * Matrix.SpecialLinearGroup.mapGL ℝ γ * moG2⁻¹) • (∞ : OnePoint ℝ)) 𝒮ℒ := by
    apply isCusp_SL2Z_iff.mpr
    exact ⟨moG2q • p, by rw [← hdeltaInf] at hmap; exact hmap.symm⟩
  obtain ⟨σ, hσ⟩ := isCusp_SL2Z_iff'.mp hcuspδ
  exact ⟨σ, hσ.symm⟩

lemma moR2_slash_bounded (γ : SL(2, ℤ)) :
    UpperHalfPlane.IsBoundedAtImInfty
      ((fun z : ℍ => EisensteinSeries.E2 (moDbl z)) ∣[(2 : ℤ)] γ) := by
  set δγ : GL (Fin 2) ℝ := moG2 * Matrix.SpecialLinearGroup.mapGL ℝ γ * moG2⁻¹ with hδγ
  have hdetδ : (δγ.det : ℝ) = 1 := by
    simp [hδγ, map_mul, moG2_det, Matrix.SpecialLinearGroup.det_mapGL]
  have hδγval : (δγ : Matrix (Fin 2) (Fin 2) ℝ)
      = !![((γ 0 0 : ℤ) : ℝ), 2 * ((γ 0 1 : ℤ) : ℝ); ((γ 1 0 : ℤ) : ℝ) / 2, ((γ 1 1 : ℤ) : ℝ)] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [-Matrix.GeneralLinearGroup.coe_inv, hδγ, moG2_val, moG2_inv_val,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.vecMul, dotProduct,
        Matrix.map_apply] <;> ring
  obtain ⟨σ0, hσ0⟩ := mo_delta_smul_rat γ
  have hbδ : UpperHalfPlane.IsBoundedAtImInfty (EisensteinSeries.E2 ∣[(2 : ℤ)] δγ) :=
    moE2_slash_bounded_rat δγ hdetδ ⟨σ0, by
      rw [← hδγ] at hσ0
      exact hσ0⟩
  have hpoint : ∀ z : ℍ, moDbl (γ • z) = δγ • moDbl z := by
    intro z
    apply UpperHalfPlane.coe_inj.mp
    have hden : ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h := UpperHalfPlane.denom_ne_zero γ z
      simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h
    have hcδ : ((δγ • moDbl z : ℍ) : ℂ)
        = (((γ 0 0 : ℤ) : ℂ) * (2 * (z : ℂ)) + 2 * ((γ 0 1 : ℤ) : ℂ))
          / (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) := by
      have hdetpos : (0:ℝ) < (δγ.det : ℝ) := by rw [hdetδ]; norm_num
      have h := UpperHalfPlane.coe_smul_of_det_pos hdetpos (moDbl z)
      rw [h]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, hδγval, moDbl_coe]
      field_simp
    rw [moDbl_coe, mo_coe_smul_SL γ z, hcδ]
    field_simp
  have hdenomδ : ∀ z : ℍ, UpperHalfPlane.denom δγ (moDbl z)
      = ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) := by
    intro z
    simp [UpperHalfPlane.denom, hδγval, moDbl_coe]
    push_cast
    ring
  have heq : (fun z : ℍ => EisensteinSeries.E2 (moDbl z)) ∣[(2 : ℤ)] γ
      = (EisensteinSeries.E2 ∣[(2 : ℤ)] δγ) ∘ moDbl := by
    funext z
    rw [ModularForm.SL_slash_apply, Function.comp_apply, ModularForm.slash_apply]
    have hσδ : (UpperHalfPlane.σ δγ) (EisensteinSeries.E2 (δγ • moDbl z)) = EisensteinSeries.E2 (δγ • moDbl z) := by
      simp [UpperHalfPlane.σ, hdetδ]
    rw [hpoint z, hσδ, hdenomδ z]
    have hdenγ : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) (z : ℂ)
        = ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) := by
      simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [hdenγ]
    simp [hdetδ]
  rw [heq]
  have htend : Tendsto moDbl UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
    have h1 : ((moG2 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      rw [moG2_val]
      simp
    have h2 := UpperHalfPlane.tendsto_smul_atImInfty (g := moG2) h1
    simpa only [moG2_smul] using h2
  show BoundedAtFilter UpperHalfPlane.atImInfty ((EisensteinSeries.E2 ∣[(2 : ℤ)] δγ) ∘ moDbl)
  exact hbδ.comp_tendsto htend

lemma moE2combo_modular :
    ∃ H : ModularForm ((CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ))) (2 : ℤ),
      ∀ z : ℍ, H z = EisensteinSeries.E2 z - 2 * EisensteinSeries.E2 (moDbl z) := by
  set F2fun : ℍ → ℂ := fun z => EisensteinSeries.E2 z - 2 * EisensteinSeries.E2 (moDbl z) with hF2
  have hEpoint : ∀ (A : SL(2, ℤ)) (w : ℍ),
      EisensteinSeries.E2 (A • w)
        = (((A 1 0 : ℤ) : ℂ) * (w : ℂ) + ((A 1 1 : ℤ) : ℂ)) ^ (2 : ℤ)
          * (EisensteinSeries.E2 w
            - (1 / (2 * riemannZeta 2)) * EisensteinSeries.D2 A w) := by
    intro A w
    have h := congr_fun (EisensteinSeries.E2_slash_action A) w
    simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    have hdenform : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A)) (w : ℂ)
        = ((A 1 0 : ℤ) : ℂ) * (w : ℂ) + ((A 1 1 : ℤ) : ℂ) := by
      simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [hdenform] at h
    have hdenne : ((A 1 0 : ℤ) : ℂ) * (w : ℂ) + ((A 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h0 := UpperHalfPlane.denom_ne_zero A w
      rwa [hdenform] at h0
    calc EisensteinSeries.E2 (A • w)
        = (((A 1 0 : ℤ) : ℂ) * (w : ℂ) + ((A 1 1 : ℤ) : ℂ)) ^ (2 : ℤ)
          * (EisensteinSeries.E2 (A • w)
            * (((A 1 0 : ℤ) : ℂ) * (w : ℂ) + ((A 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ)) := by
          field_simp
      _ = (((A 1 0 : ℤ) : ℂ) * (w : ℂ) + ((A 1 1 : ℤ) : ℂ)) ^ (2 : ℤ)
          * (EisensteinSeries.E2 w
            - (1 / (2 * riemannZeta 2)) * EisensteinSeries.D2 A w) := by
          rw [h]
  have hslash : ∀ (A : SL(2, ℤ)), A ∈ CongruenceSubgroup.Gamma0 2 → ∀ z : ℍ,
      F2fun (A • z)
        = (((A 1 0 : ℤ) : ℂ) * (z : ℂ) + ((A 1 1 : ℤ) : ℂ)) ^ (2 : ℤ) * F2fun z := by
    intro A hA z
    have hc2 : (2 : ℤ) ∣ A 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hA)
    obtain ⟨c', hc'⟩ := hc2
    have hc'2 : A 1 0 = 2 * c' := by
      have h := hc'
      push_cast at h
      exact h
    have hcR : ((A 1 0 : ℤ) : ℂ) = 2 * ((c' : ℤ) : ℂ) := by exact_mod_cast hc'2
    have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      have h := A.2
      rwa [Matrix.det_fin_two] at h
    set A' : SL(2, ℤ) := ⟨!![A 0 0, 2 * A 0 1; c', A 1 1], by
      simp only [Matrix.det_fin_two]
      simp
      linear_combination hdetA + A 0 1 * hc'2⟩ with hA'def
    have hpoint : moDbl (A • z) = A' • moDbl z := by
      apply UpperHalfPlane.coe_inj.mp
      have hden : ((A 1 0 : ℤ) : ℂ) * (z : ℂ) + ((A 1 1 : ℤ) : ℂ) ≠ 0 := by
        have h0 := UpperHalfPlane.denom_ne_zero A z
        simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h0
      have hc1 := mo_coe_smul_SL A z
      have hc2gen := mo_coe_smul_SL A' (moDbl z)
      rw [show ((A' 0 0 : ℤ) : ℂ) = ((A 0 0 : ℤ) : ℂ) by simp [hA'def],
        show ((A' 0 1 : ℤ) : ℂ) = 2 * ((A 0 1 : ℤ) : ℂ) by simp [hA'def],
        show ((A' 1 0 : ℤ) : ℂ) = ((c' : ℤ) : ℂ) by simp [hA'def],
        show ((A' 1 1 : ℤ) : ℂ) = ((A 1 1 : ℤ) : ℂ) by simp [hA'def]] at hc2gen
      have hc2 := hc2gen
      rw [moDbl_coe, hc1, hc2, moDbl_coe, hcR]
      field_simp
    have hdenA' : ((c' : ℤ) : ℂ) * ((moDbl z : ℍ) : ℂ) + ((A 1 1 : ℤ) : ℂ)
        = ((A 1 0 : ℤ) : ℂ) * (z : ℂ) + ((A 1 1 : ℤ) : ℂ) := by
      rw [moDbl_coe, hcR]
      push_cast
      ring
    have hE1 := hEpoint A z
    have hE2 := hEpoint A' (moDbl z)
    rw [show ((A' 1 0 : ℤ) : ℂ) = ((c' : ℤ) : ℂ) by simp [hA'def],
      show ((A' 1 1 : ℤ) : ℂ) = ((A 1 1 : ℤ) : ℂ) by simp [hA'def], hdenA'] at hE2
    have hD2A' : EisensteinSeries.D2 A' (moDbl z)
        = (2 * (Real.pi : ℂ) * I * ((c' : ℤ) : ℂ))
          / (((A 1 0 : ℤ) : ℂ) * (z : ℂ) + ((A 1 1 : ℤ) : ℂ)) := by
      simp only [EisensteinSeries.D2]
      congr 1
    have hD2A : EisensteinSeries.D2 A z
        = (2 * (Real.pi : ℂ) * I * ((A 1 0 : ℤ) : ℂ))
          / (((A 1 0 : ℤ) : ℂ) * (z : ℂ) + ((A 1 1 : ℤ) : ℂ)) := by
      simp only [EisensteinSeries.D2]
      congr 1
    have hden : ((A 1 0 : ℤ) : ℂ) * (z : ℂ) + ((A 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h0 := UpperHalfPlane.denom_ne_zero A z
      simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h0
    simp only [hF2]
    rw [hpoint, hE1, hE2, hD2A, hD2A', hcR]
    field_simp
    ring
  refine ⟨{ toFun := F2fun, slash_action_eq' := ?_, holo' := ?_, bdd_at_cusps' := ?_ }, fun z => rfl⟩
  · intro γ hγ
    have hγ' : γ ∈ (CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ) := hγ
    obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hγ'
    rw [mo_mapGL_coe, ← ModularForm.SL_slash]
    funext z
    rw [ModularForm.slash_action_eq'_iff]
    exact hslash A hA z
  · have hDbl : MDiff moDbl := by
      have h1 : ((moG2 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
        rw [moG2_val]
        simp
      have h2 := UpperHalfPlane.mdifferentiable_smul (g := moG2) (by
        rw [moG2_det]
        norm_num)
      simpa only [moG2_smul] using h2
    simp only [hF2]
    exact (_root_.E2_mdifferentiable).sub
      (mdifferentiable_const.mul (_root_.E2_mdifferentiable.comp hDbl))
  · intro c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (IsCusp.mono moGamma0_le_SL hc)]
    intro γ _
    have hFeq : F2fun = EisensteinSeries.E2
        - (2 : ℂ) • (fun z : ℍ => EisensteinSeries.E2 (moDbl z)) := by
      funext z
      simp [hF2]
    have hD2s : UpperHalfPlane.IsBoundedAtImInfty
        ((1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ) :=
      (moD2_bounded γ).const_smul_left _
    have hEbound : UpperHalfPlane.IsBoundedAtImInfty (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) := by
      rw [EisensteinSeries.E2_slash_action, sub_eq_add_neg]
      exact EisensteinSeries.isBoundedAtImInfty_E2.add (Filter.BoundedAtFilter.neg hD2s)
    have hRbound : UpperHalfPlane.IsBoundedAtImInfty
        (((2 : ℂ) • (fun z : ℍ => EisensteinSeries.E2 (moDbl z))) ∣[(2 : ℤ)] γ) := by
      rw [ModularForm.SL_smul_slash]
      exact (moR2_slash_bounded γ).const_smul_left _
    rw [hFeq, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash]
    exact hEbound.add hRbound.neg



lemma mo_sigma_sum_nat (k n : ℕ) :
    ArithmeticFunction.sigma k n = ∑ d ∈ n.divisors, d ^ k := by
  by_cases hn : n = 0
  · simp [hn, ArithmeticFunction.sigma_eq_sum_div]
  · rw [ArithmeticFunction.sigma_eq_sum_div]
    have hdivdiv : ∀ d ∈ n.divisors, n / (n / d) = d := by
      intro d hd
      obtain ⟨t, ht⟩ := (Nat.mem_divisors.mp hd).1
      have ht0 : 0 < t := by
        by_contra hcon
        push_neg at hcon
        interval_cases t
        simp at ht
        exact hn ht
      rw [ht, Nat.mul_div_cancel_left t (Nat.pos_of_mem_divisors hd),
        Nat.mul_div_cancel d ht0]
    apply Finset.sum_bij (fun d _ => n / d)
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨⟨d, (Nat.div_mul_cancel hd.1).symm⟩, hn⟩
    · intro d hd d' hd' h
      have e1 := hdivdiv d hd
      have e2 := hdivdiv d' hd'
      rw [← e1, ← e2, h]
    · intro e he
      refine ⟨n / e, ?_, hdivdiv e he⟩
      rw [Nat.mem_divisors] at he ⊢
      exact ⟨⟨e, (Nat.div_mul_cancel he.1).symm⟩, hn⟩
    · intro d _
      rfl

lemma mo_sigma_sum (k n : ℕ) :
    ((ArithmeticFunction.sigma k n : ℕ) : ℂ) = ∑ d ∈ n.divisors, (d : ℂ) ^ k := by
  rw [mo_sigma_sum_nat]
  push_cast
  rfl

lemma mo_sigma_le (j m : ℕ) :
    ArithmeticFunction.sigma j m ≤ m ^ (j + 1) := by
  rw [mo_sigma_sum_nat]
  calc (∑ d ∈ m.divisors, d ^ j) ≤ ∑ _d ∈ m.divisors, m ^ j := by
        apply Finset.sum_le_sum
        intro d hd
        exact Nat.pow_le_pow_left (Nat.le_of_dvd (by
          by_contra hm
          push_neg at hm
          interval_cases m
          simp at hd) (Nat.mem_divisors.mp hd).1) j
    _ = m.divisors.card * m ^ j := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ m * m ^ j := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self m)
    _ = m ^ (j + 1) := by rw [pow_succ']

lemma mo_theta_eq (k : ℕ) (z : ℍ) :
    thetaSeries k z
      = (∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℂ)
            * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ)))
        - (2 : ℂ) ^ k * (∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℂ)
            * (exp (2 * Real.pi * I * (z : ℂ)) ^ 2) ^ (n : ℕ))) := by
  set q : ℂ := exp (2 * Real.pi * I * (z : ℂ)) with hq
  have hσodd : ∀ N : ℕ, (sigmaOdd k N : ℂ)
      = ((ArithmeticFunction.sigma k N : ℂ))
        - (if Even N then (2 : ℂ) ^ k * ((ArithmeticFunction.sigma k (N / 2) : ℂ)) else 0) := by
    intro N
    have hcast := congrArg (Nat.cast (R := ℂ)) (mo_sigmaOdd_add k N)
    by_cases hN : Even N
    · simp only [if_pos hN] at hcast
      push_cast at hcast
      rw [← mo_sigma_sum k N, ← mo_sigma_sum k (N / 2)] at hcast
      simp only [if_pos hN]
      linear_combination hcast
    · simp only [if_neg hN] at hcast
      push_cast at hcast
      rw [← mo_sigma_sum k N] at hcast
      simp only [if_neg hN]
      linear_combination hcast
  have hsumm1 : Summable fun n : ℕ+ =>
      ((ArithmeticFunction.sigma k (n : ℕ) : ℂ)) * q ^ (n : ℕ) := by
    have h := EisensteinSeries.summable_sigma_mul_cexp_pow (k := k + 1) (by omega) z
    simp only [Nat.add_sub_cancel] at h
    exact h.subtype _
  have hq2 : exp (2 * Real.pi * I * ((moDbl z : ℍ) : ℂ)) = q ^ 2 := by
    rw [moDbl_coe, hq, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsumm2 : Summable fun n : ℕ+ =>
      ((ArithmeticFunction.sigma k (n : ℕ) : ℂ)) * (q ^ 2) ^ (n : ℕ) := by
    have h := EisensteinSeries.summable_sigma_mul_cexp_pow (k := k + 1) (by omega) (moDbl z)
    simp only [Nat.add_sub_cancel] at h
    have hsub : Summable fun n : ℕ+ =>
        ((ArithmeticFunction.sigma k (n : ℕ) : ℂ)) * exp (2 * Real.pi * I * ((moDbl z : ℍ) : ℂ)) ^ (n : ℕ) :=
      h.subtype _
    apply hsub.congr
    intro n
    rw [hq2]
  obtain ⟨s, hrs, hs1⟩ := exists_between (show ‖q‖ < 1 from
    UpperHalfPlane.norm_exp_two_pi_I_lt_one z)
  have hs0 : (0:ℝ) ≤ s := le_trans (norm_nonneg q) hrs.le
  have hsumm_if : Summable fun N : ℕ+ =>
      (if Even (N : ℕ) then (2 : ℂ) ^ k * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℂ))
        * q ^ (N : ℕ) else 0) := by
    have hr : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
    have hg0 : Summable fun n : ℕ => ‖((n : ℂ)) ^ (k + 1) * (s : ℂ) ^ n‖ :=
      summable_norm_pow_mul_geometric_of_norm_lt_one (k + 1) (by
        simpa [abs_of_nonneg hs0] using hs1 : ‖(s : ℂ)‖ < 1)
    have hg : Summable fun N : ℕ+ =>
        (2 : ℝ) ^ k * (((N : ℕ) : ℝ) ^ (k + 1) * s ^ (N : ℕ)) := by
      apply ((hg0.subtype _).mul_left ((2 : ℝ) ^ k)).congr
      intro N
      simp [norm_mul, norm_pow, abs_of_nonneg hs0]
      ac_rfl
    apply Summable.of_norm_bounded hg
    intro N
    by_cases hN : Even (N : ℕ)
    · rw [if_pos hN]
      have hnorm : ‖(2 : ℂ) ^ k * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℂ))
          * q ^ (N : ℕ)‖
          = (2 : ℝ) ^ k * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℕ) : ℝ)
            * ‖q‖ ^ (N : ℕ) := by
        simp [norm_mul, norm_pow, Complex.norm_natCast]
      rw [hnorm]
      have hσleR : ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℕ) : ℝ)
          ≤ (((N : ℕ) : ℝ)) ^ (k + 1) := by
        have hle1 : ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℕ) : ℝ)
            ≤ ((((N : ℕ) / 2 : ℕ) : ℝ)) ^ (k + 1) := by
          exact_mod_cast mo_sigma_le k ((N : ℕ) / 2)
        refine hle1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
        exact_mod_cast Nat.div_le_self (N : ℕ) 2
      have hrN : ‖q‖ ^ (N : ℕ) ≤ s ^ (N : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) hrs.le _
      calc (2 : ℝ) ^ k * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℕ) : ℝ)
            * ‖q‖ ^ (N : ℕ)
          ≤ (2 : ℝ) ^ k * (((N : ℕ) : ℝ)) ^ (k + 1) * s ^ (N : ℕ) := by
            apply mul_le_mul _ hrN (pow_nonneg (norm_nonneg _) _) (by positivity)
            exact mul_le_mul_of_nonneg_left hσleR (by positivity)
        _ = (2 : ℝ) ^ k * ((((N : ℕ) : ℝ)) ^ (k + 1) * s ^ (N : ℕ)) := by ring
    · rw [if_neg hN]
      simp only [norm_zero]
      positivity
  have htsum_if : (∑' N : ℕ+, (if Even (N : ℕ)
        then (2 : ℂ) ^ k * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℂ)) * q ^ (N : ℕ)
        else 0))
      = (2 : ℂ) ^ k * (∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℂ))
          * (q ^ 2) ^ (n : ℕ)) := by
    set sset : Set ℕ+ := {N | Even (N : ℕ)} with hsset
    have hindeq : (fun N : ℕ+ => if Even (N : ℕ)
          then (2 : ℂ) ^ k * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℂ)) * q ^ (N : ℕ)
          else 0)
        = sset.indicator (fun N : ℕ+ => (2 : ℂ) ^ k
            * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℂ)) * q ^ (N : ℕ)) := by
      funext N
      simp [Set.indicator_apply, hsset]
    rw [hindeq, ← tsum_subtype]
    set e2 : ℕ+ ≃ ↥sset :=
      { toFun := fun n => ⟨⟨2 * (n : ℕ), by have := n.pos; omega⟩, ⟨(n : ℕ), by
          show 2 * (n : ℕ) = (n : ℕ) + (n : ℕ)
          ring⟩⟩
        invFun := fun x => ⟨((x.1 : ℕ)) / 2, by
          have h1 := x.1.pos
          obtain ⟨t, ht⟩ := x.2
          omega⟩
        left_inv := fun n => by
          apply PNat.coe_injective
          show ((2 * (n : ℕ)) / 2) = (n : ℕ)
          exact Nat.mul_div_cancel_left _ (by norm_num)
        right_inv := fun x => by
          apply Subtype.ext
          apply PNat.coe_injective
          show 2 * (((x.1 : ℕ)) / 2) = (x.1 : ℕ)
          obtain ⟨t, ht⟩ := x.2
          omega } with he2
    rw [← e2.tsum_eq (fun x : ↥sset => (2 : ℂ) ^ k
      * ((ArithmeticFunction.sigma k (((x.1 : ℕ)) / 2) : ℂ)) * q ^ ((x.1 : ℕ)))]
    have hterm : ∀ n : ℕ+, (fun x : ↥sset => (2 : ℂ) ^ k
          * ((ArithmeticFunction.sigma k (((x.1 : ℕ)) / 2) : ℂ)) * q ^ ((x.1 : ℕ))) (e2 n)
        = (2 : ℂ) ^ k * (((ArithmeticFunction.sigma k (n : ℕ) : ℂ)) * (q ^ 2) ^ (n : ℕ)) := by
      intro n
      show (2 : ℂ) ^ k * ((ArithmeticFunction.sigma k (((e2 n).1 : ℕ) / 2) : ℂ))
          * q ^ (((e2 n).1 : ℕ)) = _
      rw [show (((e2 n).1 : ℕ) / 2) = (n : ℕ) from Nat.mul_div_cancel_left _ (by norm_num),
        show ((e2 n).1 : ℕ) = 2 * (n : ℕ) from rfl, pow_mul]
      ring
    rw [tsum_congr hterm, tsum_mul_left]
  show (∑' N : ℕ+, ((sigmaOdd k (N : ℕ) : ℂ)) * q ^ (N : ℕ)) = _
  calc (∑' N : ℕ+, ((sigmaOdd k (N : ℕ) : ℂ)) * q ^ (N : ℕ))
      = ∑' N : ℕ+, (((ArithmeticFunction.sigma k (N : ℕ) : ℂ)) * q ^ (N : ℕ)
          - (if Even (N : ℕ) then (2 : ℂ) ^ k
              * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℂ)) * q ^ (N : ℕ) else 0)) := by
        apply tsum_congr
        intro N
        rw [hσodd (N : ℕ)]
        by_cases hN : Even (N : ℕ) <;> simp [hN] <;> ring
    _ = (∑' N : ℕ+, ((ArithmeticFunction.sigma k (N : ℕ) : ℂ)) * q ^ (N : ℕ))
          - (∑' N : ℕ+, (if Even (N : ℕ) then (2 : ℂ) ^ k
              * ((ArithmeticFunction.sigma k ((N : ℕ) / 2) : ℂ)) * q ^ (N : ℕ) else 0)) :=
        Summable.tsum_sub hsumm1 hsumm_if
    _ = (∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℂ))
            * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ))
          - (2 : ℂ) ^ k * (∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℂ))
            * (exp (2 * Real.pi * I * (z : ℂ)) ^ 2) ^ (n : ℕ)) := by
        rw [htsum_if]

theorem OMA.solution : type_of% @OMA.S_mo_379999.main := by
  intro k hk
  obtain ⟨m, rfl⟩ := hk
  cases m with
  | zero =>
    obtain ⟨H2, hH2⟩ := moE2combo_modular
    refine ⟨H2, fun z => mo_fk_qexp 1 z, fun z => mo_euler 1 z, ?_⟩
    intro z
    have hq2 : exp (2 * Real.pi * I * ((moDbl z : ℍ) : ℂ))
        = (exp (2 * Real.pi * I * (z : ℂ))) ^ 2 := by
      rw [moDbl_coe,
        show (2 : ℂ) * Real.pi * I * (2 * (z : ℂ))
          = ((2 : ℕ) : ℂ) * (2 * Real.pi * I * (z : ℂ)) by push_cast; ring,
        exp_nat_mul]
    rw [hH2 z, EisensteinSeries.E2_eq_tsum_cexp z,
      EisensteinSeries.E2_eq_tsum_cexp (moDbl z), hq2, mo_theta_eq (2 * 0 + 1) z]
    norm_num [bernoulli_two]
    ring
  | succ m =>
    have hw3 : 3 ≤ 2 * (m + 1) + 2 := by omega
    have hwev : Even (2 * (m + 1) + 2) := ⟨m + 2, by ring⟩
    obtain ⟨R, hR⟩ := moMod_rescale (ModularForm.E hw3)
    set H := moMod_restrict moGamma0_le_SL (ModularForm.E hw3)
      - ((2 : ℝ) ^ (2 * (m + 1) + 1)) • R with hH
    have hwt : (((2 * (m + 1) + 1 : ℕ) : ℤ)) + 1 = ((2 * (m + 1) + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hwt]
    refine ⟨H, fun z => mo_fk_qexp _ z, fun z => mo_euler _ z, ?_⟩
    intro z
    have hq2 : exp (2 * Real.pi * I * ((moDbl z : ℍ) : ℂ))
        = (exp (2 * Real.pi * I * (z : ℂ))) ^ 2 := by
      rw [moDbl_coe,
        show (2 : ℂ) * Real.pi * I * (2 * (z : ℂ))
          = ((2 : ℕ) : ℂ) * (2 * Real.pi * I * (z : ℂ)) by push_cast; ring,
        exp_nat_mul]
    have hHz : H z = (ModularForm.E hw3) z
        - ((2 : ℝ) ^ (2 * (m + 1) + 1)) • (R z) := by
      simp [hH, moMod_apply_restrict]
    rw [hHz, hR z, EisensteinSeries.q_expansion_bernoulli hw3 hwev z,
      EisensteinSeries.q_expansion_bernoulli hw3 hwev (moDbl z), hq2, mo_theta_eq _ z,
      show (2 * (m + 1) + 2) - 1 = 2 * (m + 1) + 1 from by omega,
      show 2 * (m + 1) + 1 + 1 = 2 * (m + 1) + 2 from by ring]
    simp only [Complex.real_smul, zpow_natCast]
    push_cast
    ring
