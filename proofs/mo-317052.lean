import OMAStatements.S_mo_317052

/-!
Proof of `OMA.S_mo_317052.main`: for every `N >= 1`,
`B N = Real.cos (Real.pi / (2 * N))`.

- Lower bound: place `N` points equally spaced on the equator of `S^2`.
- Upper bound: Ortega-Moreno's optimal plank argument (2019) via maximizing
  `F(n) = Prod_i <p_i, n>` on `S^2` and counting zeros of a degree-`N`
  trigonometric polynomial on a great circle.
-/

namespace OMAProof_mo_317052

open Real Complex Polynomial
open scoped RealInnerProductSpace BigOperators

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E) 1

private lemma mem_S2_iff (x : E) : x ∈ S2 ↔ ‖x‖ = 1 :=
  mem_sphere_zero_iff_norm

private lemma S2_nonempty : Nonempty S2 :=
  ⟨⟨EuclideanSpace.single 0 1, by simp [S2]⟩⟩

private lemma projDist_nonneg (p n : E) : 0 ≤ OMA.S_mo_317052.projDist p n :=
  Real.sqrt_nonneg _

private lemma projDist_le_one (p n : E) : OMA.S_mo_317052.projDist p n ≤ 1 := by
  unfold OMA.S_mo_317052.projDist
  exact Real.sqrt_le_one.mpr (by nlinarith)

private lemma projDist_le_cos_of_abs_inner_ge {p n : E} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) (h : Real.sin α ≤ |⟪p, n⟫|) :
    OMA.S_mo_317052.projDist p n ≤ Real.cos α := by
  unfold OMA.S_mo_317052.projDist
  have hcos : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα1⟩
  rw [Real.sqrt_le_iff]
  refine ⟨hcos, ?_⟩
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  have hsq : Real.sin α ^ 2 ≤ ⟪p, n⟫ ^ 2 := by
    have := mul_self_le_mul_self hsin h
    simpa [sq, sq_abs] using this
  have hpyth := Real.sin_sq_add_cos_sq α
  linarith

private lemma cos_le_projDist_of_abs_inner_le {p n : E} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) (h : |⟪p, n⟫| ≤ Real.sin α) :
    Real.cos α ≤ OMA.S_mo_317052.projDist p n := by
  unfold OMA.S_mo_317052.projDist
  have hcos : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα1⟩
  rw [Real.le_sqrt hcos (by
    have hsin1 : Real.sin α ≤ 1 := Real.sin_le_one α
    have hle1 : |⟪p, n⟫| ≤ 1 := le_trans h hsin1
    have hsq1 : ⟪p, n⟫ ^ 2 ≤ 1 := by
      simpa [sq, sq_abs] using mul_self_le_mul_self (abs_nonneg ⟪p, n⟫) hle1
    linarith)]
  have hsq : ⟪p, n⟫ ^ 2 ≤ Real.sin α ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h
    simpa [sq, sq_abs] using this
  have hpyth := Real.sin_sq_add_cos_sq α
  linarith

/-! ### Part 1: Lower bound via equator placement -/

private noncomputable def e0 : E := EuclideanSpace.single 0 1
private noncomputable def e1 : E := EuclideanSpace.single 1 1

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]
private lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]

private lemma inner_e0_e1 : ⟪e0, e1⟫ = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]

private lemma norm_cos_smul_add_sin_smul {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (t : ℝ) :
    ‖Real.cos t • u + Real.sin t • v‖ = 1 := by
  have hsq : ‖Real.cos t • u + Real.sin t • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [inner_smul_left, inner_smul_right, huv]
    simp only [mul_one, mul_zero, add_zero, sq_abs]
    exact Real.cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (Real.cos t • u + Real.sin t • v)]

private lemma inner_e0_sq_add_inner_e1_sq_le (n : E) :
    ⟪e0, n⟫ ^ 2 + ⟪e1, n⟫ ^ 2 ≤ ‖n‖ ^ 2 := by
  have he0 : ⟪e0, n⟫ = n.ofLp 0 := by
    simp [e0, EuclideanSpace.inner_single_left]
  have he1 : ⟪e1, n⟫ = n.ofLp 1 := by
    simp [e1, EuclideanSpace.inner_single_left]
  rw [he0, he1, EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (n.ofLp 2)]

private lemma exists_equator_small_inner (N : ℕ) (hN : 1 ≤ N) (n : S2) :
    ∃ k : Fin N,
      |⟪Real.cos ((k : ℝ) * Real.pi / N) • e0 + Real.sin ((k : ℝ) * Real.pi / N) • e1, n.1⟫| ≤
        Real.sin (Real.pi / (2 * N)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hα0 : 0 ≤ Real.pi / (2 * (N : ℝ)) := by positivity
  have hα1 : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (2 : ℝ) ≤ 2 * N := by linarith
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2
  set x : ℝ := ⟪e0, n.1⟫
  set y : ℝ := ⟪e1, n.1⟫
  have hxy : x ^ 2 + y ^ 2 ≤ 1 := by
    have h1 := inner_e0_sq_add_inner_e1_sq_le n.1
    rw [(mem_S2_iff n.1).mp n.2] at h1
    simpa using h1
  by_cases h0 : x = 0 ∧ y = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have hx0 : ⟪e0, n.1⟫ = 0 := h0.1
    have hy0 : ⟪e1, n.1⟫ = 0 := h0.2
    rw [inner_add_left, inner_smul_left, inner_smul_left, hx0, hy0]
    simp [Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)]
  · set z : ℂ := ⟨x, y⟩
    have hz : z ≠ 0 := by
      intro h
      apply h0
      exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
    set r : ℝ := ‖z‖
    set θ : ℝ := z.arg
    have hr0 : 0 ≤ r := norm_nonneg z
    have hr1 : r ≤ 1 := by
      have hsq : r ^ 2 = x ^ 2 + y ^ 2 := by
        simpa [r, z, Complex.normSq_apply, sq] using Complex.sq_norm z
      nlinarith
    have hx : x = r * Real.cos θ := by
      have := Complex.norm_mul_cos_arg z
      simpa [r, θ, z] using this.symm
    have hy : y = r * Real.sin θ := by
      have := Complex.norm_mul_sin_arg z
      simpa [r, θ, z] using this.symm
    set u : ℝ := (θ - Real.pi / 2) * (N : ℝ) / Real.pi
    set m : ℤ := round u
    have hm : |u - (m : ℝ)| ≤ 1 / 2 := abs_sub_round u
    set kInt : ℤ := m % (N : ℤ)
    set qInt : ℤ := m / (N : ℤ)
    have hNint : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hk0 : 0 ≤ kInt := Int.emod_nonneg m (ne_of_gt hNint)
    have hklt : kInt < (N : ℤ) := Int.emod_lt_of_pos m hNint
    set k : Fin N := ⟨kInt.toNat, by omega⟩
    have hk_eq : (k : ℝ) = (kInt : ℝ) := by
      have : (k.val : ℤ) = kInt := Int.toNat_of_nonneg hk0
      exact_mod_cast this
    have hm_decomp : (m : ℝ) = (qInt : ℝ) * (N : ℝ) + (k : ℝ) := by
      rw [hk_eq]
      have hdiv := Int.mul_ediv_add_emod m (N : ℤ)
      have hdiv' : (N : ℤ) * qInt + kInt = m := hdiv
      have : ((N : ℤ) * qInt + kInt : ℝ) = (m : ℝ) := by exact_mod_cast hdiv'
      push_cast at this
      linarith
    refine ⟨k, ?_⟩
    have hinner :
        ⟪Real.cos ((k : ℝ) * Real.pi / N) • e0 + Real.sin ((k : ℝ) * Real.pi / N) • e1, n.1⟫ =
          r * Real.cos (θ - (k : ℝ) * Real.pi / N) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial, x, y] at hx hy ⊢
      rw [hx, hy, Real.cos_sub]
      ring
    rw [hinner, abs_mul, abs_of_nonneg hr0]
    have hdiff : θ - (k : ℝ) * Real.pi / N =
        (u - (m : ℝ)) * (Real.pi / N) + Real.pi / 2 + (qInt : ℝ) * Real.pi := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      have hu : u * (Real.pi / N) = θ - Real.pi / 2 := by
        dsimp [u]
        field_simp
      calc
        θ - (k : ℝ) * Real.pi / N
            = (θ - Real.pi / 2) + Real.pi / 2 - (k : ℝ) * Real.pi / N := by ring
        _ = u * (Real.pi / N) + Real.pi / 2 - (k : ℝ) * Real.pi / N := by rw [hu]
        _ = (u - (m : ℝ)) * (Real.pi / N) + Real.pi / 2 + ((m : ℝ) - (k : ℝ)) * (Real.pi / N) := by
              ring
        _ = (u - (m : ℝ)) * (Real.pi / N) + Real.pi / 2 + (qInt : ℝ) * Real.pi := by
              rw [hm_decomp]
              field_simp
              ring
    rw [hdiff]
    have hcos_shift :
        |Real.cos ((u - (m : ℝ)) * (Real.pi / N) + Real.pi / 2 + (qInt : ℝ) * Real.pi)| =
          |Real.sin ((u - (m : ℝ)) * (Real.pi / N))| := by
      rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        Real.cos_add_pi_div_two, abs_neg]
    rw [hcos_shift]
    have hsin_le :
        |Real.sin ((u - (m : ℝ)) * (Real.pi / N))| ≤ Real.sin (Real.pi / (2 * N)) := by
      have habs : |(u - (m : ℝ)) * (Real.pi / N)| ≤ Real.pi / (2 * N) := by
        rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hNpos)]
        have := mul_le_mul_of_nonneg_right hm (div_pos Real.pi_pos hNpos).le
        calc
          |u - (m : ℝ)| * (Real.pi / N) ≤ 1 / 2 * (Real.pi / N) := this
          _ = Real.pi / (2 * N) := by ring
      have h1 : |Real.sin ((u - (m : ℝ)) * (Real.pi / N))| =
          Real.sin |(u - (m : ℝ)) * (Real.pi / N)| := by
        rcases le_total 0 ((u - (m : ℝ)) * (Real.pi / N)) with hge | hle
        · rw [abs_of_nonneg hge, abs_of_nonneg
            (Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [abs_of_nonneg hge]))]
        · rw [abs_of_nonpos hle]
          have hsin_nonpos : Real.sin ((u - (m : ℝ)) * (Real.pi / N)) ≤ 0 := by
            rw [← neg_neg ((u - (m : ℝ)) * (Real.pi / N)), Real.sin_neg]
            have hsin_neg_nonneg : 0 ≤ Real.sin (-((u - (m : ℝ)) * (Real.pi / N))) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
                (by linarith [abs_of_nonpos hle])
            linarith
          rw [abs_of_nonpos hsin_nonpos, Real.sin_neg]
      rw [h1]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ((u - (m : ℝ)) * (Real.pi / N))])
        hα1 habs
    calc
      r * |Real.sin ((u - (m : ℝ)) * (Real.pi / N))|
          ≤ 1 * Real.sin (Real.pi / (2 * N)) :=
            mul_le_mul hr1 hsin_le (abs_nonneg _) zero_le_one
      _ = Real.sin (Real.pi / (2 * N)) := one_mul _

private lemma lower_bound (N : ℕ) (hN : 1 ≤ N) :
    Real.cos (Real.pi / (2 * N)) ≤ OMA.S_mo_317052.B N := by
  haveI : Nonempty S2 := S2_nonempty
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hα0 : 0 ≤ Real.pi / (2 * (N : ℝ)) := by positivity
  have hα1 : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  let p0 : Fin N → S2 := fun k =>
    ⟨Real.cos ((k : ℝ) * Real.pi / N) • e0 + Real.sin ((k : ℝ) * Real.pi / N) • e1,
      (mem_S2_iff _).mpr (norm_cos_smul_add_sin_smul norm_e0 norm_e1 inner_e0_e1 _)⟩
  unfold OMA.S_mo_317052.B
  have hbdd : BddAbove (Set.range fun p : Fin N → S2 =>
      ⨅ n : S2, ⨆ i : Fin N, OMA.S_mo_317052.projDist (p i) n) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    refine ciInf_le_of_le ⟨0, ?_⟩ (Classical.arbitrary S2) ?_
    · rintro _ ⟨n, rfl⟩
      exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, by omega⟩ (projDist_nonneg _ _)
    · exact ciSup_le fun i => projDist_le_one _ _
  refine le_ciSup_of_le hbdd p0 ?_
  refine le_ciInf fun n => ?_
  obtain ⟨k, hk⟩ := exists_equator_small_inner N hN n
  refine le_ciSup_of_le (Finite.bddAbove_range _) k ?_
  exact cos_le_projDist_of_abs_inner_le hα0 hα1 hk

/-! ### Part 2: Upper bound via Ortega-Moreno's trigonometric polynomial zero-counting -/

private lemma exists_not_orthog {N : ℕ} (p : Fin N → S2) :
    ∃ n : S2, ∀ i : Fin N, ⟪(p i).1, n.1⟫ ≠ 0 := by
  let poly : Fin N → Polynomial ℝ := fun i =>
    C ((p i).1.ofLp 0) + C ((p i).1.ofLp 1) * X + C ((p i).1.ofLp 2) * X ^ 2
  have hne : ∀ i : Fin N, poly i ≠ 0 := by
    intro i h0
    have hc0 : (poly i).coeff 0 = 0 := by rw [h0]; simp
    have hc1 : (poly i).coeff 1 = 0 := by rw [h0]; simp
    have hc2 : (poly i).coeff 2 = 0 := by rw [h0]; simp
    simp [poly] at hc0 hc1 hc2
    have hnorm : ‖(p i).1‖ = 1 := (mem_S2_iff _).mp (p i).2
    have hsq : ‖(p i).1‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [hc0, hc1, hc2]
    rw [hnorm] at hsq
    norm_num at hsq
  let bad : Finset ℝ := Finset.univ.biUnion fun i => (poly i).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let v : E := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, t, t ^ 2]
  have hv0 : v ≠ 0 := by
    intro h
    have : v.ofLp 0 = 0 := by rw [h]; rfl
    simp [v] at this
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let n : S2 := ⟨‖v‖⁻¹ • v, by
    rw [mem_S2_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]⟩
  refine ⟨n, fun i => ?_⟩
  have hv_0 : v.ofLp 0 = 1 := rfl
  have hv_1 : v.ofLp 1 = t := rfl
  have hv_2 : v.ofLp 2 = t ^ 2 := rfl
  have hinner_v : ⟪(p i).1, v⟫ = (poly i).eval t := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, hv_0, hv_1, hv_2,
      poly, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  have heval_ne : (poly i).eval t ≠ 0 := by
    intro hev
    apply ht
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr ((mem_roots (hne i)).mpr hev)⟩
  rw [show n.1 = ‖v‖⁻¹ • v from rfl, inner_smul_right, hinner_v]
  exact mul_ne_zero (inv_ne_zero hvn) heval_ne

private lemma trig_poly_zero_lower_bound {N : ℕ} (hN : 1 ≤ N)
    (a b : Fin N → ℝ) (h0 : (∏ j : Fin N, a j) ≠ 0)
    (hmax : ∀ t : ℝ, |∏ j : Fin N, (a j * Real.cos t + b j * Real.sin t)| ≤
      |∏ j : Fin N, a j|)
    {t0 : ℝ} (ht0_pos : 0 < t0)
    (hroot : (∏ j : Fin N, (a j * Real.cos t0 + b j * Real.sin t0)) = 0) :
    Real.pi / (2 * N) ≤ t0 := by
  by_contra hlt
  push Not at hlt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  set M : ℝ := ∏ j : Fin N, a j
  let f : ℝ → ℝ := fun t => (∏ j : Fin N, (a j * Real.cos t + b j * Real.sin t)) / M
  have hf_cont : Continuous f := by
    refine Continuous.div_const ?_ M
    refine continuous_finsetProd _ fun j _ => ?_
    exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have hf0 : f 0 = 1 := by
    simp [f, M, div_self h0]
  have hft0 : f t0 = 0 := by
    simp [f, hroot]
  have hf_le : ∀ t : ℝ, |f t| ≤ 1 := by
    intro t
    dsimp [f]
    rw [abs_div, div_le_one (abs_pos.mpr h0)]
    exact hmax t
  set φ : ℝ := Real.pi / 2 - (N : ℝ) * t0
  have hφ_pos : 0 < φ := by
    have : (N : ℝ) * t0 < Real.pi / 2 := by
      have := mul_lt_mul_of_pos_left hlt hNpos
      have heq : (N : ℝ) * (Real.pi / (2 * N)) = Real.pi / 2 := by field_simp
      linarith
    dsimp [φ]
    linarith
  have hφ_lt : φ < Real.pi / 2 := by
    have : 0 < (N : ℝ) * t0 := mul_pos hNpos ht0_pos
    dsimp [φ]
    linarith
  set φ' : ℝ := φ / 2
  have hφ'_pos : 0 < φ' := by dsimp [φ']; linarith
  have hφ'_lt : φ' < Real.pi / 2 := by dsimp [φ']; linarith
  have hcos_φ'_lt : Real.cos φ' < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hφ'_pos
    simpa using this
  have hcos_φ'_pos : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'_lt⟩
  set α : ℝ := (1 + Real.cos φ') / 2
  have hα_gt : Real.cos φ' < α := by dsimp [α]; linarith
  have hα_lt : α < 1 := by dsimp [α]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  let g : ℝ → ℝ := fun t => Real.cos ((N : ℝ) * t + φ') - α * f t
  have hg_cont : Continuous g :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).sub
      (continuous_const.mul hf_cont)
  let s : ℕ → ℝ := fun k => ((k : ℝ) * Real.pi - φ') / N
  let x : Fin (2 * N + 3) → ℝ := fun idx =>
    if idx.val = 0 then s 0
    else if idx.val = 1 then 0
    else if idx.val = 2 then t0
    else s (idx.val - 2)
  have hx_strict : ∀ i : Fin (2 * N + 2), x ⟨i.val, by omega⟩ < x ⟨i.val + 1, by omega⟩ := by
    intro i
    rcases i with ⟨iv, hiv⟩
    by_cases h0' : iv = 0
    · subst h0'
      simp only [x, s, Nat.cast_zero, zero_mul, zero_sub, ↓reduceIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, zero_add]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hφ'_pos) hNpos
    · by_cases h1' : iv = 1
      · subst h1'
        simp [x, ht0_pos]
      · by_cases h2' : iv = 2
        · subst h2'
          simp only [x, s, Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
            Nat.reduceEqDiff]
          rw [lt_div_iff₀ hNpos]
          have hmul : t0 * (N : ℝ) = (N : ℝ) * t0 := mul_comm _ _
          dsimp [φ', φ] at hφ_pos ⊢
          norm_num
          linarith [Real.pi_pos, hφ_pos]
        · have hge3 : 3 ≤ iv := by omega
          have hn0 : iv ≠ 0 := by omega
          have hn1 : iv ≠ 1 := by omega
          have hn2 : iv ≠ 2 := by omega
          have h1n0 : iv + 1 ≠ 0 := by omega
          have h1n1 : iv + 1 ≠ 1 := by omega
          have h1n2 : iv + 1 ≠ 2 := by omega
          simp only [x, hn0, hn1, hn2, h1n0, h1n1, h1n2, ↓reduceIte, s]
          apply div_lt_div_of_pos_right _ hNpos
          have hlt_cast : ((iv - 2 : ℕ) : ℝ) < ((iv + 1 - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show iv - 2 < iv + 1 - 2 by omega)
          nlinarith [Real.pi_pos]
  have hg_sign : ∀ j : Fin (2 * N + 3),
      (Even j.val → 0 < g (x j)) ∧ (Odd j.val → g (x j) < 0) := by
    intro ⟨jv, hjv⟩
    have hcos_s : ∀ k : ℕ, Real.cos ((N : ℝ) * s k + φ') = (-1 : ℝ) ^ k := by
      intro k
      have harg : (N : ℝ) * s k + φ' = (k : ℝ) * Real.pi := by
        dsimp [s]; field_simp; ring
      rw [harg, Real.cos_nat_mul_pi]
    have hle_a : ∀ t : ℝ, |α * f t| ≤ α := by
      intro t
      rw [abs_mul, abs_of_pos hα_pos]
      exact mul_le_of_le_one_right hα_pos.le (hf_le t)
    by_cases h0' : jv = 0
    · subst h0'
      refine ⟨fun _ => ?_, fun ho => by simp at ho⟩
      simp only [x, ↓reduceIte, g, hcos_s 0, pow_zero]
      linarith [(abs_le.mp (hle_a (s 0))).2]
    · by_cases h1' : jv = 1
      · subst h1'
        refine ⟨fun he => by simp at he, fun _ => ?_⟩
        simp only [x, ↓reduceIte, one_ne_zero, g, mul_zero, zero_add, hf0, mul_one]
        linarith
      · by_cases h2' : jv = 2
        · subst h2'
          refine ⟨fun _ => ?_, fun ho => by dsimp at ho; exact absurd ho (by decide)⟩
          simp only [x, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, g, hft0, mul_zero,
            sub_zero]
          have harg : (N : ℝ) * t0 + φ' = Real.pi / 2 - φ / 2 := by dsimp [φ', φ]; ring
          rw [harg]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        · have hge3 : 3 ≤ jv := by omega
          have heq_x : x ⟨jv, hjv⟩ = s (jv - 2) := by simp [x, h0', h1', h2']
          rw [heq_x]
          refine ⟨fun he => ?_, fun ho => ?_⟩
          · dsimp at he
            have he2 : Even (jv - 2) := by
              rcases he with ⟨m, hm⟩
              exact ⟨m - 1, by omega⟩
            simp only [g, hcos_s (jv - 2), he2.neg_one_pow]
            linarith [(abs_le.mp (hle_a (s (jv - 2)))).2]
          · dsimp at ho
            have ho2 : Odd (jv - 2) := by
              rcases ho with ⟨m, hm⟩
              exact ⟨m - 1, by omega⟩
            simp only [g, hcos_s (jv - 2), ho2.neg_one_pow]
            linarith [(abs_le.mp (hle_a (s (jv - 2)))).1]
  have hex_root : ∀ i : Fin (2 * N + 2),
      ∃ r : ℝ, x ⟨i.val, by omega⟩ < r ∧ r < x ⟨i.val + 1, by omega⟩ ∧ g r = 0 := by
    intro i
    have hlt_i := hx_strict i
    rcases Nat.even_or_odd i.val with he | ho
    · have hpos : 0 < g (x ⟨i.val, by omega⟩) := (hg_sign ⟨i.val, by omega⟩).1 he
      have ho1 : Odd (i.val + 1) := he.add_one
      have hneg : g (x ⟨i.val + 1, by omega⟩) < 0 := (hg_sign ⟨i.val + 1, by omega⟩).2 ho1
      have hmem : (0 : ℝ) ∈ Set.Ioo (g (x ⟨i.val + 1, by omega⟩)) (g (x ⟨i.val, by omega⟩)) :=
        ⟨hneg, hpos⟩
      have hsub := intermediate_value_Ioo' (le_of_lt hlt_i) hg_cont.continuousOn
      obtain ⟨r, ⟨hr1, hr2⟩, hgr⟩ := hsub hmem
      exact ⟨r, hr1, hr2, hgr⟩
    · have hneg : g (x ⟨i.val, by omega⟩) < 0 := (hg_sign ⟨i.val, by omega⟩).2 ho
      have he1 : Even (i.val + 1) := ho.add_one
      have hpos : 0 < g (x ⟨i.val + 1, by omega⟩) := (hg_sign ⟨i.val + 1, by omega⟩).1 he1
      have hmem : (0 : ℝ) ∈ Set.Ioo (g (x ⟨i.val, by omega⟩)) (g (x ⟨i.val + 1, by omega⟩)) :=
        ⟨hneg, hpos⟩
      have hsub := intermediate_value_Ioo (le_of_lt hlt_i) hg_cont.continuousOn
      obtain ⟨r, ⟨hr1, hr2⟩, hgr⟩ := hsub hmem
      exact ⟨r, hr1, hr2, hgr⟩
  choose r hr_gt hr_lt hr_zero using hex_root
  have hx_mono : StrictMono x := by
    intro i j hij
    have hstep : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < 2 * N + 3) →
        x ⟨k, by omega⟩ ≤ x ⟨k + d, hk⟩ := by
      intro d
      induction d with
      | zero => intro k hk; exact le_rfl
      | succ d ih =>
        intro k hk
        have h1 := ih k (by omega)
        have h2 := le_of_lt (hx_strict ⟨k + d, by omega⟩)
        exact le_trans h1 h2
    have h1 := hx_strict ⟨i.val, by omega⟩
    have h2 := hstep (j.val - (i.val + 1)) (i.val + 1) (by omega)
    have heq : (⟨i.val + 1 + (j.val - (i.val + 1)), by omega⟩ : Fin (2 * N + 3)) = j := by
      exact Fin.ext (by dsimp; omega)
    rw [heq] at h2
    exact lt_of_lt_of_le h1 h2
  have hr_strict : StrictMono r := by
    intro i j hij
    have h1 : r i < x ⟨i.val + 1, by omega⟩ := hr_lt i
    have h2 : x ⟨i.val + 1, by omega⟩ ≤ x ⟨j.val, by omega⟩ := by
      by_cases heq : i.val + 1 = j.val
      · exact le_of_eq (congrArg x (Fin.ext heq))
      · exact le_of_lt (hx_mono (show (⟨i.val + 1, by omega⟩ : Fin (2 * N + 3)) < ⟨j.val, by omega⟩ by
          change i.val + 1 < j.val; omega))
    exact lt_trans (lt_of_lt_of_le h1 h2) (hr_gt j)
  have hr_bounds : ∀ i : Fin (2 * N + 2), s 0 < r i ∧ r i < s 0 + 2 * Real.pi := by
    intro i
    have hlo : x ⟨0, by omega⟩ ≤ x ⟨i.val, by omega⟩ := by
      by_cases h0' : i.val = 0
      · exact le_of_eq (congrArg x (Fin.ext h0'.symm))
      · exact le_of_lt (hx_mono (show (⟨0, by omega⟩ : Fin (2 * N + 3)) < ⟨i.val, by omega⟩ by
          change 0 < i.val; omega))
    have hhi : x ⟨i.val + 1, by omega⟩ ≤ x ⟨2 * N + 2, by omega⟩ := by
      by_cases htop : i.val + 1 = 2 * N + 2
      · exact le_of_eq (congrArg x (Fin.ext htop))
      · exact le_of_lt (hx_mono (show (⟨i.val + 1, by omega⟩ : Fin (2 * N + 3)) < ⟨2 * N + 2, by omega⟩ by
          change i.val + 1 < 2 * N + 2; omega))
    have hx0 : x ⟨0, by omega⟩ = s 0 := by simp [x]
    have hxlast : x ⟨2 * N + 2, by omega⟩ = s 0 + 2 * Real.pi := by
      have hne0 : 2 * N + 2 ≠ 0 := by omega
      have hne1 : 2 * N + 2 ≠ 1 := by omega
      have hne2 : 2 * N + 2 ≠ 2 := by omega
      simp only [x, hne0, hne1, hne2, ↓reduceIte, Nat.add_sub_cancel, s, Nat.cast_zero, zero_mul,
        zero_sub]
      push_cast
      field_simp
      ring
    exact ⟨lt_of_le_of_lt (hx0 ▸ hlo) (hr_gt i), lt_of_lt_of_le (hr_lt i) (hxlast ▸ hhi)⟩
  let zRoot : Fin (2 * N + 2) → ℂ := fun i => Complex.exp (Complex.I * (r i : ℂ))
  have hz_inj : Function.Injective zRoot := by
    intro i j hij
    rw [Complex.exp_eq_exp_iff_exists_int] at hij
    obtain ⟨k, hk⟩ := hij
    have hre : r i - r j = (k : ℝ) * (2 * Real.pi) := by
      have h1 : Complex.I * ((r i - r j : ℝ) : ℂ) = Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast
        linear_combination hk
      have h2 := mul_left_cancel₀ Complex.I_ne_zero h1
      exact_mod_cast h2
    have hdiff_abs : |r i - r j| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [(hr_bounds i).1, (hr_bounds i).2, (hr_bounds j).1, (hr_bounds j).2]
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have hge : 2 * Real.pi ≤ |r i - r j| := by
        rw [hre, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      linarith
    have hreq : r i = r j := by
      rw [hk0, Int.cast_zero, zero_mul] at hre
      linarith
    exact hr_strict.injective hreq
  let P : Polynomial ℂ :=
    C ((1 / 2 : ℂ) * Complex.exp (Complex.I * (φ' : ℂ))) * X ^ (2 * N) +
    C ((1 / 2 : ℂ) * Complex.exp (-(Complex.I * (φ' : ℂ)))) -
    C ((α / M : ℝ) : ℂ) * ∏ j : Fin N,
      (C (((a j : ℂ) - Complex.I * (b j : ℂ)) / 2) * X ^ 2 +
       C (((a j : ℂ) + Complex.I * (b j : ℂ)) / 2))
  have hP_eval : ∀ t : ℝ,
      P.eval (Complex.exp (Complex.I * (t : ℂ))) =
        Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) * (g t : ℂ) := by
    intro t
    set w : ℂ := Complex.exp (Complex.I * (t : ℂ))
    have hw_pow : ∀ m : ℕ, w ^ m = Complex.exp (Complex.I * ((m : ℝ) * t : ℂ)) := by
      intro m
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hterm : ∀ j : Fin N,
        (((a j : ℂ) - Complex.I * (b j : ℂ)) / 2) * w ^ 2 +
          (((a j : ℂ) + Complex.I * (b j : ℂ)) / 2) =
          w * ((a j * Real.cos t + b j * Real.sin t : ℝ) : ℂ) := by
      intro j
      have hcos_t : (Real.cos t : ℂ) = (w + Complex.exp (-(Complex.I * (t : ℂ)))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]
        simp [w, mul_comm]
      have hsin_t : (Real.sin t : ℂ) =
          (Complex.exp (-(Complex.I * (t : ℂ))) - w) * Complex.I / 2 := by
        rw [Complex.ofReal_sin, Complex.sin]
        simp [w, mul_comm]
      have hwinv : w * Complex.exp (-(Complex.I * (t : ℂ))) = 1 := by
        dsimp [w]
        rw [← Complex.exp_add]
        simp
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      rw [hcos_t, hsin_t]
      calc
        ((a j : ℂ) - Complex.I * (b j : ℂ)) / 2 * w ^ 2 +
            ((a j : ℂ) + Complex.I * (b j : ℂ)) / 2
            = ((a j : ℂ) - Complex.I * (b j : ℂ)) / 2 * (w * w) +
                ((a j : ℂ) + Complex.I * (b j : ℂ)) / 2 *
                  (w * Complex.exp (-(Complex.I * (t : ℂ)))) := by rw [sq, hwinv, mul_one]
        _ = w * ((a j : ℂ) * ((w + Complex.exp (-(Complex.I * (t : ℂ)))) / 2) +
              (b j : ℂ) * ((Complex.exp (-(Complex.I * (t : ℂ))) - w) * Complex.I / 2)) := by
              ring_nf
    have hprod_eval :
        (∏ j : Fin N,
          (C (((a j : ℂ) - Complex.I * (b j : ℂ)) / 2) * X ^ 2 +
           C (((a j : ℂ) + Complex.I * (b j : ℂ)) / 2))).eval w =
          Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) *
            ((∏ j : Fin N, (a j * Real.cos t + b j * Real.sin t) : ℝ) : ℂ) := by
      rw [eval_prod]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hw_pow N]
      congr 1
      push_cast
      rfl
    have hcos_part :
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (φ' : ℂ)) * w ^ (2 * N) +
          (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (φ' : ℂ))) =
          Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) * (Real.cos ((N : ℝ) * t + φ') : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      rw [hw_pow (2 * N)]
      have h1 : Complex.exp (Complex.I * (φ' : ℂ)) *
          Complex.exp (Complex.I * (((2 * N : ℕ) : ℝ) * t : ℂ)) =
          Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) *
            Complex.exp ((((N : ℝ) * t + φ' : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h2 : Complex.exp (-(Complex.I * (φ' : ℂ))) =
          Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) *
            Complex.exp (-(((N : ℝ) * t + φ' : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (φ' : ℂ)) *
            Complex.exp (Complex.I * (((2 * N : ℕ) : ℝ) * t : ℂ)) +
            (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (φ' : ℂ)))
            = (1 / 2 : ℂ) * (Complex.exp (Complex.I * (φ' : ℂ)) *
                Complex.exp (Complex.I * (((2 * N : ℕ) : ℝ) * t : ℂ))) +
              (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (φ' : ℂ))) := by ring
        _ = (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) *
                Complex.exp ((((N : ℝ) * t + φ' : ℝ) : ℂ) * Complex.I)) +
              (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) *
                Complex.exp (-(((N : ℝ) * t + φ' : ℝ) : ℂ) * Complex.I)) := by rw [h1, h2]
        _ = Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) *
              ((Complex.exp ((((N : ℝ) * t + φ' : ℝ) : ℂ) * Complex.I) +
                Complex.exp (-(((N : ℝ) * t + φ' : ℝ) : ℂ) * Complex.I)) / 2) := by
              ring
    dsimp [P]
    rw [eval_sub, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_C, eval_pow, eval_X,
      hprod_eval, hcos_part]
    dsimp [g, f]
    push_cast
    ring
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hev := hP_eval 0
    rw [hP0, eval_zero] at hev
    have hg0 : g 0 < 0 := by
      have := (hg_sign ⟨1, by omega⟩).2 (by simp)
      simpa [x] using this
    have hexp : Complex.exp (Complex.I * ((N : ℝ) * (0 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hgc : (g 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hg0)
    exact (mul_ne_zero hexp hgc) hev.symm
  have hP_deg : P.natDegree ≤ 2 * N := by
    dsimp [P]
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le (2 * N))
      · simp only [natDegree_C, Nat.zero_le]
    · refine le_trans (natDegree_C_mul_le _ _) ?_
      refine le_trans (natDegree_prod_le _ _) ?_
      have hterm_deg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          (C (((a j : ℂ) - Complex.I * (b j : ℂ)) / 2) * X ^ 2 +
           C (((a j : ℂ) + Complex.I * (b j : ℂ)) / 2)).natDegree ≤ 2 := by
        intro j _
        refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
        exact le_trans (natDegree_C_mul_le _ _) (by simp)
      refine le_trans (Finset.sum_le_sum fun j hj => hterm_deg j hj) ?_
      simp [mul_comm]
  have hsub_roots : (Finset.univ.image zRoot) ⊆ P.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨i, -, rfl⟩ := hz
    rw [Multiset.mem_toFinset, mem_roots hP_ne]
    show P.eval (zRoot i) = 0
    rw [hP_eval (r i), hr_zero i, Complex.ofReal_zero, mul_zero]
  have hcard : 2 * N + 2 ≤ P.natDegree := by
    calc
      2 * N + 2 = (Finset.univ : Finset (Fin (2 * N + 2))).card := by simp
      _ = (Finset.univ.image zRoot).card := (Finset.card_image_of_injective _ hz_inj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
  omega

private lemma upper_bound (N : ℕ) (hN : 1 ≤ N) :
    OMA.S_mo_317052.B N ≤ Real.cos (Real.pi / (2 * N)) := by
  have : Nonempty S2 := S2_nonempty
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hα0 : 0 ≤ Real.pi / (2 * (N : ℝ)) := by positivity
  have hα1 : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  unfold OMA.S_mo_317052.B
  refine ciSup_le fun p => ?_
  let F : E → ℝ := fun n => ∏ j : Fin N, ⟪(p j).1, n⟫
  have hF_cont : Continuous (fun n => |F n|) := by
    refine continuous_abs.comp ?_
    exact continuous_finsetProd _ fun j _ => continuous_const.inner continuous_id
  have hS2_ne : S2.Nonempty := ⟨(Classical.arbitrary S2).1, (Classical.arbitrary S2).2⟩
  obtain ⟨n0, hn0_mem, hn0_max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hS2_ne hF_cont.continuousOn
  obtain ⟨n1, hn1⟩ := exists_not_orthog p
  have hFn1_ne : F n1.1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hn1 j
  have hFn0_pos : 0 < |F n0| := lt_of_lt_of_le (abs_pos.mpr hFn1_ne) (hn0_max n1.2)
  have hFn0_ne : F n0 ≠ 0 := abs_pos.mp hFn0_pos
  have hbdd_inf : BddBelow (Set.range fun n : S2 =>
      ⨆ i : Fin N, OMA.S_mo_317052.projDist (p i) n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, by omega⟩ (projDist_nonneg _ _)
  refine ciInf_le_of_le hbdd_inf ⟨n0, hn0_mem⟩ ?_
  refine ciSup_le fun i => ?_
  refine projDist_le_cos_of_abs_inner_ge hα0 hα1 ?_
  set c : ℝ := ⟪(p i).1, n0⟫
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hFn0_ne
    exact Finset.prod_eq_zero (Finset.mem_univ i) hc0
  by_contra hlt
  push Not at hlt
  have hsin_le1 : Real.sin (Real.pi / (2 * N)) ≤ 1 := Real.sin_le_one _
  have hc_lt1 : |c| < 1 := lt_of_lt_of_le hlt hsin_le1
  have hc_sq_lt1 : c ^ 2 < 1 := by
    simpa [sq, sq_abs] using mul_self_lt_mul_self (abs_nonneg c) hc_lt1
  have h1c2 : 0 < 1 - c ^ 2 := by linarith
  set w : E := (p i).1 - c • n0
  have hn0_norm : ‖n0‖ = 1 := (mem_S2_iff n0).mp hn0_mem
  have hpi_norm : ‖(p i).1‖ = 1 := (mem_S2_iff (p i).1).mp (p i).2
  have hw_orth : ⟪n0, w⟫ = 0 := by
    dsimp [w]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn0_norm, real_inner_comm]
    simp [c]
  have hw_norm_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    dsimp [w]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hpi_norm, hn0_norm, inner_smul_right]
    simp only [mul_one, sq_abs]
    dsimp [c]
    ring
  have hw_norm : ‖w‖ = Real.sqrt (1 - c ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_norm_sq]
  have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact Real.sqrt_pos.mpr h1c2
  set v0 : E := ‖w‖⁻¹ • w
  have hv0_norm : ‖v0‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hw_pos)]
  have hv0_orth : ⟪n0, v0⟫ = 0 := by
    rw [inner_smul_right, hw_orth, mul_zero]
  have hpi_v0 : ⟪(p i).1, v0⟫ = Real.sqrt (1 - c ^ 2) := by
    rw [inner_smul_right]
    have hpw : ⟪(p i).1, w⟫ = 1 - c ^ 2 := by
      dsimp [w]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hpi_norm]
      dsimp [c]
      ring
    rw [hpw, hw_norm]
    have hsq : Real.sqrt (1 - c ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1c2)
    calc
      (Real.sqrt (1 - c ^ 2))⁻¹ * (1 - c ^ 2)
          = (Real.sqrt (1 - c ^ 2))⁻¹ * (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)) := by
              rw [Real.mul_self_sqrt h1c2.le]
      _ = Real.sqrt (1 - c ^ 2) := by field_simp
  set sgn : ℝ := if 0 ≤ c then -1 else 1
  have hsgn_abs : |sgn| = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  set v : E := sgn • v0
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hsgn_abs, hv0_norm, mul_one]
  have hv_orth : ⟪n0, v⟫ = 0 := by
    rw [inner_smul_right, hv0_orth, mul_zero]
  let a : Fin N → ℝ := fun j => ⟪(p j).1, n0⟫
  let b : Fin N → ℝ := fun j => ⟪(p j).1, v⟫
  have ha0 : (∏ j : Fin N, a j) ≠ 0 := hFn0_ne
  have hmax_ab : ∀ t : ℝ,
      |∏ j : Fin N, (a j * Real.cos t + b j * Real.sin t)| ≤ |∏ j : Fin N, a j| := by
    intro t
    let nt : E := Real.cos t • n0 + Real.sin t • v
    have hnt_mem : nt ∈ S2 := (mem_S2_iff nt).mpr (norm_cos_smul_add_sin_smul hn0_norm hv_norm hv_orth t)
    have hF_nt : F nt = ∏ j : Fin N, (a j * Real.cos t + b j * Real.sin t) := by
      dsimp [F, nt, a, b]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      ring
    rw [← hF_nt]
    exact hn0_max hnt_mem
  set t0 : ℝ := Real.arcsin |c|
  have ht0_pos : 0 < t0 := Real.arcsin_pos.mpr (abs_pos.mpr hc_ne)
  have ht0_lt : t0 < Real.pi / (2 * N) := by
    have h1 : Real.arcsin |c| < Real.arcsin (Real.sin (Real.pi / (2 * N))) :=
      Real.arcsin_lt_arcsin (by linarith [abs_nonneg c]) hlt (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith) hα1] at h1
  have hroot_i : a i * Real.cos t0 + b i * Real.sin t0 = 0 := by
    have hcos_t0 : Real.cos t0 = Real.sqrt (1 - c ^ 2) := by
      rw [Real.cos_arcsin, sq_abs]
    have hsin_t0 : Real.sin t0 = |c| := Real.sin_arcsin (by linarith [abs_nonneg c]) (le_of_lt hc_lt1)
    have hbi : b i = sgn * Real.sqrt (1 - c ^ 2) := by
      dsimp [b, v]
      rw [inner_smul_right, hpi_v0]
    rw [show a i = c from rfl, hbi, hcos_t0, hsin_t0]
    dsimp [sgn]
    split_ifs with hge
    · rw [abs_of_nonneg hge]; ring
    · rw [abs_of_neg (lt_of_not_ge hge)]; ring
  have hroot : (∏ j : Fin N, (a j * Real.cos t0 + b j * Real.sin t0)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hroot_i
  have hge := trig_poly_zero_lower_bound hN a b ha0 hmax_ab ht0_pos hroot
  linarith

end OMAProof_mo_317052

theorem OMA.solution : type_of% @OMA.S_mo_317052.main := by
  intro N hN
  exact le_antisymm (OMAProof_mo_317052.upper_bound N hN) (OMAProof_mo_317052.lower_bound N hN)
