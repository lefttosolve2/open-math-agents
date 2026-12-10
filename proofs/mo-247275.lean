import OMAStatements.S_mo_247275
import Mathlib

namespace OMA.W260

open MeasureTheory Filter Topology

theorem core (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k < 1) (a : ℕ → ℕ → ℝ)
    (ha : ∀ N k, 0 ≤ a N k) (hs : ∀ N, HasSum (a N) 1)
    (hF : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N => ∑' k, if x k ≤ b then a N k else 0) atTop (𝓝 b))
    (m : ℤ) (hm : m ≠ 0) :
    Tendsto (fun N => ∑' k, (a N k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * x k))
      atTop (𝓝 0) := by
  set e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * m * t) with he
  have he_norm : ∀ t, ‖e t‖ = 1 := by
    intro t
    have : (2 * Real.pi * Complex.I * m * t : ℂ) = ((2 * Real.pi * m * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [he]
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he_cont : Continuous e := by
    simp only [he]; fun_prop
  have sumP : ∀ (N : ℕ) (c : ℕ → ℂ), (∀ k, ‖c k‖ ≤ 1) →
      Summable (fun k => (a N k : ℂ) * c k) := by
    intro N c hc
    refine Summable.of_norm_bounded (hs N).summable fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha N k)]
    exact mul_le_of_le_one_right (ha N k) (hc k)
  have sumI : ∀ (N : ℕ) (p : ℕ → Prop) [DecidablePred p],
      Summable (fun k => if p k then a N k else 0) := by
    intro N p _
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hs N).summable
    · split_ifs
      · exact ha N k
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact ha N k
  set F : ℕ → ℝ → ℝ := fun N b => ∑' k, if x k ≤ b then a N k else 0 with hFdef
  have hF' : ∀ b ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun N => F N b) atTop (𝓝 b) := by
    intro b hb
    rcases eq_or_lt_of_le hb.1 with h0 | h0
    · subst h0
      rw [tendsto_order]
      constructor
      · intro c hc
        exact Eventually.of_forall fun N => lt_of_lt_of_le hc
          (tsum_nonneg fun k => by split_ifs; exact ha N k; exact le_rfl)
      · intro c hc
        have hb1 : min c 1 / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
          constructor
          · have : 0 < min c 1 := lt_min hc one_pos
            linarith
          · have : min c 1 ≤ 1 := min_le_right _ _
            linarith
        have hbc : min c 1 / 2 < c := by
          have : min c 1 ≤ c := min_le_left _ _
          have : 0 < min c 1 := lt_min hc one_pos
          linarith
        filter_upwards [(tendsto_order.1 (hF _ hb1)).2 c hbc] with N hN
        refine lt_of_le_of_lt ?_ hN
        refine hasSum_le (fun k => ?_) (sumI N (fun k => x k ≤ 0)).hasSum
          (sumI N (fun k => x k ≤ min c 1 / 2)).hasSum
        by_cases h1 : x k ≤ 0
        · have h2 : x k ≤ min c 1 / 2 := le_trans h1 hb1.1.le
          simp [h1, h2]
        · simp only [h1, if_false]
          split_ifs
          · exact ha N k
          · exact le_rfl
    · rcases eq_or_lt_of_le hb.2 with h1 | h1
      · subst h1
        have : ∀ N, F N 1 = 1 := by
          intro N
          have : (fun k => if x k ≤ 1 then a N k else 0) = a N := by
            funext k; rw [if_pos (hx k).2.le]
          simp only [hFdef]
          rw [this, (hs N).tsum_eq]
        simp only [this]
        exact tendsto_const_nhds
      · exact hF b ⟨h0, h1⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (he_cont.continuousOn (s := Set.Icc 0 1)))
    (ε / 2) (by linarith)
  set M : ℕ := max ⌈1 / δ⌉₊ m.natAbs + 1 with hMdef
  have hM1 : 1 / δ < M := by
    have h1 : 1 / δ ≤ ⌈1 / δ⌉₊ := Nat.le_ceil _
    have h2 : (⌈1 / δ⌉₊ : ℝ) ≤ (max ⌈1 / δ⌉₊ m.natAbs : ℕ) := by exact_mod_cast le_max_left _ _
    rw [hMdef]; push_cast; push_cast at h2; linarith
  have hM2 : m.natAbs < M := by
    have := le_max_right ⌈1 / δ⌉₊ m.natAbs
    omega
  have hMpos : (0 : ℝ) < M := by
    have : 0 < 1 / δ := by positivity
    linarith
  have hMinv : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hMpos]
    rw [div_lt_iff₀ hδ] at hM1
    linarith
  set jk : ℕ → ℕ := fun k => ⌈(M : ℝ) * x k⌉₊ with hjk
  have hjk_le : ∀ k, jk k ≤ M := by
    intro k
    refine Nat.ceil_le.2 ?_
    have := (hx k).2
    nlinarith
  have hjk_iff : ∀ k (n : ℕ), x k ≤ (n : ℝ) / M ↔ jk k ≤ n := by
    intro k n
    rw [hjk]
    simp only [Nat.ceil_le]
    rw [le_div_iff₀ hMpos, mul_comm]
  set y : ℕ → ℝ := fun k => (jk k : ℝ) / M with hy
  have hy1 : ∀ k, x k ≤ y k := fun k => (hjk_iff k (jk k)).2 le_rfl
  have hy2 : ∀ k, y k < x k + 1 / M := by
    intro k
    have h1 : (jk k : ℝ) < M * x k + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hMpos.le (hx k).1)
    simp only [hy]
    rw [div_lt_iff₀ hMpos]
    have : (x k + 1 / (M : ℝ)) * M = M * x k + 1 := by field_simp
    rw [this]; exact h1
  have hy01 : ∀ k, y k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    refine ⟨div_nonneg (Nat.cast_nonneg _) hMpos.le, ?_⟩
    simp only [hy]
    rw [div_le_one hMpos]
    exact_mod_cast hjk_le k
  have hclose : ∀ k, ‖e (x k) - e (y k)‖ ≤ ε / 2 := by
    intro k
    have hd : dist (x k) (y k) < δ := by
      rw [Real.dist_eq, abs_lt]
      have := hy1 k; have := hy2 k
      constructor <;> linarith
    have := hUC (x k) ⟨(hx k).1, (hx k).2.le⟩ (y k) (hy01 k) hd
    rw [dist_eq_norm] at this
    exact this.le
  set W : ℕ → ℕ → ℝ := fun N j => ∑' k, if jk k = j then a N k else 0 with hW
  have hW0 : ∀ N, W N 0 = F N 0 := by
    intro N
    simp only [hW, hFdef]
    refine tsum_congr fun k => ?_
    have : x k ≤ 0 ↔ jk k = 0 := by
      have := hjk_iff k 0
      simp only [Nat.cast_zero, zero_div] at this
      rw [this]; omega
    rw [if_congr this rfl rfl]
  have hWs : ∀ N j, W N (j + 1) = F N ((j + 1 : ℕ) / M) - F N ((j : ℕ) / M) := by
    intro N j
    have h1 := (sumI N (fun k => x k ≤ ((j + 1 : ℕ) : ℝ) / M)).hasSum
    have h0 := (sumI N (fun k => x k ≤ ((j : ℕ) : ℝ) / M)).hasSum
    have := (h1.sub h0).tsum_eq
    simp only [hW, hFdef]
    rw [← this]
    refine tsum_congr fun k => ?_
    simp only [hjk_iff]
    split_ifs <;> first | (exfalso; omega) | simp
  have hR : ∀ N, (∑' k, (a N k : ℂ) * e (y k)) =
      ∑ j ∈ Finset.range (M + 1), (W N j : ℂ) * e ((j : ℝ) / M) := by
    intro N
    have hj : ∀ j ∈ Finset.range (M + 1),
        HasSum (fun k => ((if jk k = j then a N k else 0 : ℝ) : ℂ) * e ((j : ℝ) / M))
          ((W N j : ℂ) * e ((j : ℝ) / M)) := by
      intro j _
      exact (Complex.hasSum_ofReal.2 (sumI N (fun k => jk k = j)).hasSum).mul_right _
    have := (hasSum_sum hj).tsum_eq
    rw [← this]
    refine tsum_congr fun k => ?_
    rw [Finset.sum_eq_single (jk k)]
    · rw [if_pos rfl]
    · intro j _ hne
      rw [if_neg (Ne.symm hne)]; simp
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hjk_le k))) hnot
  have hgeom : ∑ j ∈ Finset.range M, (((1 / M : ℝ) : ℂ)) * e (((j + 1 : ℕ) : ℝ) / M) = 0 := by
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / M) with hζ
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hpow : ∀ n : ℕ, e ((n : ℝ) / M) = ζ ^ n := by
      intro n
      simp only [he, hζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have hζM : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul]
      have : (M : ℂ) * (2 * Real.pi * Complex.I * m / M) = m * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hζ1 : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      have h2 : (m : ℂ) = n * M := by
        field_simp at hn
        linear_combination hn
      have h4 : m = n * M := by exact_mod_cast h2
      have h5 : m.natAbs = n.natAbs * M := by
        rw [h4, Int.natAbs_mul, Int.natAbs_natCast]
      rcases Nat.eq_zero_or_pos n.natAbs with h6 | h6
      · rw [h6, zero_mul] at h5
        exact hm (Int.natAbs_eq_zero.1 h5)
      · have : M ≤ n.natAbs * M := Nat.le_mul_of_pos_left _ h6
        omega
    have hsum : ∑ j ∈ Finset.range M, ζ ^ j = 0 := by
      have := geom_sum_mul ζ M
      rw [hζM, sub_self] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) hζ1
    simp only [hpow]
    rw [← Finset.mul_sum]
    have : ∑ j ∈ Finset.range M, ζ ^ (j + 1) = ζ * ∑ j ∈ Finset.range M, ζ ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsum, mul_zero, mul_zero]
  have hRlim : Tendsto (fun N => ∑ j ∈ Finset.range (M + 1), (W N j : ℂ) * e ((j : ℝ) / M))
      atTop (𝓝 0) := by
    have hsplit : ∀ N, ∑ j ∈ Finset.range (M + 1), (W N j : ℂ) * e ((j : ℝ) / M) =
        ∑ j ∈ Finset.range M, (W N (j + 1) : ℂ) * e (((j + 1 : ℕ) : ℝ) / M) +
          (W N 0 : ℂ) * e (((0 : ℕ) : ℝ) / M) := fun N => Finset.sum_range_succ' _ _
    simp only [hsplit]
    have h0 : Tendsto (fun N => (W N 0 : ℂ) * e (((0 : ℕ) : ℝ) / M)) atTop (𝓝 (((0 : ℝ) : ℂ) * e (((0 : ℕ) : ℝ) / M))) := by
      refine Tendsto.mul_const _ ((Complex.continuous_ofReal.tendsto _).comp ?_)
      simp only [hW0]
      exact hF' 0 ⟨le_rfl, zero_le_one⟩
    have h1 : Tendsto (fun N => ∑ j ∈ Finset.range M, (W N (j + 1) : ℂ) * e (((j + 1 : ℕ) : ℝ) / M))
        atTop (𝓝 (∑ j ∈ Finset.range M, (((1 / M : ℝ) : ℂ)) * e (((j + 1 : ℕ) : ℝ) / M))) := by
      refine tendsto_finsetSum _ fun j hj => ?_
      refine Tendsto.mul_const _ ((Complex.continuous_ofReal.tendsto _).comp ?_)
      have hjM : j + 1 ≤ M := Finset.mem_range.1 hj
      have e1 : (1 / M : ℝ) = ((j + 1 : ℕ) : ℝ) / M - ((j : ℕ) : ℝ) / M := by
        push_cast; ring
      rw [e1]
      simp only [hWs]
      refine Tendsto.sub (hF' _ ⟨by positivity, ?_⟩) (hF' _ ⟨by positivity, ?_⟩)
      · rw [div_le_one hMpos]; exact_mod_cast hjM
      · rw [div_le_one hMpos]; exact_mod_cast (Nat.le_of_succ_le hjM)
    have := h1.add h0
    rw [hgeom] at this
    simpa using this
  have hbound : ∀ N, ‖(∑' k, (a N k : ℂ) * e (x k)) - ∑' k, (a N k : ℂ) * e (y k)‖ ≤ ε / 2 := by
    intro N
    have s1 := sumP N (fun k => e (x k)) (fun k => (he_norm _).le)
    have s2 := sumP N (fun k => e (y k)) (fun k => (he_norm _).le)
    have hd := (s1.hasSum.sub s2.hasSum)
    rw [← hd.tsum_eq]
    have hle : ∀ k, ‖(a N k : ℂ) * e (x k) - (a N k : ℂ) * e (y k)‖ ≤ a N k * (ε / 2) := by
      intro k
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha N k)]
      exact mul_le_mul_of_nonneg_left (hclose k) (ha N k)
    have hsn : Summable (fun k => ‖(a N k : ℂ) * e (x k) - (a N k : ℂ) * e (y k)‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle ((hs N).summable.mul_right _)
    calc ‖∑' k, ((a N k : ℂ) * e (x k) - (a N k : ℂ) * e (y k))‖
        ≤ ∑' k, ‖(a N k : ℂ) * e (x k) - (a N k : ℂ) * e (y k)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ 1 * (ε / 2) := hasSum_le hle hsn.hasSum ((hs N).mul_right _)
      _ = ε / 2 := one_mul _
  filter_upwards [(Metric.tendsto_nhds.1 hRlim) (ε / 2) (by linarith)] with N hN
  rw [dist_zero_right] at hN ⊢
  have h1 := hbound N
  rw [← hR N] at hN
  calc ‖∑' k, (a N k : ℂ) * e (x k)‖
      = ‖((∑' k, (a N k : ℂ) * e (x k)) - ∑' k, (a N k : ℂ) * e (y k)) +
          ∑' k, (a N k : ℂ) * e (y k)‖ := by rw [sub_add_cancel]
    _ ≤ ε / 2 + ‖∑' k, (a N k : ℂ) * e (y k)‖ := (norm_add_le _ _).trans (by linarith)
    _ < ε := by linarith

open OMA.S_mo_247275

noncomputable abbrev H2 := Lp ℂ 2 circleHaar

noncomputable def U (γ : ℝ) (k : ℕ) : H2 →+ H2 :=
  Lp.compMeasurePreserving (rotPow γ k)
    (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)))

theorem wA_def (γ : ℝ) (a : ℕ → ℕ → ℝ) (N : ℕ) (f : H2) :
    weightedAvg γ a N f = ∑' k : ℕ, (a N k : ℂ) • U γ k f := rfl

theorem normU (γ : ℝ) (k : ℕ) (g : H2) : ‖U γ k g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving _ _

theorem U_smul (γ : ℝ) (k : ℕ) (c : ℂ) (g : H2) : U γ k (c • g) = c • U γ k g :=
  (Lp.compMeasurePreservingₗ ℂ (rotPow γ k)
    (MeasureTheory.measurePreserving_add_right circleHaar
      (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)))).map_smul c g

theorem U_fourier (γ : ℝ) (k : ℕ) (m : ℤ) :
    U γ k (fourierLp (T := (1 : ℝ)) 2 m) =
      (fourier m ((((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) : ℂ) • fourierLp (T := (1 : ℝ)) 2 m := by
  have hmp := MeasureTheory.measurePreserving_add_right circleHaar
    (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))
  apply Lp.ext
  have h1 : U γ k (fourierLp (T := (1 : ℝ)) 2 m) =ᵐ[circleHaar]
      (fourierLp (T := (1 : ℝ)) 2 m) ∘ (rotPow γ k) := Lp.coeFn_compMeasurePreserving _ hmp
  have h2 := coeFn_fourierLp (T := (1 : ℝ)) 2 m
  have h3 : (fourierLp (T := (1 : ℝ)) 2 m : AddCircle (1 : ℝ) → ℂ) ∘ (rotPow γ k) =ᵐ[circleHaar]
      (fourier m) ∘ (rotPow γ k) := hmp.quasiMeasurePreserving.ae_eq_comp h2
  have h4 := Lp.coeFn_smul (fourier m ((((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) : ℂ)
    (fourierLp (T := (1 : ℝ)) 2 m)
  filter_upwards [h1, h2, h3, h4] with x e1 e2 e3 e4
  rw [e1, e3, e4]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, e2, rotPow]
  simp_rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

section

variable (γ : ℝ) (a : ℕ → ℕ → ℝ) (ha : ∀ N k : ℕ, 0 ≤ a N k) (hs : ∀ N : ℕ, HasSum (a N) 1)

include ha hs

theorem sumU (N : ℕ) (g : H2) : Summable (fun k => (a N k : ℂ) • U γ k g) := by
  refine Summable.of_norm_bounded ((hs N).summable.mul_right ‖g‖) fun k => ?_
  rw [norm_smul, normU, Complex.norm_real, Real.norm_of_nonneg (ha N k)]

theorem wA_norm (N : ℕ) (g : H2) : ‖weightedAvg γ a N g‖ ≤ ‖g‖ := by
  rw [wA_def]
  have hsn : Summable (fun k => ‖(a N k : ℂ) • U γ k g‖) := by
    refine ((hs N).summable.mul_right ‖g‖).congr fun k => ?_
    rw [norm_smul, normU, Complex.norm_real, Real.norm_of_nonneg (ha N k)]
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  have : ∀ k, ‖(a N k : ℂ) • U γ k g‖ = a N k * ‖g‖ := fun k => by
    rw [norm_smul, normU, Complex.norm_real, Real.norm_of_nonneg (ha N k)]
  simp only [this]
  rw [((hs N).mul_right ‖g‖).tsum_eq, one_mul]

theorem wA_sub (N : ℕ) (f g : H2) :
    weightedAvg γ a N f - weightedAvg γ a N g = weightedAvg γ a N (f - g) := by
  simp only [wA_def]
  rw [← ((sumU γ a ha hs N f).hasSum.sub (sumU γ a ha hs N g).hasSum).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [map_sub, smul_sub]

theorem wA_add (N : ℕ) (f g : H2) :
    weightedAvg γ a N (f + g) = weightedAvg γ a N f + weightedAvg γ a N g := by
  simp only [wA_def]
  rw [← ((sumU γ a ha hs N f).hasSum.add (sumU γ a ha hs N g).hasSum).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [map_add, smul_add]

theorem wA_smul (N : ℕ) (c : ℂ) (f : H2) :
    weightedAvg γ a N (c • f) = c • weightedAvg γ a N f := by
  simp only [wA_def]
  rw [← ((sumU γ a ha hs N f).hasSum.const_smul c).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [U_smul, smul_comm]

theorem wA_fourier (N : ℕ) (m : ℤ) :
    weightedAvg γ a N (fourierLp (T := (1 : ℝ)) 2 m) =
      (∑' k : ℕ, (a N k : ℂ) * (fourier m ((((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) : ℂ)) •
        fourierLp (T := (1 : ℝ)) 2 m := by
  rw [wA_def]
  have hsum : Summable (fun k : ℕ =>
      (a N k : ℂ) * (fourier m ((((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) : ℂ)) := by
    refine Summable.of_norm_bounded (hs N).summable fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha N k), fourier_apply, Circle.norm_coe,
      mul_one]
  rw [← (hsum.hasSum.smul_const (fourierLp (T := (1 : ℝ)) 2 m)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [U_fourier, smul_smul]

end

theorem four_exp (m : ℤ) (t : ℝ) : (fourier m ((t : ℝ) : AddCircle (1 : ℝ)) : ℂ) =
    Complex.exp (2 * Real.pi * Complex.I * m * (Int.fract t : ℝ)) := by
  rw [fourier_coe_apply]
  have ht : (t : ℂ) = ((Int.fract t : ℝ) : ℂ) + ((⌊t⌋ : ℤ) : ℂ) := by
    have := Int.fract_add_floor t
    exact_mod_cast this.symm
  rw [ht]
  have : 2 * (Real.pi : ℂ) * Complex.I * m * (((Int.fract t : ℝ) : ℂ) + ((⌊t⌋ : ℤ) : ℂ)) / ((1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * m * (Int.fract t : ℝ) + ((m * ⌊t⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem lpmain (γ : ℝ) (a : ℕ → ℕ → ℝ) (ha : ∀ N k : ℕ, 0 ≤ a N k)
    (hs : ∀ N : ℕ, HasSum (a N) 1)
    (hF : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun N => ∑' k : ℕ, if Int.fract ((k : ℝ) * γ) ≤ b then a N k else 0)
          atTop (𝓝 b)) (f : H2) :
    Tendsto (fun N => weightedAvg γ a N f) atTop
      (𝓝 ((∫ x, f x ∂circleHaar) • (fourierLp (T := (1 : ℝ)) 2 0))) := by
  have hint : ∀ g : H2, (∫ x, g x ∂circleHaar) = inner ℂ (fourierLp (T := (1 : ℝ)) 2 0) g := by
    intro g
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 0] with x hx
    rw [hx]
    simp
  rw [hint]
  set P : H2 → H2 := fun g => (inner ℂ (fourierLp (T := (1 : ℝ)) 2 0) g : ℂ) • fourierLp (T := (1 : ℝ)) 2 0 with hP
  have hPc : Continuous P := by
    simp only [hP]; fun_prop
  have hlip : ∀ N, LipschitzWith 1 (weightedAvg γ a N) := by
    intro N
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, wA_sub γ a ha hs]
    exact wA_norm γ a ha hs N _
  have hclosed : IsClosed {g : H2 | Tendsto (fun N => weightedAvg γ a N g) atTop (𝓝 (P g))} :=
    Equicontinuous.isClosed_setOfPred_tendsto
      (LipschitzWith.uniformEquicontinuous _ 1 hlip).equicontinuous hPc
  have hbase : ∀ m : ℤ, Tendsto (fun N => weightedAvg γ a N (fourierLp (T := (1 : ℝ)) 2 m)) atTop
      (𝓝 (P (fourierLp (T := (1 : ℝ)) 2 m))) := by
    intro m
    have horth := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ))) 0 m
    simp only [hP, wA_fourier γ a ha hs]
    rw [horth]
    by_cases hm : m = 0
    · subst hm
      have : ∀ N, (∑' k : ℕ, (a N k : ℂ) *
          (fourier 0 ((((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) : ℂ)) = 1 := by
        intro N
        simp only [fourier_zero, mul_one]
        exact (Complex.hasSum_ofReal.2 (hs N)).tsum_eq
      simp only [this]
      simp
    · have hc := core (fun k => Int.fract ((k : ℝ) * γ))
        (fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) a ha hs hF m hm
      simp only [four_exp]
      have := hc.smul_const (fourierLp (T := (1 : ℝ)) 2 m)
      rw [if_neg (Ne.symm hm)]
      simpa using this
  have hspan : (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 2)) : Set H2) ⊆
      {g : H2 | Tendsto (fun N => weightedAvg γ a N g) atTop (𝓝 (P g))} := by
    intro g hg
    refine Submodule.span_induction (p := fun g _ =>
      Tendsto (fun N => weightedAvg γ a N g) atTop (𝓝 (P g))) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨m, rfl⟩
      exact hbase m
    · have : ∀ N, weightedAvg γ a N (0 : H2) = 0 := fun N => by
        have := wA_smul γ a ha hs N 0 0
        simpa using this
      simp only [this, hP, inner_zero_right, zero_smul]
      exact tendsto_const_nhds
    · intro u v _ _ hu hv
      simp only [wA_add γ a ha hs]
      have : P (u + v) = P u + P v := by simp only [hP, inner_add_right, add_smul]
      rw [this]
      exact hu.add hv
    · intro c u _ hu
      simp only [wA_smul γ a ha hs]
      have : P (c • u) = c • P u := by simp only [hP, inner_smul_right, mul_smul]
      rw [this]
      exact hu.const_smul c
  have htop : f ∈ closure (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 2)) : Set H2) := by
    rw [← Submodule.topologicalClosure_coe,
      span_fourierLp_closure_eq_top (by norm_num : (2 : ENNReal) ≠ ⊤)]
    trivial
  exact (hclosed.closure_subset_iff.2 hspan) htop

end OMA.W260

theorem OMA.solution : type_of% @OMA.S_mo_247275.main :=
  fun γ _ a ha hs hF f => OMA.W260.lpmain γ a ha hs hF f
