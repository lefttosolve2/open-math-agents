import OMAStatements.S_oeis_a395836

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped Topology BigOperators
open PowerSeries Finset Filter

private abbrev PS := PowerSeries

namespace A395837Proof

private lemma cmn {A B : PS ℤ}
    (hA : ∀ k, 0 ≤ coeff k A) (hB : ∀ k, 0 ≤ coeff k B) (k : ℕ) :
    0 ≤ coeff k (A * B) := by
  rw [coeff_mul]
  exact sum_nonneg fun p _ => mul_nonneg (hA p.1) (hB p.2)

private lemma cpn {A : PS ℤ} (hA : ∀ k, 0 ≤ coeff k A) :
    ∀ m k, 0 ≤ coeff k (A ^ m)
  | 0, k => by
    rw [pow_zero, coeff_one]
    split_ifs <;> omega
  | m + 1, k => by
    rw [pow_succ]
    exact cmn (cpn hA m) hA k

private lemma cxn (k : ℕ) : 0 ≤ coeff k (X : PS ℤ) := by
  rw [coeff_X]
  split_ifs <;> omega

private noncomputable def cR (k : ℕ) (A : PS ℤ) : ℝ := (coeff k A : ℤ)

private lemma cRn {A : PS ℤ} (hA : ∀ k, 0 ≤ coeff k A) (k : ℕ) :
    0 ≤ cR k A := by
  dsimp only [cR]
  exact_mod_cast hA k

private lemma hms {A B : PS ℤ} {x : ℝ}
    (hA : ∀ k, 0 ≤ coeff k A) (hB : ∀ k, 0 ≤ coeff k B) (hx : 0 ≤ x)
    (hsA : Summable fun k => cR k A * x ^ k)
    (hsB : Summable fun k => cR k B * x ^ k) :
    HasSum (fun k => cR k (A * B) * x ^ k)
      ((∑' k, cR k A * x ^ k) * (∑' k, cR k B * x ^ k)) := by
  let u : ℕ → ℝ := fun k => cR k A * x ^ k
  let v : ℕ → ℝ := fun k => cR k B * x ^ k
  have hu0 : ∀ k, 0 ≤ u k := fun k => mul_nonneg (cRn hA k) (pow_nonneg hx k)
  have hv0 : ∀ k, 0 ≤ v k := fun k => mul_nonneg (cRn hB k) (pow_nonneg hx k)
  have cs : Summable fun k => ‖u k‖ := hsA.congr fun k => by rw [Real.norm_of_nonneg (hu0 k)]
  have ct : Summable fun k => ‖v k‖ := hsB.congr fun k => by rw [Real.norm_of_nonneg (hv0 k)]
  have df := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm cs ct
  have dg : Summable fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u kl.1 * v kl.2 := by
    refine summable_of_sum_range_le
      (fun k => sum_nonneg fun kl _ => mul_nonneg (hu0 kl.1) (hv0 kl.2))
      (c := (∑' i, u i) * (∑' j, v j)) fun N => ?_
    calc ∑ k ∈ range N, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u kl.1 * v kl.2
        = ∑ kl ∈ (range N).biUnion Finset.HasAntidiagonal.antidiagonal, u kl.1 * v kl.2 := by
            rw [sum_biUnion]
            intro i _ j _ hij
            refine disjoint_left.mpr fun p hpi hpj => hij ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpi hpj
            omega
      _ ≤ ∑ kl ∈ range N ×ˢ range N, u kl.1 * v kl.2 := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
              (fun p _ _ => mul_nonneg (hu0 p.1) (hv0 p.2))
            rw [mem_biUnion] at hp
            obtain ⟨k, hk, hpk⟩ := hp
            rw [mem_range] at hk
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpk
            rw [mem_product, mem_range, mem_range]
            omega
      _ = (∑ i ∈ range N, u i) * (∑ j ∈ range N, v j) := by
            rw [sum_product, sum_mul]
            refine sum_congr rfl fun i _ => by rw [mul_sum]
      _ ≤ (∑' i, u i) * (∑' j, v j) :=
            mul_le_mul (hsA.sum_le_tsum _ fun i _ => hu0 i)
              (hsB.sum_le_tsum _ fun j _ => hv0 j)
              (sum_nonneg fun j _ => hv0 j) (tsum_nonneg hu0)
  have heq : (fun k => cR k (A * B) * x ^ k) =
      (fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u kl.1 * v kl.2) := by
    ext k
    dsimp only [cR, u, v]
    rw [coeff_mul, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [Int.cast_mul, ← hkl, pow_add]
    ring
  rw [heq, df]
  exact dg.hasSum

private lemma hps {A : PS ℤ} {x : ℝ}
    (hA : ∀ k, 0 ≤ coeff k A) (hx : 0 ≤ x)
    (hsA : Summable fun k => cR k A * x ^ k) :
    ∀ m, HasSum (fun k => cR k (A ^ m) * x ^ k) ((∑' k, cR k A * x ^ k) ^ m)
  | 0 => by
    have h1 : (fun k => cR k (1 : PS ℤ) * x ^ k) =
        fun k => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      dsimp only [cR]
      rw [coeff_one]
      split_ifs with hk <;> simp [hk]
    rw [pow_zero, pow_zero, h1]
    exact hasSum_ite_eq 0 1
  | m + 1 => by
    rw [pow_succ, pow_succ]
    have ihm := hps hA hx hsA m
    have dz := hms (cpn hA m) hA hx ihm.summable hsA
    rwa [ihm.tsum_eq] at dz

private lemma hxs {A : PS ℤ} {x : ℝ}
    (hsA : Summable fun k => cR k A * x ^ k) :
    HasSum (fun k => cR k (X * A) * x ^ k) (x * ∑' k, cR k A * x ^ k) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, cR, coeff_zero_X_mul, Int.cast_zero, zero_mul, sub_zero]
  have cu : (fun k => ((coeff (k + 1) (X * A) : ℤ) : ℝ) * x ^ (k + 1)) =
      fun k => x * (cR k A * x ^ k) := by
    ext k
    dsimp only [cR]
    rw [coeff_succ_X_mul, pow_succ]
    ring
  rw [cu]
  exact hsA.hasSum.mul_left x

private lemma hxps {A : PS ℤ} {x : ℝ}
    (hsA : Summable fun k => cR k A * x ^ k) :
    ∀ m, HasSum (fun k => cR k (X ^ m * A) * x ^ k)
      (x ^ m * ∑' k, cR k A * x ^ k)
  | 0 => by simpa using hsA.hasSum
  | m + 1 => by
    have ihm := hxps hsA m
    have h := hxs ihm.summable
    rw [ihm.tsum_eq] at h
    convert h using 1
    · ext k
      rw [pow_succ', mul_assoc]
    · rw [pow_succ']
      ring

private lemma clc {n : ℕ} (hn : 2 ≤ n) {F : PS ℤ}
    (hF : F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n))
    (bo : ∀ k, 0 ≤ coeff k F) :
    ∀ k, coeff k F ≤ (catalan k : ℤ) := by
  have bh : ∀ k, 0 ≤ coeff k (X ^ n * F ^ (2 * n)) :=
    cmn (cpn cxn n) (cpn bo (2 * n))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have h0 : coeff 0 F = 1 := by
        rw [coeff_zero_eq_constantCoeff, hF]
        simp [constantCoeff_X, zero_pow (by omega : n ≠ 0)]
      rw [h0]
      simp [catalan_zero]
    | succ k =>
      have hle : coeff (k + 1) F ≤ coeff k (F ^ 2) := by
        conv_lhs => rw [hF]
        rw [map_sub, map_add, coeff_one]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_succ_X_mul]
        have := bh (k + 1)
        omega
      calc coeff (k + 1) F
          ≤ coeff k (F ^ 2) := hle
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 F * coeff p.2 F := by
            rw [sq, coeff_mul]
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (catalan p.1 : ℤ) * (catalan p.2 : ℤ) := by
            refine sum_le_sum fun p hp => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            exact mul_le_mul (ih p.1 (by omega)) (ih p.2 (by omega))
              (bo p.2) (Nat.cast_nonneg _)
        _ = (catalan (k + 1) : ℤ) := by
            rw [catalan_succ', Nat.cast_sum]
            refine sum_congr rfl fun p _ => by simp

private lemma main_proof (n : ℕ) (hn : 2 ≤ n) (F : PS ℤ)
    (hF : F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)) :
    ∃ k : ℕ, coeff k F < 0 := by
  by_contra hneg
  push Not at hneg
  -- a k = cR k F ≥ 0
  let a : ℕ → ℝ := fun k => cR k F
  have aa : ∀ k, 0 ≤ a k := cRn hneg
  have cg : a 0 = 1 := by
    dsimp only [a, cR]
    have h0 : coeff 0 F = 1 := by
      rw [coeff_zero_eq_constantCoeff, hF]
      simp [constantCoeff_X, zero_pow (by omega : n ≠ 0)]
    exact_mod_cast h0
  have am : ∀ k, a k ≤ (4 : ℝ) ^ k := fun k => by
    have h1 : coeff k F ≤ (catalan k : ℤ) := clc hn hF hneg k
    have h2 : catalan k ≤ 4 ^ k := by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k)
    have h3 : cR k F ≤ (catalan k : ℝ) := by dsimp only [cR]; exact_mod_cast h1
    have h4 : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast h2
    exact h3.trans h4
  -- Define S and f
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ Summable fun k => a k * x ^ k}
  let f : ℝ → ℝ := fun x => ∑' k, a k * x ^ k
  -- Functional equation on S
  have cv : F + X ^ n * F ^ (2 * n) = 1 + X * F ^ 2 := by
    linear_combination hF
  have ak : ∀ x ∈ S, f x + x ^ n * (f x) ^ (2 * n) = 1 + x * (f x) ^ 2 := by
    intro x ⟨hx0, hsx⟩
    have hF2 := hps hneg hx0 hsx 2
    have dh := hxs hF2.summable
    rw [hF2.tsum_eq] at dh
    have di := hps hneg hx0 hsx (2 * n)
    have bv := hxps di.summable n
    rw [di.tsum_eq] at bv
    have h1 : HasSum (fun k => cR k (1 : PS ℤ) * x ^ k) 1 := by
      have := hps hneg hx0 hsx 0
      simpa using this
    have dj := hsx.hasSum.add bv
    have ea := h1.add dh
    have heq : (fun k => cR k F * x ^ k + cR k (X ^ n * F ^ (2 * n)) * x ^ k) =
        (fun k => cR k (1 : PS ℤ) * x ^ k +
          cR k (X * F ^ 2) * x ^ k) := by
      ext k
      dsimp only [cR]
      have hck := congrArg (fun P => ((coeff k P : ℤ) : ℝ) * x ^ k) cv
      simp only [map_add, Int.cast_add, add_mul] at hck
      exact hck
    rw [heq] at dj
    exact dj.unique ea
  have ac : ∀ x ∈ S, 1 ≤ f x := by
    intro x ⟨hx0, hsx⟩
    have h0 : a 0 * x ^ 0 ≤ ∑' k, a k * x ^ k :=
      hsx.le_tsum 0 fun k _ => mul_nonneg (aa k) (pow_nonneg hx0 k)
    simpa [f, cg] using h0
  have ag : ∀ x ∈ S, x * (f x) ^ 2 ≤ 1 := by
    intro x hx
    have hf1 := ac x hx
    have heq := ak x hx
    set t := x * (f x) ^ 2
    have htn : x ^ n * (f x) ^ (2 * n) = t ^ n := by
      dsimp only [t]
      rw [mul_pow, ← pow_mul, mul_comm 2 n]
    rw [htn] at heq
    have hle : t ^ n ≤ t := by linarith
    by_contra ht1
    push Not at ht1
    have hlt : t ^ 1 < t ^ n := pow_lt_pow_right₀ ht1 (by omega : 1 < n)
    rw [pow_one] at hlt
    linarith
  have av : ∀ x ∈ S, x ≤ 1 := by
    intro x hx
    have hf1 := ac x hx
    have ht1 := ag x hx
    have h1 : 1 ≤ (f x) ^ 2 := by nlinarith
    have h2 : x * 1 ≤ x * (f x) ^ 2 := mul_le_mul_of_nonneg_left h1 hx.1
    linarith
  have bs : ∀ x ∈ S, f x ≤ 2 := by
    intro x hx
    have heq := ak x hx
    have ht1 := ag x hx
    have htn_nonneg : 0 ≤ x ^ n * (f x) ^ (2 * n) :=
      mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg (by linarith [ac x hx]) (2 * n))
    linarith
  -- 1/8 ∈ S
  have bp : (1 / 8 : ℝ) ∈ S := by
    refine ⟨by norm_num, ?_⟩
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (aa k) (by positivity))
      (fun k => ?_) (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    calc a k * (1 / 8 : ℝ) ^ k
        ≤ 4 ^ k * (1 / 8 : ℝ) ^ k := mul_le_mul_of_nonneg_right (am k) (by positivity)
      _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have bw : BddAbove S := ⟨1, av⟩
  have ai : S.Nonempty := ⟨1 / 8, bp⟩
  -- Define R = sSup S
  let R : ℝ := sSup S
  have hR_ge : (1 / 8 : ℝ) ≤ R := le_csSup bw bp
  have an : 0 < R := by linarith
  have hR_le : R ≤ 1 := csSup_le ai av
  -- Downward closed on [0, ∞)
  have ch : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → x ∈ S → y ∈ S := by
    intro x y hy0 hyx ⟨hx0, hsx⟩
    refine ⟨hy0, Summable.of_nonneg_of_le (fun k => mul_nonneg (aa k) (pow_nonneg hy0 k))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyx k) (aa k)) hsx⟩
  have ao : ∀ y, 0 ≤ y → y < R → y ∈ S := by
    intro y hy0 hyR
    obtain ⟨z, hzS, hyz⟩ := exists_lt_of_lt_csSup ai hyR
    exact ch hy0 hyz.le hzS
  -- R ∈ S by monotone convergence / partial sums ≤ 2
  have af : R ∈ S := by
    refine ⟨an.le, summable_of_sum_range_le (c := 2)
      (fun k => mul_nonneg (aa k) (pow_nonneg an.le k)) fun N => ?_⟩
    let u : ℕ → ℝ := fun m => R * (1 - 1 / ((m : ℝ) + 2))
    have bi : Tendsto u atTop (𝓝 R) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h0.congr fun m => ?_
        dsimp only [Function.comp_apply]
        push_cast
        ring
      have h2 : Tendsto (fun m : ℕ => R * (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 (R * (1 - 0))) :=
        (tendsto_const_nhds.sub h1).const_mul R
      simpa [u] using h2
    have ay : Tendsto (fun m => ∑ k ∈ range N, a k * (u m) ^ k) atTop
        (𝓝 (∑ k ∈ range N, a k * R ^ k)) := by
      refine tendsto_finsetSum _ fun k _ => ?_
      exact (bi.pow k).const_mul (a k)
    refine le_of_tendsto ay (Eventually.of_forall fun m => ?_)
    have cw : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hfrac_lt : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one cw]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hfrac_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have aw : 0 ≤ u m := mul_nonneg an.le (by linarith)
    have dk : u m < R := by dsimp only [u]; nlinarith
    have huS : u m ∈ S := ao (u m) aw dk
    calc ∑ k ∈ range N, a k * (u m) ^ k
        ≤ f (u m) := huS.2.sum_le_tsum (range N)
          fun k _ => mul_nonneg (aa k) (pow_nonneg aw k)
      _ ≤ 2 := bs (u m) huS
  -- Set L = f R, t_R = R * L^2
  set L : ℝ := f R
  have hL_ge : 1 ≤ L := ac R af
  have bj : 0 < L := by linarith
  set tR : ℝ := R * L ^ 2
  have ci : 0 < tR := by positivity
  have htR_le : tR ≤ 1 := ag R af
  have dl : L = 1 + tR - tR ^ n := by
    have heq := ak R af
    have htn : R ^ n * L ^ (2 * n) = tR ^ n := by
      dsimp only [tR]; rw [mul_pow, ← pow_mul, mul_comm 2 n]
    linarith
  -- Complex rational map φ(t) = 1 + t - t^n, Φ(t) = t / φ(t)^2
  let φ : ℂ → ℂ := fun t => 1 + t - t ^ n
  let Φ : ℂ → ℂ := fun t => t / (φ t) ^ 2
  let dΦ : ℂ → ℂ := fun t => (1 - t + ((2 * n - 1 : ℕ) : ℂ) * t ^ n) / (φ t) ^ 3
  have hφ_deriv : ∀ t : ℂ, HasStrictDerivAt φ (1 - (n : ℂ) * t ^ (n - 1)) t := by
    intro t
    have h1 : HasStrictDerivAt (fun z : ℂ => (1 : ℂ) + z - z ^ n)
        (0 + 1 - (n : ℂ) * t ^ (n - 1)) t :=
      ((hasStrictDerivAt_const t (1 : ℂ)).add (hasStrictDerivAt_id t)).sub
        (hasStrictDerivAt_pow n t)
    rwa [zero_add] at h1
  have hΦ_deriv : ∀ t : ℂ, φ t ≠ 0 → HasStrictDerivAt Φ (dΦ t) t := by
    intro t hφt
    have hsq : HasStrictDerivAt (fun z : ℂ => (φ z) ^ 2)
        (2 * φ t * (1 - (n : ℂ) * t ^ (n - 1))) t := by
      have h : HasStrictDerivAt (fun z : ℂ => (φ z) ^ 2)
          ((2 : ℕ) * (φ t) ^ (2 - 1) * (1 - (n : ℂ) * t ^ (n - 1))) t :=
        (hφ_deriv t).pow 2
      simpa [pow_one] using h
    have dm : HasStrictDerivAt Φ
        ((1 * (φ t) ^ 2 - t * (2 * φ t * (1 - (n : ℂ) * t ^ (n - 1)))) / ((φ t) ^ 2) ^ 2) t :=
      (hasStrictDerivAt_id t).div hsq (pow_ne_zero 2 hφt)
    have cx : (1 * (φ t) ^ 2 - t * (2 * φ t * (1 - (n : ℂ) * t ^ (n - 1)))) / ((φ t) ^ 2) ^ 2 =
        dΦ t := by
      have cy : t * t ^ (n - 1) = t ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have dn : t * (2 * φ t * (1 - (n : ℂ) * t ^ (n - 1))) =
          2 * φ t * (t - (n : ℂ) * t ^ n) := by
        linear_combination -2 * (n : ℂ) * φ t * cy
      have h2n : ((2 * n - 1 : ℕ) : ℂ) = 2 * (n : ℂ) - 1 := by
        have hle : 1 ≤ 2 * n := by omega
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [dn]
      dsimp only [dΦ]
      field_simp [hφt]
      rw [h2n]
      dsimp only [φ]
      ring
    rw [cx] at dm
    exact dm
  have hφ_tR : φ (tR : ℂ) = (L : ℂ) := by
    dsimp only [φ]; exact_mod_cast dl.symm
  have hφ_tR_ne : φ (tR : ℂ) ≠ 0 := by
    rw [hφ_tR]; exact_mod_cast bj.ne'
  have hΦ_tR : Φ (tR : ℂ) = (R : ℂ) := by
    dsimp only [Φ]
    rw [hφ_tR]
    have : (tR : ℂ) = (R : ℂ) * (L : ℂ) ^ 2 := by dsimp only [tR]; push_cast; ring
    rw [this]
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast bj.ne'
    field_simp [hL0]
  have hdΦ_tR_ne : dΦ (tR : ℂ) ≠ 0 := by
    dsimp only [dΦ]
    rw [hφ_tR]
    apply div_ne_zero _ (pow_ne_zero 3 (by exact_mod_cast bj.ne'))
    have bx : (0 : ℝ) < 1 - tR + ((2 * n - 1 : ℕ) : ℝ) * tR ^ n := by
      have h2n : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n - 1)
      have hpow : 0 < tR ^ n := pow_pos ci n
      nlinarith
    have dp : (1 - (tR : ℂ) + ((2 * n - 1 : ℕ) : ℂ) * (tR : ℂ) ^ n) =
        ((1 - tR + ((2 * n - 1 : ℕ) : ℝ) * tR ^ n : ℝ) : ℂ) := by push_cast; ring
    rw [dp]
    exact_mod_cast bx.ne'
  -- Local inverse e of Φ near tR
  have hΦ_strict := hΦ_deriv (tR : ℂ) hφ_tR_ne
  let e := (hΦ_strict.hasStrictFDerivAt_equiv hdΦ_tR_ne).toOpenPartialHomeomorph Φ
  let ψ : ℂ → ℂ := e.symm
  have al : (tR : ℂ) ∈ e.source :=
    (hΦ_strict.hasStrictFDerivAt_equiv hdΦ_tR_ne).mem_toOpenPartialHomeomorph_source
  have cz : (R : ℂ) ∈ e.target := by
    rw [← hΦ_tR]
    exact e.map_source al
  have hψ_R : ψ (R : ℂ) = (tR : ℂ) := by
    dsimp only [ψ]
    rw [← hΦ_tR]
    exact e.left_inv al
  -- Open neighborhood U of tR inside e.source where φ ≠ 0 and dΦ ≠ 0
  have hφ_cont : Continuous φ := by fun_prop
  have hdΦ_cont : ContinuousAt dΦ (tR : ℂ) := by
    refine ContinuousAt.div ?_ ?_ (pow_ne_zero 3 hφ_tR_ne)
    · fun_prop
    · exact (hφ_cont.continuousAt).pow 3
  have cj : e.source ∩ {z | φ z ≠ 0 ∧ dΦ z ≠ 0} ∈ 𝓝 (tR : ℂ) := by
    refine Filter.inter_mem (e.open_source.mem_nhds al) ?_
    exact Filter.inter_mem
      (hφ_cont.continuousAt.eventually_ne hφ_tR_ne)
      (hdΦ_cont.eventually_ne hdΦ_tR_ne)
  obtain ⟨U, bz, ck, htR_U⟩ := mem_nhds_iff.mp cj
  -- V = e.target ∩ ψ⁻¹(U) is an open neighborhood of R on which ψ is holomorphic
  let V : Set ℂ := e.target ∩ ψ ⁻¹' U
  have cl : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target ck
  have eb : (R : ℂ) ∈ V := ⟨cz, by rwa [Set.mem_preimage, hψ_R]⟩
  have hψ_diff : DifferentiableOn ℂ ψ V := by
    intro w hw
    have ca : w ∈ e.target := hw.1
    have hψw_U : ψ w ∈ U := hw.2
    have hφ_ne : φ (ψ w) ≠ 0 := (bz hψw_U).2.1
    have hdΦ_ne : dΦ (ψ w) ≠ 0 := (bz hψw_U).2.2
    have dq : ContinuousAt ψ w :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds ca)
    have da : HasDerivAt Φ (dΦ (ψ w)) (ψ w) := (hΦ_deriv (ψ w) hφ_ne).hasDerivAt
    have ec : ∀ᶠ z in 𝓝 w, Φ (ψ z) = z := by
      filter_upwards [e.open_target.mem_nhds ca] with z hz
      exact e.right_inv hz
    exact (da.of_local_left_inverse dq hdΦ_ne ec).differentiableAt.differentiableWithinAt
  -- g = φ ∘ ψ is analytic at R
  let g : ℂ → ℂ := fun z => φ (ψ z)
  have cm : DifferentiableOn ℂ g V :=
    fun w hw => (hφ_deriv (ψ w)).hasDerivAt.differentiableAt.comp_differentiableWithinAt w (hψ_diff w hw)
  have ba : AnalyticAt ℂ g (R : ℂ) := cm.analyticAt (cl.mem_nhds eb)
  obtain ⟨q, r, hqg⟩ := ba
  -- Extract real r₀ > 0 with ENNReal.ofReal r₀ < r
  obtain ⟨r₀, az, bk⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < r := by
    by_cases hr : r = ⊤
    · refine ⟨1, by norm_num, ?_⟩
      rw [hr]; exact ENNReal.ofReal_lt_top
    · refine ⟨r.toReal / 2, half_pos (ENNReal.toReal_pos hqg.r_pos.ne' hr), ?_⟩
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_toReal hr,
        ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hqg.r_pos.ne' hr
  -- Continuity of f on [0, R] via Weierstrass M-test
  have cn : ContinuousOn f (Set.Icc 0 R) := by
    refine continuousOn_tsum (fun k => (continuous_const.mul (continuous_pow k)).continuousOn)
      af.2 fun k x hx => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (aa k) (pow_nonneg hx.1 k))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 k) (aa k)
  -- t(x) = x * (f x)^2 is continuous on [0, R] and t(R) = tR ∈ e.source
  let tFun : ℝ → ℂ := fun x => ((x * (f x) ^ 2 : ℝ) : ℂ)
  have bl : ContinuousOn tFun (Set.Icc 0 R) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.mul (cn.pow 2))
  have co : tFun R = (tR : ℂ) := rfl
  have ax : tFun ⁻¹' e.source ∈ 𝓝[Set.Icc 0 R] R := by
    have h1 : Tendsto tFun (𝓝[Set.Icc 0 R] R) (𝓝 (tFun R)) :=
      bl.continuousWithinAt ⟨an.le, le_rfl⟩
    rw [co] at h1
    exact h1 (e.open_source.mem_nhds al)
  rw [Metric.mem_nhdsWithin_iff] at ax
  obtain ⟨η, hη_pos, hη_sub⟩ := ax
  -- Choose ε small enough
  let ε : ℝ := min (r₀ / 4) (min (η / 2) (R / 2))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε_r₀ : ε ≤ r₀ / 4 := min_le_left _ _
  have hε_η : ε ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_R : ε ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let x₀ : ℝ := R - ε
  have bq : 0 < x₀ := by dsimp only [x₀]; linarith
  have hx₀_lt_R : x₀ < R := by dsimp only [x₀]; linarith
  -- Define fℂ
  let fℂ : ℂ → ℂ := fun z => ∑' k, (a k : ℂ) * z ^ k
  -- g agrees with fℂ on (R - 2ε, R] ∩ [0, R]
  have hg_eq_fℂ_real : ∀ x : ℝ, x ∈ Set.Ioo (R - min η R) R → g (x : ℂ) = fℂ (x : ℂ) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [min_le_right η R, hx.1]
    have hxR : x ≤ R := hx.2.le
    have hxS : x ∈ S := ao x hx0 hx.2
    have cp : x ∈ Metric.ball R η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hx.2])]
      linarith [min_le_left η R, hx.1]
    have db : tFun x ∈ e.source := hη_sub ⟨cp, hx0, hxR⟩
    have dc : f x = 1 + x * (f x) ^ 2 - (x * (f x) ^ 2) ^ n := by
      have heq := ak x hxS
      have htn : x ^ n * (f x) ^ (2 * n) = (x * (f x) ^ 2) ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm 2 n]
      linarith
    have hφ_tx : φ (tFun x) = (f x : ℂ) := by
      dsimp only [φ, tFun]
      exact_mod_cast dc.symm
    have hΦ_tx : Φ (tFun x) = (x : ℂ) := by
      dsimp only [Φ]
      rw [hφ_tx]
      have dd : (f x : ℂ) ≠ 0 := by exact_mod_cast (by linarith [ac x hxS] : f x ≠ 0)
      dsimp only [tFun]
      push_cast
      field_simp [dd]
    have hψ_x : ψ (x : ℂ) = tFun x := by
      dsimp only [ψ]
      rw [← hΦ_tx]
      exact e.left_inv db
    have ed : g (x : ℂ) = (f x : ℂ) := by
      dsimp only [g]
      rw [hψ_x, hφ_tx]
    rw [ed]
    dsimp only [f, fℂ]
    rw [Complex.ofReal_tsum]
    congr 1; ext k; push_cast; rfl
  -- Define shifted coefficients c m = ∑' k, (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m)
  let c : ℕ → ℝ := fun m => ∑' k, (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m)
  have bb : ∀ k m : ℕ,
      (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) * ε ^ m ≤ a k * R ^ k := by
    intro k m
    by_cases hmk : m ≤ k
    · have bm : (Nat.choose k m : ℝ) * ε ^ m * x₀ ^ (k - m) ≤ R ^ k := by
        have ee : (ε + x₀) ^ k =
            ∑ j ∈ range (k + 1), ε ^ j * x₀ ^ (k - j) * (Nat.choose k j : ℝ) :=
          add_pow ε x₀ k
        have hεx : ε + x₀ = R := by dsimp only [x₀]; ring
        rw [← hεx, ee]
        have ef : m ∈ range (k + 1) := mem_range.mpr (by omega)
        calc (Nat.choose k m : ℝ) * ε ^ m * x₀ ^ (k - m)
            = ε ^ m * x₀ ^ (k - m) * (Nat.choose k m : ℝ) := by ring
          _ ≤ ∑ j ∈ range (k + 1), ε ^ j * x₀ ^ (k - j) * (Nat.choose k j : ℝ) :=
              single_le_sum
                (f := fun j => ε ^ j * x₀ ^ (k - j) * (Nat.choose k j : ℝ))
                (fun j _ => by positivity) ef
      calc (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) * ε ^ m
          = a k * ((Nat.choose k m : ℝ) * ε ^ m * x₀ ^ (k - m)) := by ring
        _ ≤ a k * R ^ k := mul_le_mul_of_nonneg_left bm (aa k)
    · have hch : Nat.choose k m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch]; simp [mul_nonneg (aa k) (pow_nonneg an.le k)]
  have ab : ∀ k m : ℕ, 0 ≤ (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) := fun k m =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (aa k)) (pow_nonneg bq.le _)
  have aj : ∀ m : ℕ, Summable fun k => (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) := by
    intro m
    have hεm : 0 < ε ^ m := pow_pos hε_pos m
    refine Summable.of_nonneg_of_le (fun k => ab k m) (fun k => ?_)
      (af.2.div_const (ε ^ m))
    rw [le_div_iff₀ hεm]
    exact bb k m
  have ad : ∀ m : ℕ, 0 ≤ c m := fun m => tsum_nonneg fun k => ab k m
  have bc : ∀ m : ℕ, c m * ε ^ m ≤ L := by
    intro m
    calc c m * ε ^ m
        = ∑' k, (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) * ε ^ m := by
            dsimp only [c]; rw [← tsum_mul_right]
      _ ≤ ∑' k, a k * R ^ k :=
            ((aj m).mul_right (ε ^ m)).tsum_le_tsum (fun k => bb k m) af.2
      _ = L := rfl
  -- Build FormalMultilinearSeries p_c for fℂ at x₀
  let p_c : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun m => (c m : ℂ))
  have ap : ∀ (m : ℕ) (w : ℂ), p_c m (fun _ => w) = (c m : ℂ) * w ^ m := by
    intro m w
    simp [p_c, FormalMultilinearSeries.ofScalars]
  have bt : ∀ m : ℕ, ‖p_c m‖ ≤ c m := by
    intro m
    have bn : ∀ l : List ℂ, ‖l.prod‖ = (l.map norm).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [ih]
    refine ContinuousMultilinearMap.opNorm_le_bound (ad m) fun v => ?_
    simp only [p_c, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (ad m), bn, List.ofFn_eq_map,
      List.map_map, Fin.prod_univ_def]
    rfl
  have bd : ENNReal.ofReal ε ≤ p_c.radius := by
    refine p_c.le_radius_of_bound L fun m => ?_
    rw [Real.coe_toNNReal ε hε_pos.le]
    calc ‖p_c m‖ * ε ^ m
        ≤ c m * ε ^ m := mul_le_mul_of_nonneg_right (bt m) (pow_nonneg hε_pos.le m)
      _ ≤ L := bc m
  have hfℂ_fps : HasFPowerSeriesOnBall fℂ p_c (x₀ : ℂ) (ENNReal.ofReal ε) := by
    refine ⟨bd, ENNReal.ofReal_pos.mpr hε_pos, fun {w} hw => ?_⟩
    have dr : ‖w‖ < ε := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hw
      have h1 : (‖w‖₊ : ENNReal) < ENNReal.ofReal ε := hw
      rw [← ENNReal.ofReal_coe_nnreal] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp h1
    let G : ℕ → ℕ → ℂ := fun k m => (Nat.choose k m : ℂ) * (a k : ℂ) * (x₀ : ℂ) ^ (k - m) * w ^ m
    have br : ∀ k m, ‖G k m‖ = (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) * ‖w‖ ^ m := by
      intro k m
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (aa k), Real.norm_of_nonneg bq.le]
    have aq : ∀ k, HasSum (fun m => ‖G k m‖) (a k * (x₀ + ‖w‖) ^ k) := by
      intro k
      have de : (∑ m ∈ range (k + 1), ‖G k m‖) = a k * (x₀ + ‖w‖) ^ k := by
        have bm : (‖w‖ + x₀) ^ k =
            ∑ m ∈ range (k + 1), ‖w‖ ^ m * x₀ ^ (k - m) * (Nat.choose k m : ℝ) :=
          add_pow ‖w‖ x₀ k
        rw [add_comm x₀ ‖w‖, bm, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [br]; ring
      rw [← de]
      refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
      rw [mem_range, not_lt] at hm
      rw [br, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have ah : Summable (fun p : ℕ × ℕ => ‖G p.1 p.2‖) := by
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun k => (aq k).summable, ?_⟩
      simp_rw [(aq _).tsum_eq]
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (aa k) (pow_nonneg (by positivity) k))
        (fun k => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by dsimp only [x₀]; linarith) k) (aa k))
        af.2
    have be : Summable (Function.uncurry G) := ah.of_norm
    have cb : ∀ k, HasSum (fun m => G k m) ((a k : ℂ) * ((x₀ : ℂ) + w) ^ k) := by
      intro k
      have de : (∑ m ∈ range (k + 1), G k m) = (a k : ℂ) * ((x₀ : ℂ) + w) ^ k := by
        have bm : (w + (x₀ : ℂ)) ^ k =
            ∑ m ∈ range (k + 1), w ^ m * (x₀ : ℂ) ^ (k - m) * (Nat.choose k m : ℂ) :=
          add_pow w (x₀ : ℂ) k
        rw [add_comm (x₀ : ℂ) w, bm, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        dsimp only [G]; ring
      rw [← de]
      refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
      rw [mem_range, not_lt] at hm
      dsimp only [G]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have cc : ∀ m, (∑' k, G k m) = (c m : ℂ) * w ^ m := by
      intro m
      dsimp only [G, c]
      rw [tsum_mul_right]
      congr 1
      rw [Complex.ofReal_tsum]
      congr 1; ext k; push_cast; rfl
    have ds := be.tsum_comm
    have cd : Summable fun m => (c m : ℂ) * w ^ m := by
      refine Summable.of_norm ?_
      have dt : Summable fun m => L * (‖w‖ / ε) ^ m :=
        (summable_geometric_of_lt_one (div_nonneg (norm_nonneg w) hε_pos.le)
          ((div_lt_one hε_pos).mpr dr)).mul_left L
      refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) dt
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ad m), div_pow]
      have hεm : 0 < ε ^ m := pow_pos hε_pos m
      calc c m * ‖w‖ ^ m
          = (c m * ε ^ m) * (‖w‖ ^ m / ε ^ m) := by field_simp [hεm.ne']
        _ ≤ L * (‖w‖ ^ m / ε ^ m) :=
            mul_le_mul_of_nonneg_right (bc m) (div_nonneg (pow_nonneg (norm_nonneg w) m) hεm.le)
    have bf : HasSum (fun m => (c m : ℂ) * w ^ m) (fℂ ((x₀ : ℂ) + w)) := by
      have cx : (∑' m, (c m : ℂ) * w ^ m) = fℂ ((x₀ : ℂ) + w) := by
        simp_rw [← cc]
        rw [ds]
        dsimp only [fℂ]
        congr 1; ext k
        exact (cb k).tsum_eq
      rw [← cx]
      exact cd.hasSum
    simpa only [ap] using bf
  -- Change origin of g's power series from R to x₀ = R + (-ε)
  have hε_lt_r : (‖((-ε : ℝ) : ℂ)‖₊ : ENNReal) < r := by
    have hnn : (‖((-ε : ℝ) : ℂ)‖₊ : ENNReal) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1
      simp [abs_of_pos hε_pos]
    rw [hnn]
    exact (ENNReal.ofReal_lt_ofReal_iff az).mpr (by linarith) |>.trans bk
  have ar := hqg.changeOrigin hε_lt_r
  have eg : (R : ℂ) + ((-ε : ℝ) : ℂ) = (x₀ : ℂ) := by
    dsimp only [x₀]; push_cast; ring
  rw [eg] at ar
  -- Identity theorem: g and fℂ agree near x₀
  have du : ∃ᶠ z in 𝓝[(({(x₀ : ℂ)} : Set ℂ))ᶜ] (x₀ : ℂ), g z = fℂ z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hU
    let δ' : ℝ := min (δ / 2) (ε / 2)
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
    refine ⟨((x₀ + δ' : ℝ) : ℂ), hδ_sub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have : ((x₀ + δ' : ℝ) : ℂ) - (x₀ : ℂ) = (δ' : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
      linarith [min_le_left (δ / 2) (ε / 2)]
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have h1 : x₀ + δ' = x₀ := by exact_mod_cast h
      linarith
    · refine hg_eq_fℂ_real (x₀ + δ') ⟨?_, ?_⟩
      · have hmin : min η R ≥ 2 * ε := le_min (by linarith) (by linarith)
        dsimp only [x₀]; linarith
      · have : δ' ≤ ε / 2 := min_le_right _ _
        dsimp only [x₀]; linarith
  have hg_ev_fℂ : g =ᶠ[𝓝 (x₀ : ℂ)] fℂ :=
    (ar.analyticAt.frequently_eq_iff_eventually_eq hfℂ_fps.analyticAt).mp du
  have hfℂ_fps_q : HasFPowerSeriesAt fℂ (q.changeOrigin ((-ε : ℝ) : ℂ)) (x₀ : ℂ) :=
    ar.hasFPowerSeriesAt.congr hg_ev_fℂ
  have ce : q.changeOrigin ((-ε : ℝ) : ℂ) = p_c :=
    hfℂ_fps_q.eq_formalMultilinearSeries hfℂ_fps.hasFPowerSeriesAt
  rw [ce] at ar
  -- Evaluate p_c at w = (3/2) * ε inside the convergence ball of ar
  let w₀ : ℝ := (3 / 2 : ℝ) * ε
  have ae : 0 < w₀ := by positivity
  have cq : (w₀ : ℂ) ∈ Metric.eball 0 (r - ↑‖((-ε : ℝ) : ℂ)‖₊) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    have dv : (‖(w₀ : ℂ)‖₊ : ENNReal) = ENNReal.ofReal w₀ := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1
      simp [Real.norm_of_nonneg ae.le]
    have dw : (‖((-ε : ℝ) : ℂ)‖₊ : ENNReal) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1
      simp [abs_of_pos hε_pos]
    rw [dv, dw]
    have h1 : ENNReal.ofReal w₀ + ENNReal.ofReal ε < r := by
      rw [← ENNReal.ofReal_add ae.le hε_pos.le]
      exact ((ENNReal.ofReal_lt_ofReal_iff az).mpr (by dsimp only [w₀]; linarith)).trans bk
    by_contra hnot
    push Not at hnot
    have hε_le_r : ENNReal.ofReal ε ≤ r :=
      le_of_lt (((ENNReal.ofReal_lt_ofReal_iff az).mpr (by linarith)).trans bk)
    have h2 : r ≤ ENNReal.ofReal w₀ + ENNReal.ofReal ε := by
      calc r = r - ENNReal.ofReal ε + ENNReal.ofReal ε := (tsub_add_cancel_of_le hε_le_r).symm
        _ ≤ ENNReal.ofReal w₀ + ENNReal.ofReal ε := add_le_add hnot le_rfl
    exact not_lt_of_ge h2 h1
  have cr : Summable fun m => (c m : ℂ) * (w₀ : ℂ) ^ m := by
    have h := (ar.hasSum cq).summable
    simpa only [ap] using h
  have dx : Summable fun m => c m * w₀ ^ m := by
    have h := cr.norm
    refine h.congr fun m => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (ad m), Real.norm_of_nonneg ae.le]
  -- Pringsheim contradiction via ENNReal.tsum_comm
  have au : (∑' m, ENNReal.ofReal (c m * w₀ ^ m)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (ad m) (pow_nonneg ae.le m)) dx]
    exact ENNReal.ofReal_ne_top
  have cf :
      (∑' k, ENNReal.ofReal (a k * (x₀ + w₀) ^ k)) =
      ∑' m, ENNReal.ofReal (c m * w₀ ^ m) := by
    calc (∑' k, ENNReal.ofReal (a k * (x₀ + w₀) ^ k))
        = ∑' k, ∑' m, ENNReal.ofReal ((Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) * w₀ ^ m) := by
            congr 1; ext k
            have bm : a k * (x₀ + w₀) ^ k =
                ∑ m ∈ range (k + 1), (Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) * w₀ ^ m := by
              rw [add_comm x₀ w₀, add_pow w₀ x₀ k, mul_sum]
              refine sum_congr rfl fun m _ => by ring
            rw [bm, ENNReal.ofReal_sum_of_nonneg
              (fun m _ => mul_nonneg (ab k m) (pow_nonneg ae.le m))]
            symm
            refine tsum_eq_sum fun m hm => ?_
            rw [mem_range, not_lt] at hm
            rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp
      _ = ∑' m, ∑' k, ENNReal.ofReal ((Nat.choose k m : ℝ) * a k * x₀ ^ (k - m) * w₀ ^ m) :=
            ENNReal.tsum_comm
      _ = ∑' m, ENNReal.ofReal (c m * w₀ ^ m) := by
            congr 1; ext m
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun k => mul_nonneg (ab k m) (pow_nonneg ae.le m))
              ((aj m).mul_right (w₀ ^ m))]
            dsimp only [c]
            rw [tsum_mul_right]
  have bu : Summable fun k => a k * (x₀ + w₀) ^ k := by
    have h1 := ENNReal.summable_toReal (f := fun k => ENNReal.ofReal (a k * (x₀ + w₀) ^ k))
      (by rw [cf]; exact au)
    refine h1.congr fun k => ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (aa k) (pow_nonneg (by positivity) k))
  have bg : x₀ + w₀ ∈ S := ⟨by positivity, bu⟩
  have dy : x₀ + w₀ ≤ R := le_csSup bw bg
  dsimp only [x₀, w₀] at dy
  linarith

end A395837Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395836.main :=
  fun n hn F _hc hF => A395837Proof.main_proof n hn F hF
