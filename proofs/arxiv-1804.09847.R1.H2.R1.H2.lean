import OMAReductions.R_arxiv_1804_09847_R1_H2_R1

/-!
# Mertens' theorem in `𝔽_q[T]` (`arxiv-1804.09847.R1.H2.R1.H2`)

Proves `OMA.R_arxiv_1804_09847_R1_H2_R1.H2` (Lumley Lemma 2.3): for every finite field `K` of
cardinality `q = Fintype.card K`, there exists `B : ℝ` such that for all `M ≥ 1`,
`|∑ d ∈ Icc 1 M, π(d) * (-log (1 - q^{-d})) - log M - γ| ≤ B / M`,
where `π(d)` is the number of monic irreducible polynomials of degree `d` over `K`.

## Proof outline
1. Prove Gauss's identity `∑ k ∈ d.divisors, k * π(k) = q ^ d` for `d ≥ 1` via `AdjoinRoot P`
   (showing `P ∣ X ^ (q ^ d) - X ↔ P.natDegree ∣ d`) and separability of `X ^ (q ^ d) - X`.
2. Deduce `0 ≤ q^d - d * π(d) ≤ q * (√q)^d`.
3. For `0 ≤ t < q⁻¹`, equate `∑' d, π(d+1) * (-log(1 - t^(d+1))) = ∑' d, (q*t)^(d+1) / (d+1)`
   by expanding `-log(1 - t^(k+1)) = ∑' m, t^((k+1)*(m+1)) / (m+1)` and summing over divisors.
4. Pass to the limit `t → (q⁻¹)⁻` via dominated convergence (`tendsto_tsum_of_dominated_convergence`)
   to show `∑' d, (π(d+1) * (-log(1 - q^(-(d+1)))) - 1/(d+1)) = 0`.
5. Bound the truncation tail exponentially (`≤ C₁ / M`) and combine with the elementary bound
   `|(harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant| ≤ 1 / M`.
-/

namespace OMA.P_arxiv_1804_09847_R1_H2_R1_H2

open OMA.S_arxiv_1804_09847 OMA.R_arxiv_1804_09847_R1 Polynomial

/-! ### Part 1: Harmonic numbers and Euler–Mascheroni bound -/

private lemma harmonic_eq_sum_Icc (M : ℕ) :
    (harmonic M : ℝ) = ∑ d ∈ Finset.Icc 1 M, (d : ℝ)⁻¹ := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    push_cast
    ring

private lemma harmonic_sub_log_bound (M : ℕ) (hM : 0 < M) :
    |(harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant| ≤ 1 / (M : ℝ) := by
  let a : ℕ → ℝ := fun n => (harmonic n : ℝ) - Real.log n
  have hstep : ∀ n : ℕ, 0 < n →
      0 ≤ a n - a (n + 1) ∧ a n - a (n + 1) ≤ (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
    intro n hn
    have hnR : (0 : ℝ) < n := by positivity
    have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiff : a n - a (n + 1) =
        Real.log (((n : ℝ) + 1) / n) - ((n : ℝ) + 1)⁻¹ := by
      dsimp [a]
      rw [harmonic_succ, Real.log_div hn1R.ne' hnR.ne']
      push_cast
      ring
    have hlo_log : ((n : ℝ) + 1)⁻¹ ≤ Real.log (((n : ℝ) + 1) / n) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hnR hn1R)
      rw [Real.log_div hnR.ne' hn1R.ne'] at h1
      rw [Real.log_div hn1R.ne' hnR.ne']
      have h2 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by field_simp; ring
      linarith
    have hhi_log : Real.log (((n : ℝ) + 1) / n) ≤ (n : ℝ)⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1R hnR)
      have h2 : ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ := by field_simp; ring
      linarith
    constructor
    · linarith
    · rw [hdiff]
      linarith
  have htele : ∀ k : ℕ, 0 ≤ a M - a (M + k) ∧ a M - a (M + k) ≤ (M : ℝ)⁻¹ - ((M : ℝ) + k)⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep (M + k) (by omega)
      push_cast at hk
      have h_eq : a M - a (M + (k + 1)) = (a M - a (M + k)) + (a (M + k) - a (M + k + 1)) := by
        simp only [Nat.add_assoc]; ring
      rw [h_eq]
      constructor
      · linarith [ih.1, hk.1]
      · have h_rhs : (M : ℝ)⁻¹ - ((M : ℝ) + ↑(k + 1))⁻¹ =
            ((M : ℝ)⁻¹ - ((M : ℝ) + k)⁻¹) + (((M : ℝ) + k)⁻¹ - ((M : ℝ) + k + 1)⁻¹) := by
          push_cast; ring
        rw [h_rhs]
        linarith [ih.2, hk.2]
  have hlim : Filter.Tendsto (fun k : ℕ => a M - a (M + k)) Filter.atTop
      (nhds (a M - Real.eulerMascheroniConstant)) := by
    refine Filter.Tendsto.sub tendsto_const_nhds ?_
    convert Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat M) using 1
    ext k
    simp only [Function.comp_apply, a, add_comm M]
  have h0 : 0 ≤ a M - Real.eulerMascheroniConstant :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun k => (htele k).1)
  have h1 : a M - Real.eulerMascheroniConstant ≤ 1 / (M : ℝ) := by
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
    have hpos : (0 : ℝ) ≤ ((M : ℝ) + k)⁻¹ := by positivity
    linarith [(htele k).2, one_div (M : ℝ)]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Part 2: Power series and bounds for `-log (1 - x)` -/

private lemma hasSum_neg_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ => x ^ (k + 1) / (k + 1 : ℝ)) (-Real.log (1 - x)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  let g : ℕ → ℝ → ℝ := fun N u => -Real.log (1 - u) - ∑ k ∈ Finset.range N, u ^ (k + 1) / (k + 1 : ℝ)
  have hbound : ∀ N : ℕ, 0 ≤ g N x ∧ g N x ≤ (x / (1 - x)) * x ^ N := by
    intro N
    have hg0 : g N 0 = 0 := by simp [g]
    have hcont : ContinuousOn (g N) (Set.Icc 0 x) := by
      refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
      refine ContinuousOn.neg (Real.continuousOn_log.comp ?_ ?_)
      · exact (continuous_const.sub continuous_id).continuousOn
      · intro u hu; simp only [Set.mem_Icc] at hu; exact ne_of_gt (by linarith)
    have hderiv : ∀ u ∈ Set.Ioo 0 x, HasDerivAt (g N) (u ^ N / (1 - u)) u := by
      intro u hu
      have hu1 : (1 - u) ≠ 0 := ne_of_gt (by linarith [hu.2])
      have hu_ne1 : u - 1 ≠ 0 := by linarith [hu.2]
      have hlog : HasDerivAt (fun t => -Real.log (1 - t)) (1 / (1 - u)) u := by
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub 1
        have h2 : HasDerivAt (fun t => -Real.log (1 - t)) (-(-1 / (1 - u))) u := (h1.log hu1).neg
        rwa [show -(-1 / (1 - u)) = 1 / (1 - u) by ring] at h2
      have hsum : HasDerivAt (fun t => ∑ k ∈ Finset.range N, t ^ (k + 1) / (k + 1 : ℝ))
          (∑ k ∈ Finset.range N, u ^ k) u := by
        have hterm : ∀ k ∈ Finset.range N,
            HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k : ℝ) + 1)) (u ^ k) u := by
          intro k _
          have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
          have hp := (hasDerivAt_pow (k + 1) u).div_const ((k : ℝ) + 1)
          have h_simp : ((k + 1 : ℕ) : ℝ) * u ^ (k + 1 - 1) / ((k : ℝ) + 1) = u ^ k := by
            rw [Nat.add_sub_cancel]
            push_cast
            rw [mul_comm]
            exact mul_div_cancel_right₀ (u ^ k) hkpos
          rwa [h_simp] at hp
        exact HasDerivAt.fun_sum hterm
      have h_eq : 1 / (1 - u) - ∑ k ∈ Finset.range N, u ^ k = u ^ N / (1 - u) := by
        rw [geom_sum_eq (by linarith [hu.2] : u ≠ 1)]
        field_simp [hu1, hu_ne1]
        ring
      rw [← h_eq]
      exact hlog.sub hsum
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (g N) (fun u => u ^ N / (1 - u))
      hx_pos hcont hderiv
    have hgx : g N x = x * (c ^ N / (1 - c)) := by
      rw [hg0, sub_zero, sub_zero] at hslope
      field_simp [hx_pos.ne'] at hslope ⊢
      linarith
    rw [hgx]
    have hc0 : 0 ≤ c := hc.1.le
    have hcx : c ≤ x := hc.2.le
    have h1mc : 0 < 1 - c := by linarith
    have h1mx : 0 < 1 - x := by linarith
    constructor
    · positivity
    · have hpow : c ^ N ≤ x ^ N := pow_le_pow_left₀ hc0 hcx N
      have hden : 1 - x ≤ 1 - c := by linarith
      calc x * (c ^ N / (1 - c))
          ≤ x * (x ^ N / (1 - x)) := by
            refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
            exact div_le_div₀ (by positivity) hpow h1mx hden
        _ = (x / (1 - x)) * x ^ N := by ring
  have hnorm : ∀ N : ℕ, ‖(∑ k ∈ Finset.range N, x ^ (k + 1) / (k + 1 : ℝ)) - (-Real.log (1 - x))‖ = g N x := by
    intro N
    have hle0 : (∑ k ∈ Finset.range N, x ^ (k + 1) / (k + 1 : ℝ)) - (-Real.log (1 - x)) ≤ 0 := by
      dsimp [g] at hbound
      linarith [(hbound N).1]
    rw [Real.norm_of_nonpos hle0]
    dsimp [g]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N => (x / (1 - x)) * x ^ N) (fun N => norm_nonneg _)
    (fun N => ?_) ?_
  · rw [hnorm N]
    exact (hbound N).2
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul (x / (1 - x))

private lemma neg_log_one_sub_sub_bounds {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ -Real.log (1 - u) - u ∧ -Real.log (1 - u) - u ≤ 2 * u ^ 2 := by
  have h1mu : 0 < 1 - u := by linarith
  have hlo : Real.log (1 - u) ≤ -u := by
    have := Real.log_le_sub_one_of_pos h1mu
    linarith
  have hhi : -Real.log (1 - u) ≤ u / (1 - u) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu)
    rw [Real.log_inv] at h1
    have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
    linarith
  constructor
  · linarith
  · have h3 : u / (1 - u) - u = u ^ 2 / (1 - u) := by field_simp; ring
    have h4 : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ h1mu]
      nlinarith [sq_nonneg u]
    linarith

/-! ### Part 3: Counting monic irreducibles in `𝔽_q[T]` (Gauss's identity) -/

private noncomputable def piK (K : Type) [Field K] [Fintype K] (d : ℕ) : ℕ :=
  open Classical in ((monicOfDegree K d).filter Irreducible).card

open Classical in
private lemma mem_monicOfDegree_iff {K : Type} [Field K] [Fintype K] {d : ℕ} {f : K[X]} :
    f ∈ monicOfDegree K d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    unfold monicOfDegree at hf
    rw [Finset.mem_image] at hf
    rcases hf with ⟨c, -, rfl⟩
    have hcoeff : ∀ m : ℕ, (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).coeff m =
        (if m = d then (1 : K) else 0) + ∑ i : Fin d, if m = (i : ℕ) then c i else 0 := by
      intro m
      rw [coeff_add, coeff_X_pow, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow, eq_comm]
    have hdeg_le : (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).natDegree ≤ d := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      rw [hcoeff m, if_neg (by omega), zero_add]
      exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)
    have hcoeff_d : (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).coeff d = 1 := by
      rw [hcoeff d, if_pos rfl]
      have hsum0 : (∑ i : Fin d, if d = (i : ℕ) then c i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)
      rw [hsum0, add_zero]
    have hdeg_ge : d ≤ (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).natDegree :=
      le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
    have hdeg : (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).natDegree = d := le_antisymm hdeg_le hdeg_ge
    refine ⟨?_, hdeg⟩
    rw [Monic, leadingCoeff, hdeg, hcoeff_d]
  · exact fun ⟨hm, hd⟩ => mem_monicOfDegree hm hd

open Classical in
private lemma card_monicOfDegree (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (monicOfDegree K d).card = (Fintype.card K) ^ d := by
  unfold monicOfDegree
  rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  intro c₁ c₂ h
  have hsub : (∑ i : Fin d, C (c₁ i) * X ^ (i : ℕ)) = ∑ i : Fin d, C (c₂ i) * X ^ (i : ℕ) :=
    add_left_cancel h
  funext j
  have hc := congr_arg (fun p : K[X] => p.coeff (j : ℕ)) hsub
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hc
  exact hc

private lemma irred_natDegree_pos {K : Type} [Field K] {P : K[X]} (hP : Irreducible P) :
    0 < P.natDegree := by
  by_contra h0
  have hdeg : P.natDegree = 0 := by omega
  have hP0 : P ≠ 0 := hP.ne_zero
  have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hc0 : P.coeff 0 ≠ 0 := by
    intro hc
    rw [hC, hc, map_zero] at hP0
    exact hP0 rfl
  exact hP.not_isUnit (by rw [hC]; exact isUnit_C.mpr (Ne.isUnit hc0))

private lemma monic_irred_dvd_X_pow_sub_X_iff (K : Type) [Field K] [Fintype K]
    {d : ℕ} (hd : 0 < d) {P : K[X]} (_hPm : P.Monic) (hPi : Irreducible P) :
    P ∣ X ^ ((Fintype.card K) ^ d) - X ↔ P.natDegree ∣ d := by
  classical
  set q := Fintype.card K
  set k := P.natDegree
  have hk_pos : 0 < k := irred_natDegree_pos hPi
  have hq_gt : 1 < q := Fintype.one_lt_card
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  let pb := AdjoinRoot.powerBasis hPi.ne_zero
  let e : AdjoinRoot P ≃ (Fin pb.dim → K) := pb.basis.equivFun.toEquiv
  letI : Fintype (AdjoinRoot P) := Fintype.ofEquiv (Fin pb.dim → K) e.symm
  have hcardL : Fintype.card (AdjoinRoot P) = q ^ k := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  constructor
  · intro hdvd
    have hroot : (AdjoinRoot.root P) ^ (q ^ d) = AdjoinRoot.root P := by
      have hmk : AdjoinRoot.mk P (X ^ (q ^ d) - X) = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
      rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at hmk
      exact hmk
    let p := ringChar K
    haveI : CharP K p := ringChar.charP K
    obtain ⟨n, hp_prime, hq_eq⟩ := FiniteField.card K p
    haveI : Fact p.Prime := ⟨hp_prime⟩
    haveI : CharP (AdjoinRoot P) p := ⟨fun x => by
      rw [← map_natCast (algebraMap K (AdjoinRoot P)),
        ← map_zero (algebraMap K (AdjoinRoot P)),
        (algebraMap K (AdjoinRoot P)).injective.eq_iff, CharP.cast_eq_zero_iff K p]⟩
    have hpow_char : ∀ x y : AdjoinRoot P,
        (x + y) ^ (q ^ d) = x ^ (q ^ d) + y ^ (q ^ d) := by
      intro x y
      have hqd : q ^ d = p ^ ((n : ℕ) * d) := by
        dsimp only [q] at hq_eq ⊢
        rw [hq_eq, ← pow_mul]
      rw [hqd]
      exact add_pow_char_pow x y p ((n : ℕ) * d)
    have hcomm : ∀ a : K, (algebraMap K (AdjoinRoot P) a) ^ (q ^ d) = algebraMap K (AdjoinRoot P) a := by
      intro a
      rw [← map_pow, FiniteField.pow_card_pow d a]
    let φ : AdjoinRoot P →ₐ[K] AdjoinRoot P :=
      { toFun := fun y => y ^ (q ^ d)
        map_one' := one_pow _
        map_mul' := fun x y => mul_pow x y (q ^ d)
        map_zero' := zero_pow (by positivity)
        map_add' := hpow_char
        commutes' := hcomm }
    have hφ_eq : φ = AlgHom.id K (AdjoinRoot P) := by
      apply AdjoinRoot.algHom_ext
      simpa [φ] using hroot
    have hall : ∀ y : AdjoinRoot P, y ^ (q ^ d) = y := fun y => by
      have := congr_arg (fun f : AdjoinRoot P →ₐ[K] AdjoinRoot P => f y) hφ_eq
      simpa [φ] using this
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (AdjoinRoot P)ˣ)
    have hord : orderOf g = q ^ k - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hcardL]
    have hgp : g ^ (q ^ d - 1) = 1 := by
      have hg_val : (g : AdjoinRoot P) ^ (q ^ d) = (g : AdjoinRoot P) := hall g
      have hqd_ge : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
      have hg_split : (g : AdjoinRoot P) * (g : AdjoinRoot P) ^ (q ^ d - 1) =
          (g : AdjoinRoot P) * 1 := by
        calc (g : AdjoinRoot P) * (g : AdjoinRoot P) ^ (q ^ d - 1)
            = (g : AdjoinRoot P) ^ (1 + (q ^ d - 1)) := by rw [pow_add, pow_one]
          _ = (g : AdjoinRoot P) ^ (q ^ d) := by rw [Nat.add_sub_cancel' hqd_ge]
          _ = (g : AdjoinRoot P) * 1 := by rw [hg_val, mul_one]
      have hval1 : ((g ^ (q ^ d - 1) : (AdjoinRoot P)ˣ) : AdjoinRoot P) = 1 := by
        simpa using mul_left_cancel₀ g.ne_zero hg_split
      exact Units.ext hval1
    have hdvd_pow : q ^ k - 1 ∣ q ^ d - 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hgp
    set r := d % k
    have hr_lt : r < k := Nat.mod_lt d hk_pos
    have hkm : d = k * (d / k) + r := (Nat.div_add_mod d k).symm
    have hdvd_z : ((q : ℤ) ^ k - 1) ∣ ((q : ℤ) ^ d - 1) := by
      have h1 : ((q ^ k - 1 : ℕ) : ℤ) ∣ ((q ^ d - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hdvd_pow
      have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
      have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
      rw [Int.ofNat_sub hqk1, Int.ofNat_sub hqd1] at h1
      push_cast at h1
      exact h1
    have hmul_dvd_z : ((q : ℤ) ^ k - 1) ∣ ((q : ℤ) ^ (k * (d / k)) - 1) := by
      simpa [pow_mul] using sub_dvd_pow_sub_pow ((q : ℤ) ^ k) 1 (d / k)
    have hr_dvd_z : ((q : ℤ) ^ k - 1) ∣ ((q : ℤ) ^ r - 1) := by
      have hq_d : (q : ℤ) ^ d = (q : ℤ) ^ (k * (d / k)) * (q : ℤ) ^ r := by
        conv_lhs => rw [hkm, pow_add]
      have hdecomp : ((q : ℤ) ^ d - 1) - (q : ℤ) ^ r * ((q : ℤ) ^ (k * (d / k)) - 1) =
          (q : ℤ) ^ r - 1 := by
        rw [hq_d]
        ring
      rw [← hdecomp]
      exact Int.dvd_sub hdvd_z (hmul_dvd_z.mul_left ((q : ℤ) ^ r))
    have hqr_lt : (q : ℤ) ^ r < (q : ℤ) ^ k := by exact_mod_cast Nat.pow_lt_pow_right hq_gt hr_lt
    have hqr_ge : (1 : ℤ) ≤ (q : ℤ) ^ r := by exact_mod_cast Nat.one_le_pow r q (by omega)
    have hr0 : (q : ℤ) ^ r - 1 = 0 :=
      Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) hr_dvd_z
    have hqr_eq1 : q ^ r = 1 := by exact_mod_cast (show ((q : ℤ) ^ r) = 1 by linarith)
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have : 1 < q ^ r := one_lt_pow₀ (by omega : 1 < q) hr_ne
      omega
    exact Nat.dvd_of_mod_eq_zero hr_zero
  · rintro ⟨m, rfl⟩
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero,
      pow_mul, ← hcardL]
    exact FiniteField.pow_card_pow m (AdjoinRoot.root P)

private lemma eq_of_monic_of_associated {K : Type} [Field K] {P Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (h : Associated P Q) : P = Q := by
  rcases h with ⟨u, rfl⟩
  rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨r, -, hr⟩
  rw [← hr] at hQ ⊢
  have hlc := hQ.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hP.leadingCoeff, one_mul] at hlc
  rw [hlc, map_one, mul_one]

private lemma natDegree_eq_of_associated {K : Type} [Field K] {P Q : K[X]}
    (h : Associated P Q) : P.natDegree = Q.natDegree := by
  rcases h with ⟨u, rfl⟩
  rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨r, hr, hru⟩
  rw [← hru, natDegree_mul_C hr.ne_zero]

private lemma gauss_poly_count (K : Type) [Field K] [Fintype K] {d : ℕ} (hd : 0 < d) :
    ∑ k ∈ d.divisors, k * piK K k = (Fintype.card K) ^ d := by
  classical
  set q := Fintype.card K
  have hq_gt : 1 < q := Fintype.one_lt_card
  let F : K[X] := X ^ (q ^ d) - X
  have hqd_ge : 2 ≤ q ^ d := by
    calc 2 ≤ q := hq_gt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd
  have hXdeg : (X : K[X]).natDegree < (X ^ (q ^ d) : K[X]).natDegree := by
    rw [natDegree_X, natDegree_X_pow]
    omega
  have hF_monic : F.Monic := (monic_X_pow _).sub_of_left (Polynomial.degree_lt_degree hXdeg)
  have hF_deg : F.natDegree = q ^ d := by
    dsimp [F]
    rw [natDegree_sub_eq_left_of_natDegree_lt hXdeg, natDegree_X_pow]
  have hF_ne0 : F ≠ 0 := hF_monic.ne_zero
  have hF_sep : F.Separable := by
    rw [Polynomial.separable_def]
    let p := ringChar K
    haveI : CharP K p := ringChar.charP K
    obtain ⟨n, _, hq_eq⟩ := FiniteField.card K p
    have hn0 : (n : ℕ) ≠ 0 := n.pos.ne'
    have hqd_zero : ((q ^ d : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p]
      dsimp only [q] at hq_eq ⊢
      rw [hq_eq, ← pow_mul]
      exact dvd_pow_self _ (Nat.mul_ne_zero hn0 hd.ne')
    have hderiv : F.derivative = -1 := by
      dsimp [F]
      rw [derivative_sub, derivative_X_pow, derivative_X]
      have hC0 : (C ((q ^ d : ℕ) : K) : K[X]) = 0 := by rw [hqd_zero, map_zero]
      rw [hC0, zero_mul, zero_sub]
    rw [hderiv]
    exact ⟨0, -1, by ring⟩
  have hF_sqf : Squarefree F := hF_sep.squarefree
  let L := UniqueFactorizationMonoid.factors F
  let monicOf : K[X] → K[X] := fun Q => C Q.leadingCoeff⁻¹ * Q
  let L' := L.map monicOf
  have hmonicOf : ∀ Q : K[X], Q ≠ 0 → (monicOf Q).Monic ∧ Associated Q (monicOf Q) := by
    intro Q hQ0
    have hQl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ0
    refine ⟨?_, ?_⟩
    · dsimp [monicOf]
      rw [Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hQl]
    · let uK : Kˣ := Units.mk0 Q.leadingCoeff⁻¹ (inv_ne_zero hQl)
      let u : K[X]ˣ := Units.map C.toMonoidHom uK
      refine ⟨u, ?_⟩
      dsimp [monicOf, u, uK]
      rw [mul_comm]
  have hL'_monic_irred : ∀ P ∈ L', P.Monic ∧ Irreducible P := by
    intro P hP
    rcases Multiset.mem_map.mp hP with ⟨Q, hQ, rfl⟩
    have hQi : Irreducible Q := UniqueFactorizationMonoid.irreducible_of_factor Q hQ
    obtain ⟨hPm, hAssoc⟩ := hmonicOf Q hQi.ne_zero
    exact ⟨hPm, hAssoc.irreducible_iff.mp hQi⟩
  have hL'_prod : Associated L'.prod F := by
    have h1 : Associated L.prod F := UniqueFactorizationMonoid.factors_prod hF_ne0
    have h2 : ∀ m : Multiset K[X], (∀ Q ∈ m, Q ≠ 0) → Associated m.prod (m.map monicOf).prod := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | cons Q qs ih =>
        simp only [Multiset.prod_cons, Multiset.map_cons]
        have hQ0 : Q ≠ 0 := hm Q (Multiset.mem_cons_self Q qs)
        have hqs0 : ∀ R ∈ qs, R ≠ 0 := fun R hR => hm R (Multiset.mem_cons_of_mem hR)
        exact (hmonicOf Q hQ0).2.mul_mul (ih hqs0)
    have hL0 : ∀ Q ∈ L, Q ≠ 0 := fun Q hQ => (UniqueFactorizationMonoid.irreducible_of_factor Q hQ).ne_zero
    exact (h2 L hL0).symm.trans h1
  have hL'_nodup : L'.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro P
    by_contra hgt
    have hge2 : 2 ≤ L'.count P := by omega
    have hPmem : P ∈ L' := Multiset.count_pos.mp (by omega)
    have hPi : Irreducible P := (hL'_monic_irred P hPmem).2
    have hsub : P ::ₘ P ::ₘ 0 ≤ L' := by
      rw [Multiset.le_iff_count]
      intro Q
      by_cases hQ : Q = P
      · subst hQ; simpa using hge2
      · simp [hQ]
    have hdvd_prod : P * P ∣ L'.prod := by
      simpa using Multiset.prod_dvd_prod_of_le hsub
    have hdvd_F : P * P ∣ F := hdvd_prod.trans hL'_prod.dvd
    exact hPi.not_isUnit (hF_sqf P hdvd_F)
  let S : Finset K[X] := L'.toFinset
  have hS_prod : Associated (∏ P ∈ S, P) F := by
    have hval : S.val = L' := Multiset.dedup_eq_self.mpr hL'_nodup
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id', hval]
    exact hL'_prod
  have hS_eq : S = d.divisors.biUnion (fun k => (monicOfDegree K k).filter Irreducible) := by
    ext P
    rw [Finset.mem_biUnion]
    constructor
    · intro hP
      have hPL : P ∈ L' := Multiset.mem_dedup.mp hP
      obtain ⟨hPm, hPi⟩ := hL'_monic_irred P hPL
      have hdvd : P ∣ F := (Multiset.dvd_prod hPL).trans hL'_prod.dvd
      have hdeg_dvd : P.natDegree ∣ d := (monic_irred_dvd_X_pow_sub_X_iff K hd hPm hPi).mp hdvd
      refine ⟨P.natDegree, Nat.mem_divisors.mpr ⟨hdeg_dvd, hd.ne'⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨mem_monicOfDegree hPm rfl, hPi⟩
    · rintro ⟨k, hk, hP⟩
      rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP
      rcases hP with ⟨⟨hPm, rfl⟩, hPi⟩
      have hdeg_dvd : P.natDegree ∣ d := Nat.dvd_of_mem_divisors hk
      have hdvdF : P ∣ F := (monic_irred_dvd_X_pow_sub_X_iff K hd hPm hPi).mpr hdeg_dvd
      have hdvdS : P ∣ ∏ Q ∈ S, Q := hdvdF.trans hS_prod.symm.dvd
      have hPp : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
      obtain ⟨Q, hQS, hdvdQ⟩ := (hPp.dvd_finsetProd_iff (fun Q => Q)).mp hdvdS
      have hQL : Q ∈ L' := Multiset.mem_dedup.mp hQS
      obtain ⟨hQm, hQi⟩ := hL'_monic_irred Q hQL
      have hAssoc : Associated P Q := by
        rcases hdvdQ with ⟨R, hQR⟩
        rcases hQi.isUnit_or_isUnit hQR with hPu | hRu
        · exact absurd hPu hPi.not_isUnit
        · exact ⟨hRu.unit, hQR.symm⟩
      have hPQ : P = Q := eq_of_monic_of_associated hPm hQm hAssoc
      rw [hPQ]
      exact hQS
  have hdeg_sum : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree := by
    refine natDegree_prod S id fun P hP => ?_
    have hPL : P ∈ L' := Multiset.mem_dedup.mp hP
    exact (hL'_monic_irred P hPL).2.ne_zero
  have hqd_eq : q ^ d = ∑ P ∈ S, P.natDegree := by
    rw [← hF_deg, ← natDegree_eq_of_associated hS_prod, hdeg_sum]
  rw [hqd_eq, hS_eq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∑ P ∈ (monicOfDegree K k).filter Irreducible, P.natDegree =
        ∑ _ ∈ (monicOfDegree K k).filter Irreducible, k := by
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP
      exact hP.1.2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun P hP1 hP2 => by
      rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP1 hP2
      exact hne (hP1.1.2.symm.trans hP2.1.2)

private lemma piK_mul_le (K : Type) [Field K] [Fintype K] {d : ℕ} (hd : 0 < d) :
    d * piK K d ≤ (Fintype.card K) ^ d := by
  rw [← gauss_poly_count K hd]
  exact Finset.single_le_sum (f := fun k => k * piK K k)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)

private lemma piK_error_bound (K : Type) [Field K] [Fintype K] {d : ℕ} (hd : 0 < d) :
    0 ≤ (Fintype.card K : ℝ) ^ d - (d : ℝ) * (piK K d : ℝ) ∧
    (Fintype.card K : ℝ) ^ d - (d : ℝ) * (piK K d : ℝ) ≤
      (Fintype.card K : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ d := by
  set q := Fintype.card K
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hqR_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_gt
  have hle : d * piK K d ≤ q ^ d := piK_mul_le K hd
  constructor
  · exact sub_nonneg.mpr (by exact_mod_cast hle)
  have hsplit : q ^ d - d * piK K d = ∑ k ∈ d.divisors.erase d, k * piK K k := by
    have hsum : ∑ k ∈ d.divisors, k * piK K k = q ^ d := gauss_poly_count K hd
    have hmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩
    have hadd : d * piK K d + ∑ k ∈ d.divisors.erase d, k * piK K k = q ^ d :=
      (Finset.add_sum_erase d.divisors (fun k => k * piK K k) hmem).trans hsum
    omega
  have hsum_le : ∑ k ∈ d.divisors.erase d, k * piK K k ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := by
    calc ∑ k ∈ d.divisors.erase d, k * piK K k
        ≤ ∑ k ∈ d.divisors.erase d, q ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact piK_mul_le K (Nat.pos_of_mem_divisors (Finset.erase_subset _ _ hk))
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro k hk
          rw [Finset.mem_erase, Nat.mem_divisors] at hk
          rcases hk with ⟨hne, hdvd, _⟩
          have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hdvd hd
          rcases hdvd with ⟨m, hm⟩
          have hm2 : 2 ≤ m := by
            by_contra hm1
            have hm_le : m ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
            · omega
            · rw [mul_one] at hm; exact hne hm.symm
          have h2k : 2 * k ≤ k * m := by
            rw [mul_comm 2 k]
            exact Nat.mul_le_mul_left k hm2
          have hk_half : k ≤ d / 2 := by omega
          exact Finset.mem_Icc.mpr ⟨hk_pos, hk_half⟩
  have hcast_le : (q : ℝ) ^ d - (d : ℝ) * (piK K d : ℝ) ≤
      ∑ k ∈ Finset.range (d / 2 + 1), (q : ℝ) ^ k := by
    have h1 : ((q ^ d - d * piK K d : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ k := by
      exact_mod_cast hsplit ▸ hsum_le
    rw [Nat.cast_sub hle] at h1
    push_cast at h1
    refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  have hgeom : ∑ k ∈ Finset.range (d / 2 + 1), (q : ℝ) ^ k ≤ (q : ℝ) ^ (d / 2 + 1) := by
    rw [geom_sum_eq (by linarith : (q : ℝ) ≠ 1)]
    have hnum : (q : ℝ) ^ (d / 2 + 1) - 1 ≤ (q : ℝ) ^ (d / 2 + 1) := by linarith
    have hden : 1 ≤ (q : ℝ) - 1 := by linarith
    calc ((q : ℝ) ^ (d / 2 + 1) - 1) / ((q : ℝ) - 1)
        ≤ (q : ℝ) ^ (d / 2 + 1) / ((q : ℝ) - 1) := div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ (q : ℝ) ^ (d / 2 + 1) / 1 := div_le_div_of_nonneg_left (by positivity) (by linarith) hden
      _ = (q : ℝ) ^ (d / 2 + 1) := div_one _
  have hsqrt_le : (q : ℝ) ^ (d / 2 + 1) ≤ (q : ℝ) * (Real.sqrt (q : ℝ)) ^ d := by
    have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
    have h1le : 1 ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [pow_succ']
    conv_lhs => rhs; rw [← hsq, ← pow_mul]
    have hexp : 2 * (d / 2) ≤ d := by omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1le hexp) (by positivity)
  linarith

/-! ### Part 4: Generating function identity, dominated convergence, and tail bound -/

private lemma sum_Icc_succ_eq_sum_range {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ d ∈ Finset.Icc 1 M, f d = ∑ d ∈ Finset.range M, f (d + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]

private lemma sum_H_row_eq (K : Type) [Field K] [Fintype K] (t : ℝ) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
      if k + 1 ∣ d + 1 then
        (piK K (k + 1) : ℝ) * t ^ (d + 1) / (((d + 1) / (k + 1) : ℕ) : ℝ)
      else 0) = ((Fintype.card K : ℝ) * t) ^ (d + 1) / (d + 1 : ℝ) := by
  let f : ℕ → ℝ := fun j => (piK K j : ℝ) * t ^ (d + 1) / (((d + 1) / j : ℕ) : ℝ)
  have hstep1 : (∑ k ∈ Finset.range (d + 1),
      if k + 1 ∣ d + 1 then f (k + 1) else 0) =
      ∑ j ∈ Finset.Icc 1 (d + 1), if j ∣ d + 1 then f j else 0 :=
    (sum_Icc_succ_eq_sum_range (d + 1) (fun j => if j ∣ d + 1 then f j else 0)).symm
  have hdiv_eq : (d + 1).divisors = (Finset.Icc 1 (d + 1)).filter (· ∣ d + 1) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨hdvd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos d),
      Nat.le_of_dvd (Nat.succ_pos d) hdvd⟩, hdvd⟩,
      fun ⟨⟨_, _⟩, hdvd⟩ => ⟨hdvd, Nat.succ_ne_zero d⟩⟩
  rw [hstep1, ← Finset.sum_filter, ← hdiv_eq]
  have hterm : ∑ j ∈ (d + 1).divisors, f j =
      ∑ j ∈ (d + 1).divisors, (j * piK K j : ℝ) * t ^ (d + 1) / (d + 1 : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hdvd : j ∣ d + 1 := Nat.dvd_of_mem_divisors hj
    have hj_pos : 0 < j := Nat.pos_of_mem_divisors hj
    have hj_le : j ≤ d + 1 := Nat.le_of_dvd (Nat.succ_pos d) hdvd
    have hqpos : (0 : ℝ) < ((d + 1) / j : ℕ) := by
      exact_mod_cast Nat.div_pos hj_le hj_pos
    have hmul : (((d + 1) / j : ℕ) : ℝ) * (j : ℝ) = (d + 1 : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    dsimp [f]
    field_simp [hqpos.ne']
    rw [mul_assoc, ← hmul]
    ring
  rw [hterm, ← Finset.sum_div, ← Finset.sum_mul]
  have hgc : (∑ j ∈ (d + 1).divisors, (j : ℝ) * (piK K j : ℝ)) =
      (Fintype.card K : ℝ) ^ (d + 1) := by
    have hnat := gauss_poly_count K (Nat.succ_pos d)
    rw [Nat.succ_eq_add_one] at hnat
    exact_mod_cast hnat
  rw [hgc, mul_pow]

private lemma gen_fun_identity (K : Type) [Field K] [Fintype K] {t : ℝ}
    (ht0 : 0 ≤ t) (htq : t < ((Fintype.card K : ℝ))⁻¹) :
    Summable (fun d : ℕ => (piK K (d + 1) : ℝ) * -Real.log (1 - t ^ (d + 1))) ∧
    Summable (fun d : ℕ => ((Fintype.card K : ℝ) * t) ^ (d + 1) / (d + 1 : ℝ)) ∧
    ∑' d : ℕ, ((piK K (d + 1) : ℝ) * -Real.log (1 - t ^ (d + 1)) -
      ((Fintype.card K : ℝ) * t) ^ (d + 1) / (d + 1 : ℝ)) = 0 := by
  set q := Fintype.card K
  set qR : ℝ := (q : ℝ)
  have hqR_ge2 : (2 : ℝ) ≤ qR := by
    dsimp only [qR]
    exact_mod_cast (by have := Fintype.one_lt_card (α := K); omega : 2 ≤ q)
  have hqt0 : 0 ≤ qR * t := by positivity
  have hqt1 : qR * t < 1 := by
    calc qR * t < qR * qR⁻¹ := mul_lt_mul_of_pos_left htq (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have ht_half : t ≤ 1 / 2 := by
    have : qR⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hqR_ge2
    linarith
  have ht_pow_le : ∀ k : ℕ, t ^ (k + 1) ≤ 1 / 2 := fun k => by
    calc t ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ ht0 ht_half _
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have hsum_rhs : Summable (fun d : ℕ => (qR * t) ^ (d + 1) / (d + 1 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_)
      ((summable_geometric_of_lt_one hqt0 hqt1).comp_injective Nat.succ_injective)
    exact div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (d : ℝ) + 1)
  have hsum_lhs : Summable (fun k : ℕ => (piK K (k + 1) : ℝ) * -Real.log (1 - t ^ (k + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (((summable_geometric_of_lt_one hqt0 hqt1).comp_injective Nat.succ_injective).mul_left 2)
    · have h1 := (neg_log_one_sub_sub_bounds (pow_nonneg ht0 (k + 1)) (ht_pow_le k)).1
      have h2 : 0 ≤ -Real.log (1 - t ^ (k + 1)) := by linarith [pow_nonneg ht0 (k + 1)]
      exact mul_nonneg (Nat.cast_nonneg _) h2
    · have h1 := (neg_log_one_sub_sub_bounds (pow_nonneg ht0 (k + 1)) (ht_pow_le k)).2
      have hlog_le : -Real.log (1 - t ^ (k + 1)) ≤ 2 * t ^ (k + 1) := by
        have hsq : (t ^ (k + 1)) ^ 2 ≤ (1 / 2 : ℝ) * t ^ (k + 1) := by
          have := ht_pow_le k
          nlinarith [pow_nonneg ht0 (k + 1)]
        linarith
      have hpi_le : (piK K (k + 1) : ℝ) ≤ qR ^ (k + 1) := by
        have hmul : (k + 1) * piK K (k + 1) ≤ q ^ (k + 1) := piK_mul_le K (Nat.succ_pos k)
        have : piK K (k + 1) ≤ q ^ (k + 1) := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) hmul
        dsimp only [qR]
        exact_mod_cast this
      calc (piK K (k + 1) : ℝ) * -Real.log (1 - t ^ (k + 1))
          ≤ qR ^ (k + 1) * (2 * t ^ (k + 1)) := by
            refine mul_le_mul hpi_le hlog_le ?_ (by positivity)
            linarith [(neg_log_one_sub_sub_bounds (pow_nonneg ht0 (k + 1)) (ht_pow_le k)).1,
              pow_nonneg ht0 (k + 1)]
        _ = 2 * (qR * t) ^ (k + 1) := by rw [mul_pow]; ring
  let g : ℕ → ℕ → ℝ := fun k m => (piK K (k + 1) : ℝ) * t ^ ((k + 1) * (m + 1)) / (m + 1 : ℝ)
  have hg_row : ∀ k : ℕ, HasSum (g k) ((piK K (k + 1) : ℝ) * -Real.log (1 - t ^ (k + 1))) := by
    intro k
    have ht_lt1 : t ^ (k + 1) < 1 := lt_of_le_of_lt (ht_pow_le k) (by norm_num)
    have hhs := (hasSum_neg_log_one_sub (pow_nonneg ht0 (k + 1)) ht_lt1).mul_left (piK K (k + 1) : ℝ)
    have heq : g k = fun m : ℕ => (piK K (k + 1) : ℝ) * ((t ^ (k + 1)) ^ (m + 1) / ((m : ℝ) + 1)) := by
      ext m
      dsimp [g]
      rw [← pow_mul]
      ring
    rwa [← heq] at hhs
  have hg_prod_sum : Summable (fun p : ℕ × ℕ => g p.1 p.2) := by
    refine summable_of_sum_le (fun p => by dsimp [g]; positivity)
      (c := ∑' k : ℕ, (piK K (k + 1) : ℝ) * -Real.log (1 - t ^ (k + 1))) fun s => ?_
    let N := s.sup (fun p => p.1 + p.2 + 1)
    have hs_sub : s ⊆ Finset.range N ×ˢ Finset.range N := by
      intro p hp
      have hle : p.1 + p.2 + 1 ≤ N := Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2 + 1) hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    calc ∑ p ∈ s, g p.1 p.2
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, g p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ => by dsimp [g]; positivity)
      _ = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, g k m := by rw [Finset.sum_product]
      _ ≤ ∑ k ∈ Finset.range N, (piK K (k + 1) : ℝ) * -Real.log (1 - t ^ (k + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← (hg_row k).tsum_eq]
          exact Summable.sum_le_tsum (Finset.range N) (fun m _ => by dsimp [g]; positivity) (hg_row k).summable
      _ ≤ ∑' k : ℕ, (piK K (k + 1) : ℝ) * -Real.log (1 - t ^ (k + 1)) := by
          refine Summable.sum_le_tsum (Finset.range N) (fun k _ => ?_) hsum_lhs
          have h1 := (neg_log_one_sub_sub_bounds (pow_nonneg ht0 (k + 1)) (ht_pow_le k)).1
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith [pow_nonneg ht0 (k + 1)])
  let H : ℕ × ℕ → ℝ := fun p =>
    if p.2 + 1 ∣ p.1 + 1 then
      (piK K (p.2 + 1) : ℝ) * t ^ (p.1 + 1) / (((p.1 + 1) / (p.2 + 1) : ℕ) : ℝ)
    else 0
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => ((p.1 + 1) * (p.2 + 1) - 1, p.1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨hprod, rfl⟩
    have hge1 : 1 ≤ (k₁ + 1) * (m₁ + 1) := Nat.mul_pos (Nat.succ_pos k₁) (Nat.succ_pos m₁)
    have hge2 : 1 ≤ (k₁ + 1) * (m₂ + 1) := Nat.mul_pos (Nat.succ_pos k₁) (Nat.succ_pos m₂)
    have hmul : (k₁ + 1) * (m₁ + 1) = (k₁ + 1) * (m₂ + 1) := by omega
    have hm : m₁ + 1 = m₂ + 1 := Nat.mul_left_cancel (Nat.succ_pos k₁) hmul
    ext <;> omega
  have hH_comp : ∀ p : ℕ × ℕ, H (φ p) = g p.1 p.2 := by
    rintro ⟨k, m⟩
    dsimp [H, φ, g]
    have hge : 1 ≤ (k + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos m)
    rw [Nat.sub_add_cancel hge, if_pos (dvd_mul_right (k + 1) (m + 1)),
      Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    push_cast
    ring
  have hH_off : ∀ p ∉ Set.range φ, H p = 0 := by
    rintro ⟨d, k⟩ hnot
    dsimp [H]
    rw [if_neg]
    rintro ⟨m, hm⟩
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      omega
    apply hnot
    refine ⟨(k, m - 1), ?_⟩
    dsimp [φ]
    ext
    · dsimp; rw [Nat.sub_add_cancel hm_pos, ← hm]; omega
    · rfl
  have hH_sum : Summable H := by
    refine summable_of_sum_le (fun p => by
      dsimp [H]; split_ifs <;> positivity) (c := ∑' d : ℕ, (qR * t) ^ (d + 1) / (d + 1 : ℝ)) fun s => ?_
    let N := s.sup (fun p => p.1 + p.2 + 1)
    have hs_sub : s ⊆ Finset.range N ×ˢ Finset.range N := by
      intro p hp
      have hle : p.1 + p.2 + 1 ≤ N := Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2 + 1) hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    have hrow_eq : ∀ d : ℕ, ∑ k ∈ Finset.range N, H (d, k) ≤ (qR * t) ^ (d + 1) / (d + 1 : ℝ) := by
      intro d
      have hsub : ∑ k ∈ Finset.range N, H (d, k) ≤ ∑ k ∈ Finset.range (d + 1), H (d, k) := by
        rcases le_or_gt N (d + 1) with hle | hgt
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
            (fun _ _ _ => by dsimp [H]; split_ifs <;> positivity)
        · have hzero : ∀ k ∈ Finset.range N, k ∉ Finset.range (d + 1) → H (d, k) = 0 := by
            intro k _ hk
            rw [Finset.mem_range] at hk
            dsimp [H]
            rw [if_neg]
            intro hdvd
            have := Nat.le_of_dvd (Nat.succ_pos d) hdvd
            omega
          exact (Finset.sum_subset (Finset.range_mono hgt.le) hzero).symm.le
      exact hsub.trans (sum_H_row_eq K t d).le
    calc ∑ p ∈ s, H p
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, H p :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ => by dsimp [H]; split_ifs <;> positivity)
      _ = ∑ d ∈ Finset.range N, ∑ k ∈ Finset.range N, H (d, k) := by rw [Finset.sum_product]
      _ ≤ ∑ d ∈ Finset.range N, (qR * t) ^ (d + 1) / (d + 1 : ℝ) := Finset.sum_le_sum fun d _ => hrow_eq d
      _ ≤ ∑' d : ℕ, (qR * t) ^ (d + 1) / (d + 1 : ℝ) :=
          Summable.sum_le_tsum (Finset.range N) (fun d _ => by positivity) hsum_rhs
  have htsum_eq : ∑' p : ℕ × ℕ, g p.1 p.2 = ∑' p : ℕ × ℕ, H p := by
    have h1 : (fun p : ℕ × ℕ => g p.1 p.2) = fun p => H (φ p) :=
      _root_.funext fun p => (hH_comp p).symm
    rw [h1]
    exact Function.Injective.tsum_eq hφ_inj fun p hp => not_not.mp fun hnot => hp (hH_off p hnot)
  have hlhs_eq : ∑' p : ℕ × ℕ, g p.1 p.2 =
      ∑' k : ℕ, (piK K (k + 1) : ℝ) * -Real.log (1 - t ^ (k + 1)) := by
    rw [hg_prod_sum.tsum_prod' (fun k => (hg_row k).summable)]
    exact tsum_congr fun k => (hg_row k).tsum_eq
  have hrhs_eq : ∑' p : ℕ × ℕ, H p = ∑' d : ℕ, (qR * t) ^ (d + 1) / (d + 1 : ℝ) := by
    have hrow_sum : ∀ d : ℕ, Summable (fun k => H (d, k)) := by
      intro d
      refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun k hk => ?_
      rw [Finset.mem_range] at hk
      dsimp [H]
      rw [if_neg]
      intro hdvd
      have := Nat.le_of_dvd (Nat.succ_pos d) hdvd
      omega
    rw [hH_sum.tsum_prod' hrow_sum]
    refine tsum_congr fun d => ?_
    rw [tsum_eq_sum (s := Finset.range (d + 1)) fun k hk => by
      rw [Finset.mem_range] at hk
      dsimp [H]
      rw [if_neg]
      intro hdvd
      have := Nat.le_of_dvd (Nat.succ_pos d) hdvd
      omega]
    exact sum_H_row_eq K t d
  refine ⟨hsum_lhs, hsum_rhs, ?_⟩
  rw [hsum_lhs.tsum_sub hsum_rhs, ← hlhs_eq, ← hrhs_eq, htsum_eq, sub_self]

open Classical in
theorem solution_aux : OMA.R_arxiv_1804_09847_R1_H2_R1.H2 := by
  intro K _ _
  set q := Fintype.card K
  set qR : ℝ := (q : ℝ)
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hqR_pos : 0 < qR := by positivity
  have hqR_ge2 : (2 : ℝ) ≤ qR := by
    dsimp only [qR]
    exact_mod_cast (by omega : 2 ≤ q)
  let r : ℝ := (Real.sqrt qR)⁻¹
  have hsqrt_gt1 : 1 < Real.sqrt qR := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
  have hqinv_half : qR⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hqR_ge2
  let F : ℝ → ℕ → ℝ := fun t d =>
    (piK K (d + 1) : ℝ) * -Real.log (1 - t ^ (d + 1)) - (qR * t) ^ (d + 1) / (d + 1 : ℝ)
  have hF_bound : ∀ t ∈ Set.Icc (0 : ℝ) qR⁻¹, ∀ d : ℕ, ‖F t d‖ ≤ (2 + qR) * r ^ (d + 1) := by
    intro t ht d
    rcases ht with ⟨ht0, htq⟩
    have ht_pow0 : 0 ≤ t ^ (d + 1) := pow_nonneg ht0 _
    have ht_pow_half : t ^ (d + 1) ≤ 1 / 2 := by
      have ht_half : t ≤ 1 / 2 := htq.trans hqinv_half
      calc t ^ (d + 1) ≤ (1 / 2 : ℝ) ^ (d + 1) := pow_le_pow_left₀ ht0 ht_half _
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := pow_one _
    have hlog := neg_log_one_sub_sub_bounds ht_pow0 ht_pow_half
    have hpi_le : (piK K (d + 1) : ℝ) ≤ qR ^ (d + 1) / (d + 1 : ℝ) := by
      have hnat := piK_mul_le K (Nat.succ_pos d)
      rw [Nat.succ_eq_add_one] at hnat
      have hmul : ((d + 1 : ℕ) : ℝ) * (piK K (d + 1) : ℝ) ≤ qR ^ (d + 1) := by
        dsimp only [qR]
        exact_mod_cast hnat
      push_cast at hmul
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hpi_err := piK_error_bound K (Nat.succ_pos d)
    have hsplit : F t d = (piK K (d + 1) : ℝ) * (-Real.log (1 - t ^ (d + 1)) - t ^ (d + 1)) -
        ((qR ^ (d + 1) - (d + 1 : ℝ) * (piK K (d + 1) : ℝ)) / (d + 1 : ℝ)) * t ^ (d + 1) := by
      dsimp [F]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hqt0 : 0 ≤ qR * t := mul_nonneg hqR_pos.le ht0
    have hqt1 : qR * t ≤ 1 := by
      calc qR * t ≤ qR * qR⁻¹ := mul_le_mul_of_nonneg_left htq hqR_pos.le
        _ = 1 := mul_inv_cancel₀ hqR_pos.ne'
    have hpow_qinv : t ^ (d + 1) ≤ (qR⁻¹) ^ (d + 1) := pow_le_pow_left₀ ht0 htq _
    have hqinv_r : qR⁻¹ = r ^ 2 := by
      dsimp [r]
      rw [inv_pow, Real.sq_sqrt hqR_pos.le]
    have hqinv_le_r : (qR⁻¹) ^ (d + 1) ≤ r ^ (d + 1) := by
      rw [hqinv_r, ← pow_mul]
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have ht1 : ‖(piK K (d + 1) : ℝ) * (-Real.log (1 - t ^ (d + 1)) - t ^ (d + 1))‖ ≤
        2 * r ^ (d + 1) := by
      have hnn : 0 ≤ (piK K (d + 1) : ℝ) * (-Real.log (1 - t ^ (d + 1)) - t ^ (d + 1)) :=
        mul_nonneg (Nat.cast_nonneg _) hlog.1
      rw [Real.norm_of_nonneg hnn]
      calc (piK K (d + 1) : ℝ) * (-Real.log (1 - t ^ (d + 1)) - t ^ (d + 1))
          ≤ qR ^ (d + 1) * (2 * (t ^ (d + 1)) ^ 2) :=
            mul_le_mul (le_trans hpi_le (div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ d + 1)))
              hlog.2 (by linarith [hlog.1]) (by positivity)
        _ = 2 * ((qR * t) ^ (d + 1) * t ^ (d + 1)) := by rw [mul_pow]; ring
        _ ≤ 2 * (1 ^ (d + 1) * (qR⁻¹) ^ (d + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (pow_le_pow_left₀ hqt0 hqt1 _) hpow_qinv ht_pow0 (by positivity)
        _ = 2 * (qR⁻¹) ^ (d + 1) := by simp
        _ ≤ 2 * r ^ (d + 1) := mul_le_mul_of_nonneg_left hqinv_le_r (by norm_num)
    have ht2 : ‖((qR ^ (d + 1) - (d + 1 : ℝ) * (piK K (d + 1) : ℝ)) / (d + 1 : ℝ)) * t ^ (d + 1)‖ ≤
        qR * r ^ (d + 1) := by
      have hnn : 0 ≤ ((qR ^ (d + 1) - (d + 1 : ℝ) * (piK K (d + 1) : ℝ)) / (d + 1 : ℝ)) * t ^ (d + 1) := by
        exact mul_nonneg (div_nonneg (by simpa using hpi_err.1) (by positivity)) ht_pow0
      rw [Real.norm_of_nonneg hnn]
      have hnum : (qR ^ (d + 1) - (d + 1 : ℝ) * (piK K (d + 1) : ℝ)) / (d + 1 : ℝ) ≤
          qR * (Real.sqrt qR) ^ (d + 1) := by
        have h1 : qR ^ (d + 1) - (d + 1 : ℝ) * (piK K (d + 1) : ℝ) ≤ qR * (Real.sqrt qR) ^ (d + 1) := by
          simpa using hpi_err.2
        exact (div_le_self (by simpa using hpi_err.1) (by linarith : (1 : ℝ) ≤ (d : ℝ) + 1)).trans h1
      have hsqrt_qinv : Real.sqrt qR * qR⁻¹ = r := by
        dsimp [r]
        have hsq : Real.sqrt qR * Real.sqrt qR = qR := Real.mul_self_sqrt hqR_pos.le
        have hsnz : Real.sqrt qR ≠ 0 := Real.sqrt_ne_zero'.mpr hqR_pos
        calc Real.sqrt qR * qR⁻¹ = Real.sqrt qR * (Real.sqrt qR * Real.sqrt qR)⁻¹ := by rw [hsq]
          _ = (Real.sqrt qR)⁻¹ := by field_simp [hsnz]
      calc ((qR ^ (d + 1) - (d + 1 : ℝ) * (piK K (d + 1) : ℝ)) / (d + 1 : ℝ)) * t ^ (d + 1)
          ≤ (qR * (Real.sqrt qR) ^ (d + 1)) * (qR⁻¹) ^ (d + 1) :=
            mul_le_mul hnum hpow_qinv ht_pow0 (by positivity)
        _ = qR * ((Real.sqrt qR * qR⁻¹) ^ (d + 1)) := by rw [mul_pow]; ring
        _ = qR * r ^ (d + 1) := by rw [hsqrt_qinv]
    calc ‖F t d‖
        ≤ ‖(piK K (d + 1) : ℝ) * (-Real.log (1 - t ^ (d + 1)) - t ^ (d + 1))‖ +
          ‖((qR ^ (d + 1) - (d + 1 : ℝ) * (piK K (d + 1) : ℝ)) / (d + 1 : ℝ)) * t ^ (d + 1)‖ := by
            rw [hsplit]; exact norm_sub_le _ _
      _ ≤ 2 * r ^ (d + 1) + qR * r ^ (d + 1) := add_le_add ht1 ht2
      _ = (2 + qR) * r ^ (d + 1) := by ring
  have hbound_sum : Summable (fun d : ℕ => (2 + qR) * r ^ (d + 1)) :=
    ((summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective).mul_left (2 + qR)
  have hF_lim : ∑' d : ℕ, F qR⁻¹ d = 0 := by
    let 𝓕 := nhdsWithin qR⁻¹ (Set.Ioo (0 : ℝ) qR⁻¹)
    have hne : 𝓕.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by positivity : (0 : ℝ) ≠ qR⁻¹)]
      exact Set.right_mem_Icc.mpr (inv_nonneg.mpr hqR_pos.le))
    have hcont : ∀ d : ℕ, Filter.Tendsto (fun t => F t d) 𝓕 (nhds (F qR⁻¹ d)) := by
      intro d
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      dsimp [F]
      refine ContinuousAt.tendsto ?_
      have h1 : 1 - (qR⁻¹) ^ (d + 1) ≠ 0 := by
        have hle : (qR⁻¹) ^ (d + 1) ≤ 1 / 2 := by
          calc (qR⁻¹) ^ (d + 1) ≤ (1 / 2 : ℝ) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hqinv_half _
            _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 2 := pow_one _
        linarith
      fun_prop (disch := exact h1)
    have hbd_ev : ∀ᶠ t in 𝓕, ∀ d : ℕ, ‖F t d‖ ≤ (2 + qR) * r ^ (d + 1) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht d =>
        hF_bound t ⟨ht.1.le, ht.2.le⟩ d
    have htend := tendsto_tsum_of_dominated_convergence hbound_sum hcont hbd_ev
    have hconst : Filter.Tendsto (fun t : ℝ => ∑' d : ℕ, F t d) 𝓕 (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (gen_fun_identity K ht.1.le ht.2).2.2.symm
    exact tendsto_nhds_unique htend hconst
  have hFq_sum : Summable (fun d : ℕ => F qR⁻¹ d) :=
    Summable.of_norm_bounded hbound_sum fun d => hF_bound qR⁻¹ ⟨by positivity, le_rfl⟩ d
  let δ := r⁻¹ - 1
  have hδ : 0 < δ := sub_pos.mpr (one_lt_inv₀ hr0 |>.mpr hr1)
  let B : ℝ := (2 + qR) * r / ((1 - r) * δ) + 1
  refine ⟨B, fun M hM => ?_⟩
  have hM_pos : (0 : ℝ) < M := by positivity
  have hdiff_eq : (∑ d ∈ Finset.Icc 1 M, (piK K d : ℝ) * -Real.log (1 - (qR ^ d)⁻¹)) -
      (harmonic M : ℝ) = ∑ d ∈ Finset.range M, F qR⁻¹ d := by
    rw [harmonic_eq_sum_Icc, ← Finset.sum_sub_distrib, sum_Icc_succ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [F]
    rw [inv_pow, mul_inv_cancel₀ hqR_pos.ne', one_pow]
    push_cast
    ring
  have htail_eq : ∑ d ∈ Finset.range M, F qR⁻¹ d = - ∑' d : ℕ, F qR⁻¹ (d + M) := by
    have hsplit := hFq_sum.sum_add_tsum_nat_add M
    rw [hF_lim] at hsplit
    linarith
  have htail_bound : ‖∑' d : ℕ, F qR⁻¹ (d + M)‖ ≤ ((2 + qR) * r / ((1 - r) * δ)) / (M : ℝ) := by
    have hsum_tail : Summable (fun d : ℕ => (2 + qR) * r ^ (d + M + 1)) :=
      hbound_sum.comp_injective (add_left_injective M)
    have hnorm_sum : Summable (fun d : ℕ => ‖F qR⁻¹ (d + M)‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _)
        (fun d => hF_bound qR⁻¹ ⟨by positivity, le_rfl⟩ (d + M)) hsum_tail
    have hrM : r ^ M ≤ δ⁻¹ / (M : ℝ) := by
      have hbern : 1 + (M : ℝ) * δ ≤ (1 + δ) ^ M := one_add_mul_le_pow (by linarith) M
      have h1d : (1 + δ) = r⁻¹ := by dsimp [δ]; ring
      rw [h1d, inv_pow] at hbern
      have hMδ : (M : ℝ) * δ ≤ (r ^ M)⁻¹ := by linarith
      rw [le_div_iff₀ hM_pos]
      calc r ^ M * M ≤ (M * δ)⁻¹ * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
            rw [← inv_inv (r ^ M)]
            exact inv_anti₀ (by positivity) hMδ
        _ = δ⁻¹ := by field_simp
    calc ‖∑' d : ℕ, F qR⁻¹ (d + M)‖
        ≤ ∑' d : ℕ, ‖F qR⁻¹ (d + M)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' d : ℕ, (2 + qR) * r ^ (d + M + 1) :=
          Summable.tsum_le_tsum (fun d => hF_bound qR⁻¹ ⟨by positivity, le_rfl⟩ (d + M))
            hnorm_sum hsum_tail
      _ = ((2 + qR) * r ^ (M + 1)) * ∑' d : ℕ, r ^ d := by
          rw [← tsum_mul_left]
          refine tsum_congr fun d => ?_
          rw [show d + M + 1 = M + 1 + d by omega, pow_add]
          ring
      _ = (2 + qR) * r ^ (M + 1) * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0.le hr1]
      _ = ((2 + qR) * r / (1 - r)) * r ^ M := by rw [pow_succ']; ring
      _ ≤ ((2 + qR) * r / (1 - r)) * (δ⁻¹ / (M : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hrM (div_nonneg (by positivity) (by linarith))
      _ = ((2 + qR) * r / ((1 - r) * δ)) / (M : ℝ) := by simp only [div_eq_mul_inv, mul_inv]; ring
  have hhar := harmonic_sub_log_bound M hM
  have hgoal_split : (∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
        -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M - Real.eulerMascheroniConstant =
      ((∑ d ∈ Finset.Icc 1 M, (piK K d : ℝ) * -Real.log (1 - (qR ^ d)⁻¹)) - (harmonic M : ℝ)) +
        ((harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant) := by
    have hpi : ∀ d : ℕ, (((monicOfDegree K d).filter Irreducible).card : ℝ) = (piK K d : ℝ) :=
      fun d => by simp [piK]
    simp only [hpi]
    ring
  rw [hgoal_split, hdiff_eq, htail_eq]
  calc |(- ∑' d : ℕ, F qR⁻¹ (d + M)) + ((harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant)|
      ≤ |- ∑' d : ℕ, F qR⁻¹ (d + M)| + |(harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant| :=
        abs_add_le _ _
    _ = ‖∑' d : ℕ, F qR⁻¹ (d + M)‖ + |(harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant| := by
        rw [abs_neg]; rfl
    _ ≤ ((2 + qR) * r / ((1 - r) * δ)) / (M : ℝ) + 1 / (M : ℝ) := add_le_add htail_bound hhar
    _ = B / (M : ℝ) := by dsimp [B]; ring

end OMA.P_arxiv_1804_09847_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H2_R1.H2 :=
  OMA.P_arxiv_1804_09847_R1_H2_R1_H2.solution_aux
