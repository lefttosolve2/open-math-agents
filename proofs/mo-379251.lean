import OMAStatements.S_mo_379251

open Filter Topology BigOperators

namespace OMA.Mo379251Proof

private noncomputable def rootOfUnity (N : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))

private lemma norm_rootOfUnity (N : ℕ) (m : ℤ) : ‖rootOfUnity N m‖ = 1 := by
  unfold rootOfUnity
  have hrew : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma rootOfUnity_zero (N : ℕ) : rootOfUnity N 0 = 1 := by
  simp [rootOfUnity]

private lemma rootOfUnity_add (N : ℕ) (a b : ℤ) :
    rootOfUnity N (a + b) = rootOfUnity N a * rootOfUnity N b := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rootOfUnity_mul_nat (N : ℕ) (m : ℤ) (a : ℕ) :
    rootOfUnity N (m * (a : ℤ)) = (rootOfUnity N m) ^ a := by
  induction a with
  | zero => simp [rootOfUnity_zero]
  | succ a ih =>
    rw [Nat.cast_succ, mul_add, mul_one, rootOfUnity_add, ih, pow_succ]

private lemma rootOfUnity_eq_one_iff {N : ℕ} (hN : 0 < N) (m : ℤ) :
    rootOfUnity N m = 1 ↔ (N : ℤ) ∣ m := by
  unfold rootOfUnity
  rw [Complex.exp_eq_one_iff]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * ((k : ℂ) * (N : ℂ)) := by
      have := congr_arg (· * (N : ℂ)) hk
      rw [div_mul_cancel₀ _ hN0] at this
      linear_combination this
    have h2 : (m : ℂ) = (k : ℂ) * (N : ℂ) := mul_left_cancel₀ h2piI h1
    have h3 : (m : ℂ) = (((N : ℤ) * k : ℤ) : ℂ) := by push_cast; rw [h2]; ring
    exact Int.cast_injective h3
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp [hN0]

private lemma sum_rootOfUnity {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ a : Fin N, rootOfUnity N (m * (a : ℕ)) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hrew : ∑ a : Fin N, rootOfUnity N (m * (a : ℕ)) =
      ∑ a ∈ Finset.range N, (rootOfUnity N m) ^ a := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => (rootOfUnity N m) ^ a) N]
    refine Finset.sum_congr rfl fun a _ => rootOfUnity_mul_nat N m a
  rw [hrew]
  split_ifs with hdvd
  · have h1 : rootOfUnity N m = 1 := (rootOfUnity_eq_one_iff hN m).mpr hdvd
    simp [h1]
  · have hne : rootOfUnity N m ≠ 1 := fun h => hdvd ((rootOfUnity_eq_one_iff hN m).mp h)
    have hmul : (∑ a ∈ Finset.range N, (rootOfUnity N m) ^ a) * (rootOfUnity N m - 1) =
        (rootOfUnity N m) ^ N - 1 := geom_sum_mul (rootOfUnity N m) N
    have hpow : (rootOfUnity N m) ^ N = 1 := by
      rw [← rootOfUnity_mul_nat, rootOfUnity_eq_one_iff hN]
      exact dvd_mul_left (N : ℤ) m
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private lemma summable_prod_pow {d : ℕ} {q : Fin d → ℝ}
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∀ k, q k < 1) :
    Summable (fun j : Fin d → ℕ => ∏ k : Fin d, q k ^ j k) := by
  refine summable_of_sum_le (fun j => Finset.prod_nonneg fun k _ => pow_nonneg (hq0 k) _)
    (c := ∏ k : Fin d, (1 - q k)⁻¹) fun S => ?_
  let N : ℕ := 1 + S.sup (fun j => Finset.univ.sup j)
  let box : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range N)
  have hsub : S ⊆ box := by
    intro j hj
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_range]
    have h1 : j k ≤ Finset.univ.sup j := Finset.le_sup (f := j) (Finset.mem_univ k)
    have h2 : Finset.univ.sup j ≤ S.sup (fun j => Finset.univ.sup j) := Finset.le_sup hj
    omega
  have hbox_eq : ∑ j ∈ box, ∏ k : Fin d, q k ^ j k =
      ∏ k : Fin d, ∑ m ∈ Finset.range N, q k ^ m := by
    symm
    exact Finset.prod_univ_sum (t := fun _ : Fin d => Finset.range N) (f := fun k m => q k ^ m)
  calc
    ∑ j ∈ S, ∏ k : Fin d, q k ^ j k ≤ ∑ j ∈ box, ∏ k : Fin d, q k ^ j k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
        Finset.prod_nonneg fun k _ => pow_nonneg (hq0 k) _)
    _ = ∏ k : Fin d, ∑ m ∈ Finset.range N, q k ^ m := hbox_eq
    _ ≤ ∏ k : Fin d, (1 - q k)⁻¹ := by
      refine Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun m _ => pow_nonneg (hq0 k) _)
        fun k _ => ?_
      have hgeom := summable_geometric_of_lt_one (hq0 k) (hq1 k)
      calc
        ∑ m ∈ Finset.range N, q k ^ m ≤ ∑' m : ℕ, q k ^ m :=
          hgeom.sum_le_tsum (Finset.range N) (fun m _ => pow_nonneg (hq0 k) _)
        _ = (1 - q k)⁻¹ := tsum_geometric_of_lt_one (hq0 k) (hq1 k)

private lemma coeff_bound_for_radius {d : ℕ} {ρ r : Fin d → ℝ}
    {f : (Fin d → ℂ) → ℂ} {c : (Fin d → ℕ) → ℂ} {M : ℝ}
    (hr0 : ∀ k, 0 < r k) (hrρ : ∀ k, r k < ρ k)
    (hsum : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
      HasSum (fun j : Fin d → ℕ => c j * ∏ k, z k ^ j k) (f z))
    (hM : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) → ‖f z‖ ≤ M)
    (i : Fin d → ℕ) :
    ‖c i‖ * ∏ k, r k ^ i k ≤ M := by
  let r' : Fin d → ℝ := fun k => (r k + ρ k) / 2
  have hr'0 : ∀ k, 0 < r' k := fun k => by dsimp only [r']; linarith [hr0 k, hrρ k]
  have hr_lt_r' : ∀ k, r k < r' k := fun k => by dsimp only [r']; linarith [hrρ k]
  have hr'_lt_ρ : ∀ k, r' k < ρ k := fun k => by dsimp only [r']; linarith [hrρ k]
  have hsum_r' : Summable (fun j : Fin d → ℕ => c j * ∏ k, (r' k : ℂ) ^ j k) :=
    (hsum (fun k => (r' k : ℂ)) (fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hr'0 k))]; exact hr'_lt_ρ k)).summable
  have htend0 : Tendsto (fun j : Fin d → ℕ => ‖c j * ∏ k, (r' k : ℂ) ^ j k‖) cofinite (𝓝 0) := by
    simpa using hsum_r'.tendsto_cofinite_zero.norm
  have hfin : {j : Fin d → ℕ | (1 : ℝ) ≤ ‖c j * ∏ k, (r' k : ℂ) ^ j k‖}.Finite := by
    have hev : ∀ᶠ j in cofinite, ‖c j * ∏ k, (r' k : ℂ) ^ j k‖ < 1 :=
      htend0.eventually (gt_mem_nhds one_pos)
    rw [Filter.eventually_cofinite] at hev
    simpa [not_lt] using hev
  let B : ℝ := 1 + ∑ j ∈ hfin.toFinset, ‖c j * ∏ k, (r' k : ℂ) ^ j k‖
  have hB_nonneg : 0 ≤ B := by
    have : 0 ≤ ∑ j ∈ hfin.toFinset, ‖c j * ∏ k, (r' k : ℂ) ^ j k‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hterm_le : ∀ j : Fin d → ℕ, ‖c j‖ * ∏ k, r k ^ j k ≤ B * ∏ k, (r k / r' k) ^ j k := by
    intro j
    have h1 : ‖c j‖ * ∏ k, r' k ^ j k ≤ B := by
      have heq : ‖c j * ∏ k, (r' k : ℂ) ^ j k‖ = ‖c j‖ * ∏ k, r' k ^ j k := by
        rw [norm_mul, norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hr'0 k))]
      rw [← heq]
      by_cases hj : j ∈ hfin.toFinset
      · have hle : ‖c j * ∏ k, (r' k : ℂ) ^ j k‖ ≤
            ∑ j' ∈ hfin.toFinset, ‖c j' * ∏ k, (r' k : ℂ) ^ j' k‖ :=
          Finset.single_le_sum (f := fun j' => ‖c j' * ∏ k, (r' k : ℂ) ^ j' k‖)
            (fun _ _ => norm_nonneg _) hj
        linarith
      · have hlt : ‖c j * ∏ k, (r' k : ℂ) ^ j k‖ < 1 := by
          by_contra hge
          exact hj (hfin.mem_toFinset.mpr (not_lt.mp hge))
        have hsum_nn : 0 ≤ ∑ j' ∈ hfin.toFinset, ‖c j' * ∏ k, (r' k : ℂ) ^ j' k‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
    have hprod_eq : ∏ k, r k ^ j k = (∏ k, r' k ^ j k) * ∏ k, (r k / r' k) ^ j k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt (hr'0 k))]
    rw [hprod_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun k _ =>
      pow_nonneg (div_nonneg (le_of_lt (hr0 k)) (le_of_lt (hr'0 k))) _)
  have hq_summable : Summable (fun j : Fin d → ℕ => ∏ k, (r k / r' k) ^ j k) :=
    summable_prod_pow (fun k => div_nonneg (le_of_lt (hr0 k)) (le_of_lt (hr'0 k)))
      (fun k => (div_lt_one (hr'0 k)).mpr (hr_lt_r' k))
  have hnorm_summable : Summable (fun j : Fin d → ℕ => ‖c j‖ * ∏ k, r k ^ j k) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun k _ => pow_nonneg (le_of_lt (hr0 k)) _))
      hterm_le (hq_summable.mul_left B)
  -- For every N > max_k (i k), bound ‖c i‖ * ∏ r^i ≤ M + tail_N
  let N0 : ℕ := 1 + Finset.univ.sup i
  have hbound_N : ∀ N : ℕ, N0 ≤ N →
      ‖c i‖ * ∏ k, r k ^ i k ≤ M +
        ∑' j : Fin d → ℕ,
          if j ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N) then 0
          else ‖c j‖ * ∏ k, r k ^ j k := by
    intro N hN0
    have hN_pos : 0 < N := by omega
    have hi_lt : ∀ k, i k < N := fun k => by
      have : i k ≤ Finset.univ.sup i := Finset.le_sup (f := i) (Finset.mem_univ k)
      omega
    let z : (Fin d → Fin N) → Fin d → ℂ := fun a k =>
      (r k : ℂ) * rootOfUnity N (a k : ℕ)
    have hz_in : ∀ a k, ‖z a k‖ < ρ k := fun a k => by
      simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hr0 k)),
        norm_rootOfUnity, mul_one]
      exact hrρ k
    let w : (Fin d → Fin N) → ℂ := fun a =>
      ((N : ℂ) ^ d)⁻¹ * ∏ k : Fin d, rootOfUnity N (-((i k : ℤ) * (a k : ℕ)))
    let avg : ℂ := ∑ a : Fin d → Fin N, w a * f (z a)
    have havg_norm : ‖avg‖ ≤ M := by
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (fun k => by simp [lt_trans (hr0 k) (hrρ k)]))
      calc
        ‖avg‖ ≤ ∑ a : Fin d → Fin N, ‖w a * f (z a)‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin d → Fin N, ((N : ℝ) ^ d)⁻¹ * M := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_mul]
          have hw_norm : ‖w a‖ = ((N : ℝ) ^ d)⁻¹ := by
            simp only [w, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_prod,
              norm_rootOfUnity, Finset.prod_const_one, mul_one]
          rw [hw_norm]
          exact mul_le_mul_of_nonneg_left (hM (z a) (hz_in a)) (by positivity)
        _ = (Fintype.card (Fin d → Fin N) : ℝ) * (((N : ℝ) ^ d)⁻¹ * M) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = M := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
          have hNd : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (ne_of_gt hN_pos))
          field_simp [hNd]
    -- Compute avg via HasSum
    have hHasSum_each : ∀ a : Fin d → Fin N,
        HasSum (fun j : Fin d → ℕ => w a * (c j * ∏ k, z a k ^ j k)) (w a * f (z a)) :=
      fun a => (hsum (z a) (hz_in a)).mul_left (w a)
    have hHasSum_avg : HasSum
        (fun j : Fin d → ℕ => ∑ a : Fin d → Fin N, w a * (c j * ∏ k, z a k ^ j k)) avg :=
      hasSum_sum fun a _ => hHasSum_each a
    have hterm_simp : ∀ j : Fin d → ℕ,
        ∑ a : Fin d → Fin N, w a * (c j * ∏ k, z a k ^ j k) =
          if ∀ k : Fin d, (N : ℤ) ∣ (j k : ℤ) - (i k : ℤ) then c j * ∏ k, (r k : ℂ) ^ j k
          else 0 := by
      intro j
      have h1 : ∀ a : Fin d → Fin N,
          w a * (c j * ∏ k, z a k ^ j k) =
            (c j * ∏ k, (r k : ℂ) ^ j k) * ((N : ℂ) ^ d)⁻¹ *
              ∏ k : Fin d, rootOfUnity N (((j k : ℤ) - (i k : ℤ)) * (a k : ℕ)) := by
        intro a
        have hza : ∏ k, z a k ^ j k =
            (∏ k, (r k : ℂ) ^ j k) * ∏ k, rootOfUnity N ((j k : ℤ) * (a k : ℕ)) := by
          simp only [z, mul_pow, Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← rootOfUnity_mul_nat, mul_comm]
        rw [hza]
        simp only [w]
        have hprod_comb : (∏ k : Fin d, rootOfUnity N (-((i k : ℤ) * (a k : ℕ)))) *
            (∏ k : Fin d, rootOfUnity N ((j k : ℤ) * (a k : ℕ))) =
            ∏ k : Fin d, rootOfUnity N (((j k : ℤ) - (i k : ℤ)) * (a k : ℕ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← rootOfUnity_add]
          congr 1; ring
        calc
          ((N : ℂ) ^ d)⁻¹ * (∏ k, rootOfUnity N (-((i k : ℤ) * (a k : ℕ)))) *
              (c j * ((∏ k, (r k : ℂ) ^ j k) * ∏ k, rootOfUnity N ((j k : ℤ) * (a k : ℕ))))
              = (c j * ∏ k, (r k : ℂ) ^ j k) * ((N : ℂ) ^ d)⁻¹ *
                ((∏ k, rootOfUnity N (-((i k : ℤ) * (a k : ℕ)))) *
                 (∏ k, rootOfUnity N ((j k : ℤ) * (a k : ℕ)))) := by ring
          _ = _ := by rw [hprod_comb]
      simp_rw [h1, ← Finset.mul_sum]
      have hprod_sum : ∑ a : Fin d → Fin N,
          ∏ k : Fin d, rootOfUnity N (((j k : ℤ) - (i k : ℤ)) * (a k : ℕ)) =
          ∏ k : Fin d, ∑ a : Fin N, rootOfUnity N (((j k : ℤ) - (i k : ℤ)) * (a : ℕ)) := by
        symm
        exact Fintype.prod_sum (fun (k : Fin d) (a : Fin N) =>
          rootOfUnity N (((j k : ℤ) - (i k : ℤ)) * (a : ℕ)))
      rw [hprod_sum]
      simp_rw [sum_rootOfUnity hN_pos]
      by_cases hall : ∀ k : Fin d, (N : ℤ) ∣ (j k : ℤ) - (i k : ℤ)
      · rw [if_pos hall]
        have hprodN : ∏ k : Fin d, (if (N : ℤ) ∣ (j k : ℤ) - (i k : ℤ) then (N : ℂ) else 0) =
            (N : ℂ) ^ d := by
          simp [hall]
        rw [hprodN, mul_assoc, inv_mul_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr (ne_of_gt hN_pos))),
          mul_one]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨k0, hk0⟩ := hall
        have hprod0 : ∏ k : Fin d, (if (N : ℤ) ∣ (j k : ℤ) - (i k : ℤ) then (N : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k0) (if_neg hk0)
        rw [hprod0, mul_zero]
    -- Rewrite hHasSum_avg using hterm_simp
    let g : (Fin d → ℕ) → ℂ := fun j =>
      if ∀ k : Fin d, (N : ℤ) ∣ (j k : ℤ) - (i k : ℤ) then c j * ∏ k, (r k : ℂ) ^ j k else 0
    have hg_hasSum : HasSum g avg := hHasSum_avg.congr_fun fun j => (hterm_simp j).symm
    let g_tail : (Fin d → ℕ) → ℂ := fun j => if j = i then 0 else g j
    have hg_i : g i = c i * ∏ k, (r k : ℂ) ^ i k := by simp [g]
    have hsplit : ∀ j, g j = (if j = i then c i * ∏ k, (r k : ℂ) ^ i k else 0) + g_tail j := by
      intro j; by_cases hji : j = i <;> simp [g_tail, hji, hg_i]
    have hterm_norm : ∀ j, ‖g_tail j‖ ≤
        if j ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N) then 0
        else ‖c j‖ * ∏ k, r k ^ j k := by
      intro j
      by_cases hji : j = i
      · simp only [g_tail, if_pos hji, norm_zero]
        split_ifs
        · rfl
        · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (le_of_lt (hr0 k)) _)
      · by_cases hdvd : ∀ k : Fin d, (N : ℤ) ∣ (j k : ℤ) - (i k : ℤ)
        · have hnotbox : j ∉ Fintype.piFinset (fun _ : Fin d => Finset.range N) := by
            intro hbox
            apply hji
            funext k
            have hjk : j k < N := Finset.mem_range.mp (Fintype.mem_piFinset.mp hbox k)
            have hik : i k < N := hi_lt k
            obtain ⟨q, hq⟩ := hdvd k
            have hq0 : q = 0 := by nlinarith
            rw [hq0, mul_zero] at hq
            omega
          rw [if_neg hnotbox]
          simp only [g_tail, if_neg hji, g, if_pos hdvd, norm_mul, norm_prod]
          refine le_of_eq (congr_arg (‖c j‖ * ·) (Finset.prod_congr rfl fun k _ => ?_))
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hr0 k))]
        · simp only [g_tail, if_neg hji, g, if_neg hdvd, norm_zero]
          split_ifs
          · rfl
          · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (le_of_lt (hr0 k)) _)
    have htail_summable_real : Summable (fun j : Fin d → ℕ =>
        if j ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N) then 0
        else ‖c j‖ * ∏ k, r k ^ j k) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hnorm_summable
      · split_ifs
        · rfl
        · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (le_of_lt (hr0 k)) _)
      · split_ifs
        · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (le_of_lt (hr0 k)) _)
        · rfl
    have hgtail_summable_norm : Summable (fun j => ‖g_tail j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm htail_summable_real
    have hgtail_summable : Summable g_tail := hgtail_summable_norm.of_norm
    have havg_eq : avg = c i * ∏ k, (r k : ℂ) ^ i k + ∑' j, g_tail j := by
      have hsingle : HasSum (fun j => if j = i then c i * ∏ k, (r k : ℂ) ^ i k else 0)
          (c i * ∏ k, (r k : ℂ) ^ i k) := hasSum_ite_eq i _
      have hcomb := hsingle.add hgtail_summable.hasSum
      exact hg_hasSum.unique (hcomb.congr_fun hsplit)
    have hci_eq : c i * ∏ k, (r k : ℂ) ^ i k = avg - ∑' j, g_tail j := by
      linear_combination -havg_eq
    have hci_norm : ‖c i‖ * ∏ k, r k ^ i k = ‖c i * ∏ k, (r k : ℂ) ^ i k‖ := by
      rw [norm_mul, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hr0 k))]
    calc
      ‖c i‖ * ∏ k, r k ^ i k = ‖avg - ∑' j, g_tail j‖ := by rw [hci_norm, hci_eq]
      _ ≤ ‖avg‖ + ‖∑' j, g_tail j‖ := norm_sub_le _ _
      _ ≤ M + ∑' j, ‖g_tail j‖ := add_le_add havg_norm (norm_tsum_le_tsum_norm hgtail_summable_norm)
      _ ≤ M + ∑' j, (if j ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N) then 0
          else ‖c j‖ * ∏ k, r k ^ j k) :=
        add_le_add le_rfl (hgtail_summable_norm.tsum_le_tsum hterm_norm htail_summable_real)
  -- Show the tail converges to 0 as N → ∞
  have htail_tendsto : Tendsto (fun N : ℕ =>
      ∑' j : Fin d → ℕ,
        if j ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N) then 0
        else ‖c j‖ * ∏ k, r k ^ j k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htsum := Metric.tendsto_nhds.mp hnorm_summable.hasSum ε hε
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp htsum
    let N1 : ℕ := 1 + S.sup (fun j => Finset.univ.sup j)
    refine ⟨N1, fun N hN => ?_⟩
    let box : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range N)
    have hsub : S ⊆ box := by
      intro j hj
      rw [Fintype.mem_piFinset]
      intro k
      rw [Finset.mem_range]
      have h1 : j k ≤ Finset.univ.sup j := Finset.le_sup (f := j) (Finset.mem_univ k)
      have h2 : Finset.univ.sup j ≤ S.sup (fun j => Finset.univ.sup j) := Finset.le_sup hj
      omega
    have hbox_close := hS box hsub
    have htail_eq : (∑' j : Fin d → ℕ,
        if j ∈ box then 0 else ‖c j‖ * ∏ k, r k ^ j k) =
        (∑' j : Fin d → ℕ, ‖c j‖ * ∏ k, r k ^ j k) - ∑ j ∈ box, ‖c j‖ * ∏ k, r k ^ j k := by
      have hin : HasSum (fun j => if j ∈ box then ‖c j‖ * ∏ k, r k ^ j k else 0)
          (∑ j ∈ box, ‖c j‖ * ∏ k, r k ^ j k) := by
        simpa using hasSum_sum_of_ne_finset_zero (s := box)
          (f := fun j => if j ∈ box then ‖c j‖ * ∏ k, r k ^ j k else 0)
          (fun j hj => if_neg hj)
      have hout_summable : Summable (fun j => if j ∈ box then 0 else ‖c j‖ * ∏ k, r k ^ j k) := by
        refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hnorm_summable
        · split_ifs
          · rfl
          · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (le_of_lt (hr0 k)) _)
        · split_ifs
          · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (le_of_lt (hr0 k)) _)
          · rfl
      have htot := hin.add hout_summable.hasSum
      have htot_eq : ∑' j, ‖c j‖ * ∏ k, r k ^ j k =
          (∑ j ∈ box, ‖c j‖ * ∏ k, r k ^ j k) +
            ∑' j, (if j ∈ box then 0 else ‖c j‖ * ∏ k, r k ^ j k) := by
        have hfn : ∀ j, ‖c j‖ * ∏ k, r k ^ j k =
            (if j ∈ box then ‖c j‖ * ∏ k, r k ^ j k else 0) +
            (if j ∈ box then 0 else ‖c j‖ * ∏ k, r k ^ j k) := by
          intro j; by_cases hj : j ∈ box <;> simp [hj]
        exact hnorm_summable.hasSum.unique (htot.congr_fun hfn)
      linarith
    rw [Real.dist_eq, sub_zero, htail_eq]
    rw [Real.dist_eq, abs_sub_comm] at hbox_close
    exact hbox_close
  have hrhs_tendsto : Tendsto (fun N : ℕ =>
      M + ∑' j : Fin d → ℕ,
        if j ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N) then 0
        else ‖c j‖ * ∏ k, r k ^ j k) atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add htail_tendsto
  exact ge_of_tendsto hrhs_tendsto (eventually_atTop.mpr ⟨N0, hbound_N⟩)

end OMA.Mo379251Proof

open OMA.S_mo_379251 OMA.Mo379251Proof

theorem OMA.solution : type_of% @OMA.S_mo_379251.main := by
  intro d ρ f c M hρ _hdiff hsum hM i
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (fun k => by simp [hρ k]))
  have hprod_pos : 0 < ∏ k, ρ k ^ i k :=
    Finset.prod_pos fun k _ => pow_pos (hρ k) _
  -- Take r_n k = (1 - 1/(n+2)) * ρ k and let n → ∞
  have hsharp : ‖c i‖ * ∏ k, ρ k ^ i k ≤ M := by
    let t : ℕ → ℝ := fun n => 1 - ((n : ℝ) + 2)⁻¹
    have ht_pos : ∀ n, 0 < t n := fun n => by
      have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) h1
      simp only [t]; linarith
    have ht_lt1 : ∀ n, t n < 1 := fun n => by
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      simp only [t]; linarith
    have hstep : ∀ n : ℕ, ‖c i‖ * (t n) ^ (∑ k, i k) * ∏ k, ρ k ^ i k ≤ M := by
      intro n
      have h := coeff_bound_for_radius (r := fun k => t n * ρ k)
        (fun k => mul_pos (ht_pos n) (hρ k))
        (fun k => mul_lt_of_lt_one_left (hρ k) (ht_lt1 n))
        hsum hM i
      have hprod : ∏ k, (t n * ρ k) ^ i k = (t n) ^ (∑ k, i k) * ∏ k, ρ k ^ i k := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod] at h
      linarith
    have ht_tendsto : Tendsto t atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [t] using tendsto_const_nhds.sub hinv
    have hlhs_tendsto : Tendsto (fun n : ℕ => ‖c i‖ * (t n) ^ (∑ k, i k) * ∏ k, ρ k ^ i k)
        atTop (𝓝 (‖c i‖ * ∏ k, ρ k ^ i k)) := by
      have hpow : Tendsto (fun n : ℕ => (t n) ^ (∑ k, i k)) atTop (𝓝 1) := by
        simpa using ht_tendsto.pow (∑ k, i k)
      simpa using (tendsto_const_nhds.mul hpow).mul tendsto_const_nhds
    exact le_of_tendsto hlhs_tendsto (Eventually.of_forall hstep)
  have h1 : ‖c i‖ ≤ (∏ k, ρ k ^ i k)⁻¹ * M := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hprod_pos).mpr hsharp
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ d :=
    one_le_pow₀ (by linarith [Real.pi_gt_three])
  calc
    ‖c i‖ ≤ (∏ k, ρ k ^ i k)⁻¹ * M := h1
    _ = 1 * ((∏ k, ρ k ^ i k)⁻¹ * M) := (one_mul _).symm
    _ ≤ (2 * Real.pi) ^ d * ((∏ k, ρ k ^ i k)⁻¹ * M) :=
      mul_le_mul_of_nonneg_right h2pi (mul_nonneg (inv_nonneg.mpr (le_of_lt hprod_pos)) hM_nn)
    _ = (2 * Real.pi) ^ d * (∏ k, ρ k ^ i k)⁻¹ * M := by ring
