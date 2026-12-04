import OMAStatements.S_mo_379251
import Mathlib

/-!
Proof of MathOverflow 379251 as stated: the Cauchy estimate `|c_i| ≤ M / ρ^i`, which is even
stronger than the stated bound with the extra factor `(2π)^d ≥ 1`.

Fix radii `0 < r_k < ρ_k` and `N ≥ 1`, and let `ζ = e^{2πi/N}`. Average
`f (r_k ζ^{θ_k})_k · ∏_k ζ^{-θ_k i_k}` over `θ ∈ (ℤ/N)^d`.
- *Bound.* The average is at most `M` in absolute value.
- *Orthogonality.* Expanding `f` in its power series and using
  `(1/N) ∑_t ζ^{t a} ζ^{-t b} = [a ≡ b mod N]`, the average equals
  `∑_j c_j r^j [j ≡ i mod N]`.
- *Limit in `N`.* As `N → ∞` this tends to `c_i r^i`, by dominated convergence with the summable
  bound `|c_j| r^j`: absolute convergence holds in finite dimension.
- *Limit in `r`.* Hence `|c_i| r^i ≤ M`. Letting `r = t ρ` with `t → 1⁻` gives `|c_i| ρ^i ≤ M`.
-/

open OMA.S_mo_379251
open Filter Topology Finset Complex

namespace OMA.P379251

lemma orth {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (a b : ℕ) :
    (1 / (N : ℂ)) * ∑ t : Fin N, ζ ^ ((t : ℕ) * a) * (ζ ^ ((t : ℕ) * b))⁻¹ =
      if (a : ZMod N) = b then 1 else 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero hN.ne'
  set w := ζ ^ a * (ζ ^ b)⁻¹ with hw
  have hterm : ∀ t : ℕ, ζ ^ (t * a) * (ζ ^ (t * b))⁻¹ = w ^ t := by
    intro t
    rw [hw, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a t, mul_comm b t]
  rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ (t * a) * (ζ ^ (t * b))⁻¹) N]
  simp_rw [hterm]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % N) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hiff : ζ ^ a = ζ ^ b ↔ (a : ZMod N) = b := by
    rw [ZMod.natCast_eq_natCast_iff', hmod a, hmod b]
    constructor
    · intro h
      exact hζ.pow_inj (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) h
    · intro h
      rw [h]
  split_ifs with hab
  · have hpow : ζ ^ a = ζ ^ b := hiff.2 hab
    have : w = 1 := by rw [hw, hpow, mul_inv_cancel₀ (pow_ne_zero _ hz)]
    rw [this]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have hw1 : w ≠ 1 := by
      intro h1
      apply hab
      apply hiff.1
      rw [hw] at h1
      exact (mul_inv_eq_one₀ (pow_ne_zero _ hz)).1 h1
    have hwN : w ^ N = 1 := by
      rw [hw, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm b N, pow_mul,
        pow_mul, hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    have hgeom := geom_sum_mul w N
    rw [hwN, sub_self] at hgeom
    have h0 : ∑ i ∈ range N, w ^ i = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw1)
    rw [h0, mul_zero]

/-- The coefficient bound for radii `r < ρ`. -/
lemma bound_r {d : ℕ} (ρ : Fin d → ℝ) (f : (Fin d → ℂ) → ℂ) (c : (Fin d → ℕ) → ℂ) (M : ℝ)
    (hsum : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
      HasSum (fun i : Fin d → ℕ => c i * ∏ k, z k ^ i k) (f z))
    (hM : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) → ‖f z‖ ≤ M)
    (r : Fin d → ℝ) (hr0 : ∀ k, 0 < r k) (hr : ∀ k, r k < ρ k) (i : Fin d → ℕ) :
    ‖c i‖ * ∏ k, r k ^ i k ≤ M := by
  set R : Fin d → ℂ := fun k => (r k : ℂ) with hR
  have hRn : ∀ k, ‖R k‖ = r k := fun k => by
    rw [hR, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le]
  -- the averages
  let ζ : ℕ → ℂ := fun N => Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
  have hζP : ∀ N, 0 < N → IsPrimitiveRoot (ζ N) N := fun N hN =>
    Complex.isPrimitiveRoot_exp N hN.ne'
  have hζN : ∀ N, 0 < N → ‖ζ N‖ = 1 := fun N hN => (hζP N hN).norm'_eq_one hN.ne'
  let avg : ℕ → ℂ := fun N => (1 / (N : ℂ) ^ d) * ∑ θ : Fin d → Fin N,
    (∏ k, (ζ N ^ ((θ k : ℕ) * i k))⁻¹) * f (fun k => R k * ζ N ^ (θ k : ℕ))
  let P : ℕ → (Fin d → ℕ) → ℂ := fun N j =>
    ∏ k, if ((j k : ℕ) : ZMod N) = (i k : ZMod N) then (1 : ℂ) else 0
  have hpt : ∀ N, 0 < N → ∀ θ : Fin d → Fin N, ∀ k, ‖R k * ζ N ^ (θ k : ℕ)‖ < ρ k := by
    intro N hN θ k
    rw [norm_mul, norm_pow, hζN N hN, one_pow, mul_one, hRn]
    exact hr k
  have hHas : ∀ N, 0 < N → HasSum (fun j => c j * (∏ k, R k ^ j k) * P N j) (avg N) := by
    intro N hN
    have hζ := hζP N hN
    have h1 := hasSum_sum (s := (univ : Finset (Fin d → Fin N))) (fun θ _ =>
      (hsum _ (hpt N hN θ)).mul_left ((1 / (N : ℂ) ^ d) * ∏ k, (ζ N ^ ((θ k : ℕ) * i k))⁻¹))
    have e1 : (fun j => ∑ θ : Fin d → Fin N,
        (1 / (N : ℂ) ^ d * ∏ k, (ζ N ^ ((θ k : ℕ) * i k))⁻¹) *
          (c j * ∏ k, (R k * ζ N ^ (θ k : ℕ)) ^ j k)) =
        (fun j => c j * (∏ k, R k ^ j k) * P N j) := by
      funext j
      have hG : ∀ θ : Fin d → Fin N,
          (1 / (N : ℂ) ^ d * ∏ k, (ζ N ^ ((θ k : ℕ) * i k))⁻¹) *
            (c j * ∏ k, (R k * ζ N ^ (θ k : ℕ)) ^ j k) =
          (1 / (N : ℂ) ^ d * (c j * ∏ k, R k ^ j k)) *
            ∏ k, (ζ N ^ ((θ k : ℕ) * j k) * (ζ N ^ ((θ k : ℕ) * i k))⁻¹) := by
        intro θ
        simp only [mul_pow, ← pow_mul, prod_mul_distrib]
        ring
      rw [Finset.sum_congr rfl (fun θ _ => hG θ), ← mul_sum]
      rw [← Fintype.prod_sum (fun k (t : Fin N) =>
        ζ N ^ ((t : ℕ) * j k) * (ζ N ^ ((t : ℕ) * i k))⁻¹)]
      have hP : P N j = ∏ k, ((1 / (N : ℂ)) *
          ∑ t : Fin N, ζ N ^ ((t : ℕ) * j k) * (ζ N ^ ((t : ℕ) * i k))⁻¹) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [orth hN hζ]
      rw [hP, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, one_div_pow]
      ring
    have e2 : ∑ θ : Fin d → Fin N, (1 / (N : ℂ) ^ d * ∏ k, (ζ N ^ ((θ k : ℕ) * i k))⁻¹) *
        f (fun k => R k * ζ N ^ (θ k : ℕ)) = avg N := by
      simp only [avg, mul_sum, mul_assoc]
    rw [e1, e2] at h1
    exact h1
  -- summable bound
  have hRρ : ∀ k, ‖R k‖ < ρ k := fun k => by rw [hRn]; exact hr k
  have hsumR : Summable (fun j => c j * ∏ k, R k ^ j k) := (hsum R hRρ).summable
  have hbound : Summable (fun j => ‖c j * ∏ k, R k ^ j k‖) := summable_norm_iff.mpr hsumR
  have hP1 : ∀ N j, ‖P N j‖ ≤ 1 := by
    intro N j
    rw [norm_prod]
    apply prod_le_one (fun k _ => norm_nonneg _)
    intro k _
    split_ifs <;> simp
  have hlim : ∀ j, Tendsto (fun N => c j * (∏ k, R k ^ j k) * P N j) atTop
      (𝓝 (if j = i then c i * ∏ k, R k ^ i k else 0)) := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
      simp [P]
    · rw [if_neg hji]
      obtain ⟨k₀, hk₀⟩ : ∃ k, j k ≠ i k := by
        by_contra h
        push_neg at h
        exact hji (funext h)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max (j k₀) (i k₀) + 1, fun N hN => ?_⟩)
      have hne : ¬ (((j k₀ : ℕ) : ZMod N) = (i k₀ : ZMod N)) := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hk₀
      have : P N j = 0 := by
        apply prod_eq_zero (mem_univ k₀)
        rw [if_neg hne]
      show 0 = c j * (∏ k, R k ^ j k) * P N j
      rw [this, mul_zero]
  have hT : Tendsto avg atTop (𝓝 (c i * ∏ k, R k ^ i k)) := by
    have := tendsto_tsum_of_dominated_convergence hbound hlim
      (Eventually.of_forall fun N j => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hP1 N j))
    rw [tsum_ite_eq] at this
    refine this.congr' (eventually_atTop.mpr ⟨1, fun N hN => (hHas N hN).tsum_eq⟩)
  have hA : ∀ N, 0 < N → ‖avg N‖ ≤ M := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) ^ d := by positivity
    simp only [avg]
    rw [norm_mul]
    have hs : ‖∑ θ : Fin d → Fin N, (∏ k, (ζ N ^ ((θ k : ℕ) * i k))⁻¹) *
        f (fun k => R k * ζ N ^ (θ k : ℕ))‖ ≤ (N : ℝ) ^ d * M := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ θ : Fin d → Fin N, ‖(∏ k, (ζ N ^ ((θ k : ℕ) * i k))⁻¹) *
            f (fun k => R k * ζ N ^ (θ k : ℕ))‖
          ≤ ∑ _θ : Fin d → Fin N, M := by
            refine sum_le_sum fun θ _ => ?_
            rw [norm_mul, norm_prod]
            have h1 : ∏ k, ‖(ζ N ^ ((θ k : ℕ) * i k))⁻¹‖ = 1 := by
              refine prod_eq_one fun k _ => ?_
              rw [norm_inv, norm_pow, hζN N hN, one_pow, inv_one]
            rw [h1, one_mul]
            exact hM _ (hpt N hN θ)
        _ = (N : ℝ) ^ d * M := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
    calc ‖1 / (N : ℂ) ^ d‖ * ‖∑ θ : Fin d → Fin N, (∏ k, (ζ N ^ ((θ k : ℕ) * i k))⁻¹) *
          f (fun k => R k * ζ N ^ (θ k : ℕ))‖
        ≤ ‖1 / (N : ℂ) ^ d‖ * ((N : ℝ) ^ d * M) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = M := by
          rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
          field_simp
  have hle := le_of_tendsto hT.norm (eventually_atTop.mpr ⟨1, fun N hN => hA N hN⟩)
  rw [norm_mul, norm_prod] at hle
  simpa only [norm_pow, hRn] using hle

end OMA.P379251

open OMA.P379251 in
theorem OMA.solution : type_of% @OMA.S_mo_379251.main := by
  intro d ρ f c M hρ _ hsum hM i
  set P := ∏ k, ρ k ^ i k with hPdef
  have hP : 0 < P := prod_pos fun k _ => pow_pos (hρ k) _
  -- `|c_i| (t ρ)^i ≤ M` for `t ∈ (0, 1)`
  have ht : ∀ t : ℝ, 0 < t → t < 1 → ‖c i‖ * ∏ k, (t * ρ k) ^ i k ≤ M := fun t ht0 ht1 =>
    bound_r ρ f c M hsum hM (fun k => t * ρ k) (fun k => mul_pos ht0 (hρ k))
      (fun k => by nlinarith [hρ k]) i
  have hcont : Tendsto (fun t : ℝ => ‖c i‖ * ∏ k, (t * ρ k) ^ i k) (𝓝[<] 1)
      (𝓝 (‖c i‖ * ∏ k, (1 * ρ k) ^ i k)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply Continuous.tendsto
    fun_prop
  have hlim : ‖c i‖ * ∏ k, (1 * ρ k) ^ i k ≤ M := by
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht'
    exact ht t ht'.1 ht'.2
  simp only [one_mul] at hlim
  rw [← hPdef] at hlim
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (norm_nonneg _) hP.le) hlim
  have h1 : ‖c i‖ ≤ P⁻¹ * M := by
    rw [le_inv_mul_iff₀ hP]
    linarith [mul_comm (‖c i‖) P]
  have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ d := one_le_pow₀ (by linarith [Real.pi_gt_three])
  calc ‖c i‖ ≤ P⁻¹ * M := h1
    _ = 1 * P⁻¹ * M := by ring
    _ ≤ (2 * Real.pi) ^ d * P⁻¹ * M := by
        apply mul_le_mul_of_nonneg_right _ hM0
        exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hP.le)
