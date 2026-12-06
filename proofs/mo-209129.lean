import OMAStatements.S_mo_209129
import Mathlib

/-!
# Proof for MathOverflow 209129: Algebraic integers with conjugates of fixed norm

Proves all three conjuncts of `OMA.S_mo_209129.main`:
1. Exactness of the Viète-bounded finite enumeration `Q n d = enumerate n d` for `n, d > 0`:
   using `Polynomial.coeff_eq_esymm_roots_of_card` for the `⊆` direction, and Schur's prime
   method together with Hensel's lemma in `ℤ_[p]` and `p`-adic valuation on `ℚ_[p]` to embed
   `ℚ⟮z⟯` into `ℚ_[p]` and extend it inside `ℂ` by an irreducible binomial `X ^ m - p` of degree
   `m = d / k` for the `⊇` direction.
2. Kronecker's theorem on `Q 1 d`: every `z ∈ Q 1 d` has all powers `z ^ r ∈ Q 1 d = enumerate 1 d`,
   so finiteness forces `z` to be a root of unity of order `m` with `m.totient ∣ d`.
3. Quadratic characterization of `Q n 2`: degree-2 algebraic integers with all conjugates of norm
   `n` are precisely roots of `z ^ 2 - t * z + n ^ 2 = 0` with `t : ℤ`, `|t| ≤ 2 * n`.
-/

namespace OMA.P_mo_209129

open Polynomial OMA.S_mo_209129

private lemma norm_esymm_le (s : Multiset ℂ) (R : ℝ) (hR : ∀ w ∈ s, ‖w‖ = R)
    (j : ℕ) : ‖s.esymm j‖ ≤ (s.card.choose j : ℝ) * R ^ j := by
  unfold Multiset.esymm
  have h1 : ‖((s.powersetCard j).map Multiset.prod).sum‖ ≤
      ((s.powersetCard j).map (fun t => ‖t.prod‖)).sum := by
    induction (s.powersetCard j) using Multiset.induction_on with
    | empty => simp
    | @cons a m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
  have h2 : ∀ t ∈ s.powersetCard j, ‖t.prod‖ = R ^ j := by
    intro t ht
    rw [Multiset.mem_powersetCard] at ht
    have hnorm : ‖t.prod‖ = (t.map (fun w => ‖w‖)).prod := by
      clear ht
      induction t using Multiset.induction_on with
      | empty => simp
      | @cons a m ih =>
        simp only [Multiset.prod_cons, Multiset.map_cons, norm_mul, ih]
    rw [hnorm]
    have hmap : t.map (fun w => ‖w‖) = Multiset.replicate t.card R := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun r hr => ?_⟩
      rcases Multiset.mem_map.mp hr with ⟨w, hw, rfl⟩
      exact hR w (Multiset.mem_of_le ht.1 hw)
    rw [hmap, Multiset.prod_replicate, ht.2]
  have hmap : (s.powersetCard j).map (fun t => ‖t.prod‖) =
      Multiset.replicate (s.powersetCard j).card (R ^ j) := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun x hx => ?_⟩
    rcases Multiset.mem_map.mp hx with ⟨t, ht, rfl⟩
    exact h2 t ht
  rw [hmap, Multiset.sum_replicate, nsmul_eq_mul, Multiset.card_powersetCard] at h1
  exact h1

private lemma schur_prime_of_monic_irred (f : ℤ[X]) (hf_monic : f.Monic)
    (hf_irr : Irreducible (f.map (algebraMap ℤ ℚ))) (hk : 2 ≤ f.natDegree) :
    ∃ (p : ℕ) (a₀ : ℤ), p.Prime ∧ (p : ℤ) ∣ f.eval a₀ ∧ ¬ (p : ℤ) ∣ (derivative f).eval a₀ := by
  have hc0 : f.eval 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ f.map (algebraMap ℤ ℚ) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, h0,
        map_zero]
    rcases hX with ⟨q, hq⟩
    rcases hf_irr.isUnit_or_isUnit hq with hu | hqu
    · exact Polynomial.not_isUnit_X hu
    · have hq0 : q ≠ 0 := hqu.ne_zero
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_mul Polynomial.X_ne_zero hq0,
        Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hqu] at hdeg
      omega
  have hsep : (f.map (algebraMap ℤ ℚ)).Separable := hf_irr.separable
  obtain ⟨u₀, v₀, huv⟩ := hsep
  let D₁ : ℕ := ∏ i ∈ u₀.support, (u₀.coeff i).den
  let D₂ : ℕ := ∏ i ∈ v₀.support, (v₀.coeff i).den
  let C₀ : ℕ := D₁ * D₂
  have hD₁_pos : 0 < D₁ := Finset.prod_pos fun i _ => (u₀.coeff i).pos
  have hD₂_pos : 0 < D₂ := Finset.prod_pos fun i _ => (v₀.coeff i).pos
  have hC₀_pos : 0 < C₀ := Nat.mul_pos hD₁_pos hD₂_pos
  let U : ℤ[X] := ∑ i ∈ u₀.support,
    Polynomial.monomial i ((u₀.coeff i).num * ((C₀ / (u₀.coeff i).den : ℕ) : ℤ))
  let V : ℤ[X] := ∑ i ∈ v₀.support,
    Polynomial.monomial i ((v₀.coeff i).num * ((C₀ / (v₀.coeff i).den : ℕ) : ℤ))
  have hU_map : U.map (algebraMap ℤ ℚ) = Polynomial.C (C₀ : ℚ) * u₀ := by
    ext i
    simp only [U, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul]
    by_cases hi : i ∈ u₀.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hdvd : (u₀.coeff i).den ∣ C₀ :=
          dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) D₂
        have hmul : ((C₀ / (u₀.coeff i).den : ℕ) : ℚ) * ((u₀.coeff i).den : ℚ) = (C₀ : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat : ((u₀.coeff i).num : ℚ) = u₀.coeff i * ((u₀.coeff i).den : ℚ) := by
          have := Rat.mul_den_eq_num (u₀.coeff i)
          exact_mod_cast this.symm
        calc
          ((u₀.coeff i).num : ℚ) * ((C₀ / (u₀.coeff i).den : ℕ) : ℚ)
            = u₀.coeff i * (((C₀ / (u₀.coeff i).den : ℕ) : ℚ) * ((u₀.coeff i).den : ℚ)) := by
                rw [hrat]; ring
          _ = (C₀ : ℚ) * u₀.coeff i := by rw [hmul]; ring
      · intro j _ hji
        simp [hji]
      · intro hni
        exact False.elim (hni hi)
    · rw [Finset.sum_eq_zero]
      · have h0 : u₀.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
  have hV_map : V.map (algebraMap ℤ ℚ) = Polynomial.C (C₀ : ℚ) * v₀ := by
    ext i
    simp only [V, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul]
    by_cases hi : i ∈ v₀.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hdvd : (v₀.coeff i).den ∣ C₀ :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) D₁
        have hmul : ((C₀ / (v₀.coeff i).den : ℕ) : ℚ) * ((v₀.coeff i).den : ℚ) = (C₀ : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat : ((v₀.coeff i).num : ℚ) = v₀.coeff i * ((v₀.coeff i).den : ℚ) := by
          have := Rat.mul_den_eq_num (v₀.coeff i)
          exact_mod_cast this.symm
        calc
          ((v₀.coeff i).num : ℚ) * ((C₀ / (v₀.coeff i).den : ℕ) : ℚ)
            = v₀.coeff i * (((C₀ / (v₀.coeff i).den : ℕ) : ℚ) * ((v₀.coeff i).den : ℚ)) := by
                rw [hrat]; ring
          _ = (C₀ : ℚ) * v₀.coeff i := by rw [hmul]; ring
      · intro j _ hji
        simp [hji]
      · intro hni
        exact False.elim (hni hi)
    · rw [Finset.sum_eq_zero]
      · have h0 : v₀.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
  have hbez : U * f + V * derivative f = Polynomial.C (C₀ : ℤ) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU_map, hV_map,
      ← Polynomial.derivative_map, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_natCast]
    calc
      Polynomial.C (C₀ : ℚ) * u₀ * f.map (algebraMap ℤ ℚ) +
          Polynomial.C (C₀ : ℚ) * v₀ * derivative (f.map (algebraMap ℤ ℚ))
        = Polynomial.C (C₀ : ℚ) * (u₀ * f.map (algebraMap ℤ ℚ) +
            v₀ * derivative (f.map (algebraMap ℤ ℚ))) := by ring
      _ = Polynomial.C (C₀ : ℚ) := by rw [huv, mul_one]
  -- Pick t large so |f.eval (C₀ * c₀ * t)| > |c₀|
  let c₀ : ℤ := f.eval 0
  have hc₀ : c₀ ≠ 0 := hc0
  let k : ℕ := f.natDegree
  let S : ℤ := ∑ i ∈ Finset.range k, |f.coeff i|
  let t : ℤ := |c₀| + S + 2
  let a₀ : ℤ := (C₀ : ℤ) * c₀ * t
  have ha₀_abs : |c₀| + S + 2 ≤ |a₀| := by
    have hC_ge : (1 : ℤ) ≤ |((C₀ : ℤ))| := by
      rw [abs_of_pos (by exact_mod_cast hC₀_pos)]
      exact_mod_cast hC₀_pos
    have hc_ge : (1 : ℤ) ≤ |c₀| := Int.one_le_abs hc₀
    have ht_pos : 0 ≤ t := by positivity
    calc
      |c₀| + S + 2 = 1 * 1 * t := by ring
      _ ≤ |(C₀ : ℤ)| * |c₀| * |t| := by
          rw [abs_of_nonneg ht_pos]
          gcongr
      _ = |a₀| := by simp [a₀, abs_mul, mul_assoc]
  have hf_decomp : f.eval a₀ = a₀ ^ k + ∑ i ∈ Finset.range k, f.coeff i * a₀ ^ i := by
    have heq : f = Polynomial.X ^ k + ∑ i ∈ Finset.range k, Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
      ext m
      by_cases hm : m < k
      · simp [hm, Finset.mem_range, ne_of_lt hm, Polynomial.coeff_X_pow]
      · by_cases hmk : m = k
        · subst hmk
          simp [k, hf_monic.leadingCoeff]
        · have hgt : k < m := lt_of_le_of_ne (le_of_not_gt hm) (Ne.symm hmk)
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X_pow, ne_of_gt hgt,
            Finset.mem_range, not_lt.mpr (le_of_lt hgt)]
    conv_lhs => rw [heq]
    simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_X]
  have hsum_bd : |∑ i ∈ Finset.range k, f.coeff i * a₀ ^ i| ≤ S * |a₀| ^ (k - 1) := by
    calc
      |∑ i ∈ Finset.range k, f.coeff i * a₀ ^ i|
        ≤ ∑ i ∈ Finset.range k, |f.coeff i * a₀ ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range k, |f.coeff i| * |a₀| ^ (k - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          have hik : i ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          have ha1 : 1 ≤ |a₀| := by linarith [abs_nonneg c₀, show 0 ≤ S from Finset.sum_nonneg fun _ _ => abs_nonneg _]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hik) (abs_nonneg _)
      _ = S * |a₀| ^ (k - 1) := by rw [← Finset.sum_mul]
  have hf_big : |c₀| < |f.eval a₀| := by
    have hk_sub : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    have hpow_ge : 1 ≤ |a₀| ^ (k - 1) := by
      have ha1 : 1 ≤ |a₀| := by linarith [abs_nonneg c₀, show 0 ≤ S from Finset.sum_nonneg fun _ _ => abs_nonneg _]
      exact one_le_pow₀ ha1
    have hmain : |a₀| ^ k - S * |a₀| ^ (k - 1) ≤ |f.eval a₀| := by
      rw [hf_decomp]
      have htri := abs_sub_abs_le_abs_add (a₀ ^ k) (∑ i ∈ Finset.range k, f.coeff i * a₀ ^ i)
      rw [abs_pow] at htri
      linarith
    have hpow_split : |a₀| ^ k = |a₀| * |a₀| ^ (k - 1) := by
      conv_lhs => rw [hk_sub, pow_succ']
    rw [hpow_split] at hmain
    have h1 : (|c₀| + 2) * |a₀| ^ (k - 1) ≤ (|a₀| - S) * |a₀| ^ (k - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg _) _)
    have h2 : |c₀| + 2 ≤ (|c₀| + 2) * |a₀| ^ (k - 1) :=
      le_mul_of_one_le_right (by linarith [abs_nonneg c₀]) hpow_ge
    linarith
  have hdvd_sub : a₀ ∣ f.eval a₀ - c₀ := by
    simpa [c₀] using Polynomial.sub_dvd_eval_sub a₀ 0 f
  have hdvd_C : (C₀ : ℤ) * c₀ ∣ f.eval a₀ - c₀ :=
    dvd_trans (dvd_mul_right _ t) hdvd_sub
  rcases hdvd_C with ⟨s, hs⟩
  have hfeq : f.eval a₀ = c₀ * (1 + (C₀ : ℤ) * s) := by linarith
  have hs_abs : 1 < (1 + (C₀ : ℤ) * s).natAbs := by
    rw [hfeq, abs_mul] at hf_big
    have hc_pos : 0 < |c₀| := abs_pos.mpr hc₀
    have hlt : 1 < |1 + (C₀ : ℤ) * s| := by nlinarith
    zify
    exact hlt
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hs_abs.ne'
  refine ⟨p, a₀, hp, ?_, ?_⟩
  · have hpz : (p : ℤ) ∣ 1 + (C₀ : ℤ) * s := Int.natCast_dvd.mpr hpdvd
    rw [hfeq]
    exact dvd_mul_of_dvd_right hpz c₀
  · intro hpdvd_deriv
    have hpz : (p : ℤ) ∣ 1 + (C₀ : ℤ) * s := Int.natCast_dvd.mpr hpdvd
    have hp_not_C : ¬ (p : ℤ) ∣ (C₀ : ℤ) := by
      intro hdivC
      have hp1 : (p : ℤ) ∣ 1 := by
        have hsum : (p : ℤ) ∣ (1 + (C₀ : ℤ) * s) - (C₀ : ℤ) * s :=
          dvd_sub hpz (dvd_mul_of_dvd_left hdivC s)
        simpa using hsum
      have hp_le : p ≤ 1 := by exact_mod_cast Int.le_of_dvd (by norm_num) hp1
      exact absurd hp_le (not_le_of_gt hp.one_lt)
    have heval := congrArg (Polynomial.eval a₀) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at heval
    have hp_f : (p : ℤ) ∣ f.eval a₀ := by
      rw [hfeq]
      exact dvd_mul_of_dvd_right hpz c₀
    have hp_C : (p : ℤ) ∣ (C₀ : ℤ) := by
      rw [← heval]
      exact dvd_add (dvd_mul_of_dvd_right hp_f _) (dvd_mul_of_dvd_right hpdvd_deriv _)
    exact hp_not_C hp_C

private lemma natDegree_pos_of_not_isUnit {F : Type*} [Field F] {a : F[X]}
    (ha0 : a ≠ 0) (hu : ¬ IsUnit a) : 0 < a.natDegree := by
  by_contra h0
  have h0' : a.natDegree = 0 := by omega
  exact hu (Polynomial.isUnit_iff_degree_eq_zero.mpr
    (by rw [Polynomial.degree_eq_natDegree ha0, h0']; rfl))

private lemma binomial_irred_over_padic_subfield (F : Type*) [Field F] [Algebra F ℂ]
    (p : ℕ) [hp : Fact p.Prime] (φ : F →+* ℚ_[p]) (m : ℕ) (hm : 1 < m) :
    Irreducible (Polynomial.X ^ m - Polynomial.C (p : F)) := by
  let g : Polynomial F := Polynomial.X ^ m - Polynomial.C (p : F)
  have hm0 : 0 < m := by omega
  have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C (p : F) (by omega)
  have hg_deg : g.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hg_deg] at hdeg
    omega
  · intro a b hab
    by_contra hneither
    push Not at hneither
    have ha0 : a ≠ 0 := fun h => by
      rw [h, zero_mul] at hab
      exact hg_monic.ne_zero hab
    have hb0 : b ≠ 0 := fun h => by
      rw [h, mul_zero] at hab
      exact hg_monic.ne_zero hab
    have ha_pos : 0 < a.natDegree := natDegree_pos_of_not_isUnit ha0 hneither.1
    have hb_pos : 0 < b.natDegree := natDegree_pos_of_not_isUnit hb0 hneither.2
    have hdeg_sum : a.natDegree + b.natDegree = m := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hg_deg]
    have ha_lt : a.natDegree < m := by omega
    let a₁ : Polynomial F := Polynomial.C a.leadingCoeff⁻¹ * a
    have ha_lc0 : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
    have ha₁_monic : a₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ ha_lc0]
    have ha₁_deg : a₁.natDegree = a.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero ha_lc0)
    have ha₁_dvd : a₁ ∣ g := by
      change a₁ ∣ Polynomial.X ^ m - Polynomial.C (p : F)
      rw [hab]
      refine ⟨Polynomial.C a.leadingCoeff * b, ?_⟩
      simp only [a₁]
      rw [show Polynomial.C a.leadingCoeff⁻¹ * a * (Polynomial.C a.leadingCoeff * b) =
        (Polynomial.C a.leadingCoeff⁻¹ * Polynomial.C a.leadingCoeff) * (a * b) by ring,
        ← Polynomial.C_mul, inv_mul_cancel₀ ha_lc0, Polynomial.C_1, one_mul]
    let aC : Polynomial ℂ := a₁.map (algebraMap F ℂ)
    let gC : Polynomial ℂ := g.map (algebraMap F ℂ)
    have haC_monic : aC.Monic := ha₁_monic.map _
    have haC_dvd : aC ∣ gC := Polynomial.map_dvd _ ha₁_dvd
    have haC_splits : aC.Splits := IsAlgClosed.splits aC
    have haC_card : aC.roots.card = a.natDegree := by
      rw [← haC_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, ha₁_deg]
    have haC_coeff0 : aC.coeff 0 = (-1 : ℂ) ^ a.natDegree * aC.roots.prod := by
      have hvi := Polynomial.coeff_eq_esymm_roots_of_card haC_splits.natDegree_eq_card_roots.symm
        (k := 0) (by omega)
      have hes : aC.roots.esymm aC.roots.card = aC.roots.prod := by
        simp [Multiset.esymm, Multiset.powersetCard_self]
      rw [haC_monic.leadingCoeff, one_mul, Polynomial.natDegree_map, ha₁_deg, Nat.sub_zero,
        ← haC_card, hes] at hvi
      rw [haC_card] at hvi
      exact hvi
    have hroots_pow : ∀ ω ∈ aC.roots, ω ^ m = (p : ℂ) := by
      intro ω hω
      have hrt : aC.IsRoot ω := Polynomial.isRoot_of_mem_roots hω
      rcases haC_dvd with ⟨qC, hqC⟩
      have hgrt : gC.eval ω = 0 := by
        rw [hqC, Polynomial.eval_mul, hrt, zero_mul]
      have hgeval : gC.eval ω = ω ^ m - (p : ℂ) := by
        simp [gC, g]
      rw [hgeval, sub_eq_zero] at hgrt
      exact hgrt
    have hprod_pow : aC.roots.prod ^ m = (p : ℂ) ^ a.natDegree := by
      have hm1 : (aC.roots.map fun ω : ℂ => ω ^ m) =
          Multiset.replicate aC.roots.card (p : ℂ) := by
        rw [Multiset.eq_replicate]
        refine ⟨by simp, fun x hx => ?_⟩
        rcases Multiset.mem_map.mp hx with ⟨ω, hω, rfl⟩
        exact hroots_pow ω hω
      have hprod_map : (aC.roots.map fun ω : ℂ => ω ^ m).prod = aC.roots.prod ^ m := by
        induction aC.roots using Multiset.induction_on with
        | empty => simp
        | cons ω s ih => simp [mul_pow, ih]
      rw [← hprod_map, hm1, Multiset.prod_replicate, haC_card]
    have hpowC : (algebraMap F ℂ) (a₁.coeff 0) ^ (2 * m) =
        (algebraMap F ℂ) ((p : F) ^ (2 * a.natDegree)) := by
      have h0 : (algebraMap F ℂ) (a₁.coeff 0) = aC.coeff 0 := by
        simp [aC]
      have hneg : ((-1 : ℂ) ^ a.natDegree) ^ (2 * m) = 1 := by
        rw [← pow_mul, show a.natDegree * (2 * m) = 2 * (a.natDegree * m) by ring, pow_mul]
        norm_num
      rw [h0, haC_coeff0, mul_pow, hneg, one_mul, show 2 * m = m * 2 by ring, pow_mul,
        hprod_pow, ← pow_mul, show a.natDegree * 2 = 2 * a.natDegree by ring]
      simp [map_pow, map_natCast]
    have hpowF : a₁.coeff 0 ^ (2 * m) = (p : F) ^ (2 * a.natDegree) := by
      apply (algebraMap F ℂ).injective
      rw [map_pow]
      exact hpowC
    have hpowP : (φ (a₁.coeff 0)) ^ (2 * m) = (p : ℚ_[p]) ^ (2 * a.natDegree) := by
      have h := congrArg φ hpowF
      simpa [map_pow, map_natCast] using h
    have hp_padic_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hφ_ne : φ (a₁.coeff 0) ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by omega : 2 * m ≠ 0)] at hpowP
      exact pow_ne_zero (2 * a.natDegree) hp_padic_ne hpowP.symm
    have hval := congrArg Padic.valuation hpowP
    rw [Padic.valuation_pow, Padic.valuation_pow, Padic.valuation_p, mul_one] at hval
    push_cast at hval
    have hm_div : (m : ℤ) * (φ (a₁.coeff 0)).valuation = (a.natDegree : ℤ) := by linarith
    set v : ℤ := (φ (a₁.coeff 0)).valuation
    rcases le_or_gt v 0 with hv0 | hv1
    · have : (m : ℤ) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hv0
      omega
    · have : (m : ℤ) * 1 ≤ (m : ℤ) * v := mul_le_mul_of_nonneg_left hv1 (Int.natCast_nonneg m)
      omega

private lemma adjoin_powerBasis_minpoly_eq (z : ℂ) (hz : IsIntegral ℚ z) :
    minpoly ℚ (IntermediateField.adjoin.powerBasis hz).gen = minpoly ℚ z := by
  have hpb_val : ((IntermediateField.adjoin.powerBasis hz).gen : ℂ) = z := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hzero : Polynomial.aeval (IntermediateField.adjoin.powerBasis hz).gen (minpoly ℚ z) = 0 := by
    let F := IntermediateField.adjoin ℚ {z}
    apply Subtype.ext
    change F.val (Polynomial.aeval (IntermediateField.adjoin.powerBasis hz).gen (minpoly ℚ z)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval ((IntermediateField.adjoin.powerBasis hz).gen : ℂ) (minpoly ℚ z) = 0
    rw [hpb_val]
    exact minpoly.aeval ℚ z
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hz) hzero (minpoly.monic hz)).symm

private lemma exists_intermediateField_finrank_eq (z : ℂ) (hz : IsIntegral ℤ z) {d : ℕ}
    (hd : 0 < d) (hdvd : (minpoly ℚ z).natDegree ∣ d) :
    ∃ K : IntermediateField ℚ ℂ, z ∈ K ∧ Module.finrank ℚ K = d := by
  let k : ℕ := (minpoly ℚ z).natDegree
  have hzQ : IsIntegral ℚ z := hz.tower_top
  have hk_pos : 0 < k := minpoly.natDegree_pos hzQ
  let m : ℕ := d / k
  have hkm : k * m = d := Nat.mul_div_cancel' hdvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hd hdvd) hk_pos
  rcases Nat.eq_or_lt_of_le hm_pos with hm1 | hm_gt
  · refine ⟨IntermediateField.adjoin ℚ {z}, IntermediateField.mem_adjoin_simple_self ℚ z, ?_⟩
    rw [IntermediateField.adjoin.finrank hzQ]
    change k = d
    rw [show m = 1 by omega, mul_one] at hkm
    exact hkm
  · have hm1' : 1 < m := hm_gt
    let F := IntermediateField.adjoin ℚ {z}
    have hex_embed : ∃ (p : ℕ) (_ : Fact p.Prime), Nonempty (↥F →+* ℚ_[p]) := by
      by_cases hk1 : k = 1
      · have hF_bot : F = ⊥ := IntermediateField.finrank_eq_one_iff.mp
          (by rw [IntermediateField.adjoin.finrank hzQ]; exact hk1)
        have hbot_le : F ≤ (⊥ : IntermediateField ℚ ℂ) := le_of_eq hF_bot
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        refine ⟨2, inferInstance, ⟨?_⟩⟩
        exact (algebraMap ℚ ℚ_[2]).comp
          ((IntermediateField.botEquiv ℚ ℂ).toRingHom.comp
            (IntermediateField.inclusion hbot_le).toRingHom)
      · have hk2 : 2 ≤ k := by omega
        let f : ℤ[X] := minpoly ℤ z
        have hf_map : f.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
          (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz).symm
        have hf_monic : f.Monic := minpoly.monic hz
        have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) := by
          rw [hf_map]
          exact minpoly.irreducible hzQ
        have hf_deg : 2 ≤ f.natDegree := by
          rwa [← Polynomial.natDegree_map_eq_of_injective
            (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective) f, hf_map]
        obtain ⟨p, a₀, hp, hpf, hpd⟩ := schur_prime_of_monic_irred f hf_monic hf_irr hf_deg
        have : Fact p.Prime := ⟨hp⟩
        have hnorm_lt : ‖(Polynomial.aeval (a₀ : ℤ_[p])) f‖ <
            ‖(Polynomial.aeval (a₀ : ℤ_[p])) (Polynomial.derivative f)‖ ^ 2 := by
          have hfa : (Polynomial.aeval (a₀ : ℤ_[p])) f = ((f.eval a₀ : ℤ) : ℤ_[p]) := by
            simp [Polynomial.aeval_def, Polynomial.eval_eq_sum_range]
          have hda : (Polynomial.aeval (a₀ : ℤ_[p])) (Polynomial.derivative f) =
              (((Polynomial.derivative f).eval a₀ : ℤ) : ℤ_[p]) := by
            simp [Polynomial.aeval_def, Polynomial.eval_eq_sum_range]
          rw [hfa, hda]
          have h1 : ‖((f.eval a₀ : ℤ) : ℤ_[p])‖ < 1 := PadicInt.norm_intCast_lt_one_iff.mpr hpf
          have hcop : IsCoprime ((Polynomial.derivative f).eval a₀) (p : ℤ) := by
            have hnat : Nat.Coprime ((Polynomial.derivative f).eval a₀).natAbs p :=
              (hp.coprime_iff_not_dvd.mpr fun h => hpd (Int.natCast_dvd.mpr h)).symm
            have hgcd : Int.gcd ((Polynomial.derivative f).eval a₀) (p : ℤ) = 1 := by
              change Nat.gcd ((Polynomial.derivative f).eval a₀).natAbs p = 1
              exact hnat
            refine ⟨Int.gcdA ((Polynomial.derivative f).eval a₀) (p : ℤ),
              Int.gcdB ((Polynomial.derivative f).eval a₀) (p : ℤ), ?_⟩
            have hbez := Int.gcd_eq_gcd_ab ((Polynomial.derivative f).eval a₀) (p : ℤ)
            simpa [hgcd, mul_comm] using hbez.symm
          have h2 : ‖(((Polynomial.derivative f).eval a₀ : ℤ) : ℤ_[p])‖ = 1 :=
            PadicInt.norm_intCast_eq_one_iff.mpr hcop
          rw [h2, one_pow]
          exact h1
        obtain ⟨α, hα, _⟩ := hensels_lemma hnorm_lt
        have hα_rat : Polynomial.aeval (α : ℚ_[p]) (minpoly ℚ z) = 0 := by
          rw [← hf_map, Polynomial.aeval_map_algebraMap]
          have hq : (Polynomial.aeval (α : ℚ_[p])) f = ((Polynomial.aeval α f : ℤ_[p]) : ℚ_[p]) := by
            simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          rw [hq, hα]
          simp
        let pb := IntermediateField.adjoin.powerBasis hzQ
        have hpb_min : minpoly ℚ pb.gen = minpoly ℚ z := adjoin_powerBasis_minpoly_eq z hzQ
        have hpb_root : Polynomial.aeval (α : ℚ_[p]) (minpoly ℚ pb.gen) = 0 := by
          rw [hpb_min]
          exact hα_rat
        exact ⟨p, inferInstance, ⟨(pb.lift (α : ℚ_[p]) hpb_root).toRingHom⟩⟩
    obtain ⟨p, hp_fact, ⟨φ⟩⟩ := hex_embed
    have := hp_fact
    have hirr := binomial_irred_over_padic_subfield ↥F p φ m hm1'
    let w : ℂ := ((p : ℝ) ^ (1 / (m : ℝ)) : ℝ)
    have hw_pow : w ^ m = (p : ℂ) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hreal : ((p : ℝ) ^ (1 / (m : ℝ))) ^ m = (p : ℝ) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / (m : ℝ))) m, ← Real.rpow_mul hp0,
          one_div_mul_cancel (by exact_mod_cast hm_pos.ne'), Real.rpow_one]
      have hcast : w ^ m = (((p : ℝ) ^ (1 / (m : ℝ))) ^ m : ℝ) := by
        dsimp only [w]
        norm_cast
      rw [hcast, hreal]
      norm_cast
    let g : Polynomial ↥F := Polynomial.X ^ m - Polynomial.C (p : ↥F)
    have hw_root : Polynomial.aeval w g = 0 := by
      simp [g, hw_pow]
    have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C (p : ↥F) (by omega)
    have hmin_w : minpoly ↥F w = g := (minpoly.eq_of_irreducible_of_monic hirr hw_root hg_monic).symm
    have hw_int : IsIntegral ↥F w := ⟨g, hg_monic, hw_root⟩
    let K' : IntermediateField ↥F ℂ := IntermediateField.adjoin ↥F {w}
    let K : IntermediateField ℚ ℂ := K'.restrictScalars ℚ
    refine ⟨K, ?_, ?_⟩
    · have hzF : z ∈ F := IntermediateField.mem_adjoin_simple_self ℚ z
      change z ∈ K'
      exact IntermediateField.algebraMap_mem K' ⟨z, hzF⟩
    · have hfin_F : Module.finrank ℚ ↥F = k := IntermediateField.adjoin.finrank hzQ
      have hfin_K' : Module.finrank ↥F ↥K' = m := by
        rw [IntermediateField.adjoin.finrank hw_int, hmin_w, Polynomial.natDegree_X_pow_sub_C]
      have hfin_tot : Module.finrank ℚ ↥K = Module.finrank ℚ ↥F * Module.finrank ↥F ↥K' := by
        change Module.finrank ℚ ↥K' = _
        have : FiniteDimensional ℚ ↥F := IntermediateField.adjoin.finiteDimensional hzQ
        exact (Module.finrank_mul_finrank ℚ ↥F ↥K').symm
      rw [hfin_tot, hfin_F, hfin_K', hkm]

private lemma aroots_map_int_rat_complex (p : ℤ[X]) :
    (p.map (algebraMap ℤ ℚ)).aroots ℂ = p.aroots ℂ := by
  rw [Polynomial.aroots_def, Polynomial.aroots_def, Polynomial.map_map]
  rfl

private lemma minpoly_natDegree_dvd_of_mem {K : IntermediateField ℚ ℂ} {z : ℂ} (hzK : z ∈ K)
    (hzQ : IsIntegral ℚ z) : (minpoly ℚ z).natDegree ∣ Module.finrank ℚ ↥K := by
  have hzero : Polynomial.aeval (⟨z, hzK⟩ : ↥K) (minpoly ℚ z) = 0 := by
    have h0 : K.val (Polynomial.aeval (⟨z, hzK⟩ : ↥K) (minpoly ℚ z)) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact minpoly.aeval ℚ z
    exact K.val.injective (by simpa using h0)
  have hmin : minpoly ℚ (⟨z, hzK⟩ : ↥K) = minpoly ℚ z :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hzQ) hzero (minpoly.monic hzQ)).symm
  rw [← hmin]
  exact minpoly.degree_dvd ⟨minpoly ℚ z, minpoly.monic hzQ, hzero⟩

private lemma conj1 (n d : ℕ) (_hn : 0 < n) (hd : 0 < d) :
    Q n d = (enumerate n d : Set ℂ) := by
  classical
  ext z
  simp only [Q, Set.mem_ofPred_eq, Finset.mem_coe, enumerate, Finset.mem_biUnion,
    Nat.mem_divisors, Finset.mem_filter, Finset.mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨hz_int, ⟨K, hzK, hK_dim⟩, hw_norm⟩
    have hzQ : IsIntegral ℚ z := hz_int.tower_top
    let p : ℤ[X] := minpoly ℤ z
    let k : ℕ := p.natDegree
    have hp_map : p.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int).symm
    have hp_monic : p.Monic := minpoly.monic hz_int
    have hp_irr : Irreducible (p.map (algebraMap ℤ ℚ)) := by
      rw [hp_map]
      exact minpoly.irreducible hzQ
    have hk_eq : k = (minpoly ℚ z).natDegree := by
      rw [← hp_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have hk_dvd : k ∣ d := by
      rw [hk_eq, ← hK_dim]
      exact minpoly_natDegree_dvd_of_mem hzK hzQ
    refine ⟨k, ⟨hk_dvd, hd.ne'⟩, p, ⟨⟨?_, hp_monic, rfl, hp_irr, ?_⟩, ?_⟩⟩
    · let v : Fin (k + 1) → ℤ := fun i => p.coeff i.val
      refine ⟨v, ?_, ?_⟩
      · simp only [coefficientBox, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]
        intro i
        let b : ℕ := n ^ (k - i.val) * k.choose i.val
        let pC : ℂ[X] := p.map (algebraMap ℤ ℂ)
        have hpC_eq : pC = (minpoly ℚ z).map (algebraMap ℚ ℂ) := by
          rw [← hp_map, Polynomial.map_map]
          rfl
        have hpC_splits : pC.Splits := IsAlgClosed.splits pC
        have hpC_deg : pC.natDegree = k :=
          Polynomial.natDegree_map_eq_of_injective (fun a b h => by exact_mod_cast h) p
        have hpC_card : pC.roots.card = k := by
          rw [← hpC_splits.natDegree_eq_card_roots, hpC_deg]
        have hcoeff_eq : pC.coeff i.val = (-1 : ℂ) ^ (k - i.val) * pC.roots.esymm (k - i.val) := by
          have hvi := Polynomial.coeff_eq_esymm_roots_of_card (p := pC)
            hpC_splits.natDegree_eq_card_roots.symm (k := i.val)
            (by rw [hpC_deg]; exact Nat.lt_succ_iff.mp i.isLt)
          have hpC_monic : pC.Monic := hp_monic.map (algebraMap ℤ ℂ)
          rw [hpC_monic.leadingCoeff, one_mul, hpC_deg] at hvi
          exact hvi
        have hroots_norm : ∀ w ∈ pC.roots, ‖w‖ = (n : ℝ) := by
          intro w hw
          have hw' : w ∈ (minpoly ℚ z).aroots ℂ := by
            simpa [Polynomial.aroots_def, hpC_eq] using hw
          exact hw_norm w hw'
        have hnorm_esymm := norm_esymm_le pC.roots (n : ℝ) hroots_norm (k - i.val)
        have hnorm_coeff : ‖(p.coeff i.val : ℂ)‖ ≤ (b : ℝ) := by
          have hc_eq : (p.coeff i.val : ℂ) = pC.coeff i.val := by simp [pC]
          rw [hc_eq, hcoeff_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          calc
            ‖pC.roots.esymm (k - i.val)‖
              ≤ (pC.roots.card.choose (k - i.val) : ℝ) * (n : ℝ) ^ (k - i.val) := hnorm_esymm
            _ = (b : ℝ) := by
                rw [hpC_card, Nat.choose_symm (Nat.lt_succ_iff.mp i.isLt)]
                simp [b, mul_comm]
        have habs_int : |v i| ≤ (b : ℤ) := by
          have hnorm_real : |(v i : ℝ)| ≤ (b : ℝ) := by
            simpa [v, Complex.norm_intCast] using hnorm_coeff
          exact_mod_cast hnorm_real
        let j : ℕ := (v i + (b : ℤ)).toNat
        have hj : (j : ℤ) = v i + (b : ℤ) :=
          Int.toNat_of_nonneg (by have := neg_abs_le (v i); linarith)
        refine ⟨j, ?_, ?_⟩
        · have hlt : (j : ℤ) < 2 * (b : ℤ) + 1 := by
            rw [hj]
            have := le_abs_self (v i)
            linarith
          exact_mod_cast hlt
        · rw [hj]
          ring
      · ext m
        by_cases hm : m < k + 1
        · rw [Polynomial.ofFn_coeff_eq_val_of_lt v hm]
        · rw [Polynomial.ofFn_coeff_eq_zero_of_ge v (le_of_not_gt hm),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : k < m)]
    · intro w hw
      rw [← aroots_map_int_rat_complex, hp_map] at hw
      exact hw_norm w hw
    · rw [← aroots_map_int_rat_complex, hp_map]
      exact Polynomial.mem_aroots.mpr ⟨(minpoly.ne_zero hzQ), minpoly.aeval ℚ z⟩
  · rintro ⟨k, ⟨hk_dvd, _⟩, p, ⟨_, hp_monic, hp_deg, hp_irr, hp_norms⟩, hz_root⟩
    have hz_eval : Polynomial.aeval z p = 0 := (Polynomial.mem_aroots.mp hz_root).2
    have hz_int : IsIntegral ℤ z := ⟨p, hp_monic, hz_eval⟩
    have hp_rat_monic : (p.map (algebraMap ℤ ℚ)).Monic := hp_monic.map _
    have hp_rat_eval : Polynomial.aeval z (p.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      exact hz_eval
    have hmin_eq : minpoly ℚ z = p.map (algebraMap ℤ ℚ) :=
      (minpoly.eq_of_irreducible_of_monic hp_irr hp_rat_eval hp_rat_monic).symm
    refine ⟨hz_int, ?_, ?_⟩
    · apply exists_intermediateField_finrank_eq z hz_int hd
      rwa [hmin_eq, Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective), hp_deg]
    · intro w hw
      rw [hmin_eq, aroots_map_int_rat_complex] at hw
      exact hp_norms w hw

private lemma conj2 (d : ℕ) (hd : 0 < d) (z : ℂ) :
    z ∈ Q 1 d ↔ ∃ m : ℕ, 0 < m ∧ m.totient ∣ d ∧ IsPrimitiveRoot z m := by
  constructor
  · intro hzQ1
    rcases hzQ1 with ⟨hz_int, ⟨K, hzK, hK_dim⟩, hw_norm⟩
    have hz_pow_mem : ∀ r : ℕ, 1 ≤ r → z ^ r ∈ Q 1 d := by
      intro r hr
      refine ⟨hz_int.pow r, ⟨K, K.pow_mem hzK r, hK_dim⟩, ?_⟩
      intro w hw
      have hzrQ : IsIntegral ℚ (z ^ r) := (hz_int.pow r).tower_top
      let pb := IntermediateField.adjoin.powerBasis hzrQ
      have hw_pb : Polynomial.aeval w (minpoly ℚ pb.gen) = 0 := by
        rw [adjoin_powerBasis_minpoly_eq (z ^ r) hzrQ]
        exact (Polynomial.mem_aroots.mp hw).2
      let Fpow := IntermediateField.adjoin ℚ {z ^ r}
      let φ₀ : ↥Fpow →ₐ[ℚ] ℂ := pb.lift w hw_pb
      have hle : Fpow ≤ K := IntermediateField.adjoin_simple_le_iff.mpr (K.pow_mem hzK r)
      let _ : Algebra ↥Fpow ↥K := (IntermediateField.inclusion hle).toRingHom.toAlgebra
      have _ : IsScalarTower ℚ ↥Fpow ↥K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let _ : Algebra ↥Fpow ℂ := φ₀.toRingHom.toAlgebra
      have _ : FiniteDimensional ℚ ↥K := Module.finite_of_finrank_pos (hK_dim.symm ▸ hd)
      have _ : Algebra.IsAlgebraic ℚ ↥K := Algebra.IsAlgebraic.of_finite ℚ ↥K
      have _ : Algebra.IsAlgebraic ↥Fpow ↥K :=
        ⟨fun x => have hx : IsIntegral ↥Fpow x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral.tower_top; hx.isAlgebraic⟩
      let ψ : ↥K →ₐ[↥Fpow] ℂ := IsAlgClosed.lift
      let u : ℂ := ψ ⟨z, hzK⟩
      have hu_pow : u ^ r = w := by
        have hpow_K : (⟨z, hzK⟩ : ↥K) ^ r = algebraMap ↥Fpow ↥K
            (IntermediateField.AdjoinSimple.gen ℚ (z ^ r)) := by
          ext
          rfl
        calc
          u ^ r = ψ ((⟨z, hzK⟩ : ↥K) ^ r) := (map_pow ψ _ r).symm
          _ = ψ (algebraMap ↥Fpow ↥K (IntermediateField.AdjoinSimple.gen ℚ (z ^ r))) := by
              rw [hpow_K]
          _ = φ₀ pb.gen := by
              rw [ψ.commutes, IntermediateField.adjoin.powerBasis_gen]
              rfl
          _ = w := pb.lift_gen w hw_pb
      have hu_root : u ∈ (minpoly ℚ z).aroots ℂ := by
        refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hz_int.tower_top, ?_⟩
        have hz_alg : Polynomial.aeval (⟨z, hzK⟩ : ↥K) (minpoly ℚ z) = 0 := by
          apply Subtype.ext
          change K.val (Polynomial.aeval (⟨z, hzK⟩ : ↥K) (minpoly ℚ z)) = 0
          rw [← Polynomial.aeval_algHom_apply]
          exact minpoly.aeval ℚ z
        have hψ_ring : ψ.toRingHom.comp (algebraMap ℚ ↥K) = algebraMap ℚ ℂ := by
          ext q
          change ψ (algebraMap ↥Fpow ↥K (algebraMap ℚ ↥Fpow q)) = algebraMap ℚ ℂ q
          rw [ψ.commutes]
          exact φ₀.commutes q
        have hev : Polynomial.aeval u (minpoly ℚ z) =
            ψ (Polynomial.aeval (⟨z, hzK⟩ : ↥K) (minpoly ℚ z)) := by
          change (minpoly ℚ z).eval₂ (algebraMap ℚ ℂ) u =
            ψ.toRingHom ((minpoly ℚ z).eval₂ (algebraMap ℚ ↥K) ⟨z, hzK⟩)
          rw [Polynomial.hom_eval₂, hψ_ring]
          rfl
        rw [hev, hz_alg, map_zero]
      have hu_norm : ‖u‖ = 1 := by simpa using hw_norm u hu_root
      rw [← hu_pow, norm_pow, hu_norm, one_pow]
      norm_cast
    have hfin : (Q 1 d).Finite := by
      rw [conj1 1 d Nat.one_pos hd]
      exact Finset.finite_toSet _
    let f : ℕ → Q 1 d := fun r => ⟨z ^ (r + 1), hz_pow_mem (r + 1) (Nat.succ_pos r)⟩
    have : Finite (Q 1 d) := hfin.to_subtype
    obtain ⟨r₁, r₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hpow_eq : z ^ (r₁ + 1) = z ^ (r₂ + 1) := congrArg Subtype.val heq
    have hz_norm : ‖z‖ = 1 := by
      simpa using hw_norm z (Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hz_int.tower_top, minpoly.aeval ℚ z⟩)
    have hz_ne : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz_norm
      norm_num at hz_norm
    have hord : IsOfFinOrder z := by
      rw [isOfFinOrder_iff_pow_eq_one]
      rcases lt_or_gt_of_ne hne with h12 | h21
      · refine ⟨r₂ - r₁, by omega, ?_⟩
        have hpow_split : z ^ (r₂ + 1) = z ^ (r₁ + 1) * z ^ (r₂ - r₁) := by
          rw [← pow_add, show (r₁ + 1) + (r₂ - r₁) = r₂ + 1 by omega]
        rw [hpow_split] at hpow_eq
        conv at hpow_eq => lhs; rw [← mul_one (z ^ (r₁ + 1))]
        exact (mul_left_cancel₀ (pow_ne_zero _ hz_ne) hpow_eq).symm
      · refine ⟨r₁ - r₂, by omega, ?_⟩
        have hpow_split : z ^ (r₁ + 1) = z ^ (r₂ + 1) * z ^ (r₁ - r₂) := by
          rw [← pow_add, show (r₂ + 1) + (r₁ - r₂) = r₁ + 1 by omega]
        rw [hpow_split] at hpow_eq
        conv at hpow_eq => rhs; rw [← mul_one (z ^ (r₂ + 1))]
        exact mul_left_cancel₀ (pow_ne_zero _ hz_ne) hpow_eq
    let m : ℕ := orderOf z
    have hm_pos : 0 < m := orderOf_pos_iff.mpr hord
    have hz_prim : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
    have hmin_cyc : minpoly ℚ z = Polynomial.cyclotomic m ℚ :=
      (Polynomial.cyclotomic_eq_minpoly_rat hz_prim hm_pos).symm
    have htot_dvd : m.totient ∣ d := by
      have hdvd := minpoly_natDegree_dvd_of_mem hzK hz_int.tower_top
      rw [hmin_cyc, Polynomial.natDegree_cyclotomic, hK_dim] at hdvd
      exact hdvd
    exact ⟨m, hm_pos, htot_dvd, hz_prim⟩
  · rintro ⟨m, hm_pos, htot_dvd, hz_prim⟩
    have hz_int : IsIntegral ℤ z := hz_prim.isIntegral hm_pos
    have hmin_cyc : minpoly ℚ z = Polynomial.cyclotomic m ℚ :=
      (Polynomial.cyclotomic_eq_minpoly_rat hz_prim hm_pos).symm
    refine ⟨hz_int, ?_, ?_⟩
    · apply exists_intermediateField_finrank_eq z hz_int hd
      rwa [hmin_cyc, Polynomial.natDegree_cyclotomic]
    · intro w hw
      have hdvd : minpoly ℚ z ∣ Polynomial.X ^ m - 1 :=
        minpoly.dvd ℚ z (by simp [hz_prim.pow_eq_one])
      have hw_root : Polynomial.aeval w (Polynomial.X ^ m - 1 : ℚ[X]) = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (Polynomial.mem_aroots.mp hw).2
      have hwm : w ^ m = 1 := by
        simpa [sub_eq_zero] using hw_root
      have hnorm_pow : ‖w‖ ^ m = 1 := by
        rw [← norm_pow, hwm, norm_one]
      simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg w) hm_pos.ne').mp hnorm_pow

private lemma quad_irreducible_of_no_root {q : ℚ[X]} (hq_deg : q.natDegree = 2)
    (hq_no_root : ∀ x : ℚ, q.eval x ≠ 0) : Irreducible q := by
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hneither
    push Not at hneither
    have ha0 : a ≠ 0 := fun h => by
      rw [h, zero_mul] at hab
      have : (0 : ℚ[X]).natDegree = 2 := hab ▸ hq_deg
      simp at this
    have hb0 : b ≠ 0 := fun h => by
      rw [h, mul_zero] at hab
      have : (0 : ℚ[X]).natDegree = 2 := hab ▸ hq_deg
      simp at this
    have ha_pos : 0 < a.natDegree := natDegree_pos_of_not_isUnit ha0 hneither.1
    have hb_pos : 0 < b.natDegree := natDegree_pos_of_not_isUnit hb0 hneither.2
    have hdeg_sum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hq_deg]
    have ha1 : a.natDegree = 1 := by omega
    let r : ℚ := -(a.coeff 0) / a.coeff 1
    have ha_lc : a.coeff 1 ≠ 0 := by
      rw [← ha1]
      exact Polynomial.leadingCoeff_ne_zero.mpr ha0
    have ha_form : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
      ext i
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      rcases i with _ | _ | i
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < i + 2)]
        simp
    have har : a.eval r = 0 := by
      rw [ha_form]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
      field_simp
      ring
    exact hq_no_root r (by rw [hab, Polynomial.eval_mul, har, zero_mul])

private lemma quad_natDegree_eq_two {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree = 2 := by
  have hc2 : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).coeff 2 = 1 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hle2 : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp
  exact le_antisymm hle2 (Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; exact one_ne_zero))

private lemma conj3 (n : ℕ) (hn : 0 < n) (z : ℂ) :
    z ∈ Q n 2 ↔ ∃ t : ℤ, |t| ≤ 2 * (n : ℤ) ∧ z ^ 2 - (t : ℂ) * z + (n : ℂ) ^ 2 = 0 := by
  constructor
  · rintro ⟨hz_int, ⟨K, hzK, hK_dim⟩, hw_norm⟩
    have hzQ : IsIntegral ℚ z := hz_int.tower_top
    have hdvd : (minpoly ℚ z).natDegree ∣ 2 := by
      simpa [hK_dim] using minpoly_natDegree_dvd_of_mem hzK hzQ
    have hk_pos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hzQ
    have hk12 : (minpoly ℚ z).natDegree = 1 ∨ (minpoly ℚ z).natDegree = 2 := by
      have hle : (minpoly ℚ z).natDegree ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    rcases hk12 with hk1 | hk2
    · let p : ℤ[X] := minpoly ℤ z
      have hp_map : p.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
        (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int).symm
      have hp_monic : p.Monic := minpoly.monic hz_int
      have hp_deg : p.natDegree = 1 := by
        rw [← Polynomial.natDegree_map_eq_of_injective
          (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective) p, hp_map]
        exact hk1
      have hz_eq : z = -(p.coeff 0 : ℂ) := by
        have hpeval : Polynomial.aeval z p = 0 := minpoly.aeval ℤ z
        have hp_c1 : p.coeff 1 = 1 := by
          rw [← hp_deg]
          exact hp_monic.leadingCoeff
        have hp_form : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
          ext i
          simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
          rcases i with _ | _ | i
          · simp
          · simp [hp_c1]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 2)]
            simp
        rw [hp_form, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast] at hpeval
        linear_combination hpeval
      have hz_norm : ‖z‖ = (n : ℝ) :=
        hw_norm z (Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hzQ, minpoly.aeval ℚ z⟩)
      have hz_real : |-(p.coeff 0 : ℝ)| = (n : ℝ) := by
        rw [hz_eq] at hz_norm
        simpa [Complex.norm_intCast] using hz_norm
      have hz_sq : z ^ 2 = (n : ℂ) ^ 2 := by
        have hsq : (-(p.coeff 0 : ℝ)) ^ 2 = (n : ℝ) ^ 2 := by
          rw [← sq_abs, hz_real]
        rw [hz_eq]
        exact_mod_cast hsq
      refine ⟨-(2 * p.coeff 0), ?_, ?_⟩
      · have hle : |-(p.coeff 0 : ℤ)| ≤ (n : ℤ) := by
          have : |-(p.coeff 0 : ℝ)| ≤ (n : ℝ) := hz_real.le
          exact_mod_cast this
        calc
          |-(2 * p.coeff 0)| = 2 * |-(p.coeff 0)| := by
              rw [show -(2 * p.coeff 0) = 2 * (-(p.coeff 0)) by ring, abs_mul, abs_of_pos (by decide)]
          _ ≤ 2 * (n : ℤ) := by linarith
      · push_cast
        have hz_add : z + (p.coeff 0 : ℂ) = 0 := by rw [hz_eq]; ring
        linear_combination -hz_sq + 2 * z * hz_add
    · let p : ℤ[X] := minpoly ℤ z
      have hp_map : p.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
        (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int).symm
      have hp_monic : p.Monic := minpoly.monic hz_int
      have hp_deg : p.natDegree = 2 := by
        rw [← Polynomial.natDegree_map_eq_of_injective
          (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective) p, hp_map]
        exact hk2
      have hp_c2 : p.coeff 2 = 1 := by
        rw [← hp_deg]
        exact hp_monic.leadingCoeff
      have hp_form : p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
          Polynomial.C (p.coeff 0) := by
        ext i
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C]
        rcases i with _ | _ | _ | i
        · simp
        · simp
        · simp [hp_c2]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 3)]
          simp
      have hz_eval : z ^ 2 + (p.coeff 1 : ℂ) * z + (p.coeff 0 : ℂ) = 0 := by
        have h := minpoly.aeval ℤ z
        change Polynomial.aeval z p = 0 at h
        rw [hp_form] at h
        simpa using h
      have hzim : z.im ≠ 0 := by
        intro him
        have hz_norm : ‖z‖ = (n : ℝ) :=
          hw_norm z (Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hzQ, minpoly.aeval ℚ z⟩)
        have hzre : z = (z.re : ℂ) := Complex.ext rfl him
        have hre_abs : |z.re| = (n : ℝ) := by
          rw [hzre, Complex.norm_real, Real.norm_eq_abs] at hz_norm
          exact hz_norm
        have hz_rat : z = (n : ℂ) ∨ z = -(n : ℂ) := by
          rcases abs_eq (Nat.cast_nonneg n) |>.mp hre_abs with h | h
          · left; exact Complex.ext h (by simpa using him)
          · right; exact Complex.ext h (by simpa using him)
        have hdeg1 : (minpoly ℚ z).natDegree ≤ 1 := by
          rcases hz_rat with rfl | rfl
          · have h1 : Polynomial.aeval (n : ℂ) (Polynomial.X - Polynomial.C (n : ℚ)) = 0 := by simp
            exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ h1)
              (Polynomial.X_sub_C_ne_zero _)).trans (by rw [Polynomial.natDegree_X_sub_C])
          · have h1 : Polynomial.aeval (-(n : ℂ)) (Polynomial.X + Polynomial.C (n : ℚ)) = 0 := by simp
            have hne : (Polynomial.X + Polynomial.C (n : ℚ) : ℚ[X]) ≠ 0 := by
              have h1' : (Polynomial.X + Polynomial.C (n : ℚ) : ℚ[X]).coeff 1 = 1 := by simp
              intro h0
              rw [h0, Polynomial.coeff_zero] at h1'
              norm_num at h1'
            have hdeg_add : (Polynomial.X + Polynomial.C (n : ℚ) : ℚ[X]).natDegree ≤ 1 := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
              simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
              split_ifs <;> first | omega | norm_num
            exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ h1) hne).trans hdeg_add
        omega
      have hconj_eval : (starRingEnd ℂ z) ^ 2 + (p.coeff 1 : ℂ) * (starRingEnd ℂ z) +
          (p.coeff 0 : ℂ) = 0 := by
        have h := congrArg (starRingEnd ℂ) hz_eval
        simpa using h
      have hne_conj : z ≠ starRingEnd ℂ z := by
        intro heq
        have := congrArg Complex.im heq
        simp only [Complex.conj_im] at this
        exact hzim (by linarith)
      have hp1_eq : -(p.coeff 1 : ℂ) = z + starRingEnd ℂ z := by
        have hsub : (z - starRingEnd ℂ z) * (z + starRingEnd ℂ z + (p.coeff 1 : ℂ)) = 0 := by
          linear_combination hz_eval - hconj_eval
        rcases mul_eq_zero.mp hsub with h0 | h1
        · exact False.elim (hne_conj (sub_eq_zero.mp h0))
        · linear_combination -h1
      have hp0_eq : (p.coeff 0 : ℂ) = (n : ℂ) ^ 2 := by
        have hz_norm : ‖z‖ = (n : ℝ) :=
          hw_norm z (Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hzQ, minpoly.aeval ℚ z⟩)
        have hmul : z * starRingEnd ℂ z = (n : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
          norm_cast
        linear_combination hmul + z * hp1_eq + hz_eval
      refine ⟨-p.coeff 1, ?_, ?_⟩
      · have hz_norm : ‖z‖ = (n : ℝ) :=
          hw_norm z (Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hzQ, minpoly.aeval ℚ z⟩)
        have hnorm_t : ‖(-p.coeff 1 : ℂ)‖ ≤ 2 * (n : ℝ) := by
          rw [hp1_eq]
          calc
            ‖z + starRingEnd ℂ z‖ ≤ ‖z‖ + ‖starRingEnd ℂ z‖ := norm_add_le _ _
            _ = 2 * (n : ℝ) := by rw [Complex.norm_conj, hz_norm]; ring
        have hreal : |(-p.coeff 1 : ℝ)| ≤ 2 * (n : ℝ) := by
          simpa [Complex.norm_intCast] using hnorm_t
        exact_mod_cast hreal
      · push_cast
        linear_combination hz_eval - hp0_eq
  · rintro ⟨t, ht, hzeq⟩
    let p : ℤ[X] := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C ((n : ℤ) ^ 2)
    have hp_monic : p.Monic := by
      have hdeg1 : (Polynomial.C t * Polynomial.X - Polynomial.C ((n : ℤ) ^ 2) : ℤ[X]).degree < 2 := by
        compute_degree!
      have hrew : p = Polynomial.X ^ 2 - (Polynomial.C t * Polynomial.X - Polynomial.C ((n : ℤ) ^ 2)) := by
        ring
      rw [hrew]
      exact Polynomial.monic_X_pow_sub hdeg1
    have hz_eval : Polynomial.aeval z p = 0 := by
      simpa [p] using hzeq
    have hz_int : IsIntegral ℤ z := ⟨p, hp_monic, hz_eval⟩
    rcases lt_or_eq_of_le ht with ht_lt | ht_eq
    · let q : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (t : ℚ) * Polynomial.X + Polynomial.C ((n : ℚ) ^ 2)
      have hq_monic : q.Monic := by
        simpa [q, p] using hp_monic.map (algebraMap ℤ ℚ)
      have hq_deg : q.natDegree = 2 := by
        have hq_eq : q = Polynomial.X ^ 2 + Polynomial.C (-(t : ℚ)) * Polynomial.X +
            Polynomial.C ((n : ℚ) ^ 2) := by
          simp [q, sub_eq_add_neg]
        rw [hq_eq]
        exact quad_natDegree_eq_two _ _
      have hq_no_root : ∀ x : ℚ, q.eval x ≠ 0 := by
        intro x hx
        have hxR : (x : ℝ) ^ 2 - (t : ℝ) * (x : ℝ) + (n : ℝ) ^ 2 = 0 := by
          have := congrArg (algebraMap ℚ ℝ) hx
          simpa [q] using this
        have hsq_t : (t : ℝ) ^ 2 < 4 * (n : ℝ) ^ 2 := by
          have habs : |(t : ℝ)| < 2 * (n : ℝ) := by exact_mod_cast ht_lt
          nlinarith [sq_abs (t : ℝ), abs_nonneg (t : ℝ)]
        have hcomp : ((x : ℝ) - (t : ℝ) / 2) ^ 2 + ((n : ℝ) ^ 2 - (t : ℝ) ^ 2 / 4) = 0 := by
          linarith
        nlinarith [sq_nonneg ((x : ℝ) - (t : ℝ) / 2)]
      have hq_irr : Irreducible q := quad_irreducible_of_no_root hq_deg hq_no_root
      have hmin_q : minpoly ℚ z = q := by
        apply (minpoly.eq_of_irreducible_of_monic hq_irr _ hq_monic).symm
        simpa [q] using hzeq
      refine ⟨hz_int, ⟨IntermediateField.adjoin ℚ {z},
        IntermediateField.mem_adjoin_simple_self ℚ z, ?_⟩, ?_⟩
      · rw [IntermediateField.adjoin.finrank hz_int.tower_top, hmin_q, hq_deg]
      · intro w hw
        rw [hmin_q] at hw
        have hweq : w ^ 2 - (t : ℂ) * w + (n : ℂ) ^ 2 = 0 := by
          simpa [q] using (Polynomial.mem_aroots.mp hw).2
        have hwim : w.im ≠ 0 := by
          intro him
          have hwR : (w.re : ℝ) ^ 2 - (t : ℝ) * (w.re : ℝ) + (n : ℝ) ^ 2 = 0 := by
            have := congrArg Complex.re hweq
            simpa [sq, him] using this
          have hsq_t : (t : ℝ) ^ 2 < 4 * (n : ℝ) ^ 2 := by
            have habs : |(t : ℝ)| < 2 * (n : ℝ) := by exact_mod_cast ht_lt
            nlinarith [sq_abs (t : ℝ), abs_nonneg (t : ℝ)]
          nlinarith [sq_nonneg (w.re - (t : ℝ) / 2)]
        have hconj_eq : (starRingEnd ℂ w) ^ 2 - (t : ℂ) * (starRingEnd ℂ w) + (n : ℂ) ^ 2 = 0 := by
          have h := congrArg (starRingEnd ℂ) hweq
          simpa using h
        have hne : w ≠ starRingEnd ℂ w := by
          intro heq
          have := congrArg Complex.im heq
          simp only [Complex.conj_im] at this
          exact hwim (by linarith)
        have hsum : w + starRingEnd ℂ w = (t : ℂ) := by
          have hsub : (w - starRingEnd ℂ w) * (w + starRingEnd ℂ w - (t : ℂ)) = 0 := by
            linear_combination hweq - hconj_eq
          rcases mul_eq_zero.mp hsub with h0 | h1
          · exact False.elim (hne (sub_eq_zero.mp h0))
          · linear_combination h1
        have hprod : w * starRingEnd ℂ w = (n : ℂ) ^ 2 := by
          linear_combination w * hsum - hweq
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
        have hn2 : ‖w‖ ^ 2 = (n : ℝ) ^ 2 := by exact_mod_cast hprod
        have hdiff : (‖w‖ - (n : ℝ)) * (‖w‖ + (n : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with hsub | hadd
        · exact sub_eq_zero.mp hsub
        · exfalso
          have : 0 < ‖w‖ + (n : ℝ) := by positivity
          linarith
    · have hz_rat : z = (n : ℂ) ∨ z = -(n : ℂ) := by
        rcases abs_eq (by positivity : (0 : ℤ) ≤ 2 * (n : ℤ)) |>.mp ht_eq with h | h
        · left
          have hsq : (z - (n : ℂ)) ^ 2 = 0 := by
            have hc : (t : ℂ) = 2 * (n : ℂ) := by exact_mod_cast h
            rw [hc] at hzeq
            linear_combination hzeq
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        · right
          have hsq : (z + (n : ℂ)) ^ 2 = 0 := by
            have hc : (t : ℂ) = -(2 * (n : ℂ)) := by exact_mod_cast h
            rw [hc] at hzeq
            linear_combination hzeq
          exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
      have hexK : ∃ K : IntermediateField ℚ ℂ, z ∈ K ∧ Module.finrank ℚ ↥K = 2 := by
        refine ⟨IntermediateField.adjoin ℚ {Complex.I}, ?_, ?_⟩
        · rcases hz_rat with rfl | rfl
          · simp
          · simp
        · have hi_int : IsIntegral ℚ Complex.I :=
            ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by decide), by simp [Complex.I_sq]⟩
          have hdeg_I : (Polynomial.X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
            have hI_eq : (Polynomial.X ^ 2 + 1 : ℚ[X]) =
                Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 1 := by simp
            rw [hI_eq]
            exact quad_natDegree_eq_two 0 1
          have hirr : Irreducible (Polynomial.X ^ 2 + 1 : ℚ[X]) := by
            refine quad_irreducible_of_no_root hdeg_I fun x hx => ?_
            have : x ^ 2 + 1 = 0 := by simpa using hx
            nlinarith [sq_nonneg x]
          have hmin_I : minpoly ℚ Complex.I = Polynomial.X ^ 2 + 1 :=
            (minpoly.eq_of_irreducible_of_monic hirr (by simp [Complex.I_sq])
              (Polynomial.monic_X_pow_add_C 1 (by decide))).symm
          rw [IntermediateField.adjoin.finrank hi_int, hmin_I, hdeg_I]
      refine ⟨hz_int, hexK, ?_⟩
      intro w hw
      rcases hz_rat with rfl | rfl
      · have h1 : minpoly ℚ (n : ℂ) = Polynomial.X - Polynomial.C (n : ℚ) := by
          apply (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C _) (by simp)
            (Polynomial.monic_X_sub_C _)).symm
        rw [h1] at hw
        have hw_eq : w = (n : ℂ) := by simpa [sub_eq_zero] using (Polynomial.mem_aroots.mp hw).2
        rw [hw_eq, Complex.norm_natCast]
      · have h1 : minpoly ℚ (-(n : ℂ)) = Polynomial.X + Polynomial.C (n : ℚ) := by
          have hXadd : (Polynomial.X + Polynomial.C (n : ℚ) : ℚ[X]) =
              Polynomial.X - Polynomial.C (-(n : ℚ)) := by
            simp [sub_neg_eq_add]
          apply (minpoly.eq_of_irreducible_of_monic (by rw [hXadd]; exact Polynomial.irreducible_X_sub_C _)
            (by simp) (by rw [hXadd]; exact Polynomial.monic_X_sub_C _)).symm
        rw [h1] at hw
        have hw_eq : w = -(n : ℂ) := by
          have : w + (n : ℂ) = 0 := by simpa using (Polynomial.mem_aroots.mp hw).2
          exact eq_neg_of_add_eq_zero_left this
        rw [hw_eq, norm_neg, Complex.norm_natCast]

end OMA.P_mo_209129

theorem OMA.solution : type_of% @OMA.S_mo_209129.main :=
  ⟨OMA.P_mo_209129.conj1, OMA.P_mo_209129.conj2, OMA.P_mo_209129.conj3⟩
