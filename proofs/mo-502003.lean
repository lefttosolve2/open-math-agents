import OMAStatements.S_mo_502003

namespace OMA.S_mo_502003

open scoped BigOperators
open Classical

private lemma mul_mem_otimes {A : Set ℕ} {m n : ℕ} :
    m * n ∈ otimes A ↔ m ∈ otimes A ∧ n ∈ otimes A := by
  constructor
  · rintro ⟨hpos, hp⟩
    refine ⟨⟨Nat.pos_of_mul_pos_right hpos,
        fun p hpp hpd => hp p hpp (dvd_mul_of_dvd_left hpd n)⟩,
      ⟨Nat.pos_of_mul_pos_left hpos,
        fun p hpp hpd => hp p hpp (dvd_mul_of_dvd_right hpd m)⟩⟩
  · rintro ⟨⟨hm, hpm⟩, ⟨hn, hpn⟩⟩
    refine ⟨Nat.mul_pos hm hn, fun p hpp hpd => ?_⟩
    rcases hpp.dvd_mul.mp hpd with h | h
    · exact hpm p hpp h
    · exact hpn p hpp h

private noncomputable def summandHom (A : Set ℕ) (a s : ℝ) (_ : 0 ≤ a) : ℕ →*₀ ℝ where
  toFun n := if n ∈ otimes A then (a ^ ArithmeticFunction.cardFactors n / (n : ℝ)) ^ s else 0
  map_zero' := by simp [otimes]
  map_one' := by
    have h1 : (1 : ℕ) ∈ otimes A :=
      ⟨Nat.one_pos, fun p hp hpd => absurd (Nat.dvd_one.mp hpd) hp.ne_one⟩
    simp [h1]
  map_mul' m n := by
    by_cases hm : m ∈ otimes A <;> by_cases hn : n ∈ otimes A
    · have hmn : m * n ∈ otimes A := mul_mem_otimes.mpr ⟨hm, hn⟩
      simp only [hm, hn, hmn, ↓reduceIte]
      rw [ArithmeticFunction.cardFactors_mul hm.1.ne' hn.1.ne', pow_add, Nat.cast_mul,
        ← div_mul_div_comm]
      exact Real.mul_rpow (by positivity) (by positivity)
    · have hmn : m * n ∉ otimes A := fun h => hn (mul_mem_otimes.mp h).2
      simp [hm, hn, hmn]
    · have hmn : m * n ∉ otimes A := fun h => hm (mul_mem_otimes.mp h).1
      simp [hm, hn, hmn]
    · have hmn : m * n ∉ otimes A := fun h => hm (mul_mem_otimes.mp h).1
      simp [hm, hn, hmn]

private lemma summandHom_nonneg {A : Set ℕ} {a s : ℝ} {ha : 0 ≤ a} (n : ℕ) :
    0 ≤ summandHom A a s ha n := by
  change 0 ≤ if n ∈ otimes A then _ else 0
  split_ifs <;> positivity

private lemma summandHom_apply_mem {A : Set ℕ} {a s : ℝ} {ha : 0 ≤ a}
    {n : ℕ} (hn : n ∈ otimes A) :
    summandHom A a s ha n = (a ^ ArithmeticFunction.cardFactors n / (n : ℝ)) ^ s := by
  change (if n ∈ otimes A then _ else 0) = _
  simp [hn]

private lemma summandHom_apply_not_mem {A : Set ℕ} {a s : ℝ} {ha : 0 ≤ a}
    {n : ℕ} (hn : n ∉ otimes A) :
    summandHom A a s ha n = 0 := by
  change (if n ∈ otimes A then _ else 0) = 0
  simp [hn]

private lemma summandHom_prime_mem {A : Set ℕ} {a s : ℝ} {ha : 0 ≤ a}
    {p : ℕ} (hp : p.Prime) (hpA : p ∈ A) :
    summandHom A a s ha p = (a / (p : ℝ)) ^ s := by
  have hpo : p ∈ otimes A :=
    ⟨hp.pos, fun q hq hqd => (hp.dvd_iff_eq hq.ne_one).mp hqd |>.symm ▸ hpA⟩
  rw [summandHom_apply_mem hpo, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]

private lemma summandHom_prime_not_mem {A : Set ℕ} {a s : ℝ} {ha : 0 ≤ a}
    {p : ℕ} (hp : p.Prime) (hpA : p ∉ A) :
    summandHom A a s ha p = 0 :=
  summandHom_apply_not_mem fun h => hpA (h.2 p hp dvd_rfl)

end OMA.S_mo_502003

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_502003.main := by
  intro A hAne hAp a s ha hmin hs
  let f := OMA.S_mo_502003.summandHom A a s ha.le
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  have hf_lt_one : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    rw [Real.norm_of_nonneg (OMA.S_mo_502003.summandHom_nonneg p)]
    by_cases hpA : p ∈ A
    · rw [OMA.S_mo_502003.summandHom_prime_mem hp hpA]
      have hap : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      exact Real.rpow_lt_one (div_nonneg ha.le hap.le) ((div_lt_one hap).mpr (hmin p hpA)) hs_pos
    · rw [OMA.S_mo_502003.summandHom_prime_not_mem hp hpA]
      exact zero_lt_one
  let p₀ : ℕ := sInf A
  have hp₀A : p₀ ∈ A := Nat.sInf_mem hAne
  have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast (hAp p₀ hp₀A).pos
  have hc_pos : 0 < 1 - (a / (p₀ : ℝ)) ^ s := by
    have hlt : (a / (p₀ : ℝ)) ^ s < 1 :=
      Real.rpow_lt_one (div_nonneg ha.le hp₀_pos.le)
        ((div_lt_one hp₀_pos).mpr (hmin p₀ hp₀A)) hs_pos
    linarith
  let c : ℝ := 1 - (a / (p₀ : ℝ)) ^ s
  let g : ℕ → ℝ := fun n => a ^ s / c * ((n : ℝ) ^ s)⁻¹
  have hg_sum : Summable g := (Real.summable_nat_rpow_inv.mpr hs).mul_left (a ^ s / c)
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n => by positivity
  have hf_sum_val : Summable (f : ℕ → ℝ) := by
    refine summable_of_sum_le (c := Real.exp (∑' n, g n))
      (fun n => OMA.S_mo_502003.summandHom_nonneg n) ?_
    intro T
    let F : Finset ℕ := (T.biUnion Nat.primeFactors).filter (· ∈ A)
    have hsub := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := f.toMonoidHom) hf_lt_one F
    have h_ind_sum : Summable ((Nat.factoredNumbers F).indicator (f : ℕ → ℝ)) := by
      rw [← summable_subtype_iff_indicator]
      exact hsub.1.congr (fun m =>
        Real.norm_of_nonneg (OMA.S_mo_502003.summandHom_nonneg (ha := ha.le) m))
    have h_le_ind : ∑ m ∈ T, f m ≤ ∑ m ∈ T, (Nat.factoredNumbers F).indicator (f : ℕ → ℝ) m := by
      refine Finset.sum_le_sum fun m hm => ?_
      by_cases hmo : m ∈ OMA.S_mo_502003.otimes A
      · have hmF : m ∈ Nat.factoredNumbers F := by
          refine Nat.mem_factoredNumbers_of_primeFactors_subset hmo.1.ne' fun p hp => ?_
          rw [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨⟨m, hm, hp⟩, hmo.2 p (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)⟩
        simp [hmF]
      · rw [show f m = 0 from OMA.S_mo_502003.summandHom_apply_not_mem hmo]
        exact Set.indicator_nonneg (fun k _ => OMA.S_mo_502003.summandHom_nonneg k) m
    have h_tsum_eq : ∑' m : ℕ, (Nat.factoredNumbers F).indicator (f : ℕ → ℝ) m =
        ∏ p ∈ F with p.Prime, (1 - f p)⁻¹ := by
      rw [← tsum_subtype (Nat.factoredNumbers F) (f : ℕ → ℝ)]
      exact hsub.2.tsum_eq
    have h_prod_le : ∏ p ∈ F with p.Prime, (1 - f p)⁻¹ ≤ Real.exp (∑' n, g n) := by
      have h_each : ∀ p ∈ F.filter Nat.Prime, (1 - f p)⁻¹ ≤ Real.exp (g p) := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
        have hpA : p ∈ A := (Finset.mem_filter.mp hpF).2
        have hfp_nonneg : 0 ≤ f p := OMA.S_mo_502003.summandHom_nonneg p
        have hfp_lt1 : f p < 1 := by
          rw [← Real.norm_of_nonneg hfp_nonneg]
          exact hf_lt_one hpp
        have h1mp_ge : c ≤ 1 - f p := by
          dsimp [f]
          rw [OMA.S_mo_502003.summandHom_prime_mem hpp hpA]
          have hp_le : (p₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sInf_le hpA
          have h_div : a / (p : ℝ) ≤ a / (p₀ : ℝ) :=
            div_le_div_of_nonneg_left ha.le hp₀_pos hp_le
          have h_rpow : (a / (p : ℝ)) ^ s ≤ (a / (p₀ : ℝ)) ^ s :=
            Real.rpow_le_rpow (div_nonneg ha.le (by positivity)) h_div hs_pos.le
          linarith
        have h_inv : (1 - f p)⁻¹ = 1 + f p / (1 - f p) := by
          have hne : 1 - f p ≠ 0 := by linarith
          field_simp
          ring
        have h_frac_le : f p / (1 - f p) ≤ g p := by
          have h1 : f p / (1 - f p) ≤ f p / c :=
            div_le_div_of_nonneg_left hfp_nonneg hc_pos h1mp_ge
          have h2 : f p / c = g p := by
            dsimp [f]
            rw [OMA.S_mo_502003.summandHom_prime_mem hpp hpA]
            have hap : (0 : ℝ) ≤ p := by positivity
            rw [Real.div_rpow ha.le hap]
            simp only [g]
            ring
          exact h1.trans_eq h2
        calc (1 - f p)⁻¹ = 1 + f p / (1 - f p) := h_inv
          _ ≤ Real.exp (f p / (1 - f p)) := by linarith [Real.add_one_le_exp (f p / (1 - f p))]
          _ ≤ Real.exp (g p) := Real.exp_le_exp.mpr h_frac_le
      calc ∏ p ∈ F with p.Prime, (1 - f p)⁻¹
          ≤ ∏ p ∈ F with p.Prime, Real.exp (g p) :=
            Finset.prod_le_prod (fun p hp => by
              have hlt : f p < 1 := by
                rw [← Real.norm_of_nonneg (OMA.S_mo_502003.summandHom_nonneg p)]
                exact hf_lt_one (Finset.mem_filter.mp hp).2
              exact inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) h_each
        _ = Real.exp (∑ p ∈ F with p.Prime, g p) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' n, g n) := Real.exp_le_exp.mpr (hg_sum.sum_le_tsum _ fun k _ => hg_nonneg k)
    calc ∑ m ∈ T, f m
        ≤ ∑ m ∈ T, (Nat.factoredNumbers F).indicator (f : ℕ → ℝ) m := h_le_ind
      _ ≤ ∑' m : ℕ, (Nat.factoredNumbers F).indicator (f : ℕ → ℝ) m :=
          h_ind_sum.sum_le_tsum T fun k _ =>
            Set.indicator_nonneg (fun j _ => OMA.S_mo_502003.summandHom_nonneg j) k
      _ = ∏ p ∈ F with p.Prime, (1 - f p)⁻¹ := h_tsum_eq
      _ ≤ Real.exp (∑' n, g n) := h_prod_le
  have hf_sum : Summable (fun n => ‖f n‖) :=
    hf_sum_val.congr (fun n => (Real.norm_of_nonneg (OMA.S_mo_502003.summandHom_nonneg n)).symm)
  refine ⟨∑' n : ℕ, f n, ?_, ?_⟩
  · have h_ep := EulerProduct.eulerProduct_completely_multiplicative_hasProd hf_sum
    have h_nat : HasProd (Set.mulIndicator {p | p.Prime} fun p => (1 - f p)⁻¹) (∑' n, f n) :=
      hasProd_subtype_iff_mulIndicator.mp h_ep
    have h_eq : Set.mulIndicator {p | p.Prime} (fun p => (1 - f p)⁻¹) =
        Set.mulIndicator A (fun p => (1 - f p)⁻¹) := by
      ext p
      by_cases hpA : p ∈ A
      · simp [hpA, hAp p hpA]
      · by_cases hpp : p.Prime
        · have hfp0 : f p = 0 := OMA.S_mo_502003.summandHom_prime_not_mem hpp hpA
          simp [hpA, hpp, hfp0]
        · simp [hpA, hpp]
    rw [h_eq, ← hasProd_subtype_iff_mulIndicator] at h_nat
    refine h_nat.congr_fun fun p => ?_
    dsimp [f]
    rw [OMA.S_mo_502003.summandHom_prime_mem (hAp p.1 p.2) p.2, one_div]
  · have h_hasSum : HasSum (f : ℕ → ℝ) (∑' n, f n) := hf_sum_val.hasSum
    have h_sub : HasSum (fun n : OMA.S_mo_502003.otimes A => f (n : ℕ)) (∑' n, f n) := by
      refine (hasSum_subtype_iff_of_support_subset ?_).mpr h_hasSum
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      by_contra hno
      exact hn (OMA.S_mo_502003.summandHom_apply_not_mem hno)
    refine h_sub.congr_fun fun n => ?_
    dsimp [f]
    rw [OMA.S_mo_502003.summandHom_apply_mem n.2]
