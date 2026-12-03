import OMAStatements.S_mo_344228
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
open Filter
open scoped Topology BigOperators
namespace W344228
noncomputable def pot (R x : ℝ) : ℝ := if |x| ≤ R then (R+1)^2-x^2 else 0
lemma pot_nonneg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : 0 ≤ pot R x := by
  unfold pot
  split_ifs with hx
  · have h := (sq_le_sq₀ (abs_nonneg x) hR).mpr hx
    rw [sq_abs] at h
    nlinarith
  · rfl
lemma pot_ge_one {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) : 1 ≤ pot R x := by
  have h := (sq_le_sq₀ (abs_nonneg x) hR).mpr hx
  rw [sq_abs] at h
  rw [pot,if_pos hx]
  nlinarith
lemma pot_le (R x : ℝ) : pot R x ≤ (R+1)^2 := by
  unfold pot
  split_ifs <;> nlinarith [sq_nonneg x,sq_nonneg (R+1)]
lemma rate_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ 1-1/(R+1)^2 := by
  have ha : 0 < (R+1)^2 := by positivity
  have h1 : 1 ≤ (R+1)^2 := by nlinarith
  have := (div_le_one ha).mpr h1
  linarith
lemma next_pot {R x u : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) (hu : |u| ≤ 1) :
    pot R (x+u) ≤ (R+1)^2-(x+u)^2 := by
  have hbound : |x+u| ≤ R+1 := (abs_add_le x u).trans (add_le_add hx hu)
  have hs := (sq_le_sq₀ (abs_nonneg (x+u)) (by linarith : 0 ≤ R+1)).mpr hbound
  rw [sq_abs] at hs
  unfold pot
  split_ifs <;> linarith
lemma pot_step {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    (pot R (x+1)+pot R (x-1))/2 ≤ (1-1/(R+1)^2)*pot R x := by
  have h1 := next_pot hR hx (show |(1:ℝ)| ≤ 1 by norm_num)
  have h2 := next_pot hR hx (show |(-1:ℝ)| ≤ 1 by norm_num)
  have ha : 0 < (R+1)^2 := by positivity
  have hv : pot R x/(R+1)^2 ≤ 1 := (div_le_one ha).mpr (pot_le R x)
  have he : (pot R (x+1)+pot R (x-1))/2 ≤ pot R x-1 := by
    have h2' : pot R (x-1) ≤ (R+1)^2-(x-1)^2 := by
      simpa only [sub_eq_add_neg] using h2
    have hp : pot R x = (R+1)^2-x^2 := if_pos hx
    rw [hp]
    nlinarith
  calc
    (pot R (x+1)+pot R (x-1))/2 ≤ pot R x-1 := he
    _ ≤ pot R x-pot R x/(R+1)^2 := by linarith
    _ = (1-1/(R+1)^2)*pot R x := by ring
noncomputable def prob (R : ℝ) : ℕ → ℝ → ℝ
  | 0,x => if |x| ≤ R then 1 else 0
  | m+1,x => if |x| ≤ R then (prob R m (x+1)+prob R m (x-1))/2 else 0
lemma prob_pot {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (x : ℝ) :
    prob R m x ≤ pot R x*(1-1/(R+1)^2)^m := by
  induction m generalizing x with
  | zero =>
    by_cases hx : |x| ≤ R
    · simpa only [prob,if_pos hx,pow_zero,mul_one] using pot_ge_one hR hx
    · simp only [prob,if_neg hx,pot,pow_zero,mul_one,le_refl]
  | succ m ih =>
    by_cases hx : |x| ≤ R
    · rw [prob,if_pos hx]
      calc
        (prob R m (x+1)+prob R m (x-1))/2 ≤
          ((pot R (x+1)+pot R (x-1))/2)*(1-1/(R+1)^2)^m := by
            nlinarith [ih (x+1),ih (x-1)]
        _ ≤ ((1-1/(R+1)^2)*pot R x)*(1-1/(R+1)^2)^m :=
          mul_le_mul_of_nonneg_right (pot_step hR hx) (pow_nonneg (rate_nonneg hR) _)
        _ = pot R x*(1-1/(R+1)^2)^(m+1) := by rw [pow_succ]; ring
    · simp only [prob,if_neg hx,pot,zero_mul,le_refl]
lemma prob_exp {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    prob R m 0 ≤ (R+1)^2*Real.exp (-(m:ℝ)/(R+1)^2) := by
  have h1 : 1-1/(R+1)^2 ≤ Real.exp (-1/(R+1)^2) := by
    convert! Real.add_one_le_exp (-(1/(R+1)^2)) using 1 <;> ring
  have hp := pow_le_pow_left₀ (rate_nonneg hR) h1 m
  have he : (Real.exp (-1/(R+1)^2))^m = Real.exp (-(m:ℝ)/(R+1)^2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpot : pot R 0 = (R+1)^2 := by simp [pot,hR]
  rw [he] at hp
  exact (prob_pot hR m 0).trans (by rw [hpot]; exact mul_le_mul_of_nonneg_left hp (sq_nonneg _))
lemma exp_beats (a z : ℝ) (ha : 0 < a) (hz : 0 < z) (hs : 6*a^4 < z) :
    a*Real.exp (-z/a) < 1/z^2 := by
  have hp := Real.pow_div_factorial_le_exp (z/a) (show 0 ≤ z/a by positivity) 3
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hp
  have hsmall : a*z^2 < (z/a)^3/6 := by
    rw [div_pow,div_div]
    apply (lt_div_iff₀ (by positivity : 0 < a^3*6)).mpr
    have h := mul_lt_mul_of_pos_right hs (sq_pos_of_pos hz)
    nlinarith
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv]
  apply (div_lt_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hz)).mpr
  simpa only [one_mul] using hsmall.trans_le hp
lemma eventual_size (C : ℝ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, 6*((C*Real.log (m:ℝ)+1)^2)^4 < m := by
  have ht : Tendsto (fun x : ℝ => (Real.log x)^8/x) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_ofNat,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (8:ℝ) (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  have hs := (ht.const_mul (6*(C+1)^8)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop)
  have hl := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop)
  have hs' : Tendsto (fun m : ℕ => 6*(C+1)^8*((Real.log (m:ℝ))^8/(m:ℝ))) atTop (𝓝 0) := by
    convert! hs using 1 <;> simp only [Function.comp_def,mul_zero]
  filter_upwards [hs'.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    hl.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with m hm hlog hmp
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hmp
  have hlog' : 1 ≤ Real.log (m:ℝ) := by convert! hlog using 1
  have hle : C*Real.log (m:ℝ)+1 ≤ (C+1)*Real.log (m:ℝ) := by nlinarith [hlog']
  have hl0 : 0 ≤ C*Real.log (m:ℝ)+1 := by positivity
  have hpow := pow_le_pow_left₀ hl0 hle 8
  have hm' : 6*(C+1)^8*(Real.log (m:ℝ))^8/(m:ℝ) < 1 := by
    simpa only [mul_div_assoc] using hm
  have hdiv := (div_lt_iff₀ hpos).mp hm'
  calc
    6*((C*Real.log (m:ℝ)+1)^2)^4 = 6*(C*Real.log (m:ℝ)+1)^8 := by ring
    _ ≤ 6*((C+1)*Real.log (m:ℝ))^8 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 6*(C+1)^8*(Real.log (m:ℝ))^8 := by ring
    _ < (m:ℝ) := by simpa only [one_mul] using hdiv
noncomputable def mean {m : ℕ} (F : (Fin m → Bool) → ℝ) : ℝ := (∑ b, F b)/(2:ℝ)^m
lemma mean_succ {m : ℕ} (F : (Fin (m+1) → Bool) → ℝ) :
    mean F = (mean (fun b => F (Fin.cons true b))+mean (fun b => F (Fin.cons false b)))/2 := by
  have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Bool))
    (fun p : Bool × (Fin m → Bool) => F (Fin.cons p.1 p.2)) F (fun p => rfl)
  unfold mean
  rw [← he,Fintype.sum_prod_type,Fintype.sum_bool,pow_succ]
  field_simp <;> ring

noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1
noncomputable def value (R : ℝ) : (m : ℕ) → (Fin m → Bool) → ℝ → ℝ
  | 0,b,x => if |x| ≤ R then 1 else 0
  | m+1,b,x => if |x| ≤ R then value R m (Fin.tail b) (x+sign (b 0)) else 0
lemma value_nonneg (R : ℝ) (m : ℕ) (b : Fin m → Bool) (x : ℝ) : 0 ≤ value R m b x := by
  induction m generalizing x with
  | zero => simp only [value]; split_ifs <;> norm_num
  | succ m ih => simp only [value]; split_ifs; exact ih _ _; rfl
lemma value_cons (R x : ℝ) (m : ℕ) (b0 : Bool) (b : Fin m → Bool) :
    value R (m+1) (Fin.cons b0 b) x = if |x| ≤ R then value R m b (x+sign b0) else 0 := by
  simp only [value,Fin.tail_cons,Fin.cons_zero]
lemma mean_value (R : ℝ) (m : ℕ) (x : ℝ) : mean (fun b : Fin m → Bool => value R m b x) = prob R m x := by
  induction m generalizing x with
  | zero => simp [mean,value,prob]
  | succ m ih =>
    rw [mean_succ]
    by_cases hx : |x| ≤ R
    · simp only [value_cons,if_pos hx,sign,Bool.false_eq_true,if_true,if_false,ih]
      simp only [prob,if_pos hx,sub_eq_add_neg]
    · simp only [value_cons,if_neg hx,mean,Finset.sum_const_zero,zero_div,zero_add,prob,if_neg hx]
noncomputable def pos {m : ℕ} (b : Fin m → Bool) (s : ℕ) : ℝ := ∑ i : Fin m with i.val < s, sign (b i)
lemma pos_zero {m : ℕ} (b : Fin m → Bool) : pos b 0 = 0 := by simp [pos]
lemma pos_cons {m : ℕ} (b0 : Bool) (b : Fin m → Bool) (s : ℕ) :
    pos (Fin.cons b0 b) (s+1) = sign b0+pos b s := by
  simp only [pos,Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    Nat.zero_lt_succ,Nat.add_lt_add_iff_right,if_true]
lemma pos_succ {m : ℕ} (b : Fin (m+1) → Bool) (s : ℕ) :
    pos b (s+1) = sign (b 0)+pos (Fin.tail b) s := by
  have h := pos_cons (b 0) (Fin.tail b) s
  simpa only [Fin.cons_self_tail] using h
lemma value_of_confined {R : ℝ} (m : ℕ) (b : Fin m → Bool) (x : ℝ)
    (h : ∀ s ≤ m, |x+pos b s| ≤ R) : value R m b x = 1 := by
  induction m generalizing x with
  | zero =>
    have hx : |x| ≤ R := by simpa only [pos_zero,add_zero] using h 0 (by omega)
    exact if_pos hx
  | succ m ih =>
    have hx : |x| ≤ R := by simpa only [pos_zero,add_zero] using h 0 (by omega)
    have ht : ∀ s ≤ m, |(x+sign (b 0))+pos (Fin.tail b) s| ≤ R := by
      intro s hs
      have hh := h (s+1) (by omega)
      rw [pos_succ] at hh
      simpa only [add_assoc] using hh
    rw [value,if_pos hx]
    exact ih (Fin.tail b) (x+sign (b 0)) ht

open MeasureTheory Set
open scoped ENNReal
noncomputable def fair : Measure Bool := (1/2 : ENNReal) • (Measure.dirac true+Measure.dirac false)
instance : IsProbabilityMeasure fair where
  measure_univ := by
    rw [fair,Measure.smul_apply,Measure.add_apply]
    simp only [measure_univ,smul_eq_mul]
    norm_num only [one_div,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
lemma fair_single (b : Bool) : fair {b} = (1/2 : ENNReal) := by
  cases b <;> simp [fair,Measure.smul_apply,Measure.add_apply,smul_eq_mul]
noncomputable def bits (m : ℕ) : Measure (Fin m → Bool) := Measure.pi (fun _ => fair)
instance (m : ℕ) : IsProbabilityMeasure (bits m) := by unfold bits; infer_instance
lemma integral_mean {m : ℕ} (F : (Fin m → Bool) → ℝ) :
    (∫ b, F b ∂bits m) = mean F := by
  rw [integral_fintype Integrable.of_finite]
  simp only [bits,measureReal_def,Measure.pi_singleton,fair_single,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,smul_eq_mul]
  rw [← Finset.mul_sum]
  unfold mean
  rw [one_div,inv_pow,div_eq_mul_inv,mul_comm]
noncomputable def step (b : Bool) (j : Fin 2) : ℝ := if j=0 then sign b else -sign b
lemma step_meas : Measurable step := measurable_of_finite _
lemma step_inj : Function.Injective step := by
  intro b c h
  have hh := congrFun h 0
  cases b <;> cases c <;> simp_all [step,sign] <;> norm_num at *
noncomputable def μ : Measure (Fin 2 → ℝ) := fair.map step
instance : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map step_meas.aemeasurable
lemma centered (j : Fin 2) : Integrable (fun x : Fin 2 → ℝ => x j) μ ∧ (∫ x, x j ∂μ) = 0 := by
  have hm : Measurable (fun x : Fin 2 → ℝ => x j) := measurable_pi_apply j
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable step_meas.aemeasurable).mpr Integrable.of_finite,?_⟩
  rw [μ,integral_map step_meas.aemeasurable hm.aestronglyMeasurable,
    integral_fintype Integrable.of_finite,Fintype.sum_bool]
  by_cases hj : j=0 <;> simp [measureReal_def,fair_single,step,sign,hj,smul_eq_mul]
lemma tuple_emb (m : ℕ) : MeasurableEmbedding (fun b : Fin m → Bool => fun i => step (b i)) where
  injective := by intro b c h; funext i; apply step_inj; exact congrFun h i
  measurable := measurable_of_finite _
  measurableSet_image' := by intro s hs; exact ((Set.toFinite s).image _).measurableSet
lemma map_bits (m : ℕ) : (bits m).map (fun b i => step (b i)) = Measure.pi (fun _ : Fin m => μ) := by
  exact Measure.pi_map_pi (fun _ => step_meas.aemeasurable)
noncomputable def hit {m : ℕ} (s : Set (Fin m → Fin 2 → ℝ)) (b : Fin m → Bool) : ℝ := by
  classical
  exact if (fun i => step (b i)) ∈ s then 1 else 0
lemma event_mean (m : ℕ) (s : Set (Fin m → Fin 2 → ℝ)) :
    (Measure.pi (fun _ : Fin m => μ)).real s =
      mean (hit s) := by
  classical
  change ((Measure.pi (fun _ : Fin m => μ)) s).toReal = _
  rw [← map_bits,(tuple_emb m).map_apply]
  change (bits m).real ((fun b : Fin m → Bool => fun i => step (b i)) ⁻¹' s) = _
  have hs : MeasurableSet ((fun b : Fin m → Bool => fun i => step (b i)) ⁻¹' s) := (Set.toFinite _).measurableSet
  rw [← integral_indicator_one hs,integral_mean]
  congr 1

lemma position_step0 {m : ℕ} (b : Fin m → Bool) (s : ℕ) :
    OMA.S_mo_344228.position (fun i => step (b i)) s 0 = pos b s := by simp [OMA.S_mo_344228.position,step,pos]
lemma position_step1 {m : ℕ} (b : Fin m → Bool) (s : ℕ) :
    OMA.S_mo_344228.position (fun i => step (b i)) s 1 = -pos b s := by simp [OMA.S_mo_344228.position,step,pos]
lemma survival_bound {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (k : Fin 2 → ℝ) (hk : ∀ j, k j ≤ R) :
    (Measure.pi (fun _ : Fin m => μ)).real (OMA.S_mo_344228.stays k) ≤ prob R m 0 := by
  classical
  rw [event_mean]
  rw [← mean_value R m 0]
  unfold mean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro b hb
  unfold hit
  by_cases he : (fun i => step (b i)) ∈ OMA.S_mo_344228.stays k
  · have he' : ∀ s : ℕ, 0 < s → s ≤ m → ∀ j : Fin 2,
        OMA.S_mo_344228.position (fun i => step (b i)) s j ≤ k j := he
    have hconf : ∀ s ≤ m, |pos b s| ≤ R := by
      intro s hs
      by_cases hsp : 0 < s
      · have hu := (he' s hsp hs 0).trans (hk 0)
        have hl := (he' s hsp hs 1).trans (hk 1)
        rw [position_step0] at hu
        rw [position_step1] at hl
        exact abs_le.mpr ⟨by linarith,hu⟩
      · have hsz : s=0 := by omega
        subst s
        simpa only [pos_zero,abs_zero] using hR
    have hv := value_of_confined m b 0 (by intro s hs; simpa only [zero_add] using hconf s hs)
    rw [if_pos he,hv]
  · rw [if_neg he]
    exact value_nonneg R m b 0
lemma no_bound : ¬ (∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ m : ℕ, 1 < m → M ≤ m →
    ∃ k : Fin 2 → ℝ, (∀ j, 0 < k j ∧ k j ≤ C*Real.log (m:ℝ)) ∧
      1/(m:ℝ)^2 ≤ (Measure.pi (fun _ : Fin m => μ)).real (OMA.S_mo_344228.stays k)) := by
  rintro ⟨C,hC,M,hM⟩
  obtain ⟨m,hsize,hMm,hm⟩ := ((eventual_size C hC).and
    ((eventually_ge_atTop M).and (eventually_gt_atTop (1:ℕ)))).exists
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  let R := C*Real.log (m:ℝ)
  have hR : 0 ≤ R := mul_nonneg hC.le hlog
  obtain ⟨k,hk,hprob⟩ := hM m hm hMm
  have hup := survival_bound hR m k (fun j => (hk j).2)
  have hpow : 6*((R+1)^2)^4 < (m:ℝ) := hsize
  have he := exp_beats ((R+1)^2) (m:ℝ) (by positivity) hmp hpow
  have hend := hup.trans_lt ((prob_exp hR m).trans_lt he)
  exact (not_lt_of_ge hprob) hend
end W344228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344228.main) := by
  intro h
  exact W344228.no_bound (h 2 (by decide) W344228.μ inferInstance W344228.centered)
