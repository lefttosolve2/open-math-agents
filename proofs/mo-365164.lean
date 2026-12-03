import OMAStatements.S_mo_365164
import Mathlib

namespace OMA.MO365164
open MeasureTheory

abbrev box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)

noncomputable def E {d : ℕ} (z : Fin d → ℤ) (k : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ))

noncomputable def s {d : ℕ} (k : Fin d → ℝ) : ℝ := 2 * ∑ j, Real.cos (k j)

lemma E_cont {d : ℕ} (z : Fin d → ℤ) : Continuous (E z) := by
  unfold E; fun_prop

lemma s_cont {d : ℕ} : Continuous (s (d := d)) := by
  unfold s; fun_prop

lemma norm_E {d : ℕ} (z : Fin d → ℤ) (k : Fin d → ℝ) : ‖E z k‖ = 1 := by
  unfold E
  have h : (∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) = ((∑ j, k j * (z j : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma abs_s_le {d : ℕ} (k : Fin d → ℝ) : |s k| ≤ 2 * d := by
  unfold s
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : |∑ j, Real.cos (k j)| ≤ ∑ _j : Fin d, (1:ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _)
  simp at h
  linarith

lemma integrable_of_cont {d : ℕ} (f : (Fin d → ℝ) → ℂ) (hf : Continuous f) :
    Integrable f (volume.restrict (box d)) :=
  hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

lemma base {d : ℕ} (z : Fin d → ℤ) (j0 : Fin d) (h : z j0 ≠ 0) :
    ∫ k in box d, E z k = 0 := by
  have hE : ∀ k : Fin d → ℝ,
      E z k = ∏ j, Complex.exp (Complex.I * (z j : ℂ) * (k j : ℂ)) := by
    intro k
    unfold E
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring_nf
  simp_rw [hE]
  have hm : (volume : Measure (Fin d → ℝ)).restrict (box d) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  rw [hm, integral_fintype_prod_eq_prod
    (fun j (t : ℝ) => Complex.exp (Complex.I * (z j : ℂ) * (t : ℂ)))]
  apply Finset.prod_eq_zero (Finset.mem_univ j0)
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [integral_exp_mul_complex (by simp [h, Complex.I_ne_zero])]
  have h2 : Complex.exp (Complex.I * (z j0 : ℂ) * (Real.pi : ℂ)) =
      Complex.exp (Complex.I * (z j0 : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨z j0, by push_cast; ring⟩
  rw [h2, sub_self, zero_div]

lemma E_add {d : ℕ} (z w : Fin d → ℤ) (k : Fin d → ℝ) : E (z + w) k = E z k * E w k := by
  unfold E
  rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; push_cast; ring

lemma E_single {d : ℕ} (j : Fin d) (c : ℤ) (k : Fin d → ℝ) :
    E (Pi.single j c) k = Complex.exp (Complex.I * ((k j : ℂ) * (c : ℂ))) := by
  unfold E
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

lemma E_mul_cos {d : ℕ} (z : Fin d → ℤ) (k : Fin d → ℝ) (j : Fin d) :
    E z k * ((2 * Real.cos (k j) : ℝ) : ℂ)
      = E (z + Pi.single j 1) k + E (z - Pi.single j 1) k := by
  have hneg : z - Pi.single j 1 = z + Pi.single j (-1) := by
    rw [sub_eq_add_neg, Pi.single_neg]
  rw [hneg, E_add, E_add, E_single, E_single]
  have hc : ((2 * Real.cos (k j) : ℝ) : ℂ)
      = Complex.exp (Complex.I * ((k j : ℂ) * ((1:ℤ) : ℂ)))
        + Complex.exp (Complex.I * ((k j : ℂ) * ((-1:ℤ) : ℂ))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    have e1 : Complex.I * ((k j : ℂ) * ((1:ℤ) : ℂ)) = (k j : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : Complex.I * ((k j : ℂ) * ((-1:ℤ) : ℂ)) = -(k j : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, e2]
    push_cast
    ring
  rw [hc]; ring

lemma step {d : ℕ} : ∀ (n : ℕ) (z : Fin d → ℤ), (∃ j, (n : ℤ) < |z j|) →
    ∫ k in box d, E z k * ((s k : ℝ) : ℂ) ^ n = 0 := by
  intro n
  induction n with
  | zero =>
    rintro z ⟨j, hj⟩
    simp only [pow_zero, mul_one]
    exact base z j (by intro h; simp [h] at hj)
  | succ n ih =>
    rintro z ⟨j0, hj0⟩
    have key : ∀ k : Fin d → ℝ, E z k * ((s k : ℝ) : ℂ) ^ (n + 1)
        = ∑ j, (E (z + Pi.single j 1) k * ((s k : ℝ) : ℂ) ^ n
          + E (z - Pi.single j 1) k * ((s k : ℝ) : ℂ) ^ n) := by
      intro k
      have hs : ((s k : ℝ) : ℂ) = ∑ j, ((2 * Real.cos (k j) : ℝ) : ℂ) := by
        unfold s; rw [Finset.mul_sum]; push_cast; rfl
      have h1 : E z k * ((s k : ℝ) : ℂ)
          = ∑ j, (E (z + Pi.single j 1) k + E (z - Pi.single j 1) k) := by
        rw [hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => E_mul_cos z k j
      rw [pow_succ', ← mul_assoc, h1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
    have hex : ∀ (j : Fin d) (c : ℤ), |c| ≤ 1 → ∃ j1, (n : ℤ) < |(z + Pi.single j c : Fin d → ℤ) j1| := by
      intro j c hc
      refine ⟨j0, ?_⟩
      have hb : |(Pi.single j c : Fin d → ℤ) j0| ≤ 1 := by
        by_cases h : j0 = j
        · subst h; simpa using hc
        · simp [Pi.single_eq_of_ne h]
      simp only [Pi.add_apply]
      push_cast at hj0
      rw [lt_abs] at hj0 ⊢
      rw [abs_le] at hb
      omega
    have hi : ∀ w : Fin d → ℤ,
        Integrable (fun k => E w k * ((s k : ℝ) : ℂ) ^ n) (volume.restrict (box d)) := by
      intro w
      apply integrable_of_cont
      have := E_cont w
      have := s_cont (d := d)
      fun_prop
    simp_rw [key]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro j _
      rw [integral_add (hi _) (hi _), ih _ (hex j 1 (by simp))]
      have hneg : z - Pi.single j 1 = z + Pi.single j (-1) := by
        rw [sub_eq_add_neg, Pi.single_neg]
      rw [hneg, ih _ (hex j (-1) (by simp)), add_zero]
    · intro j _
      exact (hi _).add (hi _)

lemma vol_box (d : ℕ) : volume.real (box d) = (2 * Real.pi) ^ d := by
  have hb : box d = Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := Set.pi_univ_Icc _ _
  rw [Measure.real, hb, Real.volume_Icc_pi_toReal (fun _ => by linarith [Real.pi_pos])]
  simp [Finset.prod_const]
  ring_nf

lemma main_bound {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ)
    (hN : ∀ n < N, ∃ j, (n : ℤ) < |z j|) :
    ‖OMA.S_mo_365164.G d p z‖ ≤ (1 / p) * ((2 * d) / (2 * d + p)) ^ N := by
  set A : ℝ := 2 * d + p with hA
  have hApos : 0 < A := by positivity
  set c : ℝ := (2 * Real.pi) ^ d with hc
  have hcpos : 0 < c := by positivity
  have hgam : ∀ k : Fin d → ℝ, OMA.S_mo_365164.gam k + p = A - s k := by
    intro k
    unfold OMA.S_mo_365164.gam s
    rw [hA]
    simp [Finset.sum_sub_distrib]
    ring
  have hlow : ∀ k : Fin d → ℝ, p ≤ A - s k := by
    intro k
    have := abs_s_le k
    rw [abs_le] at this
    rw [hA]; linarith
  have hid : ∀ k : Fin d → ℝ,
      E z k / ((OMA.S_mo_365164.gam k + p : ℝ) : ℂ) / ((c : ℝ) : ℂ)
      = (∑ n ∈ Finset.range N,
            ((1 / (A ^ (n + 1) * c) : ℝ) : ℂ) * (E z k * ((s k : ℝ) : ℂ) ^ n))
        + E z k * (((s k / A) ^ N / (A - s k) / c : ℝ) : ℂ) := by
    intro k
    rw [hgam]
    have h1 : A - s k ≠ 0 := by have := hlow k; intro h; linarith
    have hgeo : 1 / (A - s k)
        = (∑ n ∈ Finset.range N, s k ^ n / A ^ (n + 1)) + (s k / A) ^ N / (A - s k) := by
      have h0 := mul_neg_geom_sum (s k / A) N
      have e1 : (∑ n ∈ Finset.range N, s k ^ n / A ^ (n + 1))
          = (∑ n ∈ Finset.range N, (s k / A) ^ n) / A := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [div_pow, pow_succ]; field_simp
      have h4 : (A - s k) * (∑ n ∈ Finset.range N, (s k / A) ^ n)
          = A * (1 - (s k / A) ^ N) := by
        rw [← h0]; field_simp
      have h3 : (∑ n ∈ Finset.range N, (s k / A) ^ n) / A
          = (1 - (s k / A) ^ N) / (A - s k) := by
        rw [div_eq_div_iff hApos.ne' h1]
        linear_combination h4
      rw [e1, h3]; ring
    calc E z k / ((A - s k : ℝ) : ℂ) / ((c : ℝ) : ℂ)
        = E z k * (((1 / (A - s k)) / c : ℝ) : ℂ) := by
          rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]; ring
      _ = E z k * ((((∑ n ∈ Finset.range N, s k ^ n / A ^ (n + 1))
            + (s k / A) ^ N / (A - s k)) / c : ℝ) : ℂ) := by rw [hgeo]
      _ = _ := by
          rw [add_div, Complex.ofReal_add, mul_add, Finset.sum_div, Complex.ofReal_sum,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          push_cast; ring
  have hG : OMA.S_mo_365164.G d p z
      = ∫ k in box d, E z k / ((OMA.S_mo_365164.gam k + p : ℝ) : ℂ) / ((c : ℝ) : ℂ) := rfl
  rw [hG]
  simp_rw [hid]
  have hi1 : ∀ n : ℕ, Integrable
      (fun k => ((1 / (A ^ (n + 1) * c) : ℝ) : ℂ) * (E z k * ((s k : ℝ) : ℂ) ^ n))
      (volume.restrict (box d)) := by
    intro n
    apply integrable_of_cont
    have := E_cont z
    have := s_cont (d := d)
    fun_prop
  have hbound : ∀ k : Fin d → ℝ,
      ‖E z k * (((s k / A) ^ N / (A - s k) / c : ℝ) : ℂ)‖ ≤ ((2 * d) / A) ^ N / p / c := by
    intro k
    have hpos : 0 < A - s k := lt_of_lt_of_le hp (hlow k)
    rw [norm_mul, norm_E, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_div,
      abs_pow, abs_div, abs_of_pos hcpos, abs_of_pos hApos, abs_of_pos hpos]
    gcongr
    · exact abs_s_le k
    · exact hlow k
  have hi2 : Integrable (fun k => E z k * (((s k / A) ^ N / (A - s k) / c : ℝ) : ℂ))
      (volume.restrict (box d)) := by
    have h := integrable_of_cont (d := d) (fun k => ∑ n ∈ Finset.range N,
            ((1 / (A ^ (n + 1) * c) : ℝ) : ℂ) * (E z k * ((s k : ℝ) : ℂ) ^ n)) (by
      have := E_cont z
      have := s_cont (d := d)
      fun_prop)
    have h' := integrable_of_cont (d := d)
      (fun k => E z k / ((OMA.S_mo_365164.gam k + p : ℝ) : ℂ) / ((c : ℝ) : ℂ)) (by
        have hcont : Continuous (fun k : Fin d → ℝ => ((A - s k : ℝ) : ℂ)) := by
          have := s_cont (d := d)
          fun_prop
        have hne : ∀ k : Fin d → ℝ, ((A - s k : ℝ) : ℂ) ≠ 0 := by
          intro k
          have := lt_of_lt_of_le hp (hlow k)
          exact_mod_cast this.ne'
        simp_rw [hgam]
        exact ((E_cont z).div hcont hne).div_const _)
    have := h'.sub h
    refine this.congr (Filter.Eventually.of_forall fun k => ?_)
    simp only [Pi.sub_apply]
    rw [hid k]; ring
  rw [integral_add (integrable_finsetSum _ fun n _ => hi1 n) hi2,
    integral_finsetSum _ fun n _ => hi1 n]
  have hz : ∑ n ∈ Finset.range N, ∫ k in box d,
      ((1 / (A ^ (n + 1) * c) : ℝ) : ℂ) * (E z k * ((s k : ℝ) : ℂ) ^ n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [integral_const_mul, step n z (hN n (Finset.mem_range.mp hn)), mul_zero]
  rw [hz, zero_add]
  have hfin : volume (box d) < ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const hfin fun k _ => hbound k).trans ?_
  rw [vol_box, ← hc]
  apply le_of_eq
  field_simp

lemma G_im {d : ℕ} (p : ℝ) (z : Fin d → ℤ) : (OMA.S_mo_365164.G d p z).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold OMA.S_mo_365164.G
  rw [← integral_conj]
  have hpre : (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ)) ⁻¹' box d = box d := by
    ext k
    simp only [box, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, Pi.neg_apply,
      forall_true_left]
    constructor <;> intro h j <;> have := h j <;> constructor <;> linarith
  have hmp : MeasurePreserving (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ)) volume volume :=
    Measure.measurePreserving_neg volume
  have key := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding
    (fun k : Fin d → ℝ =>
      Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ))
        / ((OMA.S_mo_365164.gam k + p : ℝ) : ℂ) / (((2 * Real.pi) ^ d : ℝ) : ℂ)) (box d)
  rw [hpre] at key
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hg : OMA.S_mo_365164.gam (-k) = OMA.S_mo_365164.gam k := by
    unfold OMA.S_mo_365164.gam; simp
  simp only [hg, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    map_sum, map_intCast, Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
    mul_neg]

end OMA.MO365164

theorem OMA.solution : type_of% @OMA.S_mo_365164.main := by
  intro d p hp
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hρ : (1:ℝ) < (2 * d + 2 + p) / (2 * d + 2) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  refine ⟨1 / p, Real.log ((2 * d + 2 + p) / (2 * d + 2)), by positivity, Real.log_pos hρ, ?_⟩
  intro x y
  set z := x - y with hz
  set α := Real.log ((2 * d + 2 + p) / (2 * d + 2)) with hα
  have hαpos : 0 < α := Real.log_pos hρ
  set N : ℕ := Finset.univ.sup (fun j => (z j).natAbs) with hNdef
  have hN : ∀ n < N, ∃ j, (n : ℤ) < |z j| := by
    intro n hn
    rw [hNdef, Finset.lt_sup_iff] at hn
    obtain ⟨j, _, hj⟩ := hn
    refine ⟨j, ?_⟩
    rw [← Int.natCast_natAbs]
    exact_mod_cast hj
  have hnorm : ‖z‖ ≤ N := by
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
    intro j
    have h1 : (z j).natAbs ≤ N := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ j)
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h1
  have hb := OMA.MO365164.main_bound p hp z N hN
  have h1 : ((2 * d) / (2 * d + p) : ℝ) ≤ Real.exp (-α) := by
    rw [hα, Real.exp_neg, Real.exp_log (by positivity), inv_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : ((2 * d) / (2 * d + p) : ℝ) ^ N ≤ Real.exp (-α * ‖z‖) := by
    calc ((2 * d) / (2 * d + p) : ℝ) ^ N ≤ Real.exp (-α) ^ N :=
          pow_le_pow_left₀ (by positivity) h1 N
      _ = Real.exp (N * -α) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-α * ‖z‖) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  have h3 : ‖OMA.S_mo_365164.G d p z‖ ≤ 1 / p * Real.exp (-α * ‖z‖) :=
    hb.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine ⟨OMA.MO365164.G_im p z, h3, h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply Real.exp_le_exp.mpr
  have := norm_nonneg z
  nlinarith
