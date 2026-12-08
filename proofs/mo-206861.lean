import OMAStatements.S_mo_206861
import Mathlib

-- Problem: independent symmetric 3-valued random variables in Lp (MathOverflow 206861)
-- Construction: a = w^(-2/(2-p)), q = a^(-p); values -a, 0, a with probabilities q/2, 1-q, q/2,
-- n independent copies on [0,1] via a measurable map pushing Lebesgue measure to the product law.
open MeasureTheory ProbabilityTheory

namespace OMA.P206861

lemma exists_indep (n : ℕ) (ν : Measure (Fin 3)) [IsProbabilityMeasure ν] :
    ∃ X : Fin n → unitInterval → Fin 3, (∀ j, Measurable (X j)) ∧ iIndepFun X volume ∧
      ∀ j, (volume : Measure unitInterval).map (X j) = ν := by
  obtain ⟨F, hF, hmap⟩ := Measure.exists_measurable_map_eq (Measure.pi (fun _ : Fin n => ν))
  have hX : ∀ j, Measurable (fun t => F t j) := fun j => (measurable_pi_apply j).comp hF
  have hmapj : ∀ j, (volume : Measure unitInterval).map (fun t => F t j) = ν := by
    intro j
    have : (fun t => F t j) = (fun x : Fin n → Fin 3 => x j) ∘ F := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply j) hF]
    erw [hmap]
    exact (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq
  refine ⟨fun j t => F t j, hX, ?_, hmapj⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (hX j).aemeasurable)]
  simp only [hmapj]
  exact hmap

noncomputable def nu (q : ℝ) : Measure (Fin 3) :=
  ∑ i : Fin 3, ENNReal.ofReal (if i = 1 then 1 - q else q / 2) • Measure.dirac i

lemma nu_single (q : ℝ) (k : Fin 3) :
    nu q {k} = ENNReal.ofReal (if k = 1 then 1 - q else q / 2) := by
  simp only [nu, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton k), smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Set.indicator, hb]
  · simp

lemma nu_prob (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsProbabilityMeasure (nu q) := by
  constructor
  simp [nu, Fin.sum_univ_three]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf; simp

lemma nu_rev (q : ℝ) : (nu q).map Fin.rev = nu q := by
  rw [Measure.ext_iff_singleton]
  intro k
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton k)]
  have : (Fin.rev ⁻¹' {k} : Set (Fin 3)) = {Fin.rev k} := by ext x; simp [Fin.rev_eq_iff]
  rw [this, nu_single, nu_single]
  fin_cases k <;> simp


def val (a : ℝ) (i : Fin 3) : ℝ := a * (((i : ℕ) : ℝ) - 1)

lemma val_rev (a : ℝ) (i : Fin 3) : val a (Fin.rev i) = - val a i := by
  fin_cases i <;> simp [val] <;> norm_num

lemma lint_val (a q t : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) (ht : 0 < t) :
    ∫⁻ x, ‖val a x‖ₑ ^ t ∂(nu q) = ENNReal.ofReal (q * a ^ t) := by
  rw [lintegral_fintype]
  simp only [nu_single, Fin.sum_univ_three, val]
  norm_num
  have h2 : (if (2 : Fin 3) = 1 then 1 - q else q / 2) = q / 2 := if_neg (by decide)
  rw [h2, Real.enorm_eq_ofReal ha, ENNReal.ofReal_rpow_of_nonneg ha ht.le,
    ENNReal.zero_rpow_of_pos ht, zero_mul, add_zero, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

lemma eLp_val (a q : ℝ) (r : ENNReal) (ha : 0 ≤ a) (hq : 0 ≤ q) (hr0 : r ≠ 0) (hrt : r ≠ ⊤) :
    eLpNorm (val a) r (nu q) = ENNReal.ofReal (q * a ^ r.toReal) ^ (1 / r.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrt,
    lint_val a q _ ha hq (ENNReal.toReal_pos hr0 hrt)]


theorem mainthm : type_of% @OMA.S_mo_206861.main := by
  intro p w hp1 hp2 hw0 hw1 n
  set a : ℝ := w ^ (-2 / (2 - p)) with ha_def
  set q : ℝ := a ^ (-p) with hq_def
  have hexp : -2 / (2 - p) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have ha1 : 1 ≤ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw0 hw1 hexp
  have ha0 : 0 < a := by linarith
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos ha0 _).le
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith)
  have := nu_prob q hq0 hq1
  obtain ⟨X, hXm, hXi, hXmap⟩ := exists_indep n (nu q)
  have hmeasval : Measurable (val a) := measurable_of_finite _
  have hnorm : ∀ j (r : ENNReal), eLpNorm (fun t => val a (X j t)) r volume =
      eLpNorm (val a) r (nu q) := by
    intro j r
    rw [← hXmap j, eLpNorm_map_measure hmeasval.aestronglyMeasurable (hXm j).aemeasurable]
    rfl
  refine ⟨fun j t => val a (X j t), fun j => hmeasval.comp (hXm j),
    hXi.comp (fun _ => val a) (fun _ => hmeasval), ?_, ?_, ?_, ?_⟩
  · intro j
    refine IdentDistrib.mk (hmeasval.comp (hXm j)).aemeasurable
      (hmeasval.comp (hXm j)).neg.aemeasurable ?_
    have e1 : (fun t => val a (X j t)) = val a ∘ X j := rfl
    have e2 : (fun t => -val a (X j t)) = val a ∘ Fin.rev ∘ X j := by
      funext t; simp [val_rev]
    show Measure.map (fun t => val a (X j t)) _ = Measure.map (fun t => -val a (X j t)) _
    rw [e1, e2, ← Measure.map_map hmeasval (hXm j), ← Measure.map_map hmeasval
      ((measurable_of_finite Fin.rev).comp (hXm j)), ← Measure.map_map (measurable_of_finite _) (hXm j),
      hXmap j, nu_rev]
  · intro j
    refine ⟨{-a, 0, a}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_pair (by linarith)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h <;> linarith
    · have hv : ∀ i : Fin 3, val a i ∈ ({-a, 0, a} : Finset ℝ) := by
        intro i; fin_cases i <;> norm_num [val]
      exact fun t => hv _
  · intro j
    rw [hnorm, eLp_val a q _ ha0.le hq0 (by simp; linarith) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith), hq_def, ← Real.rpow_add ha0]
    simp
  · intro j
    rw [hnorm, eLp_val a q _ ha0.le hq0 (by simp) (by simp), hq_def, ← Real.rpow_add ha0]
    have : (2 : ENNReal).toReal = 2 := by simp
    rw [this, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul ha0.le,
      ha_def, ← Real.rpow_mul hw0.le]
    have hne : (2 - p) ≠ 0 := by linarith
    have hx : -2 / (2 - p) * ((-p + 2) * (1 / 2)) = -1 := by field_simp; ring
    rw [hx, Real.rpow_neg_one, one_div]

end OMA.P206861

theorem OMA.solution : type_of% @OMA.S_mo_206861.main := OMA.P206861.mainthm
