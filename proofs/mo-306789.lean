import OMAStatements.S_mo_306789
import Mathlib

open OMA.S_mo_306789 MeasureTheory ProbabilityTheory

lemma hoeff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (Y : Fin n → Ω → ℝ) (hind : iIndepFun Y P) (hmeas : ∀ i, AEMeasurable (Y i) P)
    (a L μ0 : ℝ) (hL : 0 < L) (hb : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc a (a + L))
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ0) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i, (Y i ω - μ0)} ≤ Real.exp (-(2 * t ^ 2 / (n * L ^ 2))) := by
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω => Y i ω - μ0) ((‖(a + L) - a‖₊ / 2) ^ 2) P := by
    intro i _
    have := hasSubgaussianMGF_of_mem_Icc (hmeas i) (hb i)
    rwa [hmean i] at this
  have hind' : iIndepFun (fun i ω => Y i ω - μ0) P :=
    hind.comp (fun _ v => v - μ0) (fun _ => measurable_id.sub_const _)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' hsub ht
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm,
    add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hL]
  push_cast
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_306789.main := by
  intro d a b
  set L : ℝ := max (b - a) 1 with hL
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbL : b ≤ a + L := by have := le_max_left (b - a) 1; linarith
  refine ⟨2 * d, 2 / ((d + 1) ^ 2 * L ^ 2), by positivity, ?_⟩
  intro Ω _ P _ X hX n hn x hind hid ε hε
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set m : Fin d → ℝ := fun j => ∫ ω', X ω' j ∂P with hm
  set δ : ℝ := ε / (d + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hS : MeasurableSet {v : Fin d → ℝ | ∀ j, v j ∈ Set.Icc a b} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Icc
  have hxb : ∀ i, ∀ᵐ ω ∂P, ∀ j, x i ω j ∈ Set.Icc a b := fun i =>
    (hid i).symm.ae_mem_snd hS hX
  have hxm : ∀ i, AEMeasurable (x i) P := fun i => (hid i).aemeasurable_fst
  have hxint : ∀ i j, ∫ ω, x i ω j ∂P = m j := fun i j =>
    ((hid i).comp (measurable_pi_apply j)).integral_eq
  set E : ℝ := Real.exp (-(2 / ((d + 1) ^ 2 * L ^ 2) * n * ε ^ 2)) with hE
  have hexp : -(2 * (n * δ) ^ 2 / (n * L ^ 2)) = -(2 / ((d + 1) ^ 2 * L ^ 2) * n * ε ^ 2) := by
    rw [hδ]; field_simp
  set A : Fin d → Set Ω := fun j => {ω | n * δ ≤ ∑ i, (x i ω j - m j)} with hA
  set B : Fin d → Set Ω := fun j => {ω | n * δ ≤ ∑ i, (-x i ω j - -m j)} with hB
  have hAb : ∀ j, P.real (A j) ≤ E := by
    intro j
    have := hoeff (fun i ω => x i ω j)
      (hind.comp (fun _ v => v j) (fun _ => measurable_pi_apply j))
      (fun i => (measurable_pi_apply j).comp_aemeasurable (hxm i)) a L (m j) hLpos
      (fun i => by filter_upwards [hxb i] with ω hω using ⟨(hω j).1, (hω j).2.trans hbL⟩)
      (fun i => hxint i j) (n * δ) (by positivity)
    rw [hexp] at this
    exact this
  have hBb : ∀ j, P.real (B j) ≤ E := by
    intro j
    have := hoeff (fun i ω => -x i ω j)
      (hind.comp (fun _ v => -v j) (fun _ => (measurable_pi_apply j).neg))
      (fun i => ((measurable_pi_apply j).comp_aemeasurable (hxm i)).neg) (-a - L) L (-m j) hLpos
      (fun i => by
        filter_upwards [hxb i] with ω hω
        constructor <;> linarith [(hω j).1, (hω j).2])
      (fun i => by rw [integral_neg]; exact congrArg _ (hxint i j)) (n * δ) (by positivity)
    rw [hexp] at this
    exact this
  have hsub : {ω | ε ≤ l1norm (fun j => (1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P)} ⊆
      ⋃ j, (A j ∪ B j) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, l1norm] at hω
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, hA, hB, Set.mem_ofPred_eq,
      not_le] at hno
    have hlt : ∀ j, |(1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P| < δ := by
      intro j
      obtain ⟨h1, h2⟩ := hno j
      have e1 : ∑ i, (x i ω j - m j) = n * ((1 / (n : ℝ)) * ∑ i, x i ω j - m j) := by
        rw [Finset.sum_sub_distrib]; simp; field_simp
      have e2 : ∑ i, (-x i ω j - -m j) = -(n * ((1 / (n : ℝ)) * ∑ i, x i ω j - m j)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; simp; field_simp; ring
      rw [e1] at h1; rw [e2] at h2
      rw [abs_lt]
      constructor
      · nlinarith
      · nlinarith
    have hsum : ∑ j, |(1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P| ≤ ∑ _j : Fin d, δ :=
      Finset.sum_le_sum fun j _ => (hlt j).le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have : (d : ℝ) * δ < ε := by
      rw [hδ, mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  calc P.real {ω | ε ≤ l1norm (fun j => (1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P)}
      ≤ P.real (⋃ j, (A j ∪ B j)) := measureReal_mono hsub
    _ ≤ ∑ j, P.real (A j ∪ B j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin d, (E + E) :=
        Finset.sum_le_sum fun j _ => (measureReal_union_le _ _).trans (add_le_add (hAb j) (hBb j))
    _ = 2 * d * E := by simp; ring
