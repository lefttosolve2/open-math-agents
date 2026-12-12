import OMAStatements.S_mo_299216

open MeasureTheory
open scoped BigOperators

namespace OMA.P_mo_299216

private lemma add_lt_of_ratio_lt {T V t v : ℝ}
    (hT : 0 < T) (hV : 0 < V) (ht : 0 < t) (hv : 0 < v)
    (h : t / v < 3 * T / (2 * V)) :
    (T + t) ^ 2 / (V + v) ^ 3 < T ^ 2 / V ^ 3 := by
  have h1 : 2 * t * V < 3 * T * v := by
    have := (div_lt_div_iff₀ hv (by positivity : (0 : ℝ) < 2 * V)).mp h
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 : (T + t) * V < T * V + (3 / 2) * T * v := by linarith
  have hsq : ((T + t) * V) ^ 2 < (T * V + (3 / 2) * T * v) ^ 2 := by
    nlinarith [mul_pos (add_pos hT ht) hV]
  have hsqV : ((T + t) * V) ^ 2 * V < (T * V + (3 / 2) * T * v) ^ 2 * V := by
    nlinarith
  have hkey : (T * V + (3 / 2) * T * v) ^ 2 * V < T ^ 2 * (V + v) ^ 3 := by
    have hpos1 : 0 < T ^ 2 * v ^ 2 * V := by positivity
    have hpos2 : 0 < T ^ 2 * v ^ 3 := by positivity
    nlinarith
  nlinarith

private lemma sub_lt_of_ratio_ge {T V t v : ℝ}
    (hT : 0 < T) (hV : 0 < V) (hv : 0 < v)
    (hTt : t < T) (hVv : v < V)
    (h : 3 * T / (2 * V) ≤ t / v) :
    (T - t) ^ 2 / (V - v) ^ 3 < T ^ 2 / V ^ 3 := by
  have h1 : 3 * T * v ≤ 2 * t * V := by
    have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * V) hv).mp h
    linarith
  have h3v : 3 * v < 2 * V := by nlinarith
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (V - v) ^ 3) (by positivity)]
  have hdiff : (T - t) * V ≤ T * V - (3 / 2) * T * v := by linarith
  have hsq : ((T - t) * V) ^ 2 ≤ (T * V - (3 / 2) * T * v) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hTt) hV]
  have hkey : (T * V - (3 / 2) * T * v) ^ 2 * V < T ^ 2 * (V - v) ^ 3 := by
    have h4 : 0 < T ^ 2 * v ^ 2 * (3 * V - 4 * v) := by
      have : 0 < 3 * V - 4 * v := by linarith
      positivity
    nlinarith
  have hsqV : ((T - t) * V) ^ 2 * V ≤ (T * V - (3 / 2) * T * v) ^ 2 * V := by
    nlinarith
  nlinarith

end OMA.P_mo_299216

theorem OMA.solution : type_of% @OMA.S_mo_299216.main := by
  constructor
  · intro ι _ _ variance third hv ht
    classical
    let S : Finset (Finset ι) := Finset.univ.filter Finset.Nonempty
    have hS : S.Nonempty := by
      refine ⟨{Classical.arbitrary ι}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _⟩⟩
    obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image S (OMA.S_mo_299216.momentScore variance third) hS
    have hA_ne : A.Nonempty := (Finset.mem_filter.mp hA_mem).2
    have hT : 0 < ∑ j ∈ A, third j := Finset.sum_pos (fun j _ => ht j) hA_ne
    have hV : 0 < ∑ j ∈ A, variance j := Finset.sum_pos (fun j _ => hv j) hA_ne
    refine ⟨A, hA_ne, fun B hB => hA_min B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩), fun i => ?_⟩
    constructor
    · intro hiA
      by_cases hsingle : A = {i}
      · subst hsingle
        simp only [Finset.sum_singleton]
        rw [div_lt_div_iff₀ (hv i) (mul_pos two_pos (hv i))]
        nlinarith [ht i, hv i]
      · by_contra hge
        push Not at hge
        have hB_ne : (A.erase i).Nonempty := by
          obtain ⟨j, hjA, hji⟩ : ∃ j ∈ A, j ≠ i := by
            by_contra hall
            push Not at hall
            apply hsingle
            ext x
            exact ⟨fun hx => Finset.mem_singleton.mpr (hall x hx), fun hx => (Finset.mem_singleton.mp hx) ▸ hiA⟩
          exact ⟨j, Finset.mem_erase.mpr ⟨hji, hjA⟩⟩
        have hsum_t : ∑ j ∈ A.erase i, third j = (∑ j ∈ A, third j) - third i := by
          rw [Finset.sum_erase_eq_sub hiA]
        have hsum_v : ∑ j ∈ A.erase i, variance j = (∑ j ∈ A, variance j) - variance i := by
          rw [Finset.sum_erase_eq_sub hiA]
        have hTt : third i < ∑ j ∈ A, third j := by
          have := Finset.sum_pos (fun j _ => ht j) hB_ne
          linarith
        have hVv : variance i < ∑ j ∈ A, variance j := by
          have := Finset.sum_pos (fun j _ => hv j) hB_ne
          linarith
        have hlt : OMA.S_mo_299216.momentScore variance third (A.erase i) <
            OMA.S_mo_299216.momentScore variance third A := by
          unfold OMA.S_mo_299216.momentScore
          rw [hsum_t, hsum_v]
          exact OMA.P_mo_299216.sub_lt_of_ratio_ge hT hV (hv i) hTt hVv hge
        have hle := hA_min (A.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_ne⟩)
        linarith
    · intro hlt
      by_contra hiA
      have hB_ne : (insert i A).Nonempty := Finset.insert_nonempty i A
      have hsum_t : ∑ j ∈ insert i A, third j = (∑ j ∈ A, third j) + third i := by
        rw [Finset.sum_insert hiA, add_comm]
      have hsum_v : ∑ j ∈ insert i A, variance j = (∑ j ∈ A, variance j) + variance i := by
        rw [Finset.sum_insert hiA, add_comm]
      have hsc : OMA.S_mo_299216.momentScore variance third (insert i A) <
          OMA.S_mo_299216.momentScore variance third A := by
        unfold OMA.S_mo_299216.momentScore
        rw [hsum_t, hsum_v]
        exact OMA.P_mo_299216.add_lt_of_ratio_lt hT hV (ht i) (hv i) hlt
      have hle := hA_min (insert i A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_ne⟩)
      linarith
  · intro μ _ F G ε hF hG hε z
    rw [← integral_sub (hF z) (hG z)]
    calc |(∫ y, (F (z - y) - G (z - y)) ∂μ)|
        ≤ ∫ y, |F (z - y) - G (z - y)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, ε ∂μ := integral_mono ((hF z).sub (hG z)).abs (integrable_const ε) (fun y => hε (z - y))
      _ = ε := by simp
