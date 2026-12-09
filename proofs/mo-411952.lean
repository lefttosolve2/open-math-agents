import OMAStatements.S_mo_411952

namespace OMA.S_mo_411952

open Set
open scoped BigOperators

private theorem norm_sum_lt {L : Type*} [NormedField L] [IsUltrametricDist L]
    {s : Finset ℕ} {r : ℝ} (hr : 0 < r) (f : ℕ → L)
    (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (hf _ (by simp)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem norm_le_one_of_base {k L : Type*} [Field k] [NormedField L]
    [Algebra k L] [Algebra.IsAlgebraic k L]
    (hb : ∀ b : k, ‖algebraMap k L b‖ ≤ 1) (x : L) : ‖x‖ ≤ 1 := by
  have : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n => by
      simpa using hb (n : k)
  by_contra! hx
  obtain ⟨p, hp, hroot⟩ := Algebra.IsIntegral.isIntegral (R := k) x
  change Polynomial.aeval x p = 0 at hroot
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul] at hroot
  have hsum : ‖∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i‖ < ‖x‖ ^ p.natDegree := by
    apply norm_sum_lt (by positivity)
    intro i hi
    rw [Algebra.smul_def, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hb _)).trans_lt
      (pow_lt_pow_right₀ hx (Finset.mem_range.mp hi))
  have hneg := eq_neg_of_add_eq_zero_left hroot
  rw [hneg, norm_neg, norm_pow] at hsum
  exact (lt_irrefl _) hsum

private theorem exists_large_scalar {k L : Type*} [Field k] [NormedField L]
    [Algebra k L] [Algebra.IsAlgebraic k L]
    (h : ∃ x : L, x ≠ 0 ∧ ‖x‖ ≠ 1) : ∃ b : k, 1 < ‖algebraMap k L b‖ := by
  by_contra! hb
  obtain ⟨x, hx, hn⟩ := h
  have hupper := norm_le_one_of_base hb x
  have hinv := norm_le_one_of_base hb x⁻¹
  have hmul : ‖x‖ * ‖x⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hx, norm_one]
  apply hn
  apply le_antisymm hupper
  calc
    1 = ‖x‖ * ‖x⁻¹‖ := hmul.symm
    _ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) hinv

private theorem closure_of_bound {k L : Type*} [Field k] [NormedField L]
    [Algebra k L] (K A : IntermediateField k L) {r : ℝ}
    (hr : ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r)
    {b : k} (hb : 1 < ‖algebraMap k L b‖) : (K : Set L) ⊆ closure (A : Set L) := by
  intro z hz
  have hzK : z ∈ K := hz
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  let c := algebraMap k L b
  have hc : 1 < ‖c‖ := hb
  have hc0 : c ≠ 0 := by
    intro h
    exact (not_lt_of_ge zero_le_one) (by simpa [h] using hc)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / ε) hc
  have hcK : c ^ n ∈ K := pow_mem (K.algebraMap_mem b) n
  have hcA : c ^ n ∈ A := pow_mem (A.algebraMap_mem b) n
  obtain ⟨a, ha, he⟩ := hr (c ^ n * z) (K.mul_mem hcK hzK)
  refine ⟨a / c ^ n, A.div_mem ha hcA, ?_⟩
  have heq : z - a / c ^ n = (c ^ n * z - a) / c ^ n := by
    rw [sub_div, mul_comm (c ^ n) z, mul_div_cancel_right₀ _ (pow_ne_zero n hc0)]
  rw [dist_eq_norm, heq, norm_div, norm_pow]
  have hcn : 0 < ‖c‖ ^ n := pow_pos (zero_lt_one.trans hc) _
  exact (div_lt_iff₀ hcn).2 (he.trans_lt (by
    rw [mul_comm ε]
    exact (div_lt_iff₀ hε).1 hn))

end OMA.S_mo_411952

open OMA.S_mo_411952 Set in
theorem OMA.solution : type_of% @OMA.S_mo_411952.main := by
  intro k L _ _ _ _ K A _ _
  let bounds : Set ℝ := {r | ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r}
  change (K ≤ A → bounds = Ici 0) ∧
    (¬ K ≤ A →
      ((∀ x : L, x ≠ 0 → ‖x‖ = 1) → bounds = Ici 1) ∧
      ((∃ x : L, x ≠ 0 ∧ ‖x‖ ≠ 1) →
        (((K : Set L) ⊆ closure (A : Set L) → bounds = Ioi 0) ∧
         (¬ (K : Set L) ⊆ closure (A : Set L) → bounds = ∅))))
  have bounds_nonneg {r : ℝ} (hr : r ∈ bounds) : 0 ≤ r := by
    obtain ⟨a, _, ha⟩ := hr 0 K.zero_mem
    exact (norm_nonneg _).trans ha
  refine ⟨?_, ?_⟩
  · intro hKA
    ext r
    change r ∈ bounds ↔ 0 ≤ r
    exact ⟨bounds_nonneg, fun hr z hz => ⟨z, hKA hz, by simpa using hr⟩⟩
  · intro hKA
    have hfail : ∃ z : L, z ∈ K ∧ z ∉ A := by
      by_contra! h
      exact hKA fun z hz => h z hz
    obtain ⟨z, hz, hzA⟩ := hfail
    have diff_ne {a : L} (ha : a ∈ A) : z - a ≠ 0 :=
      sub_ne_zero.mpr (fun heq => hzA (heq.symm ▸ ha))
    refine ⟨?_, ?_⟩
    · intro ht
      ext r
      change r ∈ bounds ↔ 1 ≤ r
      constructor
      · intro hr
        obtain ⟨a, ha, he⟩ := hr z hz
        rwa [ht _ (diff_ne ha)] at he
      · intro hr x hx
        by_cases hxA : x ∈ A
        · exact ⟨x, hxA, by simpa using zero_le_one.trans hr⟩
        · refine ⟨0, A.zero_mem, ?_⟩
          have hx0 : x ≠ 0 := fun heq => hxA (heq.symm ▸ A.zero_mem)
          simpa [ht _ hx0] using hr
    · intro hnt
      obtain ⟨b, hb⟩ := exists_large_scalar (k := k) hnt
      refine ⟨?_, ?_⟩
      · intro hcl
        ext r
        change r ∈ bounds ↔ 0 < r
        constructor
        · intro hr
          obtain ⟨a, ha, he⟩ := hr z hz
          exact (norm_pos_iff.mpr (diff_ne ha)).trans_le he
        · intro hr x hx
          obtain ⟨a, ha, he⟩ := Metric.mem_closure_iff.1 (hcl hx) r hr
          exact ⟨a, ha, (dist_eq_norm x a ▸ he).le⟩
      · intro hcl
        apply eq_empty_iff_forall_notMem.2
        intro r hr
        exact hcl (closure_of_bound K A hr hb)
