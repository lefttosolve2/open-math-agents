import OMAStatements.S_arxiv_2406_17619

namespace OMA.X_arxiv_2406_17619

open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2406_17619

lemma endpoint_preimage_succ {S : ℕ → ℝ} (hS : Monotone S) (i : ℕ) :
    endpoint S ⁻¹' {i + 1} = Ico (S i) (S (i + 1)) := by
  classical
  ext x
  change endpoint S x = i + 1 ↔ x ∈ Ico (S i) (S (i + 1))
  unfold endpoint
  split_ifs with hx
  · rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
    constructor
    · exact And.left
    · intro hi
      refine ⟨hi, fun j hj hjx => ?_⟩
      exact (hjx.2.trans_le (hS hj)).not_ge hi.1
  · simpa using fun hi : x ∈ Ico (S i) (S (i + 1)) => hx ⟨i, hi⟩

lemma endpoint_preimage_zero (S : ℕ → ℝ) :
    endpoint S ⁻¹' {0} = (⋃ i : ℕ, Ico (S i) (S (i + 1)))ᶜ := by
  classical
  ext x
  change endpoint S x = 0 ↔ x ∉ ⋃ i : ℕ, Ico (S i) (S (i + 1))
  simp only [Set.mem_iUnion]
  unfold endpoint
  split_ifs with hx
  · exact iff_of_false not_false (fun h => h hx)
  · exact iff_of_true rfl hx

lemma measurable_endpoint {S : ℕ → ℝ} (hS : Monotone S) : Measurable (endpoint S) := by
  have hpre (i : ℕ) : MeasurableSet (endpoint S ⁻¹' {i}) := by
    cases i with
    | zero =>
      rw [endpoint_preimage_zero]
      exact (MeasurableSet.iUnion fun _ => measurableSet_Ico).compl
    | succ i =>
      rw [endpoint_preimage_succ hS]
      exact measurableSet_Ico
  intro A _
  have heq : endpoint S ⁻¹' A = ⋃ i : A, endpoint S ⁻¹' {(i : ℕ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨⟨endpoint S x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi.symm ▸ i.property⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i => hpre i

lemma tail_rec (ψ : ℕ → ℝ) {T i : ℕ} (hi : i + 1 ≤ T) :
    tailMass ψ T i = (1 - ψ (i + 1)) * tailMass ψ T (i + 1) := by
  unfold tailMass
  rw [← Finset.prod_Ioc_consecutive (fun i => 1 - ψ i) (Nat.le_succ i) hi,
    Nat.Ioc_succ_singleton, Finset.prod_singleton]

lemma tail_pos {ψ : ℕ → ℝ} {T i : ℕ} (hi : 0 < i)
    (hψ : ∀ j, 1 < j → j ≤ T → 0 < ψ j ∧ ψ j < 1) : 0 < tailMass ψ T i := by
  apply Finset.prod_pos
  intro j hj
  have hj' := Finset.mem_Ioc.mp hj
  exact sub_pos.mpr (hψ j (by omega) hj'.2).2

lemma tail_mass_mono {ψ : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hfirst : ψ 1 = 1)
    (hψ : ∀ j, 1 < j → j ≤ T → 0 < ψ j ∧ ψ j < 1) :
    tailMass ψ T 0 = 0 ∧ Monotone (tailMass ψ T) := by
  have hz : tailMass ψ T 0 = 0 := by
    rw [tail_rec ψ hT, hfirst, sub_self, zero_mul]
  refine ⟨hz, monotone_nat_of_le_succ fun i => ?_⟩
  rcases i with rfl | i
  · rw [hz]
    exact (tail_pos (by omega) hψ).le
  · by_cases hi : i + 2 ≤ T
    · have hp := hψ (i + 2) (by omega) hi
      rw [tail_rec ψ hi]
      exact mul_le_of_le_one_left (tail_pos (by omega) hψ).le (by linarith)
    · unfold tailMass
      rw [Finset.Ioc_eq_empty_of_le (by omega : T ≤ i + 1),
        Finset.Ioc_eq_empty_of_le (by omega : T ≤ i + 1 + 1)]

end OMA.X_arxiv_2406_17619

open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2406_17619 OMA.X_arxiv_2406_17619

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT hm ψ hfirst hψ U hU hind hlaw
  obtain ⟨hz, hmono⟩ := tail_mass_mono (by omega : 1 ≤ T) hfirst hψ
  refine ⟨hind.comp (fun _ => endpoint (tailMass ψ T)) (fun _ => measurable_endpoint hmono), ?_⟩
  intro e v hv hvt
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have he := e.1.property
  have hi : i + 1 ≤ T := by omega
  have hpos : 0 < tailMass ψ T (e.1.val - 1) := tail_pos (by omega) hψ
  have hsub : Ico (tailMass ψ T i) (tailMass ψ T (i + 1)) ⊆
      Ico 0 (tailMass ψ T (e.1.val - 1)) := by
    apply Set.Ico_subset_Ico
    · rw [← hz]
      exact hmono (Nat.zero_le _)
    · exact hmono (by omega)
  rw [Set.preimage_comp, endpoint_preimage_succ hmono,
    ← Measure.map_apply (hU e) measurableSet_Ico, hlaw,
    ProbabilityTheory.cond_apply measurableSet_Ico, Set.inter_eq_right.mpr hsub,
    Real.volume_Ico, Real.volume_Ico, sub_zero, mul_comm,
    ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpos]
  congr 2
  rw [tail_rec ψ hi]
  ring
