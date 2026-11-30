import OMAStatements.S_arxiv_1804_10183

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace OMA.P_arxiv_1804_10183

private lemma map_vec_eq_pi {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : ℕ → Ω → ℤ} (hmeas : ∀ i, Measurable (x i)) (hind : iIndepFun x μ)
    (hident : ∀ i, IdentDistrib (x i) (x 0) μ μ) {ι : Type} [Fintype ι]
    (σ : ι → ℕ) (hσ : Function.Injective σ) :
    Measure.map (fun ω (i : ι) => x (σ i) ω) μ =
      Measure.pi (fun _ : ι => Measure.map (x 0) μ) := by
  have hind' : iIndepFun (fun i : ι => x (σ i)) μ := hind.precomp hσ
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i : ι => (hmeas (σ i)).aemeasurable)).mp hind'
  rw [hmap]
  congr 1
  funext i
  exact (hident (σ i)).map_eq

end OMA.P_arxiv_1804_10183

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main := by
  intro Ω _ μ _ x hmeas hind hident j n hjn
  dsimp only
  let E_pos : Set (Fin j → ℤ) := {a | ∀ k : Fin j, 0 ≤ OMA.S_arxiv_1804_10183.prefixSum a k}
  let E_neg : Set (Fin (n - j) → ℤ) := {a | ∀ k : Fin (n - j), OMA.S_arxiv_1804_10183.prefixSum a k < 0}
  have hE_pos : MeasurableSet E_pos := MeasurableSet.of_discrete
  have hE_neg : MeasurableSet E_neg := MeasurableSet.of_discrete
  let v_rev : Ω → (Fin j → ℤ) := fun ω i => x i.rev.val ω
  let v_fwd : Ω → (Fin j → ℤ) := fun ω i => x i.val ω
  let v_shf : Ω → (Fin (n - j) → ℤ) := fun ω i => x (j + i.val) ω
  let v_fst : Ω → (Fin (n - j) → ℤ) := fun ω i => x i.val ω
  have hrev_inj : Function.Injective (fun i : Fin j => i.rev.val) := fun a b h =>
    Fin.rev_injective (Fin.ext h)
  have hfwd_inj : Function.Injective (fun i : Fin j => i.val) := Fin.val_injective
  have hshf_inj : Function.Injective (fun i : Fin (n - j) => j + i.val) := fun a b h =>
    Fin.ext (by dsimp only at h; omega)
  have hfst_inj : Function.Injective (fun i : Fin (n - j) => i.val) := Fin.val_injective
  have hmap_rev : Measure.map v_rev μ = Measure.pi (fun _ : Fin j => Measure.map (x 0) μ) :=
    OMA.P_arxiv_1804_10183.map_vec_eq_pi hmeas hind hident _ hrev_inj
  have hmap_fwd : Measure.map v_fwd μ = Measure.pi (fun _ : Fin j => Measure.map (x 0) μ) :=
    OMA.P_arxiv_1804_10183.map_vec_eq_pi hmeas hind hident _ hfwd_inj
  have hmap_shf : Measure.map v_shf μ = Measure.pi (fun _ : Fin (n - j) => Measure.map (x 0) μ) :=
    OMA.P_arxiv_1804_10183.map_vec_eq_pi hmeas hind hident _ hshf_inj
  have hmap_fst : Measure.map v_fst μ = Measure.pi (fun _ : Fin (n - j) => Measure.map (x 0) μ) :=
    OMA.P_arxiv_1804_10183.map_vec_eq_pi hmeas hind hident _ hfst_inj
  have hm_rev : Measurable v_rev := measurable_pi_lambda _ fun i => hmeas _
  have hm_fwd : Measurable v_fwd := measurable_pi_lambda _ fun i => hmeas _
  have hm_shf : Measurable v_shf := measurable_pi_lambda _ fun i => hmeas _
  have hm_fst : Measurable v_fst := measurable_pi_lambda _ fun i => hmeas _
  have hrec_eq : μ (v_rev ⁻¹' E_pos) = μ (v_fwd ⁻¹' E_pos) := by
    rw [← Measure.map_apply hm_rev hE_pos, ← Measure.map_apply hm_fwd hE_pos, hmap_rev, hmap_fwd]
  have hafter_eq : μ (v_shf ⁻¹' E_neg) = μ (v_fst ⁻¹' E_neg) := by
    rw [← Measure.map_apply hm_shf hE_neg, ← Measure.map_apply hm_fst hE_neg, hmap_shf, hmap_fst]
  have hind_pair : IndepFun v_rev v_shf μ := by
    let s₁ : Finset ℕ := Finset.range j
    let s₂ : Finset ℕ := Finset.Ico j n
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun k hk1 hk2 => by
      simp only [s₁, s₂, Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    have hfin := hind.indepFun_finset s₁ s₂ hdisj hmeas
    let f₁ : (s₁ → ℤ) → (Fin j → ℤ) := fun g i =>
      g ⟨i.rev.val, Finset.mem_range.mpr i.rev.isLt⟩
    let f₂ : (s₂ → ℤ) → (Fin (n - j) → ℤ) := fun g i =>
      g ⟨j + i.val, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := i.isLt; omega⟩⟩
    have hf₁ : Measurable f₁ := measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hf₂ : Measurable f₂ := measurable_pi_lambda _ fun i => measurable_pi_apply _
    exact hfin.comp hf₁ hf₂
  have hmul : μ (v_rev ⁻¹' E_pos ∩ v_shf ⁻¹' E_neg) = μ (v_rev ⁻¹' E_pos) * μ (v_shf ⁻¹' E_neg) :=
    hind_pair.measure_inter_preimage_eq_mul E_pos E_neg hE_pos hE_neg
  refine ⟨?_, ?_⟩
  · change μ (v_rev ⁻¹' E_pos ∩ v_shf ⁻¹' E_neg) = μ (v_rev ⁻¹' E_pos) * μ (v_fst ⁻¹' E_neg)
    rw [hmul, hafter_eq]
  · change μ (v_rev ⁻¹' E_pos) * μ (v_fst ⁻¹' E_neg) = μ (v_fwd ⁻¹' E_pos) * μ (v_fst ⁻¹' E_neg)
    rw [hrec_eq]
