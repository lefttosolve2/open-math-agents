import OMAStatements.S_arxiv_1804_10183

open MeasureTheory ProbabilityTheory Set

private lemma map_comp_inj {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℕ → Ω → ℤ) (hmeas : ∀ i, Measurable (x i))
    (hindep : iIndepFun x μ) (hident : ∀ i, IdentDistrib (x i) (x 0) μ μ)
    {m : ℕ} (φ : Fin m → ℕ) (hφ : Function.Injective φ) :
    μ.map (fun ω (i : Fin m) => x (φ i) ω) = Measure.pi (fun _ : Fin m => μ.map (x 0)) := by
  have hind : iIndepFun (fun i : Fin m => x (φ i)) μ := hindep.precomp hφ
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas (φ i)).aemeasurable)).mp hind
  rw [hmap]
  congr 1
  funext i
  exact (hident (φ i)).map_eq

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main := by
  intro Ω _ μ _ x hmeas hindep hident j n hjn
  dsimp only
  let Sge : Set (Fin j → ℤ) :=
    {a | ∀ k : Fin j, 0 ≤ ∑ i : Fin (k.val + 1), a ⟨i.val, by omega⟩}
  let Slt : Set (Fin (n - j) → ℤ) :=
    {a | ∀ k : Fin (n - j), ∑ i : Fin (k.val + 1), a ⟨i.val, by omega⟩ < 0}
  let fRev : Ω → (Fin j → ℤ) := fun ω i => x i.rev.val ω
  let fFwd : Ω → (Fin j → ℤ) := fun ω i => x i.val ω
  let gShift : Ω → (Fin (n - j) → ℤ) := fun ω i => x (j + i.val) ω
  let gZero : Ω → (Fin (n - j) → ℤ) := fun ω i => x i.val ω
  have hfRev_meas : Measurable fRev := measurable_pi_lambda _ fun i => hmeas _
  have hfFwd_meas : Measurable fFwd := measurable_pi_lambda _ fun i => hmeas _
  have hgShift_meas : Measurable gShift := measurable_pi_lambda _ fun i => hmeas _
  have hgZero_meas : Measurable gZero := measurable_pi_lambda _ fun i => hmeas _
  have hSge_meas : MeasurableSet Sge := MeasurableSet.of_discrete
  have hSlt_meas : MeasurableSet Slt := MeasurableSet.of_discrete
  have hmap_f : μ.map fRev = μ.map fFwd := by
    have h1 := map_comp_inj μ x hmeas hindep hident (fun i : Fin j => i.rev.val)
      (fun a b hab => Fin.rev_injective (Fin.ext hab))
    have h2 := map_comp_inj μ x hmeas hindep hident (fun i : Fin j => i.val)
      (fun a b hab => Fin.ext hab)
    exact h1.trans h2.symm
  have hmap_g : μ.map gShift = μ.map gZero := by
    have h1 := map_comp_inj μ x hmeas hindep hident (fun i : Fin (n - j) => j + i.val)
      (fun a b hab => Fin.ext (Nat.add_left_cancel hab))
    have h2 := map_comp_inj μ x hmeas hindep hident (fun i : Fin (n - j) => i.val)
      (fun a b hab => Fin.ext hab)
    exact h1.trans h2.symm
  have hrec_eq : μ (fRev ⁻¹' Sge) = μ (fFwd ⁻¹' Sge) := by
    have h1 := Measure.map_apply hfRev_meas hSge_meas (μ := μ)
    have h2 := Measure.map_apply hfFwd_meas hSge_meas (μ := μ)
    rw [← h1, ← h2, hmap_f]
  have hshift_eq : μ (gShift ⁻¹' Slt) = μ (gZero ⁻¹' Slt) := by
    have h1 := Measure.map_apply hgShift_meas hSlt_meas (μ := μ)
    have h2 := Measure.map_apply hgZero_meas hSlt_meas (μ := μ)
    rw [← h1, ← h2, hmap_g]
  let S : Finset ℕ := Finset.range j
  let T : Finset ℕ := (Finset.range (n - j)).image (fun k => j + k)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [S, T, Finset.mem_range, Finset.mem_image] at ha hb
    rcases hb with ⟨k, _, rfl⟩
    omega
  have hind_ST := hindep.indepFun_finset S T hST hmeas
  let φS : ((i : S) → ℤ) → (Fin j → ℤ) := fun v i =>
    v ⟨i.rev.val, Finset.mem_range.mpr i.rev.isLt⟩
  let φT : ((i : T) → ℤ) → (Fin (n - j) → ℤ) := fun v i =>
    v ⟨j + i.val, Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩
  have hind_fg : IndepFun fRev gShift μ := by
    have hcomp := hind_ST.comp (measurable_of_countable φS) (measurable_of_countable φT)
    exact hcomp
  have hmul : μ (fRev ⁻¹' Sge ∩ gShift ⁻¹' Slt) = μ (fRev ⁻¹' Sge) * μ (gShift ⁻¹' Slt) :=
    hind_fg.measure_inter_preimage_eq_mul Sge Slt hSge_meas hSlt_meas
  change μ (fRev ⁻¹' Sge ∩ gShift ⁻¹' Slt) = μ (fRev ⁻¹' Sge) * μ (gZero ⁻¹' Slt) ∧
    μ (fRev ⁻¹' Sge) * μ (gZero ⁻¹' Slt) = μ (fFwd ⁻¹' Sge) * μ (gZero ⁻¹' Slt)
  constructor
  · rw [hmul, hshift_eq]
  · rw [hrec_eq]
