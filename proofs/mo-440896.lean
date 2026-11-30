import OMAStatements.S_mo_440896

open Set TopologicalSpace OMA.S_mo_440896
open scoped Topology

private def verticalZero : Set Counterexample :=
  {z | z.toAdd.2 = 0}

private def narrowStrip : Set Counterexample :=
  {z | |z.toAdd.2| < 1 / ((z.toAdd.1 : ℝ) + 1)}

private theorem openStrip : IsOpen narrowStrip := by
  have h : Continuous (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) :=
    continuous_of_discreteTopology
  exact isOpen_lt
    (continuous_abs.comp (continuous_snd.comp continuous_toAdd))
    (h.comp (continuous_fst.comp continuous_toAdd))

private theorem notContinuousMul (t : TopologicalSpace (Set Counterexample))
    (hs : Continuous[inferInstance, t] (fun z : Counterexample => ({z} : Set Counterexample)))
    (ho : @IsOpen _ t narrowStrip.powerset) :
    ¬ Continuous[@instTopologicalSpaceProd _ _ t t, t] (setMul (X := Counterexample)) := by
  intro hm
  let g : ℝ → Counterexample := fun r => Multiplicative.ofAdd (0, r)
  have hg : Continuous g :=
    continuous_ofAdd.comp (continuous_const.prodMk continuous_id)
  letI := t
  have hc : Continuous (fun r : ℝ => setMul ({g r}, verticalZero)) :=
    hm.comp ((hs.comp hg).prodMk continuous_const)
  have hopen := ho.preimage hc
  have heq : (fun r : ℝ => setMul ({g r}, verticalZero)) ⁻¹' narrowStrip.powerset =
      ({0} : Set ℝ) := by
    ext r
    change (setMul ({g r}, verticalZero) ⊆ narrowStrip) ↔ r = 0
    constructor
    · intro hr
      by_contra hne
      have hp : 0 < |r| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt |r|⁻¹
      have hmem : Multiplicative.ofAdd (n, r) ∈ setMul ({g r}, verticalZero) := by
        refine ⟨g r, mem_singleton _, Multiplicative.ofAdd (n, 0), rfl, ?_⟩
        change (0 + n, r + 0) = (n, r)
        simp
      have hlt : |r| < 1 / ((n : ℝ) + 1) := hr hmem
      have hnp : 0 < (n : ℝ) + 1 := by positivity
      have hle : |r| * (n : ℝ) < 1 := by nlinarith [(lt_div_iff₀ hnp).mp hlt]
      have hge : 1 < (n : ℝ) * |r| :=
        (div_lt_iff₀ hp).mp (by simpa [one_div] using hn)
      nlinarith
    · rintro rfl _ ⟨x, hx, y, hy, rfl⟩
      obtain rfl := mem_singleton_iff.mp hx
      change y.toAdd.2 = 0 at hy
      change |0 + y.toAdd.2| < 1 / ((↑(0 + y.toAdd.1) : ℝ) + 1)
      rw [hy]
      simp only [add_zero, abs_zero, zero_add]
      positivity
  rw [heq] at hopen
  exact not_isOpen_singleton 0 hopen

theorem OMA.solution : type_of% @OMA.S_mo_440896.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ _
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨W, hW, rfl⟩
    let hit := fun U : Set X => {s : Set X | (s ∩ U).Nonempty}
    letI : TopologicalSpace (Set X) := lower X
    have hop (U : Set X) (hU : IsOpen U) : IsOpen (hit U) :=
      isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩
    apply isOpen_prod_iff.mpr
    rintro S T ⟨z, ⟨x, hx, y, hy, rfl⟩, hz⟩
    have hpre : IsOpen ((fun p : X × X => p.1 * p.2) ⁻¹' W) :=
      hW.preimage continuous_mul
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hpre x y hz
    refine ⟨hit U, hit V, hop U hU, hop V hV, ⟨x, hx, hxU⟩, ⟨y, hy, hyV⟩, ?_⟩
    rintro ⟨S', T'⟩ ⟨⟨a, ha, haU⟩, ⟨b, hb, hbV⟩⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, hUV (show (a, b) ∈ U ×ˢ V from ⟨haU, hbV⟩)⟩
  · apply notContinuousMul
    · apply continuous_generateFrom_iff.mpr
      rintro _ ⟨U, hU, rfl⟩
      change IsOpen U at hU
      simpa only [powerset, preimage_ofPred_eq, singleton_subset_iff, ofPred_mem_eq] using hU
    · exact isOpen_generateFrom_of_mem ⟨narrowStrip, openStrip, rfl⟩
  · exact notContinuousMul _ TopologicalSpace.vietoris.continuous_singleton openStrip.powerset_vietoris
