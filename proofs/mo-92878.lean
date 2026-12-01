import OMAStatements.S_mo_92878
import Mathlib

open OMA.S_mo_92878 TopologicalSpace Topology Set

private def baseP : EndpointPairs := ⟨(-1,1), by norm_num⟩
private def moving (x : ℝ) : EndpointPairs := ⟨(x,x+1), by linarith⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92878.main) := by
  rintro ⟨τ, -, ops, maps, q⟩
  let X := ULift ℝ
  letI : TopologicalSpace (Opens X) := τ X inferInstance
  let f : C(X,X) := ContinuousMap.const X (ULift.up 0)
  let B : Opens X := openInterval baseP
  let g (x : ℝ) := Opens.comap f (openInterval (moving x)) ⊓ B
  have hm : Continuous moving := (continuous_id.prodMk (continuous_id.add continuous_const)).subtype_mk _
  have hi : Continuous (openInterval : EndpointPairs → Opens X) := continuous_subtype_val.comp q.continuous
  have hg : Continuous g := (ops X _).1.comp (((maps X X _ _ f).comp (hi.comp hm)).prodMk continuous_const)
  have hmem (x : ℝ) (z : X) : z ∈ g x ↔ (x < 0 ∧ 0 < x+1) ∧ z ∈ B := Iff.rfl
  have hr (x : ℝ) : g x ∈ RealIntervals := by
    by_cases h : x < 0 ∧ 0 < x+1
    · refine ⟨baseP, ?_⟩
      ext z
      simp [hmem, h, B]
    · refine ⟨⟨(0,0), le_rfl⟩, ?_⟩
      ext z
      change (0 < z.down ∧ z.down < 0) ↔ z ∈ g x
      rw [hmem]; simp [h]; exact le_of_lt
  let S : Set RealIntervals := {i | B ≤ i.val}
  have hpre : endpointInterval ⁻¹' S = {p : EndpointPairs | p.val.1 ≤ -1 ∧ 1 ≤ p.val.2} := by
    ext p
    change (∀ ⦃z : X⦄, z.down ∈ Ioo (-1:ℝ) 1 → z.down ∈ Ioo p.val.1 p.val.2) ↔ _
    constructor
    · intro h
      have hs : Ioo (-1:ℝ) 1 ⊆ Ioo p.val.1 p.val.2 := fun z hz => @h (ULift.up z) hz
      exact (Ioo_subset_Ioo_iff (by norm_num)).mp hs
    · intro h z hz
      exact ⟨lt_of_le_of_lt h.1 hz.1, lt_of_lt_of_le hz.2 h.2⟩
  have hc : IsClosed S := q.isClosed_preimage.mp (by rw [hpre]; exact (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const).inter (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)))
  have hc' := hc.preimage (hg.subtype_mk hr)
  have he : (fun x => (⟨g x, hr x⟩ : RealIntervals)) ⁻¹' S = Ioo (-1:ℝ) 0 := by
    ext x
    change (B ≤ g x) ↔ _
    constructor
    · intro h
      have hz : (ULift.up 0 : X) ∈ B := by change (-1:ℝ) < 0 ∧ 0 < (1:ℝ); norm_num
      have hh := ((hmem x _).mp (h hz)).1
      exact ⟨by linarith [hh.2], hh.1⟩
    · intro h z hz
      exact (hmem x z).mpr ⟨⟨h.2, by linarith [h.1]⟩, hz⟩
  rw [he] at hc'
  have hh := hc'.closure_eq
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 0)] at hh
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 0 := by constructor <;> norm_num
  rw [hh] at h0
  exact lt_irrefl _ h0.2
