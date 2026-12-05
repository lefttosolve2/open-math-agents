import OMAStatements.S_arxiv_2610_28446
import Mathlib

/-!
Map `single i 1` to `single i 1` if `i ∈ T`, to `-single (reverse i) 1` if `reverse i ∈ T`, and to `0`
otherwise. This linear map kills the orientation relations, so it descends to the quotient; the map
sending `single t 1` to the class of `single t 1` is its inverse. Fixed points of `reverse` have class
zero since `2 • single i 1` is a generator.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_28446.main := by
  classical
  intro ι reverse T hinv hfixT hT
  obtain ⟨O, hO⟩ : ∃ O, O = OMA.S_arxiv_2610_28446.orientationRelations reverse := ⟨_, rfl⟩
  rw [← hO]
  have hgen : ∀ i, Finsupp.single i (1 : ℚ) + Finsupp.single (reverse i) 1 ∈ O := by
    intro i
    rw [hO]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hfix : ∀ i, reverse i = i → Finsupp.single i (1 : ℚ) ∈ O := by
    intro i hi
    have h := hgen i
    rw [hi] at h
    have h2 := O.smul_mem (1 / 2 : ℚ) h
    have h3 : (1 / 2 : ℚ) • (Finsupp.single i (1 : ℚ) + Finsupp.single i 1) =
        Finsupp.single i 1 := by
      rw [← two_smul ℚ, smul_smul]
      norm_num
    rwa [h3] at h2
  have hmk0 : ∀ i, reverse i = i → O.mkQ (Finsupp.single i 1) = 0 := by
    intro i hi
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hfix i hi
  have hsingle : ∀ (a b : ι) (ha : a ∈ T) (hb : b ∈ T), a = b →
      Finsupp.single (⟨a, ha⟩ : T) (1 : ℚ) = Finsupp.single ⟨b, hb⟩ 1 := by
    rintro a b ha hb rfl
    rfl
  obtain ⟨g, hg⟩ : ∃ g : ι → (T →₀ ℚ), ∀ i, g i = if h : i ∈ T then Finsupp.single ⟨i, h⟩ 1
      else if h' : reverse i ∈ T then -Finsupp.single ⟨reverse i, h'⟩ 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hg1 : ∀ i (h : i ∈ T), g i = Finsupp.single ⟨i, h⟩ 1 := by
    intro i h
    rw [hg, dif_pos h]
  have hg2 : ∀ i, i ∉ T → ∀ h : reverse i ∈ T, g i = -Finsupp.single ⟨reverse i, h⟩ 1 := by
    intro i hi h
    rw [hg, dif_neg hi, dif_pos h]
  have hg3 : ∀ i, i ∉ T → reverse i ∉ T → g i = 0 := by
    intro i hi h
    rw [hg, dif_neg hi, dif_neg h]
  have hsum : ∀ i, g i + g (reverse i) = 0 := by
    intro i
    by_cases hi : reverse i = i
    · have hiT := hfixT i hi
      rw [hi, hg3 i hiT (by rw [hi]; exact hiT), add_zero]
    · by_cases hiT : i ∈ T
      · have hr : reverse i ∉ T := (hT i hi).mp hiT
        have hrr : reverse (reverse i) ∈ T := by rw [hinv i]; exact hiT
        rw [hg1 i hiT, hg2 (reverse i) hr hrr, hsingle (reverse (reverse i)) i hrr hiT (hinv i),
          add_neg_cancel]
      · have hr : reverse i ∈ T := by
          by_contra h
          exact hiT ((hT i hi).mpr h)
        rw [hg2 i hiT hr, hg1 (reverse i) hr, neg_add_cancel]
  obtain ⟨φ, hφ⟩ : ∃ φ : (ι →₀ ℚ) →ₗ[ℚ] (T →₀ ℚ), ∀ i, φ (Finsupp.single i 1) = g i :=
    ⟨Finsupp.linearCombination ℚ g, fun i => by rw [Finsupp.linearCombination_single, one_smul]⟩
  have hker : O ≤ LinearMap.ker φ := by
    rw [hO, OMA.S_arxiv_2610_28446.orientationRelations, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, hφ, hφ]
    exact hsum i
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ((ι →₀ ℚ) ⧸ O) →ₗ[ℚ] (T →₀ ℚ), ∀ x, ψ (O.mkQ x) = φ x :=
    ⟨O.liftQ φ hker, fun x => LinearMap.congr_fun (O.liftQ_mkQ φ hker) x⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : (T →₀ ℚ) →ₗ[ℚ] ((ι →₀ ℚ) ⧸ O),
      ∀ t : T, χ (Finsupp.single t 1) = O.mkQ (Finsupp.single t.val 1) :=
    ⟨Finsupp.linearCombination ℚ (fun t : T => O.mkQ (Finsupp.single t.val 1)),
      fun t => by rw [Finsupp.linearCombination_single, one_smul]⟩
  have h1 : ψ ∘ₗ χ = LinearMap.id := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    show ψ (χ (Finsupp.single t 1)) = Finsupp.single t 1
    rw [hχ, hψ, hφ, hg1 _ t.property]
  have h2 : χ ∘ₗ ψ = LinearMap.id := by
    refine Submodule.linearMap_qext O (Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_)
    show χ (ψ (O.mkQ (Finsupp.single i 1))) = O.mkQ (Finsupp.single i 1)
    rw [hψ, hφ]
    by_cases hiT : i ∈ T
    · rw [hg1 i hiT, hχ]
    · by_cases hr : reverse i ∈ T
      · rw [hg2 i hiT hr, map_neg, hχ]
        have h0 : O.mkQ (Finsupp.single i 1) + O.mkQ (Finsupp.single (reverse i) 1) = 0 := by
          rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hgen i
        exact (eq_neg_of_add_eq_zero_left h0).symm
      · have hi : reverse i = i := by
          by_contra h
          exact hiT ((hT i h).mpr hr)
        rw [hg3 i hiT hr, map_zero, hmk0 i hi]
  refine ⟨LinearEquiv.ofLinearMap ψ χ h1 h2, fun t => ?_, hmk0⟩
  show ψ (O.mkQ (Finsupp.single t.val 1)) = Finsupp.single t 1
  rw [hψ, hφ, hg1 _ t.property]
