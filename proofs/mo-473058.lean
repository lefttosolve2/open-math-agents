import OMAStatements.S_mo_473058
import Mathlib

open unitInterval

namespace OMA.MO473058

open OMA.S_mo_473058

/-- tent map on the unit interval -/
noncomputable def tent (y : I) : I :=
  ⟨1 - |2 * (y : ℝ) - 1|, by
    have h0 := y.2.1; have h1 := y.2.2
    constructor
    · have : |2 * (y : ℝ) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      linarith
    · have := abs_nonneg (2 * (y : ℝ) - 1); linarith⟩

lemma tent_val (y : I) : ((tent y : I) : ℝ) = 1 - |2 * (y : ℝ) - 1| := rfl

lemma continuous_tent : Continuous tent := by
  apply Continuous.subtype_mk
  fun_prop

/-- the map `F (x, y) = (tent y, x)` -/
noncomputable def F0 (p : I × I) : I × I := (tent p.2, p.1)

lemma continuous_F0 : Continuous F0 := by
  unfold F0
  exact (continuous_tent.comp continuous_snd).prodMk continuous_fst

/-- fibres of the tent map are finite -/
lemma tent_fibre_finite (c : I) : (tent ⁻¹' {c}).Finite := by
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply Set.Finite.subset (Set.toFinite ({(c : ℝ) / 2, 1 - (c : ℝ) / 2} : Set ℝ))
  rintro _ ⟨y, hy, rfl⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
  have hv : 1 - |2 * (y : ℝ) - 1| = c := by rw [← tent_val, hy]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases abs_cases (2 * (y : ℝ) - 1) with ⟨h1, _⟩ | ⟨h1, _⟩
  · right; rw [h1] at hv; linarith
  · left; rw [h1] at hv; linarith

lemma interior_eq_half_empty :
    interior {y : I | (y : ℝ) = 1 / 2} = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  set S := interior {y : I | (y : ℝ) = 1 / 2}
  have hsub : S ⊆ {z} := by
    intro w hw
    have h1 : w ∈ {y : I | (y : ℝ) = 1 / 2} := interior_subset hw
    have h2 : z ∈ {y : I | (y : ℝ) = 1 / 2} := interior_subset hz
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact Subtype.ext (by rw [h1, h2])
  have hS : S = {z} := Set.Subset.antisymm hsub (by simpa using hz)
  have hclopen : IsClopen ({z} : Set I) := ⟨isClosed_singleton, hS ▸ isOpen_interior⟩
  rcases isClopen_iff.mp hclopen with h | h
  · simp at h
  · have h0 : (0 : I) ∈ ({z} : Set I) := h ▸ Set.mem_univ _
    have h2 : z ∈ {y : I | (y : ℝ) = 1 / 2} := interior_subset hz
    simp only [Set.mem_ofPred_eq] at h2
    rw [Set.mem_singleton_iff] at h0
    have : ((0 : I) : ℝ) = 1 / 2 := by rw [h0, h2]
    norm_num at this

lemma horseshoe_F0 : HasHorseshoe F0 := by
  let J : Fin 2 → Set (I × I) := fun i =>
    if i = 0 then Set.univ ×ˢ {y : I | (y : ℝ) ≤ 1 / 2}
    else Set.univ ×ˢ {y : I | 1 / 2 ≤ (y : ℝ)}
  have hJ0 : J 0 = Set.univ ×ˢ {y : I | (y : ℝ) ≤ 1 / 2} := by simp [J]
  have hJ1 : J 1 = Set.univ ×ˢ {y : I | 1 / 2 ≤ (y : ℝ)} := by simp [J]
  have hc : Continuous (fun y : I => (y : ℝ)) := continuous_subtype_val
  refine ⟨2, le_refl 2, J, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [hJ0]
      refine ⟨(isClosed_univ.prod (isClosed_le hc continuous_const)).isCompact, ?_⟩
      refine ⟨((0 : I), (0 : I)), ?_⟩
      rw [interior_prod_eq, interior_univ]
      refine ⟨Set.mem_univ _, ?_⟩
      have hopen : IsOpen {y : I | (y : ℝ) < 1 / 2} := isOpen_lt hc continuous_const
      have hsub : {y : I | (y : ℝ) < 1 / 2} ⊆ {y : I | (y : ℝ) ≤ 1 / 2} :=
        fun y (hy : (y : ℝ) < 1 / 2) => show (y : ℝ) ≤ 1 / 2 from le_of_lt hy
      exact interior_maximal hsub hopen (show ((0 : I) : ℝ) < 1 / 2 by norm_num)
    · simp only [Fin.mk_one]
      rw [hJ1]
      refine ⟨(isClosed_univ.prod (isClosed_le continuous_const hc)).isCompact, ?_⟩
      refine ⟨((0 : I), (1 : I)), ?_⟩
      rw [interior_prod_eq, interior_univ]
      refine ⟨Set.mem_univ _, ?_⟩
      have hopen : IsOpen {y : I | 1 / 2 < (y : ℝ)} := isOpen_lt continuous_const hc
      have hsub : {y : I | 1 / 2 < (y : ℝ)} ⊆ {y : I | 1 / 2 ≤ (y : ℝ)} :=
        fun y (hy : 1 / 2 < (y : ℝ)) => show 1 / 2 ≤ (y : ℝ) from le_of_lt hy
      exact interior_maximal hsub hopen (show (1 : ℝ) / 2 < ((1 : I) : ℝ) by norm_num)
  · have key : Disjoint (interior (J 0)) (interior (J 1)) := by
      rw [hJ0, hJ1, Set.disjoint_iff_inter_eq_empty, ← interior_inter, Set.prod_inter_prod,
        Set.univ_inter, interior_prod_eq, interior_univ]
      have : {y : I | (y : ℝ) ≤ 1 / 2} ∩ {y : I | 1 / 2 ≤ (y : ℝ)} = {y : I | (y : ℝ) = 1 / 2} := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
        · rintro ⟨a, b⟩; linarith
        · intro h; constructor <;> linarith
      rw [this, interior_eq_half_empty, Set.prod_empty]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key
    · exact key.symm
    · exact absurd rfl hij
  · rintro p -
    simp only [Set.mem_iInter]
    intro i
    obtain ⟨a, b⟩ := p
    have ha0 := a.2.1; have ha1 := a.2.2
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [hJ0]
      let q : I := ⟨(a : ℝ) / 2, by constructor <;> linarith⟩
      refine ⟨(b, q), ⟨Set.mem_univ _, ?_⟩, ?_⟩
      · show (a : ℝ) / 2 ≤ 1 / 2
        linarith
      · show (tent q, b) = (a, b)
        congr 1
        apply Subtype.ext
        rw [tent_val]
        show 1 - |2 * ((a : ℝ) / 2) - 1| = a
        rw [abs_of_nonpos (by linarith)]
        ring
    · simp only [Fin.mk_one]
      rw [hJ1]
      let q : I := ⟨1 - (a : ℝ) / 2, by constructor <;> linarith⟩
      refine ⟨(b, q), ⟨Set.mem_univ _, ?_⟩, ?_⟩
      · show 1 / 2 ≤ 1 - (a : ℝ) / 2
        linarith
      · show (tent q, b) = (a, b)
        congr 1
        apply Subtype.ext
        rw [tent_val]
        show 1 - |2 * (1 - (a : ℝ) / 2) - 1| = a
        rw [abs_of_nonneg (by linarith)]
        ring

lemma not_triangular_F0 : GenuinelyNotTriangular F0 := by
  rintro ⟨K, -, ⟨p, hp⟩, G, ⟨f, g, -, -, hG⟩, hEq⟩
  set S : Set I := {y | (p.1, y) ∈ interior K} with hSdef
  have hSopen : IsOpen S :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  have hpS : p.2 ∈ S := by simpa [hSdef] using hp
  have hSsub : S ⊆ tent ⁻¹' {f p.1} := by
    intro y hy
    have hK : (p.1, y) ∈ K := interior_subset hy
    have h1 := hEq hK
    rw [hG] at h1
    have h2 := congrArg Prod.fst h1
    simpa [F0] using h2
  have hSfin : S.Finite := (tent_fibre_finite _).subset hSsub
  have hclopen : IsClopen S := ⟨hSfin.isClosed, hSopen⟩
  rcases isClopen_iff.mp hclopen with h | h
  · rw [h] at hpS; exact hpS
  · have h0 : (0 : I) ∈ S := h ▸ Set.mem_univ _
    have hh : (⟨1/2, by norm_num, by norm_num⟩ : I) ∈ S := h ▸ Set.mem_univ _
    have e0 := hSsub h0
    have e1 := hSsub hh
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at e0 e1
    have : ((tent 0 : I) : ℝ) = ((tent ⟨1/2, by norm_num, by norm_num⟩ : I) : ℝ) := by
      rw [e0, e1]
    rw [tent_val, tent_val] at this
    norm_num at this

end OMA.MO473058

theorem OMA.solution : type_of% @OMA.S_mo_473058.main :=
  ⟨OMA.MO473058.F0, OMA.MO473058.continuous_F0, OMA.MO473058.horseshoe_F0,
    OMA.MO473058.not_triangular_F0⟩
