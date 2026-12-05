import OMAStatements.S_mo_227120

namespace OMA.P_mo_227120

open OMA.S_mo_227120

private lemma mem_rectangles_of_prod {A B : Type*} [DecidableEq A] [DecidableEq B]
    {points : Finset (A × B)} {r : Finset (A × B)} (hne : r.Nonempty) (hsub : r ⊆ points)
    {a : Finset A} {b : Finset B} (hr : r = a ×ˢ b) :
    r ∈ rectangles points := by
  unfold rectangles
  rw [Finset.mem_filter]
  refine ⟨?_, hne, hsub⟩
  rw [Finset.mem_image]
  refine ⟨(a, b), ?_, hr.symm⟩
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
  rcases hne with ⟨⟨x₀, y₀⟩, h0⟩
  rw [hr, Finset.mem_product] at h0
  constructor
  · intro x hx
    have hxy : (x, y₀) ∈ points := hsub (by rw [hr]; exact Finset.mem_product.mpr ⟨hx, h0.2⟩)
    exact Finset.mem_image.mpr ⟨(x, y₀), hxy, rfl⟩
  · intro y hy
    have hxy : (x₀, y) ∈ points := hsub (by rw [hr]; exact Finset.mem_product.mpr ⟨h0.1, hy⟩)
    exact Finset.mem_image.mpr ⟨(x₀, y), hxy, rfl⟩

theorem solution : type_of% @OMA.S_mo_227120.main := by
  intro A B _ _ points partition
  let singFam : Finset (Finset (A × B)) := points.image fun p => ({p.1} ×ˢ {p.2})
  have hsing_sub : singFam ⊆ rectangles points := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    refine mem_rectangles_of_prod ⟨p, by simp⟩ ?_ rfl
    intro q hq
    simp only [Finset.mem_product, Finset.mem_singleton] at hq
    have : q = p := Prod.ext hq.1 hq.2
    rwa [this]
  have hsing_feas : feasible points partition singFam := by
    constructor
    · ext q
      simp only [singFam, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
        simp only [Finset.mem_product, Finset.mem_singleton] at hq
        have : q = p := Prod.ext hq.1 hq.2
        rwa [this]
      · intro hq
        exact ⟨{q.1} ×ˢ {q.2}, ⟨q, hq, rfl⟩, by simp⟩
    · intro _ r hr s hs hrs
      rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hs with ⟨q, _, rfl⟩
      rw [Finset.disjoint_left]
      intro z hzp hzq
      simp only [Finset.mem_product, Finset.mem_singleton] at hzp hzq
      have hpq : p = q := Prod.ext (hzp.1.symm.trans hzq.1) (hzp.2.symm.trans hzq.2)
      exact hrs (by rw [hpq])
  have hsizes_ne : (sizes points partition).Nonempty := by
    refine ⟨singFam.card, Finset.mem_image.mpr ⟨singFam, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsing_sub, hsing_feas⟩
  have hmin_eq : minimum points partition = (sizes points partition).min' hsizes_ne := by
    unfold minimum
    exact dif_pos hsizes_ne
  constructor
  · have hmem := Finset.min'_mem (sizes points partition) hsizes_ne
    rw [← hmin_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨family, hfam, hcard⟩
    rcases Finset.mem_filter.mp hfam with ⟨hsub, hfeas⟩
    exact ⟨family, Finset.mem_powerset.mp hsub, hfeas, hcard⟩
  · intro family hrect hfeas
    have hsub : family ⊆ rectangles points := by
      intro r hr
      rcases hrect r hr with ⟨hne, a, b, hprod⟩
      have hr_sub : r ⊆ points := by
        intro q hq
        rw [← hfeas.1]
        exact Finset.mem_biUnion.mpr ⟨r, hr, hq⟩
      exact mem_rectangles_of_prod hne hr_sub hprod
    have hmem : family.card ∈ sizes points partition :=
      Finset.mem_image.mpr ⟨family, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfeas⟩, rfl⟩
    rw [hmin_eq]
    exact Finset.min'_le _ _ hmem

end OMA.P_mo_227120

theorem OMA.solution : type_of% @OMA.S_mo_227120.main :=
  OMA.P_mo_227120.solution
