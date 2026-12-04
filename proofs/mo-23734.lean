import OMAStatements.S_mo_23734
import Mathlib

/-!
Transport of structure along the conjugacy h (h ∘ T = T' ∘ h). Membership in the image of E
under h × h, plaques, interiors, closures and disjointness are all carried over by h, and every
point of X is h of a point, so each clause for (T', image of E, images of the cells) follows from
the matching clause for (T, E, R). The Hausdorff bound pairs x with h x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_23734.main := by
  intro X _ T T' h hc k E R hE hM
  unfold OMA.S_mo_23734.localScale at hE ⊢
  unfold OMA.S_mo_23734.MarkovPartition at hM ⊢
  have hc0 : ∀ x, h (T x) = T' (h x) := hc
  have hc0' : ∀ x, h (T.symm x) = T'.symm (h x) := fun x =>
    (T'.symm_apply_eq.mpr (by rw [← hc0, T.apply_symm_apply])).symm
  have hc' : Function.Semiconj h T.symm T'.symm := hc0'
  have hE' : ∀ a b, (h a, h b) ∈ (h.prodCongr h) '' E ↔ (a, b) ∈ E := fun a b =>
    (h.prodCongr h).injective.mem_set_image (a := (a, b))
  have hP : ∀ (S S' : X ≃ₜ X), Function.Semiconj h S S' → ∀ (Q : Set X) (x y : X),
      (h y ∈ OMA.S_mo_23734.plaque S' ((h.prodCongr h) '' E) (h '' Q) (h x) ↔
        y ∈ OMA.S_mo_23734.plaque S E Q x) := by
    intro S S' hS Q x y
    have hit : ∀ (n : ℕ) (z : X), (S' : X → X)^[n] (h z) = h ((S : X → X)^[n] z) :=
      fun n z => ((hS.iterate_right n) z).symm
    simp only [OMA.S_mo_23734.plaque, Set.mem_sep_iff, hit, hE', h.injective.mem_set_image]
  have hU : h '' Set.univ = Set.univ := Set.image_univ_of_surjective h.surjective
  have hPu : ∀ (S S' : X ≃ₜ X), Function.Semiconj h S S' → ∀ (x y : X),
      (h y ∈ OMA.S_mo_23734.plaque S' ((h.prodCongr h) '' E) Set.univ (h x) ↔
        y ∈ OMA.S_mo_23734.plaque S E Set.univ x) := by
    intro S S' hS x y
    have := hP S S' hS Set.univ x y
    rwa [hU] at this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (h.prodCongr h).isOpenMap _ hE.1
  · intro x'
    obtain ⟨x, rfl⟩ := h.surjective x'
    exact (hE' x x).2 (hE.2.1 x)
  · intro x' y'
    obtain ⟨x, rfl⟩ := h.surjective x'
    obtain ⟨y, rfl⟩ := h.surjective y'
    intro hxy
    exact (hE' y x).2 (hE.2.2.1 x y ((hE' x y).1 hxy))
  · intro x' y'
    obtain ⟨x, rfl⟩ := h.surjective x'
    obtain ⟨y, rfl⟩ := h.surjective y'
    intro h1 h2
    rw [hE.2.2.2 x y ((hPu T T' hc x y).1 h1) ((hPu T.symm T'.symm hc' x y).1 h2)]
  · intro x'
    obtain ⟨x, rfl⟩ := h.surjective x'
    obtain ⟨i, hi⟩ := hM.1 x
    exact ⟨i, Set.mem_image_of_mem h hi⟩
  · intro i
    refine ⟨(hM.2.1 i).1.image h, ?_⟩
    show closure (interior (h '' R i)) = h '' R i
    rw [← h.image_interior, ← h.image_closure, (hM.2.1 i).2]
  · intro i j hij
    show Disjoint (interior (h '' R i)) (interior (h '' R j))
    rw [← h.image_interior, ← h.image_interior]
    exact (Set.disjoint_image_iff h.injective).2 (hM.2.2.1 i j hij)
  · intro i x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨y, hy, rfl⟩ := hy'
    obtain ⟨hxy, z, hz, hzu⟩ := hM.2.2.2.1 i x hx y hy
    refine ⟨(hE' x y).2 hxy, h z,
      ⟨(hP T T' hc (R i) x z).2 hz.1, (hP T.symm T'.symm hc' (R i) y z).2 hz.2⟩, ?_⟩
    rintro w' ⟨hw1, hw2⟩
    obtain ⟨w, rfl⟩ := h.surjective w'
    rw [hzu w ⟨(hP T T' hc (R i) x w).1 hw1, (hP T.symm T'.symm hc' (R i) y w).1 hw2⟩]
  · intro i j x' hx' hTx'
    obtain ⟨x, rfl⟩ := h.surjective x'
    have hxi : x ∈ interior (R i) := by
      rw [← h.injective.mem_set_image, h.image_interior]
      exact hx'
    have hTx : T x ∈ interior (R j) := by
      rw [← h.injective.mem_set_image, h.image_interior, hc0]
      exact hTx'
    obtain ⟨A, B⟩ := hM.2.2.2.2 i j x hxi hTx
    refine ⟨?_, ?_⟩
    · intro y' hy'
      obtain ⟨y, rfl⟩ := h.surjective y'
      have := A y ((hP T T' hc (R i) x y).1 hy')
      rw [← hc0 x, ← hc0 y]
      exact (hP T T' hc (R j) (T x) (T y)).2 this
    · intro y' hy'
      obtain ⟨y, rfl⟩ := h.surjective y'
      rw [← hc0 x] at hy'
      have := B y ((hP T.symm T'.symm hc' (R j) (T x) y).1 hy')
      rw [← hc0' y]
      exact (hP T.symm T'.symm hc' (R i) x (T.symm y)).2 this
  · intro δ hδ hd i
    apply Metric.hausdorffDist_le_of_mem_dist hδ
    · intro x hx
      exact ⟨h x, Set.mem_image_of_mem h hx, hd x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [dist_comm]; exact hd x⟩
