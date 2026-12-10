import OMAStatements.S_mo_357124

open OMA.S_mo_357124

namespace OMA.P_mo_357124

private lemma bddBelow_hausdorff (C₁ C₂ : Set Plane) :
    BddBelow (Set.range fun T : Plane ≃ᵢ Plane => Metric.hausdorffDist (T '' C₁) C₂) :=
  ⟨0, by rintro _ ⟨T, rfl⟩; exact Metric.hausdorffDist_nonneg⟩

private lemma hausdorffDist_image_isometry (T : Plane ≃ᵢ Plane) (A B : Set Plane) :
    Metric.hausdorffDist (T '' A) (T '' B) = Metric.hausdorffDist A B := by
  have hinf : ∀ x : Plane, Metric.infEDist (T x) (T '' B) = Metric.infEDist x B := by
    intro x
    simp only [Metric.infEDist, Set.mem_image]
    apply le_antisymm
    · apply le_iInf; intro b; apply le_iInf; intro hb
      exact iInf₂_le (T b) ⟨b, hb, rfl⟩ |>.trans (le_of_eq (T.edist_eq x b))
    · apply le_iInf; intro y; apply le_iInf; rintro ⟨b, hb, rfl⟩
      exact (iInf₂_le b hb).trans (le_of_eq (T.edist_eq x b).symm)
  have h1 : (⨆ x ∈ T '' A, Metric.infEDist x (T '' B)) = ⨆ x ∈ A, Metric.infEDist x B := by
    simp only [iSup_image, hinf]
  have h2 : (⨆ y ∈ T '' B, Metric.infEDist y (T '' A)) = ⨆ y ∈ B, Metric.infEDist y A := by
    have hinf' : ∀ y : Plane, Metric.infEDist (T y) (T '' A) = Metric.infEDist y A := by
      intro y
      simp only [Metric.infEDist, Set.mem_image]
      apply le_antisymm
      · apply le_iInf; intro a; apply le_iInf; intro ha
        exact iInf₂_le (T a) ⟨a, ha, rfl⟩ |>.trans (le_of_eq (T.edist_eq y a))
      · apply le_iInf; intro x; apply le_iInf; rintro ⟨a, ha, rfl⟩
        exact (iInf₂_le a ha).trans (le_of_eq (T.edist_eq y a).symm)
    simp only [iSup_image, hinf']
  simp only [Metric.hausdorffDist, Metric.hausdorffEDist, h1, h2]

private lemma part1 (C₁ C₂ : Set Plane) : 0 ≤ isoDiff C₁ C₂ := by
  unfold isoDiff
  exact le_ciInf fun T => Metric.hausdorffDist_nonneg

private lemma part2 (C : Set Plane) : isoDiff C C = 0 := by
  apply le_antisymm _ (part1 C C)
  unfold isoDiff
  have hrefl : (IsometryEquiv.refl Plane) '' C = C := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨x, hx, rfl⟩⟩
  calc
    (⨅ T : Plane ≃ᵢ Plane, Metric.hausdorffDist (T '' C) C)
      ≤ Metric.hausdorffDist ((IsometryEquiv.refl Plane) '' C) C :=
        ciInf_le (bddBelow_hausdorff C C) (IsometryEquiv.refl Plane)
    _ = 0 := by rw [hrefl, Metric.hausdorffDist_self_zero]

private lemma part3 (C₁ C₂ : Set Plane) (S T : Plane ≃ᵢ Plane) :
    isoDiff (S '' C₁) (T '' C₂) = isoDiff C₁ C₂ := by
  unfold isoDiff
  apply le_antisymm
  · apply le_ciInf
    intro U
    let V : Plane ≃ᵢ Plane := (S.symm.trans U).trans T
    calc
      (⨅ W : Plane ≃ᵢ Plane, Metric.hausdorffDist (W '' (S '' C₁)) (T '' C₂))
        ≤ Metric.hausdorffDist (V '' (S '' C₁)) (T '' C₂) :=
          ciInf_le (bddBelow_hausdorff (S '' C₁) (T '' C₂)) V
      _ = Metric.hausdorffDist (T '' (U '' C₁)) (T '' C₂) := by
          congr 1
          ext x
          simp [V, Set.mem_image]
      _ = Metric.hausdorffDist (U '' C₁) C₂ := hausdorffDist_image_isometry T (U '' C₁) C₂
  · apply le_ciInf
    intro V
    let U : Plane ≃ᵢ Plane := (S.trans V).trans T.symm
    calc
      (⨅ W : Plane ≃ᵢ Plane, Metric.hausdorffDist (W '' C₁) C₂)
        ≤ Metric.hausdorffDist (U '' C₁) C₂ := ciInf_le (bddBelow_hausdorff C₁ C₂) U
      _ = Metric.hausdorffDist (T '' (U '' C₁)) (T '' C₂) :=
          (hausdorffDist_image_isometry T (U '' C₁) C₂).symm
      _ = Metric.hausdorffDist (V '' (S '' C₁)) (T '' C₂) := by
          congr 1
          ext x
          simp [U, Set.mem_image]

private lemma part4 (C₁ C₂ : Set Plane) : isoDiff C₁ C₂ = isoDiff C₂ C₁ := by
  unfold isoDiff
  apply le_antisymm
  · apply le_ciInf
    intro T
    calc
      (⨅ U : Plane ≃ᵢ Plane, Metric.hausdorffDist (U '' C₁) C₂)
        ≤ Metric.hausdorffDist (T.symm '' C₁) C₂ := ciInf_le (bddBelow_hausdorff C₁ C₂) T.symm
      _ = Metric.hausdorffDist (T '' (T.symm '' C₁)) (T '' C₂) :=
          (hausdorffDist_image_isometry T (T.symm '' C₁) C₂).symm
      _ = Metric.hausdorffDist C₁ (T '' C₂) := by
          congr 1
          ext x
          simp [Set.mem_image]
      _ = Metric.hausdorffDist (T '' C₂) C₁ := Metric.hausdorffDist_comm
  · apply le_ciInf
    intro T
    calc
      (⨅ U : Plane ≃ᵢ Plane, Metric.hausdorffDist (U '' C₂) C₁)
        ≤ Metric.hausdorffDist (T.symm '' C₂) C₁ := ciInf_le (bddBelow_hausdorff C₂ C₁) T.symm
      _ = Metric.hausdorffDist (T '' (T.symm '' C₂)) (T '' C₁) :=
          (hausdorffDist_image_isometry T (T.symm '' C₂) C₁).symm
      _ = Metric.hausdorffDist C₂ (T '' C₁) := by
          congr 1
          ext x
          simp [Set.mem_image]
      _ = Metric.hausdorffDist (T '' C₁) C₂ := Metric.hausdorffDist_comm

private lemma part5 (C₁ C₂ C₃ : Set Plane)
    (h1 : C₁.Nonempty) (h2 : C₂.Nonempty) (_h3 : C₃.Nonempty)
    (b1 : Bornology.IsBounded C₁) (b2 : Bornology.IsBounded C₂) (_b3 : Bornology.IsBounded C₃) :
    isoDiff C₁ C₃ ≤ isoDiff C₁ C₂ + isoDiff C₂ C₃ := by
  have hstep : ∀ T₁ T₂ : Plane ≃ᵢ Plane,
      isoDiff C₁ C₃ ≤ Metric.hausdorffDist (T₁ '' C₁) C₂ + Metric.hausdorffDist (T₂ '' C₂) C₃ := by
    intro T₁ T₂
    have hcomp : (T₁.trans T₂) '' C₁ = T₂ '' (T₁ '' C₁) := by
      ext x; simp [Set.mem_image]
    have h1' : ((T₁.trans T₂) '' C₁).Nonempty := h1.image _
    have h2' : (T₂ '' C₂).Nonempty := h2.image _
    have b1' : Bornology.IsBounded ((T₁.trans T₂) '' C₁) :=
      (T₁.trans T₂).isometry.lipschitz.isBounded_image b1
    have b2' : Bornology.IsBounded (T₂ '' C₂) :=
      T₂.isometry.lipschitz.isBounded_image b2
    calc
      isoDiff C₁ C₃
        ≤ Metric.hausdorffDist ((T₁.trans T₂) '' C₁) C₃ :=
          ciInf_le (bddBelow_hausdorff C₁ C₃) (T₁.trans T₂)
      _ ≤ Metric.hausdorffDist ((T₁.trans T₂) '' C₁) (T₂ '' C₂) +
            Metric.hausdorffDist (T₂ '' C₂) C₃ :=
          Metric.hausdorffDist_triangle
            (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded h1' h2' b1' b2')
      _ = Metric.hausdorffDist (T₂ '' (T₁ '' C₁)) (T₂ '' C₂) +
            Metric.hausdorffDist (T₂ '' C₂) C₃ := by rw [hcomp]
      _ = Metric.hausdorffDist (T₁ '' C₁) C₂ + Metric.hausdorffDist (T₂ '' C₂) C₃ := by
          rw [hausdorffDist_image_isometry T₂ (T₁ '' C₁) C₂]
  have hle1 : ∀ T₂ : Plane ≃ᵢ Plane,
      isoDiff C₁ C₃ - Metric.hausdorffDist (T₂ '' C₂) C₃ ≤ isoDiff C₁ C₂ := by
    intro T₂
    rw [show isoDiff C₁ C₂ = ⨅ T₁ : Plane ≃ᵢ Plane, Metric.hausdorffDist (T₁ '' C₁) C₂ from rfl]
    apply le_ciInf
    intro T₁
    linarith [hstep T₁ T₂]
  have hle2 : isoDiff C₁ C₃ - isoDiff C₁ C₂ ≤ isoDiff C₂ C₃ := by
    rw [show isoDiff C₂ C₃ = ⨅ T₂ : Plane ≃ᵢ Plane, Metric.hausdorffDist (T₂ '' C₂) C₃ from rfl]
    apply le_ciInf
    intro T₂
    linarith [hle1 T₂]
  linarith

private lemma diam_sub_le_two_hausdorff {A B : Set Plane}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (bA : Bornology.IsBounded A) (bB : Bornology.IsBounded B) :
    Metric.diam A - Metric.diam B ≤ 2 * Metric.hausdorffDist A B := by
  have hle : Metric.diam A ≤ Metric.diam B + 2 * Metric.hausdorffDist A B := by
    apply Metric.diam_le_of_forall_dist_le
    · exact add_nonneg Metric.diam_nonneg (mul_nonneg (by norm_num) Metric.hausdorffDist_nonneg)
    · intro x hx y hy
      have hε : ∀ ε > 0, dist x y ≤ Metric.diam B + 2 * Metric.hausdorffDist A B + 2 * ε := by
        intro ε hε
        have hlt_x : Metric.infDist x B < Metric.hausdorffDist A B + ε := by
          have h1 : Metric.infDist x B ≤ Metric.hausdorffDist A B :=
            Metric.infDist_le_hausdorffDist_of_mem hx
              (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB bA bB)
          linarith
        have hlt_y : Metric.infDist y B < Metric.hausdorffDist A B + ε := by
          have h1 : Metric.infDist y B ≤ Metric.hausdorffDist A B :=
            Metric.infDist_le_hausdorffDist_of_mem hy
              (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB bA bB)
          linarith
        obtain ⟨bx, hbx, hdx⟩ := (Metric.infDist_lt_iff hB).mp hlt_x
        obtain ⟨by_, hby, hdy⟩ := (Metric.infDist_lt_iff hB).mp hlt_y
        have hdb : dist bx by_ ≤ Metric.diam B := Metric.dist_le_diam_of_mem bB hbx hby
        have htri1 : dist x y ≤ dist x bx + dist bx y := dist_triangle x bx y
        have htri2 : dist bx y ≤ dist bx by_ + dist by_ y := dist_triangle bx by_ y
        rw [dist_comm by_ y] at htri2
        linarith
      by_contra hgt
      push Not at hgt
      set δ := (dist x y - (Metric.diam B + 2 * Metric.hausdorffDist A B)) / 4
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hcontra := hε δ hδ
      dsimp [δ] at hcontra
      linarith
  linarith

private lemma part6 (C₁ C₂ : Set Plane)
    (h1 : C₁.Nonempty) (h2 : C₂.Nonempty)
    (b1 : Bornology.IsBounded C₁) (b2 : Bornology.IsBounded C₂) :
    |Metric.diam C₁ - Metric.diam C₂| ≤ 2 * isoDiff C₁ C₂ := by
  have hle : ∀ T : Plane ≃ᵢ Plane,
      |Metric.diam C₁ - Metric.diam C₂| ≤ 2 * Metric.hausdorffDist (T '' C₁) C₂ := by
    intro T
    have hdiamT : Metric.diam (T '' C₁) = Metric.diam C₁ := T.isometry.diam_image C₁
    have h1' : (T '' C₁).Nonempty := h1.image _
    have b1' : Bornology.IsBounded (T '' C₁) := T.isometry.lipschitz.isBounded_image b1
    rw [abs_le]
    constructor
    · have h := diam_sub_le_two_hausdorff h2 h1' b2 b1'
      rw [hdiamT, Metric.hausdorffDist_comm] at h
      linarith
    · have h := diam_sub_le_two_hausdorff h1' h2 b1' b2
      rw [hdiamT] at h
      linarith
  have hhalf : |Metric.diam C₁ - Metric.diam C₂| / 2 ≤ isoDiff C₁ C₂ := by
    unfold isoDiff
    apply le_ciInf
    intro T
    linarith [hle T]
  linarith

end OMA.P_mo_357124

theorem OMA.solution : type_of% @OMA.S_mo_357124.main :=
  ⟨OMA.P_mo_357124.part1, OMA.P_mo_357124.part2, OMA.P_mo_357124.part3,
   OMA.P_mo_357124.part4, OMA.P_mo_357124.part5, OMA.P_mo_357124.part6⟩
