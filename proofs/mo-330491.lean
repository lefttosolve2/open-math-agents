import OMAStatements.S_mo_330491

namespace OMA.S_mo_330491_Proof

open CategoryTheory OMA.S_mo_330491

abbrev D : TopAddMon := ⟨ℕ⟩

def ap {X Y : TopAddMon} (f : X ⟶ Y) : ContinuousAddMonoidHom X Y := f

theorem ap_comp {X Y Z : TopAddMon} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    ap (f ≫ g) x = ap g (ap f x) := rfl

theorem ap_id {X : TopAddMon} (x : X) : ap (𝟙 X) x = x := rfl

theorem hom_ext' {X Y : TopAddMon} {f g : X ⟶ Y} (h : ∀ x, ap f x = ap g x) : f = g :=
  show ap f = ap g from ContinuousAddMonoidHom.ext h

def mult (X : TopAddMon) (x : X) : D ⟶ X :=
  (⟨multiplesHom X x, continuous_of_discreteTopology⟩ : ContinuousAddMonoidHom ℕ X)

theorem ap_mult (X : TopAddMon) (x : X) (n : ℕ) : ap (mult X x) n = n • x := by
  show multiplesHom X x n = n • x
  simp

theorem eq_mult {X : TopAddMon} (f : D ⟶ X) : f = mult X (ap f 1) := by
  apply hom_ext'
  intro n
  rw [ap_mult]
  have : (n : ℕ) = n • (1 : ℕ) := by simp
  conv_lhs => rw [this]
  exact map_nsmul (ap f) n 1

theorem bij_iff {X Z : TopAddMon} (e : X ⟶ Z) :
    Function.Bijective (fun k : D ⟶ X => k ≫ e) ↔ Function.Bijective (ap e) := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · have : mult X x ≫ e = mult X y ≫ e := by
        apply hom_ext'
        intro n
        rw [ap_comp, ap_comp, ap_mult, ap_mult, map_nsmul, map_nsmul, hxy]
      have h2 := hi this
      have h3 : ap (mult X x) 1 = ap (mult X y) 1 := congrArg (fun k : D ⟶ X => ap k 1) h2
      rwa [ap_mult, ap_mult, one_nsmul, one_nsmul] at h3
    · obtain ⟨k, hk⟩ := hs (mult Z z)
      refine ⟨ap k 1, ?_⟩
      have h3 : ap e (ap k 1) = ap (mult Z z) 1 := congrArg (fun k : D ⟶ Z => ap k 1) hk
      rwa [ap_mult, one_nsmul] at h3
  · rintro ⟨hi, hs⟩
    refine ⟨fun k k' hkk => ?_, fun f => ?_⟩
    · apply hom_ext'
      intro n
      apply hi
      exact congrArg (fun k : D ⟶ Z => ap k n) hkk
    · obtain ⟨x, hx⟩ := hs (ap f 1)
      refine ⟨mult X x, ?_⟩
      show mult X x ≫ e = f
      rw [eq_mult f]
      apply hom_ext'
      intro n
      rw [ap_comp, ap_mult, ap_mult, map_nsmul, hx]

theorem epi_of_surj {X Z : TopAddMon} (e : X ⟶ Z) (h : Function.Surjective (ap e)) :
    Epi e := by
  constructor
  intro W a b hab
  apply hom_ext'
  intro z
  obtain ⟨x, rfl⟩ := h z
  have := congrArg (fun k : X ⟶ W => ap k x) hab
  simpa [ap_comp] using this

theorem part1 (X Y : TopAddMon) (m : X ⟶ Y) (hm : StrongMono m ∨ IsExtremalMono m) :
    IsExtremalFor D m := by
  rcases hm with hm | hm
  · refine ⟨hm.mono, fun Z e g hfac hb => ?_⟩
    have hepi : Epi e := epi_of_surj e ((bij_iff e).1 hb).2
    have sq : CommSq (𝟙 X) e m g := ⟨by simp [hfac]⟩
    refine ⟨⟨sq.lift, sq.fac_left, ?_⟩⟩
    rw [← cancel_epi e, ← Category.assoc, sq.fac_left]
    simp
  · refine ⟨hm.1, fun Z e g hfac hb => hm.2 Z e g hfac ?_⟩
    exact epi_of_surj e ((bij_iff e).1 hb).2

theorem ap_usual (x : NNReal) : ap usualInclusion x = (x : ℝ) := rfl

theorem part2 : IsExtremalFor D usualInclusion := by
  refine ⟨⟨fun {W} a b hab => ?_⟩, fun Z e g hfac hb => ?_⟩
  · apply hom_ext'
    intro w
    have := congrArg (fun k => ap k w) hab
    exact NNReal.coe_injective this
  have hbij := (bij_iff e).1 hb
  have hg : ∀ x : NNReal, ap g (ap e x) = (x : ℝ) := fun x => by
    exact congrArg (fun k => ap k x) hfac
  have hnn : ∀ z : Z, 0 ≤ ap g z := fun z => by
    obtain ⟨x, rfl⟩ := hbij.2 z
    rw [hg]
    exact x.2
  let invH : Z →+ NNReal :=
    { toFun := fun z => Real.toNNReal (ap g z)
      map_zero' := by simp
      map_add' := fun z w => by
        simp only [map_add]
        exact Real.toNNReal_add (hnn z) (hnn w) }
  let inv : Z ⟶ usualNonnegative :=
    (⟨invH, continuous_real_toNNReal.comp (ap g).continuous⟩ : ContinuousAddMonoidHom Z NNReal)
  have hinv : ∀ z, ap inv z = Real.toNNReal (ap g z) := fun z => rfl
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply hom_ext'
    intro x
    rw [ap_comp, hinv, hg, ap_id]
    exact Real.toNNReal_coe
  · apply hom_ext'
    intro z
    obtain ⟨x, rfl⟩ := hbij.2 z
    rw [ap_comp, hinv, hg, ap_id, Real.toNNReal_coe]

theorem not_open_zero : ¬ IsOpen ({0} : Set NNReal) := by
  intro h
  have ho : IsOpen (Real.toNNReal ⁻¹' ({0} : Set NNReal)) :=
    continuous_real_toNNReal.isOpen_preimage _ h
  have hpre : Real.toNNReal ⁻¹' ({0} : Set NNReal) = Set.Iic 0 := by
    ext x
    simp
  rw [hpre] at ho
  rcases isClopen_iff.1 ⟨isClosed_Iic, ho⟩ with h1 | h1
  · have : (0 : ℝ) ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.2 (le_refl _)
    rw [h1] at this
    exact this
  · have : (1 : ℝ) ∈ Set.Iic (0 : ℝ) := by rw [h1]; trivial
    simp at this
    linarith

theorem part3 : ¬ IsExtremalFor D discreteInclusion := by
  intro h
  let _ : DiscreteTopology discreteNonnegative := ⟨rfl⟩
  let e : discreteNonnegative ⟶ usualNonnegative :=
    (⟨AddMonoidHom.id NNReal, continuous_of_discreteTopology⟩ :
      ContinuousAddMonoidHom discreteNonnegative NNReal)
  have he : ∀ x, ap e x = x := fun x => rfl
  have hfac : e ≫ usualInclusion = discreteInclusion := hom_ext' fun x => rfl
  have hb : Function.Bijective (fun k : D ⟶ discreteNonnegative => k ≫ e) :=
    (bij_iff e).2 ⟨fun x y hxy => hxy, fun z => ⟨z, rfl⟩⟩
  obtain ⟨inv, -, h2⟩ := (h.2 usualNonnegative e usualInclusion hfac hb).out
  have hinv : ∀ x, ap inv x = x := fun x => by
    exact congrArg (fun k => ap k x) h2
  have hc := (ap inv).continuous
  have ho : IsOpen ((ap inv) ⁻¹' ({0} : Set discreteNonnegative)) :=
    hc.isOpen_preimage _ (isOpen_discrete _)
  have hpre : ((ap inv) ⁻¹' ({0} : Set discreteNonnegative)) = ({0} : Set NNReal) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hinv]
    rfl
  rw [hpre] at ho
  exact not_open_zero ho

theorem key : ∃ D : TopAddMon,
    (∀ (X Y : TopAddMon) (m : X ⟶ Y),
      (StrongMono m ∨ IsExtremalMono m) → IsExtremalFor D m) ∧
    IsExtremalFor D usualInclusion ∧ ¬ IsExtremalFor D discreteInclusion :=
  ⟨D, part1, part2, part3⟩

end OMA.S_mo_330491_Proof

theorem OMA.solution : type_of% @OMA.S_mo_330491.main := OMA.S_mo_330491_Proof.key
