import OMAStatements.S_mo_83941

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_83941 (laplacian gradient)

namespace OMA.MarkovGreen

lemma intBound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ := by
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x

lemma mulInt {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |g x| ≤ D) :
    Integrable (fun x => f x * g x) μ := by
  apply intBound μ (hf.mul hg) (C := C * D)
  intro x
  change |f x * g x| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

lemma gradBound {S : Type*} {f : S → ℝ} {F : ℝ} (hF : ∀ x, |f x| ≤ F)
    (z : S × S) : |S_mo_83941.gradient f z| ≤ F + F := by
  unfold S_mo_83941.gradient
  refine le_trans ?_ (add_le_add (hF z.2) (hF z.1))
  simpa only [Real.norm_eq_abs] using norm_sub_le (f z.2) (f z.1)

lemma swapInt {S : Type*} [MeasurableSpace S] (M : Measure (S × S)) (A : Set S)
    {q : S × S → ℝ} (hq : ∀ z, q z.swap = -q z) :
    (∫ z in A ×ˢ A, q z ∂(M.map Prod.swap)) = -(∫ z in A ×ˢ A, q z ∂M) := by
  have hpre : Prod.swap ⁻¹' (A ×ˢ A) = A ×ˢ A := by
    ext z
    exact and_comm
  have hmap := (MeasurableEquiv.prodComm (α := S) (β := S)).measurableEmbedding.setIntegral_map
    (μ := M) q (A ×ˢ A)
  change (∫ z in A ×ˢ A, q z ∂(M.map Prod.swap)) =
    (∫ z in Prod.swap ⁻¹' (A ×ˢ A), q z.swap ∂M) at hmap
  rw [hmap, hpre]
  simp_rw [hq, integral_neg]

lemma splitInt {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]
    (π : Measure S) [IsProbabilityMeasure π] {A : Set S} (hA : MeasurableSet A)
    {k : S × S → ℝ} (hk : Integrable k (π.compProd P)) :
    (∫ x in A, (∫ y, k (x, y) ∂(P x)) ∂π) =
      (∫ z in A ×ˢ A, k z ∂(π.compProd P)) +
      (∫ z in A ×ˢ Aᶜ, k z ∂(π.compProd P)) := by
  have hu : (A ×ˢ A) ∪ (A ×ˢ Aᶜ) = A ×ˢ (univ : Set S) := by
    rw [← prod_union, union_compl_self]
  have hd : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact hz'.2 hz.2
  rw [← setIntegral_union hd (hA.prod hA.compl) hk.integrableOn hk.integrableOn, hu]
  rw [Measure.setIntegral_compProd hA MeasurableSet.univ hk.integrableOn]
  simp only [Measure.restrict_univ]

end OMA.MarkovGreen

open OMA.MarkovGreen

theorem OMA.solution : type_of% @OMA.S_mo_83941.main := by
  intro S _ _ _ _ P _ _ π _ A hA f g hf hg hfBound hgBound
  obtain ⟨F, hF⟩ := hfBound
  obtain ⟨G, hG⟩ := hgBound
  let M := π.compProd P
  let k : S × S → ℝ := fun z => gradient f z * g z.1
  let p : S × S → ℝ := fun z => gradient f z * gradient g z
  let q : S × S → ℝ := fun z => gradient f z * ((g z.1 + g z.2) / 2)
  change (∫ x in A, laplacian P f x * g x ∂π) =
    -(1 / 2 : ℝ) * (∫ z in A ×ˢ A, p z ∂M) +
      ((∫ z in A ×ˢ A, q z ∂M) - (∫ z in A ×ˢ A, q z ∂(M.map Prod.swap))) / 2 +
      (∫ z in A ×ˢ Aᶜ, k z ∂M)
  have hd : Measurable (gradient f) := (hf.comp measurable_snd).sub (hf.comp measurable_fst)
  have he : Measurable (gradient g) := (hg.comp measurable_snd).sub (hg.comp measurable_fst)
  have hk : Integrable k M := mulInt M hd (hg.comp measurable_fst) (gradBound hF) (fun z => hG z.1)
  have hp : Integrable p M := mulInt M hd he (gradBound hF) (gradBound hG)
  have hq : Integrable q M := by
    refine mulInt M hd (((hg.comp measurable_fst).add (hg.comp measurable_snd)).div_const 2)
      (gradBound hF) (D := G) ?_
    intro z
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h := abs_add_le (g z.1) (g z.2)
    linarith [hG z.1, hG z.2]
  have hswap := swapInt M A (q := q) (by
    intro z
    dsimp [q, S_mo_83941.gradient, Prod.swap]
    ring)
  have hlap (x : S) : laplacian P f x * g x = ∫ y, k (x, y) ∂(P x) := by
    change ((∫ y, f y ∂(P x)) - f x) * g x = ∫ y, (f y - f x) * g x ∂(P x)
    rw [integral_mul_const, integral_sub (intBound (P x) hf hF) (integrable_const (f x))]
    simp
  have hint : (∫ z in A ×ˢ A, k z ∂M) =
      -(1 / 2 : ℝ) * (∫ z in A ×ˢ A, p z ∂M) + (∫ z in A ×ˢ A, q z ∂M) := by
    calc
      (∫ z in A ×ˢ A, k z ∂M) = ∫ z in A ×ˢ A, -(1 / 2 : ℝ) * p z + q z ∂M := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by dsimp [k, p, q, S_mo_83941.gradient]; ring
      _ = _ := by
        rw [integral_add (hp.restrict.const_mul _) hq.restrict, integral_const_mul]
  rw [integral_congr_ae (ae_of_all _ hlap), splitInt P π hA hk, hint, hswap]
  ring
