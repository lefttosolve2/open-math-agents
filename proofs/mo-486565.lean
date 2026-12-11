import OMAStatements.S_mo_486565
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Module OMA.S_mo_486565

private def a : FiniteGroup := Equiv.swap 0 1
private def b : FiniteGroup := Equiv.swap 1 2

-- In terms of right translations R, this is (1 + R_a) R_b (1 - R_a).
private noncomputable def offDiagonal : (FiniteGroup → ℂ) →ₗ[ℂ] (FiniteGroup → ℂ) where
  toFun f x := f (x * b) - f (x * b * a) + f (x * a * b) - f (x * a * b * a)
  map_add' f g := by ext x; simp only [Pi.add_apply]; abel
  map_smul' c f := by ext x; simp only [Pi.smul_apply, smul_sub, smul_add, RingHom.id_apply]

private lemma offDiagonal_square (f : FiniteGroup → ℂ) : offDiagonal (offDiagonal f) = 0 := by
  have ha (x : FiniteGroup) : x * a * a = x := by simp [a, mul_assoc]
  have h (x : FiniteGroup) : offDiagonal f (x * a) = offDiagonal f x := by
    change f (x * a * b) - f (x * a * b * a) + f (x * a * a * b) -
      f (x * a * a * b * a) = _
    rw [ha]
    change _ = f (x * b) - f (x * b * a) + f (x * a * b) - f (x * a * b * a)
    abel
  ext x
  change offDiagonal f (x * b) - offDiagonal f (x * b * a) +
    offDiagonal f (x * a * b) - offDiagonal f (x * a * b * a) = 0
  rw [h, h]
  abel

private lemma offDiagonal_ne_zero : offDiagonal ≠ 0 := by
  classical
  have h₁ : b * a ≠ b := by decide
  have h₂ : a * b ≠ b := by decide
  have h₃ : a * b * a ≠ b := by decide
  intro hz
  have he := congrArg (fun N : (FiniteGroup → ℂ) →ₗ[ℂ] (FiniteGroup → ℂ) =>
    N (fun y => if y = b then 1 else 0) 1) hz
  change (if 1 * b = b then (1 : ℂ) else 0) - (if 1 * b * a = b then 1 else 0) +
    (if 1 * a * b = b then 1 else 0) - (if 1 * a * b * a = b then 1 else 0) = 0 at he
  simp [h₁, h₂, h₃] at he

private lemma squareZero_obstructs_monomial {V ι : Type} [AddCommGroup V] [Module ℂ V]
    (B : Basis ι ℂ V) (N : V →ₗ[ℂ] V) (hsq : ∀ v, N (N v) = 0) (hne : N ≠ 0) :
    ¬ ∃ (c : ι → ℂ) (ψ : ι → ι), ∀ i, (LinearMap.id + N : V →ₗ[ℂ] V) (B i) = c i • B (ψ i) := by
  classical
  rintro ⟨c, ψ, hD⟩
  have hN (i : ι) : N (B i) = c i • B (ψ i) - B i := by
    specialize hD i
    change B i + N (B i) = _ at hD
    exact eq_sub_of_add_eq (by simpa [add_comm] using hD)
  apply hne
  apply B.ext
  intro i
  have hh := hsq (B i)
  rw [hN i, map_sub, map_smul, hN (ψ i), hN i] at hh
  have hcoeff (j : ι) :
      c i * (c (ψ i) * (if ψ (ψ i) = j then 1 else 0) -
        (if ψ i = j then 1 else 0)) -
        (c i * (if ψ i = j then 1 else 0) - (if i = j then 1 else 0)) = 0 := by
    have h := congrArg (fun v => B.repr v j) hh
    simpa [Basis.repr_self, Finsupp.single_apply, smul_eq_mul] using h
  by_cases hi : ψ i = i
  · have hc : c i = 1 := by
      have h := hcoeff i
      simp [hi] at h
      have hz : (c i - 1) * (c i - 1) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)
    simp [hN, hi, hc]
  · have hi' : ψ (ψ i) = i := by
      by_contra h
      simpa [hi, h] using hcoeff i
    have hj := hcoeff (ψ i)
    simp [hi', Ne.symm hi] at hj
    have hc : c i = 0 := by linear_combination -hj / 2
    simpa [hi, hi', hc] using hcoeff i

private lemma character_memLp {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (χ : G →* Circle) (hχ : Continuous χ) :
    MemLp (fun x => (χ x : ℂ)) 2 μ :=
  (memLp_const (1 : ℂ)).of_le (continuous_subtype_val.comp hχ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      change ‖(χ x : ℂ)‖ ≤ ‖(1 : ℂ)‖
      rw [Circle.norm_coe, norm_one])

private lemma characterVector_ae {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (χ : G →* Circle) (hχ : Continuous χ) :
    characterVector μ χ hχ =ᵐ[μ] fun x => (χ x : ℂ) :=
  (character_memLp μ χ hχ).coeFn_toLp

private lemma character_translate {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (χ : G →* Circle) (hχ : Continuous χ) (g : G) :
    translate μ g (characterVector μ χ hχ) = (χ g : ℂ) • characterVector μ χ hχ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (characterVector μ χ hχ)
    (measurePreserving_mul_left μ g), Lp.coeFn_smul (χ g : ℂ) (characterVector μ χ hχ),
    characterVector_ae μ χ hχ, (measurePreserving_mul_left μ g).quasiMeasurePreserving.ae
      (characterVector_ae μ χ hχ)] with x ht hs hx hg
  change characterVector μ χ hχ (g * x) = (χ (g * x) : ℂ) at hg
  change (translate μ g (characterVector μ χ hχ)) x =
    characterVector μ χ hχ (g * x) at ht
  change ((χ g : ℂ) • characterVector μ χ hχ : Lp ℂ 2 μ) x =
    (χ g : ℂ) * characterVector μ χ hχ x at hs
  change (translate μ g (characterVector μ χ hχ)) x =
    ((χ g : ℂ) • characterVector μ χ hχ : Lp ℂ 2 μ) x
  rw [ht, hg, hs, hx, map_mul, Circle.coe_mul]

theorem OMA.solution : type_of% @OMA.S_mo_486565.main := by
  constructor
  · refine ⟨LinearMap.id + offDiagonal, ?_, fun _ B =>
      squareZero_obstructs_monomial B offDiagonal offDiagonal_square offDiagonal_ne_zero⟩
    intro g f
    ext x
    simp [finiteTranslate, offDiagonal, mul_assoc]
  · intro G _ _ _ _ _ _ μ _ _ E D hEquiv χ hχ hDom
    let v : E := ⟨characterVector μ χ hχ, hDom⟩
    have hEig (g : G) : translate μ g (D v) = (χ g : ℂ) • D v := by
      have ht := character_translate μ χ hχ g
      have hMem : translate μ g v.1 ∈ E := ht ▸ E.smul_mem (χ g : ℂ) hDom
      have hLift : (⟨translate μ g v.1, hMem⟩ : E) = (χ g : ℂ) • v := Subtype.ext ht
      rw [← hEquiv g v hMem, hLift, map_smul]
    let h := (Lp.aestronglyMeasurable (D v))
    let f : G → ℂ := h.mk (D v)
    have hf : (D v : G → ℂ) =ᵐ[μ] f := h.ae_eq_mk
    have hfm : Measurable f := h.stronglyMeasurable_mk.measurable
    -- Dividing by the character turns its eigenvalue equation into invariance.
    let q : G → ℂ := fun x => (χ x : ℂ)⁻¹ * f x
    have hχm : Measurable (fun x => (χ x : ℂ)) := (continuous_subtype_val.comp hχ).measurable
    have hqm : Measurable q := hχm.inv.mul hfm
    have hn (x : G) : (χ x : ℂ) ≠ 0 := by
      intro hz
      have hh := Circle.norm_coe (χ x)
      simp [hz] at hh
    have hInv (g : G) : ∀ᵐ x ∂μ, q (g * x) = q x := by
      have hh := Lp.coeFn_compMeasurePreserving (D v) (measurePreserving_mul_left μ g)
      rw [show Lp.compMeasurePreserving (g * ·) (measurePreserving_mul_left μ g) (D v) =
          translate μ g (D v) from rfl, hEig g] at hh
      filter_upwards [hh, Lp.coeFn_smul (χ g : ℂ) (D v), hf,
        (measurePreserving_mul_left μ g).quasiMeasurePreserving.ae hf] with x hx hs hfx hfg
      have hfxg : f (g * x) = (χ g : ℂ) * f x := by
        change (D v) (g * x) = f (g * x) at hfg
        exact hfg.symm.trans (hx.symm.trans (hs.trans (congrArg ((χ g : ℂ) * ·) hfx)))
      dsimp [q]
      rw [hfxg, map_mul, Circle.coe_mul]
      field_simp [hn g, hn x]
    -- Fubini gives a single x₀ whose right translates have the same value almost everywhere.
    have hSet : MeasurableSet {p : G × G | q (p.1 * p.2) = q p.2} :=
      measurableSet_eq_fun (hqm.comp (measurable_fst.mul measurable_snd)) (hqm.comp measurable_snd)
    obtain ⟨x₀, hx₀⟩ := ((Measure.ae_ae_comm (μ := μ) (ν := μ) hSet).mp
      (Filter.Eventually.of_forall hInv)).exists
    have hRight : MeasurePreserving (· * x₀) μ μ := by
      simpa only [mul_comm] using measurePreserving_mul_left μ x₀
    have hConst : ∀ᵐ y ∂μ, q y = q x₀ := by
      rw [← hRight.map_eq, ae_map_iff hRight.measurable.aemeasurable
        (measurableSet_eq_fun hqm measurable_const)]
      exact hx₀
    refine ⟨q x₀, Lp.ext ?_⟩
    filter_upwards [hf, hConst, Lp.coeFn_smul (q x₀) (characterVector μ χ hχ),
      characterVector_ae μ χ hχ] with x hfx hqx hs hcv
    change (D v) x = _
    rw [hfx, hs]
    change f x = q x₀ * characterVector μ χ hχ x
    rw [hcv, ← hqx]
    dsimp [q]
    field_simp [hn x]
