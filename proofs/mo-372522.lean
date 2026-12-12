import OMAStatements.S_mo_372522

open MeasureTheory Module Matrix OMA.S_mo_372522
open scoped Kronecker
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Continuity and a finite-dimensional space containing all right translates. -/
private def Good (f : G → ℂ) : Prop :=
  Continuous f ∧ ∃ V : Submodule ℂ (G → ℂ), V.FG ∧ ∀ h : G, (fun g => f (g * h)) ∈ V

private lemma constantGood (c : ℂ) : Good (fun _ : G => c) :=
  ⟨continuous_const, _, Submodule.fg_span_singleton (fun _ : G => c),
    fun _ => Submodule.subset_span (Set.mem_singleton _)⟩

private lemma Good.mul {f k : G → ℂ} (hf : Good f) (hk : Good k) :
    Good (fun g => f g * k g) := by
  obtain ⟨cf,V,v,h⟩ := hf
  obtain ⟨ck,W,w,l⟩ := hk
  exact ⟨cf.mul ck, V * W, v.mul w, fun a => Submodule.mul_mem_mul (h a) (l a)⟩

private lemma Good.add {f k : G → ℂ} (hf : Good f) (hk : Good k) :
    Good (fun g => f g + k g) := by
  obtain ⟨cf,V,v,h⟩ := hf
  obtain ⟨ck,W,w,l⟩ := hk
  exact ⟨cf.add ck, V ⊔ W, v.sup w, fun a => Submodule.mem_sup.mpr
    ⟨_,h a,_,l a,rfl⟩⟩

private lemma sumGood {I : Type} [Fintype I] (f : I → G → ℂ) (hf : ∀ i, Good (f i)) :
    Good (fun g => ∑ i, f i g) := by
  classical
  suffices ∀ s : Finset I, Good (fun g => ∑ i ∈ s, f i g) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (constantGood (G := G) 0)
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih

private lemma prodGood {I : Type} [Fintype I] (f : I → G → ℂ) (hf : ∀ i, Good (f i)) :
    Good (fun g => ∏ i, f i g) := by
  classical
  suffices ∀ s : Finset I, Good (fun g => ∏ i ∈ s, f i g) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (constantGood (G := G) 1)
  | @insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hf a).mul ih

private lemma coord {d : ℕ} (U : G →* Matrix (Fin d) (Fin d) ℂ) (hu : Continuous U)
    (i j : Fin d) (σ : ℂ →+* ℂ) (hs : Continuous σ) :
    Good (fun g => σ (U g i j)) := by
  let v := fun k (g : G) => σ (U g i k)
  refine ⟨hs.comp (by fun_prop), Submodule.span ℂ (Set.range v),
    Submodule.fg_span (Set.finite_range v), fun h => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun k => σ (U h k j), ?_⟩
  ext g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, map_mul, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma entryGood {d n : ℕ} (U : G →* Matrix (Fin d) (Fin d) ℂ) (hu : Continuous U)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    Good (fun g => entry X i j (U g)) := by
  have a (r s : Fin d) : Good (fun g => U g r s) := coord U hu r s (RingHom.id ℂ) continuous_id
  have b (r s : Fin d) : Good (fun g => star (U g r s)) :=
    coord U hu r s (starRingEnd ℂ) continuous_star
  simp only [entry, Matrix.mul_apply, kroneckerMap_apply, Matrix.map_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply]
  apply prodGood
  intro k
  apply sumGood
  intro t
  apply Good.mul
  · apply sumGood
    intro u
    exact ((a _ _).mul (b _ _)).mul (constantGood _)
  · exact (b _ _).mul (a _ _)

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma sample {G V : Type} [AddCommGroup V] [Module ℂ V] (p : G → V)
    (hp : (Submodule.span ℂ (Set.range p)).FG) :
    ∃ (I : Type) (_ : Fintype I) (x : I → G),
      Submodule.span ℂ (Set.range (p ∘ x)) = Submodule.span ℂ (Set.range p) := by
  classical
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hp
  choose x hx using fun i : ↥s => hs i.property
  refine ⟨↥s, inferInstance, x, ?_⟩
  rw [he]
  congr 1
  ext y
  exact ⟨by rintro ⟨i,rfl⟩; change p (x i) ∈ s; rw [hx]; exact i.property,
    fun hy => ⟨⟨y,hy⟩, hx _⟩⟩

private lemma full {G : Type} [Group G] (f : G → ℂ) [FiniteDimensional ℂ (space f)] :
    Submodule.span ℂ (Set.range (point f)) = ⊤ := by
  apply top_unique
  intro u _
  by_contra hn
  obtain ⟨L,hu,hL⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ (space f)).surjective L
  have hv : v = 0 := by
    ext g
    exact LinearMap.mem_ker.mp (hL (Submodule.subset_span (Set.mem_range_self g)))
  exact hu (by rw [hv,map_zero]; rfl)

private lemma grids {f : G → ℂ} (hf : Good f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : I → G) (h : J → G),
      grid f x h := by
  obtain ⟨_,V,hV,ht⟩ := hf
  have hd : (Submodule.span ℂ (Set.range (diffRow f))).FG := by
    apply hV.of_le
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    have h1 : f ∈ V := by simpa using ht 1
    exact V.sub_mem (ht h) h1
  let : FiniteDimensional ℂ (space f) :=
    (Submodule.fg_iff_finiteDimensional _).mp (hd.sup (Submodule.fg_span_singleton _))
  obtain ⟨J,j,h,hh⟩ := sample _ hd
  obtain ⟨I,i,x,hx⟩ := sample (point f) ((Submodule.fg_iff_finiteDimensional _).mpr inferInstance)
  exact ⟨I,J,i,j,x,h,hh,hx.trans (full f)⟩

include μ in
/-- Integration against the inverse image measure kills right differences but preserves one. -/
private lemma separateOne {f : G → ℂ} (cf : Continuous f) :
    (1 : G → ℂ) ∉ Submodule.span ℂ (Set.range (diffRow f)) := by
  let : IsProbabilityMeasure μ.inv := ⟨by simp [Measure.inv_apply]⟩
  have aux (k : G → ℂ) (hk : k ∈ Submodule.span ℂ (Set.range (diffRow f))) :
      Integrable k μ.inv ∧ (∫ g, k g ∂μ.inv) = 0 := by
    induction hk using Submodule.span_induction with
    | mem k h =>
      obtain ⟨a,rfl⟩ := h
      have h1 : Integrable f μ.inv :=
        cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun g => f (g * a)) μ.inv :=
        (cf.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact ⟨h2.sub h1, (integral_sub h2 h1).trans (by rw [integral_mul_right_eq_self, sub_self])⟩
    | zero => exact ⟨integrable_zero _ _ _, by simp⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1, (integral_add hx.1 hy.1).trans (by rw [hx.2,hy.2,add_zero])⟩
    | smul a x _ hx =>
      exact ⟨hx.1.const_mul a, (integral_const_mul a x).trans (by rw [hx.2,mul_zero])⟩
  intro h
  simpa using (aux 1 h).2

variable {I J : Type} [Fintype I] {x : I → G} {h : J → G} {f : G → ℂ}

include μ in
private lemma solvable (cf : Continuous f) (gr : grid f x h) :
    ∃ w, weights f x h w := by
  obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem (separateOne μ cf)
  let P : Dual ℂ (space f) := (L 1)⁻¹ • L.comp (space f).subtype
  have hp : P ∈ Submodule.span ℂ (Set.range (point f ∘ x)) := by
    rw [gr.2]; exact Submodule.mem_top
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hp
  have e (k : G → ℂ) (hk : k ∈ space f) : ∑ a, w a * k (x a) = (L 1)⁻¹ * L k := by
    have he := DFunLike.congr_fun hw (⟨k,hk⟩ : space f)
    rw [LinearMap.sum_apply] at he
    exact he
  refine ⟨w, ?_, fun j => ?_⟩
  · have hs := e 1 (le_sup_right (b := Submodule.span ℂ {(1 : G → ℂ)})
      (Submodule.subset_span (Set.mem_singleton _)))
    simpa [hn] using hs
  · have hd : diffRow f (h j) ∈ Submodule.span ℂ (Set.range (diffRow f)) :=
      Submodule.subset_span (Set.mem_range_self _)
    have hz : L (diffRow f (h j)) = 0 := hL hd
    exact (e (diffRow f (h j)) (Submodule.mem_sup.mpr ⟨_,hd,0,Submodule.zero_mem _,add_zero _⟩)).trans (by rw [hz,mul_zero])

include μ in
/-- Average the translated quadrature identity in the translation variable. -/
private lemma formula (cf : Continuous f) (gr : grid f x h) (w : I → ℂ)
    (hw : weights f x h w) : (∫ g, f g ∂μ) = ∑ a, w a * f (x a) := by
  let Q : (G → ℂ) →ₗ[ℂ] ℂ := ∑ a, w a • (LinearMap.proj (x a))
  have hQ : Submodule.span ℂ (Set.range (diffRow f)) ≤ Q.ker := by
    rw [← gr.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    unfold Q
    rw [LinearMap.sum_apply]
    exact hw.2 j
  have eqn (g : G) : ∑ a, w a * f (x a * g) = ∑ a, w a * f (x a) := by
    have z : Q (diffRow f g) = 0 := hQ (Submodule.subset_span (Set.mem_range_self _))
    unfold Q at z
    rw [LinearMap.sum_apply] at z
    change ∑ a, w a * (f (x a * g) - f (x a)) = 0 at z
    simp only [mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at z
    exact z
  have hi (a : I) : Integrable (fun g => w a * f (x a * g)) μ :=
    (continuous_const.mul (cf.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := integral_finsetSum Finset.univ (fun a _ => hi a)
  simp only [eqn,integral_const_mul, integral_mul_left_eq_self, ← Finset.sum_mul,hw.1] at he
  simpa using he.symm

theorem OMA.solution : type_of% @OMA.S_mo_372522.main := by
  intro G grp top tg cp t2 ms bs μ haar prob d n U hu X i j
  have hf := entryGood U hu X i j
  exact ⟨grids hf, fun _ _ _ _ _ _ gr =>
    ⟨solvable μ hf.1 gr, formula μ hf.1 gr⟩⟩
