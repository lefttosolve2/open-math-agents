import OMAStatements.S_mo_299195

namespace OMA.X_mo_299195

open OMA.S_mo_299195
open scoped Topology

abbrev F := C(G, ℂ)

theorem orbit_locallyConstant (x : A) : IsLocallyConstant (fun g : G => (g x : ℂ)) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro g
  let H := MulAction.stabilizer G x
  refine ⟨(fun k : G => g⁻¹ * k) ⁻¹' (H : Set G),
    (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage (continuous_const.mul continuous_id),
    by simp [H], ?_⟩
  intro k hk
  change (g.symm (k x)) = x at hk
  exact congrArg (fun z : A => (z : ℂ)) (g.symm_apply_eq.mp hk)

noncomputable def orbit : A →+* F where
  toFun x := ⟨_, (orbit_locallyConstant x).continuous⟩
  map_one' := by ext g; simp
  map_zero' := by ext g; simp
  map_add' x y := by ext g; simp
  map_mul' x y := by ext g; simp

theorem conjugation_coe (x : A) : (conjugation x : ℂ) = star (x : ℂ) :=
  (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes A x

theorem compatible_orbit (x : A) : orbit x ∈ compatible := fun g => conjugation_coe (g x)

theorem compatible_closed : IsClosed compatible := by
  change IsClosed {f : F | ∀ g : G, _}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro g
  exact isClosed_eq (continuous_eval_const _) (continuous_eval_const _).star

noncomputable def translate (p : G × F) : F :=
  ⟨fun g => p.2 (g * p.1), p.2.continuous.comp (continuous_id.mul continuous_const)⟩

theorem translate_continuous : Continuous translate := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.snd.prodMk (continuous_snd.mul continuous_fst.fst))

noncomputable def spanAlgebra : Subalgebra ℂ F := Algebra.adjoin ℂ (Set.range orbit)

theorem locallyConstant_of_mem {f : F} (hf : f ∈ spanAlgebra) : IsLocallyConstant f := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => obtain ⟨x, rfl⟩ := hf; exact orbit_locallyConstant x
  | algebraMap r => exact IsLocallyConstant.const r
  | add f h _ _ hf hh => exact hf.comp₂ hh (· + ·)
  | mul f h _ _ hf hh => exact hf.comp₂ hh (· * ·)

theorem star_mem_span {f : F} (hf : f ∈ spanAlgebra) : star f ∈ spanAlgebra := by
  classical
  let s := (locallyConstant_of_mem hf).range_finite.toFinset
  let p := Lagrange.interpolate s id (star : ℂ → ℂ)
  have hp : Polynomial.aeval f p ∈ spanAlgebra := by
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hf)) (p.aeval_mem_adjoin_singleton ℂ f)
  convert hp using 1
  ext g
  have hv := Lagrange.eval_interpolate_at_node (s := s) (v := id) (star : ℂ → ℂ)
    (Set.injOn_id _) (i := f g) (by simp [s])
  have he := Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ g) f p
  exact hv.symm.trans he

noncomputable def spanStar : StarSubalgebra ℂ F :=
  { spanAlgebra with star_mem' := star_mem_span }

theorem dense_span : Dense (spanAlgebra : Set F) := by
  have sep : spanStar.toSubalgebra.SeparatesPoints := by
    intro g h hne
    obtain ⟨x, hx⟩ := DFunLike.exists_ne hne
    exact ⟨orbit x, ⟨orbit x, (show orbit x ∈ spanAlgebra from Algebra.subset_adjoin (Set.mem_range_self _)), rfl⟩, fun e => hx (Subtype.ext e)⟩
  have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints spanStar sep
  rw [dense_iff_closure_eq]
  exact congrArg (fun B : StarSubalgebra ℂ F => (B : Set F)) ht

noncomputable def project (f : F) : F :=
  (2 : ℂ)⁻¹ • (f + star (f.comp ⟨fun g => conjugation * g, continuous_const.mul continuous_id⟩))

theorem project_continuous : Continuous project := by
  unfold project
  exact (continuous_const (y := (2 : ℂ)⁻¹)).smul (continuous_id.add (ContinuousMap.continuous_precomp (Z := ℂ) (X := G) (Y := G) _).star)

theorem project_fixed {f : F} (hf : f ∈ compatible) : project f = f := by
  ext g
  change (2 : ℂ)⁻¹ * (f g + star (f (conjugation * g))) = f g
  rw [hf g, star_star]
  ring

theorem project_orbit (c : ℂ) (x : A) :
    project (c • orbit x) = ContinuousMap.const G (c.re : ℂ) * orbit x := by
  ext g
  change (2 : ℂ)⁻¹ * (c * orbit x g + star (c * orbit x (conjugation * g))) = _
  rw [compatible_orbit x g, star_mul, star_star]
  change _ = (c.re : ℂ) * orbit x g
  rw [show c * orbit x g + orbit x g * star c = (c + star c) * orbit x g by ring]
  rw [show c + star c = (2 : ℂ) * c.re by change c + (starRingEnd ℂ) c = _; rw [Complex.add_conj]; push_cast; rfl]
  ring

noncomputable abbrev R := orbit.range.topologicalClosure

theorem const_real_mem (r : ℝ) : ContinuousMap.const G (r : ℂ) ∈ R := by
  refine Rat.denseRange_cast.induction_on r ?_ ?_
  · exact orbit.range.isClosed_topologicalClosure.preimage
      (ContinuousMap.continuous_const'.comp Complex.continuous_ofReal)
  · intro q
    apply orbit.range.le_topologicalClosure
    refine ⟨(q : A), ?_⟩
    ext g
    change ((g (q : A) : A) : ℂ) = _
    simp

theorem project_span {f : F} (hf : f ∈ spanAlgebra) : project f ∈ R := by
  have hs : spanAlgebra.toSubmodule = Submodule.span ℂ (Set.range orbit) := by
    apply Algebra.adjoin_eq_span_of_subset
    rw [MonoidHom.mclosure_range orbit]
    exact Submodule.subset_span
  change f ∈ spanAlgebra.toSubmodule at hf
  rw [hs] at hf
  suffices ∀ c : ℂ, project (c • f) ∈ R by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    intro c
    rw [project_orbit]
    exact R.mul_mem (const_real_mem _) (orbit.range.le_topologicalClosure ⟨x, rfl⟩)
  | zero => intro c; simp [project]
  | add f h _ _ ihf ihh =>
    intro c
    convert R.add_mem (ihf c) (ihh c) using 1
    ext g
    change (2 : ℂ)⁻¹ * (c * (f g + h g) + star (c * (f (conjugation * g) + h (conjugation * g)))) = _
    change _ = (2 : ℂ)⁻¹ * (c * f g + star (c * f (conjugation * g))) + (2 : ℂ)⁻¹ * (c * h g + star (c * h (conjugation * g)))
    simp only [mul_add, star_add]
    ring
  | smul d f _ ih =>
    intro c
    rw [smul_smul]
    exact ih _

theorem orbit_closure : closure (Set.range orbit) = compatible := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.range_subset_iff.mpr compatible_orbit) compatible_closed
  · intro f hf
    change f ∈ R
    rw [← project_fixed hf]
    exact dense_span.denseRange_val.induction_on f
      (orbit.range.isClosed_topologicalClosure.preimage project_continuous)
      (fun h => project_span h.2)

theorem induced_model {K : Type} (j : K → F) (hi : Function.Injective j)
    (act : G → K → K) (ha : ∀ g x, j (act g x) = translate (g, j x))
    (rat : ℚ → K) (hr : Function.Injective rat)
    (he : ∀ q : ℚ, j (rat q) = ContinuousMap.const G ((q : ℝ) : ℂ)) :
    ∃ m : MetricSpace K, realizes m j act := by
  let m : MetricSpace K := MetricSpace.induced j hi inferInstance
  refine ⟨m, ?_⟩
  let : MetricSpace K := m
  have hIso : Isometry j := MetricSpace.isometry_induced j hi
  refine ⟨hIso, ?_, ?_⟩
  · intro hd
    have hq : Continuous rat := by
      apply hIso.isEmbedding.continuous_iff.mpr
      rw [show j ∘ rat = _ from funext he]
      exact ContinuousMap.continuous_const'.comp
        (Complex.continuous_ofReal.comp Rat.isDenseEmbedding_coe_real.continuous)
    apply not_isOpen_singleton (0 : ℚ)
    have hpre : rat ⁻¹' {rat 0} = ({0} : Set ℚ) := Set.ext fun _ => hr.eq_iff
    exact hpre ▸ (isOpen_discrete ({rat 0} : Set K)).preimage hq
  · apply hIso.isEmbedding.continuous_iff.mpr
    exact (translate_continuous.comp (continuous_fst.prodMk
      (hIso.continuous.comp continuous_snd))).congr (fun p => (ha p.1 p.2).symm)

end OMA.X_mo_299195

open OMA.S_mo_299195 OMA.X_mo_299195 in
theorem OMA.solution : type_of% @OMA.S_mo_299195.main := by
  obtain ⟨m, hm⟩ := induced_model orbit orbit.injective (fun g x => g x) (fun _ _ => rfl)
    (fun q : ℚ => (q : A)) Rat.cast_injective (fun q => by
      ext g
      change ((g (q : A) : A) : ℂ) = _
      simp)
  refine ⟨m, orbit, fun _ _ => rfl, hm, orbit_closure, ?_, ?_⟩
  · exact @IsClosed.completeSpace_coe _ _ _ _ compatible_closed
  · let act (p : G × compatible) : compatible :=
      ⟨translate (p.1, p.2.1), fun g => by
        change p.2.1 ((conjugation * g) * p.1) = star (p.2.1 (g * p.1))
        rw [mul_assoc]
        exact p.2.2 _⟩
    exact ⟨act, (translate_continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _, fun _ _ _ => rfl⟩
