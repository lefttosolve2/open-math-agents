import OMAStatements.S_mo_256726

open OMA.S_mo_256726

namespace OMA.P_mo_256726

variable {A M Y Z : Type} [Ring A] [AddCommGroup M] [Module A M]
  [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]

def point (y : Y) : (A × M) →ₗ[A] Y :=
  (LinearMap.fst A A M).smulRight y

lemma point_comp (p : (A × M) →ₗ[A] Y) (x : A × M) :
    point (A := A) (M := M) (p x) = p.comp (point x) := by
  exact LinearMap.ext fun t => (p.map_smul t.1 x).symm

def post (f : Y →ₗ[A] Z) : ((A × M) →ₗ[A] Y) →+ ((A × M) →ₗ[A] Z) :=
  (f.compRight ℕ).toAddMonoidHom

lemma represent (F : ((A × M) →ₗ[A] Y) →+ ((A × M) →ₗ[A] Z))
    (hF : Equivariant F) : ∃ f : Y →ₗ[A] Z, F = post f := by
  let e : A × M := (1, 0)
  let f : Y →ₗ[A] Z :=
    { toFun := fun y => F (point y) e
      map_add' := fun y z => by
        have h : point (A := A) (M := M) (y + z) = point y + point z :=
          LinearMap.ext fun t => smul_add t.1 y z
        rw [h, map_add]
        rfl
      map_smul' := fun a y => by
        change F (point (a • y)) e = a • F (point y) e
        have h : point (A := A) (M := M) (a • y) = (point y).comp (point (a, (0 : M))) :=
          point_comp (point y) (a, 0)
        rw [h, hF]
        simpa [point, e] using (F (point y)).map_smul a e }
  refine ⟨f, AddMonoidHom.ext fun p => LinearMap.ext fun x => ?_⟩
  change F p x = F (point (p x)) e
  rw [point_comp, hF]
  simp [point, e]

lemma trace_comp (g : Y →ₗ[A] Z) (p : (A × M) →ₗ[A] Y) :
    InTrace A (A × M) Y (g.comp p) :=
  AddSubgroup.subset_closure ⟨post g, fun _ _ => rfl, p, rfl⟩

lemma ordered_iff : Ordered A (A × M) Y Z ↔ Covers A Y Z := by
  classical
  constructor
  · rintro ⟨ι, hι, F, hF, hinj, htrace⟩
    obtain ⟨f, rfl⟩ := represent F hF
    refine ⟨ι, hι, f, ?_, ?_⟩
    · intro u v huv
      have h := hinj (a₁ := point u) (a₂ := point v) (by
        apply LinearMap.ext
        intro x
        change f (x.1 • u) = f (x.1 • v)
        rw [map_smul, map_smul, huv])
      simpa [point] using LinearMap.congr_fun h (1, (0 : M))
    · rintro g z ⟨y, rfl⟩
      obtain ⟨p, hp⟩ := (htrace _).mp (trace_comp g (point (M := M) y))
      refine ⟨p (1, 0), ?_⟩
      simpa [post, point] using LinearMap.congr_fun hp (1, (0 : M))
  · rintro ⟨ι, hι, f, hf, hcover⟩
    letI := Fintype.ofFinite ι
    refine ⟨ι, hι, post f, fun _ _ => rfl, ?_, ?_⟩
    · intro p q h
      exact LinearMap.ext fun x => hf (LinearMap.congr_fun h x)
    · intro q
      constructor
      · intro h
        unfold InTrace at h
        refine AddSubgroup.mem_closure.mp h (post (M := M) f).range ?_
        rintro _ ⟨F, hF, p, rfl⟩
        obtain ⟨g, rfl⟩ := represent F hF
        let q := g.comp p
        let q' := q.codRestrict (LinearMap.range f)
          (fun x => hcover g (LinearMap.mem_range_self g (p x)))
        refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.comp q', ?_⟩
        exact LinearMap.ext fun x => LinearEquiv.ofInjective_symm_apply f (h := hf) (q' x)
      · rintro ⟨p, rfl⟩
        let g (i : ι) := f.comp (LinearMap.single A (fun _ : ι => Y) i)
        let p' (i : ι) := (LinearMap.proj i).comp p
        have hsum : post f p = ∑ i, (g i).comp (p' i) := by
          apply LinearMap.ext
          intro x
          change f (p x) = (∑ i, (g i).comp (p' i)) x
          rw [LinearMap.sum_apply]
          change f (p x) = ∑ i, f (Pi.single i (p x i))
          rw [← map_sum]
          congr 1
          exact (LinearMap.sum_single_apply (fun _ : ι => Y) (p x)).symm
        rw [hsum]
        exact AddSubgroup.sum_mem _ fun i _ => trace_comp (g i) (p' i)

lemma covers_regular : Covers A A Z ↔
    ∃ (ι : Type) (_ : Finite ι), Nonempty ((ι → A) ≃ₗ[A] Z) := by
  constructor
  · rintro ⟨ι, hι, f, hf, hcover⟩
    refine ⟨ι, hι, ⟨LinearEquiv.ofBijective f ⟨hf, ?_⟩⟩⟩
    intro z
    apply hcover (LinearMap.toSpanSingleton A Z z)
    exact ⟨1, LinearMap.toSpanSingleton_apply_one A Z z⟩
  · rintro ⟨ι, hι, ⟨e⟩⟩
    exact ⟨ι, hι, e.toLinearMap, e.injective, fun g z _ => e.surjective z⟩

lemma covers_simple [IsNoetherian A A] [IsSimpleModule A M] : Covers A M A := by
  let S : Set (Submodule A A) :=
    {s | ∃ (ι : Type) (_ : Finite ι) (f : (ι → M) →ₗ[A] A),
      Function.Injective f ∧ LinearMap.range f = s}
  have hS : S.Nonempty := by
    refine ⟨_, Empty, inferInstance, (0 : (Empty → M) →ₗ[A] A), ?_, rfl⟩
    exact fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨s, hs⟩ := WellFoundedGT.exists_maximal (inferInstance : WellFoundedGT (Submodule A A)) S hS
  obtain ⟨ι, hι, f, hf, rfl⟩ := hs.prop
  refine ⟨ι, hι, f, hf, fun g => ?_⟩
  by_contra hg
  have hgi : Function.Injective g := LinearMap.injective_of_ne_zero (fun hz => hg (by simp [hz]))
  have ha : IsAtom (LinearMap.range g) :=
    isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (LinearEquiv.ofInjective g hgi).symm)
  have hd := ha.not_le_iff_disjoint.mp hg
  let e : (Option ι → M) ≃ₗ[A] M × (ι → M) :=
    LinearEquiv.piOptionEquivProd (R := A) (ι := ι) (M := fun _ => M)
  have hj : Function.Injective (g.coprod f) := by
    apply (injective_iff_map_eq_zero (g.coprod f).toAddMonoidHom).2
    rintro ⟨x, y⟩ h
    change g x + f y = 0 at h
    have hx := Submodule.disjoint_def.mp hd (g x) ⟨x, rfl⟩
      ⟨-y, by simpa using (eq_neg_of_add_eq_zero_left h).symm⟩
    exact Prod.ext (hgi (by simpa using hx)) (hf (by simpa [hx] using h))
  have he : LinearMap.range ((g.coprod f).comp e.toLinearMap) =
      LinearMap.range g ⊔ LinearMap.range f := by
    rw [LinearMap.range_comp_of_range_eq_top _ e.range, LinearMap.range_coprod]
  have hu : LinearMap.range g ⊔ LinearMap.range f ∈ S :=
    ⟨Option ι, inferInstance, _, hj.comp e.injective, he⟩
  exact hg (le_sup_left.trans (hs.le_of_ge hu le_sup_right))

end OMA.P_mo_256726

theorem OMA.solution : type_of% @OMA.S_mo_256726.main := by
  intro A M _ _ _
  open OMA.P_mo_256726 in
  exact ⟨by rw [Stratified, ordered_iff, ordered_iff, covers_regular],
    fun _ _ => Or.inl (ordered_iff.mpr covers_simple)⟩
