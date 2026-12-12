import OMAStatements.S_mo_235414

/-!
Lozio. Three ways to certify a basis of a right kernel.
Only finite free lifting is used. No division in the coefficient ring
and no commutation of operators with coefficients is required.
-/

open OMA.S_mo_235414

namespace Lozio

universe u

variable {R : Type u} [Ring R]
  {E F D H P : Type u} [AddCommGroup E] [AddCommGroup F] [AddCommGroup D]
  [AddCommGroup H] [AddCommGroup P] [Module R E] [Module R F] [Module R D]
  [Module R H] [Module R P]

lemma lift_to_source [Module.Projective R P] (f : D →ₗ[R] E) (g : P →ₗ[R] E)
    (h : ∀ p, g p ∈ f.range) : ∃ U : P →ₗ[R] D, ∀ p, f (U p) = g p := by
  obtain ⟨U,hU⟩ := Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict f.range h) (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  exact ⟨U,fun p => congrArg Subtype.val (LinearMap.congr_fun hU p)⟩

lemma kernel_test [Module.Projective R P] [Module.Projective R D]
    (φ : E →ₗ[R] F) (T : D →ₗ[R] E) (S : H →ₗ[R] D)
    (ht : T.range = φ.ker) (hs : S.range = T.ker) :
    Nonempty (P ≃ₗ[R] φ.ker) ↔
      ∃ (U : P →ₗ[R] D) (V : D →ₗ[R] P) (W : D →ₗ[R] H),
        V.comp U = LinearMap.id ∧ V.comp S = 0 ∧ U.comp V + S.comp W = LinearMap.id := by
  let t := T.codRestrict φ.ker (fun d => ht ▸ LinearMap.mem_range_self T d)
  have hz (y : H) : T (S y) = 0 := by
    rw [← LinearMap.mem_ker,← hs]
    exact LinearMap.mem_range_self S y
  constructor
  · rintro ⟨e⟩
    obtain ⟨U,hU⟩ := lift_to_source T (φ.ker.subtype.comp e.toLinearMap)
      (fun p => by rw [ht]; exact (e p).property)
    have htu (p : P) : t (U p) = e p := Subtype.ext (hU p)
    let V := e.symm.toLinearMap.comp t
    let L : D →ₗ[R] D := LinearMap.id - U.comp V
    have hl (d : D) : L d ∈ S.range := by
      rw [hs,LinearMap.mem_ker]
      change T (d - U (e.symm (t d))) = 0
      rw [map_sub,hU,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply]
      exact sub_self _
    obtain ⟨W,hW⟩ := lift_to_source S L hl
    refine ⟨U,V,W,?_,?_,?_⟩
    · apply LinearMap.ext
      intro p
      change e.symm (t (U p)) = p
      rw [htu,e.symm_apply_apply]
    · apply LinearMap.ext
      intro y
      have hh : t (S y) = 0 := Subtype.ext (hz y)
      change e.symm (t (S y)) = 0
      rw [hh,map_zero]
    · apply LinearMap.ext
      intro d
      change U (V d) + S (W d) = d
      rw [hW]
      exact add_sub_cancel _ _
  · rintro ⟨U,V,W,hu,hv,hw⟩
    have left (p : P) : V (U p) = p := LinearMap.congr_fun hu p
    have split (d : D) : U (V d) + S (W d) = d := LinearMap.congr_fun hw d
    refine ⟨LinearEquiv.ofBijective (t.comp U) ⟨?_,?_⟩⟩
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro p hp
      have hp' : T (U p) = 0 := congrArg Subtype.val hp
      have mem : U p ∈ S.range := by rw [hs,LinearMap.mem_ker]; exact hp'
      obtain ⟨y,hy⟩ := mem
      rw [← left p,← hy]
      exact LinearMap.congr_fun hv y
    · intro z
      obtain ⟨d,hd⟩ := (show z.val ∈ T.range by rw [ht]; exact z.property)
      refine ⟨V d,Subtype.ext ?_⟩
      change T (U (V d)) = z.val
      have ht' := congrArg T (split d)
      rwa [map_add,hz,add_zero,hd] at ht'

lemma projector_test (φ : E →ₗ[R] F) (g : F →ₗ[R] E) (hg : φ.comp (g.comp φ) = φ) :
    Nonempty (P ≃ₗ[R] φ.ker) ↔
      ∃ (U : P →ₗ[R] E) (V : E →ₗ[R] P), V.comp U = LinearMap.id ∧
        U.comp V = (LinearMap.id : Module.End R E) - g.comp φ := by
  let Q : E →ₗ[R] E := LinearMap.id - g.comp φ
  have hq (x : E) : Q x ∈ φ.ker := by
    change φ (x - g (φ x)) = 0
    rw [map_sub,show φ (g (φ x)) = φ x from LinearMap.congr_fun hg x,sub_self]
  have fix (x : φ.ker) : Q x = x.val := by
    change x.val - g (φ x.val) = x.val
    rw [LinearMap.mem_ker.mp x.property,map_zero,sub_zero]
  constructor
  · rintro ⟨e⟩
    let q := Q.codRestrict φ.ker hq
    refine ⟨φ.ker.subtype.comp e.toLinearMap,e.symm.toLinearMap.comp q,?_,?_⟩
    · apply LinearMap.ext
      intro p
      change e.symm (q (e p)) = p
      rw [show q (e p) = e p from Subtype.ext (fix (e p)),e.symm_apply_apply]
    · apply LinearMap.ext
      intro x
      change (e (e.symm (q x))).val = Q x
      rw [e.apply_symm_apply]
      rfl
  · rintro ⟨U,V,h1,h2⟩
    have left (p : P) : V (U p) = p := LinearMap.congr_fun h1 p
    have right (x : E) : U (V x) = Q x := LinearMap.congr_fun h2 x
    have mem (p : P) : U p ∈ φ.ker := by
      have h := hq (U p)
      rwa [← right,left] at h
    refine ⟨LinearEquiv.ofBijective (U.codRestrict φ.ker mem) ⟨?_,?_⟩⟩
    · intro p p' h
      have he : U p = U p' := congrArg Subtype.val h
      rw [← left p,he,left]
    · intro x
      exact ⟨V x,Subtype.ext ((right x).trans (fix x))⟩

lemma pivots (φ : E →ₗ[R] F) (e : (D × P) ≃ₗ[R] E)
    (hinj : Function.Injective (fun y => φ (e (y,0))))
    (hsub : Set.range (fun z => φ (e (0,z))) ⊆ Set.range (fun y => φ (e (y,0)))) :
    Nonempty (P ≃ₗ[R] φ.ker) := by
  let q := (LinearMap.snd R D P).comp (e.symm.toLinearMap.comp φ.ker.subtype)
  refine ⟨(LinearEquiv.ofBijective q ⟨?_,?_⟩).symm⟩
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have hy : (e.symm x.val).2 = 0 := hx
    have he : e ((e.symm x.val).1,0) = x.val := by
      rw [← hy,Prod.mk.eta,e.apply_symm_apply]
    have hz : (e.symm x.val).1 = 0 := by
      apply hinj
      dsimp only
      rw [he,LinearMap.mem_ker.mp x.property,show ((0:D),(0:P)) = 0 from rfl,map_zero,map_zero]
    apply Subtype.ext
    rw [← he,hz,show ((0:D),(0:P)) = 0 from rfl,map_zero]
    rfl
  · intro p
    obtain ⟨y,hy⟩ := hsub ⟨p,rfl⟩
    dsimp only at hy
    have hker : e ((0,p) - (y,0)) ∈ φ.ker := by
      rw [LinearMap.mem_ker,map_sub,map_sub,hy,sub_self]
    refine ⟨⟨_,hker⟩,?_⟩
    change (e.symm (e ((0,p) - (y,0)))).2 = p
    rw [e.symm_apply_apply,Prod.snd_sub,sub_zero]

end Lozio

theorem OMA.solution : type_of% @OMA.S_mo_235414.main := by
  intro A _ k l r φ
  exact ⟨fun _ _ T S ht hs => Lozio.kernel_test φ T S ht hs,
    fun g hg => Lozio.projector_test φ g hg,fun _ e hi hs => Lozio.pivots φ e hi hs⟩
