import OMAStatements.S_arxiv_2302_09769

/-! The group action on a monomial basis would preserve its grading. The neutral
part of the grading is the four-dimensional standard representation of A5,
which cannot permute so few lines. The Hopf extension has kernel C2 and quotient A5. -/

open scoped TensorProduct BigOperators
open Coalgebra TensorProduct

namespace OMA.S_arxiv_2302_09769

noncomputable section

variable {G : Type} [Group G]

private abbrev groupAlg (G : Type) [Group G] := MonoidAlgebra ℂ G

private abbrev ofGroup (g : G) : groupAlg G := MonoidAlgebra.of ℂ G g

private theorem group_comul (g : G) :
    comul (R := ℂ) (ofGroup g) = ofGroup g ⊗ₜ[ℂ] ofGroup g :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ℂ) (A := ℂ) g).2

private theorem group_counit (g : G) : counit (R := ℂ) (ofGroup g) = 1 :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ℂ) (A := ℂ) g).1

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private def groupAction (f : G →* Module.End ℂ V) : groupAlg G →ₐ[ℂ] Module.End ℂ V :=
  MonoidAlgebra.lift ℂ _ G f

variable [Fintype G]

private def groupCoaction (p : G → V →ₗ[ℂ] V) : V →ₗ[ℂ] groupAlg G ⊗[ℂ] V :=
  ∑ g : G, TensorProduct.mk ℂ (groupAlg G) V (ofGroup g) ∘ₗ p g

private theorem groupCoaction_apply (p : G → V →ₗ[ℂ] V) (v : V) :
    groupCoaction p v = ∑ g : G, ofGroup g ⊗ₜ[ℂ] p g v := by
  simp [groupCoaction, LinearMap.sum_apply]

private theorem compatibility_group (f : G →* Module.End ℂ V) (p : G → V →ₗ[ℂ] V)
    (cov : ∀ g h v, f g (p h v) = p (g*h*g⁻¹) (f g v)) (a : groupAlg G) (v : V) :
    compatibilityLeft (groupAction f) (groupCoaction p) v (comul (R := ℂ) a) =
      compatibilityRight (groupAction f) (groupCoaction p) v (comul (R := ℂ) a) := by
  let L := (compatibilityLeft (groupAction f) (groupCoaction p) v).comp (comul (R := ℂ))
  let R := (compatibilityRight (groupAction f) (groupCoaction p) v).comp (comul (R := ℂ))
  change L a = R a
  induction a using MonoidAlgebra.induction_on with
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => simp [map_smul, hx]
  | of g =>
    change compatibilityLeft _ _ _ (comul (R := ℂ) (ofGroup g)) =
      compatibilityRight _ _ _ (comul (R := ℂ) (ofGroup g))
    rw [group_comul]
    simp only [compatibilityLeft, compatibilityRight, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      groupAction, MonoidAlgebra.lift_of, groupCoaction_apply, map_sum, TensorProduct.map_tmul,
      LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.id_apply]
    let e : G ≃ G := {
      toFun := fun h => g*h*g⁻¹
      invFun := fun h => g⁻¹*h*g
      left_inv := fun h => by simp [mul_assoc]
      right_inv := fun h => by simp [mul_assoc]
    }
    calc
      _ = ∑ h : G, (ofGroup (e h) * ofGroup g) ⊗ₜ[ℂ] p (e h) (f g v) :=
        (e.sum_comp _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h _
        rw [cov]
        have hh : e h * g = g * h := by simp [e, mul_assoc]
        exact congrArg (fun a => a ⊗ₜ[ℂ] p (e h) (f g v)) (by
          change (MonoidAlgebra.of ℂ G (e h)) * MonoidAlgebra.of ℂ G g =
            MonoidAlgebra.of ℂ G g * MonoidAlgebra.of ℂ G h
          rw [← map_mul, ← map_mul, hh])

variable [DecidableEq G]

private def groupModule (f : G →* Module.End ℂ V) (p : G → V →ₗ[ℂ] V)
    (orth : ∀ g h v, p g (p h v) = if g = h then p g v else 0)
    (total : ∀ v, ∑ g : G, p g v = v)
    (cov : ∀ g h v, f g (p h v) = p (g*h*g⁻¹) (f g v)) :
    YetterDrinfeld (k := ℂ) (A := groupAlg G) (V := V) where
  action := groupAction f
  coaction := groupCoaction p
  counital v := by
    simp [groupCoaction_apply, map_sum, total]
  coassociative v := by
    simp only [groupCoaction_apply, map_sum, TensorProduct.map_tmul, group_comul,
      TensorProduct.assoc_tmul, LinearMap.id_apply]
    apply Finset.sum_congr rfl
    intro h _
    congr 1
    rw [Finset.sum_eq_single h]
    · rw [orth, if_pos rfl]
    · intro g _ hne
      rw [orth, if_neg hne, tmul_zero]
    · simp
  compatibility := compatibility_group f p cov

private theorem groupModule_braid (f : G →* Module.End ℂ V) (p : G → V →ₗ[ℂ] V)
    (orth : ∀ g h v, p g (p h v) = if g = h then p g v else 0)
    (total : ∀ v, ∑ g : G, p g v = v)
    (cov : ∀ g h v, f g (p h v) = p (g*h*g⁻¹) (f g v)) (u v : V) :
    braid (groupModule f p orth total cov) u v = ∑ g : G, f g v ⊗ₜ[ℂ] p g u := by
  simp [braid, groupModule, groupCoaction_apply, map_sum, actThenTensor, groupAction]

private theorem line_index {V I : Type} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis I ℂ V) {i j : I} {a c : ℂ} (ha : a ≠ 0)
    (h : a • b i = c • b j) : i = j := by
  classical
  by_contra hne
  have he := congrArg (b.coord i) h
  apply ha
  simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hne, Ne.symm hne] using he

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

private def linePerm (f : G →* Module.End ℂ V) (b : Module.Basis I ℂ V)
    (h : ∀ g i, ∃ (j : I) (a : ℂ), a ≠ 0 ∧ f g (b i) = a • b j) :
    G →* Equiv.Perm I := by
  classical
  choose next weight hw he using h
  have one_i : ∀ i, next 1 i = i := by
    intro i
    apply line_index b (c := 1) (hw 1 i)
    simpa using (he 1 i).symm
  have mul_i : ∀ g k i, next (g*k) i = next g (next k i) := by
    intro g k i
    apply line_index b (hw (g*k) i)
    calc
      weight (g*k) i • b (next (g*k) i) = f (g*k) (b i) := (he _ _).symm
      _ = (weight k i * weight g (next k i)) • b (next g (next k i)) := by
        simp [he k i, he g (next k i), smul_smul]
  exact {
    toFun := fun g => {
      toFun := next g
      invFun := next g⁻¹
      left_inv := fun i => by rw [← mul_i, inv_mul_cancel, one_i]
      right_inv := fun i => by rw [← mul_i, mul_inv_cancel, one_i] }
    map_one' := Equiv.ext one_i
    map_mul' := fun g k => Equiv.ext (mul_i g k) }

private theorem linePerm_spec (f : G →* Module.End ℂ V) (b : Module.Basis I ℂ V)
    (h : ∀ g i, ∃ (j : I) (a : ℂ), a ≠ 0 ∧ f g (b i) = a • b j)
    (g : G) (i : I) :
    ∃ a : ℂ, a ≠ 0 ∧ f g (b i) = a • b (linePerm f b h g i) := by
  classical
  unfold linePerm
  exact ⟨_, (Classical.choose_spec (Classical.choose_spec (h g i))).1,
    (Classical.choose_spec (Classical.choose_spec (h g i))).2⟩

private theorem commute_on_basis
    (f : G →* Module.End ℂ V) (b : Module.Basis I ℂ V) (g h : G)
    (hg : ∀ i, ∃ a : ℂ, f g (b i) = a • b i)
    (hh : ∀ i, ∃ a : ℂ, f h (b i) = a • b i) : f (g*h) = f (h*g) := by
  apply b.ext
  intro i
  obtain ⟨a, ha⟩ := hg i
  obtain ⟨c, hc⟩ := hh i
  simp [ha, hc, smul_smul, mul_comm a c]

private theorem simple_hom_injective [IsSimpleGroup G] {M : Type} [Monoid M]
    (f : G →* M) (hn : ∃ g, f g ≠ 1) : Function.Injective f := by
  apply f.ker_eq_bot_iff.mp
  rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with h | h
  · exact h
  · obtain ⟨g, hg⟩ := hn
    exact (hg (show g ∈ f.ker by simp [h])).elim

private def slice (φ : V →ₗ[ℂ] ℂ) : V ⊗[ℂ] V →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ

private theorem slice_tmul (φ : V →ₗ[ℂ] ℂ) (u v : V) :
    slice φ (u ⊗ₜ[ℂ] v) = φ v • u := by
  simp [slice]

private theorem projected_line [Fintype G] [DecidableEq G] (f : G →* Module.End ℂ V)
    (p : G → V →ₗ[ℂ] V)
    (orth : ∀ g h v, p g (p h v) = if g = h then p g v else 0)
    (b : Module.Basis I ℂ V) (g : G) {i j k l : I} (a : ℂ)
    (hx : p g (b i) ≠ 0)
    (he : (∑ h : G, f h (b j) ⊗ₜ[ℂ] p h (b i)) = a • (b k ⊗ₜ[ℂ] b l)) :
    ∃ c : ℂ, c ≠ 0 ∧ f g (b j) = c • b k := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, b.coord m (p g (b i)) ≠ 0 := by
    by_contra! hall
    apply hx
    apply b.repr.injective
    ext m
    simpa [Module.Basis.coord_apply] using hall m
  let φ := b.coord m ∘ₗ p g
  have hs := congrArg (slice φ) he
  have hs' : b.coord m (p g (b i)) • f g (b j) = (a * φ (b l)) • b k := by
    have hfilter : ∀ h : G, φ (p h (b i)) • f h (b j) =
        if g = h then b.coord m (p g (b i)) • f g (b j) else 0 := by
      intro h
      by_cases hh : g = h
      · subst h; simp [φ, orth]
      · simp [φ, orth, hh]
    simpa [map_sum, slice_tmul, smul_smul, hfilter, Finset.sum_ite_eq',
      Eq.comm (a := g)] using hs
  refine ⟨(b.coord m (p g (b i)))⁻¹ * (a * φ (b l)), ?_, ?_⟩
  · intro hzero
    have heq := smul_eq_zero.mp (hs'.trans (by
      rcases mul_eq_zero.mp hzero with he | he
      · exact (inv_ne_zero hm he).elim
      · simp [he]))
    rcases heq with hzero | hzero
    · exact hm hzero
    · have hc := congrArg (f g⁻¹) hzero
      have hinv : f g⁻¹ (f g (b j)) = b j := by
        change (f g⁻¹ * f g) (b j) = b j
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [hinv, map_zero] at hc
      exact b.ne_zero j hc
  · calc
      f g (b j) = (b.coord m (p g (b i)))⁻¹ •
          (b.coord m (p g (b i)) • f g (b j)) := by rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
      _ = _ := by rw [hs', smul_smul]

private abbrev Alt := alternatingGroup (Fin 5)

private def coordinateSum : (Fin 5 → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : Fin 5, LinearMap.proj i

private abbrev E := coordinateSum.ker
private abbrev Nonunit := {g : Alt // g ≠ 1}
private abbrev W := E × (Nonunit → ℂ)

private def conjugateIndex (g : Alt) (x : Nonunit) : Nonunit :=
  ⟨g * x.1 * g⁻¹, fun h => x.2 (by
    have he := congrArg (fun q => g⁻¹ * q * g) h
    simpa [mul_assoc] using he)⟩

private def standardAct (g : Alt) : E →ₗ[ℂ] E where
  toFun u := ⟨fun i => (u : Fin 5 → ℂ) ((g⁻¹ : Alt).val i), by
    have hu : coordinateSum u = 0 := u.property
    change coordinateSum _ = 0
    simpa [coordinateSum, LinearMap.sum_apply, Equiv.sum_comp] using hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def fiberAct (g : Alt) : (Nonunit → ℂ) →ₗ[ℂ] Nonunit → ℂ where
  toFun u x := u (conjugateIndex g⁻¹ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rep : Alt →* Module.End ℂ W where
  toFun g := (standardAct g).prodMap (fiberAct g)
  map_one' := by
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [standardAct]
    · funext i
      change u.2 (conjugateIndex (1 : Alt)⁻¹ i) = u.2 i
      congr 1
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change u.1.val (((g*h)⁻¹ : Alt).val i) = u.1.val (h⁻¹.val (g⁻¹.val i))
      simp
    · funext i
      change u.2 (conjugateIndex (g*h)⁻¹ i) =
        u.2 (conjugateIndex h⁻¹ (conjugateIndex g⁻¹ i))
      congr 1

private def grade (g : Alt) : W →ₗ[ℂ] W := by
  classical
  exact {
    toFun := fun u => (if g = 1 then u.1 else 0, fun h => if g = h.1 then u.2 h else 0)
    map_add' := by
      intro u v
      ext i <;> by_cases hh : g = 1 <;>
        simp [hh] <;> split <;> simp_all
    map_smul' := by
      intro z u
      ext i <;> by_cases hh : g = 1 <;> simp [hh]
  }

private theorem grade_one (u : W) : grade 1 u = (u.1, 0) := by
  ext i
  · simp [grade]
  · exact if_neg (Ne.symm i.2)

private theorem grade_nonunit (g : Alt) (h : g ≠ 1) (u : W) :
    (grade g u).1 = 0 := by simp [grade, h]

private theorem grade_orth (g h : Alt) (u : W) :
    grade g (grade h u) = if g = h then grade g u else 0 := by
  classical
  by_cases he : g = h
  · subst h
    rw [if_pos rfl]
    ext i
    · by_cases hi : g = 1 <;> simp [grade, hi]
    · by_cases hi : g = i.val <;> simp [grade, hi]
  · rw [if_neg he]
    ext i
    · by_cases hg : g = 1 <;> by_cases hh : h = 1 <;> simp_all [grade]
    · by_cases hg : g = i.val <;> by_cases hh : h = i.val <;> simp_all [grade]

private theorem grade_sum (u : W) : ∑ g : Alt, grade g u = u := by
  classical
  apply Prod.ext
  · rw [← LinearMap.fst_apply (R := ℂ), map_sum]
    simp only [LinearMap.fst_apply, grade, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_ite_eq']
    simp
  · funext i
    rw [← LinearMap.snd_apply (R := ℂ), map_sum, Finset.sum_apply]
    simp only [LinearMap.snd_apply, grade, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_ite_eq']
    simp

private theorem grade_covariant (g h : Alt) (u : W) :
    rep g (grade h u) = grade (g*h*g⁻¹) (rep g u) := by
  classical
  have h1 : g * h * g⁻¹ = 1 ↔ h = 1 := by
    constructor
    · intro he
      have hg := congrArg (fun q => g⁻¹ * q * g) he
      simpa [mul_assoc] using hg
    · rintro rfl
      simp
  apply Prod.ext
  · change standardAct g (if h = 1 then u.1 else 0) =
      if g*h*g⁻¹ = 1 then standardAct g u.1 else 0
    by_cases hh : h = 1 <;> simp [h1, hh]
  · funext i
    change (if h = (conjugateIndex g⁻¹ i).val then u.2 (conjugateIndex g⁻¹ i) else 0) =
      if g*h*g⁻¹ = i.val then u.2 (conjugateIndex g⁻¹ i) else 0
    have hi : h = (conjugateIndex g⁻¹ i).val ↔ g*h*g⁻¹ = i.val := by
      constructor
      · intro he
        simp [he, conjugateIndex, mul_assoc]
      · intro he
        change h = g⁻¹ * i.val * g
        rw [← he]
        simp [mul_assoc]
    simp [hi]

private def shift : Alt :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def otherShift : Alt :=
  ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private theorem not_commuting : shift * otherShift ≠ otherShift * shift := by
  decide

private def testVector : E :=
  ⟨![1, -1, 0, 0, 0], by simp [coordinateSum, Fin.sum_univ_succ]⟩

private theorem standard_nontrivial : standardAct shift testVector ≠ testVector := by
  intro he
  have ht := congrArg (fun u : E => u.val 0) he
  have hz : ((shift⁻¹ : Alt).val 0) = 2 := by decide
  change testVector.val (shift⁻¹.val 0) = testVector.val 0 at ht
  rw [hz] at ht
  change (0 : ℂ) = 1 at ht
  norm_num at ht

private theorem grade_not_zero (g : Alt) : grade g ≠ 0 := by
  classical
  intro he
  by_cases hg : g = 1
  · subst g
    have ht := congrArg (fun f : W →ₗ[ℂ] W => (f (testVector, 0)).1.val 0) he
    simp [grade_one, testVector] at ht
  · let u : W := (0, fun _ => 1)
    have ht := congrArg (fun f : W →ₗ[ℂ] W => (f u).2 ⟨g, hg⟩) he
    simp [grade, u] at ht

private theorem identity_grade_finrank : Module.finrank ℂ E = 4 := by
  have hsur : Function.Surjective coordinateSum := by
    intro a
    refine ⟨fun i => if i = 0 then a else 0, ?_⟩
    simp [coordinateSum, LinearMap.sum_apply]
  have hd := coordinateSum.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self] at hd
  have hfive : Module.finrank ℂ (Fin 5 → ℂ) = 5 := by simp
  rw [hfive] at hd
  change 1 + Module.finrank ℂ E = 5 at hd
  omega

private theorem short_permutation_trivial {I : Type} [Fintype I]
    (hI : Fintype.card I ≤ 4) (f : Alt →* Equiv.Perm I) : ∀ g, f g = 1 := by
  classical
  by_contra! hn
  have hinj := simple_hom_injective f hn
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_perm] at hle
  have hAlt : Fintype.card Alt = 60 := by
    rw [← Nat.card_eq_fintype_card, nat_card_alternatingGroup]
    norm_num [Nat.factorial]
  rw [hAlt] at hle
  have hfac := Nat.factorial_le hI
  norm_num at hfac
  omega

private theorem rep_faithful : Function.Injective rep := by
  apply simple_hom_injective
  refine ⟨shift, fun hh => ?_⟩
  apply standard_nontrivial
  exact congrArg (fun u : Module.End ℂ W => (u (testVector, 0)).1) hh

private theorem no_monomial_braiding {m : ℕ} (b : Module.Basis (Fin m) ℂ W)
    (hr : ∀ i j, ∃ k l : Fin m, ∃ a : ℂ,
      (∑ g : Alt, rep g (b j) ⊗ₜ[ℂ] grade g (b i)) = a • (b k ⊗ₜ[ℂ] b l)) :
    False := by
  classical
  have monomial : ∀ g i, ∃ (j : Fin m) (a : ℂ), a ≠ 0 ∧ rep g (b i) = a • b j := by
    intro g j
    obtain ⟨i, hi⟩ : ∃ i, grade g (b i) ≠ 0 := by
      by_contra! hz
      apply grade_not_zero g
      apply b.ext
      simpa using hz
    obtain ⟨k, l, a, ha⟩ := hr i j
    obtain ⟨c, hc, he⟩ := projected_line rep grade grade_orth b g a hi ha
    exact ⟨k, c, hc, he⟩
  let action := linePerm rep b monomial
  have actionSpec (g : Alt) (i : Fin m) :
      ∃ a : ℂ, a ≠ 0 ∧ rep g (b i) = a • b (action g i) :=
    linePerm_spec rep b monomial g i
  have actionFaithful : Function.Injective action := by
    apply simple_hom_injective
    by_contra! h
    have diag (g : Alt) (i : Fin m) : ∃ a : ℂ, rep g (b i) = a • b i := by
      obtain ⟨a, _, ha⟩ := actionSpec g i
      exact ⟨a, by simpa [h g] using ha⟩
    exact not_commuting (rep_faithful (commute_on_basis rep b shift otherShift
      (diag shift) (diag otherShift)))
  have homogeneous (i : Fin m) : ∃ g : Alt, grade g (b i) = b i ∧
      ∀ h : Alt, h ≠ g → grade h (b i) = 0 := by
    obtain ⟨g, hg⟩ : ∃ g, grade g (b i) ≠ 0 := by
      by_contra! hz
      exact b.ne_zero i (by simpa [hz] using (grade_sum (b i)).symm)
    have unique (h : Alt) (hh : grade h (b i) ≠ 0) : h = g := by
      apply actionFaithful
      apply Equiv.ext
      intro j
      obtain ⟨k, l, a, ha⟩ := hr i j
      obtain ⟨c, hc, he⟩ := projected_line rep grade grade_orth b g a hg ha
      obtain ⟨d, hd, hf⟩ := projected_line rep grade grade_orth b h a hh ha
      obtain ⟨u, hu, hg'⟩ := actionSpec g j
      obtain ⟨v, hv, hh'⟩ := actionSpec h j
      exact (line_index b hv (hh'.symm.trans hf)).trans
        (line_index b hu (hg'.symm.trans he)).symm
    have hz (h : Alt) (hh : h ≠ g) : grade h (b i) = 0 := by
      by_contra hn
      exact hh (unique h hn)
    refine ⟨g, ?_, hz⟩
    have hsum := grade_sum (b i)
    rw [Finset.sum_eq_single g (fun h _ hh => hz h hh) (by simp)] at hsum
    exact hsum
  let J := {i : Fin m // grade 1 (b i) = b i}
  let : Fintype J := Fintype.ofFinite J
  have restricts (g : Alt) (i : Fin m) :
      grade 1 (b i) = b i ↔ grade 1 (b (action g i)) = b (action g i) := by
    obtain ⟨a, ha, he⟩ := actionSpec g i
    have cov := grade_covariant g 1 (b i)
    rw [mul_one, mul_inv_cancel, he, map_smul] at cov
    constructor
    · intro hi
      rw [hi, he] at cov
      exact smul_right_injective W ha cov.symm
    · intro hi
      rw [hi, ← he] at cov
      have hinj : Function.Injective (rep g) := by
        intro u v huv
        have eq := congrArg (rep g⁻¹) huv
        change (rep g⁻¹ * rep g) u = (rep g⁻¹ * rep g) v at eq
        rwa [← map_mul, inv_mul_cancel, map_one] at eq
      exact hinj cov
  let restrictAction : Alt →* Equiv.Perm J := {
      toFun := fun g => (action g).subtypeEquiv (restricts g)
      map_one' := by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        change action 1 i.val = i.val
        simp
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro i
        apply Subtype.ext
        change action (g*h) i.val = action g (action h i.val)
        simp
    }
  have first_mem (i : J) : ((b i.val).1, (0 : Nonunit → ℂ)) = b i.val := by
    simpa only [grade_one] using i.property
  have nJ : Fintype.card J ≤ 4 := by
    have hindep : LinearIndependent ℂ (fun i : J => (b i.val).1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrArg (LinearMap.inl ℂ E (Nonunit → ℂ)) hc
      simp only [map_sum, map_smul, map_zero, LinearMap.inl_apply, first_mem] at h0
      exact (Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp Subtype.val Subtype.val_injective)) c h0
    exact hindep.fintype_card_le_finrank.trans (le_of_eq identity_grade_finrank)
  have hact (g : Alt) (i : J) : action g i.val = i.val := by
    have h := short_permutation_trivial nJ restrictAction g
    exact congrArg (fun q : Equiv.Perm J => (q i).val) h
  have grade_diag (g : Alt) (i : J) : ∃ a : ℂ, rep g (b i.val) = a • b i.val := by
    obtain ⟨a, _, he⟩ := actionSpec g i.val
    exact ⟨a, by rw [hact g i] at he; exact he⟩
  have grade_comm (g h : Alt) (i : J) :
      rep (g*h) (b i.val) = rep (h*g) (b i.val) := by
    obtain ⟨a, ha⟩ := grade_diag g i
    obtain ⟨c, hc⟩ := grade_diag h i
    simp [ha, hc, smul_smul, mul_comm a c]
  have on_neutral (g h : Alt) (u : E) :
      rep (g*h) (u, 0) = rep (h*g) (u, 0) := by
    have hmaps : (rep (g*h)).comp (grade 1) = (rep (h*g)).comp (grade 1) := by
      apply b.ext
      intro i
      obtain ⟨g0, hg0, hz⟩ := homogeneous i
      by_cases he : g0 = 1
      · subst g0
        simpa only [LinearMap.comp_apply, hg0] using grade_comm g h ⟨i, hg0⟩
      · simp [hz 1 (Ne.symm he)]
    have h := LinearMap.congr_fun hmaps (u, 0)
    simpa [grade_one] using h
  have noncomm := on_neutral shift otherShift testVector
  have hh := congrArg (fun u : W => u.1.val 1) noncomm
  have h₁ : ((shift * otherShift)⁻¹ : Alt).val 1 = 0 := by decide
  have h₂ : ((otherShift * shift)⁻¹ : Alt).val 1 = 3 := by decide
  change testVector.val (((shift * otherShift)⁻¹ : Alt).val 1) =
    testVector.val (((otherShift * shift)⁻¹ : Alt).val 1) at hh
  rw [h₁, h₂] at hh
  change (1 : ℂ) = 0 at hh
  norm_num at hh

private abbrev Two := Multiplicative (ZMod 2)

private def inclusion : groupAlg Two →ₐc[ℂ] groupAlg (Alt × Two) :=
  MonoidAlgebra.mapDomainBialgHom ℂ (MonoidHom.inr Alt Two)

private def quotient : groupAlg (Alt × Two) →ₐc[ℂ] groupAlg Alt :=
  MonoidAlgebra.mapDomainBialgHom ℂ (MonoidHom.fst Alt Two)

private def sectionMap : groupAlg Alt →ₐc[ℂ] groupAlg (Alt × Two) :=
  MonoidAlgebra.mapDomainBialgHom ℂ (MonoidHom.inl Alt Two)

private def retractMap : groupAlg (Alt × Two) →ₐc[ℂ] groupAlg Two :=
  MonoidAlgebra.mapDomainBialgHom ℂ (MonoidHom.snd Alt Two)

private theorem inclusion_of (g : Two) : inclusion (ofGroup g) = ofGroup ((1 : Alt), g) := by
  simp [inclusion, MonoidAlgebra.of_apply]

private theorem quotient_of (g : Alt × Two) : quotient (ofGroup g) = ofGroup g.1 := by
  simp [quotient, MonoidAlgebra.of_apply]

private theorem section_of (g : Alt) : sectionMap (ofGroup g) = ofGroup (g, (1 : Two)) := by
  simp [sectionMap, MonoidAlgebra.of_apply]

private theorem retract_of (g : Alt × Two) : retractMap (ofGroup g) = ofGroup g.2 := by
  simp [retractMap, MonoidAlgebra.of_apply]

private theorem section_cancel (b : groupAlg Alt) : quotient (sectionMap b) = b := by
  induction b using MonoidAlgebra.induction_on with
  | of g => rw [section_of, quotient_of]
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => simp [map_smul, hx]

private theorem retract_cancel (b : groupAlg Two) : retractMap (inclusion b) = b := by
  induction b using MonoidAlgebra.induction_on with
  | of g => rw [inclusion_of, retract_of]
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => simp [map_smul, hx]

private theorem quotient_inclusion (b : groupAlg Two) :
    quotient (inclusion b) = (counit (R := ℂ) b) • 1 := by
  induction b using MonoidAlgebra.induction_on with
  | of g => rw [inclusion_of, quotient_of, group_counit]; exact (one_smul ℂ _).symm
  | add x y hx hy => simp [map_add, hx, hy, add_smul]
  | smul c x hx => simp [map_smul, hx, smul_smul]

private def mergeFactors : groupAlg (Alt × Two) ⊗[ℂ] groupAlg Alt →ₗ[ℂ]
    groupAlg (Alt × Two) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b => inclusion (retractMap a) * sectionMap b)
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp))

private theorem merge_coproduct (a : groupAlg (Alt × Two)) :
    mergeFactors (TensorProduct.map LinearMap.id quotient.toLinearMap (comul (R := ℂ) a)) =
      a := by
  let m := mergeFactors.comp
    ((TensorProduct.map LinearMap.id quotient.toLinearMap).comp (comul (R := ℂ)))
  change m a = a
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change mergeFactors (TensorProduct.map LinearMap.id quotient.toLinearMap
      (comul (R := ℂ) (ofGroup g))) = ofGroup g
    rw [group_comul, TensorProduct.map_tmul]
    change mergeFactors (ofGroup g ⊗ₜ[ℂ] quotient (ofGroup g)) = _
    simp only [mergeFactors, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      retract_of, inclusion_of, quotient_of, section_of, ← map_mul]
    congr
    ext <;> simp
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => simp [map_smul, hx]

private theorem inclusion_coinvariant (b : groupAlg Two) :
    TensorProduct.map LinearMap.id quotient.toLinearMap
      (comul (R := ℂ) (inclusion b)) = inclusion b ⊗ₜ[ℂ] (1 : groupAlg Alt) := by
  let lhs := (TensorProduct.map LinearMap.id quotient.toLinearMap).comp
    ((comul (R := ℂ)).comp inclusion.toLinearMap)
  let rhs := ((TensorProduct.mk ℂ _ _).flip (1 : groupAlg Alt)).comp inclusion.toLinearMap
  change lhs b = rhs b
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    change TensorProduct.map LinearMap.id quotient.toLinearMap
      (comul (R := ℂ) (inclusion (ofGroup g))) = inclusion (ofGroup g) ⊗ₜ[ℂ] (1 : groupAlg Alt)
    rw [inclusion_of, group_comul, TensorProduct.map_tmul]
    change ofGroup ((1 : Alt), g) ⊗ₜ[ℂ] quotient (ofGroup ((1 : Alt), g)) = _
    rw [quotient_of]
    change ofGroup ((1 : Alt), g) ⊗ₜ[ℂ] ofGroup (1 : Alt) = _
    rw [show ofGroup (1 : Alt) = 1 from map_one (MonoidAlgebra.of ℂ Alt)]
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => simp [map_smul, hx]

private theorem split_abelianExtension : IsAbelianExtension ℂ (groupAlg (Alt × Two)) := by
  refine ⟨groupAlg Two, groupAlg Alt, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inclusion, quotient,
    Function.LeftInverse.injective retract_cancel, Function.RightInverse.surjective section_cancel,
    ?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact inclusion_coinvariant b
    · intro ha
      change TensorProduct.map LinearMap.id quotient.toLinearMap (comul (R := ℂ) a) =
        a ⊗ₜ[ℂ] (1 : groupAlg Alt) at ha
      have he := merge_coproduct a
      rw [ha] at he
      refine ⟨retractMap a, ?_⟩
      simpa [mergeFactors] using he
  · let S := Submodule.span ℂ {x | ∃ (a : groupAlg (Alt × Two)) (b : groupAlg Two),
        counit (R := ℂ) b = 0 ∧ x = a * inclusion b}
    change quotient.toLinearMap.ker = S
    have hdiff (a : groupAlg (Alt × Two)) : a - sectionMap (quotient a) ∈ S := by
      let d := LinearMap.id - sectionMap.toLinearMap.comp quotient.toLinearMap
      change d a ∈ S
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        change ofGroup g - sectionMap (quotient (ofGroup g)) ∈ S
        rw [quotient_of, section_of]
        apply Submodule.subset_span
        refine ⟨ofGroup (g.1, (1 : Two)), ofGroup g.2 - 1, ?_, ?_⟩
        · simp
        · rw [map_sub, inclusion_of, map_one, mul_sub, mul_one, ← map_mul]
          congr
          ext <;> simp
      | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
      | smul c x hx => rw [map_smul]; exact S.smul_mem c hx
    apply le_antisymm
    · intro a ha
      change quotient a = 0 at ha
      simpa [ha] using hdiff a
    · apply Submodule.span_le.mpr
      rintro x ⟨a, b, hb, rfl⟩
      change quotient (a * inclusion b) = 0
      rw [map_mul, quotient_inclusion, hb, zero_smul, mul_zero]

private def productRep : Alt × Two →* Module.End ℂ W :=
  rep.comp (MonoidHom.fst Alt Two)

private def productGrade (g : Alt × Two) : W →ₗ[ℂ] W :=
  if g.2 = 1 then grade g.1 else 0

private theorem productGrade_orth (g h : Alt × Two) (v : W) :
    productGrade g (productGrade h v) = if g = h then productGrade g v else 0 := by
  rcases g with ⟨a, s⟩
  rcases h with ⟨b, t⟩
  by_cases hs : s = 1 <;> by_cases ht : t = 1
  · subst s; subst t
    simpa [productGrade] using grade_orth a b v
  · simp [productGrade, hs, ht, Ne.symm ht]
  · simp [productGrade, hs, ht]
  · simp [productGrade, hs, ht]

private theorem productGrade_total (v : W) : ∑ g : Alt × Two, productGrade g v = v := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ g : Alt, grade g v := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_eq_single (1 : Two)]
      · simp [productGrade]
      · intro k _ hk
        simp [productGrade, hk]
      · simp
    _ = v := grade_sum v

private theorem productGrade_covariant (g h : Alt × Two) (v : W) :
    productRep g (productGrade h v) = productGrade (g*h*g⁻¹) (productRep g v) := by
  have hiff : (g*h*g⁻¹).2 = 1 ↔ h.2 = 1 := by
    change g.2 * h.2 * g.2⁻¹ = 1 ↔ h.2 = 1
    simp
  by_cases hh : h.2 = 1
  · simpa [productGrade, productRep, hh, hiff] using grade_covariant g.1 h.1 v
  · simp [productGrade, hh]

private def counterModule : YetterDrinfeld (k := ℂ) (A := groupAlg (Alt × Two)) (V := W) :=
  groupModule productRep productGrade productGrade_orth productGrade_total productGrade_covariant

private theorem counter_braid (u v : W) :
    braid counterModule u v = ∑ g : Alt, rep g v ⊗ₜ[ℂ] grade g u := by
  rw [counterModule, groupModule_braid, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (1 : Two)]
  · simp [productRep, productGrade]
  · intro k _ hk
    simp [productGrade, hk]
  · simp

private theorem not_set_theoretical : ¬ IsSetTheoretical counterModule := by
  rintro ⟨n, b, r, _, _, _, _, h⟩
  apply no_monomial_braiding b
  intro i j
  obtain ⟨z, _, hz⟩ := h i j
  exact ⟨(r (i,j)).1, (r (i,j)).2, z, (counter_braid _ _).symm.trans hz⟩

end

end OMA.S_arxiv_2302_09769

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_09769.main) := by
  intro h
  open OMA.S_arxiv_2302_09769 in
  exact not_set_theoretical (h ℂ inferInstance inferInstance inferInstance
    (groupAlg (Alt × Two)) inferInstance inferInstance inferInstance split_abelianExtension
    W inferInstance inferInstance inferInstance counterModule)
