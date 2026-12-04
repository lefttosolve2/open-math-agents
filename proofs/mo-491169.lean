import OMAStatements.S_mo_491169
import Mathlib.RingTheory.AdjoinRoot

open AlgebraicGeometry CategoryTheory Opposite Polynomial HomogeneousLocalization
open OMA.S_mo_491169

universe u

namespace OMA.Mo491169Aux

section
variable {R : Type*} [CommRing R] (a b : R)

abbrev twoI := Ideal.span ({a,b} : Set R)
abbrev A := ↥(reesAlgebra (twoI a b))
noncomputable abbrev G := reesPiece (twoI a b)
noncomputable local instance : GradedRing (G a b) := reesGrading _
noncomputable def aa : A a b := (reesMonomial _ 1 a (by simpa using Ideal.subset_span (s := ({a,b} : Set R)) (by simp : a ∈ ({a,b} : Set R)))).val
noncomputable def bb : A a b := (reesMonomial _ 1 b (by simpa using Ideal.subset_span (s := ({a,b} : Set R)) (by simp : b ∈ ({a,b} : Set R)))).val
lemma aa_deg : aa a b ∈ G a b 1 := (reesMonomial _ _ _ _).property
lemma bb_deg : bb a b ∈ G a b 1 := (reesMonomial _ _ _ _).property
lemma a0_deg (r : R) : algebraMap R (A a b) r ∈ G a b 0 := by
  intro j hj
  change (C r).coeff j = 0
  simp [coeff_C, hj]

lemma gen : Algebra.adjoin R ({aa a b, bb a b} : Set (A a b)) = ⊤ := by
  let S := Algebra.adjoin R ({aa a b, bb a b} : Set (A a b))
  let F := (reesAlgebra (twoI a b)).val
  have h₁ : reesAlgebra (twoI a b) ≤ S.map F := by
    refine (adjoin_monomial_eq_reesAlgebra _).ge.trans ?_
    rw [Algebra.adjoin_le_iff]
    rintro p ⟨r, hr, rfl⟩
    obtain ⟨x,y,hxy⟩ := Ideal.mem_span_pair.mp hr
    rw [← hxy, map_add]
    apply add_mem
    · have ht : monomial 1 a ∈ S.map F := ⟨aa a b, Algebra.subset_adjoin (by simp), rfl⟩
      convert (S.map F).smul_mem ht x using 1
      apply Polynomial.ext
      intro i
      simp [coeff_monomial, coeff_smul, smul_eq_mul, mul_comm, mul_ite]
    · have ht : monomial 1 b ∈ S.map F := ⟨bb a b, Algebra.subset_adjoin (by simp), rfl⟩
      convert (S.map F).smul_mem ht y using 1
      apply Polynomial.ext
      intro i
      simp [coeff_monomial, coeff_smul, smul_eq_mul, mul_comm, mul_ite]
  apply top_unique
  intro p _
  obtain ⟨q,hq,he⟩ := h₁ p.property
  exact (Subtype.ext he : q = p) ▸ hq

lemma cover : Proj.basicOpen (G a b) (aa a b) ⊔ Proj.basicOpen (G a b) (bb a b) = ⊤ := by
  let f := fun i : Bool => if i then aa a b else bb a b
  have hg : Algebra.adjoin (G a b 0) (Set.range f) = ⊤ := by
    apply top_unique
    intro p hp'
    clear hp'
    have hp : p ∈ Algebra.adjoin R ({aa a b, bb a b} : Set (A a b)) := by rw [gen]; trivial
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      apply Algebra.subset_adjoin
      rcases (Set.mem_insert_iff.mp hx) with rfl | hx
      · exact ⟨true, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact ⟨false, rfl⟩
    | algebraMap r => exact (Algebra.adjoin (G a b 0) (Set.range f)).algebraMap_mem ⟨_, a0_deg a b r⟩
    | add x y hx hy ih jh => exact add_mem ih jh
    | mul x y hx hy ih jh => exact mul_mem ih jh
  have h := Proj.iSup_basicOpen_eq_top' (G a b) f (by intro i; cases i; exact ⟨1, bb_deg a b⟩; exact ⟨1, aa_deg a b⟩) hg
  simpa [f, iSup_bool_eq, sup_comm] using h

end

abbrev P := Polynomial ℚ
noncomputable def H (n : ℕ) : Ideal P := Ideal.span ({(X : P) ^ (n + 1)} : Set P)
noncomputable def B (n : ℕ) : Subring P :=
  ((Ideal.Quotient.mk (H n)).comp (C : ℚ →+* P)).range.comap (Ideal.Quotient.mk (H n))
abbrev R := ULift.{u} ((n : ℕ) → B n)
lemma memB (n : ℕ) (p : P) (h : p ∈ H n) : p ∈ B n := by
  change ∃ c : ℚ, Ideal.Quotient.mk (H n) (C c) = Ideal.Quotient.mk (H n) p
  exact ⟨0, by simp [Ideal.Quotient.eq_zero_iff_mem.mpr h]⟩
noncomputable def a : R.{u} := ⟨fun n => ⟨X ^ (n+1), memB n _ (Ideal.subset_span (by simp))⟩⟩
noncomputable def b : R.{u} := ⟨fun n => ⟨X ^ (n+2), memB n _ (by
  rw [H, Ideal.mem_span_singleton]
  exact ⟨X, by rw [← pow_succ]⟩)⟩⟩
noncomputable def e (n : ℕ) : R.{u} := ⟨fun j => if j = n then 1 else 0⟩
noncomputable def c (q : ℚ) : R.{u} := ⟨fun _ => ⟨C q, ⟨q,rfl⟩⟩⟩
noncomputable def ρ (n : ℕ) : R.{u} →+* P where
  toFun r := (r.down n).val
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
@[simp] lemma ρ_a (n : ℕ) : ρ n a.{u} = X ^ (n+1) := rfl
@[simp] lemma ρ_b (n : ℕ) : ρ n b.{u} = X ^ (n+2) := rfl
@[simp] lemma ρ_c (n : ℕ) (q : ℚ) : ρ n (c.{u} q) = C q := rfl
@[simp] lemma ρ_e (n : ℕ) : ρ n (e.{u} n) = 1 := by simp [ρ, e]
noncomputable abbrev S := A a.{u} b
noncomputable abbrev D := G a.{u} b
noncomputable local instance : GradedRing D.{u} := reesGrading _
noncomputable abbrev inc : R.{u} →+* S.{u} := algebraMap _ _
noncomputable def t (n : ℕ) : S.{u} := inc (e n) * aa a b
lemma t_deg (n : ℕ) : t.{u} n ∈ D 1 := by
  exact SetLike.mul_mem_graded (a0_deg a b _) (aa_deg a b)

lemma bpow (n : ℕ) : e.{u} n * b ^ (n+1) = e n * a * a ^ (n+1) := by
  apply ULift.ext
  funext j
  apply Subtype.ext
  change ρ j (e n * b ^ (n+1)) = ρ j (e n * a * a ^ (n+1))
  simp only [map_mul, map_pow, ρ_a, ρ_b]
  by_cases h : j = n
  · subst j
    rw [ρ_e, one_mul, one_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  · have hz : ρ j (e.{u} n) = 0 := by
      change Subtype.val (if j = n then (1 : B j) else 0) = 0
      rw [if_neg h]
      rfl
    rw [hz, zero_mul, zero_mul, zero_mul]

lemma bred (n : ℕ) : inc (e.{u} n) * bb a b ^ (n+1) = inc (e n * a) * aa a b ^ (n+1) := by
  apply Subtype.ext
  change C (e n) * (monomial 1 b) ^ (n+1) = C (e n * a) * (monomial 1 a) ^ (n+1)
  simp only [monomial_pow, C_mul_monomial, one_mul]
  rw [bpow]

lemma opens_cover (n : ℕ) : Proj.basicOpen D (t.{u} n) ⊔ Proj.basicOpen D (1 - inc (e n)) = ⊤ := by
  let E := Proj.basicOpen D (inc (e.{u} n))
  let F := Proj.basicOpen D (1 - inc (e.{u} n))
  have hEF : E ⊔ F = ⊤ := by
    apply top_unique
    intro x _
    change x ∈ E ∨ x ∈ F
    simp only [E, F, Proj.mem_basicOpen]
    by_contra! h
    have hg : (1 : S.{u}) ∈ x.asHomogeneousIdeal := by
      simpa only [add_sub_cancel] using add_mem h.1 h.2
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (show (1 : S.{u}) ∈ x.asHomogeneousIdeal.toIdeal from hg) isUnit_one)
  have hB : E ⊓ Proj.basicOpen D (bb a b) ≤ Proj.basicOpen D (aa a b) := by
    rw [← Proj.basicOpen_pow D (bb a b) (n+1) (Nat.succ_pos _), ← Proj.basicOpen_mul, bred,
      Proj.basicOpen_mul, Proj.basicOpen_pow _ _ _ (Nat.succ_pos _)]
    exact inf_le_right
  have hE : E ≤ Proj.basicOpen D (aa a b) := by
    calc
      E = E ⊓ (Proj.basicOpen D (aa a b) ⊔ Proj.basicOpen D (bb a b)) := by rw [cover, inf_top_eq]
      _ ≤ _ := by rw [inf_sup_left]; exact sup_le inf_le_right hB
  rw [t, Proj.basicOpen_mul, inf_eq_left.mpr hE]
  exact hEF

lemma opens_disjoint (n : ℕ) : Proj.basicOpen D (t.{u} n) ⊓ Proj.basicOpen D (1 - inc (e n)) = ⊥ := by
  rw [← Proj.basicOpen_mul]
  have he : e.{u} n * (1 - e n) = 0 := by
    apply ULift.ext
    funext j
    by_cases h : j = n <;> simp [e, h]
  have hinc : inc (e.{u} n) * (1 - inc (e n)) = 0 := by
    rw [← map_one inc, ← map_sub, ← map_mul, he, map_zero]
  rw [t, mul_right_comm, hinc, zero_mul, Proj.basicOpen_zero]

lemma restrict_surj {Y : Scheme} (U V : Y.Opens) (hu : U ⊔ V = ⊤) (hv : U ⊓ V = ⊥) :
    Function.Surjective (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom := by
  intro x
  let W : Bool → Y.Opens := fun i => if i then U else V
  let s : (i : Bool) → Γ(Y, W i) := fun i => Bool.rec (motive := fun j => Γ(Y, W j)) 0 x i
  have hc : TopCat.Presheaf.IsCompatible Y.presheaf W s := by
    intro i j
    cases i <;> cases j
    · rfl
    · have h : W false ⊓ W true = ⊥ := by simpa [W, inf_comm] using hv
      letI : Subsingleton Γ(Y, W false ⊓ W true) := CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty h)
      exact Subsingleton.elim _ _
    · have h : W true ⊓ W false = ⊥ := hv
      letI : Subsingleton Γ(Y, W true ⊓ W false) := CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty h)
      exact Subsingleton.elim _ _
    · rfl
  obtain ⟨z,hz,_⟩ := Y.sheaf.existsUnique_gluing' W ⊤ (fun i => homOfLE le_top)
    (by simpa [iSup_bool_eq, W, sup_comm] using hu.ge) s hc
  exact ⟨z, hz true⟩

lemma iso_surj {V W : CommRingCat} (i : V ≅ W) : Function.Surjective i.hom.hom := by
  intro w
  refine ⟨i.inv w, ?_⟩
  change (i.inv ≫ i.hom) w = w
  simp

lemma compApp {A B C : Scheme} (ι : A ⟶ B) (f : B ⟶ C) :
    (ι ≫ f).appTop = f.appTop ≫ ι.appTop := Scheme.Hom.comp_appTop _ _

lemma iso_app_surj {A B : Scheme} (i : A ≅ B) : Function.Surjective i.inv.appTop.hom := by
  intro x
  refine ⟨i.hom.appTop x, ?_⟩
  change (i.hom.appTop ≫ i.inv.appTop) x = x
  rw [← compApp, i.inv_hom_id]
  rfl

set_option maxHeartbeats 1500000 in
lemma away_surj (n : ℕ) :
    Function.Surjective (Proj.awayι D (t.{u} n) (t_deg n) (by omega)).appTop.hom := by
  let v := Proj.basicOpen D (t.{u} n)
  let i := Proj.basicOpenIsoSpec D (t.{u} n) (t_deg n) (by omega)
  have hi : (Proj.awayι D (t.{u} n) (t_deg n) (by omega)).appTop = v.ι.appTop ≫ i.inv.appTop := compApp i.inv v.ι
  rw [hi]
  have hs := restrict_surj _ _ (opens_cover.{u} n) (opens_disjoint.{u} n)
  have hz : v.ι.appTop = (Proj D).presheaf.map (homOfLE (le_top : v ≤ ⊤)).op ≫ v.topIso.inv := by rfl
  rw [hz]
  simp only [CommRingCat.hom_comp, RingHom.coe_comp]
  exact (iso_app_surj i).comp ((iso_surj v.topIso.symm).comp hs)

abbrev K := FractionRing P
noncomputable abbrev j : P →+* K := algebraMap P K
noncomputable def g₀ (n : ℕ) : S.{u} →+* K :=
  (eval₂RingHom (j.comp (ρ n)) ((j X) ^ (n+1))⁻¹).comp (reesAlgebra (twoI a b)).val.toRingHom

@[simp] lemma g₀_const (n : ℕ) (r : R.{u}) : g₀ n (inc r) = j (ρ n r) := by
  change (eval₂RingHom _ _) (C r) = _
  simp

lemma jX_ne : j X ≠ 0 := fun h => X_ne_zero ((IsFractionRing.injective P K) (h.trans (map_zero j).symm))

@[simp] lemma g₀_a (n : ℕ) : g₀.{u} n (aa a b) = 1 := by
  change (eval₂RingHom _ _) (monomial 1 a) = _
  simp [eval₂_monomial]

@[simp] lemma g₀_b (n : ℕ) : g₀.{u} n (bb a b) = j X := by
  change eval₂ (j.comp (ρ n)) ((j X) ^ (n+1))⁻¹ (monomial 1 b) = _
  simp only [eval₂_monomial, RingHom.comp_apply, ρ_b, pow_one]
  rw [map_pow, pow_succ, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ jX_ne), one_mul]

lemma g₀_range (n : ℕ) (z : S.{u}) : g₀ n z ∈ j.range := by
  have hz : z ∈ Algebra.adjoin R ({aa a b, bb a b} : Set S) := by rw [gen]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx
    · rw [g₀_a]; exact one_mem _
    · rw [Set.mem_singleton_iff.mp hx, g₀_b]; exact ⟨X,rfl⟩
  | algebraMap r => rw [g₀_const]; exact ⟨ρ n r,rfl⟩
  | add x y hx hy ih jh => rw [map_add]; exact add_mem ih jh
  | mul x y hx hy ih jh => rw [map_mul]; exact mul_mem ih jh

noncomputable def lower : P ≃+* j.range :=
  RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective P K (congrArg Subtype.val h), j.rangeRestrict_surjective⟩

noncomputable def g (n : ℕ) : S.{u} →+* P := lower.symm.toRingHom.comp ((g₀ n).codRestrict j.range (g₀_range n))

lemma g_eq (n : ℕ) (z : S.{u}) (w : P) (h : g₀ n z = j w) : g n z = w := by
  apply lower.injective
  change lower (lower.symm _) = lower w
  rw [RingEquiv.apply_symm_apply]
  exact Subtype.ext h

@[simp] lemma g_const (n : ℕ) (r : R.{u}) : g n (inc r) = ρ n r := g_eq _ _ _ (g₀_const _ _)
@[simp] lemma g_t (n : ℕ) : g n (t.{u} n) = 1 := g_eq _ _ _ (by simp [t])
@[simp] lemma g_b (n : ℕ) : g.{u} n (bb a b) = X := g_eq _ _ _ (g₀_b _)

noncomputable def loc (n : ℕ) : Away D (t.{u} n) →+* P :=
  (IsLocalization.lift (M := Submonoid.powers (t n)) (S := Localization.Away (t n)) (g := g n) (by
    rintro ⟨s, k, rfl⟩
    simp)).comp (algebraMap (Away D (t n)) (Localization.Away (t n)))

lemma loc_mk (n : ℕ) (p : NumDenSameDeg D (Submonoid.powers (t.{u} n))) :
    loc n (HomogeneousLocalization.mk p) = g n p.num := by
  have he : g n p.den = 1 := by
    obtain ⟨k,hk⟩ := p.den_mem
    simp [← hk]
  simp only [loc, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_mk,
    Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp [he]

lemma φ_const (n : ℕ) (r : R.{u}) : loc n ((fromZeroRingHom D (Submonoid.powers (t n)))
      (GradedRing.projZeroRingHom' D (inc r))) = ρ n r := by
  have he : (GradedRing.projZeroRingHom' D (inc r) : S.{u}) = inc r :=
    congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe D ⟨_, a0_deg a b r⟩)
  change loc n (HomogeneousLocalization.mk ⟨0, _, 1, one_mem _⟩) = _
  rw [loc_mk]
  change g n (GradedRing.projZeroRingHom' D (inc r) : S.{u}) = _
  rw [he, g_const]

lemma φ_surj (n : ℕ) : Function.Surjective (loc.{u} n) := by
  have hc (q : ℚ) : ∃ z : Away D (t.{u} n), loc n z = C q :=
    ⟨_, (φ_const n (c.{u} q)).trans (ρ_c.{u} n q)⟩
  have hx : ∃ z : Away D (t.{u} n), loc n z = X := by
    refine ⟨HomogeneousLocalization.mk ⟨1, ⟨bb a b, bb_deg a b⟩, ⟨t n, t_deg n⟩, ⟨1, pow_one _⟩⟩, ?_⟩
    exact (loc_mk _ _).trans (g_b n)
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x+y, by rw [map_add, hx, hy]⟩
  | monomial k q =>
    induction k with
    | zero => exact hc q
    | succ k ih =>
      obtain ⟨x, hx⟩ := hx
      obtain ⟨y, hy⟩ := ih
      exact ⟨y * x, by rw [map_mul, hx, hy, monomial_mul_X]⟩

noncomputable abbrev f := blowupMap (twoI a.{u} b)
noncomputable abbrev Y := blowup (twoI a.{u} b)
noncomputable abbrev T := ↥Γ(Y.{u}, ⊤)
noncomputable abbrev U := ↥Γ(Spec (CommRingCat.of R.{u}), ⊤)
noncomputable def E (n : ℕ) : T.{u} →+* P := (loc n).comp
  ((Scheme.ΓSpecIso _).hom.hom.comp (Proj.awayι D (t n) (t_deg n) (by omega)).appTop.hom)

lemma E_surj (n : ℕ) : Function.Surjective (E.{u} n) :=
  (φ_surj n).comp ((iso_surj (Scheme.ΓSpecIso _)).comp (away_surj n))

set_option maxHeartbeats 1000000 in
lemma E_base (n : ℕ) (r : U.{u}) : E n (f.appTop r) = ρ n ((Scheme.ΓSpecIso _).hom r) := by
  let ι := Proj.awayι D (t.{u} n) (t_deg n) (by omega)
  let m := CommRingCat.ofHom ((fromZeroRingHom D (Submonoid.powers (t.{u} n))).comp
    ((GradedRing.projZeroRingHom' D).comp inc))
  have hz : ι ≫ f = Spec.map m := by
    change _ ≫ _ ≫ _ = _
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have hh : f.appTop ≫ ι.appTop = (Spec.map m).appTop :=
    (compApp ι f).symm.trans (congrArg (fun g => g.appTop) hz)
  change loc n (((f.appTop ≫ ι.appTop) ≫ (Scheme.ΓSpecIso _).hom) r) = _
  rw [hh, Scheme.ΓSpecIso_naturality]
  exact φ_const n _

lemma fg : (twoI a.{u} b).FG := by
  classical
  exact ⟨{a,b}, by simp [twoI]⟩

set_option maxHeartbeats 1500000 in
lemma notfinite : letI : Algebra U.{u} T.{u} := f.appTop.hom.toAlgebra; ¬ Module.Finite U.{u} T.{u} := by
  classical
  letI : Algebra U.{u} T.{u} := f.appTop.hom.toAlgebra
  intro ht
  obtain ⟨s, hs⟩ := ht.fg_top
  let n := s.card
  let q := Ideal.Quotient.mk (H n)
  let F : T.{u} →+* P ⧸ H n := q.comp (E n)
  let K := Submodule.span ℚ (↑(s.image F) : Set (P ⧸ H n))
  have hm (t : T.{u}) : F t ∈ K := by
    have hts : t ∈ Submodule.span U (↑s : Set T) := hs.symm ▸ Submodule.mem_top
    induction hts using Submodule.span_induction with
    | mem t ht => exact Submodule.subset_span (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
    | zero => rw [map_zero]; exact K.zero_mem
    | add x y hx hy ih jh => rw [map_add]; exact K.add_mem ih jh
    | smul r x hx ih =>
      let r₀ : R.{u} := (Scheme.ΓSpecIso (CommRingCat.of R)).hom r
      obtain ⟨v, hv⟩ : ∃ v : ℚ, q (C v) = q (ρ n r₀) := (r₀.down n).property
      have he : F (r • x) = v • F x := by
        rw [Algebra.smul_def r x, map_mul, (show v • F x = q (C v) * F x from Algebra.smul_def v (F x))]
        change q (E n (f.appTop r)) * _ = q (C v) * _
        rw [E_base]
        change q (ρ n r₀) * _ = _
        rw [hv]
      rw [he]
      exact K.smul_mem _ ih
  have hsurj : Function.Surjective F := Ideal.Quotient.mk_surjective.comp (E_surj n)
  have hK : K = ⊤ := top_unique (fun x _ => by obtain ⟨z,rfl⟩ := hsurj x; exact hm z)
  have hdim : Module.finrank ℚ (P ⧸ H n) = n+1 := by
    rw [H, finrank_quotient_span_eq_natDegree, natDegree_pow, natDegree_X, mul_one]
  have hl := finrank_span_finset_le_card (R := ℚ) (s.image F)
  change Module.finrank ℚ K ≤ (s.image F).card at hl
  rw [hK, finrank_top, hdim] at hl
  have hle := Finset.card_image_le (s := s) (f := F)
  change s.card + 1 ≤ _ at hl
  omega

end OMA.Mo491169Aux

open OMA.Mo491169Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491169.main) := by
  intro h
  exact notfinite (h _ _ fg).1
