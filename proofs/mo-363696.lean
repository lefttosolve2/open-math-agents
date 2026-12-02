import OMAStatements.S_mo_363696

namespace D8NonKaroubi
open CategoryTheory CategoryTheory.Limits

abbrev Obj := ULift.{1} (ℕ × ℕ)
def size (p : Obj) : ℕ := 2*p.down.1+3*p.down.2
abbrev Vec (p : Obj) := Fin (size p) → ℚ
def represent (p : Obj) : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Vec p)
abbrev C := InducedCategory (ModuleCat.{0} ℚ) represent

def lm {p q : C} (f : p ⟶ q) : Vec p →ₗ[ℚ] Vec q := f.hom.hom

def mk {p q : C} (f : Vec p →ₗ[ℚ] Vec q) : p ⟶ q :=
  InducedCategory.homMk (ModuleCat.ofHom f)

lemma lm_mk {p q : C} (f : Vec p →ₗ[ℚ] Vec q) : lm (mk f)=f := rfl
lemma lm_comp {p q r : C} (f : p ⟶ q) (g : q ⟶ r) : lm (f ≫ g)=(lm g).comp (lm f) := rfl
lemma lm_id (p : C) : lm (𝟙 p)=LinearMap.id := rfl
lemma lm_zero {p q : C} : lm (0 : p ⟶ q)=0 := rfl
lemma lm_add {p q : C} (f g : p ⟶ q) : lm (f+g)=lm f+lm g := rfl

lemma hom_ext {p q : C} {f g : p ⟶ q} (h : lm f=lm g) : f=g := by
  apply InducedCategory.hom_ext
  exact ModuleCat.hom_ext h

def lmAdd {p q : C} : (p ⟶ q) →+ (Vec p →ₗ[ℚ] Vec q) where
  toFun := lm
  map_zero' := lm_zero
  map_add' := lm_add

lemma lm_sum {J : Type} {p q : C} (s : Finset J) (f : J → (p ⟶ q)) :
    lm (∑ j ∈ s,f j)=∑ j ∈ s,lm (f j) := map_sum lmAdd _ _

lemma vec_finrank (p : C) : Module.finrank ℚ (Vec p)=size p := by
  simpa only [Fintype.card_fin] using (Module.finrank_pi ℚ (ι := Fin (size p)))

def sumObj {m : ℕ} (F : Fin m → C) : C :=
  ULift.up (∑ j,(F j).down.1,∑ j,(F j).down.2)

noncomputable def sumEquiv {m : ℕ} (F : Fin m → C) :
    Vec (sumObj F) ≃ₗ[ℚ] (∀ j,Vec (F j)) :=
  LinearEquiv.ofFinrankEq _ _ (by
    have hl : Module.finrank ℚ (Vec (sumObj F))=
        2*(∑ j,(F j).down.1)+3*(∑ j,(F j).down.2) := by
      simpa only [size,sumObj] using vec_finrank (sumObj F)
    have hr : Module.finrank ℚ (∀ j,Vec (F j))=
        ∑ j,(2*(F j).down.1+3*(F j).down.2) := by
      simpa only [vec_finrank,size] using
        (Module.finrank_pi_fintype ℚ (M := fun j => Vec (F j)))
    rw [hl,hr]
    simp only [Finset.sum_add_distrib,Finset.mul_sum])

noncomputable abbrev cone {m : ℕ} (F : Fin m → C) : Bicone F where
  pt := sumObj F
  π j := mk ((LinearMap.proj j).comp (sumEquiv F).toLinearMap)
  ι j := mk ((sumEquiv F).symm.toLinearMap.comp (LinearMap.single ℚ (fun j => Vec (F j)) j))
  ι_π j k := by
    classical
    by_cases h : j=k
    · subst k
      simp only [dif_pos rfl,eqToHom_refl]
      apply hom_ext
      ext v
      simp [lm_comp,lm_mk,lm_id,LinearMap.comp_apply,LinearMap.single_apply]
    · simp only [dif_neg h]
      apply hom_ext
      ext v
      simp [lm_comp,lm_mk,lm_zero,LinearMap.comp_apply,LinearMap.single_apply,h,Ne.symm h]

lemma cone_total {m : ℕ} (F : Fin m → C) :
    (∑ j,(cone F).π j ≫ (cone F).ι j)=𝟙 (cone F).pt := by
  dsimp only [cone]
  apply hom_ext
  rw [lm_sum]
  simp only [cone,lm_comp,lm_mk,lm_id]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.single_apply,LinearEquiv.coe_toLinearMap]
  rw [←map_sum,LinearMap.sum_single_apply]
  exact (sumEquiv F).symm_apply_apply v

instance : HasFiniteBiproducts C where
  out m := ⟨fun F => hasBiproduct_of_total (cone F) (cone_total F)⟩

end D8NonKaroubi

namespace D8NonKaroubi
open CategoryTheory CategoryTheory.Limits

def X : C := ULift.up (0,1)
def I : C := ULift.up (1,0)

noncomputable def splitE : Vec X ≃ₗ[ℚ] (Vec I × ℚ) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,vec_finrank,vec_finrank]
    norm_num [size,X,I])

noncomputable def rL : Vec X →ₗ[ℚ] Vec I :=
  (LinearMap.fst ℚ (Vec I) ℚ).comp splitE.toLinearMap
noncomputable def iL : Vec I →ₗ[ℚ] Vec X :=
  splitE.symm.toLinearMap.comp (LinearMap.inl ℚ (Vec I) ℚ)
noncomputable def r : X ⟶ I := mk rL
noncomputable def i : I ⟶ X := mk iL
noncomputable def e : X ⟶ X := r ≫ i

lemma i_r : i ≫ r=𝟙 I := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  simp [i,r,lm_comp,lm_mk,lm_id,rL,iL]

lemma e_idem : e ≫ e=e := by
  change (r ≫ i) ≫ (r ≫ i)=r ≫ i
  calc
    _ = r ≫ (i ≫ r) ≫ i := by simp only [Category.assoc]
    _ = _ := by rw [i_r];simp

lemma no_complement : ¬ ∃ (K : C) (s : K ⟶ X) (p : X ⟶ K),
    s ≫ p=𝟙 K ∧ (p ≫ s)+e=𝟙 X := by
  rintro ⟨K,s,p,hps,hcomp⟩
  let S : Vec K →ₗ[ℚ] Vec X := lm s
  let P : Vec X →ₗ[ℚ] Vec K := lm p
  have hps' : P.comp S=LinearMap.id := by
    simpa only [lm_comp,lm_id] using congrArg (fun f : K ⟶ K => lm f) hps
  have hsum' : S.comp P+iL.comp rL=LinearMap.id := by
    simpa only [e,r,i,lm_add,lm_comp,lm_mk,lm_id] using
      congrArg (fun f : X ⟶ X => lm f) hcomp
  have hSP (k : Vec K) : P (S k)=k :=
    congrArg (fun f : Vec K →ₗ[ℚ] Vec K => f k) hps'
  have hsum (x : Vec X) : S (P x)+iL (rL x)=x :=
    congrArg (fun f : Vec X →ₗ[ℚ] Vec X => f x) hsum'
  have hfirst (k : Vec K) : (splitE (S k)).1=0 := by
    have h := hsum (S k)
    rw [hSP] at h
    have he : iL (rL (S k))=0 :=
      add_left_cancel (show S k+iL (rL (S k))=S k+0 by simpa using h)
    have hh := congrArg (fun v : Vec X => (splitE v).1) he
    simpa [iL,rL] using hh
  let t : Vec K →ₗ[ℚ] ℚ :=
    (LinearMap.snd ℚ (Vec I) ℚ).comp (splitE.toLinearMap.comp S)
  let q : ℚ →ₗ[ℚ] Vec K :=
    P.comp (splitE.symm.toLinearMap.comp (LinearMap.inr ℚ (Vec I) ℚ))
  have hqt (k : Vec K) : q (t k)=k := by
    have hv : splitE.symm (0,(splitE (S k)).2)=S k := by
      apply splitE.injective
      simp only [LinearEquiv.apply_symm_apply]
      exact Prod.ext (hfirst k).symm rfl
    change P (splitE.symm (0,(splitE (S k)).2))=k
    rw [hv,hSP]
  have htq (z : ℚ) : t (q z)=z := by
    have hz : rL (splitE.symm (0,z))=0 := by simp [rL]
    have h := hsum (splitE.symm (0,z))
    simp only [hz,map_zero,add_zero] at h
    change (splitE (S (P (splitE.symm (0,z))))).2=z
    rw [h]
    simp
  let eqv : Vec K ≃ₗ[ℚ] ℚ :=
    { toFun := t
      invFun := q
      left_inv := hqt
      right_inv := htq
      map_add' := t.map_add
      map_smul' := t.map_smul }
  have hrank : size K=1 := by
    calc
      size K = Module.finrank ℚ (Vec K) := (vec_finrank K).symm
      _ = Module.finrank ℚ ℚ := eqv.finrank_eq
      _ = 1 := by simp
  unfold size at hrank
  omega

lemma whole : ∃ (D : Type 1) (cat : Category.{0} D), letI : Category.{0} D := cat
    ∃ pre : Preadditive D, letI : Preadditive D := pre
      ∃ _ : HasFiniteBiproducts D, ∃ (Y : D) (f : Y ⟶ Y),
        f ≫ f=f ∧ (∃ (J : D) (r : Y ⟶ J) (i : J ⟶ Y), i ≫ r=𝟙 J ∧ r ≫ i=f) ∧
        ¬ ∃ (K : D) (s : K ⟶ Y) (p : Y ⟶ K), s ≫ p=𝟙 K ∧ (p ≫ s)+f=𝟙 Y := by
  refine ⟨C,inferInstance,inferInstance,inferInstance,X,e,e_idem,?_,?_⟩
  · exact ⟨I,r,i,i_r,rfl⟩
  · exact no_complement

end D8NonKaroubi

theorem OMA.solution : type_of% @OMA.S_mo_363696.main := D8NonKaroubi.whole
