import OMAStatements.S_mo_472235

open CategoryTheory CategoryTheory.Limits DerivedCategory
namespace Family472235
noncomputable section
universe u
variable {R k : Type u} [CommRing R] [Field k]
abbrev rk (j : ℤ) : ℕ := if 0 ≤ j ∧ j ≤ 5 then if j=0 ∨ j=5 then 1 else 2 else 0
def diff (x b l : R) : (j : ℤ) → Matrix (Fin (rk (j+1))) (Fin (rk j)) R
  | 0 => !![0; x]
  | 1 => !![x, 0; 0, b]
  | 2 => !![b, b; b, b*l]
  | 3 => !![x, 0; 0, b]
  | 4 => !![0, x]
  | _ => 0
lemma dsq (x b l : R) (hx : x*b=0) (hb : b*b=0) (j : ℤ) :
    diff x b l (j+1) * diff x b l j = 0 := by
  have bx : b*x=0 := mul_comm b x ▸ hx
  by_cases hj : 0 ≤ j ∧ j ≤ 4
  · obtain ⟨_,_⟩ := hj
    interval_cases j
    · change !![x,0;0,b] * !![0;x] = 0
      ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, bx]
    · change !![b,b;b,b*l] * !![x,0;0,b] = 0
      ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, bx, hb, mul_right_comm b l b]
    · change !![x,0;0,b] * !![b,b;b,b*l] = 0
      ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hb, ← mul_assoc]
    · change !![0,x] * !![x,0;0,b] = 0
      ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]
    · exact Matrix.zero_mul _
  · ext i k
    have hi := i.isLt
    have hk := k.isLt
    simp only [rk] at hi hk
    split at hi <;> split at hk <;> omega
structure Model (k R : Type u) [Field k] [CommRing R] where
  x : R
  b : R
  r : R →+* k
  rx : r x = 0
  unit : ∀ a, r a ≠ 0 → IsUnit a
  cx : ∀ {a c}, x*a=x*c → r a=r c
  cb : ∀ {a c}, b*a=b*c → r a=r c
  cbx : ∀ {a c}, x*a=b*c → r a=0
  sq : ∀ l j, diff x b l (j+1) * diff x b l j = 0
variable (s : Model k R)
abbrev F (R : Type u) [CommRing R] (j : ℤ) := ModuleCat.of R (Fin (rk j) → R)
abbrev P (l : R) : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (F R) (fun j => ModuleCat.ofHom (diff s.x s.b l j).mulVecLin) (fun j => by
    apply ModuleCat.hom_ext
    change ((diff s.x s.b l (j+1)).mulVecLin).comp (diff s.x s.b l j).mulVecLin = 0
    rw [← Matrix.mulVecLin_mul, s.sq]; simp)
variable {l m t : R}
abbrev Mat {i j : ℤ} (f : F R i ⟶ F R j) : Matrix (Fin (rk j)) (Fin (rk i)) R := LinearMap.toMatrix' f.hom
abbrev M (f : P s l ⟶ P s m) (j : ℤ) := Mat (i := j) (j := j) (f.f j)
lemma matof {i j : ℤ} (B : Matrix (Fin (rk j)) (Fin (rk i)) R) : LinearMap.toMatrix' B.mulVecLin = B := LinearMap.toMatrix'.apply_symm_apply B
lemma comm (f : P s l ⟶ P s m) (j : ℤ) :
    M s f (j+1) * diff s.x s.b l j = diff s.x s.b m j * M s f j := by
  have h := congrArg (Mat (R:=R) (i:=j) (j:=j+1)) (f.comm j (j+1))
  simpa only [P, CochainComplex.of_d, M, Mat, ModuleCat.hom_comp, LinearMap.toMatrix'_comp, ModuleCat.hom_ofHom, matof] using h.symm
abbrev entry (B : Matrix (Fin 1) (Fin 1) R) := B 0 0
abbrev val (f : P s l ⟶ P s m) := s.r (entry (M s f 0))
lemma classifyMat (r : R →+* k) (x b l m : R)
    (cx : ∀ {a c : R}, x*a=x*c → r a = r c) (cb : ∀ {a c : R}, b*a=b*c → r a = r c)
    (cbx : ∀ {a c : R}, x*a=b*c → r a=0)
    (U V : Matrix (Fin 1) (Fin 1) R) (B C D E : Matrix (Fin 2) (Fin 2) R)
    (h0 : B * !![0;x] = !![0;x] * U) (h1 : C * !![x,0;0,b] = !![x,0;0,b] * B)
    (h2 : D * !![b,b;b,b*l] = !![b,b;b,b*m] * C)
    (h3 : E * !![x,0;0,b] = !![x,0;0,b] * D) (h4 : V * !![0,x] = !![0,x] * E) :
    let t := r (U 0 0)
    r B.det=t^2 ∧ r C.det=t^2 ∧ r D.det=t^2 ∧ r E.det=t^2 ∧ r V.det=t ∧ t*r l=t*r m := by
  dsimp only
  simp only [← Matrix.ext_iff, Fin.forall_fin_two, Fin.forall_fin_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h0 h1 h2 h3 h4
  obtain ⟨a0,a1⟩ := h0
  obtain ⟨⟨b0,b1⟩,b2,b3⟩ := h1
  obtain ⟨⟨c0,c1⟩,c2,c3⟩ := h2
  obtain ⟨⟨d0,d1⟩,d2,d3⟩ := h3
  obtain ⟨e0,e1⟩ := h4
  have B01 : r (B 0 1) = 0 := by simpa using cx (a:=B 0 1) (c:=0) (by linear_combination a0)
  have C01 : r (C 0 1) = 0 := by simpa using cb (a:=C 0 1) (c:=0) (by linear_combination b1+a0)
  have C10 : r (C 1 0) = 0 := cbx (c:=B 1 0) (by linear_combination b2)
  have E10 : r (E 1 0) = 0 := by simpa using cx (a:=E 1 0) (c:=0) (by linear_combination -e0)
  have D10 : r (D 1 0) = 0 := by simpa using cb (a:=D 1 0) (c:=0) (by linear_combination -d2-e0)
  have D01 : r (D 0 1) = 0 := cbx (c:=E 0 1) (by linear_combination -d1)
  have z0 := cx (a:=B 1 1) (c:=U 0 0) (by linear_combination a1)
  have z1 := cx (a:=C 0 0) (c:=B 0 0) (by linear_combination b0)
  have z2 := cb (a:=C 1 1) (c:=B 1 1) (by linear_combination b3)
  have z3 := cx (a:=E 0 0) (c:=D 0 0) (by linear_combination d0)
  have z4 := cb (a:=E 1 1) (c:=D 1 1) (by linear_combination d3)
  have z5 := cx (a:=V 0 0) (c:=E 1 1) (by linear_combination e1)
  have w0 := cb (a:=D 0 0+D 0 1) (c:=C 0 0+C 1 0) (by linear_combination c0)
  have w1 := cb (a:=D 0 0+D 0 1*l) (c:=C 0 1+C 1 1) (by linear_combination c1)
  have w2 := cb (a:=D 1 0+D 1 1) (c:=C 0 0+m*C 1 0) (by linear_combination c2)
  have w3 := cb (a:=D 1 0+D 1 1*l) (c:=C 0 1+m*C 1 1) (by linear_combination c3)
  simp [D01,D10,C01,C10] at w0 w1 w2 w3
  simp only [Matrix.det_fin_two, Matrix.det_fin_one, map_mul, map_sub, B01, C01, D01, E10, mul_zero, zero_mul, sub_zero, pow_two]
  grind
lemma isoMat {i} (f : F R i ⟶ F R i) (hu : IsUnit (Mat (i:=i) (j:=i) f).det) : IsIso f := by
  have hm := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have hh := (Module.End.isUnit_iff _).mp (LinearMap.isUnit_toMatrix'_iff.mp hm)
  exact (LinearEquiv.ofBijective f.hom hh).toModuleIso.isIso_hom
lemma cls (f : P s l ⟶ P s m) :
    (val s f ≠ 0 → IsIso f) ∧ val s f * s.r l = val s f * s.r m := by
  obtain ⟨h1,h2,h3,h4,h5,he⟩ := classifyMat s.r s.x s.b l m s.cx s.cb s.cbx (M s f 0) (M s f 5) (M s f 1) (M s f 2) (M s f 3) (M s f 4) (comm s f 0) (comm s f 1) (comm s f 2) (comm s f 3) (comm s f 4)
  refine ⟨fun hv => ?_,he⟩
  have HI (j : ℤ) : IsIso (f.f j) := by
    apply isoMat (i:=j); apply s.unit
    by_cases hi : 0 ≤ j ∧ j ≤ 5
    · obtain ⟨_,_⟩ := hi
      interval_cases j
      · change s.r (Matrix.det (n:=Fin 1) (M s f 0)) ≠ 0
        rw [Matrix.det_fin_one]; exact hv
      · exact h1 ▸ pow_ne_zero 2 hv
      · exact h2 ▸ pow_ne_zero 2 hv
      · exact h3 ▸ pow_ne_zero 2 hv
      · exact h4 ▸ pow_ne_zero 2 hv
      · exact h5 ▸ hv
    · have : IsEmpty (Fin (rk j)) := by simp only [rk, if_neg hi]; infer_instance
      rw [Matrix.det_isEmpty, map_one]; exact one_ne_zero
  exact HomologicalComplex.Hom.isIso_of_components f
lemma val_homot {f g : P s l ⟶ P s m} (h : Homotopy f g) : val s f = val s g := by
  have he := h.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl), prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at he
  have hd : (P s m).d (-1) 0 = 0 := by apply ModuleCat.hom_ext; ext z i; rfl
  rw [hd,comp_zero,add_zero] at he
  have hh := congrArg (Mat (i:=0) (j:=0) (R:=R)) he
  let H : Matrix (Fin 1) (Fin 2) R := Mat (i:=1) (j:=0) (h.hom 1 0)
  let G : Matrix (Fin 1) (Fin 1) R := M s g 0
  have hh' : M s f 0 = (H * !![0;s.x]) + G := by
    change _ = LinearMap.toMatrix' (((h.hom 1 0).hom.comp (diff s.x s.b l 0).mulVecLin) + (g.f 0).hom) at hh
    simp only [map_add, LinearMap.toMatrix'_comp, matof] at hh
    exact hh
  have hh'' := congrArg (fun B : Matrix (Fin 1) (Fin 1) R => s.r (B 0 0)) hh'
  simpa only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, map_add, map_mul, s.rx, add_zero] using hh''
lemma val_comp (f : P s l ⟶ P s m) (g : P s m ⟶ P s t) : val s (f ≫ g) = val s g * val s f := by
  let A : (Fin 1 → R) →ₗ[R] (Fin 1 → R) := (f.f 0).hom
  let B : (Fin 1 → R) →ₗ[R] (Fin 1 → R) := (g.f 0).hom
  change s.r (entry (LinearMap.toMatrix' (B.comp A))) = _
  rw [LinearMap.toMatrix'_comp]
  simp only [entry, Matrix.mul_apply, Fin.sum_univ_one, map_mul]; rfl
lemma val_id (l : R) : val s (𝟙 (P s l)) = 1 := by
  change s.r (entry (LinearMap.toMatrix' (LinearMap.id : (Fin 1 → R) →ₗ[R] _))) = 1
  simp [entry]
lemma val_zero (l m : R) : val s (0 : P s l ⟶ P s m) = 0 := by
  change s.r (entry (LinearMap.toMatrix' (0 : (Fin 1 → R) →ₗ[R] (Fin 1 → R)))) = 0
  simp [entry]
lemma val_sub (f g : P s l ⟶ P s m) : val s (f-g)=val s f-val s g := by
  simp only [val, entry, M, Mat, HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, map_sub]; apply map_sub
lemma bounds (l : R) : (P s l).IsStrictlyGE 0 ∧ (P s l).IsStrictlyLE 5 := by
  have H (i : ℤ) (h : ¬ (0 ≤ i ∧ i ≤ 5)) : IsZero (F R i) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change Subsingleton (Fin (rk i) → R)
    simp only [rk,if_neg h]; infer_instance
  constructor
  · rw [CochainComplex.isStrictlyGE_iff]; exact fun i hi => H i (by omega)
  · rw [CochainComplex.isStrictlyLE_iff]; exact fun i hi => H i (by omega)
instance (l : R) : (P s l).IsKProjective := by
  have := (bounds s l).2
  have (j : ℤ) : Projective ((P s l).X j) := ModuleCat.projective_of_free (Pi.basisFun R _)
  exact CochainComplex.isKProjective_of_projective _ 5
section
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
lemma liftQ (P L : CochainComplex C ℤ) [P.IsKProjective] (f : Q.obj P ⟶ Q.obj L) : ∃ g : P ⟶ L, Q.map g = f := by
  let e := quotientCompQhIso C
  obtain ⟨a, ha⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P _).surjective (e.hom.app P ≫ f ≫ e.inv.app L)
  obtain ⟨g,rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective a
  refine ⟨g, ?_⟩
  apply (cancel_epi (e.hom.app P)).mp
  rw [← quotientCompQhIso_hom_naturality, ha]
  simp [e]
lemma homotQ {P L : CochainComplex C ℤ} [P.IsKProjective] {f g : P ⟶ L} (h : Q.map f = Q.map g) : Nonempty (Homotopy f g) := by
  apply Nonempty.intro
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKProjective.Qh_map_bijective P _).injective
  apply (cancel_mono ((quotientCompQhIso C).hom.app L)).mp
  simp [h]
end
lemma inde {D : Type*} [Category* D] [Preadditive D] (X : D) (hn : ¬ IsZero X) (h : ∀ f : X ⟶ X, IsIso f ∨ IsIso (𝟙 X - f)) : OMA.S_mo_472235.IsIndecomposableObject X := by
  refine ⟨hn,?_⟩
  rintro Y Z b ⟨hb⟩ ⟨e⟩
  let f := e.hom ≫ b.fst ≫ b.inl ≫ e.inv
  let g := e.hom ≫ b.snd ≫ b.inr ≫ e.inv
  have hfg : f + g = 𝟙 X := by
    dsimp [f,g]; simp only [← Category.assoc, ← Preadditive.add_comp]; simp only [Category.assoc, ← Preadditive.comp_add, IsBilimit.binary_total hb, Category.id_comp, e.hom_inv_id]
  rcases h f with h|h
  · right
    rw [IsZero.iff_id_eq_zero]
    have hz : (b.inr ≫ e.inv) ≫ f = 0 := by simp [f]
    have : b.inr ≫ e.inv = 0 := (cancel_mono f).mp (by simp [hz])
    simpa using congrArg (· ≫ e.hom ≫ b.snd) this
  · have hg : g = 𝟙 X - f := by rw [← hfg]; abel
    rw [← hg] at h
    left
    rw [IsZero.iff_id_eq_zero]
    have hz : (b.inl ≫ e.inv) ≫ g = 0 := by simp [g]
    have : b.inl ≫ e.inv = 0 := (cancel_mono g).mp (by simp [hz])
    simpa using congrArg (· ≫ e.hom ≫ b.fst) this
lemma catpart [HasDerivedCategory (ModuleCat.{u} R)] :
    (∀ l, OMA.S_mo_472235.IsIndecomposableObject (Q.obj (P s l))) ∧ ∀ l m, s.r l ≠ s.r m → ¬ Nonempty (Q.obj (P s l) ≅ Q.obj (P s m)) := by
  have eqval {l m} {f g : P s l ⟶ P s m} (he : Q.map f = Q.map g) := val_homot s (homotQ he).some
  constructor
  · intro l
    apply inde
    · intro h
      have he := eqval (f:=𝟙 (P s l)) (g:=0) (by simp [h.eq_of_src (𝟙 _) 0])
      rw [val_id,val_zero] at he
      exact one_ne_zero he
    · intro f
      obtain ⟨g,rfl⟩ := liftQ (P s l) (P s l) f
      by_cases hv : val s g = 0
      · right
        have hg := (cls s (𝟙 _ - g)).1 (by rw [val_sub,val_id,hv,sub_zero]; exact one_ne_zero)
        simpa using (inferInstance : IsIso (Q.map (𝟙 _ - g)))
      · left
        have := (cls s g).1 hv
        infer_instance
  · rintro l m hl ⟨e⟩
    obtain ⟨f,hf⟩ := liftQ _ _ e.hom
    obtain ⟨g,hg⟩ := liftQ _ _ e.inv
    have he := eqval (f:=f ≫ g) (g:=𝟙 _) (by simp [hf,hg])
    rw [val_comp,val_id] at he
    have hv : val s f ≠ 0 := by intro h; simp [h] at he
    exact hl (mul_left_cancel₀ hv (cls s f).2)

open Polynomial
variable (k) (n : ℕ)
abbrev poly := (X : Polynomial k) ^ (n+3)
abbrev A := AdjoinRoot (poly k n)
abbrev xx := AdjoinRoot.root (poly k n)
abbrev bb := xx k n ^ (n+2)
def rho : A k n →+* k := AdjoinRoot.lift (RingHom.id _) 0 (by simp [poly])
lemma unitR (a : A k n) (ha : rho k n a ≠ 0) : IsUnit a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  have hnd : ¬ (X : Polynomial k) ∣ p := by rintro ⟨q,rfl⟩; simp [rho] at ha
  have hcop := ((irreducible_X (R:=k)).dvd_iff_not_isCoprime.not.mp hnd)
  have hpow : IsCoprime (poly k n) p := (not_not.mp hcop).pow_left
  obtain ⟨s,t,h⟩ := hpow
  apply isUnit_iff_dvd_one.mpr
  refine ⟨AdjoinRoot.mk _ t, ?_⟩
  simpa [mul_comm] using (congrArg (AdjoinRoot.mk (poly k n)) h).symm
lemma xb0 : xx k n * bb k n = 0 := by
  rw [← pow_succ']; change AdjoinRoot.root (poly k n) ^ (n+3) = 0
  rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self
lemma b0 : bb k n ≠ 0 := by
  unfold bb xx
  rw [← AdjoinRoot.mk_X, ← map_pow]
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt ((monic_X (R:=k)).pow _) (pow_ne_zero _ X_ne_zero)
  simp
lemma bb0 : bb k n * bb k n = 0 := by
  calc _ = (xx k n * bb k n) * xx k n ^ (n+1) := by unfold bb; ring
       _ = 0 := by rw [xb0,zero_mul]
lemma canc {w a c : A k n} (hw : w ≠ 0) (h : w*a=w*c) : rho k n a=rho k n c := by
  by_contra he
  have hu := unitR k n (a-c) (by simpa [sub_ne_zero] using he)
  apply hw
  exact hu.mul_left_cancel (b:=w) (c:=0) (by linear_combination h)
lemma xn0 : xx k n ≠ 0 := by
  intro h
  apply b0 k n
  simp [bb,h]
lemma mixed {a c : A k n} (h : xx k n*a=bb k n*c) : rho k n a = 0 := by
  have he := canc k n (xn0 k n) (a:=a) (c:=xx k n^(n+1)*c) (by rw [h]; unfold bb; ring)
  simpa [rho,xx] using he
def model : Model k (A k n) where
  x := xx k n
  b := bb k n
  r := rho k n
  rx := by simp [rho,xx]
  unit := unitR k n
  cx := canc k n (xn0 k n)
  cb := canc k n (b0 k n)
  cbx := mixed k n
  sq l := dsq _ _ l (xb0 k n) (bb0 k n)
abbrev res := ModuleCat.restrictScalars.{u} (AdjoinRoot.of (poly k n))
lemma subquot {T : Type u} [CommRing T] (res : ModuleCat.{u} T ⥤ ModuleCat.{u} k) [res.PreservesMonomorphisms] [res.PreservesEpimorphisms] (P : CochainComplex (ModuleCat.{u} T) ℤ) (j : ℤ) [Module.Finite k (res.obj (P.X j))] : Module.Finite k (res.obj (P.homology j)) ∧ Module.finrank k (res.obj (P.homology j)) ≤ Module.finrank k (res.obj (P.X j)) := by
  let a := res.map (P.iCycles j)
  let b := res.map (P.homologyπ j)
  have hi := (ModuleCat.mono_iff_injective a).1 inferInstance
  have hs := (ModuleCat.epi_iff_surjective b).1 inferInstance
  have := FiniteDimensional.of_injective a.hom hi
  exact ⟨Module.Finite.of_surjective b.hom hs, (LinearMap.finrank_le_finrank_of_surjective (f:=b.hom) hs).trans (LinearMap.finrank_le_finrank_of_injective (f:=a.hom) hi)⟩
lemma bound (p : CochainComplex (ModuleCat.{u} (A k n)) ℤ) (hp : p.X = F (A k n)) (j : ℤ) : Module.Finite k ((res k n).obj (p.homology j)) ∧ Module.finrank k ((res k n).obj (p.homology j)) ≤ rk j * Module.finrank k (A k n) := by
  have := (monic_X.pow (n+3) : (poly k n).Monic).finite_adjoinRoot
  let e : ((res k n).obj (F (A k n) j)) ≃ₗ[k] (Fin (rk j) → A k n) :=
    { AddEquiv.refl _ with map_smul' := fun a v => by ext i; exact (Algebra.smul_def a (v i)).symm }
  have : Module.Finite k ((res k n).obj (p.X j)) := by
    rw [hp]; exact FiniteDimensional.of_injective e.toLinearMap e.injective
  have h := subquot k (res k n) p j
  rw [hp, e.finrank_eq] at h
  simpa [Module.finrank_pi_fintype, Nat.mul_comm] using h
lemma fixed (v : ℕ → ℤ → ℕ) (N : ℕ) (hv : ∀ i j, v i j ≤ N) (hz : ∀ i j, j ∉ Finset.Icc (0:ℤ) 5 → v i j = 0) : ∃ (d : ℤ →₀ ℕ) (s : ℕ ↪ ℕ), ∀ i j, v (s i) j = d j := by
  classical
  let f (i : ℕ) (j : ↥(Finset.Icc (0:ℤ) 5)) : Fin (N+1) := ⟨v i j, Nat.lt_succ_of_le (hv ..)⟩
  obtain ⟨w,hw⟩ := Finite.exists_infinite_fiber f
  let g := Infinite.natEmbedding (f ⁻¹' {w})
  let s := g.trans (Function.Embedding.subtype _)
  refine ⟨Finsupp.onFinset (Finset.Icc 0 5) (v (s 0)) (fun j h => by contrapose! h; exact hz _ _ h), s, ?_⟩
  intro i j
  change v (s i) j = v (s 0) j
  by_cases hj : j ∈ Finset.Icc (0:ℤ) 5
  · have h (a : ℕ) : f (s a) = w := (g a).property
    exact congrArg (fun z => ((z ⟨j,hj⟩ : Fin (N+1)) : ℕ)) ((h i).trans (h 0).symm)
  · rw [hz _ _ hj,hz _ _ hj]
lemma finish [IsAlgClosed k] : OMA.S_mo_472235.HasFixedCohomologyFamily k (n+3) := by
  classical
  letI := HasDerivedCategory.standard (ModuleCat.{u} (A k n))
  let a := Infinite.natEmbedding k
  let par (i : ℕ) := AdjoinRoot.of (poly k n) (a i)
  let T (i : ℕ) := P (model k n) (par i)
  let v (i : ℕ) (j : ℤ) := Module.finrank k ((res k n).obj ((T i).homology j))
  have hco (i : ℕ) (j : ℤ) := bound k n (T i) rfl j
  have hr (j : ℤ) : rk j ≤ 2 := by unfold rk; split <;> first | decide | split <;> decide
  obtain ⟨d,s,hs⟩ := fixed v (2 * Module.finrank k (A k n)) (fun i j => (hco i j).2.trans (Nat.mul_le_mul_right _ (hr j))) (fun i j hj => by simpa [v,rk,Finset.mem_Icc.not.mp hj] using (hco i j).2)
  refine ⟨d,fun i => T (s i),fun i => ⟨0,5,bounds _ _⟩,?_,fun i j => ⟨(hco ..).1,hs i j⟩,fun i => (catpart (model k n)).1 _, ?_⟩
  · intro i j
    change Module.Free (A k n) (Fin (rk j) → A k n) ∧ Module.Finite (A k n) (Fin (rk j) → A k n)
    exact ⟨inferInstance,inferInstance⟩
  · intro i j hij
    apply (catpart (model k n)).2
    simpa [par,model,rho] using a.injective.ne (s.injective.ne hij)
end
end Family472235

theorem OMA.solution : type_of% @OMA.S_mo_472235.main := by
  intro k _ _ n hn
  obtain ⟨m,hm⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  subst n
  exact Family472235.finish k m