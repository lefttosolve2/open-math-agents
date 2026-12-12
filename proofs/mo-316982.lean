import OMAStatements.S_mo_316982

noncomputable section
namespace OMA.S_mo_316982
open scoped Padic
open Module Polynomial

private def F : Module.End K W where
  toFun x := ![-3*x 3, 3*x 2, x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private lemma act (x : W) : F x = ![-3*x 3, 3*x 2, x 0, x 1] := rfl

private lemma anis (a b : K) (hn : a ≠ 0 ∨ b ≠ 0) : a*a+b*b ≠ 0 := by
  intro h
  have hb : b ≠ 0 := by
    intro e
    rw [e, mul_zero, add_zero, mul_self_eq_zero] at h
    exact hn.elim (· h) (· e)
  have eq : (a/b)*(a/b) = -1 := by field_simp; linear_combination h
  have bd : ‖a/b‖ ≤ 1 := by
    have t := congrArg norm eq
    rw [norm_mul, norm_neg, norm_one] at t
    nlinarith
  let u : ℤ_[3] := ⟨a/b, bd⟩
  have eu : u*u = -1 := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_neg, PadicInt.coe_one]
    exact eq
  have m := congrArg PadicInt.toZMod eu
  rw [map_mul, map_neg, map_one] at m
  exact (by decide : ∀ z : ZMod 3, z*z ≠ -1) _ m

private lemma obstruction (a b : K) : b*b-a*a ≠ 0 ∨ 3-2*a*b ≠ 0 := by
  by_contra! h
  have e : (2:K)*a*b = 3 := (sub_eq_zero.mp h.2).symm
  have ha : a ≠ 0 := by intro t; simp [t] at e
  have hb : b ≠ 0 := by intro t; simp [t] at e
  have v := congrArg Padic.valuation e
  have w := congrArg Padic.valuation (sub_eq_zero.mp h.1)
  have v2 : Padic.valuation (2 : K) = 0 := by
    change Padic.valuation ((2 : ℕ) : K) = 0
    rw [Padic.valuation_natCast]
    rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]; rfl
  have v3 : Padic.valuation (3 : K) = 1 := by simp
  rw [Padic.valuation_mul (mul_ne_zero (by norm_num) ha) hb,
    Padic.valuation_mul (by norm_num) ha, v2, v3] at v
  rw [Padic.valuation_mul hb hb, Padic.valuation_mul ha ha] at w
  omega

private lemma rot (S : Submodule K W) (hs : ∀ x ∈ S, F x ∈ S)
    (a b c d : K) (h : ![a,b,c,d] ∈ S) : ![-b,a,-d,c] ∈ S := by
  have t := S.smul_mem (3:K)⁻¹ (hs _ (hs _ h))
  convert t using 1
  ext i
  fin_cases i <;> simp [act]

private lemma full (S : Submodule K W) (hs : ∀ x ∈ S, F x ∈ S)
    (a b : K) (hn : a ≠ 0 ∨ b ≠ 0) (h : ![a,b,0,0] ∈ S) : S = ⊤ := by
  have e : ![1,0,0,0] ∈ S := by
    have t := S.smul_mem (a*a+b*b)⁻¹
      (S.sub_mem (S.smul_mem a h) (S.smul_mem b (rot S hs _ _ _ _ h)))
    convert t using 1
    ext i
    have hh := anis a b hn
    fin_cases i <;> simp <;> first | ring1 | (simp only [inv_mul_cancel₀ hh]) | simp [mul_comm]
  have g : ![0,1,0,0] ∈ S := by simpa using rot S hs _ _ _ _ e
  apply top_unique
  intro x _
  convert S.add_mem (S.add_mem (S.smul_mem (x 0) e) (S.smul_mem (x 1) g))
    (S.add_mem (S.smul_mem (x 2) (hs _ e)) (S.smul_mem (x 3) (hs _ g))) using 1
  ext i
  fin_cases i <;> simp [act]

private lemma simpleF (S : Submodule K W) (hs : ∀ x ∈ S, F x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hv : ![x 0,x 1,x 2,x 3] ∈ S := by
    convert hx using 1
    ext i; fin_cases i <;> rfl
  by_cases z : x 2 ≠ 0 ∨ x 3 ≠ 0
  · let y := (x 2*x 2+x 3*x 3)⁻¹ • (x 2 • x - x 3 • ![-x 1,x 0,-x 3,x 2])
    have hy : y ∈ S := S.smul_mem _ (S.sub_mem (S.smul_mem _ hx)
      (S.smul_mem _ (rot S hs _ _ _ _ hv)))
    have hg : ![y 0,y 1,1,0] ∈ S := by
      convert hy using 1
      ext i
      have hh := anis _ _ z
      fin_cases i
      · rfl
      · rfl
      · change 1 = (x 2*x 2+x 3*x 3)⁻¹ * (x 2*x 2-x 3*(-x 3))
        rw [mul_neg,sub_neg_eq_add,inv_mul_cancel₀ hh]
      · change 0 = (x 2*x 2+x 3*x 3)⁻¹ * (x 2*x 3-x 3*x 2)
        rw [mul_comm (x 3) (x 2), sub_self,mul_zero]
    apply full S hs _ _ (obstruction (y 0) (y 1))
    convert S.sub_mem (hs _ hg) (S.add_mem (S.smul_mem (y 0) hg)
      (S.smul_mem (y 1) (rot S hs _ _ _ _ hg))) using 1
    ext i
    fin_cases i <;> simp [act] <;> ring
  · push Not at z
    rw [z.1,z.2] at hv
    apply full S hs _ _ _ hv
    by_contra! w
    apply hne
    ext i; fin_cases i <;> simp [w,z]

private def A : (Fin 2 → K) →ₗ[K] W where
  toFun x := ![x 0,x 1,0,0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private def B : (Fin 2 → K) →ₗ[K] W where
  toFun x := ![x 0,0,x 1,0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private lemma mat : LinearMap.toMatrix' F =
    !![0,0,0,-3; 0,0,3,0; 1,0,0,0; 0,1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply,act]

private lemma sparse {R : Type} [CommRing R] (a b c d : R) :
    (!![a,0,0,b; 0,a,c,0; d,0,a,0; 0,d,0,a]).det = a^4-b*c*d^2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  change (-1)^0 * a * (a*a*a-a*0*0-c*0*a+c*0*d+0*0*0-0*a*d) +
    (-1)^1 * 0 * (0*a*a-0*0*0-c*d*a+c*0*0+0*d*0-0*a*0) +
    (-1)^2 * 0 * (0*0*a-0*0*d-a*d*a+a*0*0+0*d*d-0*0*0) +
    (-1)^3 * b * (0*0*0-0*a*d-a*d*0+a*a*0+c*d*d-c*0*0) = _
  ring

private lemma determinant : LinearMap.det F = 9 := by
  rw [← LinearMap.det_toMatrix',mat,sparse]
  norm_num

private lemma polynomialF : F.charpoly = X^4 + 9 := by
  rw [← LinearMap.charpoly_toMatrix F (Pi.basisFun K (Fin 4))]
  change (LinearMap.toMatrix' F).charpoly = _
  have cm : (LinearMap.toMatrix' F).charmatrix =
      !![X,0,0,3; 0,X,-3,0; -1,0,X,0; 0,-1,0,X] := by
    rw [mat]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.charmatrix_apply,Matrix.diagonal_apply,show C (3:K) = (3:K[X]) by exact map_ofNat C 3]
  rw [Matrix.charpoly,cm,sparse]
  ring

private lemma weakF (V : Submodule K W) (hV : finrank K V = 2) : Weak F V := by
  have v3 : Padic.valuation (3 : K) = 1 := by simp
  have eq : Padic.valuation (LinearMap.det F) = (finrank K V : ℤ) := by
    rw [determinant, show (9:K) = 3*3 by norm_num, Padic.valuation_mul (by norm_num)
      (by norm_num), v3, hV]
    norm_num
  refine ⟨eq, ?_⟩
  intro S hs
  rcases simpleF S hs with rfl | rfl
  · simp [LinearMap.det_eq_one_of_subsingleton,Padic.valuation_one]
  · have hd : LinearMap.det (F.restrict hs) = LinearMap.det F := by
      rw [← LinearMap.det_conj (F.restrict hs) (Submodule.topEquiv : (⊤ : Submodule K W) ≃ₗ[K] W)]
      rfl
    rw [hd,eq,top_inf_eq]

private lemma distinct : ¬ ∃ e : W ≃ₗ[K] W, (∀ x, e (F x) = F (e x)) ∧
    (∀ x, x ∈ A.range ↔ e x ∈ B.range) := by
  rintro ⟨e,he,h⟩
  obtain ⟨x,hx⟩ := e.surjective (B ![1,0])
  have ha : x ∈ A.range := (h x).mpr (hx.symm ▸ (show B ![1,0] ∈ B.range from ⟨_,rfl⟩))
  obtain ⟨u,rfl⟩ := ha
  have hf : F (F (A u)) ∈ A.range := ⟨![-3*u 1,3*u 0], by
    ext i; fin_cases i <;> simp [act,A]⟩
  have ht := (h _).mp hf
  rw [he,he,hx] at ht
  obtain ⟨w,hw⟩ := ht
  have bad := congrFun hw 1
  change (0:K) = 3*1 at bad
  norm_num at bad

end OMA.S_mo_316982
open OMA.S_mo_316982 Polynomial Module

theorem OMA.solution : type_of% @OMA.S_mo_316982.main := by
  have da : finrank K A.range = 2 := by
    have hi : Function.Injective A := by
      intro x y h
      ext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
    rw [LinearMap.finrank_range_of_inj hi]; simp
  have db : finrank K B.range = 2 := by
    have hi : Function.Injective B := by
      intro x y h
      ext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 2
    rw [LinearMap.finrank_range_of_inj hi]; simp
  refine ⟨F,A.range,B.range,X^4+9,?_,?_,?_,da,db,weakF _ da,weakF _ db,simpleF,distinct⟩
  · refine ⟨?_,?_⟩
    · intro x y h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [act] at h0 h1
      ext i; fin_cases i
      · exact congrFun h 2
      · exact congrFun h 3
      · exact h1
      · exact h0
    · intro x
      refine ⟨![x 2,x 3,x 1/3,-x 0/3],?_⟩
      ext i; fin_cases i <;> simp [act] <;> ring
  · simp [polynomialF]
  · intro z hz
    norm_num [Polynomial.IsRoot] at hz
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left hz)
    rw [norm_pow,norm_neg] at hn
    norm_num at hn
    nlinarith [sq_nonneg ‖z‖]
