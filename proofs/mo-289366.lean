import OMAStatements.S_mo_289366

namespace OMA.X_mo_289366

open OMA.S_mo_289366
open scoped TensorProduct

variable {G : Type*} [Group G]

private lemma q5 : delta (1 : G) = 0 := Subtype.ext (sub_self _)

private lemma qc (k g : G) : translate k (delta g) = delta (k*g) - delta k := by
  apply Subtype.ext
  simp only [OMA.S_mo_289366.translate,LinearMap.codRestrict_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    Submodule.coe_sub,delta,map_sub,leftShift,Finsupp.linearCombination_single,one_smul,mul_one,
    sub_sub_sub_cancel_right]

private noncomputable def term (g : G) : Index G →₀ ℤ := by
  classical
  exact if h : g ≠ 1 then Finsupp.single ⟨g,h⟩ 1 else 0

private noncomputable def q2 : (G →₀ ℤ) →ₗ[ℤ] (Index G →₀ ℤ) :=
  Finsupp.linearCombination ℤ term

private noncomputable def build : (Index G →₀ ℤ) →ₗ[ℤ] I G :=
  Finsupp.linearCombination ℤ (fun i => delta i.val)

private lemma q8 (g : G) : q2 (delta g).val = term g := by
  change q2 (Finsupp.single g 1 - Finsupp.single 1 1) = term g
  simp [q2,term]

private lemma q9 (x : G →₀ ℤ) :
    (build (q2 x)).val = x - (aug G x) • Finsupp.single 1 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add,Submodule.coe_add,add_smul,hf,hg]
    abel
  | single i c =>
    by_cases hi : i = 1
    · subst i
      simp [build,q2,term,aug]
    · simp [build,q2,term,hi,aug,delta,smul_sub]

private noncomputable def q1 (G : Type*) [Group G] : Module.Basis (Index G) ℤ (I G) := by
  let r := q2.comp (I G).subtype
  have h1 : r.comp build = LinearMap.id := by
    apply (Finsupp.basisSingleOne (R := ℤ)).ext
    intro i
    change q2 (build (Finsupp.single i 1)).val = _
    simp [build,q8,term,i.property]
  have h2 : build.comp r = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (build (q2 x.val)).val = x.val
    rw [q9,show aug G x.val = 0 from x.property,zero_smul,sub_zero]
  exact ⟨LinearEquiv.ofLinearMap r build h1 h2⟩

private lemma q4 (i : Index G) : q1 G i = delta i.val := by
  change build (Finsupp.single i 1) = _
  simp [build]

private noncomputable def q0 : Pairs G →ₗ[ℤ] (I G ⊗[ℤ] I G) :=
  Finsupp.linearCombination ℤ fun i : Index G × Index G =>
    delta i.1.val ⊗ₜ[ℤ] (delta (i.1.val*i.2.val) - delta i.1.val)

private lemma q3 (g h : G) :
    q0 (symbol g h) = delta g ⊗ₜ[ℤ] (delta (g*h) - delta g) := by
  classical
  by_cases hg : g = 1
  · simp [hg,symbol,q5]
  · by_cases hh : h = 1
    · simp [hh,symbol]
    · simp [q0,symbol,hg,hh]

private noncomputable def q6 : (I G ⊗[ℤ] I G) →ₗ[ℤ] Pairs G :=
  ((q1 G).tensorProduct (q1 G)).constr ℤ fun i : Index G × Index G =>
    symbol i.1.val (i.1.val⁻¹*i.2.val) - symbol i.1.val i.1.val⁻¹

private lemma q7 (g h : G) : q6 (delta g ⊗ₜ[ℤ] delta h) =
    symbol g (g⁻¹*h) - symbol g g⁻¹ := by
  classical
  by_cases hg : g = 1
  · simp [hg,symbol,q5]
  · by_cases hh : h = 1
    · simp [hh,q5]
    · let i : Index G × Index G := (⟨g,hg⟩,⟨h,hh⟩)
      have hi : ((q1 G).tensorProduct (q1 G)) i = delta g ⊗ₜ[ℤ] delta h := by
        simp [i,q4]
      rw [← hi]
      exact ((q1 G).tensorProduct (q1 G)).constr_basis ℤ
        (fun j : Index G × Index G => symbol j.1.val (j.1.val⁻¹*j.2.val) - symbol j.1.val j.1.val⁻¹) i

private lemma qa : (q0 (G := G)).comp q6 = LinearMap.id := by
  apply ((q1 G).tensorProduct (q1 G)).ext
  rintro ⟨i,j⟩
  change q0 (q6 _) = _
  simp [Module.Basis.tensorProduct_apply,q4,q7,q3,
    TensorProduct.tmul_sub,TensorProduct.tmul_neg,q5]
  rfl

private lemma qb : (q6 (G := G)).comp q0 = LinearMap.id := by
  apply (Finsupp.basisSingleOne (R := ℤ)).ext
  rintro ⟨i,j⟩
  change q6 (q0 (Finsupp.single (i,j) 1)) = Finsupp.single _ 1
  simp [q0,TensorProduct.tmul_sub,q7,symbol,i.property,j.property]

private lemma qd (k : G) : q0.comp (act k) =
    (TensorProduct.map (translate k) (translate k)).comp q0 := by
  apply (Finsupp.basisSingleOne (R := ℤ)).ext
  rintro ⟨i,j⟩
  change q0 (act k (Finsupp.single (i,j) 1)) = TensorProduct.map _ _ (q0 _)
  simp only [act,Finsupp.linearCombination_single,one_smul,
    map_add,map_sub,q3]
  change _ = TensorProduct.map (translate k) (translate k)
    (q0 (Finsupp.single (i,j) 1))
  simp only [q0,Finsupp.linearCombination_single,one_smul,TensorProduct.map_tmul,
    map_sub,qc,TensorProduct.sub_tmul,TensorProduct.tmul_sub,mul_assoc]
  abel

end OMA.X_mo_289366

open OMA.S_mo_289366 OMA.X_mo_289366 in
theorem OMA.solution : type_of% @OMA.S_mo_289366.main := by
  intro G _ _
  exact ⟨LinearEquiv.ofLinearMap q0 q6 qa qb,
    q3, fun k x => LinearMap.congr_fun (qd k) x⟩

