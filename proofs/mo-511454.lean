import OMAStatements.S_mo_511454

namespace MO511454Disproof

open Bialgebra Algebra.TensorProduct

abbrev G := ZMod 2 × ZMod 2

/-- Wrapper around the group algebra `ℂ[ZMod 2 × ZMod 2]` so we can equip it with the coordinate-swap star. -/
def H : Type := AddMonoidAlgebra ℂ G

noncomputable instance : CommRing H :=
  inferInstanceAs (CommRing (AddMonoidAlgebra ℂ G))

noncomputable instance : Algebra ℂ H :=
  inferInstanceAs (Algebra ℂ (AddMonoidAlgebra ℂ G))

noncomputable instance : HopfAlgebra ℂ H :=
  inferInstanceAs (HopfAlgebra ℂ (AddMonoidAlgebra ℂ G))

def swapG : G ≃+ G := AddEquiv.prodComm

noncomputable def mkSingle (g : G) (c : ℂ) : H :=
  AddMonoidAlgebra.single g c

noncomputable def coeffH (x : H) (g : G) : ℂ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ (x : AddMonoidAlgebra ℂ G)) g

lemma coeffH_mkSingle (g h : G) (c : ℂ) :
    coeffH (mkSingle g c) h = if g = h then c else 0 := by
  unfold coeffH mkSingle
  simp [Finsupp.single_apply]

lemma coeffH_add (x y : H) (g : G) : coeffH (x + y) g = coeffH x g + coeffH y g := by
  let x' : AddMonoidAlgebra ℂ G := x
  let y' : AddMonoidAlgebra ℂ G := y
  have h : (AddMonoidAlgebra.coeffLinearEquiv ℂ (x' + y')) g =
      (AddMonoidAlgebra.coeffLinearEquiv ℂ x') g + (AddMonoidAlgebra.coeffLinearEquiv ℂ y') g := by
    rw [map_add, Finsupp.add_apply]
  exact h

lemma coeffH_smul (c : ℂ) (x : H) (g : G) : coeffH (c • x) g = c * coeffH x g := by
  let x' : AddMonoidAlgebra ℂ G := x
  have h : (AddMonoidAlgebra.coeffLinearEquiv ℂ (c • x')) g =
      c * (AddMonoidAlgebra.coeffLinearEquiv ℂ x') g := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact h

lemma coeffH_sum {ι : Type*} (s : Finset ι) (f : ι → H) (g : G) :
    coeffH (∑ i ∈ s, f i) g = ∑ i ∈ s, coeffH (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (AddMonoidAlgebra.coeffLinearEquiv ℂ (0 : AddMonoidAlgebra ℂ G)) g = 0
    rw [map_zero, Finsupp.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeffH_add, ih, Finset.sum_insert ha]

lemma extH {x y : H} (h : ∀ g : G, coeffH x g = coeffH y g) : x = y := by
  apply AddMonoidAlgebra.coeff_injective (R := ℂ) (M := G)
  ext g
  exact h g

lemma sum_mkSingle (x : H) : ∑ g : G, mkSingle g (coeffH x g) = x := by
  apply extH
  intro h
  rw [coeffH_sum]
  simp [coeffH_mkSingle]

lemma mkSingle_mul_mkSingle (g h : G) (c d : ℂ) :
    mkSingle g c * mkSingle h d = mkSingle (g + h) (c * d) :=
  AddMonoidAlgebra.single_mul_single g h c d

lemma smul_mkSingle (c d : ℂ) (g : G) : c • mkSingle g d = mkSingle g (c * d) :=
  AddMonoidAlgebra.smul_single c g d

noncomputable def starH (x : H) : H :=
  ∑ g : G, mkSingle (swapG g) (star (coeffH x g))

lemma starH_mkSingle (g : G) (c : ℂ) : starH (mkSingle g c) = mkSingle (swapG g) (star c) := by
  unfold starH
  rw [Finset.sum_eq_single g]
  · simp [coeffH_mkSingle]
  · intro h _ hne
    have hcoeff : coeffH (mkSingle g c) h = 0 := by simp [coeffH_mkSingle, hne.symm]
    rw [hcoeff, star_zero]
    exact AddMonoidAlgebra.single_zero (swapG h)
  · intro hmem
    exact absurd (Finset.mem_univ g) hmem

lemma starH_add (x y : H) : starH (x + y) = starH x + starH y := by
  unfold starH
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coeffH_add, star_add]
  exact AddMonoidAlgebra.single_add (swapG g) (star (coeffH x g)) (star (coeffH y g))

lemma starH_smul (c : ℂ) (x : H) : starH (c • x) = star c • starH x := by
  unfold starH
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coeffH_smul, star_mul', smul_mkSingle]

lemma starH_sum {ι : Type*} (s : Finset ι) (f : ι → H) :
    starH (∑ i ∈ s, f i) = ∑ i ∈ s, starH (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold starH
    refine Finset.sum_eq_zero fun g _ => ?_
    have h0 : coeffH (0 : H) g = 0 := by
      change (AddMonoidAlgebra.coeffLinearEquiv ℂ (0 : AddMonoidAlgebra ℂ G)) g = 0
      rw [map_zero, Finsupp.zero_apply]
    rw [h0, star_zero]
    exact AddMonoidAlgebra.single_zero (swapG g)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, starH_add, ih, Finset.sum_insert ha]

lemma starH_involutive (x : H) : starH (starH x) = x := by
  conv_lhs => rw [← sum_mkSingle x]
  rw [starH_sum, starH_sum]
  conv_rhs => rw [← sum_mkSingle x]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [starH_mkSingle, starH_mkSingle, star_star]
  have hswap : swapG (swapG g) = g := by
    cases g
    rfl
  rw [hswap]

lemma starH_mul (x y : H) : starH (x * y) = starH y * starH x := by
  conv_lhs => rw [← sum_mkSingle x, ← sum_mkSingle y]
  rw [Finset.sum_mul_sum, starH_sum]
  conv_rhs => rw [← sum_mkSingle x, ← sum_mkSingle y]
  rw [starH_sum, starH_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [starH_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mkSingle_mul_mkSingle, starH_mkSingle, starH_mkSingle, starH_mkSingle,
    mkSingle_mul_mkSingle, map_add, add_comm (swapG g), star_mul]

noncomputable instance : StarRing H where
  star := starH
  star_involutive := starH_involutive
  star_mul := starH_mul
  star_add := starH_add

noncomputable instance : StarModule ℂ H where
  star_smul := starH_smul

lemma finite_H : Module.Finite ℂ H := by
  let e1 : H ≃ₗ[ℂ] (G →₀ ℂ) := AddMonoidAlgebra.coeffLinearEquiv ℂ
  let e2 : (G →₀ ℂ) ≃ₗ[ℂ] (G → ℂ) := Finsupp.linearEquivFunOnFinite ℂ ℂ G
  exact Module.Finite.equiv (e1.trans e2).symm

lemma comul_mkSingle (g : G) (c : ℂ) :
    comulAlgHom ℂ H (mkSingle g c) = c • (mkSingle g 1 ⊗ₜ[ℂ] mkSingle g 1) := by
  have hsmul : mkSingle g c = c • mkSingle g 1 := by
    rw [smul_mkSingle, mul_one]
  rw [hsmul, map_smul]
  congr 1
  exact (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) g).comul_eq_tmul_self

lemma isKacAlgebra_H : OMA.S_mo_511454.IsKacAlgebra H := by
  refine ⟨finite_H, fun x => ?_⟩
  conv_lhs => rw [← sum_mkSingle x]
  conv_rhs => rw [← sum_mkSingle x]
  change comulAlgHom ℂ H (starH _) = star (comulAlgHom ℂ H _)
  rw [starH_sum, map_sum, map_sum, star_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [starH_mkSingle, comul_mkSingle, comul_mkSingle, star_smul, TensorProduct.star_tmul]
  have hs : star (mkSingle g 1) = mkSingle (swapG g) 1 := by
    change starH (mkSingle g 1) = mkSingle (swapG g) 1
    rw [starH_mkSingle, star_one]
  rw [hs]

noncomputable def inlHom : AddMonoidAlgebra ℂ (ZMod 2) →ₐ[ℂ] H :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl (ZMod 2) (ZMod 2))

noncomputable def K : Subalgebra ℂ H := inlHom.range

lemma mkSingle_inl_mem_K (u : ZMod 2) (c : ℂ) : mkSingle (u, 0) c ∈ K := by
  refine ⟨AddMonoidAlgebra.single u c, ?_⟩
  change AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl (ZMod 2) (ZMod 2))
    (AddMonoidAlgebra.single u c) = AddMonoidAlgebra.single (u, 0) c
  simp

lemma isLeftCoideal_K : OMA.S_mo_511454.IsLeftCoidealSubalgebra K := by
  rintro k ⟨a, rfl⟩
  have ha : ∑ u : ZMod 2, AddMonoidAlgebra.single u (a.coeff u) = a := by
    apply AddMonoidAlgebra.coeff_injective
    ext v
    simp [AddMonoidAlgebra.coeff_single, eq_comm]
  rw [← ha, map_sum, map_sum]
  refine ⟨∑ u : ZMod 2,
      (mkSingle (u, 0) (a.coeff u)) ⊗ₜ[ℂ] ⟨mkSingle (u, 0) 1, mkSingle_inl_mem_K u 1⟩, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hinl : inlHom.toRingHom (AddMonoidAlgebra.single u (a.coeff u)) = mkSingle (u, 0) (a.coeff u) := by
    change AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl (ZMod 2) (ZMod 2))
      (AddMonoidAlgebra.single u (a.coeff u)) = AddMonoidAlgebra.single (u, 0) (a.coeff u)
    simp
  rw [hinl, comul_mkSingle, Algebra.TensorProduct.map_tmul]
  simp only [AlgHom.id_apply, Subalgebra.coe_val]
  have hsm : mkSingle (u, 0) (a.coeff u) = a.coeff u • mkSingle (u, 0) 1 := by
    rw [smul_mkSingle, mul_one]
  rw [hsm, TensorProduct.smul_tmul']

lemma star_not_mem_K : star (mkSingle (1, 0) 1) ∉ K := by
  have hs : star (mkSingle (1, 0) 1) = mkSingle (0, 1) 1 := by
    change starH (mkSingle (1, 0) 1) = mkSingle (0, 1) 1
    rw [starH_mkSingle, star_one]
    rfl
  rw [hs]
  rintro ⟨a, ha⟩
  have hcoeff : coeffH (inlHom a) (0, 1) = coeffH (mkSingle (0, 1) 1) (0, 1) :=
    congrArg (fun z => coeffH z (0, 1)) ha
  have hrhs : coeffH (mkSingle (0, 1) 1) (0, 1) = 1 := by
    simp [coeffH_mkSingle]
  have hlhs : coeffH (inlHom a) (0, 1) = 0 := by
    have ha_sum : ∑ u : ZMod 2, AddMonoidAlgebra.single u (a.coeff u) = a := by
      apply AddMonoidAlgebra.coeff_injective
      ext v
      simp [AddMonoidAlgebra.coeff_single, eq_comm]
    rw [← ha_sum, map_sum, coeffH_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hinl : inlHom (AddMonoidAlgebra.single u (a.coeff u)) = mkSingle (u, 0) (a.coeff u) := by
      change AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl (ZMod 2) (ZMod 2))
        (AddMonoidAlgebra.single u (a.coeff u)) = AddMonoidAlgebra.single (u, 0) (a.coeff u)
      simp
    rw [hinl, coeffH_mkSingle]
    have hne : (u, (0 : ZMod 2)) ≠ ((0 : ZMod 2), (1 : ZMod 2)) := by
      intro heq
      have : (0 : ZMod 2) = 1 := congrArg Prod.snd heq
      exact absurd this (by decide)
    simp [hne]
  rw [hlhs, hrhs] at hcoeff
  exact zero_ne_one hcoeff

end MO511454Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by
  intro hmain
  have hmem := hmain MO511454Disproof.H MO511454Disproof.isKacAlgebra_H
    MO511454Disproof.K MO511454Disproof.isLeftCoideal_K
    (MO511454Disproof.mkSingle (1, 0) 1) (MO511454Disproof.mkSingle_inl_mem_K 1 1)
  exact MO511454Disproof.star_not_mem_K hmem
