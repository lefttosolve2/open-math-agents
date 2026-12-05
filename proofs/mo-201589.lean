import OMAStatements.S_mo_201589
open OMA.S_mo_201589
namespace OMAAux_S_mo_201589

theorem main_aux : ¬ (∀ (A : Type) [CommRing A] [Algebra (Polynomial ℂ) A]
      [Module.Finite (Polynomial ℂ) A] [Module.Flat (Polynomial ℂ) A]
      (I J : Ideal A),
      Function.Injective (algebraMap (Polynomial ℂ) A) → I ⊓ J = ⊥ →
      Function.Injective (algebraMap (Polynomial ℂ) (A ⧸ I)) →
      Function.Injective (algebraMap (Polynomial ℂ) (A ⧸ J)) →
      Module.Flat (Polynomial ℂ) (A ⧸ I) → Module.Flat (Polynomial ℂ) (A ⧸ J) →
      (∃ r : Polynomial ℂ, r ≠ 0 ∧ algebraMap (Polynomial ℂ) A r ∈ I ⊔ J) →
      Module.Flat (Polynomial ℂ) (A ⧸ (I ⊔ J))) := by
  intro h
  let t : Polynomial ℂ := Polynomial.X
  let q : Polynomial (Polynomial ℂ) := Polynomial.X * (Polynomial.X - Polynomial.C t)
  have mq : q.Monic := Polynomial.monic_X.mul (Polynomial.monic_X_sub_C t)
  let A := AdjoinRoot q
  haveI : Module.Finite (Polynomial ℂ) A := mq.finite_adjoinRoot
  haveI : Module.Free (Polynomial ℂ) A := mq.free_adjoinRoot
  let x : A := AdjoinRoot.root q
  let ι : Polynomial ℂ →+* A := algebraMap (Polynomial ℂ) A
  have r0 : q.eval₂ (RingHom.id (Polynomial ℂ)) 0 = 0 := by simp [q]
  have r1 : q.eval₂ (RingHom.id (Polynomial ℂ)) t = 0 := by simp [q]
  have side : ∀ (a : Polynomial ℂ) (ha : q.eval₂ (RingHom.id (Polynomial ℂ)) a = 0),
      let I : Ideal A := Ideal.span {x - ι a}
      Function.Injective (algebraMap (Polynomial ℂ) (A ⧸ I)) ∧ Module.Flat (Polynomial ℂ) (A ⧸ I) ∧
        ∀ g : Polynomial (Polynomial ℂ), AdjoinRoot.mk q g ∈ I ↔ g.eval a = 0 := by
    intro a ha I
    let φ : A →+* Polynomial ℂ := AdjoinRoot.lift (RingHom.id _) a ha
    have φmk : ∀ g, φ (AdjoinRoot.mk q g) = g.eval a := fun g => AdjoinRoot.lift_mk ha g
    have φι : ∀ r, φ (ι r) = r := fun r => AdjoinRoot.lift_of ha
    have mem : ∀ g : Polynomial (Polynomial ℂ), AdjoinRoot.mk q g ∈ I ↔ g.eval a = 0 := by
      intro g
      constructor
      · intro hg
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hg
        rw [← φmk, ← hc, map_mul, map_sub, φι]
        have : φ x = a := AdjoinRoot.lift_root ha
        rw [this, sub_self, mul_zero]
      · intro hg
        obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr (show g.IsRoot a from hg)
        have : AdjoinRoot.mk q g = (x - ι a) * AdjoinRoot.mk q s := by
          rw [hs, map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
          rfl
        rw [this]
        exact I.mul_mem_right _ (Ideal.mem_span_singleton_self _)
    have ker : ∀ y : A, y ∈ I ↔ φ y = 0 := by
      intro y
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
      rw [mem, φmk]
    have inj : Function.Injective (algebraMap (Polynomial ℂ) (A ⧸ I)) := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      have : ι r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hr
      rwa [ker, φι] at this
    have surj : Function.Surjective (Algebra.linearMap (Polynomial ℂ) (A ⧸ I)) := by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨φ y, ?_⟩
      show Ideal.Quotient.mk I (ι (φ y)) = Ideal.Quotient.mk I y
      rw [Ideal.Quotient.eq, ker, map_sub, φι, sub_self]
    have flat : Module.Flat (Polynomial ℂ) (A ⧸ I) :=
      Module.Flat.of_linearEquiv (LinearEquiv.ofBijective (Algebra.linearMap (Polynomial ℂ) (A ⧸ I)) ⟨inj, surj⟩).symm
    exact ⟨inj, flat, mem⟩
  obtain ⟨inj0, flat0, mem0⟩ := side 0 r0
  obtain ⟨inj1, flat1, mem1⟩ := side t r1
  set I : Ideal A := Ideal.span {x - ι 0} with hI
  set J : Ideal A := Ideal.span {x - ι t} with hJ
  have qinj : Function.Injective (algebraMap (Polynomial ℂ) A) := by
    intro a b hab
    refine inj0 ?_
    exact congrArg (Ideal.Quotient.mk I) hab
  have meet : I ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    have g0 := (mem0 g).mp hy.1
    have g1 := (mem1 g).mp hy.2
    obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr (show g.IsRoot 0 from g0)
    rw [map_zero, sub_zero] at hs
    have st : s.eval t = 0 := by
      rw [hs, Polynomial.eval_mul, Polynomial.eval_X] at g1
      exact (mul_eq_zero.mp g1).resolve_left Polynomial.X_ne_zero
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr (show s.IsRoot t from st)
    rw [Submodule.mem_bot, AdjoinRoot.mk_eq_zero]
    exact ⟨u, by rw [hs, hu]; simp only [q]; ring⟩
  have tmem : ι t ∈ I ⊔ J := by
    have a : x - ι 0 ∈ I ⊔ J := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    have b : x - ι t ∈ I ⊔ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have := (I ⊔ J).sub_mem a b
    rw [map_zero, sub_zero, sub_sub_cancel] at this
    exact this
  have flat := h A I J qinj meet inj0 inj1 flat0 flat1 ⟨t, Polynomial.X_ne_zero, tmem⟩
  have ψ0 : q.eval₂ (Polynomial.evalRingHom (0 : ℂ)) 0 = 0 := by simp [q]
  let ψ : A →+* ℂ := AdjoinRoot.lift (Polynomial.evalRingHom 0) 0 ψ0
  have ψx : ψ x = 0 := AdjoinRoot.lift_root ψ0
  have ψι : ∀ r : Polynomial ℂ, ψ (ι r) = r.eval 0 := fun r => AdjoinRoot.lift_of ψ0
  have le : I ⊔ J ≤ RingHom.ker ψ := by
    refine sup_le ?_ ?_
    · rw [hI, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, ψx, ψι]
      simp
    · rw [hJ, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, ψx, ψι]
      simp [t]
  have one : (1 : A ⧸ (I ⊔ J)) ≠ 0 := by
    intro h1
    have : (1 : A) ∈ I ⊔ J := Ideal.Quotient.eq_zero_iff_mem.mp h1
    have := le this
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  have zero : t • (1 : A ⧸ (I ⊔ J)) = t • (0 : A ⧸ (I ⊔ J)) := by
    rw [smul_zero, ← Algebra.algebraMap_eq_smul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr tmem
  exact one ((Module.Flat.isSMulRegular_of_isRegular (isRegular_of_ne_zero Polynomial.X_ne_zero) :
    IsSMulRegular (A ⧸ (I ⊔ J)) t) zero)
end OMAAux_S_mo_201589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by exact @OMAAux_S_mo_201589.main_aux
