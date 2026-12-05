import OMAStatements.S_mo_477425

-- Problem: Wedderburn-Malcev principal theorem for graded-finite algebras
-- Upstream: formal-conjectures statements/mo-477425.lean:0 (declaration OMA.S_mo_477425.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)

/-!
Disproof. Without separability the (graded) Wedderburn-Malcev splitting fails already for
the trivial grading (`A_0 = A`, `A_i = 0` for `i ≠ 0`), under which every left ideal is
homogeneous and the graded Jacobson radical is the intersection of all maximal left ideals.

Take `k = F_2(t)` and `A = k[x]/((x^2 - t)^2)`, `e = x^2 - t` (so `e ≠ 0`, `e^2 = 0`).
Since `t` is not a square, `x^2 - t` is irreducible and `A e` is a maximal ideal; every maximal
ideal contains the nilpotent `e`; hence `J = A e`. If `A = S ⊕ J` with `S` a subalgebra, write
`x = s + a e` with `s ∈ S`; in characteristic `2`, `s^2 = x^2`, so `e = s^2 - t ∈ S ∩ J = 0`,
a contradiction. Universe polymorphism is handled by `ULift` type synonyms.
-/

namespace OMA.MO477425

open OMA.S_mo_477425

section Triv

variable (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A]

def trivGr : ℤ → Submodule k A := fun i => if i = 0 then ⊤ else ⊥

lemma mem_trivGr_zero (a : A) : a ∈ trivGr k A 0 := by
  simp [trivGr]

lemma eq_zero_of_mem_trivGr {i : ℤ} (h : i ≠ 0) {a : A} (ha : a ∈ trivGr k A i) : a = 0 := by
  simpa [trivGr, h] using ha

noncomputable def trivDec (a : A) : DirectSum ℤ (fun i => trivGr k A i) :=
  DirectSum.of (fun i => trivGr k A i) 0 ⟨a, mem_trivGr_zero k A a⟩

lemma trivDec_add (a b : A) : trivDec k A (a + b) = trivDec k A a + trivDec k A b := by
  unfold trivDec
  rw [← map_add]
  rfl

noncomputable instance trivGraded : GradedAlgebra (trivGr k A) where
  one_mem := mem_trivGr_zero k A 1
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        exact mem_trivGr_zero k A _
      · rw [eq_zero_of_mem_trivGr k A hj hb, mul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_trivGr k A hi ha, zero_mul]
      exact zero_mem _
  decompose' := trivDec k A
  left_inv a := by
    simp [trivDec, DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      unfold trivDec
      have : (⟨0, mem_trivGr_zero k A 0⟩ : trivGr k A 0) = 0 := rfl
      rw [this, map_zero]
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hi : i = 0
      · subst hi
        rfl
      · have hy : y = 0 := Subtype.ext (eq_zero_of_mem_trivGr k A hi y.2)
        subst hy
        unfold trivDec
        have : (⟨((0 : trivGr k A i) : A), mem_trivGr_zero k A _⟩ : trivGr k A 0) = 0 := rfl
        rw [this, map_zero, map_zero]
    | add x y hx hy =>
      rw [map_add, trivDec_add, hx, hy]

lemma decompose_trivGr (r : A) (i : ℤ) :
    ((DirectSum.decompose (trivGr k A) r) i : A) = if i = 0 then r else 0 := by
  show ((trivDec k A r) i : A) = _
  unfold trivDec
  by_cases hi : i = 0
  · subst hi
    simp
  · rw [DirectSum.of_eq_of_ne 0 i _ hi]
    simp [hi]

lemma isHomogeneous_trivGr (I : Ideal A) : I.IsHomogeneous (trivGr k A) := by
  intro i r hr
  rw [decompose_trivGr]
  split_ifs
  · exact hr
  · exact zero_mem _

end Triv

section Key

theorem key {k : Type*} {A : Type*} [Field k] [CommRing A] [Algebra k A]
    (t : k) (x e : A) (h2 : (2 : A) = 0) (he : e ≠ 0) (he2 : e * e = 0)
    (hx : x * x - algebraMap k A t = e)
    (hmax : ∀ a : A, (∀ b, a ≠ b * e) → ∃ b c, b * a + c * e = 1) :
    ¬ ∃ S : Subalgebra k A, IsCompl S.toSubmodule
      ((gradedJacobsonRadical (trivGr k A) : Submodule A A).restrictScalars k) := by
  rintro ⟨S, hS⟩
  set I : Ideal A := Ideal.span {e} with hIdef
  have memI : ∀ y, y ∈ I ↔ ∃ a, a * e = y := fun y => Ideal.mem_span_singleton'
  -- I is one of the maximal homogeneous ideals
  have hImem : I ∈ {I : Ideal A | Ideal.IsHomogeneous (trivGr k A) I ∧ I ≠ ⊤ ∧
      (∀ L : Ideal A, (Ideal.IsHomogeneous (trivGr k A) L → (I < L → L = ⊤)))} := by
    refine ⟨isHomogeneous_trivGr k A I, ?_, ?_⟩
    · intro htop
      have h1 : (1 : A) ∈ I := by rw [htop]; exact Submodule.mem_top
      obtain ⟨a, ha⟩ := (memI 1).1 h1
      apply he
      calc e = e * 1 := (mul_one e).symm
        _ = e * (a * e) := by rw [ha]
        _ = a * (e * e) := by ring
        _ = 0 := by rw [he2, mul_zero]
    · intro L _ hIL
      obtain ⟨a, haL, haI⟩ := SetLike.exists_of_lt hIL
      have hne : ∀ b, a ≠ b * e := by
        intro b hb
        exact haI ((memI a).2 ⟨b, hb.symm⟩)
      obtain ⟨b, c, hbc⟩ := hmax a hne
      have h1 : (1 : A) ∈ L := by
        rw [← hbc]
        refine L.add_mem (L.mul_mem_left b haL) (hIL.le ?_)
        exact (memI _).2 ⟨c, rfl⟩
      exact (Ideal.eq_top_iff_one L).2 h1
  have hJI : gradedJacobsonRadical (trivGr k A) ≤ I := sInf_le hImem
  -- e lies in every maximal homogeneous ideal
  have heJ : e ∈ gradedJacobsonRadical (trivGr k A) := by
    unfold gradedJacobsonRadical
    rw [Submodule.mem_sInf]
    rintro M ⟨_, hMtop, hMmax⟩
    by_contra heM
    have hlt : M < M ⊔ I := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro hEq
      apply heM
      rw [hEq]
      exact Submodule.mem_sup_right (Ideal.subset_span rfl)
    have htop := hMmax (M ⊔ I) (isHomogeneous_trivGr k A _) hlt
    have h1 : (1 : A) ∈ M ⊔ I := by rw [htop]; exact Submodule.mem_top
    obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 h1
    obtain ⟨a, rfl⟩ := (memI y).1 hy
    apply heM
    have : e = e * m := by
      calc e = e * 1 := (mul_one e).symm
        _ = e * (m + a * e) := by rw [hmy]
        _ = e * m + a * (e * e) := by ring
        _ = e * m := by rw [he2, mul_zero, add_zero]
    rw [this]
    exact Ideal.mul_mem_left M e hm
  -- now use the complement
  have hxS : x ∈ S.toSubmodule ⊔
      ((gradedJacobsonRadical (trivGr k A) : Submodule A A).restrictScalars k) := by
    rw [hS.codisjoint.eq_top]; exact Submodule.mem_top
  obtain ⟨s, hs, j, hj, hsj⟩ := Submodule.mem_sup.1 hxS
  have hjI : j ∈ I := hJI hj
  obtain ⟨a, rfl⟩ := (memI j).1 hjI
  have hs' : s = x - a * e := by rw [← hsj]; ring
  have hss : s * s = x * x := by
    rw [hs']
    have : (x - a * e) * (x - a * e) = x * x - 2 * (a * x * e) + a * a * (e * e) := by ring
    rw [this, h2, he2]
    ring
  have heS : e ∈ S.toSubmodule := by
    rw [← hx, ← hss]
    exact S.sub_mem (S.mul_mem hs hs) (S.algebraMap_mem t)
  have heJ' : e ∈ ((gradedJacobsonRadical (trivGr k A) : Submodule A A).restrictScalars k) :=
    heJ
  have := hS.disjoint.le_bot ⟨heS, heJ'⟩
  exact he this

end Key

end OMA.MO477425

namespace OMA.MO477425

section Concrete

open Polynomial

abbrev K0 := FractionRing (Polynomial (ZMod 2))

noncomputable def t0 : K0 := algebraMap (Polynomial (ZMod 2)) K0 X

lemma two_K0 : (2 : K0) = 0 := by
  have h : (2 : Polynomial (ZMod 2)) = 0 := by
    simpa using CharP.cast_eq_zero (Polynomial (ZMod 2)) 2
  rw [← map_ofNat (algebraMap (Polynomial (ZMod 2)) K0) 2, h, map_zero]

lemma not_sq (b : K0) : b ^ 2 ≠ t0 := by
  intro hb
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial (ZMod 2)) b
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hq' : algebraMap (Polynomial (ZMod 2)) K0 q ≠ 0 :=
    (IsFractionRing.injective (Polynomial (ZMod 2)) K0).ne hq0 |>.trans_eq (map_zero _)
  have key : p ^ 2 = X * q ^ 2 := by
    apply IsFractionRing.injective (Polynomial (ZMod 2)) K0
    rw [map_pow, map_mul, map_pow]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hq')] at hb
    rw [hb, t0]
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at key
    have := (mul_eq_zero.1 key.symm).resolve_left X_ne_zero
    exact hq0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have := congrArg natDegree key
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero _ hq0), natDegree_pow,
    natDegree_X] at this
  omega

noncomputable def g0 : K0[X] := X ^ 2 - C t0
noncomputable def f0 : K0[X] := g0 ^ 2
abbrev A0 := AdjoinRoot f0
noncomputable def e0 : A0 := AdjoinRoot.mk f0 g0
noncomputable def x0 : A0 := AdjoinRoot.root f0

lemma g0_natDegree : g0.natDegree = 2 := natDegree_X_pow_sub_C

lemma g0_ne : g0 ≠ 0 := by
  intro h
  have := g0_natDegree
  rw [h] at this
  simp at this

lemma f0_ne : f0 ≠ 0 := pow_ne_zero 2 g0_ne

lemma e0_ne : e0 ≠ 0 := by
  intro h
  rw [e0, AdjoinRoot.mk_eq_zero] at h
  have := natDegree_le_of_dvd h g0_ne
  rw [f0, natDegree_pow, g0_natDegree] at this
  omega

lemma e0_sq : e0 * e0 = 0 := by
  rw [e0, ← map_mul, ← sq]
  exact AdjoinRoot.mk_self

lemma hx0 : x0 * x0 - algebraMap K0 A0 t0 = e0 := by
  rw [x0, e0, g0, AdjoinRoot.algebraMap_eq, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    sq]

lemma two_A0 : (2 : A0) = 0 := by
  rw [← map_ofNat (algebraMap K0 A0) 2, two_K0, map_zero]

lemma g0_irr : Irreducible g0 := X_pow_sub_C_irreducible_of_prime Nat.prime_two not_sq

lemma hmax0 : ∀ a : A0, (∀ b, a ≠ b * e0) → ∃ b c, b * a + c * e0 = 1 := by
  intro a ha
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  by_cases hd : g0 ∣ g
  · obtain ⟨h, rfl⟩ := hd
    exact absurd (by rw [map_mul, mul_comm]; rfl) (ha (AdjoinRoot.mk f0 h))
  · obtain ⟨u, v, huv⟩ := (g0_irr.coprime_iff_not_dvd).2 hd
    refine ⟨AdjoinRoot.mk f0 v, AdjoinRoot.mk f0 u, ?_⟩
    have : AdjoinRoot.mk f0 (u * g0 + v * g) = 1 := by rw [huv, map_one]
    rw [map_add, map_mul, map_mul] at this
    rw [← this, e0]
    ring

noncomputable instance finA0 : Module.Finite K0 A0 := (AdjoinRoot.powerBasis f0_ne).finite

end Concrete

section Lift

open OMA.S_mo_477425

universe u v

def KU : Type u := ULift.{u} K0
def AU : Type v := ULift.{v} A0

noncomputable instance : Field KU.{u} := inferInstanceAs (Field (ULift.{u} K0))
noncomputable instance : CommRing AU.{v} := inferInstanceAs (CommRing (ULift.{v} A0))

noncomputable def upK : K0 ≃+* KU.{u} where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def upA : A0 ≃+* AU.{v} where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable instance algU : Algebra KU.{u} AU.{v} :=
  (upA.toRingHom.comp ((algebraMap K0 A0).comp upK.symm.toRingHom)).toAlgebra

lemma algU_apply (c : K0) :
    algebraMap KU.{u} AU.{v} (upK c) = upA (algebraMap K0 A0 c) := by
  rw [RingHom.algebraMap_toAlgebra]
  simp

noncomputable instance finU : Module.Finite KU.{u} AU.{v} :=
  Module.Finite.of_equiv_equiv (A₁ := K0) (B₁ := A0) upK upA
    (by ext c; exact algU_apply.{u, v} c)

theorem disproofU : ¬ ∃ S : Subalgebra KU.{u} AU.{v}, IsCompl S.toSubmodule
      ((gradedJacobsonRadical (trivGr KU.{u} AU.{v}) :
        Submodule AU.{v} AU.{v}).restrictScalars KU.{u}) := by
  refine key (upK t0) (upA x0) (upA e0) ?_ ?_ ?_ ?_ ?_
  · rw [← map_ofNat upA 2, two_A0, map_zero]
  · intro h
    exact e0_ne (upA.injective (h.trans (map_zero upA).symm))
  · rw [← map_mul, e0_sq, map_zero]
  · rw [algU_apply, ← map_mul, ← map_sub, hx0]
  · intro a ha
    obtain ⟨b, c, hbc⟩ := hmax0 (upA.symm a) (fun b hb => ha (upA b) (by
      rw [← map_mul, ← hb, RingEquiv.apply_symm_apply]))
    refine ⟨upA b, upA c, ?_⟩
    rw [← upA.apply_symm_apply a, ← map_mul, ← map_mul, ← map_add, hbc, map_one]

end Lift

end OMA.MO477425

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477425.main) := by
  intro h
  exact OMA.MO477425.disproofU (h _ _ (OMA.MO477425.trivGr _ _) (fun _ => inferInstance))
