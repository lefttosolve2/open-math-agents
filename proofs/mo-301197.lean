import OMAStatements.S_mo_301197

open scoped BigOperators TensorProduct

namespace Mo301197

open OMA.S_mo_301197

open TensorProduct

noncomputable local instance : LieRing (Module.End ℂ (ℤ →₀ ℂ)) := OMA.S_mo_301197.instEndLieRing
noncomputable local instance : LieRing (Module.End ℂ (MvPolynomial ℤ ℂ)) := LieRing.ofAssociativeRing

/-! ### Section 1: Matrix unit commutation relations and basis of `gl_∞(ℂ)` -/

lemma matrixUnitEnd_comp (i j k l : ℤ) :
    (matrixUnitEnd i j).comp (matrixUnitEnd k l) =
      if j = k then matrixUnitEnd i l else 0 := by
  apply LinearMap.ext
  intro v
  ext m
  simp only [matrixUnitEnd, LinearMap.comp_apply, LinearMap.coe_smulRight, Finsupp.lapply_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs <;> simp_all

lemma matrixUnitEnd_lie (i j k l : ℤ) :
    ⁅matrixUnitEnd i j, matrixUnitEnd k l⁆ =
      (if j = k then matrixUnitEnd i l else 0) -
        (if l = i then matrixUnitEnd k j else 0) := by
  change (matrixUnitEnd i j).comp (matrixUnitEnd k l) -
    (matrixUnitEnd k l).comp (matrixUnitEnd i j) = _
  rw [matrixUnitEnd_comp, matrixUnitEnd_comp]

lemma matrixUnit_lie (i j k l : ℤ) :
    ⁅matrixUnit i j, matrixUnit k l⁆ =
      (if j = k then matrixUnit i l else 0) -
        (if l = i then matrixUnit k j else 0) := by
  apply Subtype.ext
  change ⁅matrixUnitEnd i j, matrixUnitEnd k l⁆ = _
  rw [matrixUnitEnd_lie]
  by_cases h1 : j = k <;> by_cases h2 : l = i <;>
    simp [h1, h2, matrixUnit, ZeroMemClass.coe_zero]

lemma linearIndependent_matrixUnit :
    LinearIndependent ℂ (fun p : ℤ × ℤ => matrixUnit p.1 p.2) := by
  rw [linearIndependent_iff']
  intro s g hg p hp
  have h0 : (∑ q ∈ s, g q • matrixUnitEnd q.1 q.2) (Finsupp.single p.2 (1 : ℂ)) p.1 = 0 := by
    have hval : (∑ q ∈ s, g q • matrixUnitEnd q.1 q.2) = 0 := by
      simpa [matrixUnit] using congrArg Subtype.val hg
    simp [hval]
  have hsum : (∑ q ∈ s, g q • matrixUnitEnd q.1 q.2) (Finsupp.single p.2 (1 : ℂ)) p.1 = g p := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, matrixUnitEnd,
      LinearMap.coe_smulRight, Finsupp.lapply_apply, smul_eq_mul, Finsupp.single_apply]
    have : ∀ q ∈ s, g q * ((if p.2 = q.2 then (1 : ℂ) else 0) *
        (if q.1 = p.1 then 1 else 0)) = if q = p then g p else 0 := by
      intro q _
      rcases q with ⟨q1, q2⟩
      rcases p with ⟨p1, p2⟩
      by_cases h1 : q1 = p1 <;> by_cases h2 : q2 = p2 <;> simp [Prod.ext_iff, h1, h2, eq_comm]
    rw [Finset.sum_congr rfl this]; simp [hp]
  exact hsum.symm.trans h0

lemma span_matrixUnit_eq_top :
    Submodule.span ℂ (Set.range fun p : ℤ × ℤ => matrixUnit p.1 p.2) = ⊤ := by
  let S : Submodule ℂ (Module.End ℂ (ℤ →₀ ℂ)) :=
    Submodule.span ℂ (Set.range fun p : ℤ × ℤ => matrixUnitEnd p.1 p.2)
  let comm : Module.End ℂ (ℤ →₀ ℂ) → Module.End ℂ (ℤ →₀ ℂ) → Module.End ℂ (ℤ →₀ ℂ) :=
    fun a b => a.comp b - b.comp a
  have hlie : ∀ x ∈ S, ∀ y ∈ S, comm x y ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨i, j⟩, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨⟨k, l⟩, rfl⟩
        change ⁅matrixUnitEnd i j, matrixUnitEnd k l⁆ ∈ S
        rw [matrixUnitEnd_lie]
        refine Submodule.sub_mem S ?_ ?_
        · by_cases h : j = k
          · rw [if_pos h]; exact Submodule.subset_span ⟨(i, l), rfl⟩
          · rw [if_neg h]; exact S.zero_mem
        · by_cases h : l = i
          · rw [if_pos h]; exact Submodule.subset_span ⟨(k, j), rfl⟩
          · rw [if_neg h]; exact S.zero_mem
      · simp only [comm, LinearMap.comp_zero, LinearMap.zero_comp, sub_self]; exact S.zero_mem
      · intro u v _ _ hu hv
        have : comm (matrixUnitEnd i j) (u + v) =
            comm (matrixUnitEnd i j) u + comm (matrixUnitEnd i j) v := by
          simp only [comm, LinearMap.comp_add, LinearMap.add_comp]; abel
        rw [this]; exact S.add_mem hu hv
      · intro r u _ hu
        have : comm (matrixUnitEnd i j) (r • u) = r • comm (matrixUnitEnd i j) u := by
          simp only [comm, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]
        rw [this]; exact S.smul_mem r hu
    · intro y _; simp only [comm, LinearMap.comp_zero, LinearMap.zero_comp, sub_self]; exact S.zero_mem
    · intro u v _ _ hu hv y hy
      have : comm (u + v) y = comm u y + comm v y := by
        simp only [comm, LinearMap.comp_add, LinearMap.add_comp]; abel
      rw [this]; exact S.add_mem (hu y hy) (hv y hy)
    · intro r u _ hu y hy
      have : comm (r • u) y = r • comm u y := by
        simp only [comm, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]
      rw [this]; exact S.smul_mem r (hu y hy)
  let L : LieSubalgebra ℂ (Module.End ℂ (ℤ →₀ ℂ)) :=
    { S with lie_mem' := fun {x y} hx hy => hlie x hx y hy }
  have hle : glInfty ≤ L := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨p, rfl⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have hxS : x ∈ S := hle hx
  have hsub : ∀ z ∈ S, ∃ hz : z ∈ glInfty,
      (⟨z, hz⟩ : glInfty) ∈ Submodule.span ℂ (Set.range fun p : ℤ × ℤ => matrixUnit p.1 p.2) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨p, rfl⟩
      exact ⟨(matrixUnit p.1 p.2).2, Submodule.subset_span ⟨p, rfl⟩⟩
    · exact ⟨glInfty.zero_mem, Submodule.zero_mem _⟩
    · rintro u v _ _ ⟨hu, hu'⟩ ⟨hv, hv'⟩
      exact ⟨glInfty.add_mem hu hv, Submodule.add_mem _ hu' hv'⟩
    · rintro r u _ ⟨hu, hu'⟩
      exact ⟨glInfty.smul_mem r hu, Submodule.smul_mem _ r hu'⟩
  rcases hsub x hxS with ⟨_, hmem⟩
  exact hmem

noncomputable def glBasis : Module.Basis (ℤ × ℤ) ℂ glInfty :=
  Module.Basis.mk linearIndependent_matrixUnit span_matrixUnit_eq_top.ge

lemma glBasis_apply (p : ℤ × ℤ) : glBasis p = matrixUnit p.1 p.2 :=
  Module.Basis.mk_apply _ _ p

/-! ### Section 2: Bosonic metaplectic representations of weight `-ω_c` -/

abbrev Poly := MvPolynomial ℤ ℂ

lemma x_mul_monomial (i : ℤ) (s : ℤ →₀ ℕ) (r : ℂ) :
    MvPolynomial.X i * MvPolynomial.monomial s r =
      MvPolynomial.monomial (s + Finsupp.single i (1 : ℕ)) r := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]

noncomputable def mulX (i : ℤ) : Module.End ℂ Poly :=
  LinearMap.mulLeft ℂ (MvPolynomial.X i)

noncomputable def delX (i : ℤ) : Module.End ℂ Poly :=
  (MvPolynomial.pderiv i).toLinearMap

lemma mulX_comm (i j : ℤ) : (mulX i).comp (mulX j) = (mulX j).comp (mulX i) := by
  ext f; simp [mulX, mul_left_comm]

lemma delX_mulX_sub (i j : ℤ) :
    (delX i).comp (mulX j) - (mulX j).comp (delX i) =
      if j = i then LinearMap.id else 0 := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, delX, mulX, Derivation.coeFn_coe,
    LinearMap.mulLeft_apply, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : j = i <;> simp [h]

lemma delX_mulX_comm_of_ne {i j : ℤ} (h : j ≠ i) :
    (delX i).comp (mulX j) = (mulX j).comp (delX i) := by
  have := delX_mulX_sub i j
  rw [if_neg h] at this
  exact sub_eq_zero.mp this

lemma delX_comm (i j : ℤ) : (delX i).comp (delX j) = (delX j).comp (delX i) := by
  apply LinearMap.ext
  intro f
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial s r =>
  simp only [LinearMap.comp_apply, delX, Derivation.coeFn_coe, MvPolynomial.pderiv_monomial]
  by_cases h : i = j
  · subst h; rfl
  · have h1 : (s - Finsupp.single j (1 : ℕ)) i = s i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, tsub_zero]
    have h2 : (s - Finsupp.single i (1 : ℕ)) j = s j := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm h), tsub_zero]
    rw [h1, h2]
    rw [tsub_right_comm]
    congr 1
    ring

noncomputable def opA (c i : ℤ) : Module.End ℂ Poly :=
  if i ≤ c then delX i else mulX i

noncomputable def opB (c j : ℤ) : Module.End ℂ Poly :=
  if j ≤ c then -mulX j else delX j

noncomputable def opT (c i j : ℤ) : Module.End ℂ Poly :=
  (opA c i).comp (opB c j)

lemma opA_comm (c i k : ℤ) : (opA c i).comp (opA c k) = (opA c k).comp (opA c i) := by
  unfold opA
  split_ifs with hi hk hk
  · exact delX_comm i k
  · exact delX_mulX_comm_of_ne (by omega)
  · exact (delX_mulX_comm_of_ne (by omega)).symm
  · exact mulX_comm i k

lemma opB_comm (c j l : ℤ) : (opB c j).comp (opB c l) = (opB c l).comp (opB c j) := by
  unfold opB
  by_cases hj : j ≤ c <;> by_cases hl : l ≤ c <;> simp only [hj, hl, reduceIte]
  · simp [mulX_comm]
  · have hne : j ≠ l := by omega
    simp [(delX_mulX_comm_of_ne hne).symm]
  · have hne : l ≠ j := by omega
    simp [delX_mulX_comm_of_ne hne]
  · exact delX_comm j l

lemma opB_opA (c j k : ℤ) :
    (opB c j).comp (opA c k) =
      (opA c k).comp (opB c j) + if j = k then LinearMap.id else 0 := by
  rw [← sub_eq_iff_eq_add']
  unfold opB opA
  by_cases hj : j ≤ c <;> by_cases hk : k ≤ c <;> simp only [hj, hk, reduceIte]
  · have h := delX_mulX_sub k j
    calc (-mulX j).comp (delX k) - (delX k).comp (-mulX j)
        = (delX k).comp (mulX j) - (mulX j).comp (delX k) := by
            ext x; simp [sub_eq_add_neg, add_comm]
      _ = if j = k then LinearMap.id else 0 := h
  · have hne : j ≠ k := by omega
    rw [if_neg hne]; ext x; simp [mulX, mul_left_comm]
  · have hne : j ≠ k := by omega
    rw [if_neg hne, delX_comm, sub_self]
  · rw [delX_mulX_sub]; by_cases h : j = k <;> simp [h, eq_comm]

lemma opT_lie (c i j k l : ℤ) :
    ⁅opT c i j, opT c k l⁆ =
      (if j = k then opT c i l else 0) - (if l = i then opT c k j else 0) := by
  change opT c i j * opT c k l - opT c k l * opT c i j = _
  simp only [opT, ← Module.End.mul_eq_comp]
  have h1 : opB c j * opA c k = opA c k * opB c j + if j = k then 1 else 0 := opB_opA c j k
  have h2 : opB c l * opA c i = opA c i * opB c l + if l = i then 1 else 0 := opB_opA c l i
  have hA : opA c i * opA c k = opA c k * opA c i := opA_comm c i k
  have hB : opB c j * opB c l = opB c l * opB c j := opB_comm c j l
  calc opA c i * opB c j * (opA c k * opB c l) - opA c k * opB c l * (opA c i * opB c j)
      = opA c i * (opB c j * opA c k) * opB c l - opA c k * (opB c l * opA c i) * opB c j := by
          simp only [mul_assoc]
    _ = (opA c i * opA c k) * (opB c j * opB c l) +
          opA c i * (if j = k then 1 else 0) * opB c l -
          ((opA c k * opA c i) * (opB c l * opB c j) +
            opA c k * (if l = i then 1 else 0) * opB c j) := by
          rw [h1, h2]; noncomm_ring
    _ = (if j = k then opA c i * opB c l else 0) -
          (if l = i then opA c k * opB c j else 0) := by
          rw [hA, hB]; split_ifs <;> noncomm_ring

noncomputable def repLin (c : ℤ) : glInfty →ₗ[ℂ] Module.End ℂ Poly :=
  glBasis.constr ℂ (fun p : ℤ × ℤ => opT c p.1 p.2)

lemma repLin_matrixUnit (c i j : ℤ) : repLin c (matrixUnit i j) = opT c i j := by
  unfold repLin
  rw [show matrixUnit i j = glBasis (i, j) from (glBasis_apply (i, j)).symm]
  exact glBasis.constr_basis ℂ (fun p : ℤ × ℤ => opT c p.1 p.2) (i, j)

lemma end_lie_add (a b d : Module.End ℂ Poly) : ⁅a, b + d⁆ = ⁅a, b⁆ + ⁅a, d⁆ := by
  change a * (b + d) - (b + d) * a = (a * b - b * a) + (a * d - d * a)
  simp [mul_add, add_mul]; abel

lemma end_add_lie (a b d : Module.End ℂ Poly) : ⁅a + b, d⁆ = ⁅a, d⁆ + ⁅b, d⁆ := by
  change (a + b) * d - d * (a + b) = (a * d - d * a) + (b * d - d * b)
  simp [mul_add, add_mul]; abel

lemma end_lie_smul (r : ℂ) (a b : Module.End ℂ Poly) : ⁅a, r • b⁆ = r • ⁅a, b⁆ := by
  change a * (r • b) - (r • b) * a = r • (a * b - b * a)
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

lemma end_smul_lie (r : ℂ) (a b : Module.End ℂ Poly) : ⁅r • a, b⁆ = r • ⁅a, b⁆ := by
  change (r • a) * b - b * (r • a) = r • (a * b - b * a)
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

noncomputable def repHom (c : ℤ) : glInfty →ₗ⁅ℂ⁆ Module.End ℂ Poly :=
  { repLin c with
    map_lie' := fun {x y} => by
      have hx : x ∈ Submodule.span ℂ (Set.range fun p : ℤ × ℤ => matrixUnit p.1 p.2) := by
        rw [span_matrixUnit_eq_top]; trivial
      have hy : y ∈ Submodule.span ℂ (Set.range fun p : ℤ × ℤ => matrixUnit p.1 p.2) := by
        rw [span_matrixUnit_eq_top]; trivial
      change repLin c ⁅x, y⁆ = ⁅repLin c x, repLin c y⁆
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨⟨k, l⟩, rfl⟩
          change repLin c ⁅matrixUnit i j, matrixUnit k l⁆ =
            ⁅repLin c (matrixUnit i j), repLin c (matrixUnit k l)⁆
          rw [matrixUnit_lie, map_sub, repLin_matrixUnit, repLin_matrixUnit, opT_lie]
          congr 1
          · by_cases hjk : j = k
            · rw [if_pos hjk, if_pos hjk, repLin_matrixUnit]
            · rw [if_neg hjk, if_neg hjk, map_zero]
          · by_cases hli : l = i
            · rw [if_pos hli, if_pos hli, repLin_matrixUnit]
            · rw [if_neg hli, if_neg hli, map_zero]
        · have h0 : ∀ a : Module.End ℂ Poly, ⁅a, (0 : Module.End ℂ Poly)⁆ = 0 := fun a => by
            change a * 0 - 0 * a = 0; rw [mul_zero, zero_mul, sub_self]
          rw [lie_zero, map_zero, h0]
        · intro u v _ _ hu hv; rw [lie_add, map_add, map_add, end_lie_add, hu, hv]
        · intro r u _ hu; rw [lie_smul, map_smul, map_smul, end_lie_smul, hu]
      · have h0 : ∀ a : Module.End ℂ Poly, ⁅(0 : Module.End ℂ Poly), a⁆ = 0 := fun a => by
          change 0 * a - a * 0 = 0; simp
        rw [zero_lie, map_zero, h0]
      · intro u v _ _ hu hv; rw [add_lie, map_add, map_add, end_add_lie, hu, hv]
      · intro r u _ hu; rw [smul_lie, map_smul, map_smul, end_smul_lie, hu] }

lemma repHom_matrixUnit (c i j : ℤ) : repHom c (matrixUnit i j) = opT c i j :=
  repLin_matrixUnit c i j

structure FockMod (c : ℤ) where
  val : Poly

namespace FockMod

def equiv (c : ℤ) : FockMod c ≃ Poly where
  toFun x := x.val
  invFun p := ⟨p⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

noncomputable instance (c : ℤ) : AddCommGroup (FockMod c) :=
  (equiv c).addCommGroup

noncomputable instance (c : ℤ) : Module ℂ (FockMod c) :=
  (equiv c).module ℂ

noncomputable def linEquiv (c : ℤ) : FockMod c ≃ₗ[ℂ] Poly :=
  Equiv.linearEquiv ℂ (equiv c)

noncomputable instance (c : ℤ) : LieRingModule glInfty (FockMod c) where
  bracket x m := ⟨repHom c x m.val⟩
  add_lie x y m := by apply (equiv c).injective; change repHom c (x + y) m.val = repHom c x m.val + repHom c y m.val; simp
  lie_add x m n := by apply (equiv c).injective; change repHom c x (m.val + n.val) = _; simp [map_add]; rfl
  leibniz_lie x y m := by
    apply (equiv c).injective
    change repHom c x (repHom c y m.val) =
      repHom c ⁅x, y⁆ m.val + repHom c y (repHom c x m.val)
    rw [LieHom.map_lie]
    change repHom c x (repHom c y m.val) =
      (repHom c x * repHom c y - repHom c y * repHom c x) m.val + repHom c y (repHom c x m.val)
    simp [Module.End.mul_eq_comp]

noncomputable instance (c : ℤ) : LieModule ℂ glInfty (FockMod c) where
  smul_lie r x m := by apply (equiv c).injective; change repHom c (r • x) m.val = r • repHom c x m.val; simp
  lie_smul r x m := by apply (equiv c).injective; change repHom c x (r • m.val) = r • repHom c x m.val; simp

lemma lie_matrixUnit_val (c i j : ℤ) (m : FockMod c) :
    (⁅matrixUnit i j, m⁆ : FockMod c).val = opT c i j m.val := by
  change repHom c (matrixUnit i j) m.val = opT c i j m.val
  rw [repHom_matrixUnit]

end FockMod

lemma opT_one_of_lt (c : ℤ) {i j : ℤ} (hij : i < j) : opT c i j 1 = 0 := by
  unfold opT opA opB
  by_cases hi : i ≤ c <;> by_cases hj : j ≤ c <;> simp only [hi, hj, reduceIte, LinearMap.comp_apply]
  · simp [delX, mulX, MvPolynomial.pderiv_X_of_ne hij.ne']
  · simp [delX]
  · omega
  · simp [delX]

lemma opT_diag_monomial (c i : ℤ) (s : ℤ →₀ ℕ) :
    opT c i i (MvPolynomial.monomial s 1) =
      ((if i ≤ c then -((s i : ℤ) + 1) else (s i : ℤ) : ℤ) : ℂ) •
        MvPolynomial.monomial s 1 := by
  simp only [opT, opA, opB, LinearMap.comp_apply]
  split_ifs with hi
  · simp only [LinearMap.neg_apply, map_neg, mulX, delX, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, x_mul_monomial,
      MvPolynomial.pderiv_monomial, Finsupp.add_apply, Finsupp.single_eq_same,
      add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, neg_smul, MvPolynomial.smul_monomial, one_mul, smul_eq_mul, mul_one]
  · simp only [mulX, delX, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
      MvPolynomial.pderiv_monomial]
    by_cases hs : s i = 0
    · simp [hs]
    · have hge : 1 ≤ s i := Nat.pos_of_ne_zero hs
      have hsub : Finsupp.single i (1 : ℕ) + (s - Finsupp.single i (1 : ℕ)) = s := by
        ext m; by_cases hm : m = i
        · subst hm; simp; omega
        · simp [Ne.symm hm]
      rw [x_mul_monomial, add_comm (s - Finsupp.single i (1 : ℕ)), hsub]
      simp [MvPolynomial.smul_monomial]

lemma opT_diag_one (c i : ℤ) : opT c i i 1 = (-(fundamentalWeight c i : ℤ) : ℂ) • (1 : Poly) := by
  change opT c i i (MvPolynomial.monomial 0 1) =
    (-(fundamentalWeight c i : ℤ) : ℂ) • MvPolynomial.monomial 0 1
  rw [opT_diag_monomial]
  unfold fundamentalWeight
  split_ifs <;> simp

def Balanced (c : ℤ) (s : ℤ →₀ ℕ) : Prop :=
  (s.support.filter (· ≤ c)).sum (fun m => s m) =
    (s.support.filter (fun m => ¬m ≤ c)).sum (fun m => s m)

lemma balanced_zero (c : ℤ) : Balanced c 0 := by simp [Balanced]

lemma sum_le_add_single (_c k : ℤ) (s : ℤ →₀ ℕ) (P : ℤ → Prop) [DecidablePred P] :
    ((s + Finsupp.single k (1 : ℕ)).support.filter P).sum (fun m => (s + Finsupp.single k (1 : ℕ)) m) =
      (s.support.filter P).sum (fun m => s m) + if P k then 1 else 0 := by
  let S : Finset ℤ := insert k s.support
  have h1 : ((s + Finsupp.single k (1 : ℕ)).support.filter P).sum (fun m => (s + Finsupp.single k (1 : ℕ)) m) =
      (S.filter P).sum (fun m => (s + Finsupp.single k (1 : ℕ)) m) := by
    refine Finset.sum_subset (Finset.filter_subset_filter _ ?_) ?_
    · intro m hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h)))
    · intro m hmS hm
      have hP := (Finset.mem_filter.mp hmS).2
      have hns : m ∉ (s + Finsupp.single k (1 : ℕ)).support := fun hs => hm (Finset.mem_filter.mpr ⟨hs, hP⟩)
      exact Finsupp.notMem_support_iff.mp hns
  have h2 : (s.support.filter P).sum (fun m => s m) = (S.filter P).sum (fun m => s m) := by
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_insert k _)) ?_
    intro m hm hnm
    have hP := (Finset.mem_filter.mp hm).2
    have : m ∉ s.support := fun hs => hnm (Finset.mem_filter.mpr ⟨hs, hP⟩)
    exact Finsupp.notMem_support_iff.mp this
  rw [h1, h2]
  have hadd : ∀ m, (s + Finsupp.single k (1 : ℕ)) m = s m + if k = m then 1 else 0 := fun m => by
    rw [Finsupp.add_apply, Finsupp.single_apply]
  simp only [hadd, Finset.sum_add_distrib, add_right_inj]
  by_cases hP : P k
  · have hk : k ∈ S.filter P := Finset.mem_filter.mpr ⟨Finset.mem_insert_self k _, hP⟩
    rw [Finset.sum_eq_single k (fun m _ hm => if_neg (Ne.symm hm)) (fun h => absurd hk h),
      if_pos rfl, if_pos hP]
  · rw [if_neg hP]
    exact Finset.sum_eq_zero fun m hm =>
      if_neg fun hkm : k = m => hP (hkm.symm ▸ (Finset.mem_filter.mp hm).2)

lemma balanced_add_sub (c i j : ℤ) (s : ℤ →₀ ℕ) (hs : Balanced c s)
    (hi : i ≤ c) (hj : j ≤ c) (hsi : 1 ≤ (s + Finsupp.single j (1 : ℕ)) i) :
    Balanced c (s + Finsupp.single j (1 : ℕ) - Finsupp.single i (1 : ℕ)) := by
  let t : ℤ →₀ ℕ := s + Finsupp.single j (1 : ℕ) - Finsupp.single i (1 : ℕ)
  have ht : t + Finsupp.single i (1 : ℕ) = s + Finsupp.single j (1 : ℕ) := by
    ext m
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply]
    by_cases hm : m = i
    · subst hm; rw [Finsupp.add_apply] at hsi; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hm]; omega
  have hL := congrArg (fun u : ℤ →₀ ℕ => (u.support.filter (· ≤ c)).sum (fun m => u m)) ht
  have hR := congrArg (fun u : ℤ →₀ ℕ => (u.support.filter (fun m => ¬m ≤ c)).sum (fun m => u m)) ht
  rw [sum_le_add_single c, sum_le_add_single c, if_pos hi, if_pos hj] at hL
  rw [sum_le_add_single c, sum_le_add_single c, if_neg (fun h => h hi), if_neg (fun h => h hj)] at hR
  unfold Balanced at hs
  change (t.support.filter (· ≤ c)).sum (fun m => t m) =
    (t.support.filter (fun m => ¬m ≤ c)).sum (fun m => t m)
  dsimp only [t] at hL hR ⊢
  omega

lemma balanced_of_opT (c i j : ℤ) (s : ℤ →₀ ℕ) (hs : Balanced c s) :
    ∃ (t : ℤ →₀ ℕ) (r : ℂ), Balanced c t ∧
      opT c i j (MvPolynomial.monomial s 1) = r • MvPolynomial.monomial t 1 := by
  simp only [opT, opA, opB, LinearMap.comp_apply]
  by_cases hj : j ≤ c <;> by_cases hi : i ≤ c <;> simp only [hj, hi, reduceIte]
  · simp only [LinearMap.neg_apply, map_neg, mulX, delX, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, x_mul_monomial, MvPolynomial.pderiv_monomial]
    let u : ℤ →₀ ℕ := s + Finsupp.single j (1 : ℕ)
    by_cases hui : u i = 0
    · refine ⟨0, 0, balanced_zero c, ?_⟩
      have h0 : ((s + Finsupp.single j (1 : ℕ)) i : ℂ) = 0 := by exact_mod_cast hui
      rw [h0, mul_zero, MvPolynomial.monomial_zero, neg_zero, zero_smul]
    · refine ⟨u - Finsupp.single i (1 : ℕ), -((u i : ℂ)),
        balanced_add_sub c i j s hs hi hj (Nat.pos_of_ne_zero hui), ?_⟩
      dsimp only [u]
      rw [neg_smul, MvPolynomial.smul_monomial, one_mul, smul_eq_mul, mul_one]
  · refine ⟨s + Finsupp.single j (1 : ℕ) + Finsupp.single i (1 : ℕ), -1, ?_, ?_⟩
    · unfold Balanced at hs ⊢
      rw [sum_le_add_single c, sum_le_add_single c, sum_le_add_single c, sum_le_add_single c,
        if_neg hi, if_pos hj, if_pos (fun h => hi h), if_neg (fun h => h hj)]
      omega
    · simp only [LinearMap.neg_apply, map_neg, mulX, LinearMap.mulLeft_apply, x_mul_monomial, neg_one_smul]
  · simp only [delX, Derivation.coeFn_coe, MvPolynomial.pderiv_monomial]
    by_cases hsj : s j = 0
    · exact ⟨0, 0, balanced_zero c, by simp [hsj]⟩
    · by_cases hsi : (s - Finsupp.single j (1 : ℕ)) i = 0
      · exact ⟨0, 0, balanced_zero c, by simp [hsi]⟩
      · let t : ℤ →₀ ℕ := s - Finsupp.single j (1 : ℕ) - Finsupp.single i (1 : ℕ)
        refine ⟨t, ((s - Finsupp.single j (1 : ℕ)) i : ℂ) * (s j : ℂ), ?_, ?_⟩
        · have ht : t + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) = s := by
            ext m; rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply]
            have h1 : 1 ≤ s j := Nat.pos_of_ne_zero hsj
            have h2 : 1 ≤ (s - Finsupp.single j (1 : ℕ)) i := Nat.pos_of_ne_zero hsi
            have hij : i ≠ j := by omega
            by_cases hmi : m = i
            · subst hmi; simp [Ne.symm hij] at h2 ⊢; omega
            · by_cases hmj : m = j
              · subst hmj; simp [Ne.symm hmi]; omega
              · simp [Ne.symm hmi, Ne.symm hmj]
          have hL := congrArg (fun u : ℤ →₀ ℕ => (u.support.filter (· ≤ c)).sum (fun m => u m)) ht
          have hR := congrArg (fun u : ℤ →₀ ℕ => (u.support.filter (fun m => ¬m ≤ c)).sum (fun m => u m)) ht
          rw [sum_le_add_single c, sum_le_add_single c, if_neg hj, if_pos hi] at hL
          rw [sum_le_add_single c, sum_le_add_single c, if_pos (fun h => hj h), if_neg (fun h => h hi)] at hR
          unfold Balanced at hs ⊢; omega
        · simp [t, MvPolynomial.smul_monomial, mul_comm]
  · simp only [mulX, delX, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
      MvPolynomial.pderiv_monomial]
    by_cases hsj : s j = 0
    · exact ⟨0, 0, balanced_zero c, by simp [hsj]⟩
    · let t : ℤ →₀ ℕ := s - Finsupp.single j (1 : ℕ) + Finsupp.single i (1 : ℕ)
      refine ⟨t, (s j : ℂ), ?_, ?_⟩
      · have ht : (s - Finsupp.single j (1 : ℕ)) + Finsupp.single j (1 : ℕ) = s := by
          ext m; by_cases hm : m = j
          · subst hm; have := Nat.pos_of_ne_zero hsj; simp; omega
          · simp [Ne.symm hm]
        have hL1 := congrArg (fun u : ℤ →₀ ℕ => (u.support.filter (· ≤ c)).sum (fun m => u m)) ht
        have hR1 := congrArg (fun u : ℤ →₀ ℕ => (u.support.filter (fun m => ¬m ≤ c)).sum (fun m => u m)) ht
        rw [sum_le_add_single c, if_neg hj] at hL1
        rw [sum_le_add_single c, if_pos (fun h => hj h)] at hR1
        unfold Balanced at hs ⊢
        simp only [t, sum_le_add_single c, if_neg hi, if_pos (fun h => hi h)]
        omega
      · simp [t, x_mul_monomial, MvPolynomial.smul_monomial, add_comm]

/-! ### Section 3: Irreducible highest-weight module `L(-ω_1 - ω_2)` -/

def targetWt (j : ℤ) : ℤ := -(fundamentalWeight 1 j + fundamentalWeight 2 j)

lemma targetWt_antiDominant : IsAntiDominantWeight targetWt := by
  refine ⟨Finsupp.single 1 1 + Finsupp.single 2 1, fun j => ?_⟩
  have hsupp : (Finsupp.single (1 : ℤ) (1 : ℕ) + Finsupp.single 2 1).support = {1, 2} := by
    ext i; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert,
      Finset.mem_singleton, Finsupp.single_apply]
    by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> simp [h1, h2, eq_comm]
  rw [hsupp, Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
  simp [targetWt]

abbrev BigMod := FockMod 1 ⊗[ℂ] FockMod 2

noncomputable def basisVec (s t : ℤ →₀ ℕ) : BigMod :=
  (⟨MvPolynomial.monomial s 1⟩ : FockMod 1) ⊗ₜ[ℂ] (⟨MvPolynomial.monomial t 1⟩ : FockMod 2)

noncomputable def hwBig : BigMod := basisVec 0 0

noncomputable def evZero : BigMod →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    (((MvPolynomial.lcoeff ℂ (0 : ℤ →₀ ℕ)).comp (FockMod.linEquiv 1).toLinearMap).smulRight
      ((MvPolynomial.lcoeff ℂ (0 : ℤ →₀ ℕ)).comp (FockMod.linEquiv 2).toLinearMap))

lemma evZero_basisVec (s t : ℤ →₀ ℕ) :
    evZero (basisVec s t) = if s = 0 ∧ t = 0 then 1 else 0 := by
  change (MvPolynomial.coeff 0 (MvPolynomial.monomial s (1 : ℂ))) *
    (MvPolynomial.coeff 0 (MvPolynomial.monomial t (1 : ℂ))) = _
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht]

lemma poly_annihilate {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule glInfty M] [LieModule ℂ glInfty M]
    (g : glInfty) (K : LieSubmodule ℂ glInfty M) {w n : M} (L : List ℤ) {e0 : ℤ}
    (hsum : w - n ∈ K) (hw : ⁅g, w⁆ = (e0 : ℂ) • w) (hL : ∀ e ∈ L, e < e0)
    (hn : n ∈ ⨆ e ∈ L, LinearMap.ker (LieModule.toEnd ℂ glInfty M g - (e : ℂ) • LinearMap.id)) :
    w ∈ K := by
  let T : Module.End ℂ M := LieModule.toEnd ℂ glInfty M g
  let op : ℤ → Module.End ℂ M := fun e => T - (e : ℂ) • LinearMap.id
  have hcomm : ∀ a b : ℤ, (op a).comp (op b) = (op b).comp (op a) := fun a b => by
    apply LinearMap.ext; intro x
    simp only [op, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm]
    abel
  let prodOp : List ℤ → Module.End ℂ M := fun l => l.foldr (fun e acc => (op e).comp acc) LinearMap.id
  have hPK : ∀ (l : List ℤ), ∀ u ∈ K, prodOp l u ∈ K := by
    intro l; induction l with
    | nil => intro u hu; exact hu
    | cons a l ih =>
      intro u hu
      have h1 : prodOp l u ∈ K := ih u hu
      exact K.sub_mem (K.lie_mem h1) (K.smul_mem (a : ℂ) h1)
  have hker : ∀ (l : List ℤ) {e : ℤ}, e ∈ l → ∀ x, op e x = 0 → prodOp l x = 0 := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
      intro e he x hx
      rcases List.mem_cons.mp he with rfl | hel
      · have hswap : ∀ (m : List ℤ), (op e).comp (prodOp m) = (prodOp m).comp (op e) := by
          intro m; induction m with
          | nil => rfl
          | cons b m ihm =>
            change (op e).comp ((op b).comp (prodOp m)) = (op b).comp ((prodOp m).comp (op e))
            rw [← LinearMap.comp_assoc, hcomm e b, LinearMap.comp_assoc, ihm]
        change ((op e).comp (prodOp l)) x = 0
        rw [hswap l, LinearMap.comp_apply, hx, map_zero]
      · change op a (prodOp l x) = 0
        rw [ih hel x hx, map_zero]
  have hPn : prodOp L n = 0 := by
    have hle : (⨆ e ∈ L, LinearMap.ker (op e)) ≤ LinearMap.ker (prodOp L) :=
      iSup₂_le fun e he x hx => hker L he x hx
    exact hle hn
  have hPw : ∀ (l : List ℤ), prodOp l w = ((l.map fun e : ℤ => (e0 : ℂ) - (e : ℂ)).prod) • w := by
    intro l; induction l with
    | nil => simp [prodOp]
    | cons a l ih =>
      change op a (prodOp l w) = _
      rw [ih, map_smul, List.map_cons, List.prod_cons]
      have haw : op a w = ((e0 : ℂ) - (a : ℂ)) • w := by
        simp [op, T, hw, sub_smul]
      rw [haw, smul_smul, mul_comm]
  have hmem : prodOp L (w - n) ∈ K := hPK L (w - n) hsum
  rw [map_sub, hPn, sub_zero, hPw L] at hmem
  have hne : (L.map fun e : ℤ => (e0 : ℂ) - (e : ℂ)).prod ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    rcases List.mem_map.mp h0 with ⟨e, he, heq⟩
    exact (sub_ne_zero.mpr (by exact_mod_cast (hL e he).ne')) heq
  have := K.smul_mem ((L.map fun e : ℤ => (e0 : ℂ) - (e : ℂ)).prod)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

noncomputable def balSpan : Submodule ℂ BigMod :=
  Submodule.span ℂ {u | ∃ s t : ℤ →₀ ℕ, Balanced 1 s ∧ Balanced 2 t ∧ u = basisVec s t}

noncomputable def hwSub : LieSubmodule ℂ glInfty BigMod :=
  LieSubmodule.lieSpan ℂ glInfty {hwBig}

lemma hwSub_le_balSpan : (hwSub : Submodule ℂ BigMod) ≤ balSpan := by
  have hclosed : ∀ x : glInfty, ∀ u ∈ balSpan, ⁅x, u⁆ ∈ balSpan := by
    have hunit : ∀ p : ℤ × ℤ, ∀ u ∈ balSpan, ⁅matrixUnit p.1 p.2, u⁆ ∈ balSpan := by
      rintro ⟨i, j⟩ u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨s, t, hs, ht, rfl⟩
        rw [basisVec, TensorProduct.LieModule.lie_tmul_right]
        rcases balanced_of_opT 1 i j s hs with ⟨s', r1, hs', h1⟩
        rcases balanced_of_opT 2 i j t ht with ⟨t', r2, ht', h2⟩
        have hl : (⁅matrixUnit i j, (⟨MvPolynomial.monomial s 1⟩ : FockMod 1)⁆ : FockMod 1) =
            r1 • ⟨MvPolynomial.monomial s' 1⟩ :=
          (FockMod.equiv 1).injective ((FockMod.lie_matrixUnit_val 1 i j _).trans h1)
        have hr : (⁅matrixUnit i j, (⟨MvPolynomial.monomial t 1⟩ : FockMod 2)⁆ : FockMod 2) =
            r2 • ⟨MvPolynomial.monomial t' 1⟩ :=
          (FockMod.equiv 2).injective ((FockMod.lie_matrixUnit_val 2 i j _).trans h2)
        rw [hl, hr, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        exact balSpan.add_mem
          (balSpan.smul_mem r1 (Submodule.subset_span ⟨s', t, hs', ht, rfl⟩))
          (balSpan.smul_mem r2 (Submodule.subset_span ⟨s, t', hs, ht', rfl⟩))
      · simp
      · intro a b _ _ ha hb; rw [lie_add]; exact balSpan.add_mem ha hb
      · intro r a _ ha; rw [lie_smul]; exact balSpan.smul_mem r ha
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range fun p : ℤ × ℤ => matrixUnit p.1 p.2) := by
      rw [span_matrixUnit_eq_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨p, rfl⟩ u hu; exact hunit p u hu
    · intro u _; simp
    · intro a b _ _ ha hb u hu; rw [add_lie]; exact balSpan.add_mem (ha u hu) (hb u hu)
    · intro r a _ ha u hu; rw [smul_lie]; exact balSpan.smul_mem r (ha u hu)
  let L : LieSubmodule ℂ glInfty BigMod :=
    { balSpan with lie_mem := fun {x u} hu => hclosed x u hu }
  change hwSub ≤ L
  refine LieSubmodule.lieSpan_le.mpr ?_
  rintro _ rfl
  exact Submodule.subset_span ⟨0, 0, balanced_zero 1, balanced_zero 2, rfl⟩

lemma grade_basisVec (a : ℤ) (ha : a ≤ 1) (s t : ℤ →₀ ℕ)
    (hs : Balanced 1 s) (ht : Balanced 2 t)
    (hsa : ∀ m ∈ s.support, a ≤ m) (hta : ∀ m ∈ t.support, a ≤ m) :
    let g : glInfty := (∑ m ∈ Finset.Icc a 1, matrixUnit m m) +
      (∑ m ∈ Finset.Icc a 2, matrixUnit m m)
    let e0 : ℤ := -(3 * (2 - a) + (3 - a))
    ∃ e : ℤ, ⁅g, basisVec s t⁆ = (e : ℂ) • basisVec s t ∧
      (s = 0 ∧ t = 0 → e = e0) ∧ (¬(s = 0 ∧ t = 0) → e < e0) := by
  intro g e0
  have hdiag : ∀ m : ℤ, ⁅matrixUnit m m, basisVec s t⁆ =
      (((if m ≤ 1 then -((s m : ℤ) + 1) else (s m : ℤ)) +
        (if m ≤ 2 then -((t m : ℤ) + 1) else (t m : ℤ)) : ℤ) : ℂ) • basisVec s t := by
    intro m
    rw [basisVec, TensorProduct.LieModule.lie_tmul_right]
    have h1 : (⁅matrixUnit m m, (⟨MvPolynomial.monomial s 1⟩ : FockMod 1)⁆ : FockMod 1) =
        ((if m ≤ 1 then -((s m : ℤ) + 1) else (s m : ℤ) : ℤ) : ℂ) •
          ⟨MvPolynomial.monomial s 1⟩ := by
      apply (FockMod.equiv 1).injective; exact (FockMod.lie_matrixUnit_val 1 m m _).trans (opT_diag_monomial 1 m s)
    have h2 : (⁅matrixUnit m m, (⟨MvPolynomial.monomial t 1⟩ : FockMod 2)⁆ : FockMod 2) =
        ((if m ≤ 2 then -((t m : ℤ) + 1) else (t m : ℤ) : ℤ) : ℂ) •
          ⟨MvPolynomial.monomial t 1⟩ := by
      apply (FockMod.equiv 2).injective; exact (FockMod.lie_matrixUnit_val 2 m m _).trans (opT_diag_monomial 2 m t)
    rw [h1, h2, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]; push_cast; rfl
  let val : ℤ → ℤ := fun m =>
    (if m ≤ 1 then -((s m : ℤ) + 1) else (s m : ℤ)) +
      (if m ≤ 2 then -((t m : ℤ) + 1) else (t m : ℤ))
  refine ⟨(∑ m ∈ Finset.Icc a 1, val m) + (∑ m ∈ Finset.Icc a 2, val m), ?_, ?_, ?_⟩
  · simp only [g, add_lie, sum_lie, hdiag, ← Finset.sum_smul, ← add_smul, val]
    push_cast; rfl
  · rintro ⟨rfl, rfl⟩
    have hc1 : (Finset.Icc a 1).card = (2 - a).toNat := by rw [Int.card_Icc]; rfl
    have hc2 : (Finset.Icc a 2).card = (3 - a).toNat := by rw [Int.card_Icc]; rfl
    have h1 : ∑ m ∈ Finset.Icc a 1, val m = -2 * (2 - a) := by
      have : ∀ m ∈ Finset.Icc a 1, val m = -2 := fun m hm => by
        have := (Finset.mem_Icc.mp hm).2; simp [val, this, (by omega : m ≤ 2)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]; omega
    have h2 : ∑ m ∈ Finset.Icc a 2, val m = -2 * (2 - a) - 1 := by
      have hsplit : Finset.Icc a 2 = insert 2 (Finset.Icc a 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), h1]
      simp [val]; omega
    rw [h1, h2]; dsimp [e0]; omega
  · intro hne
    have hsplit : Finset.Icc a 2 = insert 2 (Finset.Icc a 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hc1 : ((Finset.Icc a 1).card : ℤ) = 2 - a := by rw [Int.card_Icc]; omega
    have hs1 : ∑ m ∈ Finset.Icc a 1, val m =
        -2 * (2 - a) - (∑ m ∈ Finset.Icc a 1, (s m : ℤ)) -
          (∑ m ∈ Finset.Icc a 1, (t m : ℤ)) := by
      have : ∀ m ∈ Finset.Icc a 1, val m = -2 - (s m : ℤ) - (t m : ℤ) := fun m hm => by
        have := (Finset.mem_Icc.mp hm).2; simp [val, this, (by omega : m ≤ 2)]; omega
      rw [Finset.sum_congr rfl this]
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        nsmul_eq_mul, hc1]; ring
    have hv2 : val 2 = (s 2 : ℤ) - (t 2 : ℤ) - 1 := by simp [val]; omega
    rw [hsplit, Finset.sum_insert (by simp), hs1, hv2]
    have hs_eq : ∑ m ∈ Finset.Icc a 1, s m = (s.support.filter (· ≤ 1)).sum (fun m => s m) := by
      symm; refine Finset.sum_subset ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hms, hm1⟩
        exact Finset.mem_Icc.mpr ⟨hsa m hms, hm1⟩
      · intro m _ hm
        by_contra h0
        exact hm (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, (Finset.mem_Icc.mp (by assumption)).2⟩)
    have ht_eq : ∑ m ∈ Finset.Icc a 1, t m + t 2 =
        (t.support.filter (· ≤ 2)).sum (fun m => t m) := by
      have : ∑ m ∈ Finset.Icc a 2, t m = ∑ m ∈ Finset.Icc a 1, t m + t 2 := by
        rw [hsplit, Finset.sum_insert (by simp), add_comm]
      rw [← this]; symm; refine Finset.sum_subset ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmt, hm2⟩
        exact Finset.mem_Icc.mpr ⟨hta m hmt, hm2⟩
      · intro m _ hm
        by_contra h0
        exact hm (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, (Finset.mem_Icc.mp (by assumption)).2⟩)
    have hs2_le : s 2 ≤ ∑ m ∈ Finset.Icc a 1, s m := by
      rw [hs_eq, hs]
      by_cases h2 : s 2 = 0
      · simp [h2]
      · exact Finset.single_le_sum (f := fun k => s k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h2, by omega⟩)
    have hpos : 1 ≤ (∑ m ∈ Finset.Icc a 1, s m) + ((∑ m ∈ Finset.Icc a 1, t m) + t 2) := by
      by_cases hs0 : s = 0
      · have ht0 : t ≠ 0 := fun h => hne ⟨hs0, h⟩
        rcases Finsupp.support_nonempty_iff.mpr ht0 with ⟨m, hm⟩
        have hmpos : 1 ≤ t m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
        rw [ht_eq]
        by_cases hm2 : m ≤ 2
        · have hmem : m ∈ t.support.filter (· ≤ 2) := Finset.mem_filter.mpr ⟨hm, hm2⟩
          have := Finset.single_le_sum (f := fun k => t k) (fun _ _ => Nat.zero_le _) hmem
          omega
        · rw [ht]
          have hmem : m ∈ t.support.filter (fun k => ¬k ≤ 2) := Finset.mem_filter.mpr ⟨hm, hm2⟩
          have := Finset.single_le_sum (f := fun k => t k) (fun _ _ => Nat.zero_le _) hmem
          omega
      · rcases Finsupp.support_nonempty_iff.mpr hs0 with ⟨m, hm⟩
        have hmpos : 1 ≤ s m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
        rw [hs_eq]
        by_cases hm1 : m ≤ 1
        · have hmem : m ∈ s.support.filter (· ≤ 1) := Finset.mem_filter.mpr ⟨hm, hm1⟩
          have := Finset.single_le_sum (f := fun k => s k) (fun _ _ => Nat.zero_le _) hmem
          omega
        · rw [hs]
          have hmem : m ∈ s.support.filter (fun k => ¬k ≤ 1) := Finset.mem_filter.mpr ⟨hm, hm1⟩
          have := Finset.single_le_sum (f := fun k => s k) (fun _ _ => Nat.zero_le _) hmem
          omega
    have hsc : (∑ m ∈ Finset.Icc a 1, (s m : ℤ)) = ((∑ m ∈ Finset.Icc a 1, s m : ℕ) : ℤ) :=
      (Nat.cast_sum _ _).symm
    have htc : (∑ m ∈ Finset.Icc a 1, (t m : ℤ)) = ((∑ m ∈ Finset.Icc a 1, t m : ℕ) : ℤ) :=
      (Nat.cast_sum _ _).symm
    rw [hsc, htc]; dsimp [e0]; omega

noncomputable def hwGen : hwSub := ⟨hwBig, LieSubmodule.subset_lieSpan rfl⟩

lemma evZero_eq_zero_of_notMem (K : LieSubmodule ℂ glInfty hwSub) (hK : hwGen ∉ K)
    (u : hwSub) (hu : u ∈ K) : evZero u.1 = 0 := by
  by_contra hne
  have hbal : u.1 ∈ balSpan := hwSub_le_balSpan u.2
  have hdecomp : ∃ (ι : Type) (I : Finset ι) (c : ι → ℂ) (s t : ι → ℤ →₀ ℕ),
      (∀ r ∈ I, Balanced 1 (s r) ∧ Balanced 2 (t r) ∧ ¬(s r = 0 ∧ t r = 0)) ∧
      u.1 = evZero u.1 • hwBig + ∑ r ∈ I, c r • basisVec (s r) (t r) := by
    have hgen : ∀ v ∈ balSpan, ∃ (I : Finset ((ℤ →₀ ℕ) × (ℤ →₀ ℕ))) (c : (ℤ →₀ ℕ) × (ℤ →₀ ℕ) → ℂ),
        (∀ p ∈ I, Balanced 1 p.1 ∧ Balanced 2 p.2 ∧ ¬(p.1 = 0 ∧ p.2 = 0)) ∧
        v = evZero v • hwBig + ∑ p ∈ I, c p • basisVec p.1 p.2 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨s, t, hs, ht, rfl⟩
        by_cases h0 : s = 0 ∧ t = 0
        · rcases h0 with ⟨rfl, rfl⟩
          exact ⟨∅, 0, by simp, by simp [hwBig, evZero_basisVec]⟩
        · refine ⟨{(s, t)}, fun _ => 1, ?_, ?_⟩
          · intro p hp; rw [Finset.mem_singleton.mp hp]; exact ⟨hs, ht, h0⟩
          · rw [evZero_basisVec, if_neg h0]; simp
      · exact ⟨∅, 0, by simp, by simp⟩
      · rintro x y _ _ ⟨Ix, cx, hIx, hxeq⟩ ⟨Iy, cy, hIy, hyeq⟩
        classical
        refine ⟨Ix ∪ Iy, fun p => (if p ∈ Ix then cx p else 0) + (if p ∈ Iy then cy p else 0),
          fun p hp => (Finset.mem_union.mp hp).elim (hIx p) (hIy p), ?_⟩
        rw [map_add, add_smul]
        simp only [add_smul, Finset.sum_add_distrib]
        have hx' : ∑ p ∈ Ix ∪ Iy, (if p ∈ Ix then cx p else 0) • basisVec p.1 p.2 =
            ∑ p ∈ Ix, cx p • basisVec p.1 p.2 := by
          rw [← Finset.sum_subset (Finset.subset_union_left : Ix ⊆ Ix ∪ Iy) (fun p _ hp => by simp [hp])]
          exact Finset.sum_congr rfl (fun p hp => by simp [hp])
        have hy' : ∑ p ∈ Ix ∪ Iy, (if p ∈ Iy then cy p else 0) • basisVec p.1 p.2 =
            ∑ p ∈ Iy, cy p • basisVec p.1 p.2 := by
          rw [← Finset.sum_subset (Finset.subset_union_right : Iy ⊆ Ix ∪ Iy) (fun p _ hp => by simp [hp])]
          exact Finset.sum_congr rfl (fun p hp => by simp [hp])
        rw [hx', hy']
        conv_lhs => rw [hxeq, hyeq]
        abel
      · rintro r x _ ⟨Ix, cx, hIx, hxeq⟩
        refine ⟨Ix, fun p => r * cx p, hIx, ?_⟩
        rw [map_smul, smul_eq_mul, mul_smul]
        conv_lhs => rw [hxeq]
        rw [smul_add, Finset.smul_sum]
        simp [smul_smul]
    rcases hgen u.1 hbal with ⟨I, c, hI, heq⟩
    exact ⟨_, I, c, Prod.fst, Prod.snd, hI, heq⟩
  rcases hdecomp with ⟨ι, I, c, s, t, hI, heq⟩
  let allIdx : Finset ℤ := insert 1 (I.biUnion fun r => (s r).support ∪ (t r).support)
  have hneIdx : allIdx.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let a : ℤ := allIdx.min' hneIdx
  have ha1 : a ≤ 1 := Finset.min'_le allIdx 1 (Finset.mem_insert_self 1 _)
  let g : glInfty := (∑ m ∈ Finset.Icc a 1, matrixUnit m m) +
    (∑ m ∈ Finset.Icc a 2, matrixUnit m m)
  let e0 : ℤ := -(3 * (2 - a) + (3 - a))
  have heig : ∀ r ∈ I, ∃ e : ℤ, e < e0 ∧ ⁅g, basisVec (s r) (t r)⁆ = (e : ℂ) • basisVec (s r) (t r) := by
    intro r hr
    rcases hI r hr with ⟨hs, ht, hn0⟩
    have hsa : ∀ m ∈ (s r).support, a ≤ m := fun m hm =>
      Finset.min'_le allIdx m (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_union_left _ hm⟩))
    have hta : ∀ m ∈ (t r).support, a ≤ m := fun m hm =>
      Finset.min'_le allIdx m (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_union_right _ hm⟩))
    rcases grade_basisVec a ha1 (s r) (t r) hs ht hsa hta with ⟨e, he, _, hlt⟩
    exact ⟨e, hlt hn0, he⟩
  classical
  let eOf : ι → ℤ := fun r => if hr : r ∈ I then (heig r hr).choose else e0 - 1
  let F : Finset ℤ := I.image eOf
  have hF : ∀ e ∈ F, e < e0 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
    simp only [eOf, dif_pos hr]
    exact (heig r hr).choose_spec.1
  let Kbig : Submodule ℂ BigMod := K.toSubmodule.map hwSub.subtype
  let KbigLie : LieSubmodule ℂ glInfty BigMod :=
    { Kbig with
      lie_mem := fun {x v} hv => by
        rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
        exact Submodule.mem_map.mpr ⟨(⟨⁅x, y.1⁆, hwSub.lie_mem y.2⟩ : hwSub), K.lie_mem hy, rfl⟩ }
  let w : BigMod := evZero u.1 • hwBig
  let n : BigMod := -(∑ r ∈ I, c r • basisVec (s r) (t r))
  have hsum : w - n ∈ KbigLie := by
    have : w - n = u.1 := by dsimp [w, n]; rw [sub_neg_eq_add, ← heq]
    rw [this]; exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩
  have hw : ⁅g, w⁆ = (e0 : ℂ) • w := by
    rcases grade_basisVec a ha1 0 0 (balanced_zero 1) (balanced_zero 2) (by simp) (by simp)
      with ⟨e, he, heq0, _⟩
    rw [heq0 ⟨rfl, rfl⟩] at he
    dsimp [w, hwBig]; rw [lie_smul, he, smul_comm]
  have hn : n ∈ ⨆ e ∈ F, LinearMap.ker
      (LieModule.toEnd ℂ glInfty BigMod g - (e : ℂ) • LinearMap.id) := by
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ (c r) ?_)
    have hmemF : eOf r ∈ F := Finset.mem_image_of_mem eOf hr
    have heqr : ⁅g, basisVec (s r) (t r)⁆ = (eOf r : ℂ) • basisVec (s r) (t r) := by
      simp only [eOf, dif_pos hr]; exact (heig r hr).choose_spec.2
    refine Submodule.mem_iSup_of_mem (eOf r) (Submodule.mem_iSup_of_mem hmemF ?_)
    simp [LinearMap.mem_ker, heqr]
  have hwK : w ∈ KbigLie := poly_annihilate g KbigLie F.toList hsum hw (fun e he => hF e (Finset.mem_toList.mp he)) (by simpa only [Finset.mem_toList] using hn)
  rcases Submodule.mem_map.mp hwK with ⟨y, hy, hyeq⟩
  have hy' : y = evZero u.1 • hwGen := by apply Subtype.ext; exact hyeq
  rw [hy'] at hy
  exact hK (by simpa [smul_smul, inv_mul_cancel₀ hne] using K.smul_mem (evZero u.1)⁻¹ hy)

noncomputable def maxSub : LieSubmodule ℂ glInfty hwSub :=
  sSup {K : LieSubmodule ℂ glInfty hwSub | hwGen ∉ K}

lemma hwGen_notMem_maxSub : hwGen ∉ maxSub := by
  intro hmem
  let kerSub : Submodule ℂ hwSub := LinearMap.ker (evZero.comp hwSub.subtype)
  have hle : (maxSub : Submodule ℂ hwSub) ≤ kerSub := by
    rw [maxSub, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨K, hK, rfl⟩ u hu
    exact evZero_eq_zero_of_notMem K hK u hu
  have h0 : evZero hwBig = 0 := hle hmem
  have h1 : evZero hwBig = 1 := by simp [hwBig, evZero_basisVec]
  exact one_ne_zero (h1.symm.trans h0)

abbrev IrrMod := hwSub ⧸ maxSub

noncomputable def v0 : IrrMod := LieSubmodule.Quotient.mk (N := maxSub) hwGen

lemma v0_ne_zero : v0 ≠ 0 := by
  intro h
  exact hwGen_notMem_maxSub ((LieSubmodule.Quotient.mk_eq_zero (N := maxSub)).mp h)

lemma irrMod_highestWeight : IsHighestWeightRep IrrMod targetWt := by
  refine ⟨v0, v0_ne_zero, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective maxSub.toSubmodule x
    let mkHom := LieSubmodule.Quotient.mk' maxSub
    let P : LieSubmodule ℂ glInfty hwSub :=
      (LieSubmodule.lieSpan ℂ glInfty {v0}).comap mkHom
    have hsub : hwSub ≤
        ({ P.toSubmodule.map hwSub.subtype with
           lie_mem := fun {g w} hw => by
             rcases Submodule.mem_map.mp hw with ⟨y, hy, rfl⟩
             exact Submodule.mem_map.mpr ⟨(⟨⁅g, y.1⁆, hwSub.lie_mem y.2⟩ : hwSub), P.lie_mem hy, rfl⟩ } :
          LieSubmodule ℂ glInfty BigMod) := by
      refine LieSubmodule.lieSpan_le.mpr ?_
      rintro _ rfl
      refine Submodule.mem_map.mpr ⟨hwGen, ?_, rfl⟩
      exact LieSubmodule.subset_lieSpan rfl
    rcases Submodule.mem_map.mp (hsub u.2) with ⟨y, hy, hyeq⟩
    have : y = u := Subtype.ext hyeq
    rw [← this]; exact hy
  · intro i j hij
    change LieSubmodule.Quotient.mk (N := maxSub) ⁅matrixUnit i j, hwGen⁆ = 0
    suffices ⁅matrixUnit i j, hwGen⁆ = 0 by rw [this]; rfl
    apply Subtype.ext
    change ⁅matrixUnit i j, hwBig⁆ = 0
    rw [hwBig, basisVec, TensorProduct.LieModule.lie_tmul_right]
    have h1 : (⁅matrixUnit i j, (⟨1⟩ : FockMod 1)⁆ : FockMod 1) = 0 := by
      apply (FockMod.equiv 1).injective; exact (FockMod.lie_matrixUnit_val 1 i j _).trans (opT_one_of_lt 1 hij)
    have h2 : (⁅matrixUnit i j, (⟨1⟩ : FockMod 2)⁆ : FockMod 2) = 0 := by
      apply (FockMod.equiv 2).injective; exact (FockMod.lie_matrixUnit_val 2 i j _).trans (opT_one_of_lt 2 hij)
    change ⁅matrixUnit i j, (⟨1⟩ : FockMod 1)⁆ ⊗ₜ[ℂ] (⟨1⟩ : FockMod 2) +
      (⟨1⟩ : FockMod 1) ⊗ₜ[ℂ] ⁅matrixUnit i j, (⟨1⟩ : FockMod 2)⁆ = 0
    rw [h1, h2, zero_tmul, tmul_zero, add_zero]
  · intro i
    change LieSubmodule.Quotient.mk (N := maxSub) ⁅matrixUnit i i, hwGen⁆ =
      (targetWt i : ℂ) • LieSubmodule.Quotient.mk (N := maxSub) hwGen
    change (LieSubmodule.Quotient.mk' maxSub) ⁅matrixUnit i i, hwGen⁆ = (targetWt i : ℂ) • (LieSubmodule.Quotient.mk' maxSub) hwGen
    rw [← map_smul]
    congr 1; apply Subtype.ext
    change ⁅matrixUnit i i, (⟨1⟩ : FockMod 1) ⊗ₜ[ℂ] (⟨1⟩ : FockMod 2)⁆ =
      (targetWt i : ℂ) • ((⟨1⟩ : FockMod 1) ⊗ₜ[ℂ] (⟨1⟩ : FockMod 2))
    rw [TensorProduct.LieModule.lie_tmul_right]
    have h1 : (⁅matrixUnit i i, (⟨1⟩ : FockMod 1)⁆ : FockMod 1) =
        (-(fundamentalWeight 1 i : ℤ) : ℂ) • ⟨1⟩ := by
      apply (FockMod.equiv 1).injective; exact (FockMod.lie_matrixUnit_val 1 i i _).trans (opT_diag_one 1 i)
    have h2 : (⁅matrixUnit i i, (⟨1⟩ : FockMod 2)⁆ : FockMod 2) =
        (-(fundamentalWeight 2 i : ℤ) : ℂ) • ⟨1⟩ := by
      apply (FockMod.equiv 2).injective; exact (FockMod.lie_matrixUnit_val 2 i i _).trans (opT_diag_one 2 i)
    rw [h1, h2, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, targetWt]
    congr 1; push_cast; ring

lemma hwSub_eq_top_of_mem (L : LieSubmodule ℂ glInfty hwSub) (h : hwGen ∈ L) : L = ⊤ := by
  rw [eq_top_iff]
  intro u _
  let Lbig : LieSubmodule ℂ glInfty BigMod :=
    { L.toSubmodule.map hwSub.subtype with
      lie_mem := fun {g w} hw => by
        rcases Submodule.mem_map.mp hw with ⟨y, hy, rfl⟩
        exact Submodule.mem_map.mpr ⟨(⟨⁅g, y.1⁆, hwSub.lie_mem y.2⟩ : hwSub), L.lie_mem hy, rfl⟩ }
  have hle : hwSub ≤ Lbig := by
    refine LieSubmodule.lieSpan_le.mpr ?_
    rintro _ rfl; exact Submodule.mem_map.mpr ⟨hwGen, h, rfl⟩
  rcases Submodule.mem_map.mp (hle u.2) with ⟨y, hy, hyeq⟩
  rwa [show u = y from Subtype.ext hyeq.symm]

lemma irrMod_irreducible : IsIrreducibleRep IrrMod := by
  have hnt : Nontrivial (LieSubmodule ℂ glInfty IrrMod) := by
    refine ⟨⟨⊥, ⊤, fun h => v0_ne_zero ?_⟩⟩
    have : v0 ∈ (⊥ : LieSubmodule ℂ glInfty IrrMod) := h.symm ▸ trivial
    exact this
  exact ⟨fun N => by
  · let mkHom := LieSubmodule.Quotient.mk' maxSub
    let L : LieSubmodule ℂ glInfty hwSub := N.comap mkHom
    by_cases h : hwGen ∈ L
    · right
      have htop : L = ⊤ := hwSub_eq_top_of_mem L h
      rw [eq_top_iff]; intro x _
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective maxSub.toSubmodule x
      have : u ∈ L := htop.symm ▸ trivial
      exact this
    · left
      have hle : L ≤ maxSub := le_sSup h
      rw [eq_bot_iff]; intro x hx
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective maxSub.toSubmodule x
      have hu : u ∈ maxSub := hle hx
      exact (LieSubmodule.Quotient.mk_eq_zero (N := maxSub)).mpr hu⟩

/-! ### Section 4: Non-semisimplicity of `L(-ω_1 - ω_2) ⊗ L(-ω_1 - ω_2)` -/

lemma exists_compl_of_isSemisimple {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule glInfty M] [LieModule ℂ glInfty M]
    (hss : IsSemisimpleRep M) (N : LieSubmodule ℂ glInfty M) :
    ∃ K : LieSubmodule ℂ glInfty M, N ⊓ K = ⊥ ∧ N ⊔ K = ⊤ := by
  let S : Set (LieSubmodule ℂ glInfty M) := {K | N ⊓ K = ⊥}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ K ∈ c, K ≤ ub := by
    intro c hc hch
    by_cases hne : c.Nonempty
    · refine ⟨sSup c, ?_, fun K hK => le_sSup hK⟩
      show N ⊓ sSup c = ⊥
      rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxN, hxC⟩
      have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      have hmem : x ∈ (sSup {(K : Submodule ℂ M) | K ∈ c} : Submodule ℂ M) := by
        rwa [← LieSubmodule.sSup_toSubmodule]
      have hdir' : DirectedOn (· ≤ ·) {(K : Submodule ℂ M) | K ∈ c} := by
        rintro _ ⟨K1, h1, rfl⟩ _ ⟨K2, h2, rfl⟩
        rcases hdir K1 h1 K2 h2 with ⟨K3, h3, h13, h23⟩
        exact ⟨K3, ⟨K3, h3, rfl⟩, h13, h23⟩
      have : Nonempty {x : Submodule ℂ M // x ∈ {(K : Submodule ℂ M) | K ∈ c}} :=
        let ⟨K, hK⟩ := hne; ⟨⟨K, K, hK, rfl⟩⟩
      rw [sSup_eq_iSup', Submodule.mem_iSup_of_directed _ hdir'.directed_val] at hmem
      rcases hmem with ⟨⟨_, K, hK, rfl⟩, hxK⟩
      have hbot : N ⊓ K = ⊥ := hc hK
      have : x ∈ (⊥ : LieSubmodule ℂ glInfty M) := hbot ▸ ⟨hxN, hxK⟩
      exact this
    · refine ⟨⊥, by simp [S], fun K hK => absurd ⟨K, hK⟩ hne⟩
  rcases zorn_le₀ S hchain with ⟨K, hK, hmax⟩
  refine ⟨K, hK, ?_⟩
  rw [eq_top_iff, ← hss]
  refine sSup_le fun A hA => ?_
  by_contra hnot
  have hdisj : A ⊓ (N ⊔ K) = ⊥ := by
    rcases hA.le_iff.mp inf_le_left with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hnot
  have hNK : N ⊓ (K ⊔ A) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxN, hxKA⟩
    change x ∈ (K : Submodule ℂ M) ⊔ (A : Submodule ℂ M) at hxKA
    rcases Submodule.mem_sup.mp hxKA with ⟨k, hk, a, ha, rfl⟩
    have haNK : a ∈ N ⊔ K := by
      have hk' : k ∈ (N ⊔ K : LieSubmodule ℂ glInfty M) := (le_sup_right : K ≤ N ⊔ K) hk
      have hka' : k + a ∈ (N ⊔ K : LieSubmodule ℂ glInfty M) := (le_sup_left : N ≤ N ⊔ K) hxN
      have hsub := (N ⊔ K).sub_mem hka' hk'
      rwa [add_sub_cancel_left] at hsub
    have ha0 : a = 0 := by
      have : a ∈ (⊥ : LieSubmodule ℂ glInfty M) := hdisj ▸ ⟨ha, haNK⟩
      exact this
    rw [ha0, add_zero] at hxN ⊢
    have : k ∈ (⊥ : LieSubmodule ℂ glInfty M) := hK ▸ ⟨hxN, hk⟩
    exact this
  have hKA_le : K ⊔ A ≤ K := hmax hNK le_sup_left
  exact hnot (le_trans le_sup_right (le_trans hKA_le le_sup_right))

theorem not_semisimple_of_hw (V : Type) [AddCommGroup V] [Module ℂ V]
    [LieRingModule glInfty V] [LieModule ℂ glInfty V]
    (hhw : IsHighestWeightRep V targetWt) : ¬ IsSemisimpleRep (V ⊗[ℂ] V) := by
  intro hss
  rcases hhw with ⟨v, hv0, _, hv_up, hv_diag⟩
  let e1 : glInfty := matrixUnit 1 2
  let e2 : glInfty := matrixUnit 2 3
  let f1 : glInfty := matrixUnit 2 1
  let f2 : glInfty := matrixUnit 3 2
  have hwt1 : targetWt 1 = -2 := by decide
  have hwt2 : targetWt 2 = -1 := by decide
  have hwt3 : targetWt 3 = 0 := by decide
  have hv_wt : ∀ {u : V} {wt : ℤ → ℤ},
      (∀ m, ⁅matrixUnit m m, u⁆ = (wt m : ℂ) • u) → ∀ i j m : ℤ,
      ⁅matrixUnit m m, ⁅matrixUnit i j, u⁆⁆ =
        ((wt m + (if m = i then 1 else 0) - (if m = j then 1 else 0) : ℤ) : ℂ) •
          ⁅matrixUnit i j, u⁆ := by
    intro u wt hu i j m
    rw [leibniz_lie, matrixUnit_lie, sub_lie, hu, lie_smul]
    have hji : (j = m) ↔ (m = j) := eq_comm
    rw [if_congr hji rfl rfl]
    by_cases hmi : m = i <;> by_cases hmj : m = j
    · subst hmi; subst hmj; simp
    · subst hmi; simp [hmj, add_smul]; abel
    · subst hmj; simp [hmi, sub_smul]; abel
    · simp [hmi, hmj]
  let v2 : V := ⁅f2, v⁆
  let v22 : V := ⁅f2, v2⁆
  let wt2 : ℤ → ℤ := fun m => targetWt m + (if m = 3 then 1 else 0) - (if m = 2 then 1 else 0)
  let wt22 : ℤ → ℤ := fun m => wt2 m + (if m = 3 then 1 else 0) - (if m = 2 then 1 else 0)
  have hv2_d : ∀ m, ⁅matrixUnit m m, v2⁆ = (wt2 m : ℂ) • v2 := hv_wt hv_diag 3 2
  have hv22_d : ∀ m, ⁅matrixUnit m m, v22⁆ = (wt22 m : ℂ) • v22 := hv_wt hv2_d 3 2
  have he2_v : ⁅e2, v⁆ = 0 := hv_up 2 3 (by omega)
  have he1_v : ⁅e1, v⁆ = 0 := hv_up 1 2 (by omega)
  have he2_v2 : ⁅e2, v2⁆ = -v := by
    dsimp [v2, e2, f2]
    rw [leibniz_lie, matrixUnit_lie, he2_v, lie_zero, add_zero]
    simp [sub_lie, hv_diag, hwt2, hwt3]
  have he2_v22 : ⁅e2, v22⁆ = (-4 : ℂ) • v2 := by
    dsimp [v22, e2, f2]
    rw [leibniz_lie, matrixUnit_lie, he2_v2, lie_neg]
    simp only [reduceIte, sub_lie, hv2_d]
    have h2 : wt2 2 = -2 := by simp [wt2, hwt2]
    have h3 : wt2 3 = 1 := by simp [wt2, hwt3]
    rw [h2, h3]; push_cast; change ((-2 : ℂ) • v2 - (1 : ℂ) • v2) + -v2 = (-4 : ℂ) • v2; module
  have hei_v2 : ∀ i : ℤ, i ≠ 2 → ⁅matrixUnit i (i + 1), v2⁆ = 0 := by
    intro i hi
    dsimp [v2, f2]
    rw [leibniz_lie, matrixUnit_lie, hv_up i (i + 1) (by omega), lie_zero, add_zero]
    have h1 : i + 1 ≠ 3 := by omega
    rw [if_neg h1, if_neg hi.symm, sub_zero, zero_lie]
  have hei_v22 : ∀ i : ℤ, i ≠ 2 → ⁅matrixUnit i (i + 1), v22⁆ = 0 := by
    intro i hi
    dsimp [v22, f2]
    rw [leibniz_lie, matrixUnit_lie, hei_v2 i hi, lie_zero, add_zero]
    have h1 : i + 1 ≠ 3 := by omega
    rw [if_neg h1, if_neg hi.symm, sub_zero, zero_lie]
  have he1_v2 : ⁅e1, v2⁆ = 0 := hei_v2 1 (by omega)
  have he1_v22 : ⁅e1, v22⁆ = 0 := hei_v22 1 (by omega)
  have he1_f1v : ⁅e1, ⁅f1, v⁆⁆ = -v := by
    dsimp [e1, f1]
    rw [leibniz_lie, matrixUnit_lie, he1_v, lie_zero, add_zero]
    simp [sub_lie, hv_diag, hwt1, hwt2]; module
  have he1_f1v2 : ⁅e1, ⁅f1, v2⁆⁆ = 0 := by
    dsimp [e1, f1]
    rw [leibniz_lie, matrixUnit_lie, he1_v2, lie_zero, add_zero]
    have h1 : wt2 1 = -2 := by simp [wt2, hwt1]
    have h2 : wt2 2 = -2 := by simp [wt2, hwt2]
    simp [sub_lie, hv2_d, h1, h2]
  have he1_f1v22 : ⁅e1, ⁅f1, v22⁆⁆ = v22 := by
    dsimp [e1, f1]
    rw [leibniz_lie, matrixUnit_lie, he1_v22, lie_zero, add_zero]
    have h1 : wt22 1 = -2 := by simp [wt22, wt2, hwt1]
    have h2 : wt22 2 = -3 := by simp [wt22, wt2, hwt2]
    simp only [reduceIte, sub_lie, hv22_d, h1, h2]
    module
  let W := V ⊗[ℂ] V
  let w : W := v22 ⊗ₜ[ℂ] v - (4 : ℂ) • (v2 ⊗ₜ[ℂ] v2) + v ⊗ₜ[ℂ] v22
  let z : W := ⁅f1, w⁆
  have hz_ne : z ≠ 0 := by
    let E1 := LieModule.toEnd ℂ glInfty V e1
    let E2 := LieModule.toEnd ℂ glInfty V e2
    let L : Module.End ℂ V := E2.comp (E2.comp E1)
    have hLz : L.rTensor V z = (4 : ℂ) • (v ⊗ₜ[ℂ] v) := by
      dsimp [z, w]
      have hL1 : L ⁅f1, v22⁆ = (4 : ℂ) • v := by
        simp [L, E1, E2, he1_f1v22, he2_v22, he2_v2, smul_neg]
      have hL2 : L v22 = 0 := by simp [L, E1, E2, he1_v22]
      have hL3 : L ⁅f1, v2⁆ = 0 := by simp [L, E1, E2, he1_f1v2]
      have hL4 : L v2 = 0 := by simp [L, E1, E2, he1_v2]
      have hL5 : L ⁅f1, v⁆ = 0 := by simp [L, E1, E2, he1_f1v, he2_v]
      have hL6 : L v = 0 := by simp [L, E1, E2, he1_v]
      change (L.rTensor _) ⁅f1, v22 ⊗ₜ[ℂ] v - (4 : ℂ) • (v2 ⊗ₜ[ℂ] v2) + v ⊗ₜ[ℂ] v22⁆ = _
      rw [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right,
        TensorProduct.LieModule.lie_tmul_right, TensorProduct.LieModule.lie_tmul_right]
      simp only [map_add, map_sub, map_smul, LinearMap.rTensor_tmul,
        hL1, hL2, hL3, hL4, hL5, hL6, zero_tmul, add_zero, smul_zero, sub_zero,
        ← TensorProduct.smul_tmul']
    intro hz0
    rw [hz0, map_zero] at hLz
    obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[ℂ] ℂ, φ v ≠ 0 := by
      let S1 : Submodule ℂ V := Submodule.span ℂ {v}
      rcases Submodule.exists_isCompl S1 with ⟨Q, hQ⟩
      let e1 : ℂ ≃ₗ[ℂ] S1 := LinearEquiv.ofBijective
        ((LinearMap.toSpanSingleton ℂ V v).codRestrict S1
          (fun c => Submodule.mem_span_singleton.mpr ⟨c, rfl⟩))
        ⟨fun a b h => smul_left_injective ℂ hv0 (congrArg Subtype.val h),
          fun ⟨_, hy⟩ => let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy; ⟨c, Subtype.ext hc⟩⟩
      refine ⟨e1.symm.toLinearMap.comp (S1.projectionOnto Q hQ), ?_⟩
      have hpv : S1.projectionOnto Q hQ v = e1 1 := by
        have hvS : v ∈ S1 := Submodule.mem_span_singleton_self v
        have := Submodule.projectionOnto_apply_left (p := S1) (q := Q) hQ ⟨v, hvS⟩
        rw [this]; apply Subtype.ext; change v = (1 : ℂ) • v; simp
      simp [hpv]
    have hbil : (TensorProduct.lift (φ.smulRight φ)) ((4 : ℂ) • (v ⊗ₜ[ℂ] v)) = 0 := by
      rw [← hLz, map_zero]
    simp [TensorProduct.lift.tmul, hφ] at hbil
  let wtw : ℤ → ℤ := fun m => targetWt m + wt22 m
  have hw_diag : ∀ m : ℤ, ⁅matrixUnit m m, w⁆ = (wtw m : ℂ) • w := by
    intro m
    change ⁅matrixUnit m m, v22 ⊗ₜ[ℂ] v - (4 : ℂ) • (v2 ⊗ₜ[ℂ] v2) + v ⊗ₜ[ℂ] v22⁆ =
      (wtw m : ℂ) • (v22 ⊗ₜ[ℂ] v - (4 : ℂ) • (v2 ⊗ₜ[ℂ] v2) + v ⊗ₜ[ℂ] v22)
    rw [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right,
      TensorProduct.LieModule.lie_tmul_right, TensorProduct.LieModule.lie_tmul_right,
      hv_diag, hv2_d, hv22_d]
    simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
    have hmid : (wt2 m : ℂ) + (wt2 m : ℂ) = (wtw m : ℂ) := by simp [wtw, wt22, wt2]; ring
    have hleft : (wt22 m : ℂ) + (targetWt m : ℂ) = (wtw m : ℂ) := by simp [wtw, add_comm]
    have hright : (targetWt m : ℂ) + (wt22 m : ℂ) = (wtw m : ℂ) := by simp [wtw]
    rw [hleft, hmid, hright, smul_add, smul_sub, smul_comm (wtw m : ℂ) (4 : ℂ)]
  have hup_from_simple : ∀ u : W, (∀ i : ℤ, ⁅matrixUnit i (i + 1), u⁆ = 0) →
      ∀ i j : ℤ, i < j → ⁅matrixUnit i j, u⁆ = 0 := by
    intro u hsimple i j hij
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j = i + (d + 1) := ⟨(j - i - 1).toNat, by omega⟩
    subst hd
    induction d with
    | zero => simpa using hsimple i
    | succ d ih =>
      have hbr : matrixUnit i (i + (((d + 1 : ℕ) : ℤ) + 1)) =
          ⁅matrixUnit i (i + (d + 1)), matrixUnit (i + (d + 1)) (i + (d + 1) + 1)⁆ := by
        rw [matrixUnit_lie, if_pos rfl, if_neg (by omega), sub_zero]; congr 1; omega
      have hleib : ⁅⁅matrixUnit i (i + (d + 1)), matrixUnit (i + (d + 1)) (i + (d + 1) + 1)⁆, u⁆ =
          ⁅matrixUnit i (i + (d + 1)), ⁅matrixUnit (i + (d + 1)) (i + (d + 1) + 1), u⁆⁆ -
            ⁅matrixUnit (i + (d + 1)) (i + (d + 1) + 1), ⁅matrixUnit i (i + (d + 1)), u⁆⁆ := by
        rw [leibniz_lie]; abel
      have hih : ⁅matrixUnit i (i + (d + 1)), u⁆ = 0 := ih (by omega)
      have hs1 : ⁅matrixUnit (i + (d + 1)) (i + (d + 1) + 1), u⁆ = 0 := hsimple (i + (d + 1))
      rw [hbr, hleib, hs1, hih, lie_zero, lie_zero, sub_self]
  have hw_up : ∀ i j : ℤ, i < j → ⁅matrixUnit i j, w⁆ = 0 := by
    refine hup_from_simple w fun i => ?_
    by_cases hi : i = 2
    · subst hi
      change ⁅e2, v22 ⊗ₜ[ℂ] v - (4 : ℂ) • (v2 ⊗ₜ[ℂ] v2) + v ⊗ₜ[ℂ] v22⁆ = 0
      rw [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right,
        TensorProduct.LieModule.lie_tmul_right, TensorProduct.LieModule.lie_tmul_right,
        he2_v22, he2_v2, he2_v]
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, neg_tmul, tmul_neg,
        zero_tmul, tmul_zero, add_zero, zero_add, smul_add, smul_neg, neg_smul]
      module
    · change ⁅matrixUnit i (i + 1), v22 ⊗ₜ[ℂ] v - (4 : ℂ) • (v2 ⊗ₜ[ℂ] v2) + v ⊗ₜ[ℂ] v22⁆ = 0
      rw [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right,
        TensorProduct.LieModule.lie_tmul_right, TensorProduct.LieModule.lie_tmul_right,
        hei_v2 i hi, hei_v22 i hi, hv_up i (i + 1) (by omega)]
      simp
  have hz_up : ∀ i j : ℤ, i < j → ⁅matrixUnit i j, z⁆ = 0 := by
    refine hup_from_simple z fun i => ?_
    dsimp [z, f1]
    rw [leibniz_lie, matrixUnit_lie, hw_up i (i + 1) (by omega), lie_zero, add_zero]
    by_cases hi : i = 1
    · subst hi
      have hw1 : wtw 1 = -4 := by simp [wtw, wt22, wt2, hwt1]
      have hw2 : wtw 2 = -4 := by simp [wtw, wt22, wt2, hwt2]
      simp [sub_lie, hw_diag, hw1, hw2]
    · rw [if_neg (by omega : i + 1 ≠ 2), if_neg (Ne.symm hi), sub_zero, zero_lie]
  let wtz : ℤ → ℤ := fun m => wtw m + (if m = 2 then 1 else 0) - (if m = 1 then 1 else 0)
  have hz_diag : ∀ m : ℤ, ⁅matrixUnit m m, z⁆ = (wtz m : ℂ) • z := by
    intro m
    dsimp [z, f1]
    rw [leibniz_lie, matrixUnit_lie, sub_lie, hw_diag, lie_smul]
    dsimp only [wtz]
    have h1m : (1 = m) ↔ (m = 1) := eq_comm
    rw [if_congr h1m rfl rfl]
    by_cases h1 : m = 2 <;> by_cases h2 : m = 1
    · omega
    · subst h1; simp [add_smul]; abel
    · subst h2; simp [sub_smul]; abel
    · simp [h1, h2]
  -- Weight grading strictly below `w` along partial sums `∑_{m=a}^1 E_{m,m}`
  let lowerSeq : ℕ → Set W :=
    Nat.rec {z} fun _ S => {u | ∃ (i j : ℤ) (_ : j < i) (y : W), y ∈ S ∧ u = ⁅matrixUnit i j, y⁆}
  let U0 : Submodule ℂ W := Submodule.span ℂ (⋃ d : ℕ, lowerSeq d)
  have hstepU : ∀ i j : ℤ, j < i → ∀ u ∈ U0, ⁅matrixUnit i j, u⁆ ∈ U0 := by
    intro i j hij u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro y hy
      rcases Set.mem_iUnion.mp hy with ⟨d, hd⟩
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨d + 1, i, j, hij, y, hd, rfl⟩)
    · simp
    · intro a b _ _ ha hb; rw [lie_add]; exact U0.add_mem ha hb
    · intro r a _ ha; rw [lie_smul]; exact U0.smul_mem r ha
  have hseq_closed : ∀ (d : ℕ), ∀ y ∈ lowerSeq d, ∀ p q : ℤ, ⁅matrixUnit p q, y⁆ ∈ U0 := by
    intro d
    induction d with
    | zero =>
      rintro _ rfl p q
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · rw [hz_up p q hpq]; exact U0.zero_mem
      · rw [hz_diag p]; exact U0.smul_mem _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, rfl⟩))
      · exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨1, p, q, hqp, z, rfl, rfl⟩)
    | succ d ih =>
      rintro _ ⟨i, j, hij, y, hy, rfl⟩ p q
      by_cases hqp : q < p
      · exact hstepU p q hqp _ (Submodule.subset_span
          (Set.mem_iUnion.mpr ⟨d + 1, i, j, hij, y, hy, rfl⟩))
      · rw [leibniz_lie, matrixUnit_lie, sub_lie]
        refine U0.add_mem (U0.sub_mem ?_ ?_) (hstepU i j hij _ (ih y hy p q))
        · split_ifs
          · exact ih y hy p j
          · rw [zero_lie]; exact U0.zero_mem
        · split_ifs
          · exact ih y hy i q
          · rw [zero_lie]; exact U0.zero_mem
  have hU0_lie : ∀ x : glInfty, ∀ u ∈ U0, ⁅x, u⁆ ∈ U0 := by
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range fun p : ℤ × ℤ => matrixUnit p.1 p.2) := by
      rw [span_matrixUnit_eq_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨p, q⟩, rfl⟩ u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro y hy; rcases Set.mem_iUnion.mp hy with ⟨d, hd⟩; exact hseq_closed d y hd p q
      · simp
      · intro a b _ _ ha hb; rw [lie_add]; exact U0.add_mem ha hb
      · intro r a _ ha; rw [lie_smul]; exact U0.smul_mem r ha
    · intro u _; simp
    · intro a b _ _ ha hb u hu; rw [add_lie]; exact U0.add_mem (ha u hu) (hb u hu)
    · intro r a _ ha u hu; rw [smul_lie]; exact U0.smul_mem r (ha u hu)
  let N : LieSubmodule ℂ glInfty W :=
    { U0 with lie_mem := fun {x u} hu => hU0_lie x u hu }
  have hzN : z ∈ N := Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, rfl⟩)
  let BelowW : (ℤ → ℤ) → Prop := fun ν =>
    (∃ b : ℤ, b ≤ 1 ∧ ∀ m < b, ν m = -4) ∧
      ∀ a : ℤ, a ≤ 1 → (∀ m < a, ν m = -4) →
        ∑ m ∈ Finset.Icc a 1, ν m < -4 * (2 - a)
  have hseq_wt : ∀ (d : ℕ), ∀ y ∈ lowerSeq d,
      ∃ ν : ℤ → ℤ, BelowW ν ∧ ∀ m : ℤ, ⁅matrixUnit m m, y⁆ = (ν m : ℂ) • y := by
    intro d
    induction d with
    | zero =>
      rintro _ rfl
      refine ⟨wtz, ⟨⟨1, le_rfl, fun m hm => ?_⟩, fun a ha _ => ?_⟩, hz_diag⟩
      · have htm : targetWt m = -2 := by
          simp [targetWt, fundamentalWeight, hm.le, (by omega : m ≤ 2)]
        have hm1 : m ≠ 1 := by omega
        have hm2 : m ≠ 2 := by omega
        have hm3 : m ≠ 3 := by omega
        simp [wtz, wtw, wt22, wt2, htm, hm1, hm2, hm3]
      · have hsplit : Finset.Icc a 1 = insert 1 (Finset.Ico a 1) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 : wtz 1 = -5 := by simp [wtz, wtw, wt22, wt2, hwt1]
        have hrest : ∀ m ∈ Finset.Ico a 1, wtz m = -4 := fun m hm => by
          have hm1 := (Finset.mem_Ico.mp hm).2
          have htm : targetWt m = -2 := by
            simp [targetWt, fundamentalWeight, hm1.le, (by omega : m ≤ 2)]
          have h1' : m ≠ 1 := by omega
          have h2' : m ≠ 2 := by omega
          have h3' : m ≠ 3 := by omega
          simp [wtz, wtw, wt22, wt2, htm, h1', h2', h3']
        have hcard : ((Finset.Ico a 1).card : ℤ) = 1 - a := by rw [Int.card_Ico]; omega
        rw [h1, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard]; omega
    | succ d ih =>
      rintro _ ⟨i, j, hij, y, hy, rfl⟩
      rcases ih y hy with ⟨ν, ⟨⟨b, hb1, hb⟩, hlt⟩, hν⟩
      let ν' : ℤ → ℤ := fun m => ν m + (if m = i then 1 else 0) - (if m = j then 1 else 0)
      refine ⟨ν', ⟨⟨min b j, le_trans (min_le_left _ _) hb1, fun m hm => ?_⟩, fun a ha hma => ?_⟩, ?_⟩
      · have hmb : m < b := lt_of_lt_of_le hm (min_le_left _ _)
        have hmj : m < j := lt_of_lt_of_le hm (min_le_right _ _)
        simp [ν', hb m hmb, hmj.ne, (lt_trans hmj hij).ne]
      · let a0 : ℤ := min a (min b j)
        have ha0_1 : a0 ≤ 1 := le_trans (min_le_left _ _) ha
        have ha0_a : a0 ≤ a := min_le_left _ _
        have ha0_b : ∀ m < a0, ν m = -4 := fun m hm =>
          hb m (lt_of_lt_of_le hm (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hsum_nu : ∑ m ∈ Finset.Icc a0 1, ν m < -4 * (2 - a0) := hlt a0 ha0_1 ha0_b
        have hdelta : ∑ m ∈ Finset.Icc a0 1, ν' m ≤ ∑ m ∈ Finset.Icc a0 1, ν m := by
          have hsub : ∀ m, ν' m = ν m + ((if m = i then (1 : ℤ) else 0) - (if m = j then 1 else 0)) :=
            fun m => by dsimp [ν']; omega
          simp_rw [hsub]
          rw [Finset.sum_add_distrib]
          have hsc : ∑ m ∈ Finset.Icc a0 1,
              ((if m = i then (1 : ℤ) else 0) - (if m = j then 1 else 0)) ≤ 0 := by
            rw [Finset.sum_sub_distrib]
            have hi_s : ∑ m ∈ Finset.Icc a0 1, (if m = i then (1 : ℤ) else 0) =
                if i ∈ Finset.Icc a0 1 then 1 else 0 := by simp
            have hj_s : ∑ m ∈ Finset.Icc a0 1, (if m = j then (1 : ℤ) else 0) =
                if j ∈ Finset.Icc a0 1 then 1 else 0 := by simp
            rw [hi_s, hj_s]
            have hja0 : a0 ≤ j := le_trans (min_le_right _ _) (min_le_right _ _)
            by_cases hi1 : i ≤ 1
            · rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, hi1⟩),
                if_pos (Finset.mem_Icc.mpr ⟨hja0, by omega⟩)]; omega
            · rw [if_neg (fun h => hi1 (Finset.mem_Icc.mp h).2)]
              split_ifs <;> omega
          omega
        have hsplit : Finset.Icc a0 1 = Finset.Ico a0 a ∪ Finset.Icc a 1 := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Ico a0 a) (Finset.Icc a 1) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          exact not_lt.mpr (Finset.mem_Icc.mp h2).1 (Finset.mem_Ico.mp h1).2
        have hpref : ∑ m ∈ Finset.Ico a0 a, ν' m = -4 * (a - a0) := by
          have : ∀ m ∈ Finset.Ico a0 a, ν' m = -4 := fun m hm => hma m (Finset.mem_Ico.mp hm).2
          have hc : ((Finset.Ico a0 a).card : ℤ) = a - a0 := by rw [Int.card_Ico]; omega
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hc]; ring
        have hsum_split : ∑ m ∈ Finset.Icc a0 1, ν' m =
            -4 * (a - a0) + ∑ m ∈ Finset.Icc a 1, ν' m := by
          rw [hsplit, Finset.sum_union hdisj, hpref]
        linarith
      · intro m
        rw [leibniz_lie, matrixUnit_lie, sub_lie, hν, lie_smul]
        dsimp only [ν']
        have hji : (j = m) ↔ (m = j) := eq_comm
        rw [if_congr hji rfl rfl]
        by_cases hmi : m = i <;> by_cases hmj : m = j
        · subst hmi; subst hmj; simp
        · subst hmi; simp [hmj, add_smul]; abel
        · subst hmj; simp [hmi, sub_smul]; abel
        · simp [hmi, hmj]
  rcases exists_compl_of_isSemisimple hss N with ⟨K, hNK, htop⟩
  have hw_top : w ∈ (N ⊔ K : LieSubmodule ℂ glInfty W) := htop.symm ▸ trivial
  rcases Submodule.mem_sup.mp hw_top with ⟨n, hnN, k, hkK, hnk⟩
  have hsum : w - n ∈ K := by
    have : w - n = k := by rw [← hnk]; abel
    rwa [this]
  have hn_span : ∃ (ι : Type) (I : Finset ι) (u : ι → W) (ν : ι → ℤ → ℤ),
      (∀ r ∈ I, BelowW (ν r) ∧ ∀ m, ⁅matrixUnit m m, u r⁆ = (ν r m : ℂ) • u r) ∧
      n = ∑ r ∈ I, u r := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hnN
    · intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨d, hd⟩
      rcases hseq_wt d y hd with ⟨ν, hB, hν⟩
      exact ⟨Unit, {()}, fun _ => y, fun _ => ν, fun _ _ => ⟨hB, hν⟩, by simp⟩
    · exact ⟨Empty, ∅, Empty.elim, Empty.elim, by simp, by simp⟩
    · rintro x y _ _ ⟨ι1, I1, u1, ν1, h1, rfl⟩ ⟨ι2, I2, u2, ν2, h2, rfl⟩
      refine ⟨ι1 ⊕ ι2, I1.disjSum I2, Sum.elim u1 u2, Sum.elim ν1 ν2, ?_, by simp⟩
      rintro (r | r) hr
      · exact h1 r (Finset.mem_disjSum.mp hr |>.resolve_right (by simp) |> fun ⟨a, ha, heq⟩ => Sum.inl.inj heq ▸ ha)
      · exact h2 r (Finset.mem_disjSum.mp hr |>.resolve_left (by simp) |> fun ⟨a, ha, heq⟩ => Sum.inr.inj heq ▸ ha)
    · rintro c x _ ⟨ι1, I1, u1, ν1, h1, rfl⟩
      refine ⟨ι1, I1, fun r => c • u1 r, ν1, fun r hr => ⟨(h1 r hr).1, fun m => ?_⟩,
        Finset.smul_sum⟩
      rw [lie_smul, (h1 r hr).2 m, smul_comm]
  rcases hn_span with ⟨ι, I, u, ν, hI, rfl⟩
  classical
  let bOf : ι → ℤ := fun r => if hr : r ∈ I then (hI r hr).1.1.choose else 1
  let Bset : Finset ℤ := insert 1 (I.image bOf)
  let a : ℤ := Bset.min' ⟨1, Finset.mem_insert_self 1 _⟩
  have ha1 : a ≤ 1 := Finset.min'_le Bset 1 (Finset.mem_insert_self 1 _)
  let g : glInfty := ∑ m ∈ Finset.Icc a 1, matrixUnit m m
  let e0 : ℤ := -4 * (2 - a)
  let eOf : ι → ℤ := fun r => ∑ m ∈ Finset.Icc a 1, ν r m
  let F : Finset ℤ := I.image eOf
  have hF : ∀ e ∈ F, e < e0 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
    have hab : a ≤ bOf r := Finset.min'_le Bset (bOf r)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem bOf hr))
    have hspec := (hI r hr).1.1.choose_spec
    have hma : ∀ m < a, ν r m = -4 := fun m hm =>
      hspec.2 m (lt_of_lt_of_le hm (by simpa [bOf, dif_pos hr] using hab))
    exact (hI r hr).1.2 a ha1 hma
  have hw_g : ⁅g, w⁆ = (e0 : ℂ) • w := by
    simp only [g, sum_lie, hw_diag, ← Finset.sum_smul]
    have h4 : ∀ m ∈ Finset.Icc a 1, (wtw m : ℂ) = -4 := fun m hm => by
      have hm1 := (Finset.mem_Icc.mp hm).2
      have htm : targetWt m = -2 := by
        simp [targetWt, fundamentalWeight, hm1, (by omega : m ≤ 2)]
      have : wtw m = -4 := by
        have hm2 : m ≠ 2 := by omega
        have hm3 : m ≠ 3 := by omega
        simp [wtw, wt22, wt2, htm, hm2, hm3]
      exact_mod_cast this
    have hc : ((Finset.Icc a 1).card : ℤ) = 2 - a := by rw [Int.card_Icc]; omega
    rw [Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul]
    congr 1; dsimp [e0]; rw [← hc]; push_cast; ring
  have hn_ker : (∑ r ∈ I, u r) ∈ ⨆ e ∈ F,
      LinearMap.ker (LieModule.toEnd ℂ glInfty W g - (e : ℂ) • LinearMap.id) := by
    refine Submodule.sum_mem _ fun r hr => ?_
    refine Submodule.mem_iSup_of_mem (eOf r)
      (Submodule.mem_iSup_of_mem (Finset.mem_image_of_mem eOf hr) ?_)
    have hug : ⁅g, u r⁆ = (eOf r : ℂ) • u r := by
      simp only [g, eOf, sum_lie, (hI r hr).2, ← Finset.sum_smul, Int.cast_sum]
    simp [LinearMap.mem_ker, hug]
  have hwK : w ∈ K := poly_annihilate g K F.toList hsum hw_g (fun e he => hF e (Finset.mem_toList.mp he)) (by simpa only [Finset.mem_toList] using hn_ker)
  have hzK : z ∈ K := K.lie_mem hwK
  have hz0 : z ∈ (⊥ : LieSubmodule ℂ glInfty W) := hNK ▸ ⟨hzN, hzK⟩
  exact hz_ne hz0

theorem disproof :
    ¬ (∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule glInfty V]
        [LieModule ℂ glInfty V] [AddCommGroup W] [Module ℂ W] [LieRingModule glInfty W]
        [LieModule ℂ glInfty W] (μ ν : ℤ → ℤ),
        IsAntiDominantWeight μ → IsAntiDominantWeight ν →
        IsHighestWeightRep V μ → IsHighestWeightRep W ν →
        IsIrreducibleRep V → IsIrreducibleRep W →
        IsSemisimpleRep (V ⊗[ℂ] W)) := by
  intro h
  exact not_semisimple_of_hw IrrMod irrMod_highestWeight
    (h IrrMod IrrMod targetWt targetWt targetWt_antiDominant targetWt_antiDominant
      irrMod_highestWeight irrMod_highestWeight irrMod_irreducible irrMod_irreducible)

end Mo301197

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301197.main) :=
  Mo301197.disproof
