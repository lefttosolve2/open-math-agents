import OMAStatements.S_mo_267274

-- Reduction of mo-267274 via the centralizer of the normal infinite cyclic subgroup.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_267274_R1

open OMA.S_mo_267274 (rationalCD)

/-- The dimension drop for central infinite cyclic subgroups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], rationalCD G < ⊤ →
    ∀ (N : Subgroup G) [N.Normal], N ≤ Subgroup.center G →
      Nonempty (N ≃* Multiplicative ℤ) → rationalCD (G ⧸ N) < rationalCD G

/-- Rational cohomological dimension is invariant under finite-index embeddings. -/
def H2 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] (f : A →* B),
    Function.Injective f → f.range.FiniteIndex → rationalCD A = rationalCD B

private theorem finite_cyclic_automorphisms {A : Type} [Group A]
    (e : A ≃* Multiplicative ℤ) : Finite (MulAut A) := by
  have eval_int (f : AddAut ℤ) (n : ℤ) : f n = n * f 1 := by
    simpa [zsmul_eq_mul] using (map_zsmul f n (1 : ℤ))
  let evaluation (f : AddAut ℤ) : ℤˣ :=
    have h : f.symm 1 * f 1 = 1 := by
      rw [← eval_int f, f.apply_symm_apply]
    ⟨f 1, f.symm 1, by rwa [mul_comm], h⟩
  have : Finite (AddAut ℤ) := Finite.of_injective evaluation fun f g h ↦ by
    have heval : f 1 = g 1 := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h
    exact AddEquiv.ext fun n ↦ (eval_int f n).trans
      ((congrArg (n * ·) heval).trans (eval_int g n).symm)
  have : Finite (MulAut (Multiplicative ℤ)) :=
    Finite.of_injective (MulAutMultiplicative ℤ) (MulAutMultiplicative ℤ).injective
  exact Finite.of_injective (MulAut.congr e) (MulAut.congr e).injective

theorem main : H1 → H2 → type_of% @OMA.S_mo_267274.main := by
  intro centralDrop finiteIndexCD G _ hG N _ ⟨e⟩
  have : Finite (MulAut N) := finite_cyclic_automorphisms e
  let C : Subgroup G := (MulAut.conjNormal (H := N)).ker
  have : C.FiniteIndex := Subgroup.finiteIndex_ker _
  have hNC : N ≤ C := by
    intro x hx
    change MulAut.conjNormal (H := N) x = 1
    ext y
    rw [MulAut.conjNormal_apply, MulAut.one_apply]
    have comm : x * (y : G) = (y : G) * x := by
      have hn : Commute (⟨x, hx⟩ : N) y := e.injective (by
        simp only [map_mul, mul_comm])
      exact congrArg Subtype.val hn.eq
    change x * (y : G) * x⁻¹ = (y : G)
    rw [comm, mul_assoc, mul_inv_cancel, mul_one]
  let M := N.subgroupOf C
  have hM : M ≤ Subgroup.center C := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    have hy : MulAut.conjNormal (H := N) y = 1 := y.property
    have hc : (y : G) * (x : G) * (y : G)⁻¹ = x := by
      simpa only [MulAut.conjNormal_apply, MulAut.one_apply] using
        congrArg (fun f : MulAut N ↦ ((f ⟨(x : G), hx⟩ : N) : G)) hy
    have hh := congrArg (fun g : G ↦ g * (y : G)) hc
    simpa only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel, mul_one] using hh
  let q : C →* G ⧸ N := (QuotientGroup.mk' N).comp C.subtype
  have hqker : M = q.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff x.val).symm
  let j : C ⧸ M →* G ⧸ N :=
    (QuotientGroup.kerLift q).comp (QuotientGroup.quotientMulEquivOfEq hqker).toMonoidHom
  have hj : Function.Injective j :=
    (QuotientGroup.kerLift_injective q).comp (QuotientGroup.quotientMulEquivOfEq hqker).injective
  have hrange : j.range = C.map (QuotientGroup.mk' N) := by
    have hcomp : j.comp (QuotientGroup.mk' M) = q := by
      ext x
      rfl
    calc
      j.range = (j.comp (QuotientGroup.mk' M)).range := by
        rw [MonoidHom.range_comp j (QuotientGroup.mk' M),
          MonoidHom.range_eq_top_of_surjective (QuotientGroup.mk' M) QuotientGroup.mk_surjective,
          ← MonoidHom.range_eq_map]
      _ = q.range := congrArg MonoidHom.range hcomp
      _ = C.map (QuotientGroup.mk' N) := by
        rw [show q = (QuotientGroup.mk' N).comp C.subtype from rfl,
          MonoidHom.range_comp, Subgroup.range_subtype]
  have hjIndex : j.range.FiniteIndex := by
    rw [hrange]
    exact ⟨ne_zero_of_dvd_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := C))
      (C.index_map_dvd QuotientGroup.mk_surjective)⟩
  have heq := finiteIndexCD C G C.subtype C.subtype_injective
    (by simpa only [Subgroup.range_subtype] using (inferInstance : C.FiniteIndex))
  have hquot := finiteIndexCD (C ⧸ M) (G ⧸ N) j hj hjIndex
  rw [← heq, ← hquot]
  exact centralDrop C (heq ▸ hG) M hM ⟨(Subgroup.subgroupOfEquivOfLe hNC).trans e⟩

end OMA.R_mo_267274_R1
