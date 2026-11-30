import OMAStatements.S_mo_440759

namespace OMA.P_mo_440759

private structure A : Type where
  c : ZMod 2
  x : ZMod 2
  y : ZMod 2
  xy : ZMod 2

private lemma A.ext {a b : A} (hc : a.c = b.c) (hx : a.x = b.x)
    (hy : a.y = b.y) (hxy : a.xy = b.xy) : a = b := by
  cases a; cases b; cases hc; cases hx; cases hy; cases hxy; rfl

private local instance : Zero A := ⟨⟨0, 0, 0, 0⟩⟩
private local instance : One A := ⟨⟨1, 0, 0, 0⟩⟩
private local instance : Add A := ⟨fun a b => ⟨a.c + b.c, a.x + b.x, a.y + b.y, a.xy + b.xy⟩⟩
private local instance : Neg A := ⟨fun a => ⟨-a.c, -a.x, -a.y, -a.xy⟩⟩
private local instance : Sub A := ⟨fun a b => ⟨a.c - b.c, a.x - b.x, a.y - b.y, a.xy - b.xy⟩⟩
private local instance : Mul A := ⟨fun a b =>
  ⟨a.c * b.c,
   a.c * b.x + a.x * b.c,
   a.c * b.y + a.y * b.c,
   a.c * b.xy + a.x * b.y + a.y * b.x + a.xy * b.c⟩⟩

private lemma zero_c : (0 : A).c = 0 := rfl
private lemma zero_x : (0 : A).x = 0 := rfl
private lemma zero_y : (0 : A).y = 0 := rfl
private lemma zero_xy : (0 : A).xy = 0 := rfl
private lemma one_c : (1 : A).c = 1 := rfl
private lemma one_x : (1 : A).x = 0 := rfl
private lemma one_y : (1 : A).y = 0 := rfl
private lemma one_xy : (1 : A).xy = 0 := rfl
private lemma add_c (a b : A) : (a + b).c = a.c + b.c := rfl
private lemma add_x (a b : A) : (a + b).x = a.x + b.x := rfl
private lemma add_y (a b : A) : (a + b).y = a.y + b.y := rfl
private lemma add_xy (a b : A) : (a + b).xy = a.xy + b.xy := rfl
private lemma neg_c (a : A) : (-a).c = -a.c := rfl
private lemma neg_x (a : A) : (-a).x = -a.x := rfl
private lemma neg_y (a : A) : (-a).y = -a.y := rfl
private lemma neg_xy (a : A) : (-a).xy = -a.xy := rfl
private lemma sub_c (a b : A) : (a - b).c = a.c - b.c := rfl
private lemma sub_x (a b : A) : (a - b).x = a.x - b.x := rfl
private lemma sub_y (a b : A) : (a - b).y = a.y - b.y := rfl
private lemma sub_xy (a b : A) : (a - b).xy = a.xy - b.xy := rfl
private lemma mul_c (a b : A) : (a * b).c = a.c * b.c := rfl
private lemma mul_x (a b : A) : (a * b).x = a.c * b.x + a.x * b.c := rfl
private lemma mul_y (a b : A) : (a * b).y = a.c * b.y + a.y * b.c := rfl
private lemma mul_xy (a b : A) : (a * b).xy = a.c * b.xy + a.x * b.y + a.y * b.x + a.xy * b.c := rfl

private local instance : CommRing A where
  add_assoc a b c := by apply A.ext <;> simp only [add_c, add_x, add_y, add_xy] <;> ring
  zero_add a := by apply A.ext <;> simp only [add_c, add_x, add_y, add_xy, zero_c, zero_x, zero_y, zero_xy] <;> ring
  add_zero a := by apply A.ext <;> simp only [add_c, add_x, add_y, add_xy, zero_c, zero_x, zero_y, zero_xy] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply A.ext <;> simp only [add_c, add_x, add_y, add_xy, neg_c, neg_x, neg_y, neg_xy, zero_c, zero_x, zero_y, zero_xy] <;> ring
  add_comm a b := by apply A.ext <;> simp only [add_c, add_x, add_y, add_xy] <;> ring
  left_distrib a b c := by apply A.ext <;> simp only [add_c, add_x, add_y, add_xy, mul_c, mul_x, mul_y, mul_xy] <;> ring
  right_distrib a b c := by apply A.ext <;> simp only [add_c, add_x, add_y, add_xy, mul_c, mul_x, mul_y, mul_xy] <;> ring
  zero_mul a := by apply A.ext <;> simp only [mul_c, mul_x, mul_y, mul_xy, zero_c, zero_x, zero_y, zero_xy] <;> ring
  mul_zero a := by apply A.ext <;> simp only [mul_c, mul_x, mul_y, mul_xy, zero_c, zero_x, zero_y, zero_xy] <;> ring
  mul_assoc a b c := by apply A.ext <;> simp only [mul_c, mul_x, mul_y, mul_xy] <;> ring
  one_mul a := by apply A.ext <;> simp only [mul_c, mul_x, mul_y, mul_xy, one_c, one_x, one_y, one_xy] <;> ring
  mul_one a := by apply A.ext <;> simp only [mul_c, mul_x, mul_y, mul_xy, one_c, one_x, one_y, one_xy] <;> ring
  mul_comm a b := by apply A.ext <;> simp only [mul_c, mul_x, mul_y, mul_xy] <;> ring
  sub_eq_add_neg a b := by apply A.ext <;> simp only [sub_c, sub_x, sub_y, sub_xy, add_c, add_x, add_y, add_xy, neg_c, neg_x, neg_y, neg_xy] <;> ring

private def algMapA : ZMod 2 →+* A where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' r s := by apply A.ext <;> simp only [mul_c, mul_x, mul_y, mul_xy] <;> ring
  map_zero' := rfl
  map_add' r s := by apply A.ext <;> simp only [add_c, add_x, add_y, add_xy] <;> ring

private local instance : Algebra (ZMod 2) A where
  algebraMap := algMapA
  smul r a := ⟨r * a.c, r * a.x, r * a.y, r * a.xy⟩
  commutes' r a := by apply A.ext <;> simp only [mul_c, mul_x, mul_y, mul_xy, algMapA, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> ring
  smul_def' r a := by
    apply A.ext
    · rfl
    · change r * a.x = r * a.x + 0 * a.c; ring
    · change r * a.y = r * a.y + 0 * a.c; ring
    · change r * a.xy = r * a.xy + 0 * a.y + 0 * a.x + 0 * a.c; ring

private def g : A →ₐ[ZMod 2] ZMod 2 where
  toFun a := a.c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def f : A →ₗ[ZMod 2] ZMod 2 where
  toFun a := a.xy
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def ex : A := ⟨0, 1, 0, 0⟩
private def ey : A := ⟨0, 0, 1, 0⟩
private def exy : A := ⟨0, 0, 0, 1⟩

private lemma ex_mul_ex : ex * ex = 0 := by apply A.ext <;> decide
private lemma ey_mul_ey : ey * ey = 0 := by apply A.ext <;> decide
private lemma ex_mul_ey : ex * ey = exy := by apply A.ext <;> decide

private lemma orderAtMost_f : OMA.S_mo_440759.orderAtMost g 2 f := by
  intro a1 a2 b1 b2
  change ((a1 * (a2 * (b1 * b2))).xy - a1.c * (a2 * (b1 * b2)).xy) -
      a2.c * ((a1 * (b1 * b2)).xy - a1.c * (b1 * b2).xy) =
    b1.c * (((a1 * (a2 * b2)).xy - a1.c * (a2 * b2).xy) -
      a2.c * ((a1 * b2).xy - a1.c * b2.xy))
  simp only [mul_c, mul_x, mul_y, mul_xy]
  ring

private lemma gen_eval_exy_zero (h : A →ₗ[ZMod 2] ZMod 2)
    (hh : ∃ k ≤ 2, ∃ D : ℕ → (A →ₗ[ZMod 2] ZMod 2),
      D 0 = g.toLinearMap ∧ D k = h ∧
      ∀ i ≤ k, ∀ a b : A,
        D i (a * b) = ∑ j ∈ Finset.range (i + 1), D j a * D (i - j) b) :
    h exy = 0 := by
  obtain ⟨k, hk, D, hD0, rfl, hLeib⟩ := hh
  have hgx : D 0 ex = 0 := by rw [hD0]; rfl
  have hgy : D 0 ey = 0 := by rw [hD0]; rfl
  have hgxy : D 0 exy = 0 := by rw [hD0]; rfl
  interval_cases k
  · exact hgxy
  · have h1 := hLeib 1 (le_refl 1) ex ey
    rw [ex_mul_ey, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simpa [hgx, hgy] using h1
  · have hsq : ∀ z : ZMod 2, z * z = 0 → z = 0 := by decide
    have hx2 := hLeib 2 (le_refl 2) ex ex
    rw [ex_mul_ex, map_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hx2
    simp only [Nat.sub_zero, Nat.sub_self, hgx, zero_mul, mul_zero, zero_add, add_zero] at hx2
    have hD1x : D 1 ex = 0 := hsq (D 1 ex) hx2.symm
    have hy2 := hLeib 2 (le_refl 2) ey ey
    rw [ey_mul_ey, map_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hy2
    simp only [Nat.sub_zero, Nat.sub_self, hgy, zero_mul, mul_zero, zero_add, add_zero] at hy2
    have hD1y : D 1 ey = 0 := hsq (D 1 ey) hy2.symm
    have hxy2 := hLeib 2 (le_refl 2) ex ey
    rw [ex_mul_ey, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hxy2
    simp only [Nat.sub_zero, Nat.sub_self, hgx, hgy, hD1x, hD1y, zero_mul, mul_zero, add_zero] at hxy2
    exact hxy2

private lemma not_mem_span :
    f ∉ Submodule.span (ZMod 2)
      {h : A →ₗ[ZMod 2] ZMod 2 | ∃ k ≤ 2, ∃ D : ℕ → (A →ₗ[ZMod 2] ZMod 2),
        D 0 = g.toLinearMap ∧ D k = h ∧
        ∀ i ≤ k, ∀ a b : A,
          D i (a * b) = ∑ j ∈ Finset.range (i + 1), D j a * D (i - j) b} := by
  intro hf
  let M : Submodule (ZMod 2) (A →ₗ[ZMod 2] ZMod 2) :=
    { carrier := {h | h exy = 0}
      add_mem' := fun {u v} hu hv => by
        change u exy = 0 at hu; change v exy = 0 at hv
        change u exy + v exy = 0
        rw [hu, hv, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {u} hu => by
        change u exy = 0 at hu
        change r * u exy = 0
        rw [hu, mul_zero] }
  have hle : Submodule.span (ZMod 2)
      {h : A →ₗ[ZMod 2] ZMod 2 | ∃ k ≤ 2, ∃ D : ℕ → (A →ₗ[ZMod 2] ZMod 2),
        D 0 = g.toLinearMap ∧ D k = h ∧
        ∀ i ≤ k, ∀ a b : A,
          D i (a * b) = ∑ j ∈ Finset.range (i + 1), D j a * D (i - j) b} ≤ M :=
    Submodule.span_le.mpr fun h hh => gen_eval_exy_zero h hh
  have hf0 : f exy = 0 := hle hf
  have hf1 : f exy = 1 := rfl
  rw [hf1] at hf0
  exact one_ne_zero hf0

private lemma exists_counterexample :
    ∃ (R A' B : Type) (_ : CommRing R) (_ : CommRing A') (_ : CommRing B)
      (_ : Algebra R A') (_ : Algebra R B), 0 < ringChar R ∧
      ∃ (g' : A' →ₐ[R] B) (n : ℕ) (f' : A' →ₗ[R] B),
        OMA.S_mo_440759.orderAtMost g' n f' ∧
        f' ∉ Submodule.span B
          {h : A' →ₗ[R] B | ∃ k ≤ n, ∃ D : ℕ → (A' →ₗ[R] B),
            D 0 = g'.toLinearMap ∧ D k = h ∧
            ∀ i ≤ k, ∀ a b : A',
              D i (a * b) = ∑ j ∈ Finset.range (i + 1), D j a * D (i - j) b} := by
  refine ⟨ZMod 2, A, ZMod 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, g, 2, f, orderAtMost_f, not_mem_span⟩
  rw [ZMod.ringChar_zmod_n]
  omega

end OMA.P_mo_440759

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440759.main) := by
  intro h
  obtain ⟨R, A', B, _, _, _, _, _, hchar, g', n, f', hord, hnmem⟩ :=
    OMA.P_mo_440759.exists_counterexample
  exact hnmem ((h R A' B hchar g' n f').mp hord)
