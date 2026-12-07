import OMAStatements.S_mo_462822

namespace OMA.S_mo_462822.Proof

private structure Heis where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private lemma Heis.ext' {x y : Heis} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y := by
  cases x; cases y; simp only at ha hb hc; subst ha; subst hb; subst hc; rfl

private def hOne : Heis := ⟨0, 0, 0⟩
private def hMul (x y : Heis) : Heis := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
private def hInv (x : Heis) : Heis := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

private lemma hMul_assoc (x y z : Heis) : hMul (hMul x y) z = hMul x (hMul y z) := by
  apply Heis.ext' <;> dsimp [hMul] <;> ring

private lemma hOne_mul (x : Heis) : hMul hOne x = x := by
  apply Heis.ext' <;> dsimp [hOne, hMul] <;> ring

private lemma hMul_one (x : Heis) : hMul x hOne = x := by
  apply Heis.ext' <;> dsimp [hOne, hMul] <;> ring

private lemma hInv_mul (x : Heis) : hMul (hInv x) x = hOne := by
  apply Heis.ext' <;> dsimp [hOne, hMul, hInv] <;> ring

private instance : Group Heis where
  one := hOne
  mul := hMul
  inv := hInv
  mul_assoc := hMul_assoc
  one_mul := hOne_mul
  mul_one := hMul_one
  inv_mul_cancel := hInv_mul

@[simp] private lemma one_a : (1 : Heis).a = 0 := rfl
@[simp] private lemma one_b : (1 : Heis).b = 0 := rfl
@[simp] private lemma one_c : (1 : Heis).c = 0 := rfl
@[simp] private lemma mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
@[simp] private lemma mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
@[simp] private lemma mul_c (x y : Heis) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] private lemma inv_a (x : Heis) : (x⁻¹).a = -x.a := rfl
@[simp] private lemma inv_b (x : Heis) : (x⁻¹).b = -x.b := rfl
@[simp] private lemma inv_c (x : Heis) : (x⁻¹).c = -x.c + x.a * x.b := rfl

private lemma mem_center_iff (x : Heis) :
    x ∈ Subgroup.center Heis ↔ x.a = 0 ∧ x.b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have h1 := congrArg Heis.c (h ⟨0, 1, 0⟩)
    have h2 := congrArg Heis.c (h ⟨1, 0, 0⟩)
    simp only [mul_c] at h1 h2
    omega
  · rintro ⟨ha, hb⟩ g
    apply Heis.ext' <;> simp only [mul_a, mul_b, mul_c, ha, hb] <;> ring

private lemma heis_isNilpotent : Group.IsNilpotent Heis := by
  apply Group.of_quotient_center_nilpotent
  let cg : CommGroup (Heis ⧸ Subgroup.center Heis) :=
    { (inferInstance : Group (Heis ⧸ Subgroup.center Heis)) with
      mul_comm := fun x y => by
        induction x using QuotientGroup.induction_on with
        | H g =>
          induction y using QuotientGroup.induction_on with
          | H h =>
            change QuotientGroup.mk (g * h) = QuotientGroup.mk (h * g)
            rw [QuotientGroup.eq, mem_center_iff]
            simp only [mul_a, mul_b, inv_a, inv_b]
            constructor <;> ring }
  exact @CommGroup.isNilpotent _ cg

private def autoA : Heis ≃* Heis where
  toFun x := ⟨-x.a, -x.b, x.c⟩
  invFun x := ⟨-x.a, -x.b, x.c⟩
  left_inv x := by apply Heis.ext' <;> dsimp <;> ring
  right_inv x := by apply Heis.ext' <;> dsimp <;> ring
  map_mul' x y := by apply Heis.ext' <;> simp only [mul_a, mul_b, mul_c] <;> ring

@[simp] private lemma autoA_a (x : Heis) : (autoA x).a = -x.a := rfl
@[simp] private lemma autoA_b (x : Heis) : (autoA x).b = -x.b := rfl
@[simp] private lemma autoA_c (x : Heis) : (autoA x).c = x.c := rfl

private lemma commutator_of_zero_ab (c : ℤ) :
    (⟨0, 0, c⟩ : Heis) ∈ commutator Heis := by
  have hmem := Subgroup.commutator_mem_commutator (G := Heis)
    (Subgroup.mem_top (⟨c, 0, 0⟩ : Heis)) (Subgroup.mem_top (⟨0, 1, 0⟩ : Heis))
  have heq : (⟨0, 0, c⟩ : Heis) =
      (⟨c, 0, 0⟩ : Heis) * ⟨0, 1, 0⟩ * (⟨c, 0, 0⟩ : Heis)⁻¹ * (⟨0, 1, 0⟩ : Heis)⁻¹ := by
    apply Heis.ext' <;> simp only [mul_a, mul_b, mul_c, inv_a, inv_b, inv_c] <;> ring
  rw [commutatorElement_def] at hmem
  rwa [heq]

private lemma ab_hyp : ∀ x : Heis, ∃ n : ℕ, 0 < n ∧ ∃ y : Heis,
    Abelianization.of (x ^ n) = Abelianization.of (autoA y * y⁻¹) := by
  intro x
  refine ⟨2, by norm_num, ⟨-x.a, -x.b, 0⟩, ?_⟩
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, Abelianization.ker_of]
  have heq : x ^ 2 * (autoA ⟨-x.a, -x.b, 0⟩ * (⟨-x.a, -x.b, 0⟩ : Heis)⁻¹)⁻¹ =
      ⟨0, 0, 2 * x.c - x.a * x.b⟩ := by
    rw [sq]
    apply Heis.ext' <;>
      simp only [mul_a, mul_b, mul_c, inv_a, inv_b, inv_c, autoA_a, autoA_b, autoA_c] <;> ring
  rw [heq]
  exact commutator_of_zero_ab _

private lemma central_pow (n : ℕ) : ((⟨0, 0, 1⟩ : Heis) ^ n).c = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_c, ih]
    dsimp only
    omega

end OMA.S_mo_462822.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462822.main) := by
  intro hmain
  have h := hmain OMA.S_mo_462822.Proof.Heis OMA.S_mo_462822.Proof.heis_isNilpotent
    OMA.S_mo_462822.Proof.autoA OMA.S_mo_462822.Proof.ab_hyp
    ⟨0, 0, 1⟩ ((OMA.S_mo_462822.Proof.mem_center_iff _).mpr ⟨rfl, rfl⟩)
  obtain ⟨n, hn, w, hw, heq⟩ := h
  obtain ⟨hwa, hwb⟩ := (OMA.S_mo_462822.Proof.mem_center_iff w).mp hw
  have hAw : OMA.S_mo_462822.Proof.autoA w * w⁻¹ = 1 := by
    apply OMA.S_mo_462822.Proof.Heis.ext' <;>
      simp [hwa, hwb]
  rw [hAw] at heq
  have hc := congrArg OMA.S_mo_462822.Proof.Heis.c heq
  rw [OMA.S_mo_462822.Proof.central_pow n] at hc
  change (n : ℤ) = 0 at hc
  omega
