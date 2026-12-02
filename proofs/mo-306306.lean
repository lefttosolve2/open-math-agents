import OMAStatements.S_mo_306306
import Mathlib

namespace OMA.MO306306

instance fact9 : Fact (1 < 9) := ⟨by norm_num⟩

theorem h9 : (9 : ZMod 9) = 0 := by decide

/-- The underlying module `(ℤ/9)^6`, with coordinates `(1, u, v, f, f₂, f₃)`. -/
def S : Type := Fin 6 → ZMod 9

abbrev acgS : AddCommGroup S := inferInstanceAs (AddCommGroup (Fin 6 → ZMod 9))

theorem ext6 {x y : S} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3)
    (h4 : x 4 = y 4) (h5 : x 5 = y 5) : x = y := by
  funext i; fin_cases i <;> assumption

def mulS (x y : S) : S :=
  ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 2 * y 0,
    x 0 * y 3 + x 3 * y 0 + 3 * ((x 1 + x 2) * y 3 + x 3 * (y 1 + y 2)),
    x 0 * y 4 + x 4 * y 0, x 0 * y 5 + x 5 * y 0]

def oneS : S := ![1, 0, 0, 0, 0, 0]

theorem mulS_0 (x y : S) : mulS x y 0 = x 0 * y 0 := rfl
theorem mulS_1 (x y : S) : mulS x y 1 = x 0 * y 1 + x 1 * y 0 := rfl
theorem mulS_2 (x y : S) : mulS x y 2 = x 0 * y 2 + x 2 * y 0 := rfl
theorem mulS_3 (x y : S) : mulS x y 3 =
    x 0 * y 3 + x 3 * y 0 + 3 * ((x 1 + x 2) * y 3 + x 3 * (y 1 + y 2)) := rfl
theorem mulS_4 (x y : S) : mulS x y 4 = x 0 * y 4 + x 4 * y 0 := rfl
theorem mulS_5 (x y : S) : mulS x y 5 = x 0 * y 5 + x 5 * y 0 := rfl
theorem oneS_0 : oneS 0 = 1 := rfl
theorem oneS_1 : oneS 1 = 0 := rfl
theorem oneS_2 : oneS 2 = 0 := rfl
theorem oneS_3 : oneS 3 = 0 := rfl
theorem oneS_4 : oneS 4 = 0 := rfl
theorem oneS_5 : oneS 5 = 0 := rfl

theorem addS_ap (x y : S) (i : Fin 6) : (acgS.add x y) i = x i + y i := rfl
theorem zeroS_ap (i : Fin 6) : (acgS.zero) i = 0 := rfl

theorem mulS_assoc (x y z : S) : mulS (mulS x y) z = mulS x (mulS y z) := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mulS_0, mulS_1, mulS_2, mulS_3, mulS_4, mulS_5] <;>
    first
      | ring1
      | linear_combination
          (x 3 * (y 1 + y 2) * (z 1 + z 2) - (x 1 + x 2) * (y 1 + y 2) * z 3) * h9

theorem mulS_comm (x y : S) : mulS x y = mulS y x := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mulS_0, mulS_1, mulS_2, mulS_3, mulS_4, mulS_5] <;> ring

theorem oneS_mul (x : S) : mulS oneS x = x := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mulS_0, mulS_1, mulS_2, mulS_3, mulS_4, mulS_5, oneS_0, oneS_1, oneS_2, oneS_3,
      oneS_4, oneS_5] <;> ring

theorem mulS_one (x : S) : mulS x oneS = x := by rw [mulS_comm, oneS_mul]

theorem mulS_add (x y z : S) : mulS x (acgS.add y z) = acgS.add (mulS x y) (mulS x z) := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mulS_0, mulS_1, mulS_2, mulS_3, mulS_4, mulS_5, addS_ap] <;> ring

theorem add_mulS (x y z : S) : mulS (acgS.add x y) z = acgS.add (mulS x z) (mulS y z) := by
  rw [mulS_comm, mulS_add, mulS_comm z x, mulS_comm z y]

theorem zero_mulS (x : S) : mulS acgS.zero x = acgS.zero := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mulS_0, mulS_1, mulS_2, mulS_3, mulS_4, mulS_5, zeroS_ap] <;> ring

theorem mulS_zero (x : S) : mulS x acgS.zero = acgS.zero := by rw [mulS_comm, zero_mulS]

instance : CommRing S :=
  { acgS with
    mul := mulS
    one := oneS
    mul_assoc := mulS_assoc
    one_mul := oneS_mul
    mul_one := mulS_one
    left_distrib := mulS_add
    right_distrib := add_mulS
    zero_mul := zero_mulS
    mul_zero := mulS_zero
    mul_comm := mulS_comm }

theorem mul_def (x y : S) : x * y = mulS x y := rfl
theorem one_def : (1 : S) = oneS := rfl
theorem add_ap (x y : S) (i : Fin 6) : (x + y) i = x i + y i := rfl
theorem zero_ap (i : Fin 6) : (0 : S) i = 0 := rfl

abbrev modS : Module (ZMod 9) S := inferInstanceAs (Module (ZMod 9) (Fin 6 → ZMod 9))

theorem modS_ap (r : ZMod 9) (x : S) (i : Fin 6) : (modS.smul r x) i = r * x i := rfl

theorem smul_mulS (r : ZMod 9) (x y : S) : mulS (modS.smul r x) y = modS.smul r (mulS x y) := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mulS_0, mulS_1, mulS_2, mulS_3, mulS_4, mulS_5, modS_ap] <;> ring

theorem mulS_smul (r : ZMod 9) (x y : S) : mulS x (modS.smul r y) = modS.smul r (mulS x y) := by
  rw [mulS_comm, smul_mulS, mulS_comm]

instance : Algebra (ZMod 9) S :=
  @Algebra.ofModule (ZMod 9) S _ _ modS (fun r x y => smul_mulS r x y) (fun r x y => mulS_smul r x y)

theorem smul_ap (r : ZMod 9) (x : S) (i : Fin 6) : (r • x) i = r * x i := rfl

theorem algebraMap_ap (r : ZMod 9) (i : Fin 6) :
    (algebraMap (ZMod 9) S r) i = r * oneS i := by
  rw [Algebra.algebraMap_eq_smul_one]; rfl

instance : Module.Free (ZMod 9) S := by
  exact (inferInstance : Module.Free (ZMod 9) (Fin 6 → ZMod 9))

instance : Module.Finite (ZMod 9) S := by
  exact (inferInstance : Module.Finite (ZMod 9) (Fin 6 → ZMod 9))

theorem finrank_S : Module.finrank (ZMod 9) S = 6 := by
  exact (Module.finrank_fin_fun (ZMod 9) : Module.finrank (ZMod 9) (Fin 6 → ZMod 9) = 6)

/-! The action of `S₃ = Perm (Fin 3)`: on the `(u, v)`-plane it is the permutation module
`(ℤ/9)^3` modulo the diagonal (in the basis `e₀, e₁`), and on `f, f₂, f₃` it is the sign. -/

def lift (x : S) : Fin 3 → ZMod 9 := ![x 1, x 2, 0]

def sg (g : Equiv.Perm (Fin 3)) : ZMod 9 := (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ZMod 9)

def act (g : Equiv.Perm (Fin 3)) (x : S) : S :=
  ![x 0, lift x (g⁻¹ 0) - lift x (g⁻¹ 2), lift x (g⁻¹ 1) - lift x (g⁻¹ 2),
    sg g * x 3, sg g * x 4, sg g * x 5]

theorem lift_0 (x : S) : lift x 0 = x 1 := rfl
theorem lift_1 (x : S) : lift x 1 = x 2 := rfl
theorem lift_2 (x : S) : lift x 2 = 0 := rfl
theorem act_0 (g : Equiv.Perm (Fin 3)) (x : S) : act g x 0 = x 0 := rfl
theorem act_1 (g : Equiv.Perm (Fin 3)) (x : S) :
    act g x 1 = lift x (g⁻¹ 0) - lift x (g⁻¹ 2) := rfl
theorem act_2 (g : Equiv.Perm (Fin 3)) (x : S) :
    act g x 2 = lift x (g⁻¹ 1) - lift x (g⁻¹ 2) := rfl
theorem act_3 (g : Equiv.Perm (Fin 3)) (x : S) : act g x 3 = sg g * x 3 := rfl
theorem act_4 (g : Equiv.Perm (Fin 3)) (x : S) : act g x 4 = sg g * x 4 := rfl
theorem act_5 (g : Equiv.Perm (Fin 3)) (x : S) : act g x 5 = sg g * x 5 := rfl

theorem sg_one : sg 1 = 1 := by simp [sg]
theorem sg_mul (g h : Equiv.Perm (Fin 3)) : sg (g * h) = sg g * sg h := by simp [sg]

theorem lift_act (h : Equiv.Perm (Fin 3)) (x : S) (j : Fin 3) :
    lift (act h x) j = lift x (h⁻¹ j) - lift x (h⁻¹ 2) := by
  fin_cases j
  · exact act_1 h x
  · exact act_2 h x
  · exact (sub_self _).symm

theorem lift_add (x y : S) (j : Fin 3) : lift (x + y) j = lift x j + lift y j := by
  fin_cases j
  · rfl
  · rfl
  · exact (add_zero _).symm

theorem lift_zero (j : Fin 3) : lift (0 : S) j = 0 := by
  fin_cases j <;> rfl

theorem lift_one (j : Fin 3) : lift (1 : S) j = 0 := by
  fin_cases j <;> rfl

theorem lift_oneS (j : Fin 3) : lift oneS j = 0 := lift_one j

theorem lift_mul (x y : S) (j : Fin 3) :
    lift (x * y) j = x 0 * lift y j + lift x j * y 0 := by
  fin_cases j
  · exact mulS_1 x y
  · exact mulS_2 x y
  · show (0 : ZMod 9) = x 0 * 0 + 0 * y 0
    ring

theorem lift_sum (g : Equiv.Perm (Fin 3)) (x : S) :
    lift x (g 0) + lift x (g 1) + lift x (g 2) = x 1 + x 2 := by
  have h := Equiv.sum_comp g (lift x)
  simp only [Fin.sum_univ_three] at h
  rw [h, lift_0, lift_1, lift_2, add_zero]

theorem act_one (x : S) : act 1 x = x := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [act_0, act_1, act_2, act_3, act_4, act_5, sg_one, lift_0, lift_1, lift_2]

theorem act_mul (g h : Equiv.Perm (Fin 3)) (x : S) : act (g * h) x = act g (act h x) := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [act_0, act_1, act_2, act_3, act_4, act_5, sg_mul, lift_act, mul_inv_rev,
      Equiv.Perm.coe_mul, Function.comp_apply] <;> ring

theorem act_zero (g : Equiv.Perm (Fin 3)) : act g (0 : S) = 0 := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [act_0, act_1, act_2, act_3, act_4, act_5, lift_zero, zero_ap]

theorem act_add (g : Equiv.Perm (Fin 3)) (x y : S) : act g (x + y) = act g x + act g y := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [act_0, act_1, act_2, act_3, act_4, act_5, lift_add, add_ap] <;> ring

theorem act_oneS (g : Equiv.Perm (Fin 3)) : act g (1 : S) = 1 := by
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [act_0, act_1, act_2, act_3, act_4, act_5, lift_oneS, one_def, oneS_3, oneS_4, oneS_5,
      oneS_1, oneS_2]

theorem act_mulS (g : Equiv.Perm (Fin 3)) (x y : S) : act g (x * y) = act g x * act g y := by
  have hx := lift_sum g⁻¹ x
  have hy := lift_sum g⁻¹ y
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mul_def, mulS_0, mulS_1, mulS_2, mulS_3, mulS_4, mulS_5, act_0, act_1, act_2,
      act_3, act_4, act_5] <;>
    (try simp only [← mul_def, lift_mul]) <;>
    first
      | ring1
      | linear_combination (-(3 * sg g * y 3)) * hx + (-(3 * sg g * x 3)) * hy
          + (sg g * y 3 * lift x (g⁻¹ 2) + sg g * x 3 * lift y (g⁻¹ 2)) * h9

instance : MulSemiringAction (Equiv.Perm (Fin 3)) S where
  smul := act
  one_smul := act_one
  mul_smul := act_mul
  smul_zero := act_zero
  smul_add := act_add
  smul_one := act_oneS
  smul_mul := act_mulS

theorem smul_def (g : Equiv.Perm (Fin 3)) (x : S) : g • x = act g x := rfl

theorem swap01_0 : (Equiv.swap (0 : Fin 3) 1)⁻¹ 0 = 1 := by decide
theorem swap01_2 : (Equiv.swap (0 : Fin 3) 1)⁻¹ 2 = 2 := by decide
theorem swap12_0 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 0 = 0 := by decide
theorem swap12_2 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 2 = 1 := by decide
theorem sg_swap01 : sg (Equiv.swap (0 : Fin 3) 1) = -1 := by
  simp [sg, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)]

theorem inj : Function.Injective (algebraMap (ZMod 9) S) := by
  intro r r' h
  have h0 := congrFun h 0
  rw [algebraMap_ap, algebraMap_ap, oneS_0, mul_one, mul_one] at h0
  exact h0

theorem fixed (s : S) :
    (∀ g : Equiv.Perm (Fin 3), g • s = s) ↔ s ∈ Set.range (algebraMap (ZMod 9) S) := by
  constructor
  · intro h
    have h1 := h (Equiv.swap 0 1)
    have h2 := h (Equiv.swap 1 2)
    rw [smul_def] at h1 h2
    have a1 := congrFun h1 1
    have a3 := congrFun h1 3
    have a4 := congrFun h1 4
    have a5 := congrFun h1 5
    have b1 := congrFun h2 1
    rw [act_1, swap01_0, swap01_2, lift_1, lift_2, sub_zero] at a1
    rw [act_1, swap12_0, swap12_2, lift_0, lift_1] at b1
    rw [act_3, sg_swap01] at a3
    rw [act_4, sg_swap01] at a4
    rw [act_5, sg_swap01] at a5
    have e2 : s 2 = 0 := by linear_combination -b1
    have e1 : s 1 = 0 := by linear_combination e2 - a1
    have e3 : s 3 = 0 := by linear_combination 4 * a3 + s 3 * h9
    have e4 : s 4 = 0 := by linear_combination 4 * a4 + s 4 * h9
    have e5 : s 5 = 0 := by linear_combination 4 * a5 + s 5 * h9
    refine ⟨s 0, ?_⟩
    refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [algebraMap_ap, oneS_0, oneS_1, oneS_2, oneS_3, oneS_4, oneS_5, e1, e2, e3, e4, e5]
  · rintro ⟨r, rfl⟩ g
    have hl : ∀ j : Fin 3, lift (algebraMap (ZMod 9) S r) j = 0 := by
      intro j
      fin_cases j
      · show algebraMap (ZMod 9) S r 1 = 0
        rw [algebraMap_ap, oneS_1, mul_zero]
      · show algebraMap (ZMod 9) S r 2 = 0
        rw [algebraMap_ap, oneS_2, mul_zero]
      · rfl
    rw [smul_def]
    refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [act_0, act_1, act_2, act_3, act_4, act_5, hl, algebraMap_ap, oneS_1, oneS_2, oneS_3,
        oneS_4, oneS_5]

theorem rank (p : PrimeSpectrum (ZMod 9)) :
    Module.rankAtStalk (R := ZMod 9) S p = Fintype.card (Equiv.Perm (Fin 3)) := by
  rw [Module.rankAtStalk_eq_finrank_of_free, Fintype.card_perm, Fintype.card_fin]
  simp [finrank_S, Nat.factorial]

def s0 : S := ![1, 1, 0, 0, 0, 0]

def M0 : Matrix (Fin 6) (Fin 6) (ZMod 9) :=
  !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 4, 0, 0;
     0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]

theorem M0_low : ∀ i j : Fin 6, i < j → M0 i j = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem s0_0 : s0 0 = 1 := rfl
theorem s0_1 : s0 1 = 1 := rfl
theorem s0_2 : s0 2 = 0 := rfl
theorem s0_3 : s0 3 = 0 := rfl
theorem s0_4 : s0 4 = 0 := rfl
theorem s0_5 : s0 5 = 0 := rfl

theorem M0_tri : M0.IsLowerTriangular := fun i j hij => M0_low i j hij

theorem det_M0 : M0.det = 4 := by
  rw [Matrix.det_of_isLowerTriangular M0 M0_tri]
  simp [Fin.prod_univ_succ, M0]

theorem mulLeft_s0 : LinearMap.mulLeft (ZMod 9) s0 = Matrix.toLin' M0 := by
  refine LinearMap.ext fun x => ?_
  show mulS s0 x = M0.mulVec x
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mulS_0, mulS_1, mulS_2, mulS_3, mulS_4, mulS_5, s0_0, s0_1, s0_2, s0_3, s0_4,
      s0_5] <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M0] <;> ring

theorem det_mulLeft_s0 : LinearMap.det (LinearMap.mulLeft (ZMod 9) s0) = 4 :=
  (congrArg LinearMap.det mulLeft_s0).trans ((LinearMap.det_toLin' M0).trans det_M0)

def pi0 : S →* ZMod 9 where
  toFun x := x 0
  map_one' := rfl
  map_mul' _ _ := rfl

end OMA.MO306306

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306306.main) := by
  intro h
  have isn : OMA.S_mo_306306.IsOrdinaryNorm (ZMod 9) OMA.MO306306.S OMA.MO306306.s0 4 := by
    refine ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, OMA.MO306306.det_mulLeft_s0]
  have key := h (ZMod 9) OMA.MO306306.S (Equiv.Perm (Fin 3)) OMA.MO306306.inj OMA.MO306306.fixed
    inferInstance inferInstance OMA.MO306306.rank OMA.MO306306.s0 4 isn
  have k2 := congrArg OMA.MO306306.pi0 key
  rw [map_prod] at k2
  have e1 : OMA.MO306306.pi0 (algebraMap (ZMod 9) OMA.MO306306.S 4) = 4 := by
    show (algebraMap (ZMod 9) OMA.MO306306.S 4) 0 = 4
    rw [OMA.MO306306.algebraMap_ap, OMA.MO306306.oneS_0, mul_one]
  have e2 : ∀ g : Equiv.Perm (Fin 3), OMA.MO306306.pi0 (g • OMA.MO306306.s0) = 1 := fun g => rfl
  rw [e1] at k2
  simp only [e2, Finset.prod_const_one] at k2
  exact absurd k2 (by decide)
