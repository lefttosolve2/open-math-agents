import OMAStatements.S_mo_118356
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Crux: For every f : (Fin 11 × Int) → (Fin 11 × Int), if f is injective,
-- f is surjective, and for all x y : Fin 11 × Int,
-- f (semiMul 4 x y) = semiMul 5 (f x) (f y), then False.

namespace OMA.S_mo_118356

private def act (n : Int) : ZMod 11 := (pow11 4 n : ZMod 11)

private theorem act_mod (x : Int) : act (x % 5) = act x := by
  unfold act pow11
  rw [Int.emod_emod]

private theorem act_zero : act 0 = 1 := by decide

private theorem act_add (x y : Int) : act (x + y) = act x * act y := by
  calc
    act (x + y) = act (x % 5 + y % 5) := by
      have h : (x + y) % 5 = (x % 5 + y % 5) % 5 := by omega
      unfold act pow11
      rw [h]
    _ = act (x % 5) * act (y % 5) := by
      have hx0 : 0 ≤ x % 5 := Int.emod_nonneg _ (by decide)
      have hx5 : x % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
      have hy0 : 0 ≤ y % 5 := Int.emod_nonneg _ (by decide)
      have hy5 : y % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
      interval_cases x % 5 <;> interval_cases y % 5 <;> decide
    _ = act x * act y := by rw [act_mod, act_mod]

private theorem act_neg_mul (x : Int) : act (-x) * act x = 1 := by
  rw [← act_add, neg_add_cancel, act_zero]

-- The action of the second generator is the square of the first action.
private theorem act_two (x : Int) : act (2 * x) = (pow11 5 x : ZMod 11) := by
  have hleft : act (2 * x) = act (2 * (x % 5)) := by
    have h : (2 * x) % 5 = (2 * (x % 5)) % 5 := by omega
    unfold act pow11
    rw [h]
  have hright : pow11 5 x = pow11 5 (x % 5) := by
    unfold pow11
    rw [Int.emod_emod]
  rw [hleft, hright]
  have hx0 : 0 ≤ x % 5 := Int.emod_nonneg _ (by decide)
  have hx5 : x % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  interval_cases x % 5 <;> decide

private def gMul (k : Int) (x y : ZMod 11 × Int) : ZMod 11 × Int :=
  (x.1 + act (k * x.2) * y.1, x.2 + y.2)

private def gInv (k : Int) (x : ZMod 11 × Int) : ZMod 11 × Int :=
  (act (-(k * x.2)) * (-x.1), -x.2)

private def gamma (k : Int) : Grp where
  Carrier := ZMod 11 × Int
  one := (0, 0)
  mul := gMul k
  inv := gInv k
  mul_assoc := by
    intro x y z
    apply Prod.ext
    · simp only [gMul, mul_add, act_add]
      ring
    · exact add_assoc x.2 y.2 z.2
  one_mul := by
    intro x
    simp [gMul, act_zero]
  mul_one := by
    intro x
    simp [gMul]
  inv_mul := by
    intro x
    simp [gMul, gInv, mul_neg]
  mul_inv := by
    intro x
    apply Prod.ext
    · change x.1 + act (k * x.2) * (act (-(k * x.2)) * -x.1) = 0
      rw [← mul_assoc, mul_comm (act (k * x.2)), act_neg_mul, one_mul, add_neg_cancel]
    · exact add_neg_cancel x.2

-- The finite subgroup has zero image in the integer coordinate.
private theorem snd_hom {k l : Int} {f : (ZMod 11 × Int) → (ZMod 11 × Int)}
    (hf : ∀ x y, f (gMul k x y) = gMul l (f x) (f y)) (x : ZMod 11 × Int) :
    (f x).2 = x.2 * (f (0, 1)).2 := by
  have hadd (a b : ZMod 11 × Int) :
      (f (gMul k a b)).2 = (f a).2 + (f b).2 :=
    congrArg Prod.snd (hf a b)
  have hzero : (f (0, 0)).2 = 0 := by
    have h := hadd (0, 0) (0, 0)
    simp [gMul] at h
    omega
  let r : ZMod 11 →+ Int :=
    { toFun := fun a => (f (a, 0)).2
      map_zero' := hzero
      map_add' := fun a b => by
        simpa [gMul, act_zero] using hadd (a, 0) (b, 0) }
  have hr (a : ZMod 11) : (f (a, 0)).2 = 0 := by
    have hz : (11 : ℕ) • a = 0 := by
      rw [nsmul_eq_mul]
      rw [ZMod.natCast_self, zero_mul]
    have h := map_nsmul r 11 a
    rw [hz, map_zero, nsmul_eq_mul] at h
    change 0 = 11 * (f (a, 0)).2 at h
    omega
  let q : Int →+ Int :=
    { toFun := fun n => (f (0, n)).2
      map_zero' := hzero
      map_add' := fun a b => by
        simpa [gMul] using hadd (0, a) (0, b) }
  have hq (n : Int) : (f (0, n)).2 = n * (f (0, 1)).2 := by
    calc
      (f (0, n)).2 = q (n • (1 : Int)) := by simp [q]
      _ = n * (f (0, 1)).2 := by rw [map_zsmul, zsmul_eq_mul]; rfl
  rcases x with ⟨a, n⟩
  have h := hadd (a, 0) (0, n)
  rw [show gMul k (a, 0) (0, n) = (a, n) by simp [gMul], hr a, zero_add] at h
  exact h.trans (hq n)

private theorem no_multiplicative_bijection
    (f : (ZMod 11 × Int) → (ZMod 11 × Int))
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hf : ∀ x y, f (gMul 1 x y) = gMul 2 (f x) (f y)) : False := by
  have hcoord := snd_hom hf
  obtain ⟨w, hw⟩ := hs (0, 1)
  have hunit : w.2 * (f (0, 1)).2 = 1 := by rw [← hcoord w, hw]
  have hslope : (f (0, 1)).2 = 1 ∨ (f (0, 1)).2 = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with hpos | hneg
    · exact Or.inl hpos.2
    · exact Or.inr hneg.2
  have hid : f (0, 0) = (0, 0) := by
    obtain ⟨z, hz⟩ := hs (0, 0)
    have h := hf (0, 0) z
    rw [show gMul 1 (0, 0) z = z by simp [gMul, act_zero], hz] at h
    simpa [gMul] using h.symm
  have hnonzero : (f (1, 0)).1 ≠ 0 := by
    intro h
    have h' : f (1, 0) = (0, 0) := Prod.ext h (by rw [hcoord]; simp)
    have he := congrArg Prod.fst (hi (h'.trans hid.symm))
    exact (by decide : (1 : ZMod 11) ≠ 0) he
  have hadd (a b : ZMod 11) : (f (a + b, 0)).1 = (f (a, 0)).1 + (f (b, 0)).1 := by
    have ha : (f (a, 0)).2 = 0 := by rw [hcoord]; simp
    simpa [gMul, act_zero, ha] using congrArg Prod.fst (hf (a, 0) (b, 0))
  have hfour : (f (4, 0)).1 = 4 * (f (1, 0)).1 := by
    rw [show (4 : ZMod 11) = (1 + 1) + (1 + 1) by decide, hadd, hadd]
    ring
  -- Transport the relation between the integer generator and the finite generator.
  have hrel : gMul 1 (0, 1) (1, 0) = gMul 1 (4, 0) (0, 1) := by decide
  have h := congrArg f hrel
  rw [hf, hf] at h
  have hfirst := congrArg Prod.fst h
  change (f (0, 1)).1 + act (2 * (f (0, 1)).2) * (f (1, 0)).1 =
    (f (4, 0)).1 + act (2 * (f (4, 0)).2) * (f (0, 1)).1 at hfirst
  rw [hcoord (4, 0), hfour] at hfirst
  simp only [zero_mul, mul_zero, act_zero, one_mul] at hfirst
  have hprod : (act (2 * (f (0, 1)).2) - 4) * (f (1, 0)).1 = 0 := by
    linear_combination hfirst
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hact := (mul_eq_zero.mp hprod).resolve_right hnonzero
  rcases hslope with hp | hm
  · rw [hp] at hact
    exact (by decide : act (2 * 1) - 4 ≠ 0) hact
  · rw [hm] at hact
    exact (by decide : act (2 * (-1)) - 4 ≠ 0) hact

private theorem act_cast (n : Int) : act ((n : ZMod 5).val : Int) = act n := by
  rw [ZMod.val_intCast]
  exact act_mod n

private theorem cast_val (b : ZMod 5) : ((b.val : Int) : ZMod 5) = b := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem act_val_add (b d : ZMod 5) :
    act ((b + d : ZMod 5).val : Int) = act (b.val : Int) * act (d.val : Int) := by
  simpa only [Int.cast_add, cast_val, act_add] using act_cast ((b.val : Int) + d.val)

private theorem act_val_neg (b : ZMod 5) :
    act ((-b : ZMod 5).val : Int) = act (-(b.val : Int)) := by
  simpa only [Int.cast_neg, cast_val] using act_cast (-(b.val : Int))

private def hMul (x y : ZMod 11 × ZMod 5) : ZMod 11 × ZMod 5 :=
  (x.1 + act (x.2.val : Int) * y.1, x.2 + y.2)

private def hInv (x : ZMod 11 × ZMod 5) : ZMod 11 × ZMod 5 :=
  (act (-(x.2.val : Int)) * (-x.1), -x.2)

private def hGroup : Grp where
  Carrier := ZMod 11 × ZMod 5
  one := (0, 0)
  mul := hMul
  inv := hInv
  mul_assoc := by
    intro x y z
    apply Prod.ext
    · simp only [hMul, act_val_add]
      ring
    · exact add_assoc x.2 y.2 z.2
  one_mul := by
    intro x
    simp [hMul, act_zero]
  mul_one := by
    intro x
    simp [hMul]
  inv_mul := by
    intro x
    apply Prod.ext
    · change act (-(x.2.val : Int)) * (-x.1) +
        act ((-x.2 : ZMod 5).val : Int) * x.1 = 0
      rw [act_val_neg, mul_neg, neg_add_cancel]
    · exact neg_add_cancel x.2
  mul_inv := by
    intro x
    apply Prod.ext
    · change x.1 + act (x.2.val : Int) * (act (-(x.2.val : Int)) * -x.1) = 0
      rw [← mul_assoc, mul_comm (act (x.2.val : Int)), act_neg_mul, one_mul, add_neg_cancel]
    · exact add_neg_cancel x.2

private theorem natCastResidue (n m : Nat) :
    ((m : ZMod (n + 1)) : Fin (n + 1)) =
      ⟨m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  apply Fin.ext
  exact ZMod.val_natCast (n + 1) m

private theorem cast_sub_val {n : Nat} [NeZero n] (a : ZMod n) :
    ((n - a.val : Nat) : ZMod n) = -a := by
  rw [Nat.cast_sub (Nat.le_of_lt (ZMod.val_lt a)), ZMod.natCast_self,
    ZMod.natCast_zmod_val, zero_sub]

private theorem add_mul_residue (a b : ZMod 11) (m : Nat) :
    a + (m : ZMod 11) * b =
      (⟨(a.val + m * b.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) := by
  have h : ((a.val + m * b.val : Nat) : ZMod 11) = a + (m : ZMod 11) * b := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← h]
  exact natCastResidue 10 _

private theorem neg_mul_residue (a : ZMod 11) (m : Nat) :
    (m : ZMod 11) * (-a) =
      (⟨(m * (11 - a.val)) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) := by
  have h : ((m * (11 - a.val) : Nat) : ZMod 11) = (m : ZMod 11) * (-a) := by
    rw [Nat.cast_mul, cast_sub_val]
  rw [← h]
  exact natCastResidue 10 _

private theorem hGroup_spec : IsH55Grp hGroup := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x y
    change hMul x y = h55Mul x y
    apply Prod.ext
    · exact add_mul_residue x.1 y.1 (pow11 4 (x.2.val : Int))
    · let a : ZMod 5 := x.2
      let b : ZMod 5 := y.2
      change a + b = (⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)
      have h : ((a.val + b.val : Nat) : ZMod 5) = a + b := by
        simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [← h]
      exact natCastResidue 4 _
  · intro x
    change hInv x = h55Inv x
    apply Prod.ext
    · exact neg_mul_residue x.1 (pow11 4 (-(x.2.val : Int)))
    · change -(x.2 : ZMod 5) =
        (⟨(5 - x.2.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)
      exact (cast_sub_val (n := 5) x.2).symm.trans (natCastResidue 4 _)

private theorem gamma_spec (k : Int) (c : Nat)
    (hc : ∀ n : Int, act (k * n) = (pow11 c n : ZMod 11)) :
    IsGammaGrp (gamma k) c := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x y
    change gMul k x y = semiMul c x y
    apply Prod.ext
    · have he := add_mul_residue x.1 y.1 (pow11 c x.2)
      rw [← hc x.2] at he
      exact he
    · rfl
  · intro x
    change gInv k x = semiInv c x
    apply Prod.ext
    · have he := neg_mul_residue x.1 (pow11 c (-x.2))
      rw [← hc (-x.2), mul_neg k x.2] at he
      exact he
    · rfl

private def injection (n : Int) : ZMod 11 × Int := (0, 5 * n)

private def projection (k : Int) : GrpHom (gamma k) hGroup where
  toFun x := (x.1, ((k * x.2 : Int) : ZMod 5))
  map_one := by simp [gamma, hGroup]
  map_mul := by
    intro x y
    simp only [gamma, gMul, hGroup, hMul, act_cast, mul_add, Int.cast_add]

private theorem is_extension (k j : Int) (hkj : ((k * j : Int) : ZMod 5) = 1) :
    IsCentralZExt (gamma k) hGroup injection (projection k) := by
  have hcast (n : Int) : ((5 * n : Int) : ZMod 5) = 0 := by
    rw [Int.cast_mul]
    exact zero_mul _
  have hact (n : Int) : act (k * (5 * n)) = 1 := by
    rw [← act_cast, mul_left_comm k, hcast]
    exact act_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    simp [gamma, gMul, injection, mul_add]
  · intro m n h
    have h' := congrArg Prod.snd h
    change 5 * m = 5 * n at h'
    omega
  · intro n e
    change gMul k (injection n) e = gMul k e (injection n)
    simp [gMul, injection, hact, add_comm]
  · intro q
    change ∃ e : ZMod 11 × Int, (e.1, ((k * e.2 : Int) : ZMod 5)) = q
    refine ⟨(q.1, j * (q.2.val : Int)), Prod.ext rfl ?_⟩
    change ((k * (j * (q.2.val : Int)) : Int) : ZMod 5) = q.2
    rw [← mul_assoc, Int.cast_mul, hkj, one_mul, cast_val]
  · intro x
    change (x.1, ((k * x.2 : Int) : ZMod 5)) = (0, 0) ↔ ∃ n, injection n = x
    constructor
    · intro hx
      have h₁ : x.1 = 0 := congrArg Prod.fst hx
      have h₂ : ((k * x.2 : Int) : ZMod 5) = 0 := congrArg Prod.snd hx
      have hv : (x.2 : ZMod 5) = 0 := by
        calc
          _ = ((k * j : Int) : ZMod 5) * (x.2 : ZMod 5) := by rw [hkj, one_mul]
          _ = (j : ZMod 5) * ((k * x.2 : Int) : ZMod 5) := by
            simp only [Int.cast_mul]
            ring
          _ = 0 := by rw [h₂, mul_zero]
      have hmod : x.2 % 5 = 0 := by
        have h := ZMod.val_intCast (n := 5) x.2
        rw [hv] at h
        exact h.symm
      refine ⟨x.2 / 5, Prod.ext h₁.symm ?_⟩
      change 5 * (x.2 / 5) = x.2
      omega
    · rintro ⟨n, rfl⟩
      change (0, ((k * (5 * n) : Int) : ZMod 5)) = (0, 0)
      rw [mul_left_comm k, hcast]

private theorem no_iso : IsEmpty (GrpIso (gamma 1) (gamma 2)) := by
  refine ⟨fun i => no_multiplicative_bijection i.toHom.toFun ?_ ?_ i.toHom.map_mul⟩
  · exact Function.LeftInverse.injective i.left_inv
  · exact Function.RightInverse.surjective i.right_inv

end OMA.S_mo_118356

open OMA.S_mo_118356 in
theorem OMA.solution : type_of% @OMA.S_mo_118356.main := by
  refine ⟨hGroup, gamma 1, gamma 2, hGroup_spec,
    gamma_spec 1 4 (fun n => by rw [one_mul]; rfl), gamma_spec 2 5 act_two,
    ?_, ⟨injection, projection 1, is_extension 1 1 (by decide)⟩,
    ⟨injection, projection 2, is_extension 2 3 (by decide)⟩, no_iso, ?_⟩
  · refine ⟨(0, 1), (1, 0), ?_⟩
    change hMul (0, 1) (1, 0) ≠ hMul (1, 0) (0, 1)
    decide
  · intro Space π₁ Equiv h X Y hX hY hXY
    obtain ⟨i⟩ := h X Y hXY
    rw [hX, hY] at i
    exact no_iso.false i
