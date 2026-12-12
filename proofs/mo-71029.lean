import OMAStatements.S_mo_71029
import Mathlib

-- Problem: mo-71029
-- Upstream: https://mathoverflow.net/questions/71029
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_71029
open OMA.S_mo_71029 AddMonoidAlgebra
variable {K : Type*} [Field K]
abbrev A (L : Type*) [Field L] := AddMonoidAlgebra L (ℚ × ℚ)

lemma addX (F G : A K) : dX (F + G) = dX F + dX G := by
  unfold dX
  rw [coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by simp [mul_add, single_add])

lemma zeroX : dX (0 : A K) = 0 := by simp [dX]

lemma monX (e : ℚ × ℚ) (c : K) :
    dX (single e c) = single (e.1 - 1, e.2) ((e.1 : K) * c) := by
  unfold dX
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

lemma resX (F : A K) : (dX F).coeff (-1,-1) = 0 := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [zeroX]
  | add f g hf hg => simp [addX, hf, hg]
  | single e c =>
    rw [monX, coeff_single, Finsupp.single_apply]
    split
    · next h =>
        have he : e.1 = 0 := by
          have := congrArg Prod.fst h
          dsimp at this
          linarith
        simp [he]
    · rfl

lemma prodX [CharZero K] (F G : A K) :
    dX (F * G) = dX F * G + F * dX G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [zeroX]
  | add f g hf hg => rw [add_mul, addX, hf, hg, addX]; ring
  | single e c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [zeroX]
    | add f g hf hg => rw [mul_add, addX, hf, hg, addX]; ring
    | single t b =>
      obtain ⟨p,q⟩ := e
      obtain ⟨r,s⟩ := t
      simp only [single_mul_single, monX, Prod.mk_add_mk,
        Rat.cast_add]
      rw [show p - 1 + r = p + r - 1 by ring,
        show p + (r - 1) = p + r - 1 by ring, ← single_add]
      congr 1
      ring

lemma addY (F G : A K) : dY (F + G) = dY F + dY G := by
  unfold dY
  rw [coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by simp [mul_add, single_add])

lemma zeroY : dY (0 : A K) = 0 := by simp [dY]

lemma monY (e : ℚ × ℚ) (c : K) :
    dY (single e c) = single (e.1, e.2 - 1) ((e.2 : K) * c) := by
  unfold dY
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

lemma resY (F : A K) : (dY F).coeff (-1,-1) = 0 := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [zeroY]
  | add f g hf hg => simp [addY, hf, hg]
  | single e c =>
    rw [monY, coeff_single, Finsupp.single_apply]
    split
    · next h =>
        have he : e.2 = 0 := by
          have := congrArg Prod.snd h
          dsimp at this
          linarith
        simp [he]
    · rfl

lemma prodY [CharZero K] (F G : A K) :
    dY (F * G) = dY F * G + F * dY G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [zeroY]
  | add f g hf hg => rw [add_mul, addY, hf, hg, addY]; ring
  | single e c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [zeroY]
    | add f g hf hg => rw [mul_add, addY, hf, hg, addY]; ring
    | single t b =>
      obtain ⟨p,q⟩ := e
      obtain ⟨r,s⟩ := t
      simp only [single_mul_single, monY, Prod.mk_add_mk,
        Rat.cast_add]
      rw [show q - 1 + s = q + s - 1 by ring,
        show q + (s - 1) = q + s - 1 by ring, ← single_add]
      congr 1
      ring

lemma commuteD (F : A K) : dX (dY F) = dY (dX F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [zeroX, zeroY]
  | add f g hf hg => simp only [addX, addY, hf, hg]
  | single e c =>
    simp only [monX, monY]
    congr 1
    ring

lemma shift (F G : A K) (c : K) : jac (F - single (0,0) c) G = jac F G := by
  have hx := addX (F - single (0,0) c) (single (0,0) c)
  have hy := addY (F - single (0,0) c) (single (0,0) c)
  simp [monX, monY] at hx hy
  rw [jac, ← hx, ← hy, jac]

variable [CharZero K]

lemma divJ (F G : A K) : jac F G = dX (F * dY G) - dY (F * dX G) := by
  rw [jac, prodX, prodY, commuteD]
  ring

lemma resJ (F G : A K) : (jac F G).coeff (-1,-1) = 0 := by
  rw [divJ, coeff_sub, Finsupp.sub_apply, resX, resY, sub_zero]

lemma powJ (F G : A K) (h : jac F G = 1) (n : ℕ) :
    jac (F ^ (n+1)) G = (n+1) • F ^ n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have step (B : A K) : jac (B * F) G = jac B G * F + B * jac F G := by
      unfold jac
      rw [prodX, prodY]
      ring
    rw [pow_succ F (n+1), step, ih, h, mul_one, smul_mul_assoc, ← pow_succ,
      succ_nsmul _ (n+1)]

omit [CharZero K] in
lemma formula (p q r s : ℚ) (c b : K) :
    jac (single (p,q) c) (single (r,s) b) =
      single (p+r-1,q+s-1) (((p : K)*s - (q : K)*r)*c*b) := by
  simp only [jac, monX, monY, single_mul_single, Prod.mk_add_mk]
  rw [show p-1+r = p+r-1 by ring, show q+(s-1) = q+s-1 by ring,
      show p+(r-1) = p+r-1 by ring, show q-1+s = q+s-1 by ring, ← single_sub]
  congr 1
  ring

omit [CharZero K] in
lemma diag (p : ℚ) (c : K) (G : A K) :
    (jac (single (p,p) c) G).coeff 0 = 0 := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp [jac, zeroX, zeroY]
  | add f g hf hg =>
    have ha (B : A K) : jac B (f+g) = jac B f + jac B g := by
      unfold jac
      rw [addX, addY]
      ring
    simp [ha, hf, hg]
  | single e b =>
    obtain ⟨r,s⟩ := e
    rw [formula, coeff_single, Finsupp.single_apply]
    split
    · next h =>
        have a := congrArg Prod.fst h
        have d := congrArg Prod.snd h
        dsimp at a d
        have : r = s := by linarith
        simp [this]
    · rfl

end OMA.Aux_mo_71029

open OMA.Aux_mo_71029 OMA.S_mo_71029 AddMonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_71029.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ F G c
    refine ⟨prodX F G, prodY F G, commuteD F, resX F, resY F, divJ F G,
      resJ F G, ?_, shift F G c⟩
    unfold jac
    ring
  · intro K _ _ F G P Q h hx hy
    have e : P * jac F G = jac Q G := by
      unfold jac
      rw [hx, hy]
      ring
    refine ⟨e.trans (divJ Q G), ?_⟩
    rw [h, mul_one] at e
    rw [e, resJ]
  · intro K _ _ F G h c n
    have t := resJ ((F - single (0,0) c) ^ (n+1)) G
    rw [powJ _ _ ((shift F G c).trans h), coeff_smul_apply, nsmul_eq_mul] at t
    exact (mul_eq_zero.mp t).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  · intro K _ _ p q c hc hpq
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨G, h⟩ rfl
      have t := diag p c G
      rw [h, AddMonoidAlgebra.one_def, coeff_single, Finsupp.single_eq_same] at t
      exact one_ne_zero t
    · intro h
      have hn : (p : K) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      refine ⟨single (1-p,1-q) (((p : K)-q)*c)⁻¹, ?_⟩
      rw [formula, Rat.cast_sub, Rat.cast_sub, Rat.cast_one,
        show p+(1-p)-1 = 0 by ring, show q+(1-q)-1 = 0 by ring,
        show (p : K)*(1-q) - (q : K)*(1-p) = (p : K)-q by ring,
        mul_inv_cancel₀ (mul_ne_zero hn hc)]
      exact AddMonoidAlgebra.one_def.symm
    · intro h a he
      simp only [Prod.mk.injEq] at he
      have ha : a ≠ 0 := by
        intro hz
        simp [hz] at he
      exact h (mul_left_cancel₀ ha (he.1.trans he.2.symm))
    · intro h he
      subst q
      have hp : p ≠ 0 := fun hz => hpq (by rw [hz])
      apply h (-p⁻¹)
      simp [hp]
