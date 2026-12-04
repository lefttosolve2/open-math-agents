import OMAStatements.S_mo_196474

-- Problem: When do two lattices have the same stabilizer in the diagonal torus?
-- Upstream: formal-conjectures statements/mo-196474.lean:0 (declaration OMA.S_mo_196474.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo196474Disproof

noncomputable section

open OMA.S_mo_196474

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev V := Fin 3 → ℚ_[3]

private def v1 : V := ![3, 0, 0]
private def v2 : V := ![0, 3, 0]
private def v3 : V := ![1, 1, 1]

private def w1 : V := ![3, 0, 0]
private def w2 : V := ![1, 1, 0]
private def w3 : V := ![1, 0, 1]

private lemma smul_padic (a : ℤ_[3]) (x : V) (i : Fin 3) :
    (a • x) i = (a : ℚ_[3]) * x i := rfl

private lemma smul_padic_scalar (a : ℤ_[3]) (q : ℚ_[3]) :
    a • q = (a : ℚ_[3]) * q := rfl

private lemma coe_three : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by
  have h1 : (3 : ℤ_[3]) = 1 + 1 + 1 := by norm_num
  have h2 : (3 : ℚ_[3]) = 1 + 1 + 1 := by norm_num
  rw [h1, h2, PadicInt.coe_add, PadicInt.coe_add, PadicInt.coe_one]

private def L1 : Lattice 3 3 where
  carrier := {x : V | ∃ a b c : ℤ_[3],
    x 0 = 3 * (a : ℚ_[3]) + (c : ℚ_[3]) ∧
    x 1 = 3 * (b : ℚ_[3]) + (c : ℚ_[3]) ∧
    x 2 = (c : ℚ_[3])}
  add_mem' := by
    rintro x y ⟨a, b, c, hx0, hx1, hx2⟩ ⟨a', b', c', hy0, hy1, hy2⟩
    refine ⟨a + a', b + b', c + c', ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, hx0, hy0, PadicInt.coe_add]; ring
    · simp only [Pi.add_apply, hx1, hy1, PadicInt.coe_add]; ring
    · simp only [Pi.add_apply, hx2, hy2, PadicInt.coe_add]
  zero_mem' := by
    refine ⟨0, 0, 0, ?_, ?_, ?_⟩ <;> simp
  smul_mem' := by
    rintro r x ⟨a, b, c, hx0, hx1, hx2⟩
    refine ⟨r * a, r * b, r * c, ?_, ?_, ?_⟩
    · simp only [smul_padic, hx0, PadicInt.coe_mul]; ring
    · simp only [smul_padic, hx1, PadicInt.coe_mul]; ring
    · simp only [smul_padic, hx2, PadicInt.coe_mul]

private def L2 : Lattice 3 3 where
  carrier := {x : V | ∃ a b c : ℤ_[3],
    x 0 = 3 * (a : ℚ_[3]) + (b : ℚ_[3]) + (c : ℚ_[3]) ∧
    x 1 = (b : ℚ_[3]) ∧
    x 2 = (c : ℚ_[3])}
  add_mem' := by
    rintro x y ⟨a, b, c, hx0, hx1, hx2⟩ ⟨a', b', c', hy0, hy1, hy2⟩
    refine ⟨a + a', b + b', c + c', ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, hx0, hy0, PadicInt.coe_add]; ring
    · simp only [Pi.add_apply, hx1, hy1, PadicInt.coe_add]
    · simp only [Pi.add_apply, hx2, hy2, PadicInt.coe_add]
  zero_mem' := by
    refine ⟨0, 0, 0, ?_, ?_, ?_⟩ <;> simp
  smul_mem' := by
    rintro r x ⟨a, b, c, hx0, hx1, hx2⟩
    refine ⟨r * a, r * b, r * c, ?_, ?_, ?_⟩
    · simp only [smul_padic, hx0, PadicInt.coe_mul]; ring
    · simp only [smul_padic, hx1, PadicInt.coe_mul]
    · simp only [smul_padic, hx2, PadicInt.coe_mul]

private lemma v1_mem_L1 : v1 ∈ L1 := ⟨1, 0, 0, by simp [v1], by simp [v1], by simp [v1]⟩
private lemma v2_mem_L1 : v2 ∈ L1 := ⟨0, 1, 0, by simp [v2], by simp [v2], by simp [v2]⟩
private lemma v3_mem_L1 : v3 ∈ L1 := ⟨0, 0, 1, by simp [v3], by simp [v3], by simp [v3]⟩

private lemma w1_mem_L2 : w1 ∈ L2 := ⟨1, 0, 0, by simp [w1], by simp [w1], by simp [w1]⟩
private lemma w2_mem_L2 : w2 ∈ L2 := ⟨0, 1, 0, by simp [w2], by simp [w2], by simp [w2]⟩
private lemma w3_mem_L2 : w3 ∈ L2 := ⟨0, 0, 1, by simp [w3], by simp [w3], by simp [w3]⟩

private lemma L1_eq_span : L1 = Submodule.span ℤ_[3] ({v1, v2, v3} : Set V) := by
  apply le_antisymm
  · rintro x ⟨a, b, c, hx0, hx1, hx2⟩
    have hx : x = a • v1 + b • v2 + c • v3 := by
      ext i
      fin_cases i
      · simp [smul_padic_scalar, v1, v2, v3, hx0]; ring
      · simp [smul_padic_scalar, v1, v2, v3, hx1]; ring
      · simp [smul_padic_scalar, v1, v2, v3, hx2]
    rw [hx]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · exact v1_mem_L1
    · exact v2_mem_L1
    · exact v3_mem_L1

private lemma L2_eq_span : L2 = Submodule.span ℤ_[3] ({w1, w2, w3} : Set V) := by
  apply le_antisymm
  · rintro x ⟨a, b, c, hx0, hx1, hx2⟩
    have hx : x = a • w1 + b • w2 + c • w3 := by
      ext i
      fin_cases i
      · simp [smul_padic_scalar, w1, w2, w3, hx0]; ring
      · simp [smul_padic_scalar, w1, w2, w3, hx1]
      · simp [smul_padic_scalar, w1, w2, w3, hx2]
    rw [hx]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · exact w1_mem_L2
    · exact w2_mem_L2
    · exact w3_mem_L2

private lemma full_L1 : Full L1 := by
  constructor
  · rw [Module.Finite.iff_fg, L1_eq_span]
    exact Submodule.fg_span (Set.toFinite _)
  · rw [eq_top_iff]
    intro x _
    have hx : x = ((x 0 - x 2) / 3) • v1 + ((x 1 - x 2) / 3) • v2 + (x 2) • v3 := by
      ext i
      fin_cases i
      · simp [v1, v2, v3]
      · simp [v1, v2, v3]
      · simp [v1, v2, v3]
    rw [hx]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span v1_mem_L1))
      (Submodule.smul_mem _ _ (Submodule.subset_span v2_mem_L1)))
      (Submodule.smul_mem _ _ (Submodule.subset_span v3_mem_L1))

private lemma full_L2 : Full L2 := by
  constructor
  · rw [Module.Finite.iff_fg, L2_eq_span]
    exact Submodule.fg_span (Set.toFinite _)
  · rw [eq_top_iff]
    intro x _
    have hx : x = ((x 0 - x 1 - x 2) / 3) • w1 + (x 1) • w2 + (x 2) • w3 := by
      ext i
      fin_cases i
      · simp [w1, w2, w3]; ring
      · simp [w1, w2, w3]
      · simp [w1, w2, w3]
    rw [hx]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span w1_mem_L2))
      (Submodule.smul_mem _ _ (Submodule.subset_span w2_mem_L2)))
      (Submodule.smul_mem _ _ (Submodule.subset_span w3_mem_L2))

private def StabPred (u : Fin 3 → ℚ_[3]ˣ) : Prop :=
  ∃ a0 a1 a2 b0 b1 b2 d0 d1 : ℤ_[3],
    (a0 : ℚ_[3]) = (u 0 : ℚ_[3]) ∧
    (a1 : ℚ_[3]) = (u 1 : ℚ_[3]) ∧
    (a2 : ℚ_[3]) = (u 2 : ℚ_[3]) ∧
    (b0 : ℚ_[3]) = ((u 0)⁻¹ : ℚ_[3]ˣ) ∧
    (b1 : ℚ_[3]) = ((u 1)⁻¹ : ℚ_[3]ˣ) ∧
    (b2 : ℚ_[3]) = ((u 2)⁻¹ : ℚ_[3]ˣ) ∧
    a0 = 3 * d0 + a2 ∧
    a1 = 3 * d1 + a2

private lemma stabPred_inv {u : Fin 3 → ℚ_[3]ˣ} (h : StabPred u) :
    StabPred (fun i => (u i)⁻¹) := by
  rcases h with ⟨a0, a1, a2, b0, b1, b2, d0, d1, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd1⟩
  have hmul0 : a0 * b0 = 1 := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, ha0, hb0, Units.mul_inv, PadicInt.coe_one]
  have hmul1 : a1 * b1 = 1 := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, ha1, hb1, Units.mul_inv, PadicInt.coe_one]
  have hmul2 : a2 * b2 = 1 := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, ha2, hb2, Units.mul_inv, PadicInt.coe_one]
  refine ⟨b0, b1, b2, a0, a1, a2, -(b0 * b2 * d0), -(b1 * b2 * d1),
    hb0, hb1, hb2, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ha0
  · simpa using ha1
  · simpa using ha2
  · calc
      b0 = b0 * (a2 * b2) := by rw [hmul2, mul_one]
      _ = b0 * b2 * (a0 - 3 * d0) := by rw [hd0]; ring
      _ = (a0 * b0) * b2 + 3 * (-(b0 * b2 * d0)) := by ring
      _ = 3 * (-(b0 * b2 * d0)) + b2 := by rw [hmul0, one_mul]; ring
  · calc
      b1 = b1 * (a2 * b2) := by rw [hmul2, mul_one]
      _ = b1 * b2 * (a1 - 3 * d1) := by rw [hd1]; ring
      _ = (a1 * b1) * b2 + 3 * (-(b1 * b2 * d1)) := by ring
      _ = 3 * (-(b1 * b2 * d1)) + b2 := by rw [hmul1, one_mul]; ring

private lemma stabPred_imp_L1 {u : Fin 3 → ℚ_[3]ˣ} (h : StabPred u)
    {x : V} (hx : x ∈ L1) : (fun i => (u i : ℚ_[3]) * x i) ∈ L1 := by
  rcases h with ⟨a0, a1, a2, _, _, _, d0, d1, ha0, ha1, ha2, _, _, _, hd0, hd1⟩
  rcases hx with ⟨p0, p1, r, hx0, hx1, hx2⟩
  refine ⟨3 * d0 * p0 + d0 * r + a2 * p0, 3 * d1 * p1 + d1 * r + a2 * p1, a2 * r, ?_, ?_, ?_⟩
  · dsimp only; rw [← ha0, hd0, hx0]; simp only [PadicInt.coe_add, PadicInt.coe_mul, coe_three]; ring
  · dsimp only; rw [← ha1, hd1, hx1]; simp only [PadicInt.coe_add, PadicInt.coe_mul, coe_three]; ring
  · dsimp only; rw [← ha2, hx2]; simp only [PadicInt.coe_mul]

private lemma stabPred_imp_L2 {u : Fin 3 → ℚ_[3]ˣ} (h : StabPred u)
    {x : V} (hx : x ∈ L2) : (fun i => (u i : ℚ_[3]) * x i) ∈ L2 := by
  rcases h with ⟨a0, a1, a2, _, _, _, d0, d1, ha0, ha1, ha2, _, _, _, hd0, hd1⟩
  rcases hx with ⟨p, q, r, hx0, hx1, hx2⟩
  refine ⟨3 * d0 * p + d0 * q + d0 * r + a2 * p - d1 * q, a1 * q, a2 * r, ?_, ?_, ?_⟩
  · dsimp only; rw [← ha0, hd0, hd1, hx0]; simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, coe_three]; ring
  · dsimp only; rw [← ha1, hx1]; simp only [PadicInt.coe_mul]
  · dsimp only; rw [← ha2, hx2]; simp only [PadicInt.coe_mul]

private lemma related_L1_iff (u : Fin 3 → ℚ_[3]ˣ) : Related u L1 L1 ↔ StabPred u := by
  constructor
  · intro h
    have hfwd : (fun i => (u i : ℚ_[3]) * v3 i) ∈ L1 := (h v3).mp v3_mem_L1
    rcases hfwd with ⟨d0, d1, a2, hu0, hu1, hu2⟩
    simp only [v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hu0 hu1 hu2
    have hinv_mem : (fun i => ((u i)⁻¹ : ℚ_[3]ˣ) : V) ∈ L1 := by
      refine (h (fun i => ((u i)⁻¹ : ℚ_[3]ˣ))).mpr ?_
      have heq : (fun i => (u i : ℚ_[3]) * ((u i)⁻¹ : ℚ_[3]ˣ)) = v3 := by
        ext i; fin_cases i <;> simp [v3]
      rw [heq]
      exact v3_mem_L1
    rcases hinv_mem with ⟨e0, e1, b2, hv0, hv1, hv2⟩
    dsimp only at hv0 hv1 hv2
    refine ⟨3 * d0 + a2, 3 * d1 + a2, a2, 3 * e0 + b2, 3 * e1 + b2, b2, d0, d1,
      ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hu0, PadicInt.coe_add, PadicInt.coe_mul, coe_three]
    · rw [hu1, PadicInt.coe_add, PadicInt.coe_mul, coe_three]
    · exact hu2.symm
    · rw [hv0, PadicInt.coe_add, PadicInt.coe_mul, coe_three]
    · rw [hv1, PadicInt.coe_add, PadicInt.coe_mul, coe_three]
    · exact hv2.symm
  · intro h x
    constructor
    · exact stabPred_imp_L1 h
    · intro hux
      have hback := stabPred_imp_L1 (stabPred_inv h) hux
      have heq : (fun i => (((u i)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * ((u i : ℚ_[3]) * x i)) = x := by
        ext i; simp
      rwa [heq] at hback

private lemma related_L2_iff (u : Fin 3 → ℚ_[3]ˣ) : Related u L2 L2 ↔ StabPred u := by
  constructor
  · intro h
    have hw2 : (fun i => (u i : ℚ_[3]) * w2 i) ∈ L2 := (h w2).mp w2_mem_L2
    rcases hw2 with ⟨q0, a1, c0, hu0a, hu1, hc0⟩
    simp only [w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero] at hu0a hu1 hc0
    have hc0z : c0 = 0 := by
      apply Subtype.ext
      rw [PadicInt.coe_zero, ← hc0]
    have hw3 : (fun i => (u i : ℚ_[3]) * w3 i) ∈ L2 := (h w3).mp w3_mem_L2
    rcases hw3 with ⟨d0, b0', a2, hu0b, hb0', hu2⟩
    simp only [w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero] at hu0b hb0' hu2
    have hb0'z : b0' = 0 := by
      apply Subtype.ext
      rw [PadicInt.coe_zero, ← hb0']
    have ha0_eq : (3 * q0 + a1 : ℤ_[3]) = 3 * d0 + a2 := by
      apply Subtype.ext
      simp only [PadicInt.coe_add, PadicInt.coe_mul, coe_three]
      rw [hc0z, PadicInt.coe_zero, add_zero] at hu0a
      rw [hb0'z, PadicInt.coe_zero, add_zero] at hu0b
      rw [← hu0a, hu0b]
    have hd1_eq : a1 = 3 * (d0 - q0) + a2 := by
      have h1 : 3 * q0 + a1 = 3 * d0 + a2 := ha0_eq
      calc
        a1 = (3 * q0 + a1) - 3 * q0 := by ring
        _ = (3 * d0 + a2) - 3 * q0 := by rw [h1]
        _ = 3 * (d0 - q0) + a2 := by ring
    let inv2 : V := ![(u 0)⁻¹, (u 1)⁻¹, 0]
    have hinv2 : inv2 ∈ L2 := by
      refine (h inv2).mpr ?_
      have heq : (fun i => (u i : ℚ_[3]) * inv2 i) = w2 := by
        ext i; fin_cases i <;> simp [inv2, w2]
      rw [heq]
      exact w2_mem_L2
    rcases hinv2 with ⟨e0, b1, f0, hv0, hv1, hf0⟩
    simp only [inv2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv0 hv1 hf0
    have hf0z : f0 = 0 := by
      apply Subtype.ext
      rw [PadicInt.coe_zero, ← hf0]
    let inv3 : V := ![(u 0)⁻¹, 0, (u 2)⁻¹]
    have hinv3 : inv3 ∈ L2 := by
      refine (h inv3).mpr ?_
      have heq : (fun i => (u i : ℚ_[3]) * inv3 i) = w3 := by
        ext i; fin_cases i <;> simp [inv3, w3]
      rw [heq]
      exact w3_mem_L2
    rcases hinv3 with ⟨_, _, b2, _, _, hv2⟩
    simp only [inv3, Matrix.cons_val] at hv2
    refine ⟨3 * d0 + a2, a1, a2, 3 * e0 + b1, b1, b2, d0, d0 - q0,
      ?_, hu1.symm, hu2.symm, ?_, ?_, ?_, rfl, hd1_eq⟩
    · rw [hb0'z, PadicInt.coe_zero, add_zero] at hu0b
      rw [hu0b, PadicInt.coe_add, PadicInt.coe_mul, coe_three]
    · rw [hf0z, PadicInt.coe_zero, add_zero] at hv0
      rw [Units.val_inv_eq_inv_val, hv0, PadicInt.coe_add, PadicInt.coe_mul, coe_three]
    · rw [Units.val_inv_eq_inv_val, hv1]
    · rw [Units.val_inv_eq_inv_val, hv2]
  · intro h x
    constructor
    · exact stabPred_imp_L2 h
    · intro hux
      have hback := stabPred_imp_L2 (stabPred_inv h) hux
      have heq : (fun i => (((u i)⁻¹ : ℚ_[3]ˣ) : ℚ_[3]) * ((u i : ℚ_[3]) * x i)) = x := by
        ext i; simp
      rwa [heq] at hback

private lemma not_related_L1_L2 (u : Fin 3 → ℚ_[3]ˣ) : ¬ Related u L1 L2 := by
  intro h
  have hfwd : (fun i => (u i : ℚ_[3]) * v3 i) ∈ L2 := (h v3).mp v3_mem_L1
  rcases hfwd with ⟨a, b, c, hu0, _, _⟩
  simp only [v3, Matrix.cons_val_zero, mul_one] at hu0
  let a0 : ℤ_[3] := 3 * a + b + c
  have ha0 : (a0 : ℚ_[3]) = (u 0 : ℚ_[3]) := by
    rw [hu0]
    change ((3 * a + b + c : ℤ_[3]) : ℚ_[3]) = _
    simp only [PadicInt.coe_add, PadicInt.coe_mul, coe_three]
  let inv2 : V := ![(u 0)⁻¹, (u 1)⁻¹, 0]
  have hinv2 : inv2 ∈ L1 := by
    refine (h inv2).mpr ?_
    have heq : (fun i => (u i : ℚ_[3]) * inv2 i) = w2 := by
      ext i; fin_cases i <;> simp [inv2, w2]
    rw [heq]
    exact w2_mem_L2
  rcases hinv2 with ⟨p0, _, r, hv0, _, hr⟩
  simp only [inv2, Matrix.cons_val_zero, Matrix.cons_val] at hv0 hr
  have hrz : r = 0 := by
    apply Subtype.ext
    rw [PadicInt.coe_zero, ← hr]
  rw [hrz, PadicInt.coe_zero, add_zero] at hv0
  have hone : (1 : ℚ_[3]) = 3 * ((a0 * p0 : ℤ_[3]) : ℚ_[3]) := by
    calc
      (1 : ℚ_[3]) = (u 0 : ℚ_[3]) * (u 0 : ℚ_[3])⁻¹ := (mul_inv_cancel₀ (u 0).ne_zero).symm
      _ = (a0 : ℚ_[3]) * (3 * (p0 : ℚ_[3])) := by rw [ha0, hv0]
      _ = 3 * ((a0 * p0 : ℤ_[3]) : ℚ_[3]) := by rw [PadicInt.coe_mul]; ring
  have hnorm := congrArg norm hone
  simp only [norm_one, norm_mul] at hnorm
  have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 3))
  have hle : ‖((a0 * p0 : ℤ_[3]) : ℚ_[3])‖ ≤ 1 := (a0 * p0).property
  rw [h3] at hnorm
  have hcontra : (1 : ℝ) ≤ (3 : ℝ)⁻¹ * 1 := by
    calc
      (1 : ℝ) = (3 : ℝ)⁻¹ * ‖((a0 * p0 : ℤ_[3]) : ℚ_[3])‖ := hnorm
      _ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
  norm_num at hcontra

end

end Mo196474Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  intro hmain
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hres := hmain 3 (by norm_num) 3 Mo196474Disproof.L1 Mo196474Disproof.L2
    Mo196474Disproof.full_L1 Mo196474Disproof.full_L2 (fun u => by
      rw [Mo196474Disproof.related_L1_iff, Mo196474Disproof.related_L2_iff])
  rcases hres with ⟨u, hu⟩
  exact Mo196474Disproof.not_related_L1_L2 u hu
