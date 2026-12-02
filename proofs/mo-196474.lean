import OMAStatements.S_mo_196474

-- Problem: When do two lattices have the same stabilizer in the diagonal torus?
-- Upstream: formal-conjectures statements/mo-196474.lean:0 (declaration OMA.S_mo_196474.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Counterexample (n = 3, any p): the non-Gorenstein order O = Z_p + p Z_p^3 and the
-- lattice L = {x in Z_p^3 : x0 + x1 + x2 = 0 mod p} both have multiplier ring O,
-- hence the same stabilizer O^x in the diagonal torus, but L is not of the form t O.

namespace MO196474

variable {p : ℕ} [Fact p.Prime]

lemma ultra (a b : ℚ_[p]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := Padic.nonarchimedean a b

lemma add_lt (a b : ℚ_[p]) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (ultra a b) (max_lt ha hb)

lemma add_le (a b : ℚ_[p]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  le_trans (ultra a b) (max_le ha hb)

lemma mul_lt (a b : ℚ_[p]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  calc ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ < 1 := by simpa using hb

lemma mul_le (a b : ℚ_[p]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

lemma smul_eq (c : ℤ_[p]) (x : ℚ_[p]) : c • x = (c : ℚ_[p]) * x := Algebra.smul_def c x

lemma coe_le (c : ℤ_[p]) : ‖(c : ℚ_[p])‖ ≤ 1 := c.2

def PO (x : Fin 3 → ℚ_[p]) : Prop :=
  (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 - x 1‖ < 1 ∧ ‖x 1 - x 2‖ < 1

def PL (x : Fin 3 → ℚ_[p]) : Prop :=
  (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 + x 1 + x 2‖ < 1

lemma PO_mul {a b : Fin 3 → ℚ_[p]} (ha : PO a) (hb : PO b) : PO (fun i => a i * b i) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨fun i => mul_le _ _ (a1 i) (b1 i), ?_, ?_⟩
  · have e : a 0 * b 0 - a 1 * b 1 = a 0 * (b 0 - b 1) + (a 0 - a 1) * b 1 := by ring
    show ‖a 0 * b 0 - a 1 * b 1‖ < 1
    rw [e]
    exact add_lt _ _ (mul_lt _ _ (a1 0) b2) (by rw [mul_comm]; exact mul_lt _ _ (b1 1) a2)
  · have e : a 1 * b 1 - a 2 * b 2 = a 1 * (b 1 - b 2) + (a 1 - a 2) * b 2 := by ring
    show ‖a 1 * b 1 - a 2 * b 2‖ < 1
    rw [e]
    exact add_lt _ _ (mul_lt _ _ (a1 1) b3) (by rw [mul_comm]; exact mul_lt _ _ (b1 2) a3)

lemma PL_mul {a x : Fin 3 → ℚ_[p]} (ha : PO a) (hx : PL x) : PL (fun i => a i * x i) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨x1, x2⟩ := hx
  refine ⟨fun i => mul_le _ _ (a1 i) (x1 i), ?_⟩
  have e : a 0 * x 0 + a 1 * x 1 + a 2 * x 2
      = a 0 * (x 0 + x 1 + x 2) + (-(a 0 - a 1)) * (x 1 + x 2) + (-(a 1 - a 2)) * x 2 := by ring
  show ‖a 0 * x 0 + a 1 * x 1 + a 2 * x 2‖ < 1
  rw [e]
  refine add_lt _ _ (add_lt _ _ (mul_lt _ _ (a1 0) x2) ?_) ?_
  · rw [mul_comm]; exact mul_lt _ _ (add_le _ _ (x1 1) (x1 2)) (by rw [norm_neg]; exact a2)
  · rw [mul_comm]; exact mul_lt _ _ (x1 2) (by rw [norm_neg]; exact a3)

def O (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] (Fin 3 → ℚ_[p]) where
  carrier := {x | PO x}
  add_mem' := by
    intro a b ha hb
    obtain ⟨a1, a2, a3⟩ := ha
    obtain ⟨b1, b2, b3⟩ := hb
    refine ⟨fun i => add_le _ _ (a1 i) (b1 i), ?_, ?_⟩
    · have e : (a 0 + b 0) - (a 1 + b 1) = (a 0 - a 1) + (b 0 - b 1) := by ring
      show ‖(a 0 + b 0) - (a 1 + b 1)‖ < 1
      rw [e]; exact add_lt _ _ a2 b2
    · have e : (a 1 + b 1) - (a 2 + b 2) = (a 1 - a 2) + (b 1 - b 2) := by ring
      show ‖(a 1 + b 1) - (a 2 + b 2)‖ < 1
      rw [e]; exact add_lt _ _ a3 b3
  zero_mem' := by
    refine ⟨fun i => ?_, ?_, ?_⟩ <;> simp
  smul_mem' := by
    intro c x hx
    obtain ⟨x1, x2, x3⟩ := hx
    refine ⟨fun i => ?_, ?_, ?_⟩
    · show ‖c • x i‖ ≤ 1
      rw [smul_eq]; exact mul_le _ _ (coe_le c) (x1 i)
    · show ‖c • x 0 - c • x 1‖ < 1
      rw [smul_eq, smul_eq, ← mul_sub]; exact mul_lt _ _ (coe_le c) x2
    · show ‖c • x 1 - c • x 2‖ < 1
      rw [smul_eq, smul_eq, ← mul_sub]; exact mul_lt _ _ (coe_le c) x3

def L (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] (Fin 3 → ℚ_[p]) where
  carrier := {x | PL x}
  add_mem' := by
    intro a b ha hb
    obtain ⟨a1, a2⟩ := ha
    obtain ⟨b1, b2⟩ := hb
    refine ⟨fun i => add_le _ _ (a1 i) (b1 i), ?_⟩
    have e : (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) = (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) := by
      ring
    show ‖(a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2)‖ < 1
    rw [e]; exact add_lt _ _ a2 b2
  zero_mem' := by
    refine ⟨fun i => ?_, ?_⟩ <;> simp
  smul_mem' := by
    intro c x hx
    obtain ⟨x1, x2⟩ := hx
    refine ⟨fun i => ?_, ?_⟩
    · show ‖c • x i‖ ≤ 1
      rw [smul_eq]; exact mul_le _ _ (coe_le c) (x1 i)
    · show ‖c • x 0 + c • x 1 + c • x 2‖ < 1
      rw [smul_eq, smul_eq, smul_eq, ← mul_add, ← mul_add]; exact mul_lt _ _ (coe_le c) x2

lemma mem_O (x : Fin 3 → ℚ_[p]) : x ∈ O p ↔ PO x := Iff.rfl

lemma mem_L (x : Fin 3 → ℚ_[p]) : x ∈ L p ↔ PL x := Iff.rfl

lemma full_of (M : Submodule ℤ_[p] (Fin 3 → ℚ_[p])) (h1 : ∀ x ∈ M, ∀ i, ‖x i‖ ≤ 1)
    (h2 : ∀ i, Pi.single i (p : ℚ_[p]) ∈ M) : OMA.S_mo_196474.Full M := by
  refine ⟨?_, ?_⟩
  · let f : M →ₗ[ℤ_[p]] (Fin 3 → ℤ_[p]) :=
      { toFun := fun x i => ⟨x.1 i, h1 x.1 x.2 i⟩
        map_add' := by
          intro x y
          funext i
          exact Subtype.ext rfl
        map_smul' := by
          intro c x
          funext i
          exact Subtype.ext (smul_eq c (x.1 i)) }
    refine Module.Finite.of_injective f ?_
    intro x y hxy
    apply Subtype.ext
    funext i
    have := congrArg (fun g => ((g i : ℤ_[p]) : ℚ_[p])) hxy
    exact this
  · have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    have e : x = ∑ i, (x i * (p : ℚ_[p])⁻¹) • Pi.single i (p : ℚ_[p]) := by
      funext j
      simp [Pi.single_apply, hp]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (h2 i))

lemma hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one

lemma single_lt (i j : Fin 3) : ‖(Pi.single i (p : ℚ_[p]) : Fin 3 → ℚ_[p]) j‖ < 1 := by
  rw [Pi.single_apply]
  split_ifs
  · exact hp1
  · simp

lemma full_O : OMA.S_mo_196474.Full (O p) := by
  refine full_of _ (fun x hx i => hx.1 i) (fun i => (mem_O _).mpr ⟨fun j => (single_lt i j).le, ?_, ?_⟩)
  · rw [sub_eq_add_neg]
    exact add_lt _ _ (single_lt i 0) (by rw [norm_neg]; exact single_lt i 1)
  · rw [sub_eq_add_neg]
    exact add_lt _ _ (single_lt i 1) (by rw [norm_neg]; exact single_lt i 2)

lemma full_L : OMA.S_mo_196474.Full (L p) := by
  refine full_of _ (fun x hx i => hx.1 i) (fun i => (mem_L _).mpr ⟨fun j => (single_lt i j).le, ?_⟩)
  exact add_lt _ _ (add_lt _ _ (single_lt i 0) (single_lt i 1)) (single_lt i 2)
lemma one_PO : PO (fun _ : Fin 3 => (1 : ℚ_[p])) := by
  refine ⟨fun i => ?_, ?_, ?_⟩ <;> simp

lemma e1_PL : PL (p := p) ![1, -1, 0] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · simp

lemma e2_PL : PL (p := p) ![0, 1, -1] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · simp

lemma key (W : Fin 3 → ℚ_[p]) (h1 : PL (fun i => W i * (![1, -1, 0] : Fin 3 → ℚ_[p]) i))
    (h2 : PL (fun i => W i * (![0, 1, -1] : Fin 3 → ℚ_[p]) i)) : PO W := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  have w0 : ‖W 0‖ ≤ 1 := by simpa using a1 0
  have w1 : ‖W 1‖ ≤ 1 := by simpa using a1 1
  have w2 : ‖W 2‖ ≤ 1 := by simpa using b1 2
  have d01 : ‖W 0 - W 1‖ < 1 := by
    have e : W 0 * (![1, -1, 0] : Fin 3 → ℚ_[p]) 0 + W 1 * (![1, -1, 0] : Fin 3 → ℚ_[p]) 1
        + W 2 * (![1, -1, 0] : Fin 3 → ℚ_[p]) 2 = W 0 - W 1 := by
      simp <;> ring
    have := a2
    simp only [] at this
    rw [e] at this
    exact this
  have d12 : ‖W 1 - W 2‖ < 1 := by
    have e : W 0 * (![0, 1, -1] : Fin 3 → ℚ_[p]) 0 + W 1 * (![0, 1, -1] : Fin 3 → ℚ_[p]) 1
        + W 2 * (![0, 1, -1] : Fin 3 → ℚ_[p]) 2 = W 1 - W 2 := by
      simp <;> ring
    have := b2
    simp only [] at this
    rw [e] at this
    exact this
  refine ⟨fun i => ?_, d01, d12⟩
  fin_cases i
  · exact w0
  · exact w1
  · exact w2

lemma relO (u : Fin 3 → ℚ_[p]ˣ) : OMA.S_mo_196474.Related u (O p) (O p) ↔
    (PO (fun i => (u i : ℚ_[p])) ∧ PO (fun i => (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) := by
  unfold OMA.S_mo_196474.Related
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := (h (fun _ => 1)).mp one_PO
      simp only [mul_one] at this
      exact this
    · refine (h _).mpr ?_
      have e : (fun i => (u i : ℚ_[p]) * (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])) = fun _ => (1 : ℚ_[p]) := by
        funext i; exact Units.mul_inv (u i)
      show PO (fun i => (u i : ℚ_[p]) * (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))
      rw [e]; exact one_PO
  · rintro ⟨hU, hV⟩ x
    constructor
    · intro hx; exact PO_mul hU hx
    · intro hx
      have e : x = fun i => (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * ((u i : ℚ_[p]) * x i) := by
        funext i; rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [mem_O, e]; exact PO_mul hV hx

lemma relL (u : Fin 3 → ℚ_[p]ˣ) : OMA.S_mo_196474.Related u (L p) (L p) ↔
    (PO (fun i => (u i : ℚ_[p])) ∧ PO (fun i => (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) := by
  unfold OMA.S_mo_196474.Related
  constructor
  · intro h
    refine ⟨key _ ((h _).mp e1_PL) ((h _).mp e2_PL), key _ ?_ ?_⟩
    · refine (h _).mpr ?_
      have e : (fun i => (u i : ℚ_[p]) * ((((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (![1, -1, 0] : Fin 3 → ℚ_[p]) i))
          = ![1, -1, 0] := by
        funext i; rw [← mul_assoc, Units.mul_inv, one_mul]
      show PL (fun i => (u i : ℚ_[p]) * ((((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (![1, -1, 0] : Fin 3 → ℚ_[p]) i))
      rw [e]; exact e1_PL
    · refine (h _).mpr ?_
      have e : (fun i => (u i : ℚ_[p]) * ((((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (![0, 1, -1] : Fin 3 → ℚ_[p]) i))
          = ![0, 1, -1] := by
        funext i; rw [← mul_assoc, Units.mul_inv, one_mul]
      show PL (fun i => (u i : ℚ_[p]) * ((((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (![0, 1, -1] : Fin 3 → ℚ_[p]) i))
      rw [e]; exact e2_PL
  · rintro ⟨hU, hV⟩ x
    constructor
    · intro hx; exact PL_mul hU hx
    · intro hx
      have e : x = fun i => (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * ((u i : ℚ_[p]) * x i) := by
        funext i; rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [mem_L, e]; exact PL_mul hV hx

lemma not_rel (u : Fin 3 → ℚ_[p]ˣ) : ¬ OMA.S_mo_196474.Related u (O p) (L p) := by
  unfold OMA.S_mo_196474.Related
  intro h
  have hU : PL (fun i => (u i : ℚ_[p]) * 1) := (h (fun _ => 1)).mp one_PO
  have u1 : ‖(u 1 : ℚ_[p])‖ ≤ 1 := by simpa using hU.1 1
  have hV : PO (fun i => (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (![1, -1, 0] : Fin 3 → ℚ_[p]) i) := by
    refine (h _).mpr ?_
    have e : (fun i => (u i : ℚ_[p]) * ((((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (![1, -1, 0] : Fin 3 → ℚ_[p]) i))
        = ![1, -1, 0] := by
      funext i; rw [← mul_assoc, Units.mul_inv, one_mul]
    show PL (fun i => (u i : ℚ_[p]) * ((((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (![1, -1, 0] : Fin 3 → ℚ_[p]) i))
    rw [e]; exact e1_PL
  have v1 : ‖(((u 1)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ < 1 := by simpa using hV.2.2
  have h1 : ‖(u 1 : ℚ_[p]) * (((u 1)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ < 1 := mul_lt _ _ u1 v1
  rw [Units.mul_inv, norm_one] at h1
  exact lt_irrefl _ h1

end MO196474

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := h 3 (by norm_num) 3 (MO196474.O 3) (MO196474.L 3) MO196474.full_O
    MO196474.full_L (fun u => (MO196474.relO u).trans (MO196474.relL u).symm)
  exact MO196474.not_rel u hu
