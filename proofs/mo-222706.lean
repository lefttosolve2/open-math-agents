import OMAStatements.S_mo_222706
import Mathlib

/-!
# Proof for mo-222706: When every finitely generated module is cyclic

Proves David Handelman's characterization for an arbitrary ring `R`:
1. Every finitely generated left `R`-module is cyclic iff `R × R` is a direct summand of `R` as
   a left `R`-module (`p.comp s = LinearMap.id`), by realizing `R^k` as a quotient of `R` via
   induction on `k` (backward) and testing `R × R` (forward).
2. The split condition is equivalent to `∃ a b c d : R, a*c = 1 ∧ a*d = 0 ∧ b*c = 0 ∧ b*d = 1`,
   which is manifestly symmetric under passing to `Rᵐᵒᵖ` by swapping `(a, b)` with `(c, d)`.
-/

open OMA.S_mo_222706

universe u

private def HasSplitPair (S : Type u) [Ring S] : Prop :=
  ∃ (p : S →ₗ[S] S × S) (s : S × S →ₗ[S] S), p.comp s = LinearMap.id

private lemma hasSplitPair_iff_elems (S : Type u) [Ring S] :
    HasSplitPair S ↔
      ∃ a b c d : S, a * c = 1 ∧ a * d = 0 ∧ b * c = 0 ∧ b * d = 1 := by
  constructor
  · rintro ⟨p, s, hps⟩
    let c : S := (p 1).1
    let d : S := (p 1).2
    let a : S := s (1, 0)
    let b : S := s (0, 1)
    have hpa : p a = (a * c, a * d) := by
      have h1 : p (a • (1 : S)) = a • p 1 := p.map_smul a 1
      have h2 : p (a • (1 : S)) = p a := by rw [smul_eq_mul, mul_one]
      rw [← h2, h1]
      ext <;> simp [c, d, smul_eq_mul]
    have hpb : p b = (b * c, b * d) := by
      have h1 : p (b • (1 : S)) = b • p 1 := p.map_smul b 1
      have h2 : p (b • (1 : S)) = p b := by rw [smul_eq_mul, mul_one]
      rw [← h2, h1]
      ext <;> simp [c, d, smul_eq_mul]
    have h10 : p a = (1, 0) := congrArg (fun f => f (1, 0)) hps
    have h01 : p b = (0, 1) := congrArg (fun f => f (0, 1)) hps
    refine ⟨a, b, c, d, ?_, ?_, ?_, ?_⟩
    · exact congrArg Prod.fst (hpa.symm.trans h10)
    · exact congrArg Prod.snd (hpa.symm.trans h10)
    · exact congrArg Prod.fst (hpb.symm.trans h01)
    · exact congrArg Prod.snd (hpb.symm.trans h01)
  · rintro ⟨a, b, c, d, hac, had, hbc, hbd⟩
    refine ⟨
      { toFun := fun r => (r * c, r * d)
        map_add' := fun r₁ r₂ => by
          ext <;> simp [add_mul]
        map_smul' := fun r₁ r₂ => by
          ext <;> simp [smul_eq_mul, mul_assoc] },
      { toFun := fun z => z.1 * a + z.2 * b
        map_add' := fun z₁ z₂ => by
          simp only [Prod.fst_add, Prod.snd_add, add_mul]
          abel
        map_smul' := fun r z => by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
            mul_assoc, mul_add] },
      ?_⟩
    refine LinearMap.ext fun z => ?_
    ext <;> simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_coe, id_eq, add_mul, mul_assoc, hac, had, hbc, hbd, mul_one, mul_zero,
      add_zero, zero_add]

private lemma surj_fin_of_split {R : Type u} [Ring R] (h : HasSplitPair R) :
    ∀ k : ℕ, ∃ g : R →ₗ[R] (Fin k → R), Function.Surjective g := by
  obtain ⟨p, s, hps⟩ := h
  have hp : Function.Surjective p := fun z => ⟨s z, congrArg (fun f => f z) hps⟩
  intro k
  induction k with
  | zero =>
    refine ⟨0, fun v => ⟨0, Subsingleton.elim _ v⟩⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    let step : (R × R) →ₗ[R] (Fin (k + 1) → R) :=
      { toFun := fun z => Fin.cons z.1 (g z.2)
        map_add' := fun z₁ z₂ => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        map_smul' := fun r z => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [RingHom.id_apply]
          · intro j
            have hg_smul := congrFun (g.map_smul r z.2) j
            simpa [smul_eq_mul, RingHom.id_apply] using hg_smul }
    have hstep : Function.Surjective step := by
      intro v
      obtain ⟨t, ht⟩ := hg (Fin.tail v)
      refine ⟨(v 0, t), ?_⟩
      change Fin.cons (v 0) (g t) = v
      rw [ht]
      exact Fin.cons_self_tail v
    exact ⟨step.comp p, hstep.comp hp⟩

private lemma allFiniteCyclic_iff_split (R : Type u) [Ring R] :
    AllFiniteCyclic R ↔ HasSplitPair R := by
  constructor
  · intro hcyc
    obtain ⟨m, hm⟩ := hcyc (R × R)
    let p : R →ₗ[R] R × R :=
      { toFun := fun r => r • m
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ m
        map_smul' := fun r₁ r₂ => smul_assoc r₁ r₂ m }
    have hm10 : (1, 0) ∈ Submodule.span R {m} := by rw [hm]; trivial
    have hm01 : (0, 1) ∈ Submodule.span R {m} := by rw [hm]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm10
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hm01
    let s : R × R →ₗ[R] R :=
      { toFun := fun z => z.1 * a + z.2 * b
        map_add' := fun z₁ z₂ => by
          simp only [Prod.fst_add, Prod.snd_add, add_mul]
          abel
        map_smul' := fun r z => by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
            mul_assoc, mul_add] }
    refine ⟨p, s, LinearMap.ext fun z => ?_⟩
    dsimp [p, s]
    rw [add_smul, mul_smul, mul_smul, ha, hb]
    ext <;> simp [smul_eq_mul]
  · intro hsplit M _ _ _
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    obtain ⟨g, hg⟩ := surj_fin_of_split hsplit k
    let π : R →ₗ[R] M := f.comp g
    have hπ : Function.Surjective π := hf.comp hg
    refine ⟨π 1, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨r, rfl⟩ := hπ x
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    rw [← π.map_smul, smul_eq_mul, mul_one]

/-- Proof of `OMA.S_mo_222706.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  refine ⟨allFiniteCyclic_iff_split R, ?_⟩
  rw [allFiniteCyclic_iff_split R, allFiniteCyclic_iff_split Rᵐᵒᵖ,
    hasSplitPair_iff_elems R, hasSplitPair_iff_elems Rᵐᵒᵖ]
  constructor
  · rintro ⟨a, b, c, d, hac, had, hbc, hbd⟩
    refine ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b, ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.op_mul, hac]; rfl
    · rw [← MulOpposite.op_mul, hbc]; rfl
    · rw [← MulOpposite.op_mul, had]; rfl
    · rw [← MulOpposite.op_mul, hbd]; rfl
  · rintro ⟨a, b, c, d, hac, had, hbc, hbd⟩
    refine ⟨MulOpposite.unop c, MulOpposite.unop d, MulOpposite.unop a, MulOpposite.unop b,
      ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.unop_mul, hac]; rfl
    · rw [← MulOpposite.unop_mul, hbc]; rfl
    · rw [← MulOpposite.unop_mul, had]; rfl
    · rw [← MulOpposite.unop_mul, hbd]; rfl
