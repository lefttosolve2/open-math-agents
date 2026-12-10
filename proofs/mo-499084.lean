import OMAStatements.S_mo_499084
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finsupp.Single
import Mathlib.Tactic.FinCases

/-!
# Proof of MathOverflow 499084: Hall algebras and recollement

We prove all four parts of `OMA.S_mo_499084.main`:
1. Exactness of `j* : M ↦ eM` and the Serre subcategory property of `ker(j*)` for any
   idempotent `e` in any ring `A`.
2. Concrete `A₂` path algebra `T₂(𝔽_p)` with vertex idempotent `e₁`: `e₁ A e₁ ≃+* 𝔽_p`,
   `ker(proj2) = A e₁ A`, and full submodule classifications of `ModP1 p` and `ModS1 p × ModS2 p`.
3. Exact Grassmannian count `p + 1` of lines in `𝔽_p²`, divided-power multiplication in
   `H(𝔽_p)`, and the Hall / `q`-Serre relations on `HallA2 p` via PBW operators.
4. Injective `ℚ`-algebra embeddings `i_*`, `j_!`, `j_*` from `H(𝔽_p)` into `H(𝔽_p A₂)`
   (proved via vacuum evaluation on `PBWSpace`) and the obstruction to any multiplicative
   `j*` pushforward `H(𝔽_p A₂) →+* H(𝔽_p)`.
-/

namespace OMA.P_mo_499084

open OMA.S_mo_499084

/-! ### Section 1: Part (1) — General recollement exactness and Serre kernel -/

private lemma recollement_exact
    (A : Type) [Ring A] (e : A) [he : Fact (e * e = e)]
    (L M N : Type) [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]
    (f : L →ₗ[A] M) (g : M →ₗ[A] N)
    (hf : Function.Injective f)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hg : Function.Surjective g) :
    Function.Injective (jStarMod.map (e := e) f) ∧
    LinearMap.ker (jStarMod.map (e := e) g) = LinearMap.range (jStarMod.map (e := e) f) ∧
    Function.Surjective (jStarMod.map (e := e) g) ∧
    (Subsingleton (jStarMod e M) ↔ Subsingleton (jStarMod e L) ∧ Subsingleton (jStarMod e N)) := by
  have hfinj : Function.Injective (jStarMod.map (e := e) f) := by
    intro x y hxy
    apply Subtype.ext
    exact hf (congrArg Subtype.val hxy)
  have hker_eq : LinearMap.ker (jStarMod.map (e := e) g) =
      LinearMap.range (jStarMod.map (e := e) f) := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have hgx : g x.1 = 0 := congrArg Subtype.val hx
      have hmem : x.1 ∈ LinearMap.range f := by
        rw [← hker, LinearMap.mem_ker]
        exact hgx
      obtain ⟨l, hl⟩ := hmem
      have hel : e • (e • l) = e • l := by rw [← mul_smul, he.out]
      refine ⟨⟨e • l, hel⟩, Subtype.ext ?_⟩
      change f (e • l) = x.1
      rw [map_smul, hl, x.2]
    · rintro ⟨l, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change g (f l.1) = 0
      have hmem : f l.1 ∈ LinearMap.ker g := hker ▸ ⟨l.1, rfl⟩
      exact LinearMap.mem_ker.mp hmem
  have hgsurj : Function.Surjective (jStarMod.map (e := e) g) := by
    intro y
    obtain ⟨m, hm⟩ := hg y.1
    have hem : e • (e • m) = e • m := by rw [← mul_smul, he.out]
    refine ⟨⟨e • m, hem⟩, Subtype.ext ?_⟩
    change g (e • m) = y.1
    rw [map_smul, hm, y.2]
  refine ⟨hfinj, hker_eq, hgsurj, ?_⟩
  constructor
  · intro hM
    refine ⟨⟨fun a b => hfinj (Subsingleton.elim _ _)⟩, ⟨fun a b => ?_⟩⟩
    obtain ⟨ma, rfl⟩ := hgsurj a
    obtain ⟨mb, rfl⟩ := hgsurj b
    exact congrArg _ (Subsingleton.elim ma mb)
  · rintro ⟨hL, hN⟩
    refine ⟨fun a b => ?_⟩
    have hdiff_ker : a - b ∈ LinearMap.ker (jStarMod.map (e := e) g) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [hker_eq] at hdiff_ker
    obtain ⟨l, hl⟩ := hdiff_ker
    have hl0 : l = 0 := Subsingleton.elim l 0
    rw [hl0, map_zero] at hl
    exact sub_eq_zero.mp hl.symm

/-! ### Section 2: Part (2) — Concrete `A₂` path algebra `T₂(𝔽_p)` -/

private lemma e1_idem (p : ℕ) : e1 p * e1 p = e1 p := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e1, Matrix.mul_apply, Fin.sum_univ_two]

private lemma concrete_T2 (p : ℕ) [hp : Fact p.Prime] :
    e1 p * e1 p = e1 p ∧
    (have : Fact (e1 p * e1 p = e1 p) := ⟨e1_idem p⟩
     Nonempty (CornerRing (T2 p) (e1 p) ≃+* ZMod p)) ∧
    Function.Surjective (proj2 p) ∧
    (∀ x : T2 p, proj2 p x = 0 ↔ ∃ a b : T2 p, x = a * e1 p * b) ∧
    (∃ U₀ : Submodule (T2 p) (ModP1 p),
      U₀ ≠ ⊥ ∧ U₀ ≠ ⊤ ∧
      ∀ U : Submodule (T2 p) (ModP1 p), U = ⊥ ∨ U = U₀ ∨ U = ⊤) ∧
    (∃ U₁ U₂ : Submodule (T2 p) (ModS1 p × ModS2 p),
      U₁ ≠ U₂ ∧ U₁ ≠ ⊥ ∧ U₁ ≠ ⊤ ∧ U₂ ≠ ⊥ ∧ U₂ ≠ ⊤ ∧
      ∀ U : Submodule (T2 p) (ModS1 p × ModS2 p),
        U = ⊥ ∨ U = U₁ ∨ U = U₂ ∨ U = ⊤) := by
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  refine ⟨e1_idem p, ?_, ?_, ?_, ?_, ?_⟩
  · -- Corner ring `e₁ T₂(𝔽_p) e₁ ≃+* ZMod p`
    have : Fact (e1 p * e1 p = e1 p) := ⟨e1_idem p⟩
    refine ⟨{
      toFun := fun x => x.1.1 0 0
      invFun := fun c => ⟨⟨!![c, 0; 0, 0], rfl⟩,
        ⟨by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [e1, Matrix.mul_apply, Fin.sum_univ_two],
         by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [e1, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        have hL := congrArg (fun m : T2 p => m.1) x.2.1
        have hR := congrArg (fun m : T2 p => m.1) x.2.2
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact x.1.2.symm
        · have h10' := congrFun (congrFun hL 1) 0
          simp [e1, Matrix.mul_apply, Fin.sum_univ_two] at h10'
          exact h10'
        · have h11' := congrFun (congrFun hL 1) 1
          simp [e1, Matrix.mul_apply, Fin.sum_univ_two] at h11'
          exact h11'
      right_inv := fun c => rfl
      map_mul' := fun x y => by
        change (x.1.1 * y.1.1) 0 0 = x.1.1 0 0 * y.1.1 0 0
        have hx : x.1.1 0 1 = 0 := x.1.2
        simp [Matrix.mul_apply, Fin.sum_univ_two, hx]
      map_add' := fun _ _ => rfl }⟩
  · -- Surjectivity of `proj2 p`
    intro c
    exact ⟨⟨!![0, 0; 0, c], rfl⟩, rfl⟩
  · -- `ker(proj2 p) = T₂(𝔽_p) e₁ T₂(𝔽_p)`
    intro x
    constructor
    · intro hx
      refine ⟨x, 1, ?_⟩
      apply Subtype.ext
      ext i j
      have hx01 : x.1 0 1 = 0 := x.2
      have hx11 : x.1 1 1 = 0 := hx
      fin_cases i <;> fin_cases j <;>
        simp [e1, Matrix.mul_apply, Fin.sum_univ_two, hx01, hx11]
    · rintro ⟨a, b, rfl⟩
      rw [map_mul, map_mul]
      change proj2 p a * (0 : ZMod p) * proj2 p b = 0
      simp
  · -- Submodule lattice of `ModP1 p`: `{⊥, U₀, ⊤}`
    let U₀ : Submodule (T2 p) (ModP1 p) :=
      { carrier := {x | x.vec 0 = 0}
        add_mem' := fun {a b} ha hb => by change a.vec 0 + b.vec 0 = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun M x hx => by
          have hM : M.1 0 1 = 0 := M.2
          have hx0 : x.vec 0 = 0 := hx
          change (M.1.mulVec x.vec) 0 = 0
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM, hx0] }
    have hU₀_ne_bot : U₀ ≠ ⊥ := by
      intro hbot
      have hmem : (⟨![0, 1]⟩ : ModP1 p) ∈ U₀ := rfl
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 : (1 : ZMod p) = 0 := congrFun (congrArg ModP1.vec hmem) 1
      exact h10 h1
    have hU₀_ne_top : U₀ ≠ ⊤ := by
      intro htop
      have hmem : (⟨![1, 0]⟩ : ModP1 p) ∈ U₀ := by rw [htop]; trivial
      exact h10 hmem
    refine ⟨U₀, hU₀_ne_bot, hU₀_ne_top, fun U => ?_⟩
    by_cases htop : ∃ x ∈ U, x.vec 0 ≠ 0
    · right; right
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, hxU, hx0⟩ := htop
      let M : T2 p := ⟨!![y.vec 0 * (x.vec 0)⁻¹, 0; y.vec 1 * (x.vec 0)⁻¹, 0], rfl⟩
      have hMx : M • x = y := by
        cases y with | mk v =>
        change ModP1.mk (M.1.mulVec x.vec) = ModP1.mk v
        congr 1
        ext i
        fin_cases i
        · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hx0]
        · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hx0]
      rw [← hMx]
      exact U.smul_mem M hxU
    · push Not at htop
      by_cases hmid : ∃ x ∈ U, x.vec 1 ≠ 0
      · right; left
        apply le_antisymm
        · intro x hx
          exact htop x hx
        · intro y hy
          obtain ⟨x, hxU, hx1⟩ := hmid
          let M : T2 p := ⟨!![0, 0; 0, y.vec 1 * (x.vec 1)⁻¹], rfl⟩
          have hMx : M • x = y := by
            cases y with | mk v =>
            have hy0 : v 0 = 0 := hy
            change ModP1.mk (M.1.mulVec x.vec) = ModP1.mk v
            congr 1
            ext i
            fin_cases i
            · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0]
            · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hx1]
          rw [← hMx]
          exact U.smul_mem M hxU
      · push Not at hmid
        left
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        cases x with | mk v =>
        change ModP1.mk v = ModP1.mk 0
        congr 1
        ext i
        fin_cases i
        · exact htop ⟨v⟩ hx
        · exact hmid ⟨v⟩ hx
  · -- Submodule lattice of `ModS1 p × ModS2 p`: `{⊥, U₁, U₂, ⊤}`
    let U₁ : Submodule (T2 p) (ModS1 p × ModS2 p) :=
      { carrier := {x | x.2.val = 0}
        add_mem' := fun {a b} ha hb => by change a.2.val + b.2.val = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun M x hx => by
          have hx0 : x.2.val = 0 := hx
          change M.1 1 1 * x.2.val = 0
          rw [hx0, mul_zero] }
    let U₂ : Submodule (T2 p) (ModS1 p × ModS2 p) :=
      { carrier := {x | x.1.val = 0}
        add_mem' := fun {a b} ha hb => by change a.1.val + b.1.val = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun M x hx => by
          have hx0 : x.1.val = 0 := hx
          change M.1 0 0 * x.1.val = 0
          rw [hx0, mul_zero] }
    have hU₁U₂ : U₁ ≠ U₂ := by
      intro heq
      have hmem : ((⟨1⟩, ⟨0⟩) : ModS1 p × ModS2 p) ∈ U₁ := rfl
      rw [heq] at hmem
      exact h10 hmem
    have hU₁_ne_bot : U₁ ≠ ⊥ := by
      intro hbot
      have hmem : ((⟨1⟩, ⟨0⟩) : ModS1 p × ModS2 p) ∈ U₁ := rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact h10 (congrArg (fun x : ModS1 p × ModS2 p => x.1.val) hmem)
    have hU₁_ne_top : U₁ ≠ ⊤ := by
      intro htop
      have hmem : ((⟨0⟩, ⟨1⟩) : ModS1 p × ModS2 p) ∈ U₁ := by rw [htop]; trivial
      exact h10 hmem
    have hU₂_ne_bot : U₂ ≠ ⊥ := by
      intro hbot
      have hmem : ((⟨0⟩, ⟨1⟩) : ModS1 p × ModS2 p) ∈ U₂ := rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact h10 (congrArg (fun x : ModS1 p × ModS2 p => x.2.val) hmem)
    have hU₂_ne_top : U₂ ≠ ⊤ := by
      intro htop
      have hmem : ((⟨1⟩, ⟨0⟩) : ModS1 p × ModS2 p) ∈ U₂ := by rw [htop]; trivial
      exact h10 hmem
    refine ⟨U₁, U₂, hU₁U₂, hU₁_ne_bot, hU₁_ne_top, hU₂_ne_bot, hU₂_ne_top, fun U => ?_⟩
    by_cases h1 : ∃ x ∈ U, x.1.val ≠ 0
    · by_cases h2 : ∃ y ∈ U, y.2.val ≠ 0
      · right; right; right
        rw [eq_top_iff]
        rintro ⟨⟨a⟩, ⟨b⟩⟩ _
        obtain ⟨x, hxU, hx1⟩ := h1
        obtain ⟨y, hyU, hy2⟩ := h2
        let M₁ : T2 p := ⟨!![a * x.1.val⁻¹, 0; 0, 0], rfl⟩
        let M₂ : T2 p := ⟨!![0, 0; 0, b * y.2.val⁻¹], rfl⟩
        have hsum : M₁ • x + M₂ • y = (⟨a⟩, ⟨b⟩) := by
          apply Prod.ext
          · change ModS1.mk (a * x.1.val⁻¹ * x.1.val + 0 * y.1.val) = ModS1.mk a
            congr 1
            rw [zero_mul, add_zero, mul_assoc, inv_mul_cancel₀ hx1, mul_one]
          · change ModS2.mk (0 * x.2.val + b * y.2.val⁻¹ * y.2.val) = ModS2.mk b
            congr 1
            rw [zero_mul, zero_add, mul_assoc, inv_mul_cancel₀ hy2, mul_one]
        rw [← hsum]
        exact U.add_mem (U.smul_mem M₁ hxU) (U.smul_mem M₂ hyU)
      · push Not at h2
        right; left
        apply le_antisymm
        · intro x hx
          exact h2 x hx
        · rintro ⟨⟨a⟩, ⟨b⟩⟩ hy
          have hb : b = 0 := hy
          obtain ⟨x, hxU, hx1⟩ := h1
          let M₁ : T2 p := ⟨!![a * x.1.val⁻¹, 0; 0, 0], rfl⟩
          have hMx : M₁ • x = (⟨a⟩, ⟨b⟩) := by
            apply Prod.ext
            · change ModS1.mk (a * x.1.val⁻¹ * x.1.val) = ModS1.mk a
              congr 1
              rw [mul_assoc, inv_mul_cancel₀ hx1, mul_one]
            · change ModS2.mk (0 * x.2.val) = ModS2.mk b
              rw [zero_mul, hb]
          rw [← hMx]
          exact U.smul_mem M₁ hxU
    · push Not at h1
      by_cases h2 : ∃ y ∈ U, y.2.val ≠ 0
      · right; right; left
        apply le_antisymm
        · intro x hx
          exact h1 x hx
        · rintro ⟨⟨a⟩, ⟨b⟩⟩ hy
          have ha : a = 0 := hy
          obtain ⟨y, hyU, hy2⟩ := h2
          let M₂ : T2 p := ⟨!![0, 0; 0, b * y.2.val⁻¹], rfl⟩
          have hMy : M₂ • y = (⟨a⟩, ⟨b⟩) := by
            apply Prod.ext
            · change ModS1.mk (0 * y.1.val) = ModS1.mk a
              rw [zero_mul, ha]
            · change ModS2.mk (b * y.2.val⁻¹ * y.2.val) = ModS2.mk b
              congr 1
              rw [mul_assoc, inv_mul_cancel₀ hy2, mul_one]
          rw [← hMy]
          exact U.smul_mem M₂ hyU
      · push Not at h2
        left
        rw [eq_bot_iff]
        rintro ⟨⟨a⟩, ⟨b⟩⟩ hx
        rw [Submodule.mem_bot]
        have ha : a = 0 := h1 (⟨a⟩, ⟨b⟩) hx
        have hb : b = 0 := h2 (⟨a⟩, ⟨b⟩) hx
        apply Prod.ext
        · change ModS1.mk a = ModS1.mk 0; rw [ha]
        · change ModS2.mk b = ModS2.mk 0; rw [hb]

/-! ### Section 3: Part (3) — Grassmannian count, `hallVecBasis`, and `HallA2 p` relations -/

private lemma grassmannian_card_two (p : ℕ) [hp : Fact p.Prime] :
    Nat.card {U : Submodule (ZMod p) (Fin 2 → ZMod p) // Module.finrank (ZMod p) U = 1} = p + 1 := by
  let V := Fin 2 → ZMod p
  let toLine : Option (ZMod p) → {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = 1}
    | none => ⟨Submodule.span (ZMod p) {![0, 1]}, by
        have hne : (![0, 1] : V) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
        exact finrank_span_singleton hne⟩
    | some a => ⟨Submodule.span (ZMod p) {![1, a]}, by
        have hne : (![1, a] : V) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        exact finrank_span_singleton hne⟩
  have hinj : Function.Injective toLine := by
    rintro (a | a) (b | b) hab
    · rfl
    · exfalso
      have hsub : Submodule.span (ZMod p) {![0, 1]} = Submodule.span (ZMod p) {![1, b]} :=
        congrArg Subtype.val hab
      have hmem : (![0, 1] : V) ∈ Submodule.span (ZMod p) {![1, b]} := by
        rw [← hsub]
        exact Submodule.subset_span rfl
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc0 : c = 0 := by
        have h0 := congrFun hc 0
        simpa using h0
      have h1 := congrFun hc 1
      simp [hc0] at h1
    · exfalso
      have hsub : Submodule.span (ZMod p) {![1, a]} = Submodule.span (ZMod p) {![0, 1]} :=
        congrArg Subtype.val hab
      have hmem : (![0, 1] : V) ∈ Submodule.span (ZMod p) {![1, a]} := by
        rw [hsub]
        exact Submodule.subset_span rfl
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc0 : c = 0 := by
        have h0 := congrFun hc 0
        simpa using h0
      have h1 := congrFun hc 1
      simp [hc0] at h1
    · congr 1
      have hsub : Submodule.span (ZMod p) {![1, a]} = Submodule.span (ZMod p) {![1, b]} :=
        congrArg Subtype.val hab
      have hmem : (![1, a] : V) ∈ Submodule.span (ZMod p) {![1, b]} := by
        rw [← hsub]
        exact Submodule.subset_span rfl
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc1 : c = 1 := by
        have h0 := congrFun hc 0
        simpa using h0
      have h1 := congrFun hc 1
      simpa [hc1] using h1.symm
  have hsurj : Function.Surjective toLine := by
    rintro ⟨U, hU⟩
    have hU_ne_bot : U ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hU
      omega
    have hex : ∃ v ∈ U, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hU_ne_bot
      exact le_antisymm (fun x hx => (Submodule.mem_bot (ZMod p)).mpr (hall x hx)) bot_le
    obtain ⟨v, hvU, hv0⟩ := hex
    by_cases hv_first : v 0 = 0
    · have hv_sec : v 1 ≠ 0 := by
        intro h1
        apply hv0
        ext i
        fin_cases i
        · exact hv_first
        · exact h1
      refine ⟨none, Subtype.ext ?_⟩
      have hle : Submodule.span (ZMod p) {![0, 1]} ≤ U := by
        rw [Submodule.span_singleton_le_iff_mem]
        have heq : (![0, 1] : V) = (v 1)⁻¹ • v := by
          ext i
          fin_cases i
          · change 0 = (v 1)⁻¹ * v 0
            simp [hv_first]
          · change 1 = (v 1)⁻¹ * v 1
            exact (inv_mul_cancel₀ hv_sec).symm
        rw [heq]
        exact U.smul_mem (v 1)⁻¹ hvU
      have hfin : Module.finrank (ZMod p) (Submodule.span (ZMod p) {![0, 1]} : Submodule (ZMod p) V) =
          Module.finrank (ZMod p) U := by
        rw [hU]
        exact finrank_span_singleton (fun h => one_ne_zero (congrFun h 1))
      exact Submodule.eq_of_le_of_finrank_eq hle hfin
    · refine ⟨some ((v 0)⁻¹ * v 1), Subtype.ext ?_⟩
      have hle : Submodule.span (ZMod p) {![1, (v 0)⁻¹ * v 1]} ≤ U := by
        rw [Submodule.span_singleton_le_iff_mem]
        have heq : (![1, (v 0)⁻¹ * v 1] : V) = (v 0)⁻¹ • v := by
          ext i
          fin_cases i
          · change 1 = (v 0)⁻¹ * v 0
            exact (inv_mul_cancel₀ hv_first).symm
          · rfl
        rw [heq]
        exact U.smul_mem (v 0)⁻¹ hvU
      have hfin : Module.finrank (ZMod p)
          (Submodule.span (ZMod p) {![1, (v 0)⁻¹ * v 1]} : Submodule (ZMod p) V) =
          Module.finrank (ZMod p) U := by
        rw [hU]
        exact finrank_span_singleton (fun h => one_ne_zero (congrFun h 0))
      exact Submodule.eq_of_le_of_finrank_eq hle hfin
  have e := Equiv.ofBijective toLine ⟨hinj, hsurj⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

private lemma opY_single (b c a : ℕ) (r : ℚ) :
    opY (Finsupp.single (b, c, a) r) = Finsupp.single (b + 1, c, a) r := by
  simp [opY, Finsupp.lsum_single, Finsupp.smul_single]

private lemma opZ_single (p b c a : ℕ) (r : ℚ) :
    opZ p (Finsupp.single (b, c, a) r) = Finsupp.single (b, c + 1, a) (r * (p : ℚ) ^ b) := by
  simp [opZ, Finsupp.lsum_single, Finsupp.smul_single]

private lemma opX_single (p b c a : ℕ) (r : ℚ) :
    opX p (Finsupp.single (b, c, a) r) =
      Finsupp.single (b, c, a + 1) (r * (p : ℚ) ^ c) +
        if b = 0 then 0 else Finsupp.single (b - 1, c + 1, a) (r * qInt p b) := by
  simp only [opX, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, smul_add]
  congr 1
  · simp [Finsupp.smul_single]
  · split_ifs
    · simp
    · simp [Finsupp.smul_single]

private lemma qInt_succ (p b : ℕ) : qInt p (b + 1) = qInt p b + (p : ℚ) ^ b := by
  simp [qInt, Finset.sum_range_succ]

private lemma op_rel_xy (p : ℕ) : opX p * opY - opY * opX p = opZ p := by
  apply Finsupp.lhom_ext'
  intro ⟨b, c, a⟩
  apply LinearMap.ext_ring
  change opX p (opY (Finsupp.single (b, c, a) 1)) -
    opY (opX p (Finsupp.single (b, c, a) 1)) = opZ p (Finsupp.single (b, c, a) 1)
  rw [opY_single, opX_single, opX_single, opZ_single, map_add, opY_single]
  simp only [one_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  cases b with
  | zero =>
    simp [qInt]
  | succ b' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, opY_single]
    rw [qInt_succ, Finsupp.single_add]
    abel

private lemma op_rel_xz (p : ℕ) : opX p * opZ p = (p : ℚ) • (opZ p * opX p) := by
  apply Finsupp.lhom_ext'
  intro ⟨b, c, a⟩
  apply LinearMap.ext_ring
  change opX p (opZ p (Finsupp.single (b, c, a) 1)) =
    (p : ℚ) • opZ p (opX p (Finsupp.single (b, c, a) 1))
  rw [opZ_single, opX_single, opX_single, map_add, opZ_single, smul_add]
  simp only [one_mul, Finsupp.smul_single]
  cases b with
  | zero =>
    simp [pow_succ, mul_comm]
  | succ b' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, opZ_single, Finsupp.smul_single]
    congr 1
    · congr 1; ring
    · congr 1; ring

private lemma op_rel_zy (p : ℕ) : opZ p * opY = (p : ℚ) • (opY * opZ p) := by
  apply Finsupp.lhom_ext'
  intro ⟨b, c, a⟩
  apply LinearMap.ext_ring
  change opZ p (opY (Finsupp.single (b, c, a) 1)) =
    (p : ℚ) • opY (opZ p (Finsupp.single (b, c, a) 1))
  rw [opY_single, opZ_single, opZ_single, opY_single, Finsupp.smul_single]
  simp only [smul_eq_mul]
  congr 1
  ring

private lemma hallA2_relations (p : ℕ) [hp : Fact p.Prime] :
    Nat.card {U : Submodule (ZMod p) (Fin 2 → ZMod p) // Module.finrank (ZMod p) U = 1} = p + 1 ∧
    hallVecBasis p 1 * hallVecBasis p 1 = ((p : ℚ) + 1) • hallVecBasis p 2 ∧
    ∃ x y z : HallA2 p,
      x.1 = opX p ∧ y.1 = opY ∧ z.1 = opZ p ∧
      x * y - y * x = z ∧
      x * y ≠ y * x ∧
      x * z = (p : ℚ) • (z * x) ∧
      z * y = (p : ℚ) • (y * z) ∧
      x ^ 2 * y - ((p : ℚ) + 1) • (x * y * x) + (p : ℚ) • (y * x ^ 2) = 0 := by
  refine ⟨grassmannian_card_two p, ?_, ?_⟩
  · -- `hallVecBasis p 1 * hallVecBasis p 1 = (p + 1) • hallVecBasis p 2`
    have hq1 : qFact p 1 = 1 := by simp [qFact, qInt]
    have hq2 : qFact p 2 = 1 + (p : ℚ) := by
      simp [qFact, qInt, Finset.prod_range_succ, Finset.sum_range_succ]
    have hp1 : (1 : ℚ) + (p : ℚ) ≠ 0 := by
      have hp0 : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
      linarith
    simp only [hallVecBasis, hq1, hq2, inv_one, map_one, one_mul, pow_one, Polynomial.smul_eq_C_mul]
    rw [← mul_assoc, ← map_mul, add_comm (p : ℚ) 1, mul_inv_cancel₀ hp1, map_one, one_mul, sq]
  · -- Generators `x, y, z ∈ HallA2 p` and relations
    let y : HallA2 p := ⟨opY, Algebra.subset_adjoin (by simp)⟩
    let z : HallA2 p := ⟨opZ p, Algebra.subset_adjoin (by simp)⟩
    let x : HallA2 p := ⟨opX p, Algebra.subset_adjoin (by simp)⟩
    have hxy : x * y - y * x = z := Subtype.ext (op_rel_xy p)
    have hxz : x * z = (p : ℚ) • (z * x) := Subtype.ext (op_rel_xz p)
    have hzy : z * y = (p : ℚ) • (y * z) := Subtype.ext (op_rel_zy p)
    have hne : x * y ≠ y * x := by
      intro heq
      have hz0 : z = 0 := by rw [← hxy, heq]; exact Subtype.ext (sub_self _)
      have h0 : opZ p (Finsupp.single (0, 0, 0) 1) = 0 := by
        have h1 := congrArg (fun f : HallA2 p => f.1 (Finsupp.single (0, 0, 0) 1)) hz0
        exact h1
      rw [opZ_single] at h0
      have h1 := congrArg (fun v : PBWSpace => v (0, 1, 0)) h0
      simp at h1
    have hserre : x ^ 2 * y - ((p : ℚ) + 1) • (x * y * x) + (p : ℚ) • (y * x ^ 2) = 0 := by
      have h1 : x * y = y * x + z := Subtype.ext (eq_add_of_sub_eq' (op_rel_xy p))
      have h2 : x ^ 2 * y = y * x ^ 2 + ((p : ℚ) + 1) • (z * x) := by
        calc x ^ 2 * y = x * (x * y) := by rw [sq, mul_assoc]
          _ = x * (y * x + z) := by rw [h1]
          _ = (x * y) * x + x * z := by rw [mul_add, mul_assoc]
          _ = (y * x + z) * x + (p : ℚ) • (z * x) := by rw [h1, hxz]
          _ = y * x ^ 2 + (z * x + (p : ℚ) • (z * x)) := by rw [add_mul, sq, mul_assoc, add_assoc]
          _ = y * x ^ 2 + ((p : ℚ) + 1) • (z * x) := by
              rw [add_smul, one_smul, add_comm (z * x)]
      have h3 : x * y * x = y * x ^ 2 + z * x := by
        rw [h1, add_mul, sq, mul_assoc]
      rw [h2, h3]
      simp only [smul_add, add_smul, one_smul]
      abel
    exact ⟨x, y, z, rfl, rfl, rfl, hxy, hne, hxz, hzy, hserre⟩

/-! ### Section 4: Part (4) — Recollement–Hall algebra embeddings & obstruction -/

private lemma opY_pow_vac (n : ℕ) :
    (opY ^ n) (Finsupp.single (0, 0, 0) 1) = Finsupp.single (n, 0, 0) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change opY ((opY ^ n) (Finsupp.single (0, 0, 0) 1)) = _
    rw [ih, opY_single]

private lemma opZ_pow_vac (p n : ℕ) :
    ((opZ p) ^ n) (Finsupp.single (0, 0, 0) 1) = Finsupp.single (0, n, 0) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change opZ p (((opZ p) ^ n) (Finsupp.single (0, 0, 0) 1)) = _
    rw [ih, opZ_single]
    simp

private lemma opX_pow_vac (p n : ℕ) :
    ((opX p) ^ n) (Finsupp.single (0, 0, 0) 1) = Finsupp.single (0, 0, n) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change opX p (((opX p) ^ n) (Finsupp.single (0, 0, 0) 1)) = _
    rw [ih, opX_single]
    simp

private lemma aeval_injective_of_vac {p : ℕ} (g : HallA2 p) (idx : ℕ → ℕ × ℕ × ℕ)
    (hidx_inj : Function.Injective idx)
    (hpow : ∀ n : ℕ, (g.1 ^ n) (Finsupp.single (0, 0, 0) 1) = Finsupp.single (idx n) 1) :
    Function.Injective (Polynomial.aeval (R := ℚ) g) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  have hf_vac : ((Polynomial.aeval g f).1) (Finsupp.single (0, 0, 0) 1) = 0 := by
    rw [hf]; rfl
  have heval : ∀ q : Polynomial ℚ,
      ((Polynomial.aeval g q).1 (Finsupp.single (0, 0, 0) 1)) (idx n) = q.coeff n := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add]
      change ((Polynomial.aeval g q₁).1 (Finsupp.single (0, 0, 0) 1) +
        (Polynomial.aeval g q₂).1 (Finsupp.single (0, 0, 0) 1)) (idx n) = _
      rw [Finsupp.add_apply, ih₁, ih₂, Polynomial.coeff_add]
    | monomial j c =>
      conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.coeff_monomial]
      change (c • (g.1 ^ j) (Finsupp.single (0, 0, 0) 1)) (idx n) = _
      rw [hpow j, Finsupp.smul_single, Finsupp.single_apply]
      by_cases hjn : j = n
      · subst hjn; simp
      · have hne : idx j ≠ idx n := fun h => hjn (hidx_inj h)
        simp [hjn, hne]
  rw [← heval f, hf_vac, Finsupp.zero_apply]

private lemma aeval_hallVecBasis {p : ℕ} (g : HallA2 p) (n : ℕ) :
    ((Polynomial.aeval (R := ℚ) g) (hallVecBasis p n)).1 = (qFact p n)⁻¹ • g.1 ^ n := by
  simp only [hallVecBasis, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  change (qFact p n)⁻¹ • (g.1 ^ n) = _
  rfl

private lemma recollement_hall_theorem (p : ℕ) [Fact p.Prime] :
    (∃ ι_serre : Polynomial ℚ →ₐ[ℚ] HallA2 p,
      Function.Injective ι_serre ∧
      ∀ n : ℕ, (ι_serre (hallVecBasis p n)).1 = (qFact p n)⁻¹ • opY ^ n) ∧
    (∃ ι_left : Polynomial ℚ →ₐ[ℚ] HallA2 p,
      Function.Injective ι_left ∧
      ∀ n : ℕ, (ι_left (hallVecBasis p n)).1 = (qFact p n)⁻¹ • (opZ p) ^ n) ∧
    (∃ ι_right : Polynomial ℚ →ₐ[ℚ] HallA2 p,
      Function.Injective ι_right ∧
      ∀ n : ℕ, (ι_right (hallVecBasis p n)).1 = (qFact p n)⁻¹ • (opX p) ^ n) ∧
    (¬ ∃ Ψ : HallA2 p →+* Polynomial ℚ,
      ∀ x y z : HallA2 p, x.1 = opX p → y.1 = opY → z.1 = opZ p →
        Ψ y = 1 ∧ Ψ x = Polynomial.X ∧ Ψ z = Polynomial.X) := by
  let y : HallA2 p := ⟨opY, Algebra.subset_adjoin (by simp)⟩
  let z : HallA2 p := ⟨opZ p, Algebra.subset_adjoin (by simp)⟩
  let x : HallA2 p := ⟨opX p, Algebra.subset_adjoin (by simp)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.aeval y,
      aeval_injective_of_vac y (fun n => (n, 0, 0)) (fun _ _ h => (Prod.mk.inj h).1) opY_pow_vac,
      fun n => aeval_hallVecBasis y n⟩
  · refine ⟨Polynomial.aeval z,
      aeval_injective_of_vac z (fun n => (0, n, 0))
        (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1) (opZ_pow_vac p),
      fun n => aeval_hallVecBasis z n⟩
  · refine ⟨Polynomial.aeval x,
      aeval_injective_of_vac x (fun n => (0, 0, n))
        (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2) (opX_pow_vac p),
      fun n => aeval_hallVecBasis x n⟩
  · rintro ⟨Ψ, hΨ⟩
    have ⟨hy, hx, hz⟩ := hΨ x y z rfl rfl rfl
    have hrel : x * y = y * x + z := Subtype.ext (eq_add_of_sub_eq' (op_rel_xy p))
    have hmap := congrArg Ψ hrel
    rw [map_add, map_mul, map_mul, hx, hy, hz, mul_one, one_mul] at hmap
    have hX0 : (Polynomial.X : Polynomial ℚ) = 0 := by
      have hsub := congrArg (fun q : Polynomial ℚ => q - Polynomial.X) hmap
      simpa using hsub.symm
    exact Polynomial.X_ne_zero hX0

end OMA.P_mo_499084

theorem OMA.solution : type_of% @OMA.S_mo_499084.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ e _ L M N _ _ _ _ _ _ f g hf hker hg
    exact OMA.P_mo_499084.recollement_exact A e L M N f g hf hker hg
  · intro p _
    exact OMA.P_mo_499084.concrete_T2 p
  · intro p _
    exact OMA.P_mo_499084.hallA2_relations p
  · intro p _
    exact OMA.P_mo_499084.recollement_hall_theorem p
