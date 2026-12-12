import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2_H2_R1
import Mathlib

/-! # Effect of adjoining one elementary coordinate to the target

We build the extra cyclic factor as the p-th roots of unity. A lift
of a fixed epimorphism f is onto precisely when its extra character
does not factor through f. This supplies the same multiplier for
actual epimorphisms and for the elementary comparison term.

Syxtek (@Atlascassiel), with Codex. Reuses the character and product
lemmas from RankSliceDomination and ElementaryQuotients by the same
author. The character duality result is from Mathlib.
-/

namespace Syxtek.PrimeFactorLift
open scoped Classical BigOperators

private noncomputable def charactersInRoots (n : ℕ) (A : Type*) [CommGroup A] :
    (A →* rootsOfUnity n ℂ) ≃ {f : A →* ℂˣ // ∀ x, (f x)^n = 1} where
  toFun f := ⟨(rootsOfUnity n ℂ).subtype.comp f, fun x => (f x).property⟩
  invFun f := f.val.codRestrict (rootsOfUnity n ℂ) f.property
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

theorem card_characters_in_roots (n : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* rootsOfUnity n ℂ) = Nat.card (powMonoidHom n : A →* A).ker := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
  let tr : {f : A →* ℂˣ // ∀ x, (f x)^n = 1} ≃
      (powMonoidHom n : A →* A).ker :=
    Equiv.subtypeEquiv e.toEquiv (fun x => by
      change (∀ a, (x a)^n = 1) ↔ (e x)^n = 1
      rw [← map_pow, e.map_eq_one_iff]
      exact ⟨fun h => MonoidHom.ext (fun a => by simpa using h a),
        fun h a => by simpa using congrArg (fun f : A →* ℂˣ => f a) h⟩)
  exact Nat.card_congr ((charactersInRoots n A).trans tr)

private abbrev Onto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

local instance elementaryFiniteHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- Pullback along a surjection identifies maps on its target with maps
on its source that kill the kernel. -/
noncomputable def homEquivKillingKernel {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (hf : Function.Surjective f) :
    (B →* C) ≃ {g : A →* C // f.ker ≤ g.ker} where
  toFun h := ⟨h.comp f, fun x hx => by
    change h (f x) = 1
    rw [show f x = 1 from hx, map_one]⟩
  invFun g := (QuotientGroup.lift f.ker g.val g.property).comp
    (QuotientGroup.liftEquiv f.ker hf rfl).symm.toMonoidHom
  left_inv h := by
    ext b
    obtain ⟨x, rfl⟩ := hf b
    let e := QuotientGroup.liftEquiv f.ker hf rfl
    have hn : f.ker ≤ (h.comp f).ker := fun y hy => by
      change h (f y) = 1
      rw [show f y = 1 from hy, map_one]
    change QuotientGroup.lift f.ker (h.comp f) hn (e.symm (f x)) = h (f x)
    rw [show e.symm (f x) = (x : A ⧸ f.ker) from e.symm_apply_apply (x : A ⧸ f.ker)]
    rfl
  right_inv g := by
    apply Subtype.ext
    ext x
    let e := QuotientGroup.liftEquiv f.ker hf rfl
    change QuotientGroup.lift f.ker g.val g.property (e.symm (f x)) = g.val x
    rw [show e.symm (f x) = (x : A ⧸ f.ker) from e.symm_apply_apply (x : A ⧸ f.ker)]
    rfl

theorem prod_surjective_iff {A B C : Type*} [Group A] [Group B] [Group C] [Finite C]
    (hp : (Nat.card C).Prime) (f : A →* B) (g : A →* C) :
    Function.Surjective (f.prod g) ↔ Function.Surjective f ∧ ¬ f.ker ≤ g.ker := by
  let : Fact (Nat.card C).Prime := ⟨hp⟩
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨a, ha⟩ := h (b, 1)
      exact ⟨a, congrArg Prod.fst ha⟩
    · intro hk
      obtain ⟨c, hc⟩ := exists_ne (1 : C)
      obtain ⟨a, ha⟩ := h (1, c)
      exact hc ((congrArg Prod.snd ha).symm.trans (hk (congrArg Prod.fst ha)))
  · rintro ⟨hf, hk⟩ ⟨b,c⟩
    let r := g.comp f.ker.subtype
    have hr : Function.Surjective r := by
      rcases r.range.eq_bot_or_eq_top_of_prime_card with h | h
      · exfalso
        apply hk
        intro x hx
        exact congrArg (fun v : f.ker →* C => v ⟨x,hx⟩) (MonoidHom.range_eq_bot_iff.mp h)
      · exact MonoidHom.range_eq_top.mp h
    obtain ⟨x,hx⟩ := hf b
    obtain ⟨z,hz⟩ := hr ((g x)⁻¹*c)
    change g z = (g x)⁻¹*c at hz
    refine ⟨x*z, Prod.ext ?_ ?_⟩
    · change f (x*z) = b
      rw [map_mul, show f z = 1 from z.property, mul_one, hx]
    · change g (x*z) = c
      rw [map_mul, hz, mul_inv_cancel_left]

/-- All source groups in this finite counting identity may be nonabelian. -/
theorem card_surjections_prod_prime (A B C : Type*) [Group A] [Group B] [Group C]
    [Finite A] [Finite B] [Finite C] (hp : (Nat.card C).Prime) :
    Nat.card (Onto A (B × C)) =
      Nat.card (Onto A B) * (Nat.card (A →* C) - Nat.card (B →* C)) := by
  classical
  let E := Onto A B
  let Good (f : E) := {g : A →* C // ¬ f.val.ker ≤ g.ker}
  let eqv : Onto A (B × C) ≃ Σ f : E, Good f :=
    { toFun := fun h => by
        let f := (MonoidHom.fst B C).comp h.val
        let g := (MonoidHom.snd B C).comp h.val
        have hsurj : Function.Surjective (f.prod g) := by
          simpa [f, g] using h.property
        have a := (prod_surjective_iff hp f g).mp hsurj
        exact ⟨⟨f, a.1⟩, ⟨g, a.2⟩⟩
      invFun := fun ⟨f,g⟩ => ⟨f.val.prod g.val,
        (prod_surjective_iff hp f.val g.val).mpr ⟨f.property,g.property⟩⟩
      left_inv := fun h => Subtype.ext (MonoidHom.prod_unique h.val)
      right_inv := fun ⟨f,g⟩ => by
        obtain ⟨f,hf⟩ := f
        obtain ⟨g,hg⟩ := g
        rfl }
  let := Fintype.ofFinite E
  let := Fintype.ofFinite (A →* C)
  have fiber (f : E) : Nat.card (Good f) = Nat.card (A →* C) - Nat.card (B →* C) := by
    have bad := Nat.card_congr (homEquivKillingKernel (C := C) f.val f.property)
    change Nat.card {g : A →* C // ¬ f.val.ker ≤ g.ker} = _
    rw [bad]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [Nat.card_congr eqv, Nat.card_sigma]
  simp_rw [fiber]
  change _ = Nat.card E * _
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

lemma card_surjections_prod_prime_real (A B C : Type*) [Group A] [Group B] [Group C]
    [Finite A] [Finite B] [Finite C] (hp : (Nat.card C).Prime) :
    (Nat.card (Onto A (B × C)) : ℝ) = (Nat.card (Onto A B) : ℝ) *
      ((Nat.card (A →* C) : ℝ) - Nat.card (B →* C)) := by
  rw [card_surjections_prod_prime A B C hp, Nat.cast_mul]
  by_cases h : Nonempty (Onto A B)
  · obtain ⟨f⟩ := h
    let e := homEquivKillingKernel (C := C) f.val f.property
    have hle : Nat.card (B →* C) ≤ Nat.card (A →* C) :=
      Nat.card_le_card_of_injective (fun v => (e v).val) (Subtype.val_injective.comp e.injective)
    rw [Nat.cast_sub hle]
  · let : IsEmpty (Onto A B) := ⟨fun f => h ⟨f⟩⟩
    simp

/-- The order-p subgroup always has prime-power size. -/
theorem torsion_power (p : ℕ) [Fact p.Prime] (A : Type) [CommGroup A] [Finite A] :
    ∃ r : ℕ, Nat.card (powMonoidHom p : A →* A).ker = p^r :=
  IsPGroup.iff_card.mp (show IsPGroup p (powMonoidHom p : A →* A).ker from
    fun x => ⟨1, by
      rw [pow_one]
      exact Subtype.ext (show (x : A)^p = 1 from x.property)⟩)

/-- The factor identity remains valid when the elementary surjection count
vanishes. The registered product uses subtraction in the natural numbers. -/
theorem elementary_factor (p r b : ℕ) (hp : 1 < p) :
    ((∏ i ∈ Finset.range (b+1), (p^r - p^i) : ℕ) : ℝ) =
      ((∏ i ∈ Finset.range b, (p^r - p^i) : ℕ) : ℝ) * ((p : ℝ)^r - (p : ℝ)^b) := by
  rw [Finset.prod_range_succ, Nat.cast_mul]
  by_cases h : b ≤ r
  · rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega : 0 < p) h), Nat.cast_pow, Nat.cast_pow]
  · have zero : (∏ i ∈ Finset.range b, (p^r - p^i) : ℕ) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (show r < b by omega))
      exact Nat.sub_self _
    rw [zero, Nat.cast_zero, zero_mul, zero_mul]

theorem torsion_prod (p : ℕ) [NeZero p] (B : Type) [CommGroup B] :
    Nat.card (powMonoidHom p : B × rootsOfUnity p ℂ →* B × rootsOfUnity p ℂ).ker =
      Nat.card (powMonoidHom p : B →* B).ker * p := by
  let Q := rootsOfUnity p ℂ
  have hq (x : Q) : x^p = 1 := Subtype.ext x.property
  have eqv : (powMonoidHom p : B × Q →* B × Q).ker ≃
      (powMonoidHom p : B →* B).ker × Q :=
    { toFun := fun x => (⟨x.val.1, by
        have h : x.val ^ p = 1 := x.property
        exact show x.val.1 ^ p = 1 from congrArg Prod.fst h⟩, x.val.2)
      invFun := fun x => ⟨(x.1.val,x.2), by
        change (x.1.val, x.2)^p = (1 : B × Q)
        exact Prod.ext (show x.1.val^p = 1 from x.1.property) (hq x.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv, Nat.card_prod]
  exact congrArg _ (Complex.card_rootsOfUnity p)

end Syxtek.PrimeFactorLift

open Syxtek.PrimeFactorLift
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2_H2_R1.H2 := by
  intro p _ _ B hf hg
  classical
  let : Finite B := hf
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q := rootsOfUnity p ℂ
  let C := CommGrpCat.of (B × Q)
  have hq : Nat.card Q = p := Complex.card_rootsOfUnity p
  obtain ⟨e,he⟩ := hg.exists_card_eq
  obtain ⟨b,hb⟩ := torsion_power p B
  have hc : Nat.card C = p^(e+1) := by
    change Nat.card (B × Q) = _
    rw [Nat.card_prod, hq, he, pow_succ]
  have ht : Nat.card (powMonoidHom p : C →* C).ker = p^(b+1) := by
    change Nat.card (powMonoidHom p : B × Q →* B × Q).ker = _
    rw [torsion_prod, hb, pow_succ]
  have fin : Finite C := by change Finite (B × Q); infer_instance
  refine ⟨C, fin, IsPGroup.iff_card.mpr ⟨e+1,hc⟩, ?_, ?_⟩
  · rw [hc, he, Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt]
  intro A _ _
  obtain ⟨r,hr⟩ := torsion_power p A
  have surj := card_surjections_prod_prime_real A B Q (hq.symm ▸ hp)
  change (Nat.card {f : A →* C // Function.Surjective f} : ℝ) =
    (Nat.card {f : A →* B // Function.Surjective f} : ℝ) *
      ((Nat.card (A →* rootsOfUnity p ℂ) : ℝ) - Nat.card (B →* rootsOfUnity p ℂ)) at surj
  rw [card_characters_in_roots, card_characters_in_roots, hr, hb,
    Nat.cast_pow, Nat.cast_pow] at surj
  dsimp only
  rw [ht, hb, hr, Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt, surj,
    elementary_factor p r b hp.one_lt, Nat.cast_pow, sub_mul]
