import OMAStatements.S_mo_499500

open Polynomial

noncomputable section

namespace OneVariableRings

abbrev WordRing (F : Type) [Field F] := MonoidAlgebra F (FreeMonoid Bool)

variable (F : Type) [Field F]

/-- Polynomials in a central indeterminate whose constant coefficient is a scalar. -/
def counterSubring : Subring (Polynomial (WordRing F)) :=
  (algebraMap F (WordRing F)).range.comap Polynomial.constantCoeff

abbrev CounterRing := counterSubring F

def scalar : F →+* CounterRing F :=
  (Polynomial.C.comp (algebraMap F (WordRing F))).codRestrict (counterSubring F) fun a =>
    ⟨a, by simp⟩

theorem scalar_injective : Function.Injective (scalar F) := (scalar F).injective

def letter (a : Bool) : WordRing F :=
  MonoidAlgebra.single (FreeMonoid.of a) 1

def positiveLetter (a : Bool) : CounterRing F :=
  ⟨Polynomial.C (letter F a) * Polynomial.X, ⟨0, by simp⟩⟩

theorem not_commute :
    positiveLetter F false * positiveLetter F true ≠
      positiveLetter F true * positiveLetter F false := by
  intro h
  have hv : (Polynomial.C (letter F false) * X) * (Polynomial.C (letter F true) * X) =
      (Polynomial.C (letter F true) * X) * (Polynomial.C (letter F false) * X) :=
    congrArg (fun y : CounterRing F => y.val) h
  have hmul (a b : WordRing F) : (Polynomial.C a * X) * (Polynomial.C b * X) =
      Polynomial.C (a*b) * X^2 := by
    rw [mul_assoc, ← mul_assoc X, X_mul_C, mul_assoc, ← mul_assoc (Polynomial.C a),
      ← map_mul, pow_two]
  rw [hmul, hmul] at hv
  have hw : letter F false * letter F true = letter F true * letter F false := by
    simpa only [coeff_C_mul_X_pow, if_pos rfl, if_true] using
      congrArg (fun P : Polynomial (WordRing F) => P.coeff 2) hv
  unfold letter at hw
  simp only [MonoidAlgebra.single_mul_single, one_mul] at hw
  have hword : FreeMonoid.of false * FreeMonoid.of true ≠
      FreeMonoid.of true * FreeMonoid.of false := by
    intro h
    have hl : [false, true] = [true, false] := congrArg FreeMonoid.toList h
    exact (by decide : [false, true] ≠ [true, false]) hl
  have hcoeff := congrArg
    (fun w : WordRing F => w.coeff (FreeMonoid.of false * FreeMonoid.of true)) hw
  simp [hword] at hcoeff

/-- Degree distinguishes the nonscalars from the algebraic elements of the ring. -/
theorem scalar_or_transcendental (x : CounterRing F) :
    (∃ a : F, x = scalar F a) ∨
      ∀ P : Polynomial F, P ≠ 0 → P.eval₂ (scalar F) x ≠ 0 := by
  classical
  by_cases hx : x.val.natDegree = 0
  · left
    have h := x.property
    change ∃ a : F, algebraMap F (WordRing F) a = x.val.coeff 0 at h
    obtain ⟨a, ha⟩ := h
    refine ⟨a, Subtype.ext ?_⟩
    change x.val = Polynomial.C (algebraMap F (WordRing F) a)
    rw [ha]
    exact eq_C_of_natDegree_eq_zero hx
  · right
    intro P hP hzero
    have hval := congrArg (fun y : CounterRing F => y.val) hzero
    change (counterSubring F).subtype (P.eval₂ (scalar F) x) = 0 at hval
    rw [Polynomial.hom_eval₂] at hval
    change P.eval₂ (Polynomial.C.comp (algebraMap F (WordRing F))) x.val = 0 at hval
    rw [← Polynomial.eval₂_map] at hval
    change (P.map (algebraMap F (WordRing F))).comp x.val = 0 at hval
    have hmap : P.map (algebraMap F (WordRing F)) ≠ 0 :=
      fun h => hP ((Polynomial.map_injective _ (algebraMap F (WordRing F)).injective) (by simpa using h))
    have hlead := congrArg (fun Q : Polynomial (WordRing F) =>
      Q.coeff ((P.map (algebraMap F (WordRing F))).natDegree * x.val.natDegree)) hval
    rw [coeff_comp_degree_mul_degree hx, coeff_zero] at hlead
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hmap)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hx))))) hlead

end OneVariableRings

namespace MO499500

open OMA.S_mo_499500 Polynomial

/-- The atomic polynomial tests occurring in a formula. -/
def polynomials : Formula → List (Polynomial ℤ)
  | .falsum => []
  | .vanishes f => [f]
  | .implies l r => polynomials l ++ polynomials r
  | .forallX a => polynomials a

/-- A pair of assignments agree on the atomic tests from a specified list. -/
def Agree {R S : Type} [Ring R] [Ring S]
    (ps : List (Polynomial ℤ)) (x : R) (y : S) : Prop :=
  ∀ f ∈ ps, f.eval₂ (Int.castRingHom R) x = 0 ↔ f.eval₂ (Int.castRingHom S) y = 0

/-- Matching all possible single-variable assignments preserves even nested quantifiers,
since every quantifier rebinds the only variable. -/
theorem holds_iff {R S : Type} [Ring R] [Ring S] (ps : List (Polynomial ℤ))
    (toS : ∀ x : R, ∃ y : S, Agree ps x y) (toR : ∀ y : S, ∃ x : R, Agree ps x y)
    (a : Formula) (ha : ∀ f ∈ polynomials a, f ∈ ps)
    (x : R) (y : S) (hxy : Agree ps x y) : a.Holds x ↔ a.Holds y := by
  induction a generalizing x y with
  | falsum => rfl
  | vanishes f => exact hxy f (ha f (by simp [polynomials]))
  | implies l r ihl ihr =>
    rw [Formula.Holds, Formula.Holds,
      ihl (fun f hf => ha f (by simp [polynomials, hf])) x y hxy,
      ihr (fun f hf => ha f (by simp [polynomials, hf])) x y hxy]
  | forallX b ih =>
    change (∀ x : R, b.Holds x) ↔ (∀ y : S, b.Holds y)
    constructor
    · intro h y
      obtain ⟨x, hxy⟩ := toR y
      exact (ih ha x y hxy).mp (h x)
    · intro h x
      obtain ⟨y, hxy⟩ := toS x
      exact (ih ha x y hxy).mpr (h y)

private def disjunction (a b : Formula) : Formula :=
  .implies (.implies a .falsum) b

private theorem holds_disjunction {R : Type} [Ring R] (a b : Formula) (x : R) :
    (disjunction a b).Holds x ↔ a.Holds x ∨ b.Holds x := by
  classical
  change (¬ a.Holds x → b.Holds x) ↔ _
  tauto

/-- The variable is one of the first `n` natural scalars. -/
private noncomputable def scalarCases : ℕ → Formula
  | 0 => .falsum
  | n + 1 => disjunction (.vanishes (X - C (n : ℤ))) (scalarCases n)

private theorem holds_scalarCases {R : Type} [Ring R] (n : ℕ) (x : R) :
    (scalarCases n).Holds x ↔ ∃ i : ℕ, i < n ∧ x = (i : R) := by
  induction n with
  | zero => simp [scalarCases, Formula.Holds]
  | succ n ih =>
    rw [scalarCases, holds_disjunction, ih]
    have atom : (Formula.vanishes (X - C (n : ℤ))).Holds x ↔ x = (n : R) := by
      simp [Formula.Holds, sub_eq_zero]
    rw [atom]
    constructor
    · rintro (h | ⟨i, hi, hx⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases heq : i = n
      · exact Or.inl (heq ▸ hx)
      · exact Or.inr ⟨i, by omega, hx⟩

private noncomputable def scalarSentence (n : ℕ) : Sentence := ⟨.forallX (scalarCases n), trivial⟩

private theorem scalarSentence_forces (n : ℕ) : ForcesCommutativity (scalarSentence n) := by
  intro R _ h x y
  obtain ⟨i, _, rfl⟩ := (holds_scalarCases n x).mp (h x)
  obtain ⟨j, _, rfl⟩ := (holds_scalarCases n y).mp (h y)
  exact Nat.cast_commute i (j : R)

private theorem zmod_holds_scalarSentence (p : ℕ) [NeZero p] :
    (scalarSentence p).val.Holds (0 : ZMod p) := by
  intro x
  exact (holds_scalarCases p x).mpr ⟨x.val, x.val_lt, (ZMod.natCast_zmod_val x).symm⟩

/-- The product of the nonzero reductions bounds the set of forbidden scalar values. -/
private theorem rootCover {K : Type} [Field K] (ps : List (Polynomial ℤ)) :
    ∃ g : Polynomial K, g ≠ 0 ∧ g.natDegree ≤ (ps.map natDegree).sum ∧
      ∀ f ∈ ps, f.map (Int.castRingHom K) ≠ 0 → ∀ x : K,
        (f.map (Int.castRingHom K)).eval x = 0 → g.eval x = 0 := by
  classical
  induction ps with
  | nil => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | cons f ps ih =>
    obtain ⟨g, hg, hdegree, hc⟩ := ih
    let fK := f.map (Int.castRingHom K)
    by_cases hf : fK = 0
    · refine ⟨g, hg, by simpa using Nat.le_trans hdegree (Nat.le_add_left _ _), ?_⟩
      intro q hq hq0 x hx
      rcases List.mem_cons.mp hq with (rfl | hm)
      · exact False.elim (hq0 hf)
      · exact hc q hm hq0 x hx
    · refine ⟨fK * g, mul_ne_zero hf hg, ?_, ?_⟩
      · simpa only [List.map_cons, List.sum_cons] using
          (natDegree_mul_le.trans (Nat.add_le_add (natDegree_map_le (p := f)) hdegree) :
            (fK * g).natDegree ≤ f.natDegree + (ps.map natDegree).sum)
      · intro q hq hq0 x hx
        rw [eval_mul]
        rcases List.mem_cons.mp hq with (rfl | hm)
        · rw [show fK.eval x = 0 from hx, zero_mul]
        · rw [hc q hm hq0 x hx, mul_zero]

private theorem avoids_roots (p : ℕ) [Fact p.Prime] (ps : List (Polynomial ℤ))
    (hp : (ps.map natDegree).sum < p) :
    ∃ y : ZMod p, ∀ f ∈ ps, f.map (Int.castRingHom (ZMod p)) ≠ 0 →
      f.eval₂ (Int.castRingHom (ZMod p)) y ≠ 0 := by
  obtain ⟨g, hg, hdeg, hc⟩ := rootCover (K := ZMod p) ps
  have hcard : g.natDegree < Fintype.card (ZMod p) := by
    simpa only [ZMod.card] using hdeg.trans_lt hp
  have hex : ∃ y : ZMod p, g.eval y ≠ 0 := by
    by_contra! hn
    exact hg (eq_zero_of_natDegree_lt_card_of_eval_eq_zero g Function.injective_id hn hcard)
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, ?_⟩
  intro f hf hf0 hye
  exact hy (hc f hf hf0 y (by simpa [Polynomial.eval_map] using hye))

/-- An embedding of the scalars and the absence of algebraic nonscalars make a ring
indistinguishable from a sufficiently large prime field by a fixed formula. -/
theorem field_transfer (p : ℕ) [Fact p.Prime] {R : Type} [Ring R]
    (e : ZMod p →+* R) (he : Function.Injective e)
    (generic : ∀ x : R, (∃ y, e y = x) ∨
      ∀ f : Polynomial (ZMod p), f ≠ 0 → f.eval₂ e x ≠ 0)
    (a : Formula) (hp : ((polynomials a).map natDegree).sum < p) :
    a.Holds (0 : R) ↔ a.Holds (0 : ZMod p) := by
  let ps := polynomials a
  have heCast : e.comp (Int.castRingHom (ZMod p)) = Int.castRingHom R := by ext; simp
  have embedAgree (y : ZMod p) : Agree ps (e y) y := by
    intro f _
    rw [← heCast, ← Polynomial.eval₂_map, Polynomial.eval₂_at_apply, ← e.map_zero,
      he.eq_iff, Polynomial.eval_map]
  obtain ⟨y₀, h₀⟩ := avoids_roots p ps hp
  have toF (x : R) : ∃ y : ZMod p, Agree ps x y := by
    rcases generic x with (⟨y, rfl⟩ | hx)
    · exact ⟨y, embedAgree y⟩
    · refine ⟨y₀, ?_⟩
      intro f hf
      by_cases hf0 : f.map (Int.castRingHom (ZMod p)) = 0
      · constructor
        · intro _
          rw [← Polynomial.eval_map, hf0, eval_zero]
        · intro _
          rw [← heCast, ← Polynomial.eval₂_map, hf0, eval₂_zero]
      · constructor
        · intro hz
          exact False.elim (hx _ hf0 (by simpa [Polynomial.eval₂_map, heCast] using hz))
        · intro hz
          exact False.elim (h₀ f hf hf0 hz)
  exact holds_iff ps toF (fun y => ⟨e y, embedAgree y⟩) a (fun _ h => h) 0 0
    (by simpa only [map_zero] using embedAgree 0)

/-- A family of noncommutative rings with the scalar/transcendental dichotomy refutes
existence of a greatest one-variable sentence forcing commutativity. -/
theorem noStrongest_of_generic
    (rings : ∀ p : ℕ, p.Prime → ∃ (R : Type) (_ : Ring R) (e : ZMod p →+* R),
      Function.Injective e ∧ (∀ x, (∃ y, e y = x) ∨
        ∀ f : Polynomial (ZMod p), f ≠ 0 → f.eval₂ e x ≠ 0) ∧ ∃ x y : R, x * y ≠ y * x) :
    ¬ (type_of% @OMA.S_mo_499500.main) := by
  rintro ⟨a, ha, strongest⟩
  obtain ⟨p, hsize, hprime⟩ := Nat.exists_infinite_primes (((polynomials a.val).map natDegree).sum + 1)
  let : Fact p.Prime := ⟨hprime⟩
  have hfield := strongest (scalarSentence p) (scalarSentence_forces p) (ZMod p)
    (zmod_holds_scalarSentence p)
  obtain ⟨R, inst, e, he, generic, x, y, hxy⟩ := rings p hprime
  let : Ring R := inst
  have hR := (field_transfer p e he generic a.val (by omega)).mpr hfield
  exact hxy (ha R hR x y)

end MO499500

/-- There is no greatest one-variable sentence forcing commutativity. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := by
  apply MO499500.noStrongest_of_generic
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  let F := ZMod p
  refine ⟨OneVariableRings.CounterRing F, inferInstance, OneVariableRings.scalar F,
    OneVariableRings.scalar_injective F, ?_, OneVariableRings.positiveLetter F false,
    OneVariableRings.positiveLetter F true, OneVariableRings.not_commute F⟩
  intro x
  rcases OneVariableRings.scalar_or_transcendental F x with ⟨a, ha⟩ | h
  · exact Or.inl ⟨a, ha.symm⟩
  · exact Or.inr h
