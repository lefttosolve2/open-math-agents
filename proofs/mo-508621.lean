import OMAStatements.S_mo_508621
import Mathlib

/-!
# Proof of mo-508621: Primes of the form x² + 65y² below 500

Translates `∃ x y, p = x² + 65 y²` (for `p < 500`, forcing `x < 23` and `y < 3`) and the
`ZMod p` quadratic-residue conditions (`IsSquare 5`, `IsSquare 13`, and `∃ s, s² = -1 ∧
IsSquare (-7 + 4s)`) into decidable `Bool` predicates, proves their equivalence with the
mathematical conditions for primes `p < 500`, and certifies all primes `< 500` in the Lean
kernel via `decide`.
-/

namespace OMA.P_mo_508621

open OMA.S_mo_508621

private def isPrimeBool (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all fun d => d < 2 || p < d * d || p % d != 0

private lemma isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  rw [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, List.all_eq_true.mpr fun d hd => ?_⟩
  rw [List.mem_range] at hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  by_cases hd2 : d < 2
  · exact Or.inl (Or.inl hd2)
  · by_cases hdsq : p < d * d
    · exact Or.inl (Or.inr hdsq)
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private def hasRep (p : ℕ) : Bool :=
  (List.range 23).any fun x => (List.range 3).any fun y => x ^ 2 + 65 * y ^ 2 == p

private lemma hasRep_iff {p : ℕ} (hp : p < 500) :
    hasRep p = true ↔ ∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2 := by
  simp only [hasRep, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨x, _, y, _, hxy⟩
    exact ⟨x, y, hxy.symm⟩
  · rintro ⟨x, y, rfl⟩
    have hx : x < 23 := by nlinarith
    have hy : y < 3 := by nlinarith
    exact ⟨x, hx, y, hy, rfl⟩

private def isSqMod (p a : ℕ) : Bool :=
  (List.range p).any fun x => (x * x) % p == a % p

private lemma isSqMod_iff {p : ℕ} [NeZero p] (a : ℕ) :
    isSqMod p a = true ↔ IsSquare (a : ZMod p) := by
  have hp_pos : 0 < p := NeZero.pos p
  simp only [isSqMod, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨x, _, hmod⟩
    refine ⟨(x : ZMod p), ?_⟩
    have heq : ((x * x : ℕ) : ZMod p) = (a : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff (x * x) a p).mpr hmod
    simpa [Nat.cast_mul] using heq.symm
  · rintro ⟨r, hr⟩
    refine ⟨r.val, r.val_lt, ?_⟩
    have heq : ((r.val * r.val : ℕ) : ZMod p) = (a : ZMod p) := by
      have hrv : (r.val : ZMod p) = r := ZMod.natCast_zmod_val r
      rw [Nat.cast_mul, hrv]
      exact hr.symm
    exact (ZMod.natCast_eq_natCast_iff (r.val * r.val) a p).mp heq

private def hasQuadCond (p : ℕ) : Bool :=
  isSqMod p 5 && isSqMod p 13 &&
    (List.range p).any fun s =>
      (s * s + 1) % p == 0 &&
        (List.range p).any fun t => (t * t + 7) % p == (4 * s) % p

private lemma hasQuadCond_iff {p : ℕ} [NeZero p] :
    hasQuadCond p = true ↔
      (IsSquare (5 : ZMod p) ∧ IsSquare (13 : ZMod p) ∧
        ∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s)) := by
  simp only [hasQuadCond, Bool.and_eq_true, isSqMod_iff, List.any_eq_true, List.mem_range,
    beq_iff_eq, and_assoc]
  constructor
  · rintro ⟨h5, h13, s, _, hs1, t, _, hts⟩
    refine ⟨h5, h13, (s : ZMod p), ?_, (t : ZMod p), ?_⟩
    · have heq : ((s * s + 1 : ℕ) : ZMod p) = (0 : ℕ) :=
        (ZMod.natCast_eq_natCast_iff (s * s + 1) 0 p).mpr hs1
      push_cast at heq
      linear_combination heq
    · have heq : ((t * t + 7 : ℕ) : ZMod p) = ((4 * s : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff (t * t + 7) (4 * s) p).mpr hts
      push_cast at heq
      linear_combination -heq
  · rintro ⟨h5, h13, s, hs, t, ht⟩
    refine ⟨h5, h13, s.val, s.val_lt, ?_, t.val, t.val_lt, ?_⟩
    · apply (ZMod.natCast_eq_natCast_iff (s.val * s.val + 1) 0 p).mp
      have hsv : (s.val : ZMod p) = s := ZMod.natCast_zmod_val s
      push_cast
      rw [hsv]
      linear_combination hs
    · apply (ZMod.natCast_eq_natCast_iff (t.val * t.val + 7) (4 * s.val) p).mp
      have hsv : (s.val : ZMod p) = s := ZMod.natCast_zmod_val s
      have htv : (t.val : ZMod p) = t := ZMod.natCast_zmod_val t
      push_cast
      rw [hsv, htv]
      linear_combination -ht

private lemma check_all_lt_500 :
    (List.range 500).all (fun p =>
      !(isPrimeBool p && (p != 2) && (p != 5) && (p != 13)) ||
        (hasRep p == hasQuadCond p)) = true := by
  decide +kernel

theorem main_proof : ∀ p : ℕ, p.Prime → p < 500 → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    ((∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2) ↔
      (IsSquare (5 : ZMod p) ∧ IsSquare (13 : ZMod p) ∧
        ∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  intro p hp hp500 h2 h5 h13
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hrow := List.all_eq_true.mp check_all_lt_500 p (List.mem_range.mpr hp500)
  have hpbool : (isPrimeBool p && (p != 2) && (p != 5) && (p != 13)) = true := by
    simp [isPrimeBool_of_prime hp, h2, h5, h13]
  rw [hpbool] at hrow
  have heq_bool : hasRep p = hasQuadCond p := by simpa using hrow
  rw [← hasRep_iff hp500, ← hasQuadCond_iff, heq_bool]

end OMA.P_mo_508621

theorem OMA.solution : type_of% @OMA.S_mo_508621.main := OMA.P_mo_508621.main_proof
