import OMAStatements.S_mo_160530
import Mathlib

/-!
# Minimum non-extendable partial Hadamard matrix for `n = 4` (MathOverflow 160530)

Proves `OMA.S_mo_160530.main`:
- Upper witness (`m = 4`): the 4×4 Walsh–Hadamard matrix is orthogonal and admits
  no orthogonal `±1` row (checked by kernel `decide`).
- Lower bound (`m < 4`):
  - `m = 0`: `fun _ => true` works vacously.
  - `m = 1`: flipping the last two entries of row 0 gives dot product `0`.
  - `m = 2`: certified across all `2^8 = 256` pairs of boolean 4-tuples by `decide`.
  - `m = 3`: the entrywise product `(M 0 k == M 1 k) == M 2 k` is orthogonal to all 3 rows.
-/

namespace OMA.P_mo_160530

private def H4 : Fin 4 → Fin 4 → Bool
  | 0 => ![true, true, true, true]
  | 1 => ![true, true, false, false]
  | 2 => ![true, false, true, false]
  | 3 => ![true, false, false, true]

private lemma H4_ortho : OMA.S_mo_160530.Ortho H4 := by
  unfold OMA.S_mo_160530.Ortho
  decide

private lemma H4_nonext : ¬ ∃ r : Fin 4 → Bool, ∀ i, OMA.S_mo_160530.dot r (H4 i) = 0 := by
  rintro ⟨r, hr⟩
  have hcheck : ∀ b0 b1 b2 b3 : Bool,
      ¬ (OMA.S_mo_160530.dot ![b0, b1, b2, b3] (H4 0) = 0 ∧
         OMA.S_mo_160530.dot ![b0, b1, b2, b3] (H4 1) = 0 ∧
         OMA.S_mo_160530.dot ![b0, b1, b2, b3] (H4 2) = 0 ∧
         OMA.S_mo_160530.dot ![b0, b1, b2, b3] (H4 3) = 0) := by decide
  have hr_eq : r = ![r 0, r 1, r 2, r 3] := by
    ext k; fin_cases k <;> rfl
  refine hcheck (r 0) (r 1) (r 2) (r 3) ?_
  rw [← hr_eq]
  exact ⟨hr 0, hr 1, hr 2, hr 3⟩

private lemma two_ext :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      OMA.S_mo_160530.dot ![a0, a1, a2, a3] ![b0, b1, b2, b3] = 0 →
      ∃ r0 r1 r2 r3 : Bool,
        OMA.S_mo_160530.dot ![r0, r1, r2, r3] ![a0, a1, a2, a3] = 0 ∧
        OMA.S_mo_160530.dot ![r0, r1, r2, r3] ![b0, b1, b2, b3] = 0 := by
  decide

private lemma sgn_triple_zero (a b c : Bool) :
    OMA.S_mo_160530.sgn ((a == b) == c) * OMA.S_mo_160530.sgn a =
      OMA.S_mo_160530.sgn b * OMA.S_mo_160530.sgn c := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma sgn_triple_one (a b c : Bool) :
    OMA.S_mo_160530.sgn ((a == b) == c) * OMA.S_mo_160530.sgn b =
      OMA.S_mo_160530.sgn a * OMA.S_mo_160530.sgn c := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma sgn_triple_two (a b c : Bool) :
    OMA.S_mo_160530.sgn ((a == b) == c) * OMA.S_mo_160530.sgn c =
      OMA.S_mo_160530.sgn a * OMA.S_mo_160530.sgn b := by
  cases a <;> cases b <;> cases c <;> rfl

end OMA.P_mo_160530

theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  refine ⟨⟨OMA.P_mo_160530.H4, OMA.P_mo_160530.H4_ortho, OMA.P_mo_160530.H4_nonext⟩, ?_⟩
  rintro m ⟨M, hM, hno⟩
  by_contra hm
  have hm4 : m < 4 := Nat.lt_of_not_le hm
  interval_cases m
  · exact hno ⟨fun _ => true, fun i => Fin.elim0 i⟩
  · refine hno ⟨fun k => if k.val < 2 then M 0 k else !(M 0 k), fun i => ?_⟩
    fin_cases i
    unfold OMA.S_mo_160530.dot
    rw [Fin.sum_univ_four]
    cases h0 : M 0 0 <;> cases h1 : M 0 1 <;> cases h2 : M 0 2 <;> cases h3 : M 0 3 <;>
      simp [h0, h1, h2, h3, OMA.S_mo_160530.sgn]
  · have hdot : OMA.S_mo_160530.dot ![M 0 0, M 0 1, M 0 2, M 0 3]
        ![M 1 0, M 1 1, M 1 2, M 1 3] = 0 := by
      have h0 := hM 0 1 (by decide)
      have e0 : M 0 = ![M 0 0, M 0 1, M 0 2, M 0 3] := by ext k; fin_cases k <;> rfl
      have e1 : M 1 = ![M 1 0, M 1 1, M 1 2, M 1 3] := by ext k; fin_cases k <;> rfl
      rwa [← e0, ← e1]
    rcases OMA.P_mo_160530.two_ext (M 0 0) (M 0 1) (M 0 2) (M 0 3)
        (M 1 0) (M 1 1) (M 1 2) (M 1 3) hdot with ⟨r0, r1, r2, r3, hr0, hr1⟩
    refine hno ⟨![r0, r1, r2, r3], fun i => ?_⟩
    fin_cases i
    · have e0 : M 0 = ![M 0 0, M 0 1, M 0 2, M 0 3] := by ext k; fin_cases k <;> rfl
      simpa [← e0] using hr0
    · have e1 : M 1 = ![M 1 0, M 1 1, M 1 2, M 1 3] := by ext k; fin_cases k <;> rfl
      simpa [← e1] using hr1
  · refine hno ⟨fun k => (M 0 k == M 1 k) == M 2 k, fun i => ?_⟩
    fin_cases i
    · dsimp
      rw [show OMA.S_mo_160530.dot (fun k => (M 0 k == M 1 k) == M 2 k) (M 0) =
          OMA.S_mo_160530.dot (M 1) (M 2) from
        Finset.sum_congr rfl fun k _ => OMA.P_mo_160530.sgn_triple_zero _ _ _]
      exact hM 1 2 (by decide)
    · dsimp
      rw [show OMA.S_mo_160530.dot (fun k => (M 0 k == M 1 k) == M 2 k) (M 1) =
          OMA.S_mo_160530.dot (M 0) (M 2) from
        Finset.sum_congr rfl fun k _ => OMA.P_mo_160530.sgn_triple_one _ _ _]
      exact hM 0 2 (by decide)
    · dsimp
      rw [show OMA.S_mo_160530.dot (fun k => (M 0 k == M 1 k) == M 2 k) (M 2) =
          OMA.S_mo_160530.dot (M 0) (M 1) from
        Finset.sum_congr rfl fun k _ => OMA.P_mo_160530.sgn_triple_two _ _ _]
      exact hM 0 1 (by decide)
