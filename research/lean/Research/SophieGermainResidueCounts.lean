import Mathlib.Data.Nat.Bitwise

namespace SophieCoveringHigher

def hits (p : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | x :: L =>
    let ⟨a,b,c⟩ := hits p L
    let e := 2^(x%p)
    (a ||| e, b ||| (a &&& e), c ||| (b &&& e))

def residueCount (p r : ℕ) (L : List ℕ) :=
  (L.filter fun x => decide (x%p=r)).length

private theorem hits_spec (p r : ℕ) (L : List ℕ) :
    ((hits p L).1.testBit r ↔ 1 ≤ residueCount p r L) ∧
    ((hits p L).2.1.testBit r ↔ 2 ≤ residueCount p r L) ∧
    ((hits p L).2.2.testBit r ↔ 3 ≤ residueCount p r L) := by
  induction L with
  | nil => simp [hits, residueCount]
  | cons x L ih =>
    rcases ih with ⟨h1,h2,h3⟩
    cases eq : hits p L with
    | mk a bc =>
      rcases bc with ⟨b,c⟩
      simp only [eq] at h1 h2 h3
      simp only [hits, eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h1, h2, h3]
      by_cases hx : x%p=r <;> simp [residueCount,hx]
      all_goals omega

def slots : List ℕ → ℕ
  | [] => 0
  | r :: L => 2^r ||| slots L

private theorem slots_spec (r : ℕ) (L : List ℕ) : (slots L).testBit r ↔ r ∈ L := by
  induction L with
  | nil => simp [slots]
  | cons x L ih =>
    simp only [slots, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem triple_slot {p r : ℕ} {L B : List ℕ}
    (hcount : 3 ≤ residueCount p r L)
    (sub : (hits p L).2.2 &&& slots B = (hits p L).2.2) : r ∈ B := by
  have h := (hits_spec p r L).2.2.mpr hcount
  have k := congrArg (fun t : ℕ => t.testBit r) sub
  simp [h] at k
  exact (slots_spec r B).mp k

end SophieCoveringHigher
