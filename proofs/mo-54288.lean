import OMAStatements.S_mo_54288

-- Credit: @Iclicker2020
-- Square shells on the positive ray, with reflected complement on the negative ray.

namespace RoadProof
open OMA.S_mo_54288

lemma constant_step (s : Road) (coin : ℤ → Bool) (x : ℤ) (b : Bool)
    (h₁ : s (x-1) = b) (h₂ : s x = b) (h₃ : s (x+1) = b) :
    step s coin x = b := by
  cases b <;> simp [step, moves, h₁, h₂, h₃]

lemma persists (s : Road) (coins : Coins) (b : Bool) (lo hi : ℤ)
    (h : ∀ x : ℤ, lo ≤ x → x < hi → s x = b) :
    ∀ (t : ℕ) (x : ℤ), lo + t ≤ x → x < hi - t → evolution s coins t x = b := by
  intro t
  induction t with
  | zero => simpa [evolution] using h
  | succ t ih =>
    intro x hl hu
    apply constant_step
    · apply ih <;> omega
    · apply ih <;> omega
    · apply ih <;> omega

def posRoad (n : ℕ) : Bool := decide (n.sqrt % 2 = 0)
def initial (x : ℤ) : Bool := if 0 ≤ x then posRoad x.toNat else !(posRoad (-x-1).toNat)

lemma balanced (n : ℕ) : centeredCount initial n = n := by
  induction n with
  | zero => simp [centeredCount]
  | succ n ih =>
    rw [centeredCount, Finset.sum_range_succ]
    change centeredCount initial n + _ = _
    rw [ih]
    have hpos : (0 : ℤ) ≤ n := by omega
    have hneg : ¬ (0 : ℤ) ≤ -(n : ℤ)-1 := by omega
    simp only [initial, if_pos hpos, if_neg hneg]
    simp only [Int.toNat_natCast, neg_sub]
    cases hb : posRoad n <;> simp_all

lemma shell (k : ℕ) (x : ℤ) (hl : (k : ℤ)^2 ≤ x) (hu : x < ((k : ℤ)+1)^2) :
    initial x = decide (k % 2 = 0) := by
  have hx : 0 ≤ x := (sq_nonneg (k : ℤ)).trans hl
  have hc : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
  have hl' : k^2 ≤ x.toNat := by exact_mod_cast (show (k : ℤ)^2 ≤ (x.toNat : ℤ) by omega)
  have hu' : x.toNat < (k+1)^2 := by exact_mod_cast (show (x.toNat : ℤ) < ((k : ℤ)+1)^2 by omega)
  have hs : x.toNat.sqrt = k := (Nat.eq_sqrt'.mpr ⟨hl', hu'⟩).symm
  simp [initial, hx, posRoad, hs]

lemma arbitrarily_far (coins : Coins) (t : ℕ) (b : Bool) (length : ℕ) (bound : ℤ) :
    ∃ start : ℤ, bound < start ∧
      ∀ x : ℤ, start ≤ x → x < start + length → evolution initial coins t x = b := by
  let R := bound.natAbs + length + 2*t + 2
  let k := 2*R + if b then 0 else 1
  have hk₁ : length + 2*t + 2 ≤ k := by dsimp [k, R]; split <;> omega
  have hk₂ : bound.natAbs + 1 ≤ k := by dsimp [k, R]; split <;> omega
  have hk₁' : (length : ℤ) + 2*t + 2 ≤ k := by exact_mod_cast hk₁
  have hk₂' : (bound.natAbs : ℤ) + 1 ≤ k := by exact_mod_cast hk₂
  have hb : bound ≤ (bound.natAbs : ℤ) := Int.le_natAbs
  have hp : decide (k % 2 = 0) = b := by cases b <;> simp [k, Nat.add_mod]
  refine ⟨(k : ℤ)^2 + t, ?_, ?_⟩
  · nlinarith
  · intro x hl hu
    apply persists initial coins b ((k : ℤ)^2) (((k : ℤ)+1)^2)
    · intro y hy₁ hy₂
      rw [shell k y hy₁ hy₂, hp]
    · exact hl
    · nlinarith

end RoadProof

theorem OMA.solution : type_of% @OMA.S_mo_54288.main := by
  exact ⟨RoadProof.initial, RoadProof.balanced, RoadProof.arbitrarily_far⟩
