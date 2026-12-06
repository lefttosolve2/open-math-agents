import OMAReductions.R_oeis_a362528_R1
import Mathlib

-- Step oeis-a362528.R1.H1

open OMA.S_oeis_a362528

/-!
For k <= 500 every representation k = L(x) + y^2 has x < 13 (L(13) = 521 and the Lucas numbers stay
above 500 from there on) and y < 23. So the set is a filter of the box `range 13 x range 23`, and its
size is a plain recursive count `cntL LL k` over the list `LL` of the thirteen Lucas numbers below 500,
which the kernel evaluates for every k from 0 to 500 in six blocks.
-/

namespace A362528H1

def sumFrom (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + sumFrom f n

theorem sumFrom_eq (f : ℕ → ℕ) (n : ℕ) : ∑ i ∈ Finset.range n, f i = sumFrom f n := by
  induction n with
  | zero => simp [sumFrom]
  | succ n ih => rw [Finset.sum_range_succ, ih, sumFrom, add_comm]

/-- Number of y < 23 with l + y * y = k. -/
def inner (l k : ℕ) : ℕ := sumFrom (fun y => if l + y * y = k then 1 else 0) 23

def cntL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | l :: t, k => inner l k + cntL t k

/-- L(12), L(11), ..., L(0). -/
def LL : List ℕ := [322, 199, 123, 76, 47, 29, 18, 11, 7, 4, 3, 1, 2]

theorem lucas_big : ∀ n : ℕ, 500 < lucas (n + 13) ∧ 500 < lucas (n + 14)
  | 0 => by constructor <;> decide
  | n + 1 => by
    obtain ⟨h1, h2⟩ := lucas_big n
    refine ⟨h2, ?_⟩
    have h : lucas (n + 1 + 14) = lucas (n + 14) + lucas (n + 13) := by
      show lucas (n + 13 + 2) = lucas (n + 13 + 1) + lucas (n + 13)
      rw [lucas]
    omega

theorem set_eq (k : ℕ) (hk : k ≤ 500) :
    {xy : ℕ × ℕ | lucas xy.1 + xy.2 ^ 2 = k} =
      ↑((Finset.range 13 ×ˢ Finset.range 23).filter (fun xy : ℕ × ℕ => lucas xy.1 + xy.2 ^ 2 = k)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · by_contra hx
      obtain ⟨m, rfl⟩ : ∃ m, x = m + 13 := ⟨x - 13, by omega⟩
      have := (lucas_big m).1
      omega
    · by_contra hy
      have h1 : 23 * 23 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
      have h2 : y ^ 2 = y * y := sq y
      omega
  · exact fun h => h.2

theorem card_eq (k : ℕ) :
    ((Finset.range 13 ×ˢ Finset.range 23).filter
      (fun xy : ℕ × ℕ => lucas xy.1 + xy.2 ^ 2 = k)).card = cntL LL k := by
  have hin : ∀ x : ℕ, (∑ y ∈ Finset.range 23, if lucas x + y ^ 2 = k then 1 else 0) = inner (lucas x) k := by
    intro x
    rw [sumFrom_eq]
    simp only [inner, sq]
  rw [Finset.card_filter, Finset.sum_product]
  simp only [hin]
  rw [sumFrom_eq]
  rfl

def allTo (f : ℕ → Bool) (k0 : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f (k0 + n) && allTo f k0 n

theorem allTo_spec (f : ℕ → Bool) (k0 n : ℕ) (h : allTo f k0 n = true) :
    ∀ k, k0 ≤ k → k < k0 + n → f k = true := by
  induction n with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    rw [allTo, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases hk : k = k0 + n
    · rw [hk]; exact h.1
    · exact ih h.2 k h1 (by omega)

def okB (k : ℕ) : Bool := decide (cntL LL k ≤ 3)

theorem b0 : allTo okB 0 100 = true := by decide +kernel
theorem b1 : allTo okB 100 100 = true := by decide +kernel
theorem b2 : allTo okB 200 100 = true := by decide +kernel
theorem b3 : allTo okB 300 100 = true := by decide +kernel
theorem b4 : allTo okB 400 100 = true := by decide +kernel
theorem b5 : allTo okB 500 1 = true := by decide +kernel

theorem bound (k : ℕ) (hk : k ≤ 500) : cntL LL k ≤ 3 := by
  have h : okB k = true := by
    by_cases h1 : k < 100
    · exact allTo_spec okB 0 100 b0 k (by omega) (by omega)
    by_cases h2 : k < 200
    · exact allTo_spec okB 100 100 b1 k (by omega) (by omega)
    by_cases h3 : k < 300
    · exact allTo_spec okB 200 100 b2 k (by omega) (by omega)
    by_cases h4 : k < 400
    · exact allTo_spec okB 300 100 b3 k (by omega) (by omega)
    by_cases h5 : k < 500
    · exact allTo_spec okB 400 100 b4 k (by omega) (by omega)
    · exact allTo_spec okB 500 1 b5 k (by omega) (by omega)
  exact of_decide_eq_true h

theorem h1 : ∀ k : ℕ, k ≤ 500 → {xy : ℕ × ℕ | lucas xy.1 + xy.2 ^ 2 = k}.ncard ≤ 3 := by
  intro k hk
  rw [set_eq k hk, Set.ncard_coe_finset, card_eq]
  exact bound k hk

end A362528H1

theorem OMA.solution : OMA.R_oeis_a362528_R1.H1 := A362528H1.h1
