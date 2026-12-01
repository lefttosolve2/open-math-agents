import OMAReductions.R_oeis_a225538_R1

/-! Step H1: a finite check by kernel computation, in blocks of 500 seeds. -/

namespace OMA.A225538H1
open OMA.S_oeis_a225538

instance decPal : DecidablePred IsPal := fun k => inferInstanceAs (Decidable (_ = _))

def P (n : ℕ) : Prop := (n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) ∨
  ∃ m : Fin 24, 0 < m.val ∧ IsPal (step^[m.val] n)

instance decP : DecidablePred P := fun n => by unfold P; infer_instance

def blk0 : ∀ k < 500, P (0 + k) := by decide +kernel
def blk1 : ∀ k < 500, P (500 + k) := by decide +kernel
def blk2 : ∀ k < 500, P (1000 + k) := by decide +kernel
def blk3 : ∀ k < 500, P (1500 + k) := by decide +kernel
def blk4 : ∀ k < 500, P (2000 + k) := by decide +kernel
def blk5 : ∀ k < 500, P (2500 + k) := by decide +kernel
def blk6 : ∀ k < 500, P (3000 + k) := by decide +kernel
def blk7 : ∀ k < 484, P (3500 + k) := by decide +kernel

theorem allP (n : ℕ) (h : n ≤ 3983) : P n := by
  by_cases h0 : n < 500
  · have := blk0 (n - 0) (by omega)
    rwa [show 0 + (n - 0) = n by omega] at this
  by_cases h1 : n < 1000
  · have := blk1 (n - 500) (by omega)
    rwa [show 500 + (n - 500) = n by omega] at this
  by_cases h2 : n < 1500
  · have := blk2 (n - 1000) (by omega)
    rwa [show 1000 + (n - 1000) = n by omega] at this
  by_cases h3 : n < 2000
  · have := blk3 (n - 1500) (by omega)
    rwa [show 1500 + (n - 1500) = n by omega] at this
  by_cases h4 : n < 2500
  · have := blk4 (n - 2000) (by omega)
    rwa [show 2000 + (n - 2000) = n by omega] at this
  by_cases h5 : n < 3000
  · have := blk5 (n - 2500) (by omega)
    rwa [show 2500 + (n - 2500) = n by omega] at this
  by_cases h6 : n < 3500
  · have := blk6 (n - 3000) (by omega)
    rwa [show 3000 + (n - 3000) = n by omega] at this
  by_cases h7 : n < 3984
  · have := blk7 (n - 3500) (by omega)
    rwa [show 3500 + (n - 3500) = n by omega] at this
  omega

end OMA.A225538H1

open OMA.A225538H1 in
theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := by
  intro n hn hne
  rcases allP n hn with h | h
  · exact absurd h hne
  · exact h
