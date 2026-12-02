import OMAStatements.S_mo_513991
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace D8RGS
open OMA.S_mo_513991

def choices (j k : ℕ) : Finset (Fin (k+1) → ℕ) :=
  Fintype.piFinset (fun i => if i=0 then {0} else Finset.range j)

abbrev growth {k : ℕ} (a : Fin (k+1) → ℕ) : Prop :=
  ∀ i : Fin (k+1), 0 < i.val → a i ≤ prefixMax a i+1

lemma W_eq (j k : ℕ) (hj : 0 < j) :
    W j k=(choices j k).filter growth := by
  ext a
  simp only [W,choices,Finset.mem_filter,Fintype.mem_piFinset]
  constructor
  · rintro ⟨ha,h0,hg⟩
    refine ⟨?_,hg⟩
    intro i
    by_cases hi : i=0
    · simpa [hi] using h0
    · simpa [hi] using ha i
  · rintro ⟨ha,hg⟩
    have h0 : a 0=0 := by simpa using ha 0
    refine ⟨?_,h0,hg⟩
    intro i
    by_cases hi : i=0
    · simpa [hi,h0] using hj
    · simpa [hi] using ha i

lemma count_two (k : ℕ) : (W 2 k).card=2^k := by
  have he : W 2 k=choices 2 k := by
    rw [W_eq 2 k (by decide)]
    apply Finset.filter_eq_self.mpr
    intro a ha i hi
    have hai := Fintype.mem_piFinset.mp ha i
    have hiz : i ≠ 0 := by intro h; subst i; simp at hi
    have hlt : a i < 2 := by simpa [hiz] using hai
    omega
  rw [he,choices,Fintype.card_piFinset]
  simp [Fin.prod_univ_succ]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def count_three_1 : 2*((choices 3 1).filter growth).card=3^1+1 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def count_three_2 : 2*((choices 3 2).filter growth).card=3^2+1 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def count_three_3 : 2*((choices 3 3).filter growth).card=3^3+1 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def count_three_4 : 2*((choices 3 4).filter growth).card=3^4+1 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def count_three_5 : 2*((choices 3 5).filter growth).card=3^5+1 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def count_three_6 : 2*((choices 3 6).filter growth).card=3^6+1 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def count_three_7 : 2*((choices 3 7).filter growth).card=3^7+1 := by decide +kernel

lemma solution : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → (W 2 k).card=2^k ∧ 2*(W 3 k).card=3^k+1 := by
  intro k hk hk'
  refine ⟨count_two k,?_⟩
  rw [W_eq 3 k (by decide)]
  interval_cases k
  · exact count_three_1
  · exact count_three_2
  · exact count_three_3
  · exact count_three_4
  · exact count_three_5
  · exact count_three_6
  · exact count_three_7
end D8RGS

theorem OMA.solution : type_of% @OMA.S_mo_513991.main := D8RGS.solution
