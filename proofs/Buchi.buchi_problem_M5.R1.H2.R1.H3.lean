import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
-- Step Buchi.buchi_problem_M5.R1.H2.R1.H3: hypothesis H3 of reduction Buchi.buchi_problem_M5.R1.H2.R1
-- Credit: @ehsanmok
-- Finite check: c ≤ 6 forces b < 24 and a ≤ 207; all 2020 admissible triples with d > 0 are checked
-- by decide +kernel.

namespace OMA.ABuchiH3

def ok (a b c : ℤ) : Bool :=
  let d := (4*c-b)*a-b*(2*b+c)
  let t := (b-c)*a+(2*b+c)*(b+c)
  let n := (a-b)*t
  !(decide (0 < d)) || !(decide (n^2-2*a*b*d^2-6*a*b*t*d = (Int.gcd d n : ℤ)^2))

def adm (a b c : ℤ) : Bool :=
  decide (0 < c) && decide (c ≤ 6) && decide (c < b) && decide (b < a) && decide (a ≤ 9*b) &&
    decide (b < 4*c)

theorem chk : (List.range 7).all (fun c => (List.range 24).all (fun b => (List.range 208).all
    (fun a => !(adm (a : ℤ) (b : ℤ) (c : ℤ)) || ok (a : ℤ) (b : ℤ) (c : ℤ)))) = true := by
  decide +kernel

end OMA.ABuchiH3

open OMA.ABuchiH3

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H3 := by
  intro a b c h0 h6 hcb hba ha9 hb4
  lift c to ℕ using h0.le
  lift b to ℕ using (by omega)
  lift a to ℕ using (by omega)
  have hk := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp chk c (List.mem_range.mpr (by omega)))
      b (List.mem_range.mpr (by omega))) a (List.mem_range.mpr (by omega))
  have hadm : adm (a : ℤ) (b : ℤ) (c : ℤ) = true := by
    simp only [adm, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [hadm, Bool.not_true, Bool.false_or] at hk
  simp only [ok, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk
  intro d t n hd heq
  rcases hk with h | h
  · exact h hd
  · exact h heq
