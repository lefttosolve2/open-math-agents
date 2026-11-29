import OMAReductions.R_oeis_a132946_R1
import Mathlib

namespace A132946Val

open OMA.S_oeis_a132946

private theorem sInf_eq (u : Finset ℕ) (N v : ℕ) (hv : 0 < v ∧ v ∉ u ∧ v ∣ N)
    (hmin : ∀ k < v, ¬ (0 < k ∧ k ∉ u ∧ k ∣ N)) :
    sInf {k : ℕ | 0 < k ∧ k ∉ u ∧ k ∣ N} = v := by
  apply le_antisymm (Nat.sInf_le hv)
  by_contra hlt
  rw [not_le] at hlt
  exact hmin _ hlt (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ u ∧ k ∣ N}) ⟨v, hv⟩)

private theorem nthp (m p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = m) :
    Nat.nth Nat.Prime m = p := by
  rw [← hc]
  exact Nat.nth_count hp

private theorem step_eq (u : Finset ℕ) (m p v : ℕ) (hp : Nat.nth Nat.Prime m = p)
    (hv : 0 < v ∧ v ∉ u ∧ v ∣ p - 1) (hmin : ∀ k < v, ¬ (0 < k ∧ k ∉ u ∧ k ∣ p - 1)) :
    stepFrom u m = v := by
  unfold stepFrom
  rw [hp]
  exact sInf_eq u (p - 1) v hv hmin

private theorem u0 : used 0 = (∅ : Finset ℕ) := by rw [used]

private theorem s0 : stepFrom ((∅ : Finset ℕ)) 0 = 1 :=
  step_eq _ 0 2 1 (nthp 0 2 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u1 : used 1 = insert 1 ((∅ : Finset ℕ)) := by
  rw [used, u0, s0]

private theorem s1 : stepFrom (insert 1 ((∅ : Finset ℕ))) 1 = 2 :=
  step_eq _ 1 3 2 (nthp 1 3 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u2 : used 2 = insert 2 (insert 1 ((∅ : Finset ℕ))) := by
  rw [used, u1, s1]

private theorem s2 : stepFrom (insert 2 (insert 1 ((∅ : Finset ℕ)))) 2 = 4 :=
  step_eq _ 2 5 4 (nthp 2 5 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u3 : used 3 = insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))) := by
  rw [used, u2, s2]

private theorem s3 : stepFrom (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))) 3 = 3 :=
  step_eq _ 3 7 3 (nthp 3 7 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u4 : used 4 = insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))) := by
  rw [used, u3, s3]

private theorem s4 : stepFrom (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))) 4 = 5 :=
  step_eq _ 4 11 5 (nthp 4 11 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u5 : used 5 = insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))) := by
  rw [used, u4, s4]

private theorem s5 : stepFrom (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))) 5 = 6 :=
  step_eq _ 5 13 6 (nthp 5 13 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u6 : used 6 = insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))) := by
  rw [used, u5, s5]

private theorem s6 : stepFrom (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))) 6 = 8 :=
  step_eq _ 6 17 8 (nthp 6 17 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u7 : used 7 = insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))) := by
  rw [used, u6, s6]

private theorem s7 : stepFrom (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))) 7 = 9 :=
  step_eq _ 7 19 9 (nthp 7 19 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u8 : used 8 = insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))) := by
  rw [used, u7, s7]

private theorem s8 : stepFrom (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))))) 8 = 11 :=
  step_eq _ 8 23 11 (nthp 8 23 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u9 : used 9 = insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))))) := by
  rw [used, u8, s8]

private theorem s9 : stepFrom (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))))) 9 = 7 :=
  step_eq _ 9 29 7 (nthp 9 29 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u10 : used 10 = insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))))) := by
  rw [used, u9, s9]

private theorem s10 : stepFrom (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))))))) 10 = 10 :=
  step_eq _ 10 31 10 (nthp 10 31 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u11 : used 11 = insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))))))) := by
  rw [used, u10, s10]

private theorem s11 : stepFrom (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))))))) 11 = 12 :=
  step_eq _ 11 37 12 (nthp 11 37 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u12 : used 12 = insert 12 (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))))))) := by
  rw [used, u11, s11]

private theorem s12 : stepFrom (insert 12 (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))))))))) 12 = 20 :=
  step_eq _ 12 41 20 (nthp 12 41 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u13 : used 13 = insert 20 (insert 12 (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))))))))) := by
  rw [used, u12, s12]

private theorem s13 : stepFrom (insert 20 (insert 12 (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))))))))) 13 = 14 :=
  step_eq _ 13 43 14 (nthp 13 43 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u14 : used 14 = insert 14 (insert 20 (insert 12 (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))))))))) := by
  rw [used, u13, s13]

private theorem s14 : stepFrom (insert 14 (insert 20 (insert 12 (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))))))))))) 14 = 23 :=
  step_eq _ 14 47 23 (nthp 14 47 (by norm_num) (by decide)) (by decide) (by decide)

private theorem u15 : used 15 = insert 23 (insert 14 (insert 20 (insert 12 (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ)))))))))))))))) := by
  rw [used, u14, s14]

private theorem s15 : stepFrom (insert 23 (insert 14 (insert 20 (insert 12 (insert 10 (insert 7 (insert 11 (insert 9 (insert 8 (insert 6 (insert 5 (insert 3 (insert 4 (insert 2 (insert 1 ((∅ : Finset ℕ))))))))))))))))) 15 = 13 :=
  step_eq _ 15 53 13 (nthp 15 53 (by norm_num) (by decide)) (by decide) (by decide)

end A132946Val

open A132946Val OMA.S_oeis_a132946 in
theorem OMA.solution : OMA.R_oeis_a132946_R1.H2 := by
  unfold OMA.R_oeis_a132946_R1.H2 A132948
  rw [show 16 - 1 = 15 from rfl, u15, s15]
