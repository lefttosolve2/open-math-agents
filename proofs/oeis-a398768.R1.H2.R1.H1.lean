import OMAReductions.R_oeis_a398768_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a398768_R1_H2_R1.H1 := by
  rintro k hk hd _ ⟨r, hr⟩ hdvd
  generalize Nat.digits 10 k = l at hd hr hdvd
  have : l.sum % 2 = l.length % 2 := by
    clear hr hdvd; revert hd; induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      have := ih fun d h' => h d (by simp [h'])
      simp only [List.sum_cons, List.length_cons]
      rcases h a (by simp) with rfl | rfl | rfl | rfl <;> omega
  have : 2 ∣ k := (dvd_mul_of_dvd_right (by omega : 2 ∣ l.sum) _).trans hdvd
  omega
