import OMAReductions.R_oeis_a039508_R1_H2_R1
import Mathlib

/-! Stopping-time certificates for the `3x + 5` map on the classes `x = 2^j q + r`. -/

private lemma T_ev {A B : ℕ} (hA : A % 2 = 0) (hB : B % 2 = 0) (q : ℕ) :
    OMA.S_oeis_a039508.T (A * q + B) = A / 2 * q + B / 2 := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hA
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hB
  subst ha
  subst hb
  unfold OMA.S_oeis_a039508.T
  have hm : ((2*a)*q + 2*b) % 2 = 0 := by
    rw [show (2*a)*q + 2*b = 2*(a*q+b) by ring]
    exact Nat.mul_mod_right 2 (a*q+b)
  rw [if_pos hm]
  have h1 : (2*a)/2 = a := by omega
  have h2 : (2*b)/2 = b := by omega
  rw [h1, h2, show (2*a)*q + 2*b = 2*(a*q+b) by ring]
  exact Nat.mul_div_right (a*q+b) (m := 2) (by norm_num)

private lemma T_od {A B : ℕ} (hA : A % 2 = 0) (hB : B % 2 = 1) (q : ℕ) :
    OMA.S_oeis_a039508.T (A * q + B) = (3 * A) * q + (3 * B + 5) := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hA
  obtain ⟨c, hc⟩ : ∃ c, B = 2*c + 1 := ⟨B/2, by omega⟩
  subst ha
  subst hc
  unfold OMA.S_oeis_a039508.T
  have hm : ((2*a)*q + (2*c+1)) % 2 = 1 := by
    rw [show (2*a)*q + (2*c+1) = 2*(a*q+c)+1 by ring, Nat.add_mod, Nat.mul_mod_right]
  rw [if_neg (by rw [hm]; decide)]
  ring

lemma OMA.A039508.c12_gen (r c x : ℕ) (h : x % 4096 = r) (hcr : c < r)
    (key : ∀ q, OMA.S_oeis_a039508.T^[19] (4096 * q + r) = 2187 * q + c) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + r := ⟨x / 4096, by omega⟩
  rw [hq]
  exact ⟨19, Or.inl (by rw [key q]; omega)⟩

lemma OMA.A039508.c12_43 (x : ℕ) (h : x % 4096 = 43) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 43 26 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_91 (x : ℕ) (h : x % 4096 = 91) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 91 52 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_299 (x : ℕ) (h : x % 4096 = 299) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 299 163 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_323 (x : ℕ) (h : x % 4096 = 323) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 323 176 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_579 (x : ℕ) (h : x % 4096 = 579) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 579 313 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_647 (x : ℕ) (h : x % 4096 = 647) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 647 349 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_667 (x : ℕ) (h : x % 4096 = 667) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 667 359 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_743 (x : ℕ) (h : x % 4096 = 743) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 743 401 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_923 (x : ℕ) (h : x % 4096 = 923) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 923 496 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_999 (x : ℕ) (h : x % 4096 = 999) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 999 538 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_1083 (x : ℕ) (h : x % 4096 = 1083) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 1083 581 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_1155 (x : ℕ) (h : x % 4096 = 1155) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 1155 620 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_1339 (x : ℕ) (h : x % 4096 = 1339) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 1339 718 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_1411 (x : ℕ) (h : x % 4096 = 1411) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 1411 757 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_1915 (x : ℕ) (h : x % 4096 = 1915) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 1915 1025 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_1963 (x : ℕ) (h : x % 4096 = 1963) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 1963 1051 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_1991 (x : ℕ) (h : x % 4096 = 1991) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 1991 1067 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_2059 (x : ℕ) (h : x % 4096 = 2059) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 2059 1103 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_2247 (x : ℕ) (h : x % 4096 = 2247) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 2247 1204 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_2315 (x : ℕ) (h : x % 4096 = 2315) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 2315 1240 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_2587 (x : ℕ) (h : x % 4096 = 2587) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 2587 1384 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_2823 (x : ℕ) (h : x % 4096 = 2823) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 2823 1511 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_3003 (x : ℕ) (h : x % 4096 = 3003) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 3003 1606 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_3075 (x : ℕ) (h : x % 4096 = 3075) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 3075 1645 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_3079 (x : ℕ) (h : x % 4096 = 3079) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 3079 1648 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_3171 (x : ℕ) (h : x % 4096 = 3171) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 3171 1697 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_3307 (x : ℕ) (h : x % 4096 = 3307) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 3307 1769 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_3427 (x : ℕ) (h : x % 4096 = 3427) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 3427 1834 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_3563 (x : ℕ) (h : x % 4096 = 3563) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 3563 1906 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

lemma OMA.A039508.c12_3931 (x : ℕ) (h : x % 4096 = 3931) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) :=
  OMA.A039508.c12_gen 3931 2102 x h (by norm_num) (by intro q; simp [Function.iterate_succ_apply', T_ev, T_od])

theorem OMA.solution : OMA.R_oeis_a039508_R1_H2_R1.H1 := by
  intro x _ _ hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A039508.c12_43 x h
  · exact OMA.A039508.c12_91 x h
  · exact OMA.A039508.c12_299 x h
  · exact OMA.A039508.c12_323 x h
  · exact OMA.A039508.c12_579 x h
  · exact OMA.A039508.c12_647 x h
  · exact OMA.A039508.c12_667 x h
  · exact OMA.A039508.c12_743 x h
  · exact OMA.A039508.c12_923 x h
  · exact OMA.A039508.c12_999 x h
  · exact OMA.A039508.c12_1083 x h
  · exact OMA.A039508.c12_1155 x h
  · exact OMA.A039508.c12_1339 x h
  · exact OMA.A039508.c12_1411 x h
  · exact OMA.A039508.c12_1915 x h
  · exact OMA.A039508.c12_1963 x h
  · exact OMA.A039508.c12_1991 x h
  · exact OMA.A039508.c12_2059 x h
  · exact OMA.A039508.c12_2247 x h
  · exact OMA.A039508.c12_2315 x h
  · exact OMA.A039508.c12_2587 x h
  · exact OMA.A039508.c12_2823 x h
  · exact OMA.A039508.c12_3003 x h
  · exact OMA.A039508.c12_3075 x h
  · exact OMA.A039508.c12_3079 x h
  · exact OMA.A039508.c12_3171 x h
  · exact OMA.A039508.c12_3307 x h
  · exact OMA.A039508.c12_3427 x h
  · exact OMA.A039508.c12_3563 x h
  · exact OMA.A039508.c12_3931 x h
