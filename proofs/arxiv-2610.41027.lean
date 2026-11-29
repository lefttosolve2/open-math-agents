import OMAStatements.S_arxiv_2610_41027
import Mathlib

open OMA.S_arxiv_2610_41027 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41027.main := by
  intro n t r hres hdiv
  apply Nat.dvd_one.mp
  have hd1 : Nat.gcd n (4*t) ∣ 4*t := Nat.gcd_dvd_right _ _
  have hd2 : Nat.gcd n (4*t) ∣ n := Nat.gcd_dvd_left _ _
  have hd3 : Nat.gcd n (4*t) ∣ n + r := dvd_trans hd1 hres
  have hr : Nat.gcd n (4*t) ∣ r := (Nat.dvd_add_right hd2).mp hd3
  have h4 : Nat.gcd n (4*t) ∣ 4*t+1 := dvd_trans hr hdiv
  exact (Nat.dvd_add_right hd1).mp h4

