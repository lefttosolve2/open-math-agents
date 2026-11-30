import OMAReductions.R_oeis_a205649_R1

namespace A7A205649

theorem prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n-1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n)^(n-1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n)^((n-1)/x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

theorem p1 : Nat.Prime 35115103 := by norm_num

theorem p2 : Nat.Prime 140460413 := by
  refine prime_of_lucas_list 140460413 2 [(2, 2), (35115103, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨p1, by reduce_mod_char; decide +kernel⟩

theorem p3 : Nat.Prime 12079595519 := by
  refine prime_of_lucas_list 12079595519 17 [(2, 1), (43, 1), (140460413, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨p2, by reduce_mod_char; decide +kernel⟩

theorem p4 : Nat.Prime 24159191039 := by
  refine prime_of_lucas_list 24159191039 7 [(2, 1), (12079595519, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨p3, by reduce_mod_char; decide +kernel⟩

theorem p5 : Nat.Prime 24159191041 := by
  refine prime_of_lucas_list 24159191041 7 [(2, 29), (3, 2), (5, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

theorem xor_val : (24159191039 : ℕ) ^^^ (24159191039 + 2) = 1073741822 := by decide +kernel

theorem dist_val : OMA.S_oeis_a205649.hammingDist2 24159191039 (24159191039 + 2) = 29 := by
  unfold OMA.S_oeis_a205649.hammingDist2
  rw [xor_val]
  norm_num

end A7A205649

theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  refine ⟨24159191039, A7A205649.p4, A7A205649.p5, ?_⟩
  rw [A7A205649.dist_val]
  omega
