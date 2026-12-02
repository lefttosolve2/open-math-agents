import OMAReductions.R_mse_2749067_R1_H2_R1

/-!
This file formalizes the complementary-factorial quadratic character criterion of
C. Helou and L. Haddad, *A note on a problem of Brocard-Ramanujan*,
Ramanujan Journal 17 (2008), 155–161, Lemma 1.1.
Theorem 1.5 and Examples 1.6 of that paper give the nonsquare classes for
the shift four, including the class of primes congruent to 5 modulo 168 used
below. The additional compositeness conditions place this class in the
residual case of the parent reduction. DOI: 10.1007/s11139-008-9139-8.
-/
-- Credit: @thesky1231
namespace OMA.R_mse_2749067_R1_H2_R1

/-- The complementary factorial product modulo a prime. -/
private theorem complement (p : ℕ) [Fact p.Prime] (m t : ℕ) (h : m+t+1 = p) :
    (m.factorial : ZMod p) * (t.factorial : ZMod p) = (-1)^(t+1) := by
  induction t generalizing m with
  | zero =>
    have hh := ZMod.wilsons_lemma (p := p)
    rw [show p-1=m by omega] at hh
    simpa using hh
  | succ t ih =>
    have prev := ih (m+1) (by omega)
    have hp0 : ((m : ZMod p) + (t : ZMod p) + 2) = 0 := by
      have hh : m+t+2 = p := by omega
      simpa [Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod p)) hh
    rw [Nat.factorial_succ] at prev ⊢
    push_cast at prev ⊢
    rw [pow_succ (-1 : ZMod p) (t+1)]
    linear_combination -prev + (m.factorial : ZMod p) * (t.factorial : ZMod p) * hp0

theorem square_test (p m t : ℕ) (hp : p.Prime) (h : m+t+1=p) (hs : IsSquare (m.factorial+1)) :
    IsSquare ((t.factorial : ZMod p) * ((t.factorial : ZMod p) + (-1)^(t+1))) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := hs
  have hh : (m.factorial : ZMod p) + 1 = (u : ZMod p) * u := by exact_mod_cast congrArg (fun x : ℕ => (x : ZMod p)) hu
  have hc := complement p m t h
  refine ⟨(t.factorial : ZMod p) * u, ?_⟩
  linear_combination (t.factorial : ZMod p)^2 * hh - (t.factorial : ZMod p) * hc

/-- At offset four the Wilson discriminant is 42. -/
private theorem exclusion (m p : ℕ) (hm : m+4=p) (hp : p.Prime) (hres : p % 168 = 5) :
    ¬ IsSquare (m.factorial+1) := by
  intro hs
  have hh := square_test p m 3 hp (by omega) hs
  norm_num [Nat.factorial] at hh
  have hodd := hp.odd_of_ne_two (by omega)
  have hj : jacobiSym (42 : ℤ) p = -1 := by
    rw [jacobiSym.mod_right _ hodd]
    change jacobiSym 42 (p % 168) = -1
    rw [hres]
    norm_num
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj (by simpa using hh)

/-- The offset-four test excludes arbitrarily large indices for which none of the
three earlier offsets even gives a prime. Use q = 5 (mod 168) and m = q-4. -/
theorem arbitrarily_large_exclusions (B : ℕ) : ∃ m > B,
    (∀ j ∈ Finset.Icc 1 3, ¬ (m+j).Prime) ∧ ¬ IsSquare (m.factorial+1) := by
  obtain ⟨p, hpB, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B+24)
    (q := 168) (a := 5) (by decide) (by decide)
  have hh : p % 168 = 5 := hpmod
  let m := p-4
  have hm : m+4=p := by dsimp [m]; omega
  refine ⟨m, by omega, ?_, exclusion m p hm hp hh⟩
  intro j hj hjp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
  interval_cases j
  · have := hjp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at this
    omega
  · have hd : 3 ∣ m+2 := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.dvd_prime hjp).mp hd
    omega
  · have := hjp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at this
    omega

end OMA.R_mse_2749067_R1_H2_R1

theorem OMA.solution : OMA.R_mse_2749067_R1_H2_R1.H1 := by
  intro m t hp hs neg
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one neg
  simpa using
    OMA.R_mse_2749067_R1_H2_R1.square_test (m+t+1) m t hp rfl hs
