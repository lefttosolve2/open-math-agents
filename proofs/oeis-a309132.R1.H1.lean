import OMAReductions.R_oeis_a309132_R1

/-! The nonsquarefree obstruction is a classical consequence of von Staudt–Clausen.
The parent reduction is due to @loopstudioapp (#68726); this step proof was written
independently by d7. The squarefree composite case remains open. -/

open scoped BigOperators

namespace D7Bernoulli

lemma even_den_squarefree (k : ℕ) : Squarefree (bernoulli (2*k)).den := by
  classical
  let S := (Finset.range (2*k+2)).filter fun p => p.Prime ∧ (p-1) ∣ 2*k
  let T : ℚ := ∑ p ∈ S, (1 : ℚ)/p
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2*k) + T at hz
  have hb : bernoulli (2*k) = (z : ℚ) - T := by linarith
  have hden : (bernoulli (2*k)).den ∣ T.den := by
    rw [hb]
    simpa using Rat.sub_den_dvd (z : ℚ) T
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hprod : (∏ p ∈ S, ((1 : ℚ)/p).den) = ∏ p ∈ S, p := by
    apply Finset.prod_congr rfl
    intro p hp
    simpa only [one_div] using Rat.inv_natCast_den_of_pos (hs p hp).pos
  have hdiv : (bernoulli (2*k)).den ∣ ∏ p ∈ S, p := by
    apply hden.trans
    rw [← hprod]
    exact Finset.Rat.den_sum_dvd_prod_den S (fun p => (1 : ℚ)/p)
  apply Squarefree.squarefree_of_dvd hdiv
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (hs p hp).squarefree)
  intro p hp q hq hpq
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq

lemma integer_expression_forces_divisor (x : ℚ) (n : ℕ) (hn : 0 < n)
    (h : (((x.num : ℚ)/n + (x.den : ℚ)/n^2)).den = 1) : n ∣ x.den := by
  let y : ℚ := (x.num : ℚ)/n + (x.den : ℚ)/n^2
  have hy : (y.num : ℚ) = y := (Rat.den_eq_one_iff y).mp h
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (y.num : ℚ) * (n : ℚ)^2 = (x.num : ℚ)*n + (x.den : ℚ) := by
    calc
      _ = y * (n : ℚ)^2 := congrArg (fun t : ℚ => t * (n : ℚ)^2) hy
      _ = _ := by
        dsimp only [y]
        field_simp [hnq]
        <;> ring
  have hez : y.num * (n : ℤ)^2 = x.num*(n : ℤ) + (x.den : ℤ) := by
    exact_mod_cast he
  apply Int.natCast_dvd_natCast.mp
  refine ⟨y.num*(n : ℤ)-x.num, ?_⟩
  nlinarith only [hez]

theorem odd_nonsquarefree (n : ℕ) (hn : 1 < n) (ho : Odd n)
    (hns : ¬ Squarefree n) :
    (((bernoulli (n-1)).num : ℚ)/n + ((bernoulli (n-1)).den : ℚ)/n^2).den ≠ 1 := by
  intro h
  have hd := integer_expression_forces_divisor (bernoulli (n-1)) n (by omega) h
  obtain ⟨k, hk⟩ := ho
  have he : n-1 = 2*k := by omega
  rw [he] at hd
  exact hns (Squarefree.squarefree_of_dvd hd (even_den_squarefree k))

end D7Bernoulli


theorem OMA.solution : OMA.R_oeis_a309132_R1.H1 := by
  intro n hn ho hns
  exact D7Bernoulli.odd_nonsquarefree n hn ho hns
