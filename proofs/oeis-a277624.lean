import OMAStatements.S_oeis_a277624

/-! Granville and Selfridge, "Product of integers in an interval, modulo squares"
(2001), Corollary 1. https://doi.org/10.37236/1549 -/

open OMA.S_oeis_a277624

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a277624.lean#L38-L64 (via LTS Wiki)
private theorem square_endpoint (m t : ℕ) (hm : 0 < m) (ht : 2 * m + 1 < t) :
    ∃ S : Finset ℕ,
      S ⊆ Finset.Icc ((2 * t + 1) * m + 1) ((2 * t + 1) * m + (2 * t + 1)) ∧
      IsSquare ((2 * t + 1) * m * ∏ x ∈ S, x) := by
  let n := (2 * t + 1) * m
  let a := 2 * m * (t + 1)
  let b := (2 * m + 1) * t
  let c := (2 * m + 1) * (t + 1)
  let d := 2 * (m + 1) * t
  let e := n + (2 * t + 1)
  have hna : n < a := by dsimp [n, a]; nlinarith
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hbc : b < c := by dsimp [b, c]; nlinarith
  have hcd : c < d := by dsimp [c, d]; nlinarith
  have hde : d < e := by dsimp [d, e, n]; nlinarith
  let S : Finset ℕ := {a, b, c, d, e}
  refine ⟨S, ?_, ?_⟩
  · change S ⊆ Finset.Icc (n + 1) e
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have prod : ∏ x ∈ S, x = a * (b * (c * (d * e))) := by
      simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton]; omega) [S]
    refine ⟨2 * m * (m + 1) * (2 * t + 1) * (2 * m + 1) * t * (t + 1), ?_⟩
    rw [prod]
    dsimp [a, b, c, d, e, n]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a277624.main := by
  rintro n hn composite ⟨p, hp, ⟨m, rfl⟩, big⟩
  have hm : 2 ≤ m := by
    by_contra! h
    interval_cases m
    · simp at hn
    · exact composite (by simpa using hp)
  rw [Nat.mul_div_cancel_left _ hp.pos] at big
  have small := big.trans (Nat.sqrt_lt_self hp.one_lt)
  have dom := Nat.le_sqrt'.mp (Nat.succ_le_of_lt big)
  have largest : A006530 (p * m) = p := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      obtain ⟨prime, div, _⟩ := Nat.mem_primeFactors.mp hq
      exact (prime.dvd_mul.mp div).elim (Nat.le_of_dvd hp.pos)
        (fun d => (Nat.le_of_dvd (by omega : 0 < m) d).trans small.le)
    · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, by omega⟩)
  rw [largest]
  unfold A092487
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · by_cases h : 4 * m + 3 < p
    · obtain ⟨t, rfl⟩ := hp.odd_of_ne_two (by omega)
      exact square_endpoint m t (by omega) (by omega)
    have : m = 2 := by nlinarith [sq_nonneg (m - 3 : ℤ)]
    subst m
    have : 9 ≤ p ∧ p ≤ 11 := by constructor <;> omega
    interval_cases p <;> try norm_num at hp
    exact ⟨{24, 33}, by decide, ⟨132, by norm_num [Finset.prod_insert]⟩⟩
  · rintro k ⟨S, bound, z, eq⟩
    rw [mul_assoc] at eq
    -- The square root divides the product after removing the squarefree factor p.
    have hd : p ∣ z * z := eq ▸ dvd_mul_right _ _
    have dz := (hp.dvd_mul.mp hd).elim id id
    have d := dz.trans (Squarefree.dvd_of_squarefree_of_mul_dvd_mul_right hp.prime.squarefree eq.symm.dvd)
    have nd : ¬ p ∣ m := fun h => small.not_ge (Nat.le_of_dvd (by omega) h)
    obtain ⟨x, hx, dx⟩ := (hp.prime.dvd_finsetProd_iff id).mp ((hp.dvd_mul.mp d).resolve_left nd)
    have := Finset.mem_Icc.mp (bound hx)
    exact (Nat.le_of_dvd (by omega : 0 < x - p*m)
      (Nat.dvd_sub dx (dvd_mul_right p m))).trans (by omega)
