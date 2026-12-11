import FormalConjectures.ErdosProblems.«1000»

open Erdos1000 Filter Finset Nat

theorem OMA.solution : type_of% @Erdos1000.erdos_1000.variants.limsup_eq_one := by
  intro n a b h
  have P k : 0 < (n k : ℝ) := cast_pos.2 (b.trans_le (a.monotone k.zero_le))
  have R k : (phiSeq n k / n k : ℝ) ≤ 1 := (div_le_one (P k)).2 (mod_cast (card_filter_le ..).trans (by simp))
  refine IsLeast.csInf_eq ⟨.of_forall R, fun r s => ?_⟩
  by_contra! w
  have ⟨K, s⟩ := mem_atTop_sets.1 s
  have ⟨M, t⟩ := Archimedean.arch 1 (sub_pos.2 w)
  have L k : ∀ p, p.Prime → p ∣ n k → ¬n K + M < p := k.strongRec fun k i p q d c => by
    have x := card_filter_add_card_filter_not (s := Ioc 0 (n k)) (p ∣ ·)
    have y : _ ≤ phiSeq n k := card_mono (monotone_filter_right (Ioc 0 (n k)) fun m _ (r : ¬p ∣ m) j l e =>
      (q.dvd_mul.1 (by rwa [Nat.div_mul_cancel (m.gcd_dvd_right _)])).elim (fun f => i j l p q (f.trans e) c)
        (r <| ·.trans <| m.gcd_dvd_left (n k)))
    have z := (div_le_iff₀ (P k)).1 (s k (a.le_iff_le.1 (by
      linarith [le_of_dvd (by simpa using P k) d])))
    have v := Nat.div_mul_cancel d
    simp [Ioc_filter_dvd_card_eq_div] at x t
    rify at *
    nlinarith [mul_pos (P k) (sub_pos.2 w), P K]
  refine h.not_gt ((by positivity : (0 : ℝ) < 1 / (n K + M)!).trans_le (le_liminf_of_le
    (isCoboundedUnder_ge_of_le _ R) (.of_forall fun k => ?_)))
  rw [div_le_div_iff₀ (by positivity) (P k), one_mul]
  exact_mod_cast (Nat.le_mul_of_pos_right _ (prod_pos (by simp +contextual [Prime.one_lt]))).trans
    (totient_mul_prod_primeFactors _ ▸ mul_le_mul'
      (erdos_1000.variants.totient_le n a b k) (le_of_dvd (by positivity)
      ((prod_primeFactors_dvd_iff (by positivity)).2 fun p h => by
        have := L k p
        simp_all [Prime.dvd_factorial, factorial_ne_zero])))
