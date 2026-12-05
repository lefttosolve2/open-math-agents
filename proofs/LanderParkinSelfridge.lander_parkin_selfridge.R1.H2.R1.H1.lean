import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1

/-!
Proof of the primitive symmetry reduction by strong induction
on the sum of the entries of the left tuple.
-/

open scoped BigOperators

set_option maxHeartbeats 800000 in
private theorem lps_ordered_descent
    (h : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H2)
    (k n m : ℕ)
    (hk : 5 ≤ k)
    (hn : 0 < n)
    (hnm : n ≤ m)
    (hlt : n + m < k)
    (x : Fin n → ℕ)
    (y : Fin m → ℕ)
    (hx : ∀ i, 0 < x i)
    (hy : ∀ j, 0 < y j)
    (hd : ∀ i j, x i ≠ y j) :
    (∑ i, x i ^ k) ≠ (∑ j, y j ^ k) := by
  classical
  unfold OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H2 at h
  have aux : ∀ s : ℕ,
      ∀ (u : Fin n → ℕ) (v : Fin m → ℕ),
        (∑ i, u i) = s →
        (∀ i, 0 < u i) →
        (∀ j, 0 < v j) →
        (∀ i j, u i ≠ v j) →
        (∑ i, u i ^ k) ≠ (∑ j, v j ^ k) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro u v hs hu hv huv he
      by_cases hprim :
          ∀ p : ℕ, p.Prime →
            (∃ i, ¬ p ∣ u i) ∨ (∃ j, ¬ p ∣ v j)
      · exact h k n m u v hk hn hnm hlt hu hv huv hprim he
      · push_neg at hprim
        obtain ⟨p, hp, hpu, hpv⟩ := hprim
        have huE : ∀ i : Fin n, ∃ q : ℕ, u i = p * q := by
          intro i
          exact hpu i
        have hvE : ∀ j : Fin m, ∃ q : ℕ, v j = p * q := by
          intro j
          exact hpv j
        choose u' hu' using huE
        choose v' hv' using hvE
        have hu'pos : ∀ i, 0 < u' i := by
          intro i
          by_contra hi
          have hz : u' i = 0 := by omega
          have hh := hu' i
          rw [hz, mul_zero] at hh
          have hh' := hu i
          omega
        have hv'pos : ∀ j, 0 < v' j := by
          intro j
          by_contra hj
          have hz : v' j = 0 := by omega
          have hh := hv' j
          rw [hz, mul_zero] at hh
          have hh' := hv j
          omega
        have huv' : ∀ i j, u' i ≠ v' j := by
          intro i j hij
          apply huv i j
          rw [hu' i, hv' j, hij]
        have hsumu :
            (∑ i, u i ^ k) =
              p ^ k * (∑ i, u' i ^ k) := by
          simp_rw [hu', mul_pow, Finset.mul_sum]
        have hsumv :
            (∑ j, v j ^ k) =
              p ^ k * (∑ j, v' j ^ k) := by
          simp_rw [hv', mul_pow, Finset.mul_sum]
        have he' :
            (∑ i, u' i ^ k) = (∑ j, v' j ^ k) := by
          rw [hsumu, hsumv] at he
          have hpne : p ^ k ≠ 0 :=
            ne_of_gt (pow_pos hp.pos k)
          exact mul_left_cancel₀ hpne he
        have hscale :
            (∑ i, u i) = p * (∑ i, u' i) := by
          simp_rw [hu', Finset.mul_sum]
        let i0 : Fin n := ⟨0, hn⟩
        have hsingle :
            u' i0 ≤ ∑ i : Fin n, u' i := by
          exact Finset.single_le_sum
            (fun i _ => Nat.zero_le (u' i))
            (Finset.mem_univ i0)
        have hsumpos : 0 < ∑ i : Fin n, u' i :=
          lt_of_lt_of_le (hu'pos i0) hsingle
        have hsmaller : (∑ i, u' i) < s := by
          calc
            (∑ i, u' i) < p * (∑ i, u' i) := by
              simpa only [one_mul] using
                (mul_lt_mul_of_pos_right hp.one_lt hsumpos)
            _ = s := hscale.symm.trans hs
        exact ih (∑ i, u' i) hsmaller
          u' v' rfl hu'pos hv'pos huv' he'
  exact aux (∑ i, x i) x y rfl hx hy hd

theorem OMA.solution :
    OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1
  intro h k n m x y hk hn hm hx hy hd he
  by_contra hbad
  have hlt : n + m < k := by omega
  by_cases hnm : n ≤ m
  · exact lps_ordered_descent h k n m hk hn hnm hlt
      x y hx hy hd he
  · have hmn : m ≤ n := by omega
    have hlt' : m + n < k := by omega
    exact lps_ordered_descent h k m n hk hm hmn hlt'
      y x hy hx (fun j i => Ne.symm (hd i j)) he.symm
