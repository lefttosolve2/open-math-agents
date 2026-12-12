import OMAStatements.S_mo_221091
import Mathlib

/-!
The relations hold in the presented group by construction, and the power law follows by
induction with `conj_pow`.  If one generator is killed, the relation `b = b ^ 2` kills the next
one, hence all of them.  In a commutative group the relation reads `b = b ^ 2` directly.
For a finite group (Higman): if `n j` is the order of the image of `a_j`, then
`n (j+1) ∣ 2 ^ n j - 1`.  By strong induction no prime `q` divides any `n j`: such a `q` is odd,
divides `2 ^ (q-1) - 1` (Fermat) and `2 ^ n j - 1`, hence `2 ^ gcd (n j) (q-1) - 1 = 1`, the gcd
being `1` since its prime factors are smaller than `q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_221091.main := by
  have h1 : ∀ i : Fin 4,
      OMA.S_mo_221091.higmanGen i * OMA.S_mo_221091.higmanGen (i + 1) *
        (OMA.S_mo_221091.higmanGen i)⁻¹ = OMA.S_mo_221091.higmanGen (i + 1) ^ 2 := by
    intro i
    have hr : PresentedGroup.mk (Set.range OMA.S_mo_221091.higmanRel)
        (OMA.S_mo_221091.higmanRel i) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_range_self i)
    unfold OMA.S_mo_221091.higmanRel at hr
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at hr
    exact mul_inv_eq_one.mp hr
  have key : ∀ {G : Type} [Group G] (a b : G), a * b * a⁻¹ = b ^ 2 →
      ∀ k : ℕ, a ^ k * b * (a ^ k)⁻¹ = b ^ (2 ^ k) := by
    intro G _ a b hab k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 1) * b * (a ^ (k + 1))⁻¹
          = a * (a ^ k * b * (a ^ k)⁻¹) * a⁻¹ := by
            rw [pow_succ', mul_inv_rev]
            simp only [mul_assoc]
        _ = a * b ^ (2 ^ k) * a⁻¹ := by rw [ih]
        _ = (a * b * a⁻¹) ^ (2 ^ k) := conj_pow.symm
        _ = (b ^ 2) ^ (2 ^ k) := by rw [hab]
        _ = b ^ (2 ^ (k + 1)) := by rw [← pow_mul, ← pow_succ']
  have cover : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by
    decide
  have shift : ∀ j : Fin 4, j = (j + 3) + 1 := by decide
  have hrel : ∀ {K : Type} [Group K] (φ : OMA.S_mo_221091.HigmanGroup →* K) (j : Fin 4),
      φ (OMA.S_mo_221091.higmanGen j) * φ (OMA.S_mo_221091.higmanGen (j + 1)) *
        (φ (OMA.S_mo_221091.higmanGen j))⁻¹ = φ (OMA.S_mo_221091.higmanGen (j + 1)) ^ 2 := by
    intro K _ φ j
    have h := congrArg φ (h1 j)
    simpa only [map_mul, map_inv, map_pow] using h
  have collapse : ∀ {K : Type} [Group K] (φ : OMA.S_mo_221091.HigmanGroup →* K),
      (∃ i : Fin 4, φ (OMA.S_mo_221091.higmanGen i) = 1) →
      ∀ g : OMA.S_mo_221091.HigmanGroup, φ g = 1 := by
    intro K _ φ hex g
    obtain ⟨i, hi⟩ := hex
    have step : ∀ j : Fin 4, φ (OMA.S_mo_221091.higmanGen j) = 1 →
        φ (OMA.S_mo_221091.higmanGen (j + 1)) = 1 := by
      intro j hj
      have h := hrel φ j
      rw [hj, one_mul, inv_one, mul_one, pow_two] at h
      have h' : φ (OMA.S_mo_221091.higmanGen (j + 1)) * 1 =
          φ (OMA.S_mo_221091.higmanGen (j + 1)) * φ (OMA.S_mo_221091.higmanGen (j + 1)) := by
        rw [mul_one]
        exact h
      exact (mul_left_cancel h').symm
    have e1 := step i hi
    have e2 := step (i + 1) e1
    have e3 := step (i + 1 + 1) e2
    have hall : ∀ j : Fin 4, φ (OMA.S_mo_221091.higmanGen j) = 1 := by
      intro j
      rcases cover i j with h | h | h | h
      · rw [h]
        exact hi
      · rw [h]
        exact e1
      · rw [h]
        exact e2
      · rw [h]
        exact e3
    have hφ : φ = 1 := PresentedGroup.ext (fun x => by
      rw [MonoidHom.one_apply]
      exact hall x)
    rw [hφ, MonoidHom.one_apply]
  refine ⟨h1, fun i k => key _ _ (h1 i) k, fun K _ φ hex g => collapse φ hex g, ?_, ?_⟩
  · intro A _ φ g
    refine collapse φ ⟨0 + 1, ?_⟩ g
    have h := hrel φ 0
    rw [mul_inv_cancel_comm, pow_two] at h
    have h' : φ (OMA.S_mo_221091.higmanGen (0 + 1)) * 1 =
        φ (OMA.S_mo_221091.higmanGen (0 + 1)) * φ (OMA.S_mo_221091.higmanGen (0 + 1)) := by
      rw [mul_one]
      exact h
    exact (mul_left_cancel h').symm
  · intro H _ _ φ g
    have hpos : ∀ j : Fin 4, 0 < orderOf (φ (OMA.S_mo_221091.higmanGen j)) :=
      fun j => orderOf_pos _
    have hdiv : ∀ j : Fin 4, orderOf (φ (OMA.S_mo_221091.higmanGen (j + 1))) ∣
        2 ^ orderOf (φ (OMA.S_mo_221091.higmanGen j)) - 1 := by
      intro j
      have h := key _ _ (hrel φ j) (orderOf (φ (OMA.S_mo_221091.higmanGen j)))
      rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at h
      apply orderOf_dvd_of_pow_eq_one
      have hpw : 2 ^ orderOf (φ (OMA.S_mo_221091.higmanGen j)) =
          (2 ^ orderOf (φ (OMA.S_mo_221091.higmanGen j)) - 1) + 1 := by
        have : 0 < 2 ^ orderOf (φ (OMA.S_mo_221091.higmanGen j)) := by positivity
        omega
      rw [hpw, pow_succ] at h
      exact mul_right_cancel (b := φ (OMA.S_mo_221091.higmanGen (j + 1))) (by
        rw [one_mul]
        exact h.symm)
    have claim : ∀ q : ℕ, ∀ j : Fin 4, q.Prime →
        ¬ q ∣ orderOf (φ (OMA.S_mo_221091.higmanGen j)) := by
      intro q
      induction q using Nat.strong_induction_on with
      | _ q ih =>
        intro j' hq hdq
        rw [shift j'] at hdq
        have h2 : q ∣ 2 ^ orderOf (φ (OMA.S_mo_221091.higmanGen (j' + 3))) - 1 :=
          dvd_trans hdq (hdiv (j' + 3))
        have hm := hpos (j' + 3)
        have hq2 : q ≠ 2 := by
          intro h
          rw [h] at h2
          have h3 : 2 ∣ 2 ^ orderOf (φ (OMA.S_mo_221091.higmanGen (j' + 3))) :=
            dvd_pow_self 2 hm.ne'
          have h4 : 0 < 2 ^ orderOf (φ (OMA.S_mo_221091.higmanGen (j' + 3))) := by positivity
          omega
        have hcop2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
        have hfer : q ∣ 2 ^ (q - 1) - 1 := by
          have h5 := Nat.ModEq.pow_totient hcop2
          rw [Nat.totient_prime hq] at h5
          exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h5.symm
        have hg1 : Nat.gcd (orderOf (φ (OMA.S_mo_221091.higmanGen (j' + 3)))) (q - 1) = 1 := by
          by_contra hc
          obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hc
          have hr1 : r ∣ orderOf (φ (OMA.S_mo_221091.higmanGen (j' + 3))) :=
            dvd_trans hrd (Nat.gcd_dvd_left _ _)
          have hr2 : r ∣ q - 1 := dvd_trans hrd (Nat.gcd_dvd_right _ _)
          have h8 := hq.two_le
          have hr3 : r ≤ q - 1 := Nat.le_of_dvd (by omega) hr2
          exact ih r (by omega) (j' + 3) hr hr1
        have h6 : q ∣ Nat.gcd (2 ^ orderOf (φ (OMA.S_mo_221091.higmanGen (j' + 3))) - 1)
            (2 ^ (q - 1) - 1) := Nat.dvd_gcd h2 hfer
        rw [Nat.pow_sub_one_gcd_pow_sub_one, hg1] at h6
        have h7 := Nat.le_of_dvd (by norm_num) h6
        have h8 := hq.two_le
        omega
    have h0 : φ (OMA.S_mo_221091.higmanGen 0) = 1 := by
      rw [← orderOf_eq_one_iff]
      by_contra hne
      exact claim _ 0 (Nat.minFac_prime hne) (Nat.minFac_dvd _)
    exact collapse φ ⟨0, h0⟩ g
