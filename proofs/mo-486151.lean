import OMAStatements.S_mo_486151

namespace OMA.P_mo_486151

open OMA.S_mo_486151

/-! ### Part 1: Universal Riemann-Hurwitz bound and rigidity at equality -/

private theorem planeGenus_ge_three (d : Nat) (hd : 4 ≤ d) : 3 ≤ planeGenus d := by
  unfold planeGenus
  have h1 : 3 ≤ d - 1 := by omega
  have h2 : 2 ≤ d - 2 := by omega
  have hmul : 6 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul h1 h2
  omega

private theorem rh_le_section (gH g k R : Nat) (hk : 1 ≤ k)
    (hrh : 2 * gH + 2 * k = 2 * k * g + R + 2) : g ≤ gH := by
  cases g with
  | zero => exact Nat.zero_le gH
  | succ g' =>
    cases k with
    | zero => omega
    | succ k' =>
      have hprod : 2 * (k' + 1) * (g' + 1) = 2 * (k' * g') + 2 * k' + 2 * g' + 2 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
        omega
      rw [hprod] at hrh
      omega

private theorem rh_rigidity (d gH g k R : Nat) (hd : 4 ≤ d) (hk : 1 ≤ k)
    (hgH : gH ≤ planeGenus d) (hrh : 2 * gH + 2 * k = 2 * k * g + R + 2)
    (heq : g = planeGenus d) : k = 1 ∧ R = 0 ∧ gH = planeGenus d := by
  have hge3 : 3 ≤ g := by
    rw [heq]
    exact planeGenus_ge_three d hd
  cases k with
  | zero => omega
  | succ k' =>
    have hge2 : g = (g - 2) + 2 := by omega
    have hgt : 1 ≤ g - 2 := by omega
    have hprod : 2 * (k' + 1) * g = 2 * (k' * (g - 2)) + 4 * k' + 2 * (g - 2) + 4 := by
      conv => lhs; rw [hge2]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
      omega
    rw [hprod] at hrh
    have hzero : 2 * (k' * (g - 2)) + 2 * k' + R = 0 := by omega
    have hk0 : k' = 0 := by omega
    have hR0 : R = 0 := by omega
    refine ⟨by omega, hR0, ?_⟩
    rw [hk0, hR0] at hrh
    omega

private theorem riemann_hurwitz_part :
    (∀ d gH g k R : Nat,
      1 ≤ d →
      1 ≤ k →
      gH ≤ planeGenus d →
      2 * gH + 2 * k = 2 * k * g + R + 2 →
      g ≤ planeGenus d) ∧
    (∀ d gH g k R : Nat,
      4 ≤ d →
      1 ≤ k →
      gH ≤ planeGenus d →
      2 * gH + 2 * k = 2 * k * g + R + 2 →
      g = planeGenus d →
      k = 1 ∧ R = 0 ∧ gH = planeGenus d) ∧
    (∀ d gH g k R : Nat,
      4 ≤ d →
      1 ≤ k →
      gH ≤ planeGenus d →
      2 * gH + 2 * k = 2 * k * g + R + 2 →
      (gH < planeGenus d ∨ 2 ≤ k) →
      g < planeGenus d) := by
  refine ⟨fun d gH g k R _ hk hgH hrh => ?_,
    fun d gH g k R hd hk hgH hrh heq => rh_rigidity d gH g k R hd hk hgH hrh heq,
    fun d gH g k R hd hk hgH hrh hstrict => ?_⟩
  · exact Nat.le_trans (rh_le_section gH g k R hk hrh) hgH
  · have hle : g ≤ planeGenus d := Nat.le_trans (rh_le_section gH g k R hk hrh) hgH
    by_cases heq : g = planeGenus d
    · have ⟨hk1, _, hgHeq⟩ := rh_rigidity d gH g k R hd hk hgH hrh heq
      rcases hstrict with hlt | hk2
      · omega
      · omega
    · omega

/-! ### Part 3: Explicit non-cone family `S_{2m} → C_m` (`m ≥ 2`) -/

private theorem intPow_one (n : Nat) : intPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [intPow]
    rw [ih]
    rfl

private theorem intPow_zero (n : Nat) (hn : 1 ≤ n) : intPow 0 n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    dsimp only [intPow]
    exact Int.mul_zero _

private theorem non_cone_family :
    (∀ m : Nat, 2 ≤ m → ∀ a b c e : Int,
      (∀ x y z w : Int,
        a * dFx m x y + b * dFy m x y + c * dFz m z + e * dFw m w = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∧
    (∀ m : Nat, ∀ x y z w : Int,
      nonConeSurf m x y z w = 0 → imageCurve m (x * x + y * y) z w = 0) ∧
    (∀ m : Nat, 2 ≤ m →
      2 * ((m - 1) * (m - 1)) + 2 * m = 2 * m * 0 + 2 * m * (m - 1) + 2 ∧
      1 ≤ (m - 1) * (m - 1) ∧
      (m - 1) * (m - 1) < planeGenus (2 * m)) ∧
    ((2 - 1) * (2 - 1) = 1 ∧ planeGenus 4 = 3) := by
  refine ⟨fun m hm a b c e hgrad => ?_, fun _ _ _ _ _ h => h, fun m hm => ?_, ⟨rfl, rfl⟩⟩
  · have hmne : (2 * (m : Int)) ≠ 0 := by omega
    have hzm : intPow 0 (2 * m - 1) = 0 := intPow_zero (2 * m - 1) (by omega)
    have h1m : intPow 1 (m - 1) = 1 := intPow_one (m - 1)
    have h12m : intPow 1 (2 * m - 1) = 1 := intPow_one (2 * m - 1)
    have ha : a = 0 := by
      have h := hgrad 1 0 0 0
      unfold dFx dFy dFz dFw at h
      rw [show (1 : Int) * 1 + 0 * 0 = 1 from rfl, h1m, hzm] at h
      simp only [Int.mul_zero, Int.mul_one, Int.add_zero] at h
      cases Int.mul_eq_zero.mp h with
      | inl h0 => exact h0
      | inr h0 => exact False.elim (hmne h0)
    have hb : b = 0 := by
      have h := hgrad 0 1 0 0
      unfold dFx dFy dFz dFw at h
      rw [show (0 : Int) * 0 + 1 * 1 = 1 from rfl, h1m, hzm] at h
      simp only [Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero] at h
      cases Int.mul_eq_zero.mp h with
      | inl h0 => exact h0
      | inr h0 => exact False.elim (hmne h0)
    have hc : c = 0 := by
      have h := hgrad 0 0 1 0
      unfold dFx dFy dFz dFw at h
      rw [h12m, hzm] at h
      simp only [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.zero_add, Int.add_zero] at h
      cases Int.mul_eq_zero.mp h with
      | inl h0 => exact h0
      | inr h0 => exact False.elim (hmne h0)
    have he : e = 0 := by
      have h := hgrad 0 0 0 1
      unfold dFx dFy dFz dFw at h
      rw [h12m, hzm] at h
      simp only [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.zero_add] at h
      cases Int.mul_eq_zero.mp h with
      | inl h0 => exact h0
      | inr h0 => exact False.elim (hmne h0)
    exact ⟨ha, hb, hc, he⟩
  · cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ k =>
        refine ⟨?_, ?_, ?_⟩
        · change 2 * ((k + 1) * (k + 1)) + 2 * (k + 2) =
            2 * (k + 2) * 0 + 2 * (k + 2) * (k + 1) + 2
          simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.add_mul,
            Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
          omega
        · change 1 ≤ (k + 1) * (k + 1)
          exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k))
            (Nat.succ_le_succ (Nat.zero_le k))
        · unfold planeGenus
          change (k + 1) * (k + 1) < (2 * (k + 2) - 1) * (2 * (k + 2) - 2) / 2
          have hpg : (2 * (k + 2) - 1) * (2 * (k + 2) - 2) = 2 * ((2 * k + 3) * (k + 1)) := by
            have h1 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
            have h2 : 2 * (k + 2) - 2 = 2 * (k + 1) := by omega
            rw [h1, h2]
            rw [← Nat.mul_assoc, Nat.mul_comm (2 * k + 3) 2, Nat.mul_assoc]
          rw [hpg]
          have hdiv : 2 * ((2 * k + 3) * (k + 1)) / 2 = (2 * k + 3) * (k + 1) := by omega
          rw [hdiv]
          have hlt : (k + 1) * (k + 1) < (2 * k + 3) * (k + 1) := by
            have hpos : 0 < k + 1 := Nat.succ_pos k
            exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
          exact hlt

end OMA.P_mo_486151

open OMA.S_mo_486151 OMA.P_mo_486151 in
theorem OMA.solution : type_of% @OMA.S_mo_486151.main :=
  ⟨riemann_hurwitz_part,
   fun _ _ _ _ _ _ => rfl,
   non_cone_family⟩
