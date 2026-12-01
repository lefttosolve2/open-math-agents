import OMAStatements.S_mo_480781
import Mathlib

open OMA.S_mo_480781

theorem s1 (n : ℤ) (x : H ℤ) : (n • x).1 = n * x.1 := rfl
theorem s2 (n : ℤ) (x : H ℤ) : (n • x).2.1 = n * x.2.1 := rfl
theorem s3 (n : ℤ) (x : H ℤ) : (n • x).2.2 = n * x.2.2 := rfl
theorem m1 (x y : H ℤ) : (x * y).1 = x.1 + y.1 := rfl
theorem m2 (x y : H ℤ) : (x * y).2.1 = x.2.1 + y.2.1 := rfl
theorem m3 (x y : H ℤ) : (x * y).2.2 = x.2.2 + y.2.2 + x.1 * y.2.1 - x.2.1 * y.1 := rfl
theorem d1 (x y : H ℤ) : (x - y).1 = x.1 - y.1 := rfl
theorem d2 (x y : H ℤ) : (x - y).2.1 = x.2.1 - y.2.1 := rfl
theorem d3 (x y : H ℤ) : (x - y).2.2 = x.2.2 - y.2.2 := rfl
theorem i1 (x : H ℤ) : (x⁻¹).1 = -x.1 := rfl
theorem i2 (x : H ℤ) : (x⁻¹).2.1 = -x.2.1 := rfl
theorem i3 (x : H ℤ) : (x⁻¹).2.2 = -x.2.2 := rfl
theorem o1 : (1 : H ℤ).1 = 0 := rfl
theorem o2 : (1 : H ℤ).2.1 = 0 := rfl
theorem o3 : (1 : H ℤ).2.2 = 0 := rfl

theorem v1 (a b c : ℤ) : (vec a b c).1 = a := rfl
theorem v2 (a b c : ℤ) : (vec a b c).2.1 = b := rfl
theorem v3 (a b c : ℤ) : (vec a b c).2.2 = c := rfl

theorem Hext {x y : H ℤ} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) : x = y :=
  Prod.ext h1 (Prod.ext h2 h3)

theorem H_npow (n : ℕ) (x : H ℤ) : x ^ n = (n : ℤ) • x := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine Hext ?_ ?_ ?_ <;> simp only [s1, s2, s3, Nat.cast_zero, zero_mul] <;> rfl
  | succ n ih =>
    rw [pow_succ, ih]
    refine Hext ?_ ?_ ?_
    · rw [m1, s1, s1]; push_cast; ring
    · rw [m2, s2, s2]; push_cast; ring
    · rw [m3, s3, s3, s1, s2]; push_cast; ring

theorem H_zpow (n : ℤ) (x : H ℤ) : x ^ n = n • x := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, H_npow]
  · rw [zpow_negSucc, H_npow]
    refine Hext ?_ ?_ ?_
    · rw [i1, s1, s1, Int.negSucc_eq]; push_cast; ring
    · rw [i2, s2, s2, Int.negSucc_eq]; push_cast; ring
    · rw [i3, s3, s3, Int.negSucc_eq]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_480781.main := by
  refine ⟨⟨H_zpow, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [H_zpow, H_zpow, H_zpow]
    refine Hext ?_ ?_ ?_
    · simp only [m1, s1, v1]; ring
    · simp only [m2, s2, v2]; ring
    · simp only [m3, m1, m2, s1, s2, s3, v1, v2, v3]; ring
  · intro x y z
    exact Hext (show (0 : ℤ) = 0 from rfl) (show (0 : ℤ) = 0 from rfl)
      (show 2 * (x.1 * 0 - x.2.1 * 0) = (0 : ℤ) by ring)
  · intro x y
    refine Hext ?_ ?_ ?_
    · show 2 * (((x * y) - x - y).1) = (0 : ℤ)
      rw [d1, d1, m1]; ring
    · show 2 * (((x * y) - x - y).2.1) = (0 : ℤ)
      rw [d2, d2, m2]; ring
    · show 2 * (((x * y) - x - y).2.2) = 2 * (x.1 * y.2.1 - x.2.1 * y.1)
      rw [d3, d3, m3]; ring
  · intro p _ hp w
    letI : LieRing (ZMod (p ^ 3)) := LieRing.ofAssociativeRing
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨v, hv⟩
      have h3 : w.2.2 = ((p : ℤ) • v).2.2 := by rw [hv, natCast_zsmul]
      rw [s3] at h3
      have hdvd : (p : ℤ) ∣ 2 := ⟨v.2.2, h3⟩
      have : p ∣ 2 := by exact_mod_cast hdvd
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · intro A _ _ ψ hψ
      by_contra hlt
      rw [not_le] at hlt
      have h2 : (2 : Cardinal) = Order.succ 1 := by
        rw [show (1 : Cardinal) = ((1 : ℕ) : Cardinal) by norm_num, Cardinal.succ_natCast]
        norm_num
      rw [h2, Order.lt_succ_iff] at hlt
      obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.1 hlt
      apply hψ
      have hbr : vec (0 : ZMod p) 0 2 = ⁅vec (1 : ZMod p) 0 0, vec (0 : ZMod p) 1 0⁆ := by
        show ((0 : ZMod p), (0 : ZMod p), (2 : ZMod p)) = ((0 : ZMod p), (0 : ZMod p), 2 * (1 * 1 - 0 * 0))
        simp
      change ψ (vec 0 0 2) = 0
      rw [hbr, LieHom.map_lie]
      obtain ⟨r, hr⟩ := hv₀ (ψ (vec 1 0 0))
      obtain ⟨s, hs⟩ := hv₀ (ψ (vec 0 1 0))
      rw [← hr, ← hs, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    · let φ : H ℤ →ₗ⁅ℤ⁆ ZMod (p ^ 3) :=
        { toFun := fun x => ((x.1 : ℤ) : ZMod (p ^ 3))
          map_add' := fun x y => by
            show (((x + y).1 : ℤ) : ZMod (p ^ 3)) = _
            rw [show (x + y).1 = x.1 + y.1 from rfl]
            push_cast; rfl
          map_smul' := fun r x => by
            show (((r • x).1 : ℤ) : ZMod (p ^ 3)) = _
            rw [s1]
            simp
          map_lie' := fun {x y} => by
            show (((0 : ℤ)) : ZMod (p ^ 3)) = _
            rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
            simp }
      refine ⟨φ, ?_, by simp, ?_⟩
      · show ((((p : ℕ) • w).1 : ℤ) : ZMod (p ^ 3)) ≠ 0
        rw [← natCast_zsmul, s1]
        show ((((p : ℤ) * p) : ℤ) : ZMod (p ^ 3)) ≠ 0
        intro h0
        have : ((p ^ 2 : ℕ) : ZMod (p ^ 3)) = 0 := by
          have : (((p : ℤ) * p : ℤ) : ZMod (p ^ 3)) = ((p ^ 2 : ℕ) : ZMod (p ^ 3)) := by
            push_cast; ring
          rw [← this, h0]
        rw [ZMod.natCast_eq_zero_iff] at this
        have hp1 : 1 < p := by omega
        have := Nat.le_of_dvd (by positivity) this
        have : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp1 (by norm_num)
        omega
      · rw [Nat.card_zmod]
        exact Nat.pow_lt_pow_right (by omega) (by norm_num)
