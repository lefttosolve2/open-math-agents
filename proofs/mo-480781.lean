import OMAStatements.S_mo_480781
import Mathlib
open OMA.S_mo_480781
private lemma smC (k : ℤ) (x : H ℤ) : k • x = (k*x.1,k*x.2.1,k*x.2.2) := by
  change (k • x.1, k • x.2.1, k • x.2.2) = _
  simp
private lemma mulC (x y : H ℤ) : x*y = bch x y := rfl
private lemma invC (x : H ℤ) : x⁻¹ = (-x.1,-x.2.1,-x.2.2) := rfl
private lemma powC (x : H ℤ) (n : ℤ) : x ^ n = n • x := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, zero_smul]; rfl
  | succ i ih =>
    rw [zpow_add, zpow_one, ih, mulC, smC, smC]
    apply Prod.ext
    · dsimp [bch]; ring
    · apply Prod.ext <;> dsimp [bch] <;> ring
  | pred i ih =>
    rw [zpow_sub, zpow_one, ih, mulC, invC, smC, smC]
    apply Prod.ext
    · dsimp [bch]; ring
    · apply Prod.ext <;> dsimp [bch] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_480781.main := by
  constructor
  · refine ⟨fun n x => powC x n, ?_, ?_, ?_⟩
    · rintro ⟨a,b,c⟩
      rw [powC, powC, powC, mulC, mulC, smC, smC, smC]
      apply Prod.ext
      · dsimp [vec,bch]; ring
      · apply Prod.ext <;> dsimp [vec,bch] <;> ring
    · intro x y z
      change ((0:ℤ),0,2*(x.1*0-x.2.1*0)) = (0,0,0)
      simp
    · rintro ⟨a,b,c⟩ ⟨d,e,f⟩
      change ((2:ℤ)*((a+d)-a-d),2*((b+e)-b-e),2*((c+f+a*e-b*d)-c-f)) = (0,0,2*(a*e-b*d))
      simp <;> ring
  · intro p hp hgt
    letI : LieRing (ZMod (p^3)) := LieRing.ofAssociativeRing
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨v,h⟩
      have hh := congrArg (fun q : H ℤ => q.2.2) h
      change (2:ℤ) = p • v.2.2 at hh
      rw [nsmul_eq_mul] at hh
      have hd : (p:ℤ) ∣ 2 := ⟨v.2.2, hh⟩
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd
      omega
    · intro A _ _ ψ hψ
      have hb : ψ (0,0,2) = ψ (bracket (1,0,0) (0,1,0)) := by simp [bracket]
      have hc : ψ (bracket (1,0,0) (0,1,0)) = ⁅ψ (1,0,0), ψ (0,1,0)⁆ := ψ.map_lie _ _
      rw [hb, hc] at hψ
      have hind : LinearIndependent (ZMod p) ![ψ (1,0,0), ψ (0,1,0)] := by
        apply linearIndependent_fin2.mpr
        change ψ (0,1,0) ≠ 0 ∧ ∀ a : ZMod p, a • ψ (0,1,0) ≠ ψ (1,0,0)
        constructor
        · intro h; simp [h] at hψ
        · intro a h
          rw [← h, smul_lie, lie_self, smul_zero] at hψ
          exact hψ rfl
      simpa using hind.cardinal_le_rank
    · let φ : H ℤ →ₗ⁅ℤ⁆ ZMod (p^3) :=
        { toFun := fun x => x.1
          map_add' := by intro x y; change ((x.1+y.1:ℤ) : ZMod (p^3)) = _; simp
          map_smul' := by intro r x; change ((r • x.1 : ℤ) : ZMod (p^3)) = r • (x.1 : ZMod (p^3)); simp [zsmul_eq_mul]
          map_lie' := by intro x y; change ((0:ℤ) : ZMod (p^3)) = _; rw [Ring.lie_def, mul_comm, sub_self, Int.cast_zero] }
      refine ⟨φ, ?_, Nat.card_zmod _, ?_⟩
      · change (((p • (p:ℤ)):ℤ) : ZMod (p^3)) ≠ 0
        rw [nsmul_eq_mul, ← Nat.cast_mul, Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by positivity) h
        nlinarith [Nat.pow_lt_pow_right (by omega : 1 < p) (by decide : 2 < 3)]
      · rw [Nat.card_zmod]
        exact Nat.pow_lt_pow_right (by omega) (by decide)
