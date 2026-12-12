import OMAStatements.S_mo_417079
import Mathlib
open OMA.S_mo_417079 Finset

theorem OMA.S_mo_417079.sumUpTo_eq (f : ℕ → ℚ) : ∀ n, sumUpTo n f = ∑ k ∈ range (n + 1), f k
  | 0 => by simp [sumUpTo]
  | n + 1 => by rw [sumUpTo, sum_range_succ (n := n + 1), OMA.S_mo_417079.sumUpTo_eq f n]

theorem OMA.S_mo_417079.mk_inj : Function.Injective (PowerSeries.mk : (ℕ → ℚ) → PowerSeries ℚ) :=
  fun a b h => funext (fun n => by have := congrArg (PowerSeries.coeff n) h; simpa using this)

theorem OMA.S_mo_417079.mk_mul (f g : ℕ → ℚ) :
    PowerSeries.mk (serMul f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk f) * PowerSeries.coeff j (PowerSeries.mk g))]
  simp [serMul, OMA.S_mo_417079.sumUpTo_eq]

theorem OMA.S_mo_417079.mk_D (f : ℕ → ℚ) :
    PowerSeries.mk (serDeriv f) = PowerSeries.derivative ℚ (PowerSeries.mk f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp only [serDeriv]; ring

theorem OMA.S_mo_417079.mk_add (f g : ℕ → ℚ) :
    PowerSeries.mk (serAdd f g) = PowerSeries.mk f + PowerSeries.mk g := by
  ext n; simp [serAdd]

theorem OMA.S_mo_417079.D_mul (f g : ℕ → ℚ) :
    serDeriv (serMul f g) = serAdd (serMul f (serDeriv g)) (serMul g (serDeriv f)) := by
  apply OMA.S_mo_417079.mk_inj
  rw [OMA.S_mo_417079.mk_D, OMA.S_mo_417079.mk_mul, Derivation.leibniz, OMA.S_mo_417079.mk_add,
    OMA.S_mo_417079.mk_mul, OMA.S_mo_417079.mk_mul, OMA.S_mo_417079.mk_D, OMA.S_mo_417079.mk_D,
    smul_eq_mul, smul_eq_mul]

theorem OMA.S_mo_417079.D_add (f g : ℕ → ℚ) :
    serDeriv (serAdd f g) = serAdd (serDeriv f) (serDeriv g) := by
  funext n; simp only [serDeriv, serAdd]; ring
theorem OMA.S_mo_417079.D_sub (f g : ℕ → ℚ) :
    serDeriv (serSub f g) = serSub (serDeriv f) (serDeriv g) := by
  funext n; simp only [serDeriv, serSub]; ring
theorem OMA.S_mo_417079.D_neg (f : ℕ → ℚ) : serDeriv (serNeg f) = serNeg (serDeriv f) := by
  funext n; simp only [serDeriv, serNeg]; ring
theorem OMA.S_mo_417079.D_smul (c : ℚ) (f : ℕ → ℚ) :
    serDeriv (serSmul c f) = serSmul c (serDeriv f) := by
  funext n; simp only [serDeriv, serSmul]; ring
theorem OMA.S_mo_417079.D_zero : serDeriv serZero = serZero := by
  funext n; simp [serDeriv, serZero]
theorem OMA.S_mo_417079.D_one : serDeriv serOne = serZero := by
  funext n; simp [serDeriv, serOne, serZero]
theorem OMA.S_mo_417079.D_X : serDeriv serX = serOne := by
  funext n; simp only [serDeriv, serX, serOne]
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · rw [if_neg (by omega), if_neg (by omega), mul_zero]

theorem OMA.S_mo_417079.Ψ_inj (f g : ℕ → ℚ) (h : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk f) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk g)) : f = g :=
  OMA.S_mo_417079.mk_inj (HahnSeries.ofPowerSeries_injective h)

theorem OMA.S_mo_417079.Ψ_add (f g : ℕ → ℚ) : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk (serAdd f g)) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk f) + HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk g) := by
  rw [OMA.S_mo_417079.mk_add, map_add]
theorem OMA.S_mo_417079.Ψ_sub (f g : ℕ → ℚ) : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk (serSub f g)) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk f) - HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk g) := by
  rw [← map_sub]; congr 1
theorem OMA.S_mo_417079.Ψ_neg (f : ℕ → ℚ) : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk (serNeg f)) = -HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk f) := by
  rw [← map_neg]; congr 1
theorem OMA.S_mo_417079.Ψ_mul (f g : ℕ → ℚ) : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk (serMul f g)) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk f) * HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk g) := by
  rw [OMA.S_mo_417079.mk_mul, map_mul]
theorem OMA.S_mo_417079.Ψ_smul (c : ℚ) (f : ℕ → ℚ) :
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk (serSmul c f)) = HahnSeries.C c * HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk f) := by
  have : PowerSeries.mk (serSmul c f) = PowerSeries.C c * PowerSeries.mk f := by
    ext n; simp [serSmul, PowerSeries.coeff_C_mul]
  rw [this, map_mul, HahnSeries.ofPowerSeries_C]
theorem OMA.S_mo_417079.Ψ_zero : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk serZero) = 0 := by
  rw [← map_zero (HahnSeries.ofPowerSeries ℤ ℚ)]; congr 1
theorem OMA.S_mo_417079.Ψ_one : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk serOne) = 1 := by
  rw [← map_one (HahnSeries.ofPowerSeries ℤ ℚ)]; congr 1; ext n
  simp [serOne, PowerSeries.coeff_one]

theorem OMA.S_mo_417079.nij (A B C : (ℕ → ℚ) × (ℕ → ℚ)) :
    secAdd (secAdd (courant (courant A B) C) (courant (courant B C) A)) (courant (courant C A) B) =
      diffD (nijenhuisT A B C) := by
  have : CharZero (HahnSeries ℤ ℚ) := charZero_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective
  refine Prod.ext ?_ ?_ <;> apply OMA.S_mo_417079.Ψ_inj <;>
    (repeat (first | dsimp only | simp only [dorfman] | simp only [courant] | simp only [pair] | simp only [anchor] | simp only [diffD] | simp only [secAdd] | simp only [secNeg] | simp only [secSub] | simp only [secQSmul] | simp only [secASmul] | simp only [nijenhuisT] | simp only [OMA.S_mo_417079.D_mul] | simp only [OMA.S_mo_417079.D_add] | simp only [OMA.S_mo_417079.D_sub] | simp only [OMA.S_mo_417079.D_neg] | simp only [OMA.S_mo_417079.D_smul] | simp only [OMA.S_mo_417079.D_zero] | simp only [OMA.S_mo_417079.D_one] | simp only [OMA.S_mo_417079.D_X] | simp only [OMA.S_mo_417079.Ψ_add] | simp only [OMA.S_mo_417079.Ψ_sub] | simp only [OMA.S_mo_417079.Ψ_neg] | simp only [OMA.S_mo_417079.Ψ_smul] | simp only [OMA.S_mo_417079.Ψ_mul] | simp only [OMA.S_mo_417079.Ψ_zero] | simp only [OMA.S_mo_417079.Ψ_one] | simp only [map_div₀] | simp only [map_one] | simp only [map_ofNat])) <;> ring

theorem OMA.S_mo_417079.nijval :
    nijenhuisT (serOne, serZero) (serX, serZero) (serZero, serX) = serSmul (1 / 4) serX := by
  have : CharZero (HahnSeries ℤ ℚ) := charZero_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective
  apply OMA.S_mo_417079.Ψ_inj
  (repeat (first | dsimp only | simp only [dorfman] | simp only [courant] | simp only [pair] | simp only [anchor] | simp only [diffD] | simp only [secAdd] | simp only [secNeg] | simp only [secSub] | simp only [secQSmul] | simp only [secASmul] | simp only [nijenhuisT] | simp only [OMA.S_mo_417079.D_mul] | simp only [OMA.S_mo_417079.D_add] | simp only [OMA.S_mo_417079.D_sub] | simp only [OMA.S_mo_417079.D_neg] | simp only [OMA.S_mo_417079.D_smul] | simp only [OMA.S_mo_417079.D_zero] | simp only [OMA.S_mo_417079.D_one] | simp only [OMA.S_mo_417079.D_X] | simp only [OMA.S_mo_417079.Ψ_add] | simp only [OMA.S_mo_417079.Ψ_sub] | simp only [OMA.S_mo_417079.Ψ_neg] | simp only [OMA.S_mo_417079.Ψ_smul] | simp only [OMA.S_mo_417079.Ψ_mul] | simp only [OMA.S_mo_417079.Ψ_zero] | simp only [OMA.S_mo_417079.Ψ_one] | simp only [map_div₀] | simp only [map_one] | simp only [map_ofNat]))
  ring

set_option maxHeartbeats 4000000 in
/-- Embed sequences into the field of Hahn series via PowerSeries.mk: Cauchy product becomes
multiplication and serDeriv the formal derivative (Leibniz), so every Courant/Dorfman identity is a
field identity checked by ring; part (6) follows from Leibniz and the symmetric-part axioms by a
linear computation (Σ(a∘b)∘c = 4/3 Σ S([a,b],c)). -/
theorem OMA.solution : type_of% @OMA.S_mo_417079.main := by
  have : CharZero (HahnSeries ℤ ℚ) := charZero_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective
  refine ⟨fun α β => ⟨?_, ?_, ?_⟩, fun f α => ?_, fun α β γ => ?_, fun α β₁ β₂ => ?_,
    OMA.S_mo_417079.nij, fun α₁ α₂ f => ?_, fun α₁ α₂ f => ?_, fun f g α => ⟨?_, ?_, ?_⟩,
    fun α β₁ β₂ => ?_, fun α hα => ?_, ?_, ?_⟩
  all_goals first
    | (refine Prod.ext ?_ ?_ <;> apply OMA.S_mo_417079.Ψ_inj <;> (repeat (first | dsimp only | simp only [dorfman] | simp only [courant] | simp only [pair] | simp only [anchor] | simp only [diffD] | simp only [secAdd] | simp only [secNeg] | simp only [secSub] | simp only [secQSmul] | simp only [secASmul] | simp only [nijenhuisT] | simp only [OMA.S_mo_417079.D_mul] | simp only [OMA.S_mo_417079.D_add] | simp only [OMA.S_mo_417079.D_sub] | simp only [OMA.S_mo_417079.D_neg] | simp only [OMA.S_mo_417079.D_smul] | simp only [OMA.S_mo_417079.D_zero] | simp only [OMA.S_mo_417079.D_one] | simp only [OMA.S_mo_417079.D_X] | simp only [OMA.S_mo_417079.Ψ_add] | simp only [OMA.S_mo_417079.Ψ_sub] | simp only [OMA.S_mo_417079.Ψ_neg] | simp only [OMA.S_mo_417079.Ψ_smul] | simp only [OMA.S_mo_417079.Ψ_mul] | simp only [OMA.S_mo_417079.Ψ_zero] | simp only [OMA.S_mo_417079.Ψ_one] | simp only [map_div₀] | simp only [map_one] | simp only [map_ofNat])) <;> ring1)
    | (apply OMA.S_mo_417079.Ψ_inj; (repeat (first | dsimp only | simp only [dorfman] | simp only [courant] | simp only [pair] | simp only [anchor] | simp only [diffD] | simp only [secAdd] | simp only [secNeg] | simp only [secSub] | simp only [secQSmul] | simp only [secASmul] | simp only [nijenhuisT] | simp only [OMA.S_mo_417079.D_mul] | simp only [OMA.S_mo_417079.D_add] | simp only [OMA.S_mo_417079.D_sub] | simp only [OMA.S_mo_417079.D_neg] | simp only [OMA.S_mo_417079.D_smul] | simp only [OMA.S_mo_417079.D_zero] | simp only [OMA.S_mo_417079.D_one] | simp only [OMA.S_mo_417079.D_X] | simp only [OMA.S_mo_417079.Ψ_add] | simp only [OMA.S_mo_417079.Ψ_sub] | simp only [OMA.S_mo_417079.Ψ_neg] | simp only [OMA.S_mo_417079.Ψ_smul] | simp only [OMA.S_mo_417079.Ψ_mul] | simp only [OMA.S_mo_417079.Ψ_zero] | simp only [OMA.S_mo_417079.Ψ_one] | simp only [map_div₀] | simp only [map_one] | simp only [map_ofNat])); ring1)
    | skip
  -- nondegeneracy
  · have e1 := congrArg (fun f => HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk f)) (hα (serZero, serOne))
    have e2 := congrArg (fun f => HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk f)) (hα (serOne, serZero))
    (repeat (first | dsimp only at e1 e2 | simp only [dorfman] at e1 e2 | simp only [courant] at e1 e2 | simp only [pair] at e1 e2 | simp only [anchor] at e1 e2 | simp only [diffD] at e1 e2 | simp only [secAdd] at e1 e2 | simp only [secNeg] at e1 e2 | simp only [secSub] at e1 e2 | simp only [secQSmul] at e1 e2 | simp only [secASmul] at e1 e2 | simp only [nijenhuisT] at e1 e2 | simp only [OMA.S_mo_417079.D_mul] at e1 e2 | simp only [OMA.S_mo_417079.D_add] at e1 e2 | simp only [OMA.S_mo_417079.D_sub] at e1 e2 | simp only [OMA.S_mo_417079.D_neg] at e1 e2 | simp only [OMA.S_mo_417079.D_smul] at e1 e2 | simp only [OMA.S_mo_417079.D_zero] at e1 e2 | simp only [OMA.S_mo_417079.D_one] at e1 e2 | simp only [OMA.S_mo_417079.D_X] at e1 e2 | simp only [OMA.S_mo_417079.Ψ_add] at e1 e2 | simp only [OMA.S_mo_417079.Ψ_sub] at e1 e2 | simp only [OMA.S_mo_417079.Ψ_neg] at e1 e2 | simp only [OMA.S_mo_417079.Ψ_smul] at e1 e2 | simp only [OMA.S_mo_417079.Ψ_mul] at e1 e2 | simp only [OMA.S_mo_417079.Ψ_zero] at e1 e2 | simp only [OMA.S_mo_417079.Ψ_one] at e1 e2 | simp only [map_div₀] at e1 e2 | simp only [map_one] at e1 e2 | simp only [map_ofNat] at e1 e2))
    refine Prod.ext (OMA.S_mo_417079.Ψ_inj _ _ ?_) (OMA.S_mo_417079.Ψ_inj _ _ ?_)
    · simp only [OMA.S_mo_417079.Ψ_zero]; linear_combination 2 * e1
    · simp only [OMA.S_mo_417079.Ψ_zero]; linear_combination 2 * e2
  -- explicit example
  · dsimp only
    have h2 : (secAdd (secAdd (courant (courant (serOne, serZero) (serX, serZero)) (serZero, serX))
        (courant (courant (serX, serZero) (serZero, serX)) (serOne, serZero)))
        (courant (courant (serZero, serX) (serOne, serZero)) (serX, serZero))).2 0 = 1 / 4 := by
      rw [OMA.S_mo_417079.nij, OMA.S_mo_417079.nijval]
      simp [diffD, serDeriv, serSmul, serX]
    refine ⟨OMA.S_mo_417079.nijval, h2, fun h => ?_⟩
    rw [h] at h2
    simp [serZero] at h2
  -- abstract Jacobiator
  · intro n dorf symm h1 h2 h3 h4 hL hS hZ br u v w
    have sub_eq : ∀ x y : Fin n → ℚ, vecSub x y = vecAdd x (vecSmul (-1) y) := fun x y => by
      funext i; simp only [vecSub, vecAdd, vecSmul]; ring
    have dl : ∀ c x y z, dorf (vecSmul c (vecSub x y)) z = vecSmul c (vecSub (dorf x z) (dorf y z)) := by
      intro c x y z; rw [h4, sub_eq, h2, h4, sub_eq]
    have dr : ∀ c x y z, dorf z (vecSmul c (vecSub x y)) = vecSmul c (vecSub (dorf z x) (dorf z y)) := by
      intro c x y z; rw [h3, sub_eq, h1, h3, sub_eq]
    have hs : ∀ x y, symm x y = vecSmul (1 / 2) (vecAdd (dorf x y) (dorf y x)) := by
      intro x y; rw [hS]; funext i; simp only [vecSmul]; ring
    have hZ' : ∀ x y z i, dorf (dorf x y) z i + dorf (dorf y x) z i = 0 := by
      intro x y z i
      have := congrFun (hZ x y z) i
      rw [hs x y, h4, h2] at this
      simp only [vecSmul, vecAdd] at this
      linarith
    have hL' : ∀ x y z i, dorf x (dorf y z) i = dorf (dorf x y) z i + dorf y (dorf x z) i :=
      fun x y z i => by have := congrFun (hL x y z) i; simp only [vecAdd] at this; exact this
    simp only [br, hs, dl, dr]
    funext i
    simp only [vecAdd, vecSmul, vecSub]
    linarith [hL' u v w i, hL' u w v i, hL' v u w i, hL' v w u i, hL' w u v i, hL' w v u i, hZ' u v w i, hZ' u w v i, hZ' v u w i, hZ' v w u i, hZ' w u v i, hZ' w v u i]
