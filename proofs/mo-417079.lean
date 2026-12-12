import OMAStatements.S_mo_417079
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_417079 PowerSeries

namespace OMA.X172B

abbrev KK := FractionRing (PowerSeries ℚ)

instance kkCharZero : CharZero KK :=
  (RingHom.charZero_iff ((algebraMap (PowerSeries ℚ) KK).comp C).injective).mp inferInstance

theorem sumUpTo_eq (n : ℕ) (f : ℕ → ℚ) : sumUpTo n f = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ _ (n + 1)]

theorem eq_of_mk {f g : ℕ → ℚ} (h : PowerSeries.mk f = PowerSeries.mk g) : f = g := by
  funext n
  have := congrArg (coeff n) h
  simpa using this

theorem viaK {a b : PowerSeries ℚ} (h : algebraMap (PowerSeries ℚ) KK a = algebraMap _ KK b) :
    a = b := IsFractionRing.injective (PowerSeries ℚ) KK h

theorem iotaC (c : ℚ) : algebraMap (PowerSeries ℚ) KK (C c) = (c : KK) :=
  eq_ratCast ((algebraMap (PowerSeries ℚ) KK).comp C) c

theorem mk_add (f g : ℕ → ℚ) : PowerSeries.mk (serAdd f g) = PowerSeries.mk f + PowerSeries.mk g := by
  ext n; simp [serAdd]

theorem mk_sub (f g : ℕ → ℚ) : PowerSeries.mk (serSub f g) = PowerSeries.mk f - PowerSeries.mk g := by
  ext n; simp [serSub]

theorem mk_neg (f : ℕ → ℚ) : PowerSeries.mk (serNeg f) = - PowerSeries.mk f := by
  ext n; simp [serNeg]

theorem mk_smul (c : ℚ) (f : ℕ → ℚ) : PowerSeries.mk (serSmul c f) = C c * PowerSeries.mk f := by
  ext n; simp [serSmul, coeff_C_mul]

theorem mk_zero : PowerSeries.mk serZero = 0 := by
  ext n; simp [serZero]

theorem mk_one : PowerSeries.mk serOne = 1 := by
  ext n; simp [serOne, coeff_one]

theorem mk_X : PowerSeries.mk serX = X := by
  ext n; simp [serX, coeff_X]

theorem mk_mul (f g : ℕ → ℚ) : PowerSeries.mk (serMul f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [serMul, sumUpTo_eq]

theorem mk_deriv (f : ℕ → ℚ) :
    PowerSeries.mk (serDeriv f) = derivative ℚ (PowerSeries.mk f) := by
  ext n
  rw [coeff_derivative]
  simp [serDeriv]
  ring


theorem q1a (α β : (ℕ → ℚ) × (ℕ → ℚ)) : dorfman α β = secAdd (courant α β) (diffD (pair α β)) := by
  refine Prod.ext ?_ ?_ <;>
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem q1b (α β : (ℕ → ℚ) × (ℕ → ℚ)) : courant α β = secNeg (courant β α) := by
  refine Prod.ext ?_ ?_ <;>
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem q1c (α β : (ℕ → ℚ) × (ℕ → ℚ)) :
    secAdd (dorfman α β) (dorfman β α) = secQSmul 2 (diffD (pair α β)) := by
  refine Prod.ext ?_ ?_ <;>
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem q1d (f : ℕ → ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)) : pair (diffD f) α = serSmul (1 / 2) (anchor α f) := by
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem q2a (α β γ : (ℕ → ℚ) × (ℕ → ℚ)) :
    dorfman α (dorfman β γ) = secAdd (dorfman (dorfman α β) γ) (dorfman β (dorfman α γ)) := by
  refine Prod.ext ?_ ?_ <;>
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem q2b (α β₁ β₂ : (ℕ → ℚ) × (ℕ → ℚ)) :
    anchor α (pair β₁ β₂) = serAdd (pair (dorfman α β₁) β₂) (pair β₁ (dorfman α β₂)) := by
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem qca1 (α₁ α₂ α₃ : (ℕ → ℚ) × (ℕ → ℚ)) :
      secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
             (courant (courant α₃ α₁) α₂) =
        diffD (nijenhuisT α₁ α₂ α₃) := by
  refine Prod.ext ?_ ?_ <;>
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem qca2 (α₁ α₂ : (ℕ → ℚ) × (ℕ → ℚ)) (f : ℕ → ℚ) :
      anchor (courant α₁ α₂) f = serSub (anchor α₁ (anchor α₂ f)) (anchor α₂ (anchor α₁ f)) := by
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem qca3 (α₁ α₂ : (ℕ → ℚ) × (ℕ → ℚ)) (f : ℕ → ℚ) :
      courant α₁ (secASmul f α₂) =
        secSub (secAdd (secASmul f (courant α₁ α₂)) (secASmul (anchor α₁ f) α₂))
               (secASmul (pair α₁ α₂) (diffD f)) := by
  refine Prod.ext ?_ ?_ <;>
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem qca4a (f g : ℕ → ℚ) : pair (diffD f) (diffD g) = serZero := by
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem qca4b (f g : ℕ → ℚ) : anchor (diffD f) g = serZero := by
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem qca4c (f : ℕ → ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)) : dorfman (diffD f) α = (serZero, serZero) := by
  refine Prod.ext ?_ ?_ <;>
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem qca5 (α β₁ β₂ : (ℕ → ℚ) × (ℕ → ℚ)) :
      anchor α (pair β₁ β₂) =
        serAdd (pair (secAdd (courant α β₁) (diffD (pair α β₁))) β₂)
               (pair β₁ (secAdd (courant α β₂) (diffD (pair α β₂)))) := by
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem q5a : nijenhuisT (serOne, serZero) (serX, serZero) (serZero, serX) = serSmul (1 / 4) serX := by
  · apply eq_of_mk
    simp only [dorfman, courant, pair, anchor, diffD, secAdd, secSub, secNeg, secQSmul, secASmul,
      nijenhuisT, mk_add, mk_sub, mk_neg, mk_smul, mk_zero, mk_one, mk_X, mk_mul, mk_deriv,
      Derivation.leibniz, map_add, map_sub, map_neg, map_zero, smul_eq_mul, derivative_C,
      derivative_one, derivative_X]
    apply viaK
    simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC]
    push_cast
    ring

theorem qnd (α : (ℕ → ℚ) × (ℕ → ℚ)) (h : ∀ β : (ℕ → ℚ) × (ℕ → ℚ), pair α β = serZero) : α = (serZero, serZero) := by
  have h1 := congrArg PowerSeries.mk (h (serZero, serOne))
  have h2 := congrArg PowerSeries.mk (h (serOne, serZero))
  simp only [pair, mk_add, mk_smul, mk_mul, mk_zero, mk_one] at h1 h2
  have e1 := congrArg (algebraMap (PowerSeries ℚ) KK) h1
  have e2 := congrArg (algebraMap (PowerSeries ℚ) KK) h2
  simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_one, iotaC] at e1 e2
  push_cast at e1 e2
  refine Prod.ext ?_ ?_
  · apply eq_of_mk
    apply viaK
    simp only [mk_zero, map_zero]
    linear_combination 2 * e1
  · apply eq_of_mk
    apply viaK
    simp only [mk_zero, map_zero]
    linear_combination 2 * e2

theorem q6 (n : ℕ) (dorf symm : (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → ℚ))
    (hA2 : ∀ u v w, dorf u (vecAdd v w) = vecAdd (dorf u v) (dorf u w))
    (hA1 : ∀ u v w, dorf (vecAdd u v) w = vecAdd (dorf u w) (dorf v w))
    (hS2 : ∀ c u v, dorf u (vecSmul c v) = vecSmul c (dorf u v))
    (hS1 : ∀ c u v, dorf (vecSmul c u) v = vecSmul c (dorf u v))
    (hL : ∀ u v w, dorf u (dorf v w) = vecAdd (dorf (dorf u v) w) (dorf v (dorf u w)))
    (hSym : ∀ u v, vecAdd (dorf u v) (dorf v u) = vecSmul 2 (symm u v))
    (hZ : ∀ u v w, dorf (symm u v) w = fun _ => 0) :
      let br : (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) :=
        fun u v => vecSmul (1 / 2) (vecSub (dorf u v) (dorf v u))
      ∀ u v w : Fin n → ℚ,
        vecAdd (vecAdd (br (br u v) w) (br (br v w) u)) (br (br w u) v) =
          vecSmul (1 / 3) (vecAdd (vecAdd (symm (br u v) w) (symm (br v w) u)) (symm (br w u) v)) := by
  intro br u v w
  have a2 : ∀ u v w, dorf u (v + w) = dorf u v + dorf u w := hA2
  have a1 : ∀ u v w, dorf (u + v) w = dorf u w + dorf v w := hA1
  have s2 : ∀ (c : ℚ) u v, dorf u (c • v) = c • dorf u v := hS2
  have s1 : ∀ (c : ℚ) u v, dorf (c • u) v = c • dorf u v := hS1
  have sub2 : ∀ u v w, dorf u (v - w) = dorf u v - dorf u w := by
    intro u v w
    rw [sub_eq_add_neg, a2, ← neg_one_smul ℚ w, s2, neg_one_smul, ← sub_eq_add_neg]
  have sub1 : ∀ u v w, dorf (u - v) w = dorf u w - dorf v w := by
    intro u v w
    rw [sub_eq_add_neg, a1, ← neg_one_smul ℚ v, s1, neg_one_smul, ← sub_eq_add_neg]
  have sy : ∀ u v, symm u v = (1 / 2 : ℚ) • (dorf u v + dorf v u) := by
    intro u v
    have h : dorf u v + dorf v u = (2 : ℚ) • symm u v := hSym u v
    rw [h, smul_smul]
    norm_num
  have anti : ∀ a b c (i : Fin n), dorf (dorf a b) c i + dorf (dorf b a) c i = 0 := by
    intro a b c i
    have h := congrFun (hZ a b c) i
    rw [sy, s1, a1] at h
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h
    linear_combination 2 * h
  have hbr : ∀ a b, br a b = (1 / 2 : ℚ) • (dorf a b - dorf b a) := fun _ _ => rfl
  change br (br u v) w + br (br v w) u + br (br w u) v =
    (1 / 3 : ℚ) • (symm (br u v) w + symm (br v w) u + symm (br w u) v)
  simp only [sy, hbr, s1, s2, a1, a2, sub1, sub2, smul_add, smul_sub]
  funext i
  have H : ∀ a b c, dorf a (dorf b c) i = dorf (dorf a b) c i + dorf b (dorf a c) i :=
    fun a b c => congrFun (hL a b c) i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-1 / 6) * (anti u v w i + anti v w u i + anti w u v i) -
    (1 / 3) * (H w u v + H u v w + H v w u)

theorem q5 : (let α₁ : (ℕ → ℚ) × (ℕ → ℚ) := (serOne, serZero)
     let α₂ : (ℕ → ℚ) × (ℕ → ℚ) := (serX, serZero)
     let α₃ : (ℕ → ℚ) × (ℕ → ℚ) := (serZero, serX)
     nijenhuisT α₁ α₂ α₃ = serSmul (1 / 4) serX ∧
     (secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
             (courant (courant α₃ α₁) α₂)).2 0 = 1 / 4 ∧
     secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
            (courant (courant α₃ α₁) α₂) ≠ (serZero, serZero)) := by
  intro α₁ α₂ α₃
  have e : (secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
             (courant (courant α₃ α₁) α₂)).2 0 = 1 / 4 := by
    rw [qca1]
    show serDeriv (nijenhuisT (serOne, serZero) (serX, serZero) (serZero, serX)) 0 = 1 / 4
    rw [q5a]
    simp [serDeriv, serSmul, serX]
  refine ⟨q5a, e, ?_⟩
  intro h
  rw [h] at e
  simp [serZero] at e

end OMA.X172B

theorem OMA.solution : type_of% @OMA.S_mo_417079.main :=
  ⟨fun α β => ⟨OMA.X172B.q1a α β, OMA.X172B.q1b α β, OMA.X172B.q1c α β⟩, OMA.X172B.q1d,
    OMA.X172B.q2a, OMA.X172B.q2b, OMA.X172B.qca1, OMA.X172B.qca2, OMA.X172B.qca3,
    fun f g α => ⟨OMA.X172B.qca4a f g, OMA.X172B.qca4b f g, OMA.X172B.qca4c f α⟩,
    OMA.X172B.qca5, OMA.X172B.qnd, OMA.X172B.q5, OMA.X172B.q6⟩
