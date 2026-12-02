import OMAStatements.S_mo_98869
import Mathlib

open OMA.S_mo_98869

theorem OMA.left98869 {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (x : G) :
    ∑ y : G, (if x * y ∈ W then (1 : ℝ) else 0) = W.card := by
  rw [Fintype.sum_equiv (Equiv.mulLeft x) (fun y : G => if x * y ∈ W then (1 : ℝ) else 0)
    (fun z : G => if z ∈ W then (1 : ℝ) else 0) (fun y => rfl)]
  simp

theorem OMA.right98869 {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (y : G) :
    ∑ x : G, (if x * y ∈ W then (1 : ℝ) else 0) = W.card := by
  rw [Fintype.sum_equiv (Equiv.mulRight y) (fun x : G => if x * y ∈ W then (1 : ℝ) else 0)
    (fun z : G => if z ∈ W then (1 : ℝ) else 0) (fun x => rfl)]
  simp

theorem OMA.payL98869 {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (μ : G → ℝ) (hμ : ∑ x, μ x = 1) :
    payoff W μ (fun _ => 1 / Fintype.card G) = W.card / Fintype.card G := by
  unfold OMA.S_mo_98869.payoff
  have h : ∀ x : G, ∑ y : G, μ x * (1 / (Fintype.card G : ℝ)) * (if x * y ∈ W then (1 : ℝ) else 0)
      = μ x * ((W.card : ℝ) / Fintype.card G) := by
    intro x
    rw [← Finset.mul_sum, OMA.left98869 W x]
    ring
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_mul, hμ, one_mul]

theorem OMA.payR98869 {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (ν : G → ℝ) (hν : ∑ y, ν y = 1) :
    payoff W (fun _ => 1 / Fintype.card G) ν = W.card / Fintype.card G := by
  unfold OMA.S_mo_98869.payoff
  rw [Finset.sum_comm]
  have h : ∀ y : G, ∑ x : G, 1 / (Fintype.card G : ℝ) * ν y * (if x * y ∈ W then (1 : ℝ) else 0)
      = ν y * ((W.card : ℝ) / Fintype.card G) := by
    intro y
    rw [← Finset.mul_sum, OMA.right98869 W y]
    ring
  rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.sum_mul, hν, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hU : ∑ _x : G, (1 / (Fintype.card G : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hn]
  refine ⟨⟨{ toFun := fun f => (∑ x, f x) / Fintype.card G
             map_add' := fun f g => by
               simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
             map_smul' := fun c f => by
               simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply, mul_div_assoc] },
      fun f => rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show (∑ _x : G, (1 : ℝ)) / Fintype.card G = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hn]
  · intro f hf
    exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)
  · intro g f
    show (∑ x, f (g * x)) / (Fintype.card G : ℝ) = (∑ x, f x) / Fintype.card G
    rw [Fintype.sum_equiv (Equiv.mulLeft g) (fun x => f (g * x)) f (fun x => rfl)]
  · intro m h1 hinv f
    have hsingle : ∀ y : G, m (Pi.single y 1) = m (Pi.single 1 1) := by
      intro y
      have h2 := hinv y (Pi.single y 1)
      have e : (fun x : G => (Pi.single y (1 : ℝ) : G → ℝ) (y * x)) = Pi.single 1 1 := by
        funext x
        by_cases hx : x = 1
        · subst hx
          simp
        · have hyx : y * x ≠ y := fun h => hx (by simpa using h)
          simp [Pi.single_apply, hx, hyx]
      rw [e] at h2
      exact h2.symm
    have hf : f = ∑ y, f y • (Pi.single y (1 : ℝ) : G → ℝ) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    have hone : (fun _ : G => (1 : ℝ)) = ∑ y, (Pi.single y (1 : ℝ) : G → ℝ) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    have ha : (Fintype.card G : ℝ) * m (Pi.single 1 1) = 1 := by
      rw [hone, map_sum, Finset.sum_congr rfl fun y _ => hsingle y, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at h1
      exact h1
    have hm1 : m (Pi.single 1 1) = 1 / Fintype.card G := by
      rw [eq_div_iff hn]
      linarith
    conv_lhs => rw [hf]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, hsingle y, hm1, smul_eq_mul]
    ring
  · intro W μ ν hμ0 hμ hν0 hν
    rw [OMA.payL98869 W μ hμ, OMA.payR98869 W ν hν, OMA.payL98869 W _ hU]
    exact ⟨le_refl _, le_refl _⟩
