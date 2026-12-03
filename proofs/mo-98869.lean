import OMAStatements.S_mo_98869
import Mathlib

theorem OMA.aux_card_ne_zero (G : Type) [Group G] [Fintype G] :
    (Fintype.card G : ℝ) ≠ 0 := by
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)

theorem OMA.aux_count_left {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (x : G) : ∑ y, (if x * y ∈ W then (1 : ℝ) else 0) = W.card := by
  rw [Fintype.sum_equiv (Equiv.mulLeft x) (fun y => if x * y ∈ W then (1 : ℝ) else 0)
    (fun z => if z ∈ W then (1 : ℝ) else 0) (fun y => rfl)]
  simp

theorem OMA.aux_count_right {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (y : G) : ∑ x, (if x * y ∈ W then (1 : ℝ) else 0) = W.card := by
  rw [Fintype.sum_equiv (Equiv.mulRight y) (fun x => if x * y ∈ W then (1 : ℝ) else 0)
    (fun z => if z ∈ W then (1 : ℝ) else 0) (fun x => rfl)]
  simp

theorem OMA.aux_payoff_left {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (μ : G → ℝ) (hμ : ∑ x, μ x = 1) :
    OMA.S_mo_98869.payoff W μ (fun _ => 1 / (Fintype.card G : ℝ)) =
      (W.card : ℝ) / Fintype.card G := by
  unfold OMA.S_mo_98869.payoff
  have h : ∀ x : G, ∑ y, μ x * (1 / (Fintype.card G : ℝ)) *
      (if x * y ∈ W then (1 : ℝ) else 0) = μ x * ((W.card : ℝ) / Fintype.card G) := by
    intro x
    rw [← Finset.mul_sum, OMA.aux_count_left]
    ring
  refine (Finset.sum_congr rfl (fun x _ => h x)).trans ?_
  rw [← Finset.sum_mul, hμ, one_mul]

theorem OMA.aux_payoff_right {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (ν : G → ℝ) (hν : ∑ y, ν y = 1) :
    OMA.S_mo_98869.payoff W (fun _ => 1 / (Fintype.card G : ℝ)) ν =
      (W.card : ℝ) / Fintype.card G := by
  unfold OMA.S_mo_98869.payoff
  rw [Finset.sum_comm]
  have h : ∀ y : G, ∑ x, (1 / (Fintype.card G : ℝ)) * ν y *
      (if x * y ∈ W then (1 : ℝ) else 0) = ν y * ((W.card : ℝ) / Fintype.card G) := by
    intro y
    rw [← Finset.mul_sum, OMA.aux_count_right]
    ring
  refine (Finset.sum_congr rfl (fun y _ => h y)).trans ?_
  rw [← Finset.sum_mul, hν, one_mul]

theorem OMA.aux_unif_sum (G : Type) [Group G] [Fintype G] :
    ∑ _x : G, (1 / (Fintype.card G : ℝ)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
    div_self (OMA.aux_card_ne_zero G)]

theorem OMA.aux_unique {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (m : (G → ℝ) →ₗ[ℝ] ℝ) (h1 : m (fun _ => 1) = 1)
    (hinv : ∀ (g : G) (f : G → ℝ), m (fun x => f (g * x)) = m f) (f : G → ℝ) :
    m f = (∑ x, f x) / Fintype.card G := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := OMA.aux_card_ne_zero G
  have hc : ∀ y : G, m (fun j => if y = j then (1 : ℝ) else 0) =
      m (fun j => if (1 : G) = j then (1 : ℝ) else 0) := by
    intro y
    refine (hinv y (fun j => if y = j then (1 : ℝ) else 0)).symm.trans ?_
    congr 1
    funext x
    by_cases hx : x = 1
    · subst hx
      simp
    · have hx' : ¬ (1 : G) = x := fun h => hx h.symm
      have hx'' : ¬ y = y * x := fun h => hx (by simpa using h.symm)
      simp [hx', hx'']
  have hsum : ∀ f : G → ℝ, m f =
      (∑ y, f y) * m (fun j => if (1 : G) = j then (1 : ℝ) else 0) := by
    intro f
    rw [LinearMap.pi_apply_eq_sum_univ m f, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hc y, smul_eq_mul]
  have h1' := hsum (fun _ => 1)
  rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1'
  have hcv : m (fun j => if (1 : G) = j then (1 : ℝ) else 0) = 1 / (Fintype.card G : ℝ) := by
    rw [eq_div_iff hn, mul_comm]
    exact h1'.symm
  rw [hsum f, hcv, mul_one_div]

theorem OMA.aux_exists (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    ∃ m : (G → ℝ) →ₗ[ℝ] ℝ, (∀ f : G → ℝ, m f = (∑ x, f x) / Fintype.card G) ∧
      m (fun _ => 1) = 1 ∧ (∀ f : G → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧
      ∀ (g : G) (f : G → ℝ), m (fun x => f (g * x)) = m f := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := OMA.aux_card_ne_zero G
  refine ⟨{ toFun := fun f => (∑ x, f x) / (Fintype.card G : ℝ)
            map_add' := ?_
            map_smul' := ?_ }, ?_, ?_, ?_, ?_⟩
  · intro f g
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, add_div]
  · intro c f
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum, mul_div_assoc]
  · intro f
    rfl
  · show (∑ _x : G, (1 : ℝ)) / (Fintype.card G : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hn]
  · intro f hf
    show 0 ≤ (∑ x, f x) / (Fintype.card G : ℝ)
    exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)
  · intro g f
    show (∑ x, f (g * x)) / (Fintype.card G : ℝ) = (∑ x, f x) / (Fintype.card G : ℝ)
    rw [Fintype.sum_equiv (Equiv.mulLeft g) (fun x => f (g * x)) f (fun x => rfl)]

theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  refine ⟨OMA.aux_exists G, fun m h1 hinv f => OMA.aux_unique m h1 hinv f, ?_⟩
  intro W μ ν _ hμ _ hν
  rw [OMA.aux_payoff_left W μ hμ, OMA.aux_payoff_left W _ (OMA.aux_unif_sum G),
    OMA.aux_payoff_right W ν hν]
  exact ⟨le_refl _, le_refl _⟩
