import OMAStatements.S_mo_496509

open scoped BigOperators
open OMA.S_mo_496509

private def sign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

private theorem sign_add (x y : ZMod 2) : sign (x + y) = sign x * sign y := by
  revert x y
  decide

private theorem sum_sign {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (f : V →ₗ[ZMod 2] ZMod 2) :
    (∑ x : V, sign (f x)) = if f = 0 then (Fintype.card V : ℤ) else 0 := by
  classical
  by_cases hf : f = 0
  · subst f
    simp [sign]
  · rw [if_neg hf]
    have ht : ∃ v : V, f v ≠ 0 := by
      by_contra! h
      apply hf
      ext v
      exact h v
    obtain ⟨v, hv⟩ := ht
    have hshift : ∑ x : V, sign (f (x + v)) = ∑ x : V, sign (f x) :=
      Equiv.sum_comp (Equiv.addRight v) (fun x => sign (f x))
    simp only [map_add, sign_add, show sign (f v) = -1 by simp [sign, hv],
      ← Finset.sum_mul] at hshift
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_496509.main := by
  classical
  intro V _ _ _ m l₀ l₁ b₀ b₁
  let S (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) :=
    ∑ i, sign (l i x + b i)
  have hweight (l) (b) (x : V) : S l b x = (m : ℤ) - 2 * weight l b x := by
    dsimp only [S, weight]
    calc
      _ = ∑ i : Fin m, (1 - 2 * (if l i x + b i = 0 then 0 else (1 : ℤ))) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : l i x + b i = 0 <;> simp [sign, h]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  have hcoeff (l) (b) (f : V →ₗ[ZMod 2] ZMod 2) :
      ∑ x, S l b x * sign (f x) = Fintype.card V * signedMultiplicity l b f := by
    simp only [S, Finset.sum_mul]
    rw [Finset.sum_comm]
    have regroup (i : Fin m) :
        (∑ x : V, sign (l i x + b i) * sign (f x)) =
          sign (b i) * (∑ x : V, sign ((l i + f) x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [sign_add, LinearMap.add_apply, sign_add]
      ring
    simp_rw [regroup, sum_sign]
    rw [signedMultiplicity, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : l i = f
    · have h0 : l i + f = 0 := by
        ext x
        rw [LinearMap.add_apply, hi]
        exact (by decide : ∀ a : ZMod 2, a + a = 0) (f x)
      rw [if_pos h0, if_pos hi]
      simp [sign, mul_comm]
    · have h0 : l i + f ≠ 0 := by
        intro he
        apply hi
        ext x
        have he' : l i x + f x = 0 := DFunLike.congr_fun he x
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ he'
      rw [if_neg h0, if_neg hi, mul_zero]
  constructor
  · intro h f
    have hs : ∑ x, S l₀ b₀ x * sign (f x) = ∑ x, S l₁ b₁ x * sign (f x) := by
      simp_rw [hweight, h]
    rw [hcoeff, hcoeff] at hs
    have hc : (Fintype.card V : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact mul_left_cancel₀ hc hs
  · intro h x
    let D := Finset.univ.image l₀ ∪ Finset.univ.image l₁
    have hfiber (l) (b) (hl : ∀ i, l i ∈ D) :
        S l b x = ∑ f ∈ D, signedMultiplicity l b f * sign (f x) := by
      have he : S l b x = ∑ i ∈ Finset.univ.filter (fun i => l i ∈ D),
          sign (l i x + b i) := by simp [S, hl]
      rw [he, ← Finset.sum_fiberwise_eq_sum_filter Finset.univ D l
        (fun i => sign (l i x + b i))]
      apply Finset.sum_congr rfl
      intro f _
      rw [signedMultiplicity, Finset.sum_mul]
      apply Finset.sum_congr (by ext i; simp)
      intro i hi
      have e := ((@Finset.mem_filter _ (fun j => l j = f)
        (fun _ => Classical.propDecidable _) _ _).mp hi).2
      rw [sign_add, e, mul_comm]
      rfl
    have hl₀ (i : Fin m) : l₀ i ∈ D :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hl₁ (i : Fin m) : l₁ i ∈ D :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hs : S l₀ b₀ x = S l₁ b₁ x := by rw [hfiber _ _ hl₀, hfiber _ _ hl₁]; simp_rw [h]
    rw [hweight, hweight] at hs
    linarith
