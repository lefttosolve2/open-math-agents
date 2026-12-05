import OMAStatements.S_mo_409781
import Mathlib

/-!
Characters of a finite field take values of norm at most one (roots of unity or zero), so the
triangle inequality gives the bound. Scaling the denominator by a nonzero constant keeps the
order and the period, and makes every ratio constant, so each sum has norm exactly the card.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409781.main := by
  intro F _ _ _ χ ψ _ _ n t b hO hP
  have hχ : ∀ x : F, ‖χ x‖ = 1 := by
    intro x
    apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card F)
    · rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
    · exact Fintype.card_ne_zero
  have hk : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have hψ1 : ∀ x : F, x ≠ 0 → ‖ψ x‖ = 1 := by
    intro x hx
    apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card F - 1) _ hk
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one]
  have hψ : ∀ x : F, ‖ψ x‖ ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, MulChar.map_zero, norm_zero]
      exact zero_le_one
    · exact (hψ1 x hx).le
  refine ⟨fun a _ _ => ⟨?_, ?_⟩, fun v hv => ⟨?_, ?_, ?_, ?_⟩⟩
  · calc ‖∑ x ∈ OMA.S_mo_409781.support t b, χ (a x / b x)‖
        ≤ ∑ x ∈ OMA.S_mo_409781.support t b, ‖χ (a x / b x)‖ := norm_sum_le _ _
      _ = ∑ x ∈ OMA.S_mo_409781.support t b, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => hχ _
      _ = _ := by simp
  · calc ‖∑ x ∈ OMA.S_mo_409781.support t b, ψ (a x / b x)‖
        ≤ ∑ x ∈ OMA.S_mo_409781.support t b, ‖ψ (a x / b x)‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ OMA.S_mo_409781.support t b, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => hψ _
      _ = _ := by simp
  · have hR : ∀ k, OMA.S_mo_409781.Recurs k (fun x => v * b x) ↔
        OMA.S_mo_409781.Recurs k b := by
      intro k
      constructor
      · rintro ⟨c, hc, hrec⟩
        refine ⟨c, hc, fun x hx => ?_⟩
        have h : v * b (x + k) = ∑ i : Fin k, c i * (v * b (x + i.val)) := hrec x hx
        apply mul_left_cancel₀ hv
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      · rintro ⟨c, hc, hrec⟩
        refine ⟨c, hc, fun x hx => ?_⟩
        show v * b (x + k) = ∑ i : Fin k, c i * (v * b (x + i.val))
        rw [hrec x hx, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    exact ⟨(hR n).2 hO.1, fun k hk' h => hO.2 k hk' ((hR k).1 h)⟩
  · have hPer : ∀ s, (∀ x : ℕ, 1 ≤ x → v * b (x + s) = v * b x) ↔
        (∀ x : ℕ, 1 ≤ x → b (x + s) = b x) := by
      intro s
      constructor
      · intro h x hx
        exact mul_left_cancel₀ hv (h x hx)
      · intro h x hx
        rw [h x hx]
    exact ⟨hP.1, (hPer t).2 hP.2.1, fun s hs hst h => hP.2.2 s hs hst ((hPer s).1 h)⟩
  · rw [Finset.sum_congr rfl (g := fun _ => χ v) (fun x hx => by
      rw [mul_div_assoc, div_self (Finset.mem_filter.1 hx).2, mul_one])]
    rw [Finset.sum_const, nsmul_eq_mul, norm_mul, hχ, mul_one, Complex.norm_natCast]
  · rw [Finset.sum_congr rfl (g := fun _ => ψ v) (fun x hx => by
      rw [mul_div_assoc, div_self (Finset.mem_filter.1 hx).2, mul_one])]
    rw [Finset.sum_const, nsmul_eq_mul, norm_mul, hψ1 v hv, mul_one, Complex.norm_natCast]
