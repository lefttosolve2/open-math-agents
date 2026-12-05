import OMAStatements.S_mo_428094
open OMA.S_mo_428094
namespace OMAAux_S_mo_428094
-- qualify: X
-- qualify: Y
theorem main_aux :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) [NeZero n] (q ζ ξ : k),
      IsPrimitiveRoot q n → ζ ≠ 0 → ξ ≠ 0 →
        (OMA.S_mo_428094.X (n := n) q ζ) ∘ₗ (OMA.S_mo_428094.Y ξ) = q • ((OMA.S_mo_428094.Y ξ) ∘ₗ (OMA.S_mo_428094.X q ζ)) ∧
        ∀ W : Submodule k (ZMod n → k), (∀ v ∈ W, OMA.S_mo_428094.X q ζ v ∈ W) → (∀ v ∈ W, OMA.S_mo_428094.Y ξ v ∈ W) →
          W = ⊥ ∨ W = ⊤  := by
  intro k _ _ n _ q ζ ξ hq hζ hξ
  have qn : q ^ n = 1 := hq.pow_eq_one
  have per : ∀ m : ℕ, q ^ (m % n) = q ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, qn, one_pow, mul_one]
  have qs : ∀ i : ZMod n, q ^ i.val = q * q ^ (i - 1).val := by
    intro i
    conv_lhs => rw [show i = (i - 1) + 1 by ring]
    rw [ZMod.val_add, per, pow_add, ZMod.val_one_eq_one_mod, per, pow_one, mul_comm]
  constructor
  · refine LinearMap.ext fun v => funext fun i => ?_
    show ζ * q ^ i.val * (ξ * v (i - 1)) = q * (ξ * (ζ * q ^ (i - 1).val * v (i - 1)))
    rw [qs i]
    ring
  · intro W hX hY
    rcases eq_or_ne W ⊥ with h | h
    · exact Or.inl h
    right
    classical
    have q0 : q ≠ 0 := by
      intro h0
      rw [h0, zero_pow (NeZero.ne n)] at qn
      exact zero_ne_one qn
    have single : ∀ m : ℕ, ∀ v ∈ W, v ≠ 0 → (Finset.univ.filter fun i => v i ≠ 0).card = m →
        ∃ i : ZMod n, Pi.single i 1 ∈ W := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro v hv v0 hm
        obtain ⟨i, hi⟩ := Function.ne_iff.mp v0
        change v i ≠ 0 at hi
        by_cases two : ∃ j, j ≠ i ∧ v j ≠ 0
        · obtain ⟨j, hji, hj⟩ := two
          let w := OMA.S_mo_428094.X q ζ v - (ζ * q ^ j.val) • v
          have wv : ∀ l, w l = (ζ * q ^ l.val - ζ * q ^ j.val) * v l := fun l => by
            show ζ * q ^ l.val * v l - ζ * q ^ j.val * v l = _
            ring
          have wW : w ∈ W := sub_mem (hX v hv) (W.smul_mem _ hv)
          have wi : w i ≠ 0 := by
            rw [wv]
            refine mul_ne_zero (sub_ne_zero.mpr fun e => hji ?_) hi
            have := hq.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) (mul_left_cancel₀ hζ e)
            exact (ZMod.val_injective n this).symm
          have w0 : w ≠ 0 := fun e => wi (by rw [e]; rfl)
          have lt : (Finset.univ.filter fun l => w l ≠ 0).card < m := by
            rw [← hm]
            refine Finset.card_lt_card ⟨fun l hl => ?_, fun sub => ?_⟩
            · rw [Finset.mem_filter] at hl ⊢
              refine ⟨hl.1, fun e => hl.2 ?_⟩
              rw [wv, e, mul_zero]
            · have := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))).2
              apply this
              rw [wv, sub_self, zero_mul]
          exact ih _ lt w wW w0 rfl
        · refine ⟨i, ?_⟩
          have e : v = v i • Pi.single i 1 := by
            funext l
            rcases eq_or_ne l i with rfl | hl
            · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
            · rw [Pi.smul_apply, Pi.single_eq_of_ne hl, smul_zero]
              by_contra h0
              exact two ⟨l, hl, h0⟩
          have := W.smul_mem (v i)⁻¹ hv
          rwa [e, smul_smul, ← e, inv_mul_cancel₀ hi, one_smul] at this
    obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff W).mp h
    obtain ⟨i, hi⟩ := single _ v hv v0 rfl
    have shift : ∀ i : ZMod n, (Pi.single i 1 : ZMod n → k) ∈ W → (Pi.single (i + 1) 1 : ZMod n → k) ∈ W := by
      intro i hi
      have e : OMA.S_mo_428094.Y ξ (Pi.single i 1) = ξ • (Pi.single (i + 1) 1 : ZMod n → k) := by
        funext l
        show ξ * (Pi.single i 1 : ZMod n → k) (l - 1) = ξ * (Pi.single (i + 1) 1 : ZMod n → k) l
        congr 1
        simp only [Pi.single_apply, sub_eq_iff_eq_add]
      have := W.smul_mem ξ⁻¹ (hY _ hi)
      rwa [e, smul_smul, inv_mul_cancel₀ hξ, one_smul] at this
    have all : ∀ m : ℕ, (Pi.single (i + (m : ZMod n)) 1 : ZMod n → k) ∈ W := by
      intro m
      induction m with
      | zero => simpa using hi
      | succ m ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact shift _ ih
    have every : ∀ j : ZMod n, (Pi.single j 1 : ZMod n → k) ∈ W := by
      intro j
      have := all (j - i).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
    refine Submodule.eq_top_iff'.mpr fun u => ?_
    rw [pi_eq_sum_univ' u]
    exact Submodule.sum_mem _ fun j _ => W.smul_mem _ (every j)
end OMAAux_S_mo_428094

theorem OMA.solution : type_of% @OMA.S_mo_428094.main := by exact @OMAAux_S_mo_428094.main_aux
