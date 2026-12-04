import OMAStatements.S_mo_428094
import Mathlib

open OMA.S_mo_428094

private lemma isolate {k : Type} [Field k] {n : ℕ} [NeZero n] {q z : k} (hq : IsPrimitiveRoot q n) (hz : z ≠ 0) (W : Submodule k (ZMod n → k)) (hx : ∀ v ∈ W, X q z v ∈ W) (i : ZMod n) (s : Finset (ZMod n)) (hi : i ∉ s) (v : ZMod n → k) (hv : v ∈ W) (hn : v i ≠ 0) : ∃ w ∈ W, w i ≠ 0 ∧ ∀ j ∈ s, w j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v, hv, hn, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w, hw, hwi, hws⟩ := ih (fun h => hi (Finset.mem_insert_of_mem h))
    refine ⟨X q z w - (z * q ^ a.val) • w, W.sub_mem (hx w hw) (W.smul_mem _ hw), ?_, ?_⟩
    · change z * q ^ i.val * w i - (z * q ^ a.val) * w i ≠ 0
      rw [← sub_mul, ← mul_sub]
      refine mul_ne_zero (mul_ne_zero hz (sub_ne_zero.mpr fun h => hi ?_)) hwi
      have e := hq.pow_inj (ZMod.val_lt i) (ZMod.val_lt a) h
      exact Finset.mem_insert_self _ _ |> fun hm => (ZMod.val_injective n e) ▸ hm
    · intro j hj
      change z * q ^ j.val * w j - (z * q ^ a.val) * w j = 0
      rcases Finset.mem_insert.mp hj with rfl | h
      · ring
      · simp [hws j h]

theorem OMA.solution : type_of% @OMA.S_mo_428094.main := by
  classical
  intro k _ _ n _ q z c hq hz hc
  have period (m : ℕ) : q ^ (m % n) = q ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  constructor
  · apply LinearMap.ext
    intro v
    funext i
    change z * q ^ i.val * (c * v (i-1)) = q * (c * (z * q ^ (i-1).val * v (i-1)))
    have h : (((i-1).val + 1 : ℕ) : ZMod n) = i := by simp
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast] at e
    rw [← e, period, pow_succ]
    ring
  · intro W hx hy
    by_cases h : W = ⊥
    · exact Or.inl h
    right
    obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by contrapose! hn; ext j; exact hn j
    obtain ⟨w, hw, hwi, hws⟩ := isolate hq hz W hx i (Finset.univ.erase i) (by simp) v hv hi
    have base : Pi.single i (1:k) ∈ W := by
      convert W.smul_mem (w i)⁻¹ hw using 1
      ext j
      by_cases e : j = i
      · subst j; simp [hwi]
      · simp [Pi.single_eq_of_ne e, hws j (by simp [e])]
    have step (j : ZMod n) (hj : Pi.single j (1:k) ∈ W) : Pi.single (j+1) (1:k) ∈ W := by
      convert W.smul_mem c⁻¹ (hy _ hj) using 1
      ext t
      change Pi.single (M := fun _ : ZMod n => k) (j+1) 1 t = c⁻¹ * (c * Pi.single (M := fun _ : ZMod n => k) j 1 (t-1))
      by_cases e : t = j+1
      · subst t; simp [hc]
      · simp [Pi.single_eq_of_ne e, Pi.single_eq_of_ne (show t-1 ≠ j from fun h => e (sub_eq_iff_eq_add.mp h))]
    have allN (m : ℕ) : Pi.single (i + m) (1:k) ∈ W := by
      induction m with
      | zero => simpa using base
      | succ m ih => simpa [Nat.cast_succ, add_assoc] using step _ ih
    apply top_unique
    intro u _
    have eq : u = ∑ j, u j • Pi.single j (1:k) := by ext t; simp [Finset.sum_apply, Pi.single_apply]
    rw [eq]
    apply W.sum_mem
    intro j _
    apply W.smul_mem
    simpa using allN (j-i).val
