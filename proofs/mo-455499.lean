import OMAStatements.S_mo_455499

open OMA.S_mo_455499
open LieModule

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_455499.main := by
  classical
  intro K _ _ L _ _ V _ _ _ _ _ h e f t v μ hv he hh
  let a : ℕ → V := fun k => (toEnd K L V f ^ k) v
  let E := toEnd K L V e
  let W := fOrbitSpan K L V f v
  have P : t.HasPrimitiveVectorWith v μ := ⟨hv, hh, he⟩
  have a0 : a 0 = v := by simp [a]
  have hf (k : ℕ) : ⁅f, a k⁆ = a (k + 1) := P.lie_f_pow_toEnd_f k
  have ha (k : ℕ) : ⁅h, a k⁆ = (μ - 2 * k) • a k := P.lie_h_pow_toEnd_f k
  have ea (k : ℕ) : E (a (k + 1)) = ((k + 1 : K) * (μ - k)) • a k :=
    P.lie_e_pow_succ_toEnd_f k
  have e0 : E (a 0) = 0 := by rw [a0]; exact he
  have am (k : ℕ) : a k ∈ W := Submodule.subset_span ⟨k, rfl⟩
  have stable : ∀ x ∈ ({h, e, f} : Set L), ∀ w ∈ W, ⁅x, w⁆ ∈ W := by
    intro x hx w hw
    change w ∈ Submodule.span K (Set.range a) at hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ha]; exact W.smul_mem _ (am _)
      · cases k with
        | zero => rw [a0, he]; exact W.zero_mem
        | succ k => change E (a (k+1)) ∈ W; rw [ea]; exact W.smul_mem _ (am _)
      · rw [hf]; exact am _
    | zero => rw [lie_zero]; exact W.zero_mem
    | add y z _ _ hy hz => rw [lie_add]; exact W.add_mem hy hz
    | smul c y _ hy => rw [lie_smul]; exact W.smul_mem c hy
  have minimal : ∀ U : Submodule K V, v ∈ U →
      (∀ x ∈ ({h, e, f} : Set L), ∀ u ∈ U, ⁅x, u⁆ ∈ U) → W ≤ U := by
    intro U vu hs
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change a k ∈ U
    induction k with
    | zero => rwa [a0]
    | succ k ih => rw [← hf]; exact hs f (by simp) _ ih
  refine ⟨stable, minimal, ?_⟩
  intro U hU hUW hs
  apply le_antisymm hUW
  apply minimal U _ hs
  by_contra vu
  obtain ⟨N, hN⟩ := P.exists_nat
  have az : a (N + 1) = 0 := P.pow_toEnd_f_eq_zero_of_eq_nat hN
  have az' (k : ℕ) (hk : N < k) : a k = 0 :=
    Module.End.pow_map_zero_of_le (by omega) az
  have EU (n : ℕ) (w : V) (hw : w ∈ U) : (E ^ n) w ∈ U := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hs e (by simp) _ ih
  have diag (n : ℕ) (hn : n ≤ N) : ∃ c : K, c ≠ 0 ∧ (E ^ n) (a n) = c • v := by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp [a0]⟩
    | succ n ih =>
      obtain ⟨c, hc, hca⟩ := ih (by omega)
      have hn' : n < N := by omega
      have hd : (μ - (n : K)) ≠ 0 := by
        rw [hN, sub_ne_zero]
        exact_mod_cast hn'.ne.symm
      refine ⟨((n + 1 : K) * (μ - n)) * c, mul_ne_zero (mul_ne_zero
        (Nat.cast_add_one_ne_zero n) hd) hc, ?_⟩
      rw [pow_succ, Module.End.mul_apply, ea, map_smul, hca, smul_smul]
  have kill (n k : ℕ) (hk : k < n) : (E ^ n) (a k) = 0 := by
    induction n generalizing k with
    | zero => omega
    | succ n ih =>
      cases k with
      | zero => rw [pow_succ, Module.End.mul_apply, e0, map_zero]
      | succ k =>
        rw [pow_succ, Module.End.mul_apply, ea, map_smul, ih k (by omega), smul_zero]
  let B : ℕ → Submodule K V := fun n => Submodule.span K (a '' Set.Iio n)
  have Bstep (n : ℕ) : B (n + 1) = Submodule.span K (insert (a n) (a '' Set.Iio n)) := by
    change Submodule.span K (a '' Set.Iio (n + 1)) = _
    apply congrArg (Submodule.span K)
    apply Set.ext
    intro w
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      by_cases hkn : k = n
      · left; rw [hkn]
      · right; exact ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
  have Bkill (n : ℕ) (w : V) (hw : w ∈ B n) : (E ^ n) w = 0 := by
    change w ∈ Submodule.span K (a '' Set.Iio n) at hw
    induction hw using Submodule.span_induction with
    | mem y hy => obtain ⟨k, hk, rfl⟩ := hy; exact kill n k hk
    | zero => rw [map_zero]
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  have trivial (n : ℕ) : ∀ w ∈ B n, w ∈ U → w = 0 := by
    induction n with
    | zero =>
      intro w hw _
      simpa [B] using hw
    | succ n ih =>
      intro w hw wu
      rw [Bstep] at hw
      obtain ⟨b, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hw
      change z ∈ B n at hz
      have bzero : b • a n = 0 := by
        by_cases hn : n ≤ N
        · obtain ⟨c, hc, hc'⟩ := diag n hn
          have H := EU n _ wu
          rw [map_add, map_smul, hc', Bkill n z hz, add_zero, smul_smul] at H
          have hbc : b * c = 0 := by
            by_contra hbc
            apply vu
            have := U.smul_mem (b * c)⁻¹ H
            rw [smul_smul, inv_mul_cancel₀ hbc, one_smul] at this
            exact this
          rcases mul_eq_zero.mp hbc with rfl | hc0
          · exact zero_smul _ _
          · exact (hc hc0).elim
        · rw [az' n (by omega), smul_zero]
      rw [bzero, zero_add] at wu ⊢
      exact ih z hz wu
  have WB : W ≤ B (N + 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change a k ∈ B (N + 1)
    by_cases hk : k < N + 1
    · exact Submodule.subset_span ⟨k, hk, rfl⟩
    · rw [az' k (by omega)]; exact Submodule.zero_mem _
  exact hU ((U.eq_bot_iff).mpr fun w hw => trivial (N + 1) w (WB (hUW hw)) hw)
