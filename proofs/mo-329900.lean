import OMAStatements.S_mo_329900
import Mathlib

/-- The square-zero ideal `0 ⊕ W` attached to a subspace `W`. -/
def OMA.mo_329900_J (K : Type*) [Field K] (n : ℕ) (W : Submodule K (Fin n → K)) :
    Ideal (TrivSqZeroExt K (Fin n → K)) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨by simp [ha1, hb1], ?_⟩
    simpa using W.add_mem ha2 hb2
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    refine ⟨by simp [smul_eq_mul, h1], ?_⟩
    simp only [smul_eq_mul, TrivSqZeroExt.snd_mul, h1, MulOpposite.op_zero, zero_smul, add_zero]
    exact W.smul_mem _ h2

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  intro K _ _ n _
  classical
  have hJne : ∀ W : Submodule K (Fin n → K), W ≠ ⊥ → OMA.mo_329900_J K n W ≠ ⊥ := by
    intro W hW hJ
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hmem : TrivSqZeroExt.inr w ∈ OMA.mo_329900_J K n W := ⟨by simp, by simpa using hw⟩
    rw [hJ, Ideal.mem_bot] at hmem
    exact hw0 (by simpa using congrArg TrivSqZeroExt.snd hmem)
  let Φ : Submodule K (Fin n → K) → {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} :=
    fun W => if hW : W = ⊥ then ⟨⊤, top_ne_bot⟩ else ⟨OMA.mo_329900_J K n W, hJne W hW⟩
  have hJtop : ∀ W, OMA.mo_329900_J K n W ≠ ⊤ := by
    intro W h
    have : (1 : TrivSqZeroExt K (Fin n → K)) ∈ OMA.mo_329900_J K n W := by rw [h]; trivial
    have h1 := this.1
    simp at h1
  have hmemJ : ∀ W w, TrivSqZeroExt.inr w ∈ OMA.mo_329900_J K n W ↔ w ∈ W := fun W w =>
    ⟨fun h => by simpa using h.2, fun h => ⟨by simp, by simpa using h⟩⟩
  have hinj : Function.Injective Φ := by
    intro W1 W2 h
    by_cases h1 : W1 = ⊥ <;> by_cases h2 : W2 = ⊥
    · rw [h1, h2]
    · simp only [Φ, h1, h2, dite_true, dite_false, Subtype.mk.injEq] at h
      exact absurd h.symm (hJtop W2)
    · simp only [Φ, h1, h2, dite_true, dite_false, Subtype.mk.injEq] at h
      exact absurd h (hJtop W1)
    · simp only [Φ, h1, h2, dite_false, Subtype.mk.injEq] at h
      ext w
      rw [← hmemJ W1 w, ← hmemJ W2 w, h]
  have hsurj : Function.Surjective Φ := by
    rintro ⟨I, hI⟩
    by_cases hu : ∃ x ∈ I, x.fst ≠ 0
    · obtain ⟨x, hx, hx0⟩ := hu
      have hunit : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hx0)
      refine ⟨⊥, ?_⟩
      simp only [Φ, dite_true]
      exact Subtype.ext (Ideal.eq_top_of_isUnit_mem I hx hunit).symm
    · push Not at hu
      let W : Submodule K (Fin n → K) :=
        { carrier := {v | TrivSqZeroExt.inr v ∈ I}
          add_mem' := by
            intro a b ha hb
            simpa [TrivSqZeroExt.inr_add] using I.add_mem ha hb
          zero_mem' := by simp [I.zero_mem]
          smul_mem' := by
            intro c v hv
            have := I.mul_mem_left (TrivSqZeroExt.inl c) hv
            simpa [TrivSqZeroExt.inl_mul_inr] using this }
      have hxI : ∀ x, x ∈ I ↔ x.fst = 0 ∧ TrivSqZeroExt.inr x.snd ∈ I := by
        intro x
        constructor
        · intro hx
          have h0 := hu x hx
          have : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext (by simp [h0]) (by simp)
          exact ⟨h0, this ▸ hx⟩
        · rintro ⟨h0, h⟩
          have : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext (by simp [h0]) (by simp)
          rw [this]
          exact h
      have hW : W ≠ ⊥ := by
        intro hW
        apply hI
        rw [eq_bot_iff]
        intro x hx
        rw [Ideal.mem_bot]
        obtain ⟨h0, h⟩ := (hxI x).mp hx
        have hs : x.snd ∈ W := h
        rw [hW, Submodule.mem_bot] at hs
        exact TrivSqZeroExt.ext (by simp [h0]) (by simp [hs])
      refine ⟨W, ?_⟩
      simp only [Φ, hW, dite_false]
      apply Subtype.ext
      ext x
      show x.fst = 0 ∧ x.snd ∈ W ↔ x ∈ I
      rw [hxI x]
      rfl
  exact (Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩)).symm
