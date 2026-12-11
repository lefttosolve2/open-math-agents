import OMAStatements.S_mo_309169
import Mathlib

namespace OMA.R_mo_309169_R1

private def reduceMod (m : ℕ) :
    Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) (ZMod m) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m))

private def pullback {G Q : Type} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (n : ℕ) :
    {V : Subgroup Q // V.index = n} ↪ {U : Subgroup G // U.index = n} where
  toFun V := ⟨V.val.comap f, (V.val.index_comap_of_surjective hf).trans V.property⟩
  inj' := fun _ _ h => Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h))

private theorem pullback_surjective {G Q : Type} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (n : ℕ) (hker : ∀ U : Subgroup G, U.index = n → f.ker ≤ U) :
    Function.Surjective (pullback f hf n) := by
  intro U
  have hU : (U.val.map f).comap f = U.val := Subgroup.comap_map_eq_self (hker U.val U.property)
  have hindex : (U.val.map f).index = n := by
    rw [← (U.val.map f).index_comap_of_surjective hf, hU, U.property]
  exact ⟨⟨U.val.map f, hindex⟩, Subtype.ext hU⟩

/-- A single congruence level captures all subgroups of each fixed positive index.
This follows from the congruence subgroup property and finite generation. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧
    ∀ U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ), U.index = n →
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) :
        Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) (ZMod m)).ker ≤ U

/-- The integral special linear group surjects onto each finite congruence quotient. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Function.Surjective
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) :
      Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) (ZMod m))

/-- At some finite congruence level, the amplified index has at least as many subgroups
as the original index at the given level, with the same amplification factor throughout. -/
def H3 : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∀ n m : ℕ, 1 ≤ n → 0 < m →
    ∃ k : ℕ, 0 < k ∧
      Nat.card {U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod m)) // U.index = n} ≤
        Nat.card {V : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod k)) //
          V.index = ⌈C * n⌉₊}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_309169.main := by
  intro h₁ h₂ h₃
  have fixedIndexEquiv (n : ℕ) (hn : 1 ≤ n) :
      ∃ m : ℕ, 0 < m ∧ Nonempty
        ({V : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod m)) // V.index = n} ≃
          {U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) // U.index = n}) := by
    obtain ⟨m, hm, hker⟩ := h₁ n hn
    let f := pullback (reduceMod m) (h₂ m hm) n
    exact ⟨m, hm, ⟨Equiv.ofBijective f ⟨f.injective,
      pullback_surjective (reduceMod m) (h₂ m hm) n hker⟩⟩⟩
  obtain ⟨C, hC, hgrow⟩ := h₃
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨m, hm, ⟨e⟩⟩ := fixedIndexEquiv n hn
  obtain ⟨k, hk, hcount⟩ := hgrow n m hn hm
  let j := ⌈C * n⌉₊
  have hj : 1 ≤ j := Nat.ceil_pos.mpr (mul_pos (by linarith) (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  obtain ⟨l, hl, ⟨ej⟩⟩ := fixedIndexEquiv j hj
  letI : NeZero l := ⟨Nat.ne_of_gt hl⟩
  letI : Finite {U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) // U.index = j} :=
    Finite.of_injective ej.symm ej.symm.injective
  change Nat.card _ ≤ Nat.card {U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) // U.index = j}
  rw [← Nat.card_congr e]
  exact hcount.trans (Nat.card_le_card_of_injective _ (pullback (reduceMod k) (h₂ k hk) j).injective)

end OMA.R_mo_309169_R1
