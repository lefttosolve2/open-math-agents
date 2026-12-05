import OMAStatements.S_mo_373147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373147.main := by
  intro n hn
  obtain ⟨t, rfl⟩ := hn
  set n := 2 * t + 1 with hndef
  have : NeZero n := ⟨by omega⟩
  constructor
  · -- the coloring: vertex i gets i, edge ij gets (i + j)/2 mod n
    let h : ZMod n := ((t + 1 : ℕ) : ZMod n)
    have h2 : (2 : ZMod n) * h = 1 := by
      have : ((2 * (t + 1) : ℕ) : ZMod n) = 1 := by
        rw [show 2 * (t + 1) = n + 1 by omega]
        push_cast
        rw [ZMod.natCast_self, zero_add]
      simpa [h] using this
    let φ : ZMod n → Fin n := fun x => ⟨x.val, ZMod.val_lt x⟩
    have hφ : ∀ x y : ZMod n, φ x = φ y → x = y := by
      intro x y hxy
      apply ZMod.val_injective
      exact congrArg Fin.val hxy
    have hφv : ∀ i : Fin n, φ ((i.val : ℕ) : ZMod n) = i := by
      intro i
      apply Fin.ext
      simp [φ, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    have hcast : ∀ i j : Fin n, ((i.val : ℕ) : ZMod n) = ((j.val : ℕ) : ZMod n) → i = j := by
      intro i j hij
      rw [← hφv i, ← hφv j, hij]
    refine ⟨fun i => i, fun i j => φ ((((i.val : ℕ) : ZMod n) + ((j.val : ℕ) : ZMod n)) * h),
      ?_, ?_, ?_, ?_⟩
    · intro i j; simp only [add_comm]
    · intro i j hij; exact hij
    · intro i j hij heq
      have heq2 : φ ((((i.val : ℕ) : ZMod n) + ((j.val : ℕ) : ZMod n)) * h) =
          φ ((i.val : ℕ) : ZMod n) := by rw [hφv i]; exact heq
      have e := hφ _ _ heq2
      apply hij
      apply hcast
      linear_combination -2 * e + (((i.val : ℕ) : ZMod n) + ((j.val : ℕ) : ZMod n)) * h2
    · intro i j l _ _ hjl heq
      have e := hφ _ _ heq
      apply hjl
      apply hcast
      linear_combination 2 * e - (((j.val : ℕ) : ZMod n) - ((l.val : ℕ) : ZMod n)) * h2
  · -- lower bound: vertex 0 and its n - 1 edges need n distinct colors
    intro k hk
    obtain ⟨cv, ce, hsym, hv, hev, hee⟩ := hk
    let z : Fin n := ⟨0, by omega⟩
    let g : Fin n → Fin k := fun j => if j = z then cv z else ce z j
    have hg : Function.Injective g := by
      intro a b hab
      by_cases ha : a = z <;> by_cases hb : b = z
      · rw [ha, hb]
      · simp only [g, ha, hb, if_true, if_false] at hab
        exact absurd hab.symm (hev z b (fun e => hb e.symm))
      · simp only [g, ha, hb, if_true, if_false] at hab
        exact absurd hab (hev z a (fun e => ha e.symm))
      · simp only [g, ha, hb, if_false] at hab
        by_contra hne
        exact hee z a b (fun e => ha e.symm) (fun e => hb e.symm) hne hab
    have := Fintype.card_le_of_injective g hg
    simpa using this
