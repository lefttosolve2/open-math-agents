import OMAStatements.S_mo_462715
import Mathlib

/-!
Define the additive section σ x = ∑ j, (x j).val • s (e j), which is additive because E has
exponent p, and satisfies π ∘ σ = id. Then s x - σ x lies in ker π = range i, giving b with
i (b x) = s x - σ x, and injectivity of i shows γ is the coboundary of b.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462715.main := by
  intro p n _ _ E _ i π hi hrange hp s γ hs hγ
  have hmod : ∀ (m : ℕ) (v : E), m • v = (m % p) • v := by
    intro m v
    conv_lhs => rw [← Nat.mod_add_div m p]
    rw [add_nsmul, mul_smul, hp, add_zero]
  obtain ⟨σ, hσ⟩ : ∃ σ : (Fin n → ZMod p) → E,
      ∀ x, σ x = ∑ j, (x j).val • s (Pi.single j (1 : ZMod p)) := ⟨_, fun _ => rfl⟩
  have hσadd : ∀ x y, σ (x + y) = σ x + σ y := by
    intro x y
    rw [hσ, hσ, hσ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_nsmul, Pi.add_apply, ZMod.val_add, ← hmod]
  have hπσ : ∀ x, π (σ x) = x := by
    intro x
    rw [hσ, map_sum]
    simp only [map_nsmul, hs]
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro j _ hj
      rw [Pi.smul_apply, Pi.single_eq_of_ne' hj, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hker : ∀ x, s x - σ x ∈ i.range := by
    intro x
    rw [hrange, AddMonoidHom.mem_ker, map_sub, hs, hπσ, sub_self]
  choose b hb using hker
  refine ⟨b, fun x y => hi ?_⟩
  rw [hγ, map_sub, map_add, hb, hb, hb, hσadd]
  abel
