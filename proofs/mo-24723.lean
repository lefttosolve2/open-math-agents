import OMAStatements.S_mo_24723
import Mathlib

namespace OMA.Sol24723

open OMA.S_mo_24723

theorem sol (N M : Type) [Monoid N] [Monoid M] (act : N → M → M)
    (h1 : ∀ m m' (n : M), act (m * m') n = act m (act m' n))
    (h2 : ∀ n : M, act 1 n = n)
    (h3 : ∀ m (n n' : M), act m (n * n') = act m n * act m n') :
    ((∀ p q r : N × M, smul' act (smul' act p q) r = smul' act p (smul' act q r)) ∧
    (∀ p : N × M, smul' act (1, 1) p = p) ∧
    ((∀ p : N × M, smul' act p (1, 1) = p) ↔ ∀ m, act m 1 = 1) ∧
    ((∀ m, act m 1 = 1) ↔ ∃ φ : N →* Monoid.End M, ∀ m n, φ m n = act m n)) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro p q r
    apply Prod.ext
    · exact mul_assoc _ _ _
    · change p.2 * act p.1 q.2 * act (p.1 * q.1) r.2 = p.2 * act p.1 (q.2 * act q.1 r.2)
      rw [h3, h1, mul_assoc]
  · intro p
    apply Prod.ext
    · exact one_mul _
    · change 1 * act 1 p.2 = p.2
      rw [h2, one_mul]
  · intro h m
    have h' := congrArg Prod.snd (h (m, 1))
    change 1 * act m 1 = 1 at h'
    rwa [one_mul] at h'
  · intro h p
    apply Prod.ext
    · exact mul_one _
    · change p.2 * act p.1 1 = p.2
      rw [h, mul_one]
  · intro h
    refine ⟨{ toFun := fun m => { toFun := act m, map_one' := h m, map_mul' := h3 m }
              map_one' := ?_
              map_mul' := ?_ }, fun _ _ => rfl⟩
    · apply MonoidHom.ext
      intro n
      exact h2 n
    · intro m m'
      apply MonoidHom.ext
      intro n
      exact h1 m m' n
  · rintro ⟨φ, hφ⟩ m
    rw [← hφ m 1]
    exact map_one (φ m)

end OMA.Sol24723

theorem OMA.solution : type_of% @OMA.S_mo_24723.main := OMA.Sol24723.sol
