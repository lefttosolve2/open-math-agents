import OMAStatements.S_mo_390480
import Mathlib

/-!
# Proof of MO 390480: Periodicity of `(g^n mod p)^(p-1) mod p^2`

Since `p` is prime and `¬ p ∣ g`, Fermat's Little Theorem in `ZMod p` gives `g ^ (p - 1) ≡ 1 (mod p)`,
so `g ^ (n + (p - 1)) % p = g ^ n % p`, hence `a p g (n + (p - 1)) = a p g n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hndvd n
  dsimp [OMA.S_mo_390480.a]
  haveI : Fact p.Prime := ⟨hp⟩
  have hmod : g ^ (n + (p - 1)) % p = g ^ n % p := by
    rw [← ZMod.val_natCast (n := p) (g ^ (n + (p - 1))),
        ← ZMod.val_natCast (n := p) (g ^ n)]
    congr 1
    push_cast
    rw [pow_add]
    have hg0 : (g : ZMod p) ≠ 0 := by
      intro hg
      exact hndvd ((ZMod.natCast_eq_zero_iff g p).mp hg)
    rw [ZMod.pow_card_sub_one_eq_one hg0, mul_one]
  rw [hmod]
