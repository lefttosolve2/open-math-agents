import OMAStatements.S_mo_476199

/-!
Known partial modular consequence of the system in MathOverflow 476199.
Source: Nimish, https://mathoverflow.net/questions/476199.
Statement credit: @yhay81. Independent finite-residue and congruence proof.
This does not settle the existence of solutions to the underlying system.
-/

namespace Mod24Consequence

lemma odd_power {p x : ℕ} (hp : Nat.Coprime p 24) (hx : Odd x) :
    p ^ x ≡ p [MOD 24] := by
  have ht : ∀ k ∈ Finset.range 24, Nat.Coprime k 24 → k ^ 2 % 24 = 1 := by
    decide +kernel
  have hmod : Nat.Coprime (p % 24) 24 := by simpa using hp
  have hsq : p ^ 2 ≡ 1 [MOD 24] := by
    have hh := ht (p % 24) (Finset.mem_range.mpr (Nat.mod_lt p (by decide))) hmod
    change p ^ 2 % 24 = 1
    rw [Nat.pow_mod]
    exact hh
  obtain ⟨t, ht⟩ := hx
  have he : x = 2 * t + 1 := by omega
  rw [he, pow_add, pow_mul, pow_one]
  simpa using (hsq.pow t).mul (Nat.ModEq.refl p)

lemma result :
    ∀ p q r x y z : ℕ, p.Prime → q.Prime → r.Prime →
      Nat.Coprime p 24 → Nat.Coprime q 24 → Nat.Coprime r 24 →
      2 < x → 2 < y → 2 < z → Odd x → Odd y → Odd z →
      p ^ x + q = q ^ y + r → q ^ y + r = r ^ z + p →
      p % 24 = q % 24 ∧ q % 24 = r % 24 := by
  intro p q r x y z _ _ _ hp hq hr _ _ _ hx hy hz h1 h2
  have hpx := odd_power hp hx
  have hqy := odd_power hq hy
  have hrz := odd_power hr hz
  have hpr : p ≡ r [MOD 24] := by
    apply Nat.ModEq.add_right_cancel' q
    calc
      p + q ≡ p ^ x + q [MOD 24] := hpx.symm.add_right q
      _ = q ^ y + r := h1
      _ ≡ q + r [MOD 24] := hqy.add_right r
      _ = r + q := add_comm _ _
  have hqp : q ≡ p [MOD 24] := by
    apply Nat.ModEq.add_left_cancel' r
    calc
      r + q = q + r := add_comm _ _
      _ ≡ q ^ y + r [MOD 24] := hqy.symm.add_right r
      _ = r ^ z + p := h2
      _ ≡ r + p [MOD 24] := hrz.add_right p
  exact ⟨hqp.symm, hqp.trans hpr⟩

end Mod24Consequence


theorem OMA.solution : type_of% @OMA.S_mo_476199.main :=
  Mod24Consequence.result
