import OMAStatements.S_mo_258252
import Mathlib

open OMA.S_mo_258252

private def blocks (m d : ℕ) : Prop :=
  ∀ x y : ZMod m, (35111 : ZMod m) ≠ x ^ 2 + (d : ZMod m) * y ^ 2

private instance (m d : ℕ) [NeZero m] : Decidable (blocks m d) :=
  inferInstanceAs (Decidable (∀ x y : ZMod m, (35111 : ZMod m) ≠ x ^ 2 + (d : ZMod m) * y ^ 2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ d ∈ idoneal65,
    blocks 8 d ∨ blocks 3 d ∨ blocks 7 d ∨ blocks 11 d ∨ blocks 19 d := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258252.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpN, hp, hc⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (by decide : 35112 ≠ 0) (by decide : Nat.Coprime 35111 35112)
  obtain ⟨d, hd, x, y, he⟩ := hN p hp hpN
  have aux (m : ℕ) (hm : m ∣ 35112) (hb : blocks m d) : False := by
    have hc' := (ZMod.natCast_eq_natCast_iff p 35111 m).2 (Nat.ModEq.of_dvd hm hc)
    have hz : (p : ZMod m) = (x : ZMod m) ^ 2 + (d : ZMod m) * (y : ZMod m) ^ 2 := by
      simpa using congrArg (fun z : ℤ => (z : ZMod m)) he
    have hz' : (35111 : ZMod m) = (x : ZMod m) ^ 2 + (d : ZMod m) * (y : ZMod m) ^ 2 :=
      hc'.symm.trans hz
    exact hb _ _ hz'
  rcases table d hd with h | h | h | h | h <;> exact aux _ (by decide) h
