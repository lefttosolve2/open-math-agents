import OMAStatements.S_mo_201935
import Mathlib

private lemma transfer {R : Type*} [CommRing R] {s e f : R} (hs : s^2 = e*f) (he : IsUnit e) (hx : ∃ x : R, x^2 = e) : ∃ y : R, y^2 = f := by
  obtain ⟨u, rfl⟩ := he
  obtain ⟨x,hx⟩ := hx
  refine ⟨s*x*(↑u⁻¹ : R), ?_⟩
  rw [mul_pow, mul_pow, hs, hx]
  calc
    _ = f * ((u : R) * (↑u⁻¹ : R))^2 := by ring
    _ = f := by simp

private lemma ident (a b c : ℕ) (h : a^2+b^2=c^2) : ((a : ZMod (c^2))+b)^2 = 2*(a : ZMod (c^2))*b := by
  have h' := congrArg (fun t : ℕ => (t : ZMod (c^2))) h
  simp only [Nat.cast_add, Nat.cast_pow] at h'
  have hc : (c : ZMod (c^2))^2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  rw [hc] at h'
  linear_combination h'

private lemma parityTest : ∀ a b c : ZMod 4, a^2+b^2=c^2 → c.val % 2 = 0 → a.val % 2 = 0 ∧ b.val % 2 = 0 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_201935.main := by
  constructor
  · intro a b c h
    exact ⟨_, ident a b c h⟩
  intro a b c h hab
  have h2 : Nat.Coprime 2 c := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    have hz : (a : ZMod 4)^2 + b^2 = (c : ZMod 4)^2 := by exact_mod_cast congrArg (fun n : ℕ => (n : ZMod 4)) h
    have he := parityTest a b c hz
    simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at he
    obtain ⟨ha,hb⟩ := he (Nat.mod_eq_zero_of_dvd hd)
    have hh := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
    rw [hab.gcd_eq_one] at hh
    omega
  have hac : a.Coprime (c^2) := by
    rw [← h, pow_two a]
    simpa using hab.pow_right 2
  have hbc : b.Coprime (c^2) := by
    rw [← h, pow_two b]
    simpa using hab.symm.pow_right 2
  have hu := (ZMod.isUnit_iff_coprime a (c^2)).2 hac
  have hv := (ZMod.isUnit_iff_coprime b (c^2)).2 hbc
  have ht : IsUnit (2 : ZMod (c^2)) := by simpa using (ZMod.isUnit_iff_coprime 2 (c^2)).2 (h2.pow_right 2)
  constructor
  · apply transfer (s := (a : ZMod (c^2))+b) _ (hu.mul hv)
    rw [ident a b c h]; ring
  · apply transfer (s := (a : ZMod (c^2))+b) _ ht
    rw [ident a b c h]; ring
