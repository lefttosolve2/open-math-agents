import OMAReductions.R_OeisA231830_conjecture_R2_H2_R1

/-!
# A critical residue forces `p ≡ 1 (mod 3)`

Every value of the orbit `r 0 = 4 % p`, `r (k+1) = r k * (r k + 1)^2 % p` is a square in `ZMod p`:
`4 = 2^2`, and `t^2 * (t^2 + 1)^2 = (t * (t^2 + 1))^2`. If `3 * r i + 1 ≡ 0 (mod p)` with
`r i = t^2`, then `ω = (3 * t - 1) / 2` satisfies `ω^2 + ω + 1 = 0`, hence `ω^3 = 1`, and `ω ≠ 1`
(otherwise `3 = 0` in `ZMod p`, i.e. `p = 3`, impossible since `p % 4 = 1`). So `ω` has
multiplicative order `3`, which divides `p - 1`.
-/

namespace OMA.A231830Cube

theorem orbit_square (p : ℕ) (i : ℕ) :
    ∃ t : ZMod p, (((Nat.rec (motive := fun _ => ℕ) (4 % p)
      (fun _ x => (x * (x + 1) ^ 2) % p) i : ℕ)) : ZMod p) = t ^ 2 := by
  induction i with
  | zero =>
    refine ⟨2, ?_⟩
    show ((4 % p : ℕ) : ZMod p) = 2 ^ 2
    rw [ZMod.natCast_mod]
    norm_num
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * (t ^ 2 + 1), ?_⟩
    show (((Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p) k *
        (Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p) k + 1) ^ 2)
        % p : ℕ) : ZMod p) = (t * (t ^ 2 + 1)) ^ 2
    rw [ZMod.natCast_mod]
    push_cast
    rw [ht]
    ring

end OMA.A231830Cube

open OMA.A231830Cube in
theorem OMA.solution : OMA.R_OeisA231830_conjecture_R2_H2_R1.H1 := by
  intro p hp hp4 i r h3
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := orbit_square p i
  have ht' : ((r i : ℕ) : ZMod p) = t ^ 2 := ht
  have h0 : ((3 * r i + 1 : ℕ) : ZMod p) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p _).mpr (Nat.dvd_of_mod_eq_zero h3)
  have h0' : 3 * t ^ 2 + 1 = (0 : ZMod p) := by
    push_cast at h0
    rw [ht'] at h0
    exact h0
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h'
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have hge : 2 ≤ p := hp.two_le
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp h'
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
    have hge : 2 ≤ p := hp.two_le
    omega
  have h2u : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hω : ((3 * t - 1) * (2 : ZMod p)⁻¹) ^ 2 + (3 * t - 1) * (2 : ZMod p)⁻¹ + 1 = 0 := by
    linear_combination (3 * ((2 : ZMod p)⁻¹) ^ 2) * h0' +
      ((-3 * t - 1) * (2 : ZMod p)⁻¹ - 1) * h2u
  have hω3 : ((3 * t - 1) * (2 : ZMod p)⁻¹) ^ 3 = 1 := by
    linear_combination ((3 * t - 1) * (2 : ZMod p)⁻¹ - 1) * hω
  have hω1 : (3 * t - 1) * (2 : ZMod p)⁻¹ ≠ 1 := by
    intro h
    rw [h] at hω
    exact h3ne (by linear_combination hω)
  have hω0 : (3 * t - 1) * (2 : ZMod p)⁻¹ ≠ 0 := by
    intro h
    rw [h] at hω3
    norm_num at hω3
  have hord : orderOf ((3 * t - 1) * (2 : ZMod p)⁻¹) = 3 := orderOf_eq_prime hω3 hω1
  have hdvd := ZMod.orderOf_dvd_card_sub_one hω0
  rw [hord] at hdvd
  exact hdvd
