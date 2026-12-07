import OMAReductions.R_oeis_a250844_R1

namespace OMA.OeisA250844Gap

open OMA.S_oeis_a250844

private theorem seventh_mod_small :
    ∀ a b : Fin 49, a.val^7 % 7 = b.val^7 % 7 → a.val^7 % 49 = b.val^7 % 49 := by
  decide +kernel

private theorem seventh_mod_lift {y Y : ℕ} (h : y^7 % 7 = Y^7 % 7) :
    y^7 % 49 = Y^7 % 49 := by
  have hreduce (n : ℕ) : (n % 49)^7 % 7 = n^7 % 7 := by
    rw [Nat.pow_mod (n % 49) 7 7, Nat.mod_mod_of_dvd n (by decide : 7 ∣ 49),
      ← Nat.pow_mod n 7 7]
  have hsmall := seventh_mod_small
    ⟨y % 49, Nat.mod_lt _ (by decide)⟩ ⟨Y % 49, Nat.mod_lt _ (by decide)⟩
    (by simpa only [hreduce] using h)
  exact (Nat.pow_mod y 7 49).trans (hsmall.trans (Nat.pow_mod Y 7 49).symm)

private theorem seven_pow_mod {x : ℕ} (hx : 0 < x) : (7 : ℕ)^x % 7 = 0 := by
  apply Nat.dvd_iff_mod_eq_zero.mp
  simpa only [pow_one] using Nat.pow_dvd_pow 7 (show 1 ≤ x from hx)

private theorem seven_pow_mod_sq {x : ℕ} (hx : 2 ≤ x) : (7 : ℕ)^x % 49 = 0 :=
  Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 7 hx)

private theorem left_exponent {x X y Y : ℕ} (hx : 0 < x) (hX : 0 < X)
    (hgap : 7^x + y^7 + 42 = 7^X + Y^7) : x = 1 := by
  have h7 : y^7 % 7 = Y^7 % 7 := by
    have h := congrArg (fun n : ℕ => n % 7) hgap
    change (7^x + y^7 + 42) % 7 = (7^X + Y^7) % 7 at h
    rw [Nat.add_mod (7^x+y^7) 42 7, Nat.add_mod (7^x) _ 7, Nat.add_mod (7^X) _ 7,
      seven_pow_mod hx, seven_pow_mod hX] at h
    simpa only [zero_add, add_zero, Nat.mod_mod, show 42 % 7 = 0 by decide] using h
  have hy := seventh_mod_lift h7
  by_contra hne
  have hx49 := seven_pow_mod_sq (show 2 ≤ x by omega)
  have h := congrArg (fun n : ℕ => n % 49) hgap
  change (7^x + y^7 + 42) % 49 = (7^X + Y^7) % 49 at h
  rw [Nat.add_mod (7^x+y^7) 42 49, Nat.add_mod (7^x) _ 49, Nat.add_mod (7^X) _ 49,
    hx49, ← hy] at h
  by_cases hX1 : X = 1
  · rw [hX1, pow_one] at h
    norm_num at h <;> omega
  · rw [seven_pow_mod_sq (show 2 ≤ X by omega)] at h
    norm_num at h <;> omega

end OMA.OeisA250844Gap

open OMA.S_oeis_a250844

theorem OMA.solution : OMA.R_oeis_a250844_R1.H3 := by
  intro n hgap
  have hpos : a (n+1) ≠ 0 := by omega
  have hterms0 : ¬ IsTerm 0 := fun h => Nat.not_prime_zero h.1
  have hprev : a n ≠ 0 := Nat.nth_ne_zero_anti hterms0 (Nat.le_succ n) hpos
  have hleft : IsTerm (a n) := Nat.nth_mem_of_ne_zero hprev
  have hright : IsTerm (a (n+1)) := Nat.nth_mem_of_ne_zero hpos
  obtain ⟨_,x,y,hx,_,hxy⟩ := hleft
  obtain ⟨_,X,Y,hX,_,hXY⟩ := hright
  have he := OMA.OeisA250844Gap.left_exponent hx hX (by simpa only [hxy,hXY] using hgap.symm)
  subst x
  exact ⟨y, hxy, by rw [hgap, hxy]; norm_num <;> omega⟩
