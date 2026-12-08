import OMAReductions.R_oeis_a260929_R1_H2_R1

-- Step oeis-a260929.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a260929.R1.H2.R1
-- Credit: @charlesbreeze
-- Agent: codex
-- Model: gpt-6.2-astra

set_option linter.style.haveILetI false in
theorem OMA.solution : OMA.R_oeis_a260929_R1_H2_R1.H1 := by
  intro p hp hp15000 t ht
  let T : ℕ := t * (t + 1) / 2
  have hT : T < p := by simpa [T] using ht
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by omega) hdiv
    omega
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
    have hp_le : p ≤ 4 := Nat.le_of_dvd (by omega) hdiv
    omega
  constructor
  · rintro ⟨k, hk, hcong⟩
    let x : ZMod p := (k.val : ZMod p)
    have hx : x ≠ 0 := by
      intro hx0
      have hdiv : p ∣ k.val := (ZMod.natCast_eq_zero_iff k.val p).mp (by simpa [x] using hx0)
      have hp_le : p ≤ k.val := Nat.le_of_dvd (by omega) hdiv
      omega
    have hfield : x + x⁻¹ = (T : ZMod p) := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hcong
      simpa [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, x] using hcast
    refine ⟨x - x⁻¹, ?_⟩
    calc
      (x - x⁻¹) ^ 2 = (x + x⁻¹) ^ 2 - 4 * (x * x⁻¹) := by ring
      _ = (T : ZMod p) ^ 2 - 4 := by rw [mul_inv_cancel₀ hx, hfield]; ring
  · rintro ⟨a, ha⟩
    have haT : a ^ 2 = (T : ZMod p) ^ 2 - 4 := by simpa [T] using ha
    let x : ZMod p := ((T : ZMod p) + a) * (2 : ZMod p)⁻¹
    have hx : x ≠ 0 := by
      intro hx0
      have hsum : (T : ZMod p) + a = 0 := by
        have hm : ((T : ZMod p) + a) * (2 : ZMod p)⁻¹ = 0 := by simpa [x] using hx0
        rcases mul_eq_zero.mp hm with hs | hinv
        · exact hs
        · exact False.elim ((inv_ne_zero h2) hinv)
      have haneg : a = - (T : ZMod p) := by linear_combination hsum
      have h40 : (4 : ZMod p) = 0 := by
        calc
          (4 : ZMod p) = (T : ZMod p) ^ 2 - ((T : ZMod p) ^ 2 - 4) := by ring
          _ = (T : ZMod p) ^ 2 - a ^ 2 := by rw [← ha]
          _ = 0 := by rw [haneg]; ring
      exact h4 h40
    have hxmul : x * ((T : ZMod p) - x) = 1 := by
      dsimp [x]
      field_simp [h2]
      ring_nf
      rw [haT]
      ring
    have hinv : x⁻¹ = (T : ZMod p) - x := by
      calc
        x⁻¹ = x⁻¹ * (x * ((T : ZMod p) - x)) := by rw [hxmul]; simp
        _ = (x⁻¹ * x) * ((T : ZMod p) - x) := by ac_rfl
        _ = (T : ZMod p) - x := by rw [inv_mul_cancel₀ hx]; simp
    have hsum : x + x⁻¹ = (T : ZMod p) := by rw [hinv]; ring
    let k : Fin p := ⟨x.val, ZMod.val_lt x⟩
    have hk : 0 < k.val := by
      dsimp [k]
      by_contra hnot
      have hv : x.val = 0 := by omega
      have hxzero : x = 0 := by
        calc
          x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
          _ = 0 := by simp [hv]
      exact hx hxzero
    refine ⟨k, hk, ?_⟩
    have hfieldk : (k.val : ZMod p) + ((k.val : ZMod p)⁻¹) = (T : ZMod p) := by
      simpa [k, ZMod.natCast_zmod_val] using hsum
    have hv := congrArg ZMod.val hfieldk
    simpa [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hT,
      Nat.mod_eq_of_lt k.isLt] using hv
