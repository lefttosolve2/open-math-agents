import OMAStatements.S_mo_414360

open OMA.S_mo_414360

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ hunit
  let u : Rˣ := ⟨-1, -1, by simp, by simp⟩
  have hneg : (-1 : R) = 1 := by
    have h' := congrArg (fun v : Rˣ => (v : R)) (hunit u)
    change (-1 : R) = 1 at h'
    exact h'
  have htwo : (2 : R) = 0 := by
    have h' := congrArg (fun x : R => x + 1) hneg
    have h'' : (0 : R) = 1 + 1 := by simpa using h'
    calc
      (2 : R) = 1 + 1 := by norm_num
      _ = 0 := h''.symm
  have hcast (n : ℕ) : (n : R) = 0 ↔ 2 ∣ n := by
    constructor
    · intro hn
      have hmod : n % 2 = 0 := by
        by_contra hne
        have hmod_one : n % 2 = 1 := by omega
        have hdecomp : n = 2 * (n / 2) + 1 := by omega
        rw [hdecomp] at hn
        simp [htwo] at hn
      exact Nat.dvd_of_mod_eq_zero hmod
    · intro hn
      obtain ⟨k, rfl⟩ := hn
      simp [htwo]
  have hchar : CharP R 2 := ⟨hcast⟩
  refine ⟨hchar, ?_⟩
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_jacobson_iff] at hx
    obtain ⟨z, hz⟩ := hx 1
    have hz' : z * x + z = 1 := by
      simpa only [Ideal.mem_bot, mul_one, sub_eq_zero] using hz
    obtain ⟨w, hw⟩ := hx (-z)
    have hw' : w * (-z) * x + w = 1 := by
      simpa only [Ideal.mem_bot, sub_eq_zero] using hw
    have hz_right : z * (1 + x) = 1 := by
      calc
        z * (1 + x) = z * x + z := by noncomm_ring
        _ = 1 := hz'
    have hzx : z * x = 1 - z := (eq_sub_iff_add_eq).2 hz'
    have hcomplement : 1 - z * x = z := by
      rw [hzx]
      abel
    have hw_left : w * (1 - z * x) = 1 := by
      calc
        w * (1 - z * x) = w * (-z) * x + w := by noncomm_ring
        _ = 1 := hw'
    have hwz : w * z = 1 := by
      rwa [hcomplement] at hw_left
    have hw_eq : w = 1 + x := by
      calc
        w = w * 1 := (mul_one w).symm
        _ = w * (z * (1 + x)) := by rw [hz_right]
        _ = w * z * (1 + x) := by rw [mul_assoc]
        _ = 1 * (1 + x) := by rw [hwz]
        _ = 1 + x := one_mul _
    let v : Rˣ :=
      { val := z
        inv := 1 + x
        val_inv := hz_right
        inv_val := by
          rw [← hw_eq]
          exact hwz }
    have hv : v = 1 := hunit v
    have hz_one : z = 1 := by
      have h' := congrArg (fun t : Rˣ => (t : R)) hv
      change z = 1 at h'
      exact h'
    have hxe : x + 1 = 0 + 1 := by
      simpa [hz_one] using hz'
    have hx0 : x = 0 := add_right_cancel hxe
    simpa [hx0]
  · exact bot_le
