import OMAStatements.S_mo_334950

open OMA.S_mo_334950

namespace OMA.RationalQuotientAffine

private def forward (r a b : ℚ) : RationalMod r → RationalMod (a * r) :=
  Quot.lift (fun x => quotientClass (a * r) (a * x + b)) (by
    rintro x y ⟨k, hk⟩
    apply Quot.sound
    exact ⟨k, by rw [hk]; ring⟩)

private def backward (r a b : ℚ) (ha : a ≠ 0) :
    RationalMod (a * r) → RationalMod r :=
  Quot.lift (fun y => quotientClass r ((y - b) / a)) (by
    rintro x y ⟨k, hk⟩
    apply Quot.sound
    refine ⟨k, ?_⟩
    rw [hk]
    field_simp
    ring)

private def affineEquiv (r a b : ℚ) (ha : a ≠ 0) :
    RationalMod r ≃ RationalMod (a * r) where
  toFun := forward r a b
  invFun := backward r a b ha
  left_inv := by
    intro z
    induction z using Quot.inductionOn with
    | _ x =>
      change quotientClass r ((a * x + b - b) / a) = quotientClass r x
      congr 1
      field_simp
      ring
  right_inv := by
    intro z
    induction z using Quot.inductionOn with
    | _ y =>
      change quotientClass (a * r) (a * ((y - b) / a) + b) =
        quotientClass (a * r) y
      congr 1
      field_simp
      ring

private theorem lifts (s : ℚ) (hs : s ≠ 0) (q : ℤ) (hq : 0 < q) (x y : ℚ) :
    modPeriod s x y ↔ ∃! k : ℤ, 0 ≤ k ∧ k < q ∧
      modPeriod ((q : ℚ) * s) x (y + k * s) := by
  constructor
  · rintro ⟨m, hm⟩
    have hdecomp : m % q + q * (m / q) = m := Int.emod_add_mul_ediv m q
    refine ⟨m % q, ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq, ?_⟩, ?_⟩
    · refine ⟨m / q, ?_⟩
      have he : (↑(m % q) : ℚ) + (q : ℚ) * (↑(m / q) : ℚ) = m := by
        exact_mod_cast hdecomp
      rw [hm]
      calc
        y + (m : ℚ) * s = y + ((↑(m % q) : ℚ) + (q : ℚ) * (↑(m / q) : ℚ)) * s := by rw [he]
        _ = y + (↑(m % q) : ℚ) * s + (↑(m / q) : ℚ) * ((q : ℚ) * s) := by ring
    · rintro k ⟨hk0, hkq, j, hj⟩
      have hmul : ((m : ℚ) - ((k : ℚ) + (j : ℚ) * q)) * s = 0 := by
        rw [hm] at hj
        linear_combination hj
      have he : m = k + j * q := by
        have hcast := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs)
        exact_mod_cast hcast
      have hmod : m % q = k := by rw [he, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hk0 hkq]
      exact hmod.symm
  · rintro ⟨k, ⟨_, _, j, hj⟩, _⟩
    exact ⟨k + j * q, by push_cast; rw [hj]; ring⟩

end OMA.RationalQuotientAffine

open OMA.RationalQuotientAffine

theorem OMA.solution : type_of% @OMA.S_mo_334950.main := by
  constructor
  · intro r a b ha
    let e := affineEquiv r a b ha
    exact ⟨e, fun x => rfl, fun f _ => e.tsum_eq f⟩
  · exact lifts
