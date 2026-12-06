import OMAStatements.S_mse_2014146

-- Direct choice-free proof that every Euclidean domain is a UFD
-- (via well-founded induction on the Euclidean relation and Bezout identity).

open EuclideanDomain in
theorem OMA.solution : type_of% @OMA.S_mse_2014146.main := by
  intro R ed em
  have hmul : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun {a b} ha hb hab => by
    have h := mod_eq_sub_mul_div a a
    rw [← mul_one_sub] at h
    rcases em (1 - a / a = 0) with hq | hq
    · rw [hq, mul_zero] at h
      exact mul_left_not_lt a hb (hab ▸ h ▸ mod_lt a ha)
    · exact mul_left_not_lt a hq (h ▸ mod_lt a ha)
  have hl : IsLeftCancelMulZero R := ⟨fun {a} ha b c hbc => by
    have h : a * (b - c) = 0 := by rw [mul_sub, show a * b = a * c from hbc, sub_self]
    exact sub_eq_zero.mp ((em _).resolve_right (fun hne => hmul ha hne h))⟩
  have hcancel : IsCancelMulZero R :=
    { toIsLeftCancelMulZero := hl
      mul_right_cancel_of_ne_zero := fun {a} ha b c hbc =>
        hl.mul_left_cancel_of_ne_zero ha (by dsimp; rw [mul_comm a b, mul_comm a c]; exact hbc) }
  have hacc : ∀ a : R, a ≠ 0 → ∀ b : R, b ∣ a → Acc (DvdNotUnit (α := R)) b := fun a =>
    (@r_wellFounded R ed).induction (C := fun a => a ≠ 0 → ∀ b : R, b ∣ a → Acc DvdNotUnit b) a
      fun a ih ha b hb => Acc.intro b fun y ⟨hy0, c, hcu, hbc⟩ => by
        have hya : y ∣ a := dvd_trans ⟨c, hbc⟩ hb
        have hym : y ∣ y % a := by
          rw [mod_eq_sub_mul_div]; exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hya _)
        refine ih (y % a) (mod_lt y ha) (fun hm => hcu ?_) y hym
        obtain ⟨d, hd⟩ := dvd_trans hb (⟨y / a, by have h := div_add_mod y a; rw [hm, add_zero] at h; exact h.symm⟩ : a ∣ y)
        exact isUnit_of_dvd_one ⟨d, hl.mul_left_cancel_of_ne_zero hy0
          (show y * 1 = y * (c * d) by rw [mul_one, ← mul_assoc, ← hbc, ← hd])⟩
  have hbez : ∀ a b : R, ∃ g u v : R, g ∣ a ∧ g ∣ b ∧ g = a * u + b * v := fun a =>
    (@r_wellFounded R ed).induction
      (C := fun a => ∀ b : R, ∃ g u v : R, g ∣ a ∧ g ∣ b ∧ g = a * u + b * v) a
      fun a ih b => by
        rcases em (a = 0) with rfl | ha
        · exact ⟨b, 0, 1, dvd_zero _, dvd_rfl, by simp⟩
        obtain ⟨g, u, v, hr, ha', h⟩ := ih (b % a) (mod_lt b ha) a
        exact ⟨g, v - b / a * u, u, ha',
          div_add_mod b a ▸ dvd_add (dvd_mul_of_dvd_left ha' _) hr,
          by rw [h, mod_eq_sub_mul_div]; ring⟩
  let _ : IsCancelMulZero R := hcancel
  refine ⟨⟨⟩, @UniqueFactorizationMonoid.mk R _ hcancel ⟨⟨fun a => ?_⟩⟩ fun {p} => ⟨fun hp => ?_, Prime.irreducible⟩⟩
  · rcases em (a = 0) with rfl | ha
    · exact Acc.intro 0 fun b hb => hacc b hb.1 b dvd_rfl
    · exact hacc a ha a dvd_rfl
  · refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hab => ?_⟩
    obtain ⟨g, u, v, ⟨c, hpc⟩, hga, hg⟩ := hbez p a
    rcases hp.isUnit_or_isUnit hpc with hg' | hc'
    · right
      refine hg'.dvd_mul_left.mp ?_
      rw [hg, add_mul, mul_assoc p u b, mul_right_comm a v b]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hab _)
    · left
      exact dvd_trans (hc'.dvd_mul_right.mp (hpc ▸ dvd_rfl)) hga

