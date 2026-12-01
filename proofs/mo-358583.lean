import OMAStatements.S_mo_358583

private lemma square_mod_twenty_four (r : ℕ) (hr : r < 24)
    (h₂ : r % 2 ≠ 0) (h₃ : r % 3 ≠ 0) : r ^ 2 % 24 = 1 := by
  interval_cases r <;> norm_num at *

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp hp5
  dsimp only
  let r := p % 24
  let x := (p ^ 2 - 1) / 24 - p * (p / 24)
  change 1 ≤ x ∧ x ≤ p - 1 ∧ p ∣ 24 * x + 1 ∧
    ∀ y : ℕ, 1 ≤ y → y < x → ¬ p ∣ 24 * y + 1
  have h₂ : ¬ 2 ∣ p := fun h => by
    have := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h
    omega
  have h₃ : ¬ 3 ∣ p := fun h => by
    have := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
    omega
  have hr₂ : r % 2 ≠ 0 := by
    change (p % 24) % 2 ≠ 0
    rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 24)]
    exact fun h => h₂ (Nat.dvd_of_mod_eq_zero h)
  have hr₃ : r % 3 ≠ 0 := by
    change (p % 24) % 3 ≠ 0
    rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)]
    exact fun h => h₃ (Nat.dvd_of_mod_eq_zero h)
  have hr : r < 24 := Nat.mod_lt p (by decide)
  have hrpos : 1 ≤ r := by
    by_contra! h
    interval_cases r
    exact hr₂ rfl
  have hsq : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    exact square_mod_twenty_four r hr hr₂ hr₃
  have hdiv : 1 + 24 * (p ^ 2 / 24) = p ^ 2 := by
    rw [← hsq]
    exact Nat.mod_add_div (p ^ 2) 24
  have hquot : (p ^ 2 - 1) / 24 = p ^ 2 / 24 := by
    omega
  have hsplit : p ^ 2 = p * r + 24 * (p * (p / 24)) := by
    calc
      p ^ 2 = p * (r + 24 * (p / 24)) := by rw [Nat.mod_add_div]; ring
      _ = _ := by ring
  have hlower : p ≤ p * r := by simpa using Nat.mul_le_mul_left p hrpos
  have hupper : p * r ≤ p * 23 := Nat.mul_le_mul_left p (by omega)
  have hmul : 24 * x + 1 = p * r := by
    dsimp only [x]
    rw [hquot]
    omega
  have hxpos : 1 ≤ x := by omega
  have hxlt : x < p := by omega
  have hxdvd : p ∣ 24 * x + 1 := ⟨r, hmul⟩
  refine ⟨hxpos, by omega, hxdvd, ?_⟩
  intro y hy hyx hydvd
  have hn24 : ¬ p ∣ 24 := by
    rw [show 24 = 2 * (2 * (2 * 3)) by decide]
    simp only [hp.dvd_mul, Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p),
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p), or_self, not_false_eq_true]
  have hdiff : p ∣ 24 * (x - y) := by
    rw [Nat.mul_sub]
    have h := Nat.dvd_sub hxdvd hydvd
    simpa only [Nat.add_sub_add_right] using h
  have hd : p ∣ x - y := (hp.dvd_mul.mp hdiff).resolve_left hn24
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
