import OMAStatements.S_oeis_a320410

open OMA.S_oeis_a320410

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320410.main) := by
  rintro ⟨t, hscale, _, hformula⟩
  have small (n : ℕ) (hn : n ≤ 3) : quotientAt t n = 1 := by
    apply hformula
    rintro ⟨k, hk, h⟩
    have hp : 8 ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 3 ≤ k + 2 by omega)
    have hm := Nat.mod_le n (2 ^ (k + 3))
    omega
  have one (n : ℕ) (hn : n ≤ 3) :
      1 ≤ complete t n ∧ complete t n < 2 := by
    have he := small n hn
    unfold quotientAt at he
    exact ⟨by simpa [he] using Int.floor_le (complete t n),
      by have h := Int.lt_floor_add_one (complete t n); rw [he] at h; norm_num at h ⊢; linarith⟩
  have recur (n : ℕ) (hn : n < 3) : complete t n = 1 + (complete t (n + 1))⁻¹ := by
    have h := small n (by omega)
    unfold quotientAt at h
    conv_rhs => rw [complete]
    rw [h]
    norm_num [complete]
  have u3 := one 3 (by decide)
  have u2 := one 2 (by decide)
  have u1 := one 1 (by decide)
  have h32' : 3 / 2 < complete t 2 := by
    rw [recur 2 (by decide)]
    have hi : (1 / 2 : ℝ) < (complete t 3)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by linarith [u3.1])]
      norm_num
      exact u3.2
    linarith
  have h21' : complete t 1 < 5 / 3 := by
    rw [recur 1 (by decide)]
    have hi : (complete t 2)⁻¹ < (2 / 3 : ℝ) := by
      rw [inv_lt_comm₀ (by linarith [u2.1]) (by norm_num)]
      norm_num
      exact h32'
    linarith
  have ht : 8 / 5 < t := by
    change 8 / 5 < complete t 0
    rw [recur 0 (by decide)]
    have hi : (3 / 5 : ℝ) < (complete t 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by linarith [u1.1])]
      norm_num
      exact h21'
    linarith
  have h0 := hscale 0
  have h1 := hscale 1
  rw [small 0 (by decide)] at h0
  rw [small 1 (by decide)] at h1
  unfold quotientAt at h0 h1
  norm_num at h0 h1
  have hsix : (6 : ℝ) ≤ complete (4 * t) 1 := by
    simpa [h1] using Int.floor_le (complete (4 * t) 1)
  have hrepr : complete (4 * t) 1 = (4 * t - 6)⁻¹ := by
    unfold complete
    rw [h0]
    norm_num [complete]
  rw [hrepr, le_inv_comm₀ (by norm_num) (by linarith)] at hsix
  norm_num at hsix
  linarith
