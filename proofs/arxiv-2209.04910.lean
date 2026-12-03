import OMAStatements.S_arxiv_2209_04910
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main := by
  intro F _ _ _ hodd
  have key : ∀ q : ℕ, q.Prime → ((q : F) = 0) → Fintype.card F % q = 0 := by
    intro q hq h
    obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 ((CharP.cast_eq_zero_iff F p q).1 h)
    rw [hcard, hpq]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self q n.ne_zero)
  have h2 : (2 : F) ≠ 0 := fun h => by
    have := key 2 Nat.prime_two (by exact_mod_cast h); omega
  have h3ne : ∀ hm : Fintype.card F % 3 ≠ 0, (3 : F) ≠ 0 := fun hm h => by
    have := key 3 Nat.prime_three (by exact_mod_cast h); omega
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  constructor
  · intro hm x hx
    have h3 := h3ne (by omega)
    set y := 3 * x with hy
    have hy2 : y ^ 2 = -3 := by rw [hy]; linear_combination 3 * hx
    set w := (y - 1) / 2 with hw
    have hw2 : w ^ 2 + w + 1 = 0 := by
      rw [hw]; field_simp; linear_combination hy2
    have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw2
    have hw1 : w ≠ 1 := by
      intro h; rw [h] at hw2; apply h3; linear_combination hw2
    have hw0 : w ≠ 0 := by intro h; rw [h] at hw3; norm_num at hw3
    let u : Fˣ := Units.mk0 w hw0
    have hu3 : u ^ 3 = 1 := by ext; simp [u, hw3]
    have hu1 : u ≠ 1 := by intro h; apply hw1; have := congrArg Units.val h; simpa [u] using this
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord : orderOf u = 3 := orderOf_eq_prime hu3 hu1
    have hdvd := orderOf_dvd_card (x := u)
    rw [hord, Fintype.card_units] at hdvd
    omega
  · intro hm
    classical
    have h3 := h3ne (by omega)
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3d : 3 ∣ Fintype.card Fˣ := by rw [Fintype.card_units]; omega
    obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 h3d
    have hω3 : ω ^ 3 = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
    have hω1 : ω ≠ 1 := by intro h; rw [h, orderOf_one] at hω; norm_num at hω
    set w : F := (ω : F) with hwdef
    have hw3 : w ^ 3 = 1 := by rw [hwdef, ← Units.val_pow_eq_pow_val, hω3, Units.val_one]
    have hw1 : w - 1 ≠ 0 := by
      intro h; apply hω1; ext; rw [Units.val_one, ← hwdef]; linear_combination h
    have hq : w ^ 2 + w + 1 = 0 := by
      have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
      exact (mul_eq_zero.1 this).resolve_left hw1
    set y := 2 * w + 1 with hy
    have hy2 : y ^ 2 = -3 := by rw [hy]; linear_combination 4 * hq
    have hy0 : y ≠ 0 := by intro h; rw [h] at hy2; apply h3; linear_combination hy2
    have hfilt : Finset.univ.filter (fun x : F => 3 * x ^ 2 + 1 = 0) = {y / 3, -(y / 3)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have : (3 * x) * (3 * x) = y * y := by linear_combination 3 * hx - hy2
        rcases mul_self_eq_mul_self_iff.1 this with h | h
        · left; field_simp; linear_combination h
        · right; field_simp; linear_combination h
      · rintro (h | h) <;> rw [h] <;> field_simp <;> linear_combination hy2
    rw [hfilt, Finset.card_insert_of_notMem, Finset.card_singleton]
    rw [Finset.mem_singleton]
    intro h
    apply hy0
    have : 2 * (y / 3) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left h2
    field_simp at this
    simpa using this
