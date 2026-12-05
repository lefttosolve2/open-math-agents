import OMAStatements.S_oeis_a131012

open OMA.S_oeis_a131012

private theorem digits_mono (l : List ℕ) {x y : ℕ} (h : x ≤ y) :
    Nat.ofDigits x l ≤ Nat.ofDigits y l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [Nat.ofDigits_cons]
    exact Nat.add_le_add_left (Nat.mul_le_mul h ih) a

private theorem leading_bound {b : ℕ} (hb : 10 ≤ b) (l : List ℕ)
    (hd : ∀ d ∈ l, d < 10) : Nat.ofDigits b l < 10 * b^(l.length - 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hd a (by simp)
    cases l with
    | nil => simpa using ha
    | cons x xs =>
      have ht : Nat.ofDigits b (x :: xs) + 1 ≤ 10 * b^xs.length := by
        apply Nat.succ_le_of_lt
        apply ih
        intro d hm
        exact hd d (by simp [hm])
      have h := Nat.mul_le_mul_left b ht
      simp only [Nat.ofDigits_cons, List.length_cons, Nat.add_sub_cancel,
        pow_succ, Nat.mul_add, Nat.mul_one] at *
      nlinarith

private theorem read_lower {b x k : ℕ} (hb : 10 ≤ b) (hx : 10^k ≤ x) :
    b^k ≤ readDecimal b x := by
  have hx0 : x ≠ 0 := ne_of_gt ((Nat.pow_pos (by decide : 0 < 10)).trans_le hx)
  have hnon := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hx0
  have hlast := Nat.getLast_digit_ne_zero 10 hx0
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  have hh := Nat.pow_length_le_mul_ofDigits (b := c) hnon hlast
  have hk := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).2 hx
  have hp : (c+2)^(k+1) ≤ (c+2)^(Nat.digits 10 x).length :=
    Nat.pow_le_pow_right (by omega) (by omega)
  unfold readDecimal
  rw [pow_succ, mul_comm] at hp
  exact Nat.le_of_mul_le_mul_left (hp.trans hh) (by omega)

private theorem left_base (n : ℕ) : 10 ≤ descendingLeft n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 10 ≤ readDecimal (descendingLeft n) (n + 11)
    have h := digits_mono (Nat.digits 10 (n + 11)) ih
    rw [Nat.ofDigits_digits] at h
    exact (by omega : 10 ≤ n + 11).trans h

private theorem separates (i : ℕ) :
    ∃ k : ℕ, descendingLeft (19+i) < 10^k ∧ 10^(k+3) ≤ descendingRight (19+i) := by
  induction i with
  | zero => exact ⟨10, by decide, by decide⟩
  | succ i ih =>
    obtain ⟨k, ha, hb⟩ := ih
    let m := 19+i+11
    let d := Nat.log 10 m
    have hm : 30 ≤ m := by dsimp [m]; omega
    have hd : 0 < d := Nat.log_pos (by decide) (by omega)
    have hlen : (Nat.digits 10 m).length = d+1 :=
      Nat.length_digits 10 m (by decide) (by omega)
    refine ⟨d*k+1, ?_, ?_⟩
    · change readDecimal (descendingLeft (19+i)) m < 10^(d*k+1)
      have hu := leading_bound (left_base (19+i)) (Nat.digits 10 m)
        (fun _ hx => Nat.digits_lt_base (by decide) hx)
      rw [hlen, Nat.add_sub_cancel] at hu
      unfold readDecimal
      refine hu.trans_le ?_
      rw [pow_succ', Nat.mul_comm d k, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha.le d)
    · change 10^(d*k+1+3) ≤ readDecimal m (descendingRight (19+i))
      refine le_trans ?_ (read_lower (by omega) hb)
      by_cases htwo : 2 ≤ d
      · have hp : 10^d ≤ m := Nat.pow_log_le_self _ (by omega)
        calc
          10^(d*k+1+3) ≤ 10^(d*(k+3)) := Nat.pow_le_pow_right (by decide) (by
            rw [Nat.mul_add]
            omega)
          _ = (10^d)^(k+3) := pow_mul 10 d (k+3)
          _ ≤ m^(k+3) := Nat.pow_le_pow_left hp _
      · have he : d = 1 := by omega
        have hthree : 10 ≤ 3^(k+3) :=
          (by decide : 10 ≤ 3^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc
          10^(d*k+1+3) = 10^(k+3) * 10 := by
            rw [he, one_mul, ← pow_succ]
          _ ≤ 10^(k+3) * 3^(k+3) := Nat.mul_le_mul_left _ hthree
          _ = 30^(k+3) := by rw [← mul_pow]; rfl
          _ ≤ m^(k+3) := Nat.pow_le_pow_left hm _

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131012.main) := by
  rintro ⟨N, h⟩
  obtain ⟨k, ha, hb⟩ := separates N
  have hp : 10^k ≤ 10^(k+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt := ha.trans_le (hp.trans hb)
  have hge := h (19+N) (by omega)
  omega
