import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H2_R3

private def residueColor (a : ZMod 12) : Fin 3 :=
  ![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2] ⟨a.val, ZMod.val_lt a⟩

private theorem residueColor_progression : ∀ a t : ZMod 12,
    residueColor a = residueColor (a + t) →
    residueColor (a + t) = residueColor (a + 2 * t) → t = 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H2_R3.H2 := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ => 0, fun a t _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    -- The low base-12 digit supplies the low ternary color digit.
    let digit (a : ℕ) := residueColor (a : ZMod 12)
    let pack (a : ℕ) : Fin (3 ^ (k + 1)) :=
      ⟨(digit a).val + 3 * (c (a / 12)).val, by
        have hd := (digit a).isLt
        have hq := (c (a / 12)).isLt
        rw [pow_succ]
        omega⟩
    have unpack {a b : ℕ} (h : pack a = pack b) :
        digit a = digit b ∧ c (a / 12) = c (b / 12) := by
      have hh : (digit a).val + 3 * (c (a / 12)).val =
          (digit b).val + 3 * (c (b / 12)).val := congrArg Fin.val h
      have ha := (digit a).isLt
      have hb := (digit b).isLt
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    refine ⟨pack, ?_⟩
    intro a t h₁ h₂
    obtain ⟨hd₁, hq₁⟩ := unpack h₁
    obtain ⟨hd₂, hq₂⟩ := unpack h₂
    have hzero : (t : ZMod 12) = 0 := residueColor_progression (a : ZMod 12) (t : ZMod 12)
      (by simpa only [digit, Nat.cast_add] using hd₁)
      (by simpa only [digit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd₂)
    obtain ⟨u, rfl⟩ := (ZMod.natCast_eq_zero_iff t 12).mp hzero
    have hdiv₁ : (a + 12 * u) / 12 = a / 12 + u := by omega
    have hdiv₂ : (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u := by omega
    rw [hdiv₁] at hq₁ hq₂
    rw [hdiv₂] at hq₂
    have hu : 12 ^ k ∣ u := hc (a / 12) u hq₁ hq₂
    simpa only [pow_succ, Nat.mul_comm (12 ^ k) 12] using Nat.mul_dvd_mul_left 12 hu
