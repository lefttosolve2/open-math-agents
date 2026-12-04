import OMAReductions.R_oeis_a205510_R1

open Finset

private lemma power_in_box {x B : ℕ} (hx : x ≤ B) (hp : IsPrimePow x)
    (hc : ¬ x.Prime) :
    ∃ p e : ℕ, p < B.sqrt + 1 ∧ e < Nat.log 2 B + 1 ∧ p ^ e = x := by
  obtain ⟨p, e, hprime, he, rfl⟩ := (isPrimePow_nat_iff x).mp hp
  have he' : 2 ≤ e := by
    by_contra! h
    have : e = 1 := by omega
    exact hc (by simpa [this] using hprime)
  have hsq := Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hprime.pos he').trans hx)
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hprime.two_le e).trans hx)
  exact ⟨p, e, by omega, by omega, rfl⟩

theorem OMA.solution : OMA.R_oeis_a205510_R1.H2 := by
  classical
  intro N
  let B := 8 * N + 3
  let powers := range (B.sqrt + 1) ×ˢ range (Nat.log 2 B + 1)
  let encode (t : ℕ × ℕ) := t.1 ^ t.2 / 4
  have recover {m c : ℕ} (hm : m ≤ 2 * N) (hsmall : c ≤ 3)
      (hp : IsPrimePow (4 * m + c)) (hc : ¬ (4 * m + c).Prime) :
      m ∈ powers.image encode := by
    have hb : 4 * m + c ≤ B := by dsimp [B]; omega
    obtain ⟨p, e, hp', he', heq⟩ := power_in_box hb hp hc
    refine mem_image.mpr ⟨(p, e), mem_product.mpr ⟨mem_range.mpr hp', mem_range.mpr he'⟩, ?_⟩
    change p ^ e / 4 = m
    rw [heq]
    omega
  calc
    _ ≤ (powers.image encode).card := by
      apply card_le_card
      intro m hm
      obtain ⟨hm, h | h⟩ := mem_filter.mp hm
      · exact recover (mem_Ioc.mp hm).2 (by decide : 1 ≤ 3) h.1 h.2
      · exact recover (mem_Ioc.mp hm).2 le_rfl h.1 h.2
    _ ≤ (B.sqrt + 1) * (Nat.log 2 B + 1) := by
      simpa [powers] using (card_image_le (s := powers) (f := encode))
    _ ≤ _ := by dsimp [B]; rw [mul_assoc]; omega
