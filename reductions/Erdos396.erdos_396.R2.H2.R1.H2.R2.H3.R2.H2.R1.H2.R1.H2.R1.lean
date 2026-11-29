import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R1.H2.R1 of step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R1.H2
-- Credit: @ilgizar-valiullin

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1_H2_R1

open Finset

/-- A fixed positive density of smooth low windows, together with a uniform
comparison of every smooth low set against that dense subfamily. -/
def H1 : Prop :=
  ∀ k L₁ : ℕ, 0 < L₁ → ∀ B : ℕ, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ H : ℕ, ∀ m ≥ H, ∃ J : Finset ℕ,
        J ⊆ range (4 ^ m) ∧
        (∀ t ∈ J, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
        (∀ t ∈ J, ∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i →
            ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)) ∧
        (∀ A : Finset ℕ, A ⊆ range (4 ^ m) →
          (∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) →
          (∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i →
              ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)) →
          A.card ≤ L₁ * J.card) ∧
        4 ^ m ≤ 32 * (k + 1) * J.card

/-- A uniform absolute bound for middle-band failures inside any smooth low
family. This is the pure progression-counting input. -/
def H2 : Prop := by
  classical
  exact ∀ k B M C : ℕ, 2 ≤ B → k < B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → 2 ≤ C →
      ∃ H : ℕ, ∀ m ≥ H, ∀ J : Finset ℕ, J ⊆ range (4 ^ m) →
        (∀ t ∈ J, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) →
        (∀ t ∈ J, ∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i →
            ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)) →
        64 * (k + 1) * (J.filter (fun t =>
          ∃ i ≤ k, ∃ p h : ℕ, p.Prime ∧ B < p ∧ p < 2 ^ (m - m / C) ∧
            p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
            M * (t + 1) = p * h + i + 1 ∧
            ¬ (p ≤ 2 * (((M * (t + 1) - 1) / p) % p) ∨
              p ≤ 2 * ((M * (t + 1) - 1) / p ^ 2)))).card ≤ 4 ^ m

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1.H2 := by
  classical
  intro dense count k
  refine ⟨2, 0, by decide, ?_⟩
  intro B hB₀ hB hk M hM hMprime C hC
  obtain ⟨Hd, hd⟩ := dense k 1 (by decide) B hB hk M hM hMprime
  obtain ⟨Hc, hc⟩ := count k B M C hB hk hM hMprime hC
  refine ⟨max Hd Hc, ?_⟩
  intro m hm
  dsimp only
  let smooth : ℕ → Prop := fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
    p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
  let low : ℕ → Prop := fun t => ∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 →
    ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i →
      ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)
  let middleBad : ℕ → Prop := fun t =>
    ∃ i ≤ k, ∃ p h : ℕ, p.Prime ∧ B < p ∧ p < 2 ^ (m - m / C) ∧
      p ^ 2 ≤ M * (t + 1) - 1 ∧ M * (t + 1) - 1 < p ^ 3 ∧
      M * (t + 1) = p * h + i + 1 ∧
      ¬ (p ≤ 2 * (((M * (t + 1) - 1) / p) % p) ∨
        p ≤ 2 * ((M * (t + 1) - 1) / p ^ 2))
  obtain ⟨J, hJrange, hJsmooth, hJlow, hdom, hdensity⟩ := hd m (by omega)
  let Bad := J.filter middleBad
  have hBadJ : Bad ⊆ J := filter_subset _ _
  have hBadrange : Bad ⊆ range (4 ^ m) := hBadJ.trans hJrange
  have hcount : 64 * (k + 1) * Bad.card ≤ 4 ^ m := by
    simpa [Bad, middleBad, Finset.filter_filter] using
      hc m (by omega) Bad hBadrange
        (fun t ht => hJsmooth t (hBadJ ht)) (fun t ht => hJlow t (hBadJ ht))
  have htwobad : 2 * Bad.card ≤ J.card := by
    apply Nat.le_of_mul_le_mul_left (c := 32 * (k + 1)) _ (by positivity)
    calc
      32 * (k + 1) * (2 * Bad.card) = 64 * (k + 1) * Bad.card := by ring
      _ ≤ 4 ^ m := hcount
      _ ≤ 32 * (k + 1) * J.card := hdensity
  let I := J \ Bad
  have hIJ : I ⊆ J := sdiff_subset
  have hIrange : I ⊆ range (4 ^ m) := hIJ.trans hJrange
  have hIsmooth : ∀ t ∈ I, smooth t := fun t ht => hJsmooth t (hIJ ht)
  have hIlow : ∀ t ∈ I, low t := fun t ht => hJlow t (hIJ ht)
  have hImiddle : ∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) →
      p ^ 2 ≤ M * (t + 1) - 1 → M * (t + 1) - 1 < p ^ 3 → ∀ i ≤ k,
      p ∣ M * (t + 1) - 1 - i →
        p ≤ 2 * (((M * (t + 1) - 1) / p) % p) ∨
        p ≤ 2 * ((M * (t + 1) - 1) / p ^ 2) := by
    intro t ht p hp hBp hcut hsquared hcubed i hi hdvd
    by_contra hfail
    have hin : i ≤ M * (t + 1) - 1 := by
      have hi2 : i ≤ p ^ 2 := by have := hp.two_le; nlinarith
      exact hi2.trans hsquared
    obtain ⟨h, hh⟩ := hdvd
    have hn : M * (t + 1) - 1 = p * h + i := by
      calc
        M * (t + 1) - 1 = (M * (t + 1) - 1 - i) + i := (Nat.sub_add_cancel hin).symm
        _ = p * h + i := by rw [hh]
    have heq : M * (t + 1) = p * h + i + 1 := by
      calc
        M * (t + 1) = (M * (t + 1) - 1) + 1 :=
          (Nat.sub_add_cancel (Nat.succ_le_of_lt
            (Nat.mul_pos (by omega : 0 < M) (Nat.succ_pos t)))).symm
        _ = (p * h + i) + 1 := by rw [hn]
        _ = p * h + i + 1 := by ac_rfl
    have hbad : middleBad t :=
      ⟨i, hi, p, h, hp, hBp, hcut, hsquared, hcubed, heq, hfail⟩
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hIJ ht, hbad⟩)
  have hcards : I.card + Bad.card = J.card := card_sdiff_add_card_eq_card hBadJ
  have hJtwo : J.card ≤ 2 * I.card := by omega
  refine ⟨I, hIrange, hIsmooth, hIlow, hImiddle, ?_⟩
  intro A hArange hAsmooth hAlow
  calc
    A.card ≤ 1 * J.card := hdom A hArange hAsmooth hAlow
    _ ≤ 1 * (2 * I.card) := Nat.mul_le_mul_left _ hJtwo
    _ = 2 * I.card := by ring

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1_H2_R1
