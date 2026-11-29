import OMAReductions.R_Erdos724_erdos_724_R1

/-! Proof of H1 for Erdos724.erdos_724.R1. -/

open Filter

private lemma not_self_orthogonal {n : ℕ} (hn : 2 ≤ n) (L : LatinSquare n) :
    ¬ Erdos724.IsOrthogonal L L := by
  intro hinj
  let f : Fin n × Fin n → Fin n := fun p => L.mat p.1 p.2
  have hf_inj : Function.Injective f := by
    intro p q hpq
    exact hinj (Prod.ext hpq hpq)
  have hcard : Fintype.card (Fin n × Fin n) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  nlinarith

theorem OMA.solution : OMA.R_Erdos724_erdos_724_R1.H1 := by
  rintro ⟨C, N₀, hC1, hmain⟩
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / (C : ℝ), by positivity, Filter.eventually_atTop.mpr ⟨max N₀ 2, fun n hn => ?_⟩⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨t, ht_sq, L, hrow, hcol, horth⟩ := hmain n hnN₀
  let sqs : Fin t → LatinSquare n := fun a =>
    ⟨Matrix.of (L a), hrow a, hcol a⟩
  have hsqs_inj : Function.Injective sqs := by
    intro a b hab
    by_contra hne
    have hor : Erdos724.IsOrthogonal (sqs a) (sqs b) := horth a b hne
    rw [hab] at hor
    exact not_self_orthogonal hn2 (sqs b) hor
  classical
  let S : Finset (LatinSquare n) := Finset.univ.image sqs
  have hScard : S.card = t := by
    rw [Finset.card_image_of_injective _ hsqs_inj, Finset.card_fin]
  have hSpair : (S : Set (LatinSquare n)).Pairwise Erdos724.IsOrthogonal := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, -, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg sqs h)
    exact horth a b hab
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset (LatinSquare n), S.card = k ∧
      (S : Set (LatinSquare n)).Pairwise Erdos724.IsOrthogonal} := by
    refine ⟨Fintype.card (LatinSquare n), ?_⟩
    rintro k ⟨S', rfl, -⟩
    exact Finset.card_le_univ S'
  have ht_le : t ≤ Erdos724.maxMOLS n := le_csSup hbdd ⟨S, hScard, hSpair⟩
  have hsq_m : n ≤ C ^ 2 * (Erdos724.maxMOLS n) ^ 2 :=
    le_trans ht_sq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_le 2))
  have hsq_r : (n : ℝ) ≤ ((C : ℝ) * (Erdos724.maxMOLS n : ℝ)) ^ 2 := by
    have : (n : ℝ) ≤ ((C ^ 2 * (Erdos724.maxMOLS n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsq_m
    push_cast at this
    linarith
  have hsqrt : Real.sqrt (n : ℝ) ≤ (C : ℝ) * (Erdos724.maxMOLS n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (C : ℝ) * (Erdos724.maxMOLS n : ℝ))]
    exact Real.sqrt_le_sqrt hsq_r
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hC_pos]
  linarith
