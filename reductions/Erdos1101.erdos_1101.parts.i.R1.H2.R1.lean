import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1

namespace OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R1

open Filter Erdos1101
open scoped Classical

/-- Elementary sieve input. The reciprocal tail bounds the proportion lost
after sieving by a fixed prefix. The finite densities converge to the product. -/
def H1 : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u →
    (∀ i j : ℕ, i ≠ j → Nat.Coprime (u i) (u j)) →
    Summable (fun n : ℕ => 1 / (u n : ℝ)) → (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ ≠ 0 →
    (∀ i : ℕ, 2 ≤ u i) ∧ (ASet u).Infinite ∧
    ∀ q : ℝ, 1 < q → ∀ᶠ n : ℕ in atTop,
      0 < (∏ i ∈ Finset.range n, (1 - 1 / (u i : ℝ))) ∧ (∏ i ∈ Finset.range n, (1 - 1 / (u i : ℝ))) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ ≤ q

/-- Find finite divisibility certificates beating the prefix density prediction
by a fixed factor at arbitrarily large prefix lengths. Only the *start* of
the covered block is constrained by the prefix product. -/
def H2 : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u → (∀ i : ℕ, 2 ≤ u i) →
    (∀ i j : ℕ, i ≠ j → Nat.Coprime (u i) (u j)) →
    Summable (fun n : ℕ => 1 / (u n : ℝ)) →
    ∀ m : ℕ, 2 ≤ m → (∀ᶠ n : ℕ in atTop, u n ≤ n ^ m) →
    ∃ q : ℝ, 1 < q ∧ ∀ N : ℕ, ∃ n b L : ℕ, N ≤ n ∧ 1 ≤ b ∧
      b < (∏ i ∈ Finset.range n, u i) ∧
      q * q * n ≤ (L : ℝ) * (∏ i ∈ Finset.range n, (1 - 1 / (u i : ℝ))) ∧
      ∀ a : ℕ, b < a → a ≤ b + L → ∃ i : ℕ, u i ∣ a

theorem main : H1 → H2 → OMA.R_Erdos1101_erdos_1101_parts_i_R1.H2 := by
  rintro hs hc u ⟨hu, hp, hsum, gap⟩ m hm hpoly
  have hn : (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ ≠ 0 := by
    intro hz
    have ex : ∃ a : ℕ, ∃ j : ℕ, A u j = a := ⟨_, 0, rfl⟩
    let k := Nat.find ex
    obtain ⟨j, hj⟩ := Nat.find_spec ex
    change A u j = k at hj
    obtain ⟨x, hx, hlt⟩ := ((gap 1 one_pos).and (eventually_gt_atTop k)).exists
    have h := hx j (hj.symm ▸ hlt)
    change (A u (j+1) : ℝ) - A u j < _ * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ at h
    rw [hz, mul_zero, sub_neg, hj] at h
    exact (not_lt_of_ge (show k ≤ A u (j+1) from Nat.find_min' ex ⟨j+1, rfl⟩)) (by exact_mod_cast h)
  obtain ⟨hmin, hi, hd⟩ := hs u hu hp hsum hn
  obtain ⟨q, hq, cover⟩ := hc u hu hmin hp hsum m hm hpoly
  let P := fun n : ℕ => ∏ i ∈ Finset.range n, u i
  have hP : StrictMono P := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [P]
    rw [Finset.prod_range_succ]
    exact lt_mul_of_one_lt_right (Finset.prod_pos fun i _ => by have := hmin i; omega) (hmin n)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hd q hq).and
    (hP.tendsto_atTop.eventually (gap (q-1) (by linarith))))
  obtain ⟨n, b, L, hnN, hb, hbP, hL, hcov⟩ := cover N
  obtain ⟨⟨hdp, hds⟩, hg⟩ := hN n hnN
  have ht : t u (P n) = n := by
    change sSup {j | P j ≤ P n} = n
    have hmem : n ∈ {j | P j ≤ P n} := Set.mem_setOf.mpr (le_refl (P n))
    have hub : ∀ j ∈ {j | P j ≤ P n}, j ≤ n := fun j hj => hP.le_iff_le.mp hj
    exact le_antisymm (csSup_le ⟨n, hmem⟩ hub) (le_csSup ⟨n, fun j hj => hub j hj⟩ hmem)
  have ha : StrictMono (A u) := Nat.nth_strictMono (p := fun a => a ∈ ASet u) hi
  have hfirst : 1 ∈ ASet u := fun i h => by
    have := Nat.le_of_dvd one_pos h
    have := hmin i
    omega
  obtain ⟨j, _, hj⟩ := Nat.exists_lt_card_nth_eq (p := fun a => a ∈ ASet u) hfirst
  change A u j = 1 at hj
  have hex : ∃ i : ℕ, b < A u i := ⟨b+1, ha.id_le (b+1)⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, A u k ≤ b ∧ b < A u (k+1) := by
    have hf := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero =>
      rw [he] at hf
      have := ha.monotone (Nat.zero_le j)
      omega
    | succ k =>
      rw [he] at hf
      exact ⟨k, le_of_not_gt (Nat.find_min hex (by omega)), hf⟩
  have hend : b + L < A u (k+1) := by
    by_contra! h
    obtain ⟨i, hi'⟩ := hcov _ hk.2 h
    have hmem : A u (k+1) ∈ ASet u :=
      Nat.nth_mem_of_infinite (p := fun a => a ∈ ASet u) hi _
    exact hmem i hi'
  have hg' := hg k (lt_of_le_of_lt hk.1 hbP)
  rw [ht, show 1 + (q - 1) = q by ring] at hg'
  have hl : (L : ℝ) < q * n * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ :=
    lt_of_le_of_lt (le_sub_iff_add_le.mpr (by exact_mod_cast (show L + A u k ≤ A u (k+1) by omega))) hg'
  apply (not_lt_of_ge hL)
  calc
    _ < q * n * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ * (∏ i ∈ Finset.range n, (1 - 1 / (u i : ℝ))) := mul_lt_mul_of_pos_right hl hdp
    _ = q * n * ((∏ i ∈ Finset.range n, (1 - 1 / (u i : ℝ))) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹) := by ring
    _ ≤ q * n * q := mul_le_mul_of_nonneg_left hds (by exact mul_nonneg (by linarith) (Nat.cast_nonneg n))
    _ = _ := by ring

end OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R1
