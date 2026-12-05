import OMAStatements.S_mo_326776

namespace OMA.X_mo_326776
open OMA.S_mo_326776

theorem mem_orth_span_singleton {n : ℕ} (u w : Fin n → ℤ) :
    w ∈ orthogonal (Submodule.span ℤ ({u} : Set (Fin n → ℤ))) ↔ u ⬝ᵥ w = 0 := by
  constructor
  · intro h; exact h u (Submodule.subset_span rfl)
  · intro h z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [smul_dotProduct, h, smul_zero]

theorem part2 : ∀ C : ℕ, ∃ L : Submodule ℤ (Fin 2 → ℤ),
      orthogonal L = orthogonal horizontalAxis ∧ L ≠ ⊥ ∧
      ∀ v ∈ L, v ≠ 0 → (C : ℤ)^2 < squaredLength v := by
  intro C
  refine ⟨Submodule.span ℤ {![(C : ℤ) + 1, 0]}, ?_, ?_, ?_⟩
  · ext w
    unfold horizontalAxis
    rw [mem_orth_span_singleton, mem_orth_span_singleton]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [zero_mul, add_zero, one_mul]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · omega
      · exact h
    · intro h; rw [h, mul_zero]
  · rw [Ne, Submodule.span_singleton_eq_bot]
    intro h
    have := congrFun h 0
    simp at this
    omega
  · intro v hv hv0
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have ha : a ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
    have ha2 : 1 ≤ a ^ 2 := by
      rcases lt_trichotomy a 0 with h | h | h
      · nlinarith
      · exact absurd h ha
      · nlinarith
    simp only [squaredLength, Fin.sum_univ_two, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_zero]
    have hC : (0 : ℤ) ≤ C := by positivity
    nlinarith

theorem part1 : ∀ (n r : ℕ), r < n → ∀ (L : Submodule ℤ (Fin n → ℤ)),
      orthogonal (orthogonal L) = L →
      ∀ (B : Fin r → Fin n → ℤ),
        Submodule.span ℤ (Set.range B) = orthogonal L →
        ∃ v ∈ L, v ≠ 0 ∧
          squaredLength v ≤ (n : ℤ) * ((2 * (entrySum B : ℤ) + 1) ^ r)^2 := by
  intro n r hr L hL B hB
  set S : ℕ := entrySum B with hSdef
  set H : ℕ := (2 * S + 1) ^ r with hHdef
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  let s : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ => Finset.range (H + 1))
  let t : Finset (Fin r → ℤ) :=
    Fintype.piFinset (fun _ => Finset.Icc (-((H : ℤ) * S)) ((H : ℤ) * S))
  let f : (Fin n → ℕ) → (Fin r → ℤ) := fun x i => B i ⬝ᵥ (fun j => (x j : ℤ))
  have hScast : (S : ℤ) = ∑ i, ∑ j, |B i j| := by
    rw [hSdef]; unfold entrySum; push_cast [Int.natCast_natAbs]; rfl
  have hrow : ∀ i, ∑ j, |B i j| ≤ (S : ℤ) := by
    intro i; rw [hScast]
    exact Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
      (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ i)
  have hmaps : ∀ x ∈ s, f x ∈ t := by
    intro x hx
    simp only [s, Fintype.mem_piFinset, Finset.mem_range] at hx
    simp only [t, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hb : |B i ⬝ᵥ (fun j => (x j : ℤ))| ≤ (H : ℤ) * S := by
      unfold dotProduct
      calc |∑ j, B i j * (x j : ℤ)| ≤ ∑ j, |B i j * (x j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |B i j| * (H : ℤ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          have h1 : |(x j : ℤ)| ≤ H := by
            rw [abs_of_nonneg (by positivity)]
            have := hx j; exact_mod_cast (by omega : x j ≤ H)
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (H : ℤ) * ∑ j, |B i j| := by rw [Finset.mul_sum]; congr 1; funext j; ring
        _ ≤ (H : ℤ) * S := mul_le_mul_of_nonneg_left (hrow i) (by positivity)
    exact abs_le.mp hb
  have hcard : t.card < s.card := by
    simp only [s, t, Fintype.card_piFinset, Finset.card_range, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have e : ((H : ℤ) * S + 1 - -((H : ℤ) * S)).toNat = 2 * H * S + 1 := by
      rw [show (H : ℤ) * S + 1 - -((H : ℤ) * S) = ((2 * H * S + 1 : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
    rw [e]
    calc (2 * H * S + 1) ^ r ≤ (H * (2 * S + 1)) ^ r := by
          apply Nat.pow_le_pow_left; nlinarith
      _ = H ^ r * H := by rw [mul_pow]
      _ = H ^ (r + 1) := by rw [pow_succ]
      _ < (H + 1) ^ (r + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ (H + 1) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [s, Fintype.mem_piFinset, Finset.mem_range] at hx hy
  refine ⟨fun j => (x j : ℤ) - y j, ?_, ?_, ?_⟩
  · rw [← hL]
    intro w hw
    rw [← hB] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have := congrFun hfxy i
      simp only [f] at this
      have e : (fun j => (x j : ℤ) - y j) = (fun j => (x j : ℤ)) - (fun j => (y j : ℤ)) := rfl
      rw [e, dotProduct_sub, this, sub_self]
    | zero => exact zero_dotProduct _
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  · intro h0
    apply hxy
    funext j
    have := congrFun h0 j
    simp only [Pi.zero_apply] at this
    omega
  · unfold squaredLength
    have hb : ∀ j, ((x j : ℤ) - y j) ^ 2 ≤ ((2 * (S : ℤ) + 1) ^ r) ^ 2 := by
      intro j
      have hHc : ((H : ℕ) : ℤ) = (2 * (S : ℤ) + 1) ^ r := by rw [hHdef]; push_cast; rfl
      rw [← hHc]
      have h1 : x j ≤ H := by have := hx j; omega
      have h2 : y j ≤ H := by have := hy j; omega
      have h1' : (x j : ℤ) ≤ H := by exact_mod_cast h1
      have h2' : (y j : ℤ) ≤ H := by exact_mod_cast h2
      have h3 : (0 : ℤ) ≤ x j := by positivity
      have h4 : (0 : ℤ) ≤ y j := by positivity
      nlinarith
    calc ∑ j, ((x j : ℤ) - y j) ^ 2 ≤ ∑ _j : Fin n, ((2 * (S : ℤ) + 1) ^ r) ^ 2 :=
          Finset.sum_le_sum (fun j _ => hb j)
      _ = (n : ℤ) * ((2 * (S : ℤ) + 1) ^ r) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end OMA.X_mo_326776

theorem OMA.solution : type_of% @OMA.S_mo_326776.main :=
  ⟨OMA.X_mo_326776.part1, OMA.X_mo_326776.part2⟩
