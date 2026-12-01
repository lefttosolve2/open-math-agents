import OMAStatements.S_mo_326776
import Mathlib

open OMA.S_mo_326776 Matrix

lemma siegel_box {n r : ℕ} (h : r < n) (B : Fin r → Fin n → ℤ) (S : ℕ)
    (hS : ∀ i, ∑ j, |B i j| ≤ (S:ℤ)) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i, B i ⬝ᵥ v = 0) ∧ ∀ j, |v j| ≤ (((2*S+1)^r : ℕ) : ℤ) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (2*S+1)^r := ⟨_, rfl⟩
  rw [← hM]
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact Nat.one_le_pow _ _ (by omega)
  let lo : Fin r → ℤ := fun i => ∑ j, min (B i j * M) 0
  let hi : Fin r → ℤ := fun i => ∑ j, max (B i j * M) 0
  have hc : (Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)).card <
      (Fintype.piFinset fun _ : Fin n => Finset.Icc (0:ℤ) M).card := by
    have h1 : ∀ i, (Finset.Icc (lo i) (hi i)).card ≤ (S+1)*M := by
      intro i
      have h2 : hi i - lo i = (∑ j, |B i j|) * M := by
        simp only [hi, lo]
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [max_sub_min_eq_abs, zero_sub, abs_neg, abs_mul, Nat.abs_cast]
      have h3 := mul_le_mul_of_nonneg_right (hS i) (Int.natCast_nonneg M)
      have h4 : (1:ℤ) ≤ M := by exact_mod_cast hM1
      rw [Int.card_Icc, Int.toNat_le]
      push_cast
      linarith
    have h5 : (Finset.Icc (0:ℤ) M).card = M+1 := by
      rw [Int.card_Icc]
      omega
    rw [Fintype.card_piFinset, Fintype.card_piFinset]
    calc ∏ i, (Finset.Icc (lo i) (hi i)).card
        ≤ ∏ _i : Fin r, (S+1)*M := Finset.prod_le_prod' fun i _ => h1 i
      _ = (S+1)^r * M^r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      _ ≤ M * M^r := Nat.mul_le_mul (by
          rw [hM]
          exact Nat.pow_le_pow_left (by omega) r) le_rfl
      _ = M^(r+1) := by rw [pow_succ']
      _ < (M+1)^(r+1) := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ (M+1)^n := Nat.pow_le_pow_right (by omega) h
      _ = _ := by rw [Finset.prod_const, h5, Finset.card_univ, Fintype.card_fin]
  have hf : ∀ x ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc (0:ℤ) M),
      (fun i => B i ⬝ᵥ x) ∈ Fintype.piFinset fun i => Finset.Icc (lo i) (hi i) := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    have key : ∀ j, min (B i j * M) 0 ≤ B i j * x j ∧ B i j * x j ≤ max (B i j * M) 0 := by
      intro j
      obtain ⟨h0, h1⟩ := Finset.mem_Icc.1 (hx j)
      rcases le_total 0 (B i j) with hb | hb
      · exact ⟨(min_le_right _ _).trans (mul_nonneg hb h0),
          (mul_le_mul_of_nonneg_left h1 hb).trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_left h1 hb),
          (mul_nonpos_of_nonpos_of_nonneg hb h0).trans (le_max_right _ _)⟩
    exact Finset.mem_Icc.2 ⟨Finset.sum_le_sum fun j _ => (key j).1,
      Finset.sum_le_sum fun j _ => (key j).2⟩
  obtain ⟨x, hx, y, hy, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := fun x i => B i ⬝ᵥ x) hf
  refine ⟨x - y, sub_ne_zero.2 hne, fun i => ?_, fun j => ?_⟩
  · rw [dotProduct_sub, sub_eq_zero]
    exact congrFun he i
  · rw [Fintype.mem_piFinset] at hx hy
    have a := Finset.mem_Icc.1 (hx j)
    have b := Finset.mem_Icc.1 (hy j)
    rw [Pi.sub_apply]
    exact abs_le.2 ⟨by omega, by omega⟩

lemma orth_axis (a : ℤ) (ha : a ≠ 0) (v : Fin 2 → ℤ) :
    v ∈ orthogonal (Submodule.span ℤ ({![a, 0]} : Set (Fin 2 → ℤ))) ↔ v 0 = 0 := by
  constructor
  · intro h
    have := (show ∀ w ∈ Submodule.span ℤ ({![a, 0]} : Set (Fin 2 → ℤ)), w ⬝ᵥ v = 0 from h)
      _ (Submodule.mem_span_singleton_self _)
    simp [vec2_dotProduct, ha] at this
    exact this
  · intro h
    show ∀ w ∈ Submodule.span ℤ ({![a, 0]} : Set (Fin 2 → ℤ)), w ⬝ᵥ v = 0
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp
    exact Or.inr h

theorem OMA.solution : type_of% @OMA.S_mo_326776.main := by
  refine ⟨fun n r h L hL B hB => ?_, fun C => ?_⟩
  · have hS : ∀ i, ∑ j, |B i j| ≤ (entrySum B : ℤ) := by
      intro i
      rw [entrySum]
      simp only [Nat.cast_sum, Int.natCast_natAbs]
      exact Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    obtain ⟨v, hv0, hv, hb⟩ := siegel_box h B (entrySum B) hS
    refine ⟨v, ?_, hv0, ?_⟩
    · rw [← hL]
      show ∀ w ∈ orthogonal L, w ⬝ᵥ v = 0
      intro w hw
      rw [← hB] at hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hv i
      | zero => exact zero_dotProduct _
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
    · unfold squaredLength
      calc ∑ j, (v j)^2 ≤ ∑ _j : Fin n, ((2 * (entrySum B : ℤ) + 1) ^ r)^2 :=
            Finset.sum_le_sum fun j _ => by
              have := hb j
              push_cast at this
              exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
        _ = _ := by simp
  · refine ⟨Submodule.span ℤ ({![(C:ℤ)+1, 0]} : Set (Fin 2 → ℤ)), ?_, ?_, ?_⟩
    · ext v
      rw [horizontalAxis, orth_axis _ (by omega), orth_axis 1 one_ne_zero]
    · rw [Ne, Submodule.span_singleton_eq_bot]
      intro h
      have : (C:ℤ)+1 = 0 := congrFun h 0
      omega
    · intro v hv hv0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have hc : c ≠ 0 := fun h => hv0 (by rw [h, zero_smul])
      have h0 : 0 < c^2 := by positivity
      have h1 : 1 ≤ c^2 := by omega
      have e : squaredLength (c • ![(C:ℤ)+1, 0]) = c^2 * ((C:ℤ)+1)^2 := by
        simp [squaredLength, Fin.sum_univ_two, mul_pow]
      rw [e]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((C:ℤ)+1))
      have h3 : (0:ℤ) ≤ C := Int.natCast_nonneg C
      nlinarith
