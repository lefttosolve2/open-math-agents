import OMAStatements.S_mo_326776
import Mathlib

/-!
Part 1 (Siegel-type pigeonhole): let `s` be the entry sum of `B` and `H = (2s+1)^r`. The map
`t ↦ (B i ⬝ᵥ t)_i` on `{0..H}^n` lands in the box `[-sH, sH]^r`, which has
`(2sH+1)^r ≤ H^(r+1) < (H+1)^n` points, so two vectors collide; their difference `v` is
nonzero, has entries in `[-H, H]`, and is orthogonal to every `B i`, hence to the span
`orthogonal L`, hence lies in `orthogonal (orthogonal L) = L`.
Part 2: `L = span {(C+1, 0)}` has the same orthogonal as the horizontal axis (the vectors with
first coordinate `0`), and every nonzero vector of it is `k (C+1, 0)` with `k ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_326776.main := by
  refine ⟨?_, ?_⟩
  · intro n r hr L hL B hB
    obtain ⟨s, hs⟩ : ∃ s, s = OMA.S_mo_326776.entrySum B := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = (2 * s + 1) ^ r := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = s * H := ⟨_, rfl⟩
    have hH1 : 1 ≤ H := by rw [hH]; exact Nat.one_le_pow _ _ (by omega)
    have hs' : (s : ℤ) = ∑ i, ∑ j, |B i j| := by
      simp only [hs, OMA.S_mo_326776.entrySum, Nat.cast_sum, Int.natCast_natAbs]
    have hrow : ∀ i, ∑ j, |B i j| ≤ (s : ℤ) := fun i => by
      rw [hs']
      exact Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (B i j)) (Finset.mem_univ i)
    let vec : (Fin n → Fin (H + 1)) → Fin n → ℤ := fun t j => ((t j : ℕ) : ℤ)
    have hvec : ∀ t j, 0 ≤ vec t j ∧ vec t j ≤ H := fun t j =>
      ⟨Int.natCast_nonneg _, by
        show ((t j : ℕ) : ℤ) ≤ H
        exact_mod_cast Nat.lt_succ_iff.1 (t j).isLt⟩
    let φ : (Fin n → Fin (H + 1)) → Fin r → ℤ := fun t i => B i ⬝ᵥ vec t
    let T : Finset (Fin r → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M
    have hmaps : Set.MapsTo φ (Finset.univ : Finset (Fin n → Fin (H + 1))) T := by
      intro t _
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc, ← abs_le]
      calc |B i ⬝ᵥ vec t| = |∑ j, B i j * vec t j| := rfl
        _ ≤ ∑ j, |B i j * vec t j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |B i j| * (H : ℤ) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_nonneg (hvec t j).1]
            exact mul_le_mul_of_nonneg_left (hvec t j).2 (abs_nonneg _)
        _ = (∑ j, |B i j|) * H := (Finset.sum_mul _ _ _).symm
        _ ≤ (s : ℤ) * H := mul_le_mul_of_nonneg_right (hrow i) (Int.natCast_nonneg _)
        _ = M := by rw [hM, Nat.cast_mul]
    have hcard : T.card < (Finset.univ : Finset (Fin n → Fin (H + 1))).card := by
      have h1 : T.card = (2 * M + 1) ^ r := by
        simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1
        omega
      have h2 : (Finset.univ : Finset (Fin n → Fin (H + 1))).card = (H + 1) ^ n := by
        simp
      rw [h1, h2]
      calc (2 * M + 1) ^ r ≤ (H * (2 * s + 1)) ^ r :=
            Nat.pow_le_pow_left (by rw [hM]; nlinarith) r
        _ = H ^ (r + 1) := by rw [mul_pow, ← hH, pow_succ]
        _ < (H + 1) ^ (r + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self H) (by omega)
        _ ≤ (H + 1) ^ n := Nat.pow_le_pow_right (by omega) hr
    obtain ⟨t, -, t', -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    refine ⟨vec t - vec t', ?_, ?_, ?_⟩
    · rw [← hL]
      show ∀ w ∈ OMA.S_mo_326776.orthogonal L, w ⬝ᵥ (vec t - vec t') = 0
      intro w hw
      rw [← hB] at hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [dotProduct_sub, sub_eq_zero]
        exact congrFun heq i
      | zero => exact zero_dotProduct _
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
    · intro hv
      apply hne
      funext j
      have h : ((t j : ℕ) : ℤ) = ((t' j : ℕ) : ℤ) := congrFun (sub_eq_zero.1 hv) j
      exact Fin.ext (by exact_mod_cast h)
    · have hHz : (2 * (OMA.S_mo_326776.entrySum B : ℤ) + 1) ^ r = (H : ℤ) := by
        rw [hH, ← hs]
        norm_cast
      rw [hHz]
      calc OMA.S_mo_326776.squaredLength (vec t - vec t') = ∑ j, (vec t j - vec t' j) ^ 2 := rfl
        _ ≤ ∑ _j : Fin n, (H : ℤ) ^ 2 := Finset.sum_le_sum fun j _ => by
            have a := hvec t j
            have b := hvec t' j
            exact sq_le_sq' (by linarith) (by linarith)
        _ = n * (H : ℤ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro C
    have key : ∀ c : ℤ, c ≠ 0 → ∀ v : Fin 2 → ℤ,
        v ∈ OMA.S_mo_326776.orthogonal (Submodule.span ℤ {![c, 0]}) ↔ v 0 = 0 := by
      intro c hc v
      constructor
      · intro h
        have h1 : ![c, 0] ⬝ᵥ v = 0 := h ![c, 0] (Submodule.subset_span rfl)
        simpa [dotProduct, Fin.sum_univ_two, hc] using h1
      · intro h0 w hw
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨k, rfl⟩ := hw
        simp [dotProduct, Fin.sum_univ_two, h0]
    refine ⟨Submodule.span ℤ {![(C : ℤ) + 1, 0]}, ?_, ?_, ?_⟩
    · ext v
      rw [key ((C : ℤ) + 1) (by omega) v, OMA.S_mo_326776.horizontalAxis, key 1 one_ne_zero v]
    · intro h
      have hm : ![(C : ℤ) + 1, 0] ∈ Submodule.span ℤ {![(C : ℤ) + 1, 0]} :=
        Submodule.subset_span rfl
      rw [h, Submodule.mem_bot] at hm
      have h2 : (C : ℤ) + 1 = 0 := congrFun hm 0
      omega
    · intro v hv hne
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have hk : k ≠ 0 := by
        rintro rfl
        exact hne (zero_smul _ _)
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk
      simp [OMA.S_mo_326776.squaredLength, Fin.sum_univ_two]
      have hk2 : 1 ≤ k ^ 2 := by nlinarith [sq_abs k]
      nlinarith [mul_le_mul_of_nonneg_right hk2 (sq_nonneg ((C : ℤ) + 1)), Int.natCast_nonneg C]
