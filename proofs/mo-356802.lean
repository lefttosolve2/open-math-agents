import OMAStatements.S_mo_356802
import Mathlib

open OMA.S_mo_356802 Finset

namespace OMA.P_mo_356802

lemma abs_le_sq_int (u : ℤ) : |(u : ℝ)| ≤ (u : ℝ) ^ 2 := by
  have h : |u| ≤ u ^ 2 := by
    rw [← Int.natCast_natAbs]; exact Int.natAbs_le_self_sq u
  have : ((|u| : ℤ) : ℝ) ≤ ((u ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
  simpa [Int.cast_abs] using this

lemma pair_bound (u v : ℤ) :
    ((u : ℝ) ^ 2 + (v : ℝ) ^ 2)⁻¹ ≤ 3 / ((|(u : ℝ)| + 1) * (|(v : ℝ)| + 1)) := by
  have hP : 0 < (|(u : ℝ)| + 1) * (|(v : ℝ)| + 1) := by positivity
  by_cases h0 : u = 0 ∧ v = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp
  · have hu := abs_le_sq_int u
    have hv := abs_le_sq_int v
    have hQ : 1 ≤ (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
      rcases not_and_or.1 h0 with h | h
      · have : (1 : ℝ) ≤ |(u : ℝ)| := by
          have := Int.one_le_abs h
          rw [← Int.cast_abs]; exact_mod_cast this
        nlinarith [sq_nonneg (v : ℝ)]
      · have : (1 : ℝ) ≤ |(v : ℝ)| := by
          have := Int.one_le_abs h
          rw [← Int.cast_abs]; exact_mod_cast this
        nlinarith [sq_nonneg (u : ℝ)]
    have hQpos : 0 < (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by linarith
    rw [inv_eq_one_div, div_le_div_iff₀ hQpos hP]
    have h1 : |(u : ℝ)| * |(v : ℝ)| ≤ ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|(u : ℝ)| - |(v : ℝ)|), sq_abs (u : ℝ), sq_abs (v : ℝ)]
    nlinarith [abs_nonneg (u : ℝ), abs_nonneg (v : ℝ)]

lemma line_bound (k m a : ℕ) (hm : 0 < m) :
    ∑ a' ∈ range k, 1 / (|(a : ℝ) - a'| + 1) ≤ 2 * m + k / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpt : ∀ a' ∈ range k, 1 / (|(a : ℝ) - a'| + 1) ≤
      (if a' ∈ Ico (a + 1 - m) (a + m) then (1 : ℝ) else 0) + 1 / m := by
    intro a' _
    split_ifs with h
    · have : 1 / (|(a : ℝ) - a'| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [abs_nonneg ((a : ℝ) - a')]
      have : (0 : ℝ) ≤ 1 / m := by positivity
      linarith
    · have hfar : (m : ℝ) ≤ |(a : ℝ) - a'| := by
        rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at h
        rcases h with h | h
        · have : a' + m ≤ a := by omega
          have : (a' : ℝ) + m ≤ a := by exact_mod_cast this
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (a : ℝ) + m ≤ a' := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith)]; linarith
      rw [zero_add]
      apply one_div_le_one_div_of_le hm'
      linarith
  calc ∑ a' ∈ range k, 1 / (|(a : ℝ) - a'| + 1)
      ≤ ∑ a' ∈ range k, ((if a' ∈ Ico (a + 1 - m) (a + m) then (1 : ℝ) else 0) + 1 / m) :=
        sum_le_sum hpt
    _ = ((range k).filter (fun a' => a' ∈ Ico (a + 1 - m) (a + m))).card + k / m := by
        rw [sum_add_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * m + k / m := by
        have hc : ((range k).filter (fun a' => a' ∈ Ico (a + 1 - m) (a + m))).card ≤ 2 * m := by
          calc _ ≤ (Ico (a + 1 - m) (a + m)).card := card_le_card (fun x hx => (mem_filter.1 hx).2)
            _ ≤ 2 * m := by rw [Nat.card_Ico]; omega
        have : (((range k).filter (fun a' => a' ∈ Ico (a + 1 - m) (a + m))).card : ℝ) ≤ 2 * m := by
          exact_mod_cast hc
        linarith

/-- the grid point -/
noncomputable def gpt (s : ℝ) (q : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) := !₂[s * q.1, s * q.2]

lemma norm_sq_gpt (s : ℝ) (q : ℕ × ℕ) : ‖gpt s q‖ ^ 2 = s ^ 2 * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [gpt, Fin.sum_univ_two]; ring

lemma norm_sq_gpt_sub (s : ℝ) (q q' : ℕ × ℕ) : ‖gpt s q - gpt s q'‖ ^ 2 =
    s ^ 2 * ((((q.1 : ℤ) - q'.1 : ℤ) : ℝ) ^ 2 + (((q.2 : ℤ) - q'.2 : ℤ) : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [gpt, Fin.sum_univ_two]; ring

theorem not_main : ¬ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : Fin N → EuclideanSpace ℝ (Fin 2),
    Function.Injective x → F x ≤ 1 → c * N ≤ confNorm x := by
  rintro ⟨c, hc, N₀, H⟩
  obtain ⟨m, hm1, hmN, hmc⟩ : ∃ m : ℕ, 1 ≤ m ∧ N₀ ≤ m ∧ 9 < c * m := by
    obtain ⟨n, hn⟩ := exists_nat_gt (9 / c)
    refine ⟨n + N₀ + 1, by omega, by omega, ?_⟩
    rw [div_lt_iff₀ hc] at hn
    push_cast; nlinarith
  set k := m ^ 2 with hk
  set N := k * k with hN
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set s : ℝ := 6 / m with hs
  have hs0 : 0 < s := by positivity
  let e : Fin k × Fin k ≃ Fin N := finProdFinEquiv
  let x : Fin N → EuclideanSpace ℝ (Fin 2) := fun i => gpt s (((e.symm i).1 : ℕ), ((e.symm i).2 : ℕ))
  have hNN : N₀ ≤ N := by
    have : m ≤ k := by rw [hk]; nlinarith
    have : k ≤ N := by rw [hN]; nlinarith
    omega
  have hinj : Function.Injective x := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hij
    simp [x, gpt, hs0.ne'] at h0 h1
    apply e.symm.injective
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  -- inner sum bound
  have hinner : ∀ i : Fin N, ∑ j, (‖x i - x j‖ ^ 2)⁻¹ ≤ 27 * (m : ℝ) ^ 2 / s ^ 2 := by
    intro i
    rw [← e.sum_comp]
    set a := ((e.symm i).1 : ℕ)
    set b := ((e.symm i).2 : ℕ)
    have hterm : ∀ q : Fin k × Fin k, (‖x i - x (e q)‖ ^ 2)⁻¹ ≤
        (1 / s ^ 2) * (3 * ((1 / (|(a : ℝ) - (q.1 : ℕ)| + 1)) * (1 / (|(b : ℝ) - (q.2 : ℕ)| + 1)))) := by
      intro q
      simp only [x, Equiv.symm_apply_apply]
      rw [norm_sq_gpt_sub, mul_inv, inv_eq_one_div (s ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := pair_bound ((a : ℤ) - ((q.1 : ℕ) : ℤ)) ((b : ℤ) - ((q.2 : ℕ) : ℤ))
      push_cast at this ⊢
      rw [div_mul_div_comm, mul_div_assoc', mul_one, mul_one]
      exact this
    calc ∑ q, (‖x i - x (e q)‖ ^ 2)⁻¹
        ≤ ∑ q : Fin k × Fin k, (1 / s ^ 2) * (3 * ((1 / (|(a : ℝ) - (q.1 : ℕ)| + 1)) *
            (1 / (|(b : ℝ) - (q.2 : ℕ)| + 1)))) := sum_le_sum (fun q _ => hterm q)
      _ = (1 / s ^ 2) * 3 * ((∑ a' : Fin k, 1 / (|(a : ℝ) - (a' : ℕ)| + 1)) *
            (∑ b' : Fin k, 1 / (|(b : ℝ) - (b' : ℕ)| + 1))) := by
          rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type, sum_mul_sum]; ring
      _ ≤ (1 / s ^ 2) * 3 * ((3 * m) * (3 * m)) := by
          have hl : ∀ a : ℕ, ∑ a' : Fin k, 1 / (|(a : ℝ) - (a' : ℕ)| + 1) ≤ 3 * m := by
            intro a
            rw [Fin.sum_univ_eq_sum_range (fun a' => 1 / (|(a : ℝ) - (a' : ℝ)| + 1)) k]
            have := line_bound k m a (by omega)
            have hkm : (k : ℝ) / m = m := by
              rw [hk]; push_cast; field_simp
            linarith
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul (hl a) (hl b) (sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = 27 * (m : ℝ) ^ 2 / s ^ 2 := by ring
  have hF : F x ≤ 1 := by
    unfold F
    have h1 : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹ ≤ ∑ j, (‖x i - x j‖ ^ 2)⁻¹ :=
      fun i => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have h2 : ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹ ≤
        N * (27 * (m : ℝ) ^ 2 / s ^ 2) := by
      calc _ ≤ ∑ i : Fin N, 27 * (m : ℝ) ^ 2 / s ^ 2 := sum_le_sum (fun i _ => (h1 i).trans (hinner i))
        _ = N * (27 * (m : ℝ) ^ 2 / s ^ 2) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNR : (N : ℝ) = (m : ℝ) ^ 4 := by rw [hN, hk]; push_cast; ring
    have hNpos : (0 : ℝ) < N := by rw [hNR]; positivity
    calc 1 / (N : ℝ) ^ 2 * _ ≤ 1 / (N : ℝ) ^ 2 * (N * (27 * (m : ℝ) ^ 2 / s ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 27 / 36 := by rw [hNR, hs]; field_simp; ring
      _ ≤ 1 := by norm_num
  have hbound := H N hNN x hinj hF
  -- norm bound
  have hsum : ∑ i, ‖x i‖ ^ 2 ≤ N * (s ^ 2 * (2 * (k : ℝ) ^ 2)) := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ i : Fin N, s ^ 2 * (2 * (k : ℝ) ^ 2) := by
          apply sum_le_sum; intro i _
          simp only [x]
          rw [norm_sq_gpt]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have ha : (((e.symm i).1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (e.symm i).1.isLt.le
          have hb : (((e.symm i).2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (e.symm i).2.isLt.le
          have ha0 : (0 : ℝ) ≤ (((e.symm i).1 : ℕ) : ℝ) := by positivity
          have hb0 : (0 : ℝ) ≤ (((e.symm i).2 : ℕ) : ℝ) := by positivity
          nlinarith
      _ = N * (s ^ 2 * (2 * (k : ℝ) ^ 2)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hval : (N : ℝ) * (s ^ 2 * (2 * (k : ℝ) ^ 2)) = 72 * (m : ℝ) ^ 6 := by
    rw [hN, hk, hs]; push_cast; field_simp; ring
  have hcN : 0 < c * N := by
    have : (0 : ℝ) < N := by rw [hN, hk]; positivity
    positivity
  have hlt : confNorm x < c * N := by
    unfold confNorm
    rw [Real.sqrt_lt' hcN]
    have hNR : (N : ℝ) = (m : ℝ) ^ 4 := by rw [hN, hk]; push_cast; ring
    rw [hNR]
    have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
    calc ∑ i, ‖x i‖ ^ 2 ≤ 72 * (m : ℝ) ^ 6 := hsum.trans hval.le
      _ < (c * (m : ℝ) ^ 4) ^ 2 := by
          have : (c * m) ^ 2 > 81 := by nlinarith
          nlinarith
  linarith

end OMA.P_mo_356802

theorem OMA.solution : type_of% @OMA.S_mo_356802.main := OMA.P_mo_356802.not_main
