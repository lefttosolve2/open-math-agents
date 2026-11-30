import OMAStatements.S_arxiv_2003_10940

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10940.main := by
  intro θ ε s hθ hθ₁ hε hs
  let t : ℝ := 2^(-s)
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  let T : ℝ := 1 + max ((1-θ)/θ) ((1-θ)/ε)
  have hT : 0 < T := by
    have : 0 < (1-θ)/θ := div_pos (by linarith) hθ
    dsimp [T]
    linarith [le_max_left ((1-θ)/θ) ((1-θ)/ε)]
  obtain ⟨M, hM⟩ := exists_nat_gt (T/t)
  have htM : T < (M : ℝ)*t := (div_lt_iff₀ ht).mp hM
  have hMn : 0 < M := by
    by_contra! h
    have he : M = 0 := by omega
    simp [he] at htM
    linarith
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hMn
  let q : ℝ := (2 : ℝ)^(-s/(M : ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hM')
  have hp : q^M = t := by
    dsimp [q, t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [div_mul_cancel₀ _ hM'.ne']
  let S : ℝ := ∑ j ∈ range M, q^j
  have hS : T < S := htM.trans_le (by
    calc
      _ = ∑ _j ∈ range M, t := by simp
      _ ≤ S := sum_le_sum fun j hj => by
        rw [← hp]
        rw [← Real.rpow_natCast q M, ← Real.rpow_natCast q j]
        exact Real.rpow_le_rpow_of_exponent_ge hq hq₁.le
          (by exact_mod_cast Nat.le_of_lt (mem_range.mp hj)))
  have hleft : (1-θ)/θ < S-1 := by
    dsimp [T] at hS
    linarith [le_max_left ((1-θ)/θ) ((1-θ)/ε)]
  have hright : (1-θ)/ε < S-1 := by
    dsimp [T] at hS
    linarith [le_max_right ((1-θ)/θ) ((1-θ)/ε)]
  have hS' : 1 < S := by linarith [div_pos (sub_pos.mpr hθ₁) hθ]
  let γ := (1-θ)/(S-1)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hθ₁) (sub_pos.mpr hS')
  have less {x : ℝ} (hx : 0 < x) (h : (1-θ)/x < S-1) : γ < x := by
    dsimp [γ]
    apply (div_lt_iff₀ (sub_pos.mpr hS')).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hx).mp h
  let κ := θ-γ
  let α := s/(2*(M : ℝ))
  have ha : α*(M : ℝ) = s/2 := by
    dsimp [α]
    field_simp
  refine ⟨M, κ, α, hMn, sub_pos.mpr (less hθ hleft), sub_lt_self _ hγ,
    by dsimp [κ]; linarith [less hε hright],
    div_pos hs (by positivity), by rw [ha]; linarith, ?_, ?_⟩
  · change κ + (1-κ)/S = θ
    dsimp [κ, γ]
    field_simp [show S ≠ 0 by linarith, show S - 1 ≠ 0 by linarith]
    ring
  · intro N E hN hE B
    have grow : 1 < (2 : ℝ)^(s/2) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt B grow
    have hN' : (2 : ℝ)^l ≤ N l := by
      have hOne : 1 ≤ (M : ℝ) := by exact_mod_cast hMn
      exact (le_mul_of_one_le_left (by positivity) hOne).trans (hN l)
    have lower := Real.rpow_le_rpow (show 0 ≤ (2 : ℝ)^l by positivity) hN'
      (show 0 ≤ 2*s by positivity)
    refine ⟨l, hl.trans_le ?_⟩
    rw [hE l, ha]
    calc
      _ = (((2 : ℝ)^l)^(2*s)) * (((2 : ℝ)^(-(s/2+s)))^l) := by
        rw [← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul (by norm_num),
          mul_comm (l : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast, ← mul_pow,
          ← Real.rpow_add (by norm_num), show 2*s + -(s/2+s) = s/2 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right lower (by positivity)
