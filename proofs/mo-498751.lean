import OMAStatements.S_mo_498751

-- Problem: On some structure in diophantine approximations
-- Upstream: formal-conjectures statements/mo-498751.lean:0 (declaration OMA.S_mo_498751.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Sol498751

open OMA.S_mo_498751

/-- Distance (times 991) from 827*b/991 to the nearest integer. -/
def N (b : ℕ) : ℕ := if 827*b%991 ≤ 495 then 827*b%991 else 991 - 827*b%991

/-- Closed form of the constrained gap. -/
def G (b : ℕ) : ℕ := if 7 ≤ b then N b else 991 - 164*b

abbrev P (b : ℕ) : Prop := G b*(b-6) < G (b-6)*b ∧ G b*(b+6) < G (b+6)*b

abbrev L : List ℕ := [0,139,284,423,568,707,852]

theorem N_le (b : ℕ) : N b ≤ 495 := by
  unfold N; split_ifs <;> omega

theorem N_mod (a : ℕ) : N a = N (a%991) := by
  have h : 827*(a%991)%991 = 827*a%991 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  unfold N; rw [h]

theorem gap_eq (b : ℕ) (hb : 2 ≤ b) : gap b = G b := by
  have h1 : 1 < b := by omega
  unfold gap G
  rw [dif_pos h1]
  apply le_antisymm
  · by_cases h7 : 7 ≤ b
    · rw [if_pos h7]
      by_cases hm : 827*b%991 ≤ 495
      · have hmem : 827*b/991 ∈ Finset.Ico 1 b := by rw [Finset.mem_Ico]; omega
        refine le_trans (Finset.inf'_le _ hmem) ?_
        unfold N; rw [if_pos hm]; omega
      · have hmem : 827*b/991+1 ∈ Finset.Ico 1 b := by rw [Finset.mem_Ico]; omega
        refine le_trans (Finset.inf'_le _ hmem) ?_
        unfold N; rw [if_neg hm]; omega
    · rw [if_neg h7]
      have hmem : b-1 ∈ Finset.Ico 1 b := by rw [Finset.mem_Ico]; omega
      refine le_trans (Finset.inf'_le _ hmem) ?_
      omega
  · apply Finset.le_inf'
    intro a ha
    rw [Finset.mem_Ico] at ha
    rcases Nat.lt_or_ge (827*b/991) a with h | h <;> unfold N <;> split_ifs <;> omega

theorem norm_main (b : ℕ) :
    ‖((827*(b:ℝ)/991 : ℝ) : UnitAddCircle)‖ = (N b : ℝ)/991 := by
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min]
  have hf : Int.fract (827*(b:ℝ)/991) = ((827*b%991 : ℕ) : ℝ)/991 := by
    have h := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := 827*b) (n := 991)
    simpa using h
  rw [hf]
  have hlt : 827*b%991 < 991 := Nat.mod_lt _ (by norm_num)
  unfold N
  split_ifs with h
  · have ht : ((827*b%991 : ℕ) : ℝ) ≤ 495 := by exact_mod_cast h
    rw [min_eq_left (by linarith)]
  · have h' : 496 ≤ 827*b%991 := by omega
    have ht : (496:ℝ) ≤ ((827*b%991 : ℕ) : ℝ) := by exact_mod_cast h'
    rw [min_eq_right (by linarith), Nat.cast_sub (le_of_lt hlt)]
    push_cast
    ring

theorem norm_branch (b : ℕ) :
    ‖((5*((b%6 : ℕ):ℝ)/6 + 7*(b:ℝ)/(6*991) : ℝ) : UnitAddCircle)‖ = (N b : ℝ)/991 := by
  rw [← norm_main b, UnitAddCircle.norm_eq, UnitAddCircle.norm_eq]
  have e : 5*((b%6 : ℕ):ℝ)/6 + 7*(b:ℝ)/(6*991)
      = 827*(b:ℝ)/991 - ((5*(b/6) : ℕ) : ℝ) := by
    have h := Nat.div_add_mod b 6
    have h' : 6*((b/6 : ℕ):ℝ) + ((b%6 : ℕ):ℝ) = (b:ℝ) := by exact_mod_cast h
    have h2 : ((5*(b/6) : ℕ) : ℝ) = 5*((b/6 : ℕ):ℝ) := by push_cast; ring
    rw [h2]
    linarith
  rw [e, round_sub_natCast, Int.cast_sub, Int.cast_natCast]
  congr 1
  ring

theorem err_lt (b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    err b < err c ↔ gap b * c < gap c * b := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  unfold err
  rw [div_lt_div_iff₀ (mul_pos (by norm_num) hb') (mul_pos (by norm_num) hc')]
  constructor
  · intro h
    have h2 : ((gap b * c : ℕ) : ℝ) < ((gap c * b : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2
  · intro h
    have h2 : ((gap b * c : ℕ) : ℝ) < ((gap c * b : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith

theorem small_case0 : ∀ i < 991, 8 ≤ i → (P i ↔ i%991 ∈ L) := by
  decide +kernel

theorem small_case1 : ∀ i < 991, (P (i+991) ↔ (i+991)%991 ∈ L) := by
  decide +kernel

theorem small_case2 : ∀ i < 991, (P (i+1982) ↔ (i+1982)%991 ∈ L) := by
  decide +kernel

theorem small_case (b : ℕ) (h : b < 2971) (h8 : 8 ≤ b) : (P b ↔ b%991 ∈ L) := by
  by_cases h0 : b < 991
  · exact small_case0 b h0 h8
  · by_cases h1 : b < 1982
    · obtain ⟨i, rfl⟩ : ∃ i, b = i+991 := ⟨b-991, by omega⟩
      exact small_case1 i (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i, b = i+1982 := ⟨b-1982, by omega⟩
      exact small_case2 i (by omega)

theorem residue_case : ∀ s < 991,
    (((N s < N ((s+985)%991) ∨ (N s = N ((s+985)%991) ∧ 0 < N s)) ∧ N s < N (s+6))
      ↔ s ∈ L) := by
  decide +kernel

theorem large_arith (x y z c : ℕ) (hx : x ≤ 495) (hy : y ≤ 495)
    (hc : 2965 ≤ c) :
    (x*c < y*(c+6) ∧ x*(c+6+6) < z*(c+6)) ↔
      ((x < y ∨ (x = y ∧ 0 < x)) ∧ x < z) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hcon
      push Not at hcon
      obtain ⟨hxy, himp⟩ := hcon
      rcases Nat.eq_or_lt_of_le hxy with heq | hlt
      · have h0 : x = 0 := by
          have := himp heq.symm
          omega
        subst heq
        subst h0
        omega
      · have hm : (y+1)*c ≤ x*c := Nat.mul_le_mul_right c hlt
        nlinarith
    · by_contra hcon
      push Not at hcon
      have hm : z*(c+6) ≤ x*(c+6) := Nat.mul_le_mul_right (c+6) hcon
      nlinarith
  · rintro ⟨h1, h2⟩
    constructor
    · rcases h1 with hlt | ⟨heq, hpos⟩
      · have hm : x*c ≤ y*c := Nat.mul_le_mul_right c (le_of_lt hlt)
        nlinarith
      · subst heq
        nlinarith
    · have hm : (x+1)*(c+6) ≤ z*(c+6) := Nat.mul_le_mul_right (c+6) h2
      nlinarith

theorem large_case (b : ℕ) (hb : 2971 ≤ b) : P b ↔ b%991 ∈ L := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c+6 := ⟨b-6, by omega⟩
  have hG1 : G (c+6) = N (c+6) := by unfold G; rw [if_pos (by omega)]
  have hG2 : G c = N c := by unfold G; rw [if_pos (by omega)]
  have hG3 : G (c+6+6) = N (c+6+6) := by unfold G; rw [if_pos (by omega)]
  have hsub : c+6-6 = c := by omega
  have key := large_arith (N (c+6)) (N c) (N (c+6+6)) c (N_le _) (N_le _) (by omega)
  have hP : P (c+6) ↔
      (N (c+6)*c < N c*(c+6) ∧ N (c+6)*(c+6+6) < N (c+6+6)*(c+6)) := by
    simp only [P, hsub, hG1, hG2, hG3]
  have e1 : N ((c+6)%991) = N (c+6) := (N_mod (c+6)).symm
  have e2 : N (((c+6)%991+985)%991) = N c := by
    rw [N_mod c]; exact congrArg N (by omega)
  have e3 : N ((c+6)%991+6) = N (c+6+6) := by
    rw [N_mod (c+6+6), N_mod ((c+6)%991+6)]; exact congrArg N (by omega)
  have r := residue_case ((c+6)%991) (Nat.mod_lt _ (by norm_num))
  simp only [e1, e2, e3] at r
  exact hP.trans (key.trans r)

end OMA.Sol498751

open OMA.S_mo_498751 OMA.Sol498751 in
theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have h1 : Continuous
        (fun x : ℝ => ‖((5*(r.val:ℝ)/6 + 7*x/(6*991) : ℝ) : UnitAddCircle)‖) :=
      continuous_norm.comp ((AddCircle.continuous_mk' (1:ℝ)).comp (by fun_prop))
    have h2 : Continuous (fun x : ℝ => 1-164*x/991) := by fun_prop
    exact ((h1.max h2).continuousOn).div continuousOn_id (fun x hx => ne_of_gt hx)
  · intro b hb
    have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    show (gap b : ℝ) / (991*(b:ℝ))
      = max ‖((5*((b%6 : ℕ):ℝ)/6 + 7*(b:ℝ)/(6*991) : ℝ) : UnitAddCircle)‖
          (1-164*(b:ℝ)/991) / (b:ℝ)
    rw [norm_branch b, gap_eq b hb]
    unfold G
    by_cases h7 : 7 ≤ b
    · have h7' : (7:ℝ) ≤ b := by exact_mod_cast h7
      have hN : (0:ℝ) ≤ (N b : ℝ)/991 := by positivity
      rw [if_pos h7, max_eq_left (by linarith)]
      field_simp
    · have hN : N b + 164*b ≤ 991 := by
        have h6 : b ≤ 6 := by omega
        interval_cases b <;> decide +kernel
      have hN' : (N b : ℝ) + 164*(b:ℝ) ≤ 991 := by exact_mod_cast hN
      rw [if_neg h7, max_eq_right (by linarith), Nat.cast_sub (by omega)]
      push_cast
      field_simp
  · intro b hb
    have hP : localMinimum b ↔ P b := by
      unfold localMinimum P
      rw [err_lt b (b-6) (by omega) (by omega), err_lt b (b+6) (by omega) (by omega),
        gap_eq b (by omega), gap_eq (b-6) (by omega), gap_eq (b+6) (by omega)]
    rw [hP]
    by_cases hs : b < 2971
    · exact small_case b hs hb
    · exact large_case b (by omega)
