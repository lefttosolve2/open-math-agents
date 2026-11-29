import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1

-- Credit: @Oceanswave
/-! Wilson's theorem, small-factorial exclusion, and `sInf`-elimination bridge
(`Erdos1072.erdos_1072.parts.i.R1.H1`). -/

open Nat

private lemma wilson_modEq {p : ℕ} (hp : p.Prime) : (p - 1)! + 1 ≡ 0 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.wilsons_lemma p]
  ring

private lemma f_eq_sub_one_of_not_dvd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (havoid : ∀ n : ℕ, 2 ≤ n → n + 1 < p → ¬ (p ∣ n ! + 1)) :
    Erdos1072.f p = p - 1 := by
  unfold Erdos1072.f
  refine IsLeast.csInf_eq ⟨wilson_modEq hp, ?_⟩
  intro n hn
  by_contra hlt
  push Not at hlt
  have hlt' : n + 1 < p := by omega
  have hdvd : p ∣ n ! + 1 := Nat.modEq_zero_iff_dvd.mp hn
  by_cases hn2 : 2 ≤ n
  · exact havoid n hn2 hlt' hdvd
  · have hle1 : n ≤ 1 := by omega
    interval_cases n
    · have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (by simpa using hdvd)
      omega
    · have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (by simpa using hdvd)
      omega

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R1.H1 := by
  intro h2
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hpN, hp_prime, havoid⟩ := h2 (max (N + 1) 3)
  have hp_gt : N < p := by
    have : N + 1 ≤ p := (le_max_left _ _).trans hpN
    omega
  have hp3 : 3 ≤ p := (le_max_right _ _).trans hpN
  exact ⟨p, ⟨hp_prime, f_eq_sub_one_of_not_dvd hp_prime hp3 havoid⟩, hp_gt⟩
