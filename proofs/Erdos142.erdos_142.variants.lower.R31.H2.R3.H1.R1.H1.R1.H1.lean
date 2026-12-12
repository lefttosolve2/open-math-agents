import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- The elementary central-binomial recurrence suffices for a vanishing
-- bound on the density of an antichain, without Stirling's formula.
private theorem square_bound (m : ℕ) :
    (Nat.centralBinom m : ℝ) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : ((m : ℝ) + 1) * Nat.centralBinom (m+1) =
        2 * (2 * (m : ℝ) + 1) * Nat.centralBinom m := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    rw [Nat.cast_succ, pow_succ (16 : ℝ)]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((m : ℝ) + 1) ^ 2 by positivity)
    calc
      _ = (((m : ℝ) + 1) * Nat.centralBinom (m+1)) ^ 2 * (2 * (m + 1 : ℝ) + 1) := by ring
      _ ≤ ((m : ℝ) + 1) ^ 2 * ((Nat.centralBinom m : ℝ) ^ 2 * (2 * m + 1) * 16) := by
        rw [step]
        have h : 0 ≤ (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) ^ 2 := by positivity
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ih (by norm_num)) (by positivity)

-- Two distinct comparable supports are the endpoints of a binary line.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1_H1_R1.H1 := by
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ ^ 2)
  refine ⟨2 * m, ?_⟩
  intro A hA
  let supp := fun u : Fin (2*m) → Fin 2 => univ.filter fun i => u i = 1
  have mem (u) (i) : i ∈ supp u ↔ u i = 1 := by simp [supp]
  have hinj : Function.Injective supp := by
    intro u v he
    funext i
    have h : u i = 1 ↔ v i = 1 := by rw [← mem, he, mem]
    omega
  by_contra no
  have anti : IsAntichain (· ⊆ ·) (↑(A.image supp) : Set (Finset (Fin (2*m)))) := by
    intro a ha b hb hne hsub
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    let S := supp v \ supp u
    have hs : S.Nonempty := by
      apply sdiff_nonempty.mpr
      exact fun he => hne (Subset.antisymm hsub he)
    apply no
    refine ⟨S,u,hs,?_⟩
    intro x
    have hbit (i) : i ∈ S ↔ v i = 1 ∧ u i ≠ 1 := by simp [S,mem]
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · convert hu using 1
      funext i
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        have h := (hbit i).mp hi
        omega
      · exact if_neg hi
    · convert hv using 1
      funext i
      by_cases hi : i ∈ S
      · rw [if_pos hi, ((hbit i).mp hi).1]
      · rw [if_neg hi]
        have h : u i = 1 → v i = 1 := fun e => (mem v i).mp (hsub ((mem u i).mpr e))
        rw [hbit] at hi
        omega
  have card : A.card ≤ Nat.centralBinom m := by
    have h := anti.sperner
    rw [card_image_of_injective A hinj, Fintype.card_fin, Nat.mul_div_cancel_left _ (by decide)] at h
    exact h
  have he := hA.trans (Nat.cast_le (α := ℝ) |>.mpr card)
  have hc := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
    (show (0 : ℝ) ≤ 2 * m + 1 by positivity)).trans (square_bound m)
  have hl := (div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp hm
  have hl' : 1 < δ ^ 2 * (2 * m + 1 : ℝ) := by nlinarith
  have hp : ((2 : ℝ) ^ (2 * m)) ^ 2 = 16 ^ m := by
    rw [← pow_mul, show 2 * m * 2 = 4 * m by ring, pow_mul]
    norm_num
  rw [mul_pow, hp] at hc
  exact (not_lt_of_ge hc) (by
    convert mul_lt_mul_of_pos_right hl' (show 0 < (16 : ℝ) ^ m by positivity) using 1 <;> ring)
