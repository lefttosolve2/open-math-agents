import OMAReductions.R_oeis_a267861_R1_H2_R1

/-!
An integer encodes a finite set by its set bits. Adding each weighted
fourth power shifts that set, so six stages produce a certificate for
millions of sums. The 83 gaps are checked separately for the shifted
option and, where necessary, for the unshifted lift. Every other lift
uses homogeneity. All arithmetic checks are reductions in the kernel.
-/

namespace QuarticCover

private def addPowers (r c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addPowers r c k ||| (r <<< (c*k^4))

private def cap := (1 <<< 5000001 : ℕ) - 1

private def layer (r c len : ℕ) := (addPowers r c len) &&& cap

private def represented : ℕ :=
  layer (layer (layer (layer (layer (layer 1 6 31) 4 34) 3 36) 2 40) 1 48) 1 48

private def repair : List ℕ → ℕ
  | [] => 0
  | m :: ms =>
    if decide (2 < m) && represented.testBit (m-2) &&
        (decide (1 < m%4) || represented.testBit (16*m)) then
      (1 <<< m) ||| repair ms
    else repair ms

private def gaps : List ℕ :=
  [63, 78, 79, 111, 125, 143, 158, 159, 190, 205, 206, 219, 223, 238, 239, 300, 303, 318, 319,
   383, 398, 399, 445, 450, 458, 463, 474, 478, 479, 543, 558, 559, 623, 703, 783, 799, 863,
   925, 943, 1008, 1023, 1103, 1183, 1248, 1294, 1343, 1375, 1423, 1455, 1534, 1663, 1695,
   1758, 1773, 1774, 1838, 1854, 1935, 1938, 2013, 2078, 2094, 2158, 2175, 2333, 2431, 3105,
   3565, 3649, 3934, 4044, 4848, 5870, 6735, 7058, 7935, 9023, 9503, 10543, 17935, 37583,
   40383, 78543]

set_option maxHeartbeats 3000000 in
private theorem checked : represented ||| repair gaps = cap := by decide +kernel

private def Rep (m : ℕ) : Prop :=
  ∃ u v w x y z : ℕ, m = u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4

private theorem add_sound {r c len m : ℕ} (h : (addPowers r c len).testBit m = true) :
    ∃ a q : ℕ, r.testBit q = true ∧ m = c*a^4 + q := by
  induction len with
  | zero => simp [addPowers] at h
  | succ k ih =>
    rw [addPowers, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k,m-c*k^4,h.2,Nat.add_sub_of_le h.1 |>.symm⟩

private theorem layer_sound {r c len m : ℕ} (h : (layer r c len).testBit m = true) :
    ∃ a q : ℕ, r.testBit q = true ∧ m = c*a^4 + q := by
  rw [layer, Nat.testBit_and, Bool.and_eq_true] at h
  exact add_sound h.1

private theorem represent {m : ℕ} (h : represented.testBit m = true) : Rep m := by
  unfold represented at h
  obtain ⟨u,s₁,h₁,e₁⟩ := layer_sound h
  obtain ⟨v,s₂,h₂,e₂⟩ := layer_sound h₁
  obtain ⟨w,s₃,h₃,e₃⟩ := layer_sound h₂
  obtain ⟨x,s₄,h₄,e₄⟩ := layer_sound h₃
  obtain ⟨y,s₅,h₅,e₅⟩ := layer_sound h₄
  obtain ⟨z,s₆,h₆,e₆⟩ := layer_sound h₅
  have he : 0 = s₆ := by
    change ((2:ℕ)^0).testBit s₆ = true at h₆
    simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using h₆
  refine ⟨u,v,w,x,y,z,?_⟩
  simp only [e₁,e₂,e₃,e₄,e₅,e₆,← he, Nat.one_mul, Nat.add_zero, Nat.add_assoc]

private theorem repair_sound (ms : List ℕ) (m : ℕ) (h : (repair ms).testBit m = true) :
    (2 < m ∧ Rep (m-2)) ∧ (m % 4 ≤ 1 → Rep (16*m)) := by
  induction ms with
  | nil => simp [repair] at h
  | cons a ms ih =>
    rw [repair] at h
    split at h
    · next ht =>
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst m
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
        exact ⟨⟨ht.1.1,represent ht.1.2⟩,fun h₁ =>
          represent (ht.2.resolve_left (Nat.not_lt_of_ge h₁))⟩
      · exact ih h
    · exact ih h

private theorem lift {m : ℕ} (h : Rep m) : Rep (16*m) := by
  obtain ⟨u,v,w,x,y,z,rfl⟩ := h
  refine ⟨2*u,2*v,2*w,2*x,2*y,2*z,?_⟩
  simp only [Nat.mul_pow, Nat.mul_add, show (2:ℕ)^4 = 16 by decide,
    Nat.mul_left_comm 2 16, Nat.mul_left_comm 3 16, Nat.mul_left_comm 4 16,
    Nat.mul_left_comm 6 16]

private theorem low_bits (n m : ℕ) (h : m < n) :
    ((1 <<< n : ℕ) - 1).testBit m = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem covered (m : ℕ) (hm : m ≤ 5000000) :
    (Rep m ∨ (2 < m ∧ Rep (m-2))) ∧ (m % 4 ≤ 1 → Rep (16*m)) := by
  have h : (represented ||| repair gaps).testBit m = true := by
    rw [checked]
    exact low_bits 5000001 m (Nat.lt_succ_of_le hm)
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact ⟨Or.inl (represent h),fun _ => lift (represent h)⟩
  · obtain ⟨a,b⟩ := repair_sound _ _ h
    exact ⟨Or.inr a,b⟩

end QuarticCover

theorem OMA.solution : OMA.R_oeis_a267861_R1_H2_R1.H1 := by
  intro m _ hm
  exact QuarticCover.covered m hm
