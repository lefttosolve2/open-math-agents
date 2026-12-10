import OMAStatements.S_mo_479817

open OMA.S_mo_479817
open NumberField
open scoped NumberField

namespace OMA.P_mo_479817
lemma rs_succ (k : ℕ) : repeatedSquare (k+1) = repeatedSquare k ^ 2 := by
  unfold repeatedSquare
  rw [pow_succ (2 : ℕ) k, pow_mul]
end OMA.P_mo_479817

open OMA.P_mo_479817

theorem OMA.solution : type_of% @OMA.S_mo_479817.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h x
    constructor
    · intro H
      unfold quartic at H
      have hs : 0 ≤ ∑ i : Fin n, (x i.succ - h - (x i.castSucc - h)^2)^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h0 : x 0 - h - 2 = 0 := by
        apply sq_eq_zero_iff.mp
        nlinarith [sq_nonneg (x 0 - h - 2), sq_nonneg (h - (x (Fin.last n) - h))]
      have hl : h - (x (Fin.last n) - h) = 0 := by
        apply sq_eq_zero_iff.mp
        nlinarith [sq_nonneg (x 0 - h - 2), sq_nonneg (h - (x (Fin.last n) - h))]
      have hz : (∑ i : Fin n, (x i.succ - h - (x i.castSucc - h)^2)^2) = 0 := by
        nlinarith [sq_nonneg (x 0 - h - 2), sq_nonneg (h - (x (Fin.last n) - h))]
      have step (i : Fin n) : x i.succ - h - (x i.castSucc - h)^2 = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _) ).mp hz i (Finset.mem_univ i))
      have hx : ∀ i : Fin (n+1), x i = h + repeatedSquare i.val := by
        apply Fin.induction
        · change x 0 = h + repeatedSquare 0
          norm_num [repeatedSquare]
          omega
        · intro i ih
          have hh := step i
          rw [ih] at hh
          simp only [add_sub_cancel_left] at hh
          change x i.succ - h - repeatedSquare i.val ^ 2 = 0 at hh
          change x i.succ = h + repeatedSquare (i.val + 1)
          rw [rs_succ]
          omega
      refine ⟨?_, hx⟩
      have hh := hx (Fin.last n)
      change x (Fin.last n) = h + repeatedSquare n at hh
      omega
    · rintro ⟨hh, hx⟩
      unfold quartic
      have h0 : x 0 - h - 2 = 0 := by
        rw [hx]
        norm_num [repeatedSquare]
      have hl : h - (x (Fin.last n) - h) = 0 := by
        rw [hx]
        change h - (h + repeatedSquare n - h) = 0
        omega
      have hs (i : Fin n) : x i.succ - h - (x i.castSucc - h)^2 = 0 := by
        rw [hx, hx]
        simp only [add_sub_cancel_left]
        change repeatedSquare (i.val+1) - repeatedSquare i.val ^ 2 = 0
        rw [rs_succ, sub_self]
      simp [h0, hl, hs]
  · intro n hn
    unfold repeatedSquare
    calc
      (10 : ℤ)^100 ≤ (2 : ℤ)^512 := by
        calc
          (10 : ℤ)^100 ≤ (2^4 : ℤ)^100 := by gcongr <;> norm_num
          _ = (2 : ℤ)^400 := by rw [← pow_mul]
          _ ≤ (2 : ℤ)^512 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ 2 ^ (2 ^ n : ℕ) := by
        apply pow_le_pow_right₀ (by norm_num)
        exact (show (2 : ℕ)^9 ≤ 2^n from pow_le_pow_right' (by norm_num) hn)
  · intro K _ _ d b x
    let a : 𝓞 K := ∑ i, x i • b i
    change |(RingOfIntegers.norm ℚ a : ℚ)| = 1 ↔ ∃! t : Units.torsion K × (Fin (Units.rank K) → ℤ),
      a = ((t.1.val * ∏ i, Units.fundSystem K i ^ t.2 i : (𝓞 K)ˣ) : 𝓞 K)
    rw [← NumberField.isUnit_iff_norm]
    constructor
    · rintro ⟨u, hu⟩
      rw [← hu]
      obtain ⟨t, ht, uniq⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
      refine ⟨t, congrArg (fun z : (𝓞 K)ˣ => z.val) ht, ?_⟩
      intro s hs
      exact uniq s (Units.val_injective hs)
    · rintro ⟨t, ht, _⟩
      rw [ht]
      exact Units.isUnit _
