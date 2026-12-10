import OMAStatements.S_arxiv_2410_22037

open OMA.S_arxiv_2410_22037

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22037.main := by
  intro K _ m w l hw hl
  have ha : (w ^ (4 * m ^ 2 + 2 * m)) ^ 2 = -1 := by
    rw [← pow_mul]
    convert hw using 2 <;> ring
  have hv : (w ^ (m + 1)) ^ (4 * m + 1) =
      w ^ (4 * m ^ 2 + 2 * m) * w ^ (3 * m + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hv2 : ((w ^ 2) ^ (m + 1)) ^ (4 * m + 1) =
      -((w ^ 2) ^ (3 * m + 1)) := by
    calc
      _ = (w ^ (8 * m ^ 2 + 4 * m)) * ((w ^ 2) ^ (3 * m + 1)) := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
      _ = _ := by rw [hw, neg_one_mul]
  have hc (a : K) : a ^ (m + 1) * a ^ (2 * m) = a ^ (3 * m + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hs : l = w ^ (4 * m ^ 2 + 2 * m) ∨ l = -w ^ (4 * m ^ 2 + 2 * m) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hl.trans ha.symm)
  have hp : (w ^ (m + 1)) ^ (4 * m + 1) * w ^ (4 * m ^ 2 + 2 * m) =
      -(w ^ (3 * m + 1)) := by
    rw [hv]
    calc
      _ = (w ^ (4 * m ^ 2 + 2 * m)) ^ 2 * w ^ (3 * m + 1) := by ring
      _ = _ := by rw [ha, neg_one_mul]
  refine ⟨?_, ?_, hs, ?_, ?_⟩
  · intro X Y
    simp only [F1, F2, mul_pow]
    rw [hv2]
    rw [← hc (w ^ 2)]
    ring
  · intro X Y
    simp only [F3, F4, mul_pow]
    rw [hv2]
    rw [← hc (w ^ 2)]
    ring
  · intro h X Y
    simp only [F1, F4, mul_pow]
    rw [h]
    calc
      _ = (w ^ (m + 1)) ^ (4 * m + 1) * Y ^ (4 * m + 1) +
          (w ^ (m + 1) * w ^ (2 * m)) * Y * X ^ (2 * m) -
          w ^ (3 * m + 1) * X ^ (3 * m + 1) := by ring
      _ = _ := by
        rw [hc]
        linear_combination (Y * X ^ (2 * m)) * hp - X ^ (3 * m + 1) * hp
  · intro h X Y
    simp only [F1, F3, mul_pow]
    rw [h]
    calc
      _ = (w ^ (m + 1)) ^ (4 * m + 1) * Y ^ (4 * m + 1) +
          (w ^ (m + 1) * w ^ (2 * m)) * Y * X ^ (2 * m) -
          w ^ (3 * m + 1) * X ^ (3 * m + 1) := by ring
      _ = _ := by
        rw [hc]
        linear_combination (Y * X ^ (2 * m)) * hp - X ^ (3 * m + 1) * hp
