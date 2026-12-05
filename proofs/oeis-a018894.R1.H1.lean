import OMAReductions.R_oeis_a018894_R1

-- Step oeis-a018894.R1.H1: hypothesis H1 of reduction oeis-a018894.R1
-- Credit: @eraZnus
-- The records of sigma/phi up to 300 are 1, 2, 4, 6, 12, 24, 30, 60, 120, 180, 210: every other
-- t is beaten by the previous record (a kernel computation), and each record t > 1 has a prime p
-- with t / p again a record.

open OMA.S_oeis_a018894

namespace OMAStepA018894H1

/-- The largest record of A018894 below `t` (for `2 ≤ t ≤ 300`). -/
def prevRec (t : ℕ) : ℕ :=
  if t ≤ 2 then 1 else if t ≤ 4 then 2 else if t ≤ 6 then 4 else if t ≤ 12 then 6
  else if t ≤ 24 then 12 else if t ≤ 30 then 24 else if t ≤ 60 then 30
  else if t ≤ 120 then 60 else if t ≤ 180 then 120 else if t ≤ 210 then 180 else 210

lemma ratio_lt_iff {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ratio j < ratio k ↔
      ArithmeticFunction.sigma 1 j * Nat.totient k <
        ArithmeticFunction.sigma 1 k * Nat.totient j := by
  have hj' : (0 : ℚ) < Nat.totient j := by exact_mod_cast Nat.totient_pos.mpr hj
  have hk' : (0 : ℚ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk
  unfold ratio
  rw [div_lt_div_iff₀ hj' hk']
  constructor <;> intro h <;> exact_mod_cast h

lemma isRecord_of (r : ℕ) (hr : 1 ≤ r)
    (h : ∀ j < r, 1 ≤ j →
      ArithmeticFunction.sigma 1 j * Nat.totient r <
        ArithmeticFunction.sigma 1 r * Nat.totient j) :
    IsRecord r :=
  ⟨hr, fun j hj hjr => (ratio_lt_iff hj hr).mpr (h j hjr hj)⟩

lemma not_record_check : ∀ t < 301, 2 ≤ t →
    t ∈ ([2, 4, 6, 12, 24, 30, 60, 120, 180, 210] : List ℕ) ∨
      ArithmeticFunction.sigma 1 t * Nat.totient (prevRec t) ≤
        ArithmeticFunction.sigma 1 (prevRec t) * Nat.totient t := by
  decide +kernel

lemma prevRec_pos (t : ℕ) : 1 ≤ prevRec t := by
  unfold prevRec; split_ifs <;> norm_num

lemma prevRec_lt (t : ℕ) (h : 2 ≤ t) : prevRec t < t := by
  unfold prevRec; split_ifs <;> omega

lemma rec1 : IsRecord 1 := ⟨le_rfl, fun _ hj hj1 => absurd (lt_of_le_of_lt hj hj1) (lt_irrefl 1)⟩
lemma rec2 : IsRecord 2 := isRecord_of 2 (by norm_num) (by decide +kernel)
lemma rec6 : IsRecord 6 := isRecord_of 6 (by norm_num) (by decide +kernel)
lemma rec12 : IsRecord 12 := isRecord_of 12 (by norm_num) (by decide +kernel)
lemma rec30 : IsRecord 30 := isRecord_of 30 (by norm_num) (by decide +kernel)
lemma rec60 : IsRecord 60 := isRecord_of 60 (by norm_num) (by decide +kernel)

lemma mem_records {t : ℕ} (ht : t ≤ 300) (hrec : IsRecord t) (h1t : 1 < t) :
    t ∈ ([2, 4, 6, 12, 24, 30, 60, 120, 180, 210] : List ℕ) := by
  rcases not_record_check t (Nat.lt_succ_of_le ht) h1t with h | h
  · exact h
  · exact absurd ((ratio_lt_iff (prevRec_pos t) (le_of_lt h1t)).mp
      (hrec.2 _ (prevRec_pos t) (prevRec_lt t h1t))) (not_lt.mpr h)

end OMAStepA018894H1

open OMAStepA018894H1

theorem OMA.solution : OMA.R_oeis_a018894_R1.H1 := by
  intro t ht hrec h1t
  have hmem := mem_records ht hrec h1t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, Nat.prime_two, dvd_refl _, rec1⟩
  · exact ⟨2, Nat.prime_two, by norm_num, rec2⟩
  · exact ⟨3, Nat.prime_three, by norm_num, rec2⟩
  · exact ⟨2, Nat.prime_two, by norm_num, rec6⟩
  · exact ⟨2, Nat.prime_two, by norm_num, rec12⟩
  · exact ⟨5, by norm_num, by norm_num, rec6⟩
  · exact ⟨2, Nat.prime_two, by norm_num, rec30⟩
  · exact ⟨2, Nat.prime_two, by norm_num, rec60⟩
  · exact ⟨3, Nat.prime_three, by norm_num, rec60⟩
  · exact ⟨7, by norm_num, by norm_num, rec30⟩
