import OMAStatements.S_oeis_a371279

namespace OMA.S_oeis_a371279

private theorem q4 {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp [List.mem_eraseDups]
    · exact q4 _
termination_by xs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem q8 {α : Type*} [BEq α] [LawfulBEq α]
    (xs : List α) (h : xs.Nodup) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    simp only [List.eraseDups_cons, ← bne_eq, List.filter_bne_eq_self_of_not_mem hx, ih ht]

private theorem q2 (n : ℕ) : (cumulative n).Nodup := by
  cases n with
  | zero => simp [cumulative]
  | succ n => exact q4 _

private theorem q3 (n : ℕ) : cumulative n <+: cumulative (n + 1) := by
  rw [cumulative, List.eraseDups_append, q8 _ (q2 n)]
  exact List.prefix_append _ _

private theorem q1 {m n : ℕ} (h : m ≤ n) : cumulative m <+: cumulative n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (q3 _)

private theorem q6 {x y : ℚ}
    (hx : ∃ n, x ∈ cumulative n) (hy : ∃ n, y ∈ cumulative n) :
    ∃ n, x / (1 + y) ∈ cumulative n := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hxm : x ∈ cumulative (max m n) := (q1 (le_max_left _ _)).subset hm
  have hyn : y ∈ cumulative (max m n) := (q1 (le_max_right _ _)).subset hn
  refine ⟨max m n + 1, ?_⟩
  rw [cumulative, List.mem_eraseDups, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨x, hxm, List.mem_map.mpr ⟨y, hyn, rfl⟩⟩)

private theorem q5 : ∃ n, (1 : ℚ) ∈ cumulative n :=
  ⟨0, by decide⟩

private theorem q7 (b a : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ n, (a : ℚ) / (b : ℚ) ∈ cumulative n := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rcases eq_or_lt_of_le hab with rfl | hab'
    · have haQ : (a : ℚ) ≠ 0 := by positivity
      simpa only [div_self haQ] using q5
    have haQ : (0 : ℚ) < a := by exact_mod_cast ha
    have hbQ : (0 : ℚ) < b := by exact_mod_cast (ha.trans_le hab)
    have hdQ : (0 : ℚ) < (b : ℚ) - a := sub_pos.mpr (by exact_mod_cast hab')
    have hcast : ((b - a : ℕ) : ℚ) = (b : ℚ) - a := Nat.cast_sub hab
    by_cases hsmall : a ≤ b - a
    · have h := ih (b - a) (by omega) a ha hsmall
      have heq : ((a : ℚ) / ((b - a : ℕ) : ℚ)) / (1 + (a : ℚ) / ((b - a : ℕ) : ℚ)) =
          (a : ℚ) / (b : ℚ) := by
        rw [hcast]
        field_simp [ne_of_gt hbQ, ne_of_gt hdQ]
        ring
      rw [← heq]
      exact q6 h h
    · have h := ih a hab' (b - a) (by omega) (by omega)
      have heq : (1 : ℚ) / (1 + ((b - a : ℕ) : ℚ) / (a : ℚ)) = (a : ℚ) / (b : ℚ) := by
        rw [hcast]
        field_simp [ne_of_gt haQ, ne_of_gt hbQ]
        ring
      rw [← heq]
      exact q6 q5 h

private theorem qa {r : ℚ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ n, r ∈ cumulative n := by
  have hn : 0 < r.num := Rat.num_pos.mpr hr
  have hnAbs : 0 < r.num.natAbs := by omega
  have hrep : (r.num.natAbs : ℚ) / (r.den : ℚ) = r := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le, Rat.num_div_den]
  have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hle : (r.num.natAbs : ℚ) ≤ (r.den : ℚ) := by
    have h := (div_le_iff₀ hd).mp (hrep.symm ▸ hr')
    simpa using h
  rw [← hrep]
  exact q7 r.den r.num.natAbs hnAbs (by exact_mod_cast hle)

private theorem q0 {m n i : ℕ} {r : ℚ} (hmn : m ≤ n)
    (h : (cumulative m)[i]? = some r) : (cumulative n)[i]? = some r := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  exact ((List.prefix_iff_getElem?.mp (q1 hmn)) i hi).trans (congrArg some he)

private theorem q9 {r : ℚ} {i j : ℕ}
    (hi : occursAt r i) (hj : occursAt r j) : i = j := by
  obtain ⟨hi, m, hm⟩ := hi
  obtain ⟨hj, n, hn⟩ := hj
  obtain ⟨_, hmi⟩ := List.getElem?_eq_some_iff.mp (q0 (le_max_left m n) hm)
  obtain ⟨_, hnj⟩ := List.getElem?_eq_some_iff.mp (q0 (le_max_right m n) hn)
  have hindex := (q2 (max m n)).getElem_inj_iff.mp (hmi.trans hnj.symm)
  omega

private theorem exactly_once (r : ℚ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃! i : ℕ, occursAt r i := by
  obtain ⟨n, hn⟩ := qa hr hr'
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
  have h : occursAt r (i + 1) := ⟨Nat.succ_pos i, n, by simpa only [Nat.add_sub_cancel] using hi⟩
  exact ⟨i + 1, h, fun _ hj => q9 hj h⟩

end OMA.S_oeis_a371279

theorem OMA.solution : type_of% @OMA.S_oeis_a371279.main :=
  OMA.S_oeis_a371279.exactly_once
