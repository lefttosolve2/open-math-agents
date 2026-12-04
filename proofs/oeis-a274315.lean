import OMAStatements.S_oeis_a274315

open OMA.S_oeis_a274315
open scoped BigOperators

namespace OMA.A274315

theorem mex_not_mem (s : Finset ℕ) : mex s ∉ s := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact Nat.sInf_mem (s := {k : ℕ | k ∉ s})
    ⟨n, fun h => (Nat.lt_irrefl n) (Finset.mem_range.mp (hn h))⟩

theorem mem_of_lt_mex {s : Finset ℕ} {v : ℕ} (h : v < mex s) : v ∈ s := by
  by_contra hv
  exact h.not_ge (Nat.sInf_le (s := {k : ℕ | k ∉ s}) hv)

def earlierColumns (F : ℕ → ℕ → ℕ) (c r : ℕ) : Finset ℕ :=
  (Finset.range c).biUnion fun j =>
    {F j r, F j (r + (c - j))} ∪ (if c - j ≤ r then {F j (r - (c - j))} else ∅)

theorem t_law (c r : ℕ) :
    T c r = mex (used T c r ∪ earlierColumns T c r) := by
  have hu : used (fun _ t => if _h : t < r then T c t else 0) c r = used T c r := by
    apply Finset.image_congr
    intro t ht
    simp [Finset.mem_range.mp ht]
  have he : earlierColumns (fun j t => if _h : j < c then T j t else 0) c r =
      earlierColumns T c r := by
    apply Finset.biUnion_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]
  calc
    T c r = mex (used (fun _ t => if _h : t < r then T c t else 0) c r ∪
        earlierColumns (fun j t => if _h : j < c then T j t else 0) c r) :=
      T.eq_def c r
    _ = _ := by rw [hu, he]

theorem t_avoids (c r : ℕ) : T c r ∉ used T c r ∪ earlierColumns T c r := by
  rw [t_law c r]
  exact mex_not_mem _

theorem t_row_injective (r : ℕ) : Function.Injective (fun c => T c r) := by
  apply Function.Injective.of_lt_imp_ne
  intro a b hab heq
  apply t_avoids b r
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨a, Finset.mem_range.mpr hab, ?_⟩
  rw [← heq]
  exact Finset.mem_union_left _ (by simp)

theorem t_column_injective (c : ℕ) : Function.Injective (T c) := by
  apply Function.Injective.of_lt_imp_ne
  intro a b hab heq
  apply t_avoids c b
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr hab, heq⟩

theorem first_row_used {c v : ℕ} :
    v ∈ used T c 0 ∪ earlierColumns T c 0 ↔ ∃ j < c, v = T j 0 ∨ v = T j (c - j) := by
  simp only [used, Finset.range_zero, Finset.image_empty, Finset.empty_union,
    earlierColumns, Finset.mem_biUnion, Finset.mem_range]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  simp [show ¬ c - j ≤ 0 by omega]

theorem sum_indices_le {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) :
    (∑ i : Fin n, (i : ℕ)) ≤ ∑ i : Fin n, f i := by
  -- The i-th element of the increasing enumeration is at least i.
  let s := Finset.univ.image f
  have hcard : s.card = n := by simp [s, Finset.card_image_of_injective, hf]
  let e := s.orderEmbOfFin hcard
  have hle (i : ℕ) (hi : i < n) : i ≤ e ⟨i, hi⟩ := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi' : i < n := by omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hi') (e.strictMono
        (show (⟨i, hi'⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)))
  calc
    _ ≤ ∑ i : Fin n, e i := Finset.sum_le_sum fun i _ => hle i i.isLt
    _ = ∑ a ∈ Finset.univ.image e, a := by rw [Finset.sum_image e.injective.injOn]
    _ = ∑ a ∈ s, a := by rw [Finset.image_orderEmbOfFin_univ s hcard]
    _ = _ := Finset.sum_image hf.injOn

theorem no_blockers_in_every_late_column {K v : ℕ}
    (hblock : ∀ c ≥ K, ∃ j r, j + r + 1 = c ∧ T j (r + 1) = v) : False := by
  classical
  let M := 2 * K + 1
  have hfinite (i : Fin M) : ∃ j r, j + r + 1 = K + (i : ℕ) ∧ T j (r + 1) = v :=
    hblock (K + i) (Nat.le_add_right K i)
  choose j r hcoord hval using hfinite
  have hj : Function.Injective j := by
    intro a b h
    have hcell := (hval a).trans (hval b).symm
    rw [← h] at hcell
    have hrow := t_column_injective (j a) hcell
    have ha := hcoord a
    have hb := hcoord b
    exact Fin.ext (by omega)
  have hr : Function.Injective r := by
    intro a b h
    have hcell := (hval a).trans (hval b).symm
    rw [← h] at hcell
    have hcol := t_row_injective (r a + 1) hcell
    have ha := hcoord a
    have hb := hcoord b
    exact Fin.ext (by omega)
  -- The sum of the offsets in this block is K times the block length.
  have htriangle : (∑ i : Fin M, (i : ℕ)) = K * M := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]
    have h := Finset.sum_range_id_mul_two M
    rw [show M - 1 = 2 * K by simp [M]] at h
    nlinarith only [h]
  have hsum : (∑ i : Fin M, (i : ℕ)) + (∑ i : Fin M, (i : ℕ)) + M ≤
      K * M + (∑ i : Fin M, (i : ℕ)) := calc
    _ ≤ (∑ i : Fin M, j i) + (∑ i : Fin M, r i) + M :=
      Nat.add_le_add_right (Nat.add_le_add (sum_indices_le hj) (sum_indices_le hr)) M
    _ = ∑ i : Fin M, (j i + r i + 1) := by simp [Finset.sum_add_distrib]
    _ = _ := by simp [hcoord, Finset.sum_add_distrib, Nat.mul_comm]
  rw [htriangle] at hsum
  have hpos : 0 < M := by simp [M]
  omega

theorem t_first_row_surjective : Function.Surjective (fun c => T c 0) := by
  classical
  by_contra h
  have hmissing : ∃ v, ¬ ∃ c, T c 0 = v := by
    simpa [Function.Surjective, not_forall] using h
  let v := Nat.find hmissing
  have hv (c : ℕ) : T c 0 ≠ v := fun hc => Nat.find_spec hmissing ⟨c, hc⟩
  have hsmaller (w : Fin v) : ∃ c, T c 0 = (w : ℕ) := by
    by_contra hnone
    exact Nat.find_min hmissing w.isLt hnone
  choose col hcol using hsmaller
  let K := (Finset.univ : Finset (Fin v)).sup col + 1
  apply no_blockers_in_every_late_column (K := K) (v := v)
  intro c hc
  have hle : v ≤ T c 0 := by
    by_contra! hlt
    let w : Fin v := ⟨T c 0, hlt⟩
    have hbound : col w ≤ (Finset.univ : Finset (Fin v)).sup col :=
      Finset.le_sup (Finset.mem_univ w)
    have hj : col w < c := lt_of_lt_of_le (Nat.lt_succ_of_le hbound) hc
    exact (t_row_injective 0 (hcol w)).not_lt hj
  have hlt : v < T c 0 := lt_of_le_of_ne hle (Ne.symm (hv c))
  have hm : v ∈ used T c 0 ∪ earlierColumns T c 0 :=
    mem_of_lt_mex (t_law c 0 ▸ hlt)
  obtain ⟨j, hj, hfirst | hdiag⟩ := first_row_used.mp hm
  · exact (hv j hfirst.symm).elim
  · refine ⟨j, c - j - 1, by omega, ?_⟩
    rw [show c - j - 1 + 1 = c - j by omega]
    exact hdiag.symm

end OMA.A274315

open OMA.A274315

theorem OMA.solution : type_of% @OMA.S_oeis_a274315.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    change 1 ≤ T (k - 1) 0 + 1
    omega
  · intro a ha b hb hab
    change 1 ≤ a at ha
    change 1 ≤ b at hb
    change T (a - 1) 0 + 1 = T (b - 1) 0 + 1 at hab
    have h := t_row_injective 0 (Nat.add_right_cancel hab)
    omega
  · intro v hv
    change 1 ≤ v at hv
    obtain ⟨c, hc⟩ := t_first_row_surjective (v - 1)
    refine ⟨c + 1, by change 1 ≤ c + 1; omega, ?_⟩
    change T (c + 1 - 1) 0 + 1 = v
    change T c 0 = v - 1 at hc
    rw [Nat.add_sub_cancel, hc]
    omega
