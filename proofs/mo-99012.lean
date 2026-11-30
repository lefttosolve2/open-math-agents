import OMAStatements.S_mo_99012

/-!
# Proof of mo-99012: Existence of a Skolem sequence of quadruplets

We construct an explicit Skolem sequence of quadruplets of order `n = 25` (length `100`) by
prepending `[1, 1, 1, 1]` to Richard Noble's Langford sequence of quadruplets of order `24` with
each entry incremented by `1`, and verify the exact arithmetic-progression condition for every
`k ∈ {1, ..., 25}` by kernel reduction (`decide`).
-/

namespace MO99012Proof

private def seqList : List ℕ :=
  [1, 1, 1, 1,
   5, 23, 10, 25, 15, 5, 7, 19, 21, 8, 5, 24, 10, 7, 16, 5, 22, 8, 13, 15,
   7, 20, 10, 14, 23, 8, 19, 7, 25, 21, 16, 13, 10, 8, 15, 24, 6, 14, 22, 17,
   18, 20, 6, 12, 13, 19, 16, 23, 6, 15, 21, 14, 11, 25, 6, 12, 17, 13, 18, 24,
   22, 20, 16, 11, 19, 14, 3, 12, 9, 3, 23, 21, 3, 17, 11, 3, 18, 9, 25, 12,
   4, 20, 22, 24, 4, 11, 9, 2, 4, 2, 17, 2, 4, 2, 18, 9]

private def startList : List ℕ :=
  [0, 91, 70, 84, 4, 40, 10, 13, 72, 6, 56, 47, 22, 27, 8, 18, 43, 44, 11, 25, 12, 20, 5, 15, 7]

private def seqFun (i : Fin 100) : ℕ :=
  seqList.getD i.val 0

private def startFun (k : Fin 25) : ℕ :=
  startList.getD k.val 0

private lemma seqFun_bounds : ∀ i : Fin 100, 1 ≤ seqFun i ∧ seqFun i ≤ 25 := by
  decide

private lemma seqFun_arith :
    ∀ k : Fin 25,
      startFun k + 3 * (k.val + 1) < 100 ∧
      ∀ i : Fin 100,
        seqFun i = k.val + 1 ↔
          (i.val = startFun k ∨
           i.val = startFun k + (k.val + 1) ∨
           i.val = startFun k + 2 * (k.val + 1) ∨
           i.val = startFun k + 3 * (k.val + 1)) := by
  decide

end MO99012Proof

open MO99012Proof in
theorem OMA.solution : type_of% @OMA.S_mo_99012.main := by
  refine ⟨25, by omega, seqFun, seqFun_bounds, ?_⟩
  intro k hk1 hk25
  have hk : k - 1 < 25 := by omega
  let kf : Fin 25 := ⟨k - 1, hk⟩
  have hval : kf.val + 1 = k := Nat.sub_add_cancel hk1
  have h := seqFun_arith kf
  rw [hval] at h
  exact ⟨startFun kf, h.1, h.2⟩
