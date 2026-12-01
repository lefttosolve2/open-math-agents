import OMAStatements.S_mo_98861

/-!
The bound comes from van der Waerden's theorem, in the form given by the Hales–Jewett theorem:
there is a finite type `ι` such that every `2`-colouring of `ι → Fin k` has a monochromatic
combinatorial line. Let `M = |ι| k + 1`.

* If `N < M`, there are at most `N < M` starting positions.
* If `N ≥ M`, colour `y : ι → Fin k` by the colour of `1 + ∑ i, y i ≤ M ≤ N`. Along a monochromatic
  line the sums are `c₀ + d j` for `j < k`, where `d ≥ 1` is the number of moving coordinates. So
  `1 + c₀ + d j`, `j < k`, is a monochromatic arithmetic progression of length `k` inside `[1, N]`,
  in particular a weak one: this case is excluded by the hypothesis.
-/

open OMA.S_mo_98861

namespace MO98861

theorem term_eq {k : ℕ} {ι : Type} (l : Combinatorics.Line (Fin k) ι) (j : Fin k) (i : ι) :
    (l j i).val = (l.idxFun i).elim 0 Fin.val + if l.idxFun i = none then j.val else 0 := by
  rw [Combinatorics.Line.coe_apply]
  cases h : l.idxFun i with
  | none => simp
  | some a => simp

theorem sum_eq {k : ℕ} {ι : Type} [Fintype ι] (l : Combinatorics.Line (Fin k) ι) (j : Fin k) :
    ∑ i, (l j i).val = (∑ i, (l.idxFun i).elim 0 Fin.val)
      + (Finset.univ.filter fun i => l.idxFun i = none).card * j.val := by
  simp only [term_eq, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
    mul_zero, add_zero]

end MO98861

open MO98861 in
theorem OMA.solution : type_of% @OMA.S_mo_98861.main := by
  intro k t _ _
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) Bool
  refine ⟨Fintype.card ι * k + 1, fun N color b hno => ?_⟩
  rcases Nat.lt_or_ge N (Fintype.card ι * k + 1) with hN | hN
  · calc (starts N t color b).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp
      _ ≤ Fintype.card ι * k + 1 := hN.le
  · exfalso
    apply hno
    obtain ⟨l, c, hc⟩ := hι fun y => color (1 + ∑ i, (y i).val)
    obtain ⟨i0, hi0⟩ := l.proper
    have hd : 0 < (Finset.univ.filter fun i => l.idxFun i = none).card :=
      Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    have hsum : ∀ j : Fin k, ∑ i, (l j i).val = (∑ i, (l.idxFun i).elim 0 Fin.val)
        + (Finset.univ.filter fun i => l.idxFun i = none).card * j.val := fun j => sum_eq l j
    generalize (Finset.univ.filter fun i => l.idxFun i = none).card = d at hd hsum
    generalize (∑ i, (l.idxFun i).elim 0 Fin.val) = c0 at hsum
    refine ⟨fun j => 1 + (c0 + d * j.val), d, c, ?_, fun j => ⟨?_, ?_, ?_⟩,
      fun i j hij => Or.inr ?_⟩
    · intro a b' hab
      have h1 : d * a.val < d * b'.val := mul_lt_mul_of_pos_left (show a.val < b'.val from hab) hd
      show 1 + (c0 + d * a.val) < 1 + (c0 + d * b'.val)
      omega
    · show 1 ≤ 1 + (c0 + d * j.val)
      omega
    · show 1 + (c0 + d * j.val) ≤ N
      rw [← hsum j]
      have hle : ∑ i, (l j i).val ≤ Fintype.card ι * k :=
        calc ∑ i, (l j i).val ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => (l j i).isLt.le
          _ = Fintype.card ι * k := by simp
      omega
    · show color (1 + (c0 + d * j.val)) = c
      rw [← hsum j]
      exact hc j
    · show 1 + (c0 + d * j.val) - (1 + (c0 + d * i.val)) = d
      rw [hij, mul_add, mul_one]
      omega
