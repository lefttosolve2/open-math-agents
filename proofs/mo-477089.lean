import OMAStatements.S_mo_477089

-- L' = {(a, b) : a + 2b ≡ 0 (mod m)} with m = 5 resp. 7: the cluster points have pairwise
-- different residues a + 2b mod m, covering all residues.

namespace OMA.P477089

/-- The sublattice `a + 2b ≡ 0 (mod m)`. -/
def sub (m : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | (z.1 + 2 * z.2) % m = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *
    rw [show x.1 + y.1 + 2 * (x.2 + y.2) = (x.1 + 2 * x.2) + (y.1 + 2 * y.2) by omega,
      Int.add_emod, hx, hy]
    simp
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at *
    rw [show -x.1 + 2 * -x.2 = -(x.1 + 2 * x.2) by omega]
    exact Int.emod_eq_zero_of_dvd ((Int.dvd_neg).2 (Int.dvd_of_emod_eq_zero hx))

theorem mem_sub (m : ℤ) (z : ℤ × ℤ) : z ∈ sub m ↔ (z.1 + 2 * z.2) % m = 0 := Iff.rfl

end OMA.P477089

open OMA.S_mo_477089 OMA.P477089 in
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  refine ⟨⟨sub 5, fun z => ?_⟩, ⟨sub 7, fun z => ?_⟩⟩
  · obtain ⟨a, b⟩ := z
    have hr : (a + 2 * b) % 5 = 0 ∨ (a + 2 * b) % 5 = 1 ∨ (a + 2 * b) % 5 = 2 ∨
        (a + 2 * b) % 5 = 3 ∨ (a + 2 * b) % 5 = 4 := by omega
    have huniq : ∀ q q' : (ℤ × ℤ) × (ℤ × ℤ), (q.1 ∈ sub 5 ∧ q.2 ∈ plus ∧ q.1 + q.2 = (a, b)) →
        (q'.1 ∈ sub 5 ∧ q'.2 ∈ plus ∧ q'.1 + q'.2 = (a, b)) → q = q' := by
      rintro ⟨⟨l1, l2⟩, ⟨p1, p2⟩⟩ ⟨⟨l1', l2'⟩, ⟨p1', p2'⟩⟩ ⟨hl, hp, he⟩ ⟨hl', hp', he'⟩
      simp only [mem_sub, plus, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Prod.mk_add_mk] at hl hp he hl' hp' he' ⊢
      omega
    rcases hr with h | h | h | h | h
    · refine ⟨((a, b), (0, 0)), ⟨?_, by simp [plus], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [plus], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a - 1, b), (1, 0)), ⟨?_, by simp [plus], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [plus], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a, b - 1), (0, 1)), ⟨?_, by simp [plus], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [plus], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a, b + 1), (0, -1)), ⟨?_, by simp [plus], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [plus], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a + 1, b), (-1, 0)), ⟨?_, by simp [plus], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [plus], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
  · obtain ⟨a, b⟩ := z
    have hr : (a + 2 * b) % 7 = 0 ∨ (a + 2 * b) % 7 = 1 ∨ (a + 2 * b) % 7 = 2 ∨
        (a + 2 * b) % 7 = 3 ∨ (a + 2 * b) % 7 = 4 ∨ (a + 2 * b) % 7 = 5 ∨
        (a + 2 * b) % 7 = 6 := by omega
    have huniq : ∀ q q' : (ℤ × ℤ) × (ℤ × ℤ), (q.1 ∈ sub 7 ∧ q.2 ∈ rosette ∧ q.1 + q.2 = (a, b)) →
        (q'.1 ∈ sub 7 ∧ q'.2 ∈ rosette ∧ q'.1 + q'.2 = (a, b)) → q = q' := by
      rintro ⟨⟨l1, l2⟩, ⟨p1, p2⟩⟩ ⟨⟨l1', l2'⟩, ⟨p1', p2'⟩⟩ ⟨hl, hp, he⟩ ⟨hl', hp', he'⟩
      simp only [mem_sub, rosette, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Prod.mk_add_mk] at hl hp he hl' hp' he' ⊢
      omega
    rcases hr with h | h | h | h | h | h | h
    · refine ⟨((a, b), (0, 0)), ⟨?_, by simp [rosette], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [rosette], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a - 1, b), (1, 0)), ⟨?_, by simp [rosette], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [rosette], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a, b - 1), (0, 1)), ⟨?_, by simp [rosette], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [rosette], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a - 1, b - 1), (1, 1)), ⟨?_, by simp [rosette], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [rosette], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a + 1, b + 1), (-1, -1)), ⟨?_, by simp [rosette], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [rosette], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a, b + 1), (0, -1)), ⟨?_, by simp [rosette], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [rosette], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
    · refine ⟨((a + 1, b), (-1, 0)), ⟨?_, by simp [rosette], by simp⟩, fun q hq => huniq q _ hq
        ⟨?_, by simp [rosette], by simp⟩⟩ <;> simp only [mem_sub] <;> omega
