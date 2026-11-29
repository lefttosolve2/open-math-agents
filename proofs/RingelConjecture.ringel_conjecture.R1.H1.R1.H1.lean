import OMAReductions.R_RingelConjecture_ringel_conjecture_R1_H1_R1

-- Step RingelConjecture.ringel_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction RingelConjecture.ringel_conjecture.R1.H1.R1
-- Credit: @dogaozden

theorem OMA.GracefulPath.g_le (m k : ℕ) (hk : k ≤ m) : (if k % 2 = 0 then k / 2 else m - k / 2) ≤ m := by
  split_ifs <;> omega

theorem OMA.GracefulPath.g_inj (m a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (h : (if a % 2 = 0 then a / 2 else m - a / 2) = (if b % 2 = 0 then b / 2 else m - b / 2)) : a = b := by
  split_ifs at h <;> omega

theorem OMA.GracefulPath.g_diff (m k : ℕ) (hk : k + 1 ≤ m) :
    Int.natAbs ((((if k % 2 = 0 then k / 2 else m - k / 2 : ℕ)) : ℤ) - ((if (k + 1) % 2 = 0 then (k + 1) / 2 else m - (k + 1) / 2 : ℕ) : ℤ)) = m - k := by
  have key : (((if k % 2 = 0 then k / 2 else m - k / 2 : ℕ) : ℤ) - ((if (k + 1) % 2 = 0 then (k + 1) / 2 else m - (k + 1) / 2 : ℕ) : ℤ) = (m - k : ℕ) ∨
      ((if k % 2 = 0 then k / 2 else m - k / 2 : ℕ) : ℤ) - ((if (k + 1) % 2 = 0 then (k + 1) / 2 else m - (k + 1) / 2 : ℕ) : ℤ) = -((m - k : ℕ) : ℤ)) := by
    split_ifs <;> push_cast [*] <;> omega
  rcases key with h | h <;> rw [h] <;> simp

theorem OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1.H1_holds :
    OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1.H1 := by
  intro V _ _ T _ hT hp
  obtain ⟨e, he⟩ := hp
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  set m := T.edgeFinset.card with hm
  have hlt : ∀ v, (e v : ℕ) ≤ m := fun v => by have := (e v).isLt; omega
  refine ⟨fun v => if (e v : ℕ) % 2 = 0 then (e v : ℕ) / 2 else m - (e v : ℕ) / 2, ?_, ?_, ?_⟩
  · intro a b hab
    exact e.injective (Fin.ext (OMA.GracefulPath.g_inj m _ _ (hlt a) (hlt b) hab))
  · intro v; exact OMA.GracefulPath.g_le m _ (hlt v)
  · ext x
    simp only [Finset.mem_image, Finset.mem_Icc, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨s, hs, rfl⟩
      induction s using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, he] at hs
        simp only [Sym2.lift_mk]
        rcases hs with h | h
        · have hd := OMA.GracefulPath.g_diff m (e u) (by have := hlt v; omega)
          rw [← h]
          rw [hd]; omega
        · have hd := OMA.GracefulPath.g_diff m (e v) (by have := hlt u; omega)
          rw [h] at hd
          rw [← Int.natAbs_neg, neg_sub, hd]; omega
    · rintro ⟨h1, h2⟩
      have hk1 : m - x + 1 < Fintype.card V := by omega
      have hk0 : m - x < Fintype.card V := by omega
      refine ⟨s(e.symm ⟨m - x, hk0⟩, e.symm ⟨m - x + 1, hk1⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet, he]
        left; simp
      · simp only [Sym2.lift_mk, Equiv.apply_symm_apply]
        rw [OMA.GracefulPath.g_diff m (m - x) (by omega)]
        omega
