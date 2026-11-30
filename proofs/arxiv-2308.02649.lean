import OMAStatements.S_arxiv_2308_02649

open OMA.S_arxiv_2308_02649

namespace OMA.P_arxiv_2308_02649

lemma rev_ne {m : ℕ} (k : Fin (2 * m)) : Fin.rev k ≠ k := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_rev] at this
  omega

lemma all_pairs {n : ℕ} (f : Fin (2 * n) → ℤ) (w : ℤ)
    (h : ∀ i : Fin (2 * n), (i : ℕ) < n → f i + f (Fin.rev i) = w) :
    ∀ k : Fin (2 * n), f k + f (Fin.rev k) = w := by
  intro k
  by_cases hk : (k : ℕ) < n
  · exact h k hk
  · have h2 : ((Fin.rev k : Fin (2 * n)) : ℕ) < n := by rw [Fin.val_rev]; omega
    have := h (Fin.rev k) h2
    rw [Fin.rev_rev] at this
    linarith

lemma key {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (hσ : σ ∈ W0 n) (i : Fin (2 * n)) :
    σ (Fin.rev i) = Fin.rev (σ i) := by
  classical
  by_contra hne
  set j := σ i with hj
  let l : Fin (2 * n) → ℤ := fun k => (if k = j then 1 else 0) - (if k = Fin.rev j then 1 else 0)
  have hjr : Fin.rev j ≠ j := rev_ne j
  have hl : l ∈ X0 n := by
    refine ⟨0, fun k _ => ?_⟩
    simp only [l]
    have e1 : (Fin.rev k = j) ↔ (k = Fin.rev j) := by
      constructor <;> intro h <;> [rw [← h, Fin.rev_rev]; rw [h, Fin.rev_rev]]
    have e2 : (Fin.rev k = Fin.rev j) ↔ (k = j) := Fin.rev_inj
    by_cases a : k = j <;> by_cases b : k = Fin.rev j <;> simp [a, b, e1, e2, hjr, hjr.symm]
  obtain ⟨w, hw⟩ := hσ l hl
  have hall := all_pairs _ w hw
  -- at k = i
  have h1 := hall i
  simp only [act] at h1
  have hri : σ (Fin.rev i) ≠ j := by
    intro h; exact rev_ne i (σ.injective (h.trans hj))
  have hv1 : l (σ i) = 1 := by simp [l, ← hj, hjr.symm]
  have hv2 : l (σ (Fin.rev i)) = 0 := by simp [l, hri, hne]
  rw [hv1, hv2] at h1
  -- at k = m with σ m = rev j
  set m := σ.symm (Fin.rev j) with hm
  have hsm : σ m = Fin.rev j := by simp [hm]
  have h2 := hall m
  simp only [act] at h2
  have hrm1 : σ (Fin.rev m) ≠ j := by
    intro h
    have : Fin.rev m = i := σ.injective (h.trans hj)
    apply hne
    rw [← this, Fin.rev_rev, hsm]
  have hrm2 : σ (Fin.rev m) ≠ Fin.rev j := by
    intro h; exact rev_ne m (σ.injective (h.trans hsm.symm))
  have hv3 : l (σ m) = -1 := by simp [l, hsm, hjr]
  have hv4 : l (σ (Fin.rev m)) = 0 := by simp [l, hrm1, hrm2]
  rw [hv3, hv4] at h2
  omega

end OMA.P_arxiv_2308_02649

open OMA.P_arxiv_2308_02649

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i _
  rw [key σ hσ i, Fin.val_rev]
  have := (σ i).isLt
  omega
