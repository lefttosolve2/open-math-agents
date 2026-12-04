import OMAStatements.S_arxiv_2302_04976
import Mathlib

open OMA.S_arxiv_2302_04976

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P ⟨hRirr, hRtr⟩ ⟨hPirr, hPtr⟩ hRas hPtot hRP
  classical
  let Q : Fin n → Fin n → Prop := fun i j => R i j ∨ (P i j ∧ ¬ P j i)
  have hQP : ∀ i j, Q i j → P i j := fun i j h => h.elim (hRP ·) (·.1)
  have hQirr : ∀ i, ¬ Q i i := fun i h => h.elim (hRirr i) (fun h => hPirr i h.1)
  have hQtr : ∀ i j k, Q i j → Q j k → Q i k := by
    intro i j k hij hjk
    have hPij := hQP i j hij
    have hPjk := hQP j k hjk
    have hij' : i ≠ j := fun h => hPirr i (h ▸ hPij)
    have hjk' : j ≠ k := fun h => hPirr j (h ▸ hPjk)
    rcases hij with hij | ⟨-, hnji⟩ <;> rcases hjk with hjk | ⟨-, hnkj⟩
    · have hik : i ≠ k := fun h => hRas hij (h ▸ hjk)
      exact Or.inl (hRtr hik hij hjk)
    · have hik : i ≠ k := fun h => hnkj (h ▸ hPij)
      refine Or.inr ⟨hPtr hik hPij hPjk, fun hki => hnkj (hPtr hjk'.symm hki hPij)⟩
    · have hik : i ≠ k := fun h => hnji (hRP (h ▸ hjk))
      refine Or.inr ⟨hPtr hik hPij hPjk, fun hki => hnji (hPtr hij'.symm hPjk hki)⟩
    · have hik : i ≠ k := fun h => hnji (h ▸ hPjk)
      refine Or.inr ⟨hPtr hik hPij hPjk, fun hki => hnji (hPtr hij'.symm hPjk hki)⟩
  -- number of Q-predecessors
  let c : Fin n → ℕ := fun i => (Finset.univ.filter fun k => Q k i).card
  have hc : ∀ i j, Q i j → c i < c j := by
    intro i j hij
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.mpr ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hQtr k i j hk hij
    · simpa using hij
    · simpa using hQirr i
  let key : Fin n → ℕ := fun i => c i * n + i.val
  have hkey_lt : ∀ i j, c i < c j → key i < key j := by
    intro i j h
    have : c i * n + n ≤ c j * n := by nlinarith
    have := i.isLt
    simp only [key]; omega
  have hkey_inj : Function.Injective key := by
    intro i j h
    simp only [key] at h
    have hi := i.isLt
    have hj := j.isLt
    have h1 : (c i * n + i.val) / n = c i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
    have h2 : (c j * n + j.val) / n = c j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
    have hcij : c i = c j := by rw [← h1, ← h2, h]
    apply Fin.ext
    rw [hcij] at h
    omega
  -- rank by key
  let rk : Fin n → ℕ := fun i => (Finset.univ.filter fun j => key j < key i).card
  have hrk_lt : ∀ i, rk i < n := by
    intro i
    calc rk i < (Finset.univ : Finset (Fin n)).card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨i, Finset.mem_univ _, ?_⟩
          simp
      _ = n := by simp
  have hrk_mono : ∀ i j, key i < key j → rk i < rk j := by
    intro i j h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.mpr ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans h
    · simpa using h
    · simp
  let f : Fin n → Fin n := fun i => ⟨rk i, hrk_lt i⟩
  have hf_lt : ∀ i j, f i < f j ↔ key i < key j := by
    intro i j
    constructor
    · intro h
      by_contra hn
      push Not at hn
      rcases eq_or_lt_of_le hn with he | he
      · rw [hkey_inj he] at h; exact lt_irrefl _ h
      · exact absurd (hrk_mono j i he) (not_lt.mpr (le_of_lt (Fin.lt_def.mp h)))
    · intro h; exact Fin.lt_def.mpr (hrk_mono i j h)
  have hf_inj : Function.Injective f := by
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hkey_inj e)) with h' | h'
    · have := (hf_lt i j).mpr h'; rw [h] at this; exact lt_irrefl _ this
    · have := (hf_lt j i).mpr h'; rw [h] at this; exact lt_irrefl _ this
  let w : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨w, fun i j hij => ?_, fun i j hij => ?_⟩
  · exact (hf_lt i j).mpr (hkey_lt i j (hc i j (Or.inl hij)))
  · have hk := (hf_lt i j).mp hij
    have hne : i ≠ j := fun h => by rw [h] at hk; exact lt_irrefl _ hk
    rcases hPtot hne with h | h
    · exact h
    · by_contra hnij
      have := hkey_lt j i (hc j i (Or.inr ⟨h, hnij⟩))
      omega
