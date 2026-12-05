import OMAStatements.S_arxiv_2602_06011
import Mathlib

open OMA.S_arxiv_2602_06011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  have h1 : ∀ spins : C → Bool, ∏ v ∈ A, sign (spins (cluster v)) =
      ∏ c : C, sign (spins c) ^ (A.filter fun v => cluster v = c).card := by
    intro spins
    rw [← Finset.prod_fiberwise' A cluster (fun c => sign (spins c))]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [Finset.prod_const]
  have h2 : ∀ n : ℕ, ∑ b : Bool, sign b ^ n = if Even n then (2 : ℤ) else 0 := by
    intro n
    have e1 : sign true = -1 := rfl
    have e2 : sign false = 1 := rfl
    rw [Fintype.sum_bool, e1, e2, one_pow]
    split_ifs with h
    · rw [h.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; norm_num
  have h3 : ∑ spins : C → Bool,
      ∏ c : C, sign (spins c) ^ (A.filter fun v => cluster v = c).card =
      ∏ c : C, ∑ b : Bool, sign b ^ (A.filter fun v => cluster v = c).card := by
    have h := Finset.sum_prod_piFinset (ι := C) (Finset.univ : Finset Bool)
      (fun c b => sign b ^ (A.filter fun v => cluster v = c).card)
    rw [Fintype.piFinset_univ] at h
    exact h
  rw [Finset.sum_congr rfl (fun s _ => h1 s), h3, Finset.prod_congr rfl (fun c _ => h2 _)]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun c _ => if_pos (h c)), Finset.prod_const, Finset.card_univ]
  · push_neg at h
    obtain ⟨c, hc⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)
