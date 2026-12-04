import OMAStatements.S_arxiv_2602_06011
import Mathlib

open OMA.S_arxiv_2602_06011

private lemma localSum (n : ℕ) : (∑ b : Bool, sign b ^ n) = if Even n then 2 else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : Even n
  · simp_all [sign]
  · have ho := Nat.not_even_iff_odd.mp h
    simp [sign, h, ho.neg_one_pow]

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  let n := fun c => (A.filter (fun v => cluster v = c)).card
  have hp (spins : C → Bool) : (∏ v ∈ A, sign (spins (cluster v))) = ∏ c, sign (spins c) ^ n c := by
    rw [← Finset.prod_fiberwise A cluster]
    apply Finset.prod_congr rfl
    intro c hc
    change _ = sign (spins c) ^ (A.filter _).card
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro v hv
    rw [(Finset.mem_filter.mp hv).2]
  simp_rw [hp]
  rw [← Fintype.prod_sum (fun c b => sign b ^ n c)]
  simp_rw [localSum]
  by_cases h : ∀ c, Even (n c)
  · simp [h, n] at *
  · rw [if_neg h]
    obtain ⟨c, hc⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)
