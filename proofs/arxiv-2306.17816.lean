import OMAStatements.S_arxiv_2306_17816
import Mathlib

namespace OMA.X_arxiv_2306_17816

open OMA.S_arxiv_2306_17816

private lemma quarter_add (m : ℕ) :
    quarterSquare (↑(m + 2) : ℤ) = quarterSquare (m : ℤ) + (m : ℤ) + 1 := by
  unfold quarterSquare
  push_cast
  have he : ((m : ℤ) + 2) ^ 2 = (m : ℤ) ^ 2 + 4 * (m : ℤ) + 4 := by ring
  rw [he]
  omega

private lemma half_add (m : ℕ) :
    halfSquare (↑(m + 2) : ℤ) = halfSquare (m : ℤ) + 2 * (m : ℤ) + 2 := by
  unfold halfSquare
  push_cast
  have he : ((m : ℤ) + 2) ^ 2 = (m : ℤ) ^ 2 + 4 * (m : ℤ) + 4 := by ring
  rw [he]
  omega

private lemma tlast_szero (n : ℕ) (hn : 0 < n) (h q : ℤ)
    (hr : tRegion n (↑(n - 1) : ℤ) h q) : sRegion n 0 h q := by
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hr
  unfold tRegion sRegion quarterSquare halfSquare at *
  omega

end OMA.X_arxiv_2306_17816

open OMA.S_arxiv_2306_17816 OMA.X_arxiv_2306_17816 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S hs n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hT (i : ℕ) (hin : i < n) (h q : ℤ) :
        T n i h q → tRegion n i h q := by
      induction i using Nat.strong_induction_on generalizing h q with
      | h i ii =>
        intro ht
        by_cases hn : n ≤ 2
        · interval_cases n
          · omega
          · have : i = 0 := by omega
            subst i
            obtain ⟨rfl, rfl | rfl⟩ := hs.tOne _ _ ht
            all_goals norm_num [tRegion, quarterSquare, halfSquare]
          · interval_cases i
            · obtain ⟨rfl, rfl | rfl⟩ := hs.tTwoZero _ _ ht
              all_goals norm_num [tRegion, quarterSquare, halfSquare]
            · have hb := hs.tTwoOne _ _ ht
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
              rcases hb with hb | hb | hb | hb <;> rcases hb with ⟨rfl, rfl⟩ <;>
                norm_num [tRegion, quarterSquare, halfSquare]
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          have hm : 0 < m := by omega
          cases i with
          | zero =>
            have hr := (ih m (by omega) (m - 1) (by omega) h q).2 (hs.tZero _ _ _ hm ht)
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hr
            unfold sRegion at hr
            unfold tRegion
            rw [quarter_add, half_add]
            push_cast
            omega
          | succ i =>
            obtain ht | ⟨hi, ht⟩ | ⟨rfl, e, he, ht⟩ := hs.tStep m i h q hm (by omega) ht
            · have hr := ii i (by omega) (by omega) h (q - 1) ht
              unfold tRegion at *
              push_cast at *
              omega
            · have hr := (ih m (by omega) i hi _ _).1 ht
              unfold tRegion at *
              rw [quarter_add, half_add]
              push_cast at *
              omega
            · have hr := (ih i (by omega) (i - 1) (by omega) _ _).1 ht
              rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at hr
              unfold tRegion at *
              rw [quarter_add, half_add]
              push_cast at *
              omega
    intro i hin h q
    refine ⟨hT i hin h q, ?_⟩
    induction i using Nat.strong_induction_on generalizing h q with
    | h i ii =>
      intro ht
      cases i with
      | zero =>
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hr := hT m (by omega) h q (hs.sZero m h q ht)
        apply tlast_szero (m + 1) (by omega)
        simpa using hr
      | succ i =>
        by_cases hn : n ≤ 2
        · have hn' : n = 2 := by omega
          have hi' : i = 0 := by omega
          subst n
          subst i
          have hb := hs.sTwoOne _ _ ht
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
          rcases hb with hb | hb | hb | hb | hb | hb <;> rcases hb with ⟨rfl, rfl⟩ <;>
            norm_num [sRegion, quarterSquare, halfSquare]
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          have hm : 0 < m := by omega
          obtain ht | ⟨hi, ht⟩ | ⟨rfl, e, he, ht⟩ := hs.sStep m i h q hm (by omega) ht
          · have hr := ii i (by omega) (by omega) h (q - 1) ht
            unfold sRegion at *
            push_cast at *
            omega
          · have hr := (ih m (by omega) (i - 1) (by omega) _ _).2 ht
            rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at hr
            unfold sRegion at *
            rw [quarter_add, half_add]
            push_cast at *
            omega
          · have hr := (ih m (by omega) 0 hm _ _).2 ht
            unfold sRegion at *
            rw [quarter_add, half_add]
            push_cast at *
            omega
