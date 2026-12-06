import OMAStatements.S_oeis_a139437
import Mathlib.Tactic

open OMA.S_oeis_a139437

private def W (n s k : ℕ) : Prop := 0 < s ∧ s < n ∧ 0 < k ∧ k ≤ n ∧ (walk s k).2 = n ∧ ((walk s k).1 = 1 ∨ (walk s k).1 = 2 ∨ (walk s k).1 = 4)

private instance (n s k : ℕ) : Decidable (W n s k) := by unfold W; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem sm : ∀ i : Fin 42, (representations i).card = 1 ↔ (i : ℕ) ∈ ({3,5,6,8,10,11,16,17,20,23,25,32,41} : Finset ℕ) := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a139437.main := fun n => by
  by_cases hn : n < 42; · exact sm ⟨n, hn⟩
  have adv {m s k : ℕ} (h : W m s k) : W (m + 7) s (k + 3) := by
    obtain ⟨hs, hsn, hk, hkn, hsum, hc⟩ := h
    refine ⟨hs, by omega, by omega, by omega, ?_⟩
    have hw : walk s k = ((walk s k).1, m) := by rw [← hsum]
    rcases hc with c | c | c <;> rw [c] at hw <;> simp [walk, hw, collatz, Nat.add_assoc]
  have many (m : ℕ) (hm : 42 ≤ m) : ∃ s k t l : ℕ, s ≠ t ∧ W m s k ∧ W m t l := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hh : m ≤ 48
      · interval_cases m
        · exact ⟨1,18,2,18,by decide,by decide +kernel,by decide +kernel⟩
        · exact ⟨1,19,5,9,by decide,by decide +kernel,by decide +kernel⟩
        · exact ⟨2,19,16,10,by decide,by decide +kernel,by decide +kernel⟩
        · exact ⟨2,20,10,6,by decide,by decide +kernel,by decide +kernel⟩
        · exact ⟨3,6,4,19,by decide,by decide +kernel,by decide +kernel⟩
        · exact ⟨1,20,5,10,by decide,by decide +kernel,by decide +kernel⟩
        · exact ⟨3,7,4,20,by decide,by decide +kernel,by decide +kernel⟩
      · obtain ⟨s,k,t,l,hne,hsk,htl⟩ := ih (m - 7) (by omega) (by omega)
        have he : m - 7 + 7 = m := by omega
        exact ⟨s, k + 3, t, l + 3, hne, he ▸ adv hsk, he ▸ adv htl⟩
  obtain ⟨s, k, t, l, hne, hsk, htl⟩ := many n (by omega)
  have mw {a b : ℕ} (h : W n a b) : (a, b) ∈ representations n :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩, h.2.2.2.2.1⟩
  have := Finset.one_lt_card_iff.mpr ⟨(s, k), (t, l), mw hsk, mw htl, by simp [hne]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
