import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1

-- Step Erdos940.erdos_940.variants.large_integers.R1.H3.R1.H1: hypothesis H1 of reduction Erdos940.erdos_940.variants.large_integers.R1.H3.R1
-- Credit: @eraZnus
-- H1 := (∀ r : ℕ, 5 ≤ r → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧     ∀ v : Fin r → ℕ, (∀ i, r.Full (v i)) → ∑ i, v i ≠ n) →   (     ∀ r ≥ 5, ¬ ∀ᶠ n : ℕ in atTop, ∃ S : Multiset ℕ, S.card ≤ r ∧       (∀ x ∈ S, r.Full x) ∧ n = S.sum   )

/-! If every large `n` were a sum of at most `r` `r`-full numbers, pad the summands with zeros
(`0` is vacuously `r`-full) to exactly `r` of them; the hypothesis gives arbitrarily large `n`
with no such representation. -/

open Filter

namespace OMA.E940H1

/-- A list of at most `r` numbers satisfying `P` (with `P 0`) pads with zeros to `r` summands. -/
lemma pad (P : ℕ → Prop) (h0 : P 0) : ∀ (L : List ℕ) (r : ℕ), L.length ≤ r → (∀ x ∈ L, P x) →
    ∃ v : Fin r → ℕ, (∀ i, P (v i)) ∧ ∑ i, v i = L.sum := by
  intro L
  induction L with
  | nil =>
    intro r _ _
    exact ⟨fun _ => 0, fun _ => h0, by simp⟩
  | cons x L ih =>
    intro r hr hP
    simp only [List.length_cons] at hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨v, hv, hs⟩ := ih r' (by omega) (fun y hy => hP y (List.mem_cons_of_mem x hy))
    refine ⟨Fin.cons x v, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hP x (by simp)
      · simpa using hv j
    · rw [Fin.sum_univ_succ]
      simp [hs]

end OMA.E940H1

open OMA.E940H1 in
theorem OMA.solution :
    OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1.H1 := by
  intro h r hr hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn, hno⟩ := h r hr N
  obtain ⟨S, hS, hfull, hsum⟩ := hN n hn
  obtain ⟨v, hv, hvs⟩ := pad (fun x => r.Full x) (fun _ _ => dvd_zero _) S.toList r
    (by simpa using hS) (fun x hx => hfull x (Multiset.mem_toList.1 hx))
  exact hno v hv (by rw [hvs, Multiset.sum_toList, hsum])
