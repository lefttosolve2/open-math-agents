import OMAStatements.S_mo_116789
import Mathlib

open OMA.S_mo_116789

lemma sum_apply_aux (t : Multiset (Fin 1 → ℤ)) (i : Fin 1) :
    t.sum i = (t.map (fun v => v i)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  constructor
  · refine ⟨by omega, ?_⟩
    intro s hs
    obtain ⟨t', ht's, ht'c, ht'd⟩ :=
      Int.erdos_ginzburg_ziv_multiset (n := n) (s.map (fun v => v 0)) (by simp [hs])
    let e : ℤ → (Fin 1 → ℤ) := fun x _ => x
    refine ⟨t'.map e, ?_, by simp [ht'c], ?_⟩
    · have : s = (s.map (fun v => v 0)).map e := by
        rw [Multiset.map_map]
        conv_lhs => rw [← Multiset.map_id s]
        congr 1
        funext v i
        fin_cases i
        rfl
      rw [this]
      exact Multiset.map_le_map ht's
    · intro i
      fin_cases i
      rw [sum_apply_aux, Multiset.map_map]
      simpa [e] using ht'd
  · rintro m ⟨hm0, hF⟩
    by_contra hlt
    push Not at hlt
    set k := min m (n - 1) with hk
    obtain ⟨t, hts, htc, htd⟩ := hF (Multiset.replicate k (fun _ => (0 : ℤ)) +
      Multiset.replicate (m - k) (fun _ => (1 : ℤ))) (by simp; omega)
    set t' := t.map (fun v => v 0) with ht'
    have hle : t' ≤ Multiset.replicate k (0 : ℤ) + Multiset.replicate (m - k) 1 := by
      have := Multiset.map_le_map (f := fun v : Fin 1 → ℤ => v 0) hts
      simpa [Multiset.map_add, Multiset.map_replicate] using this
    have hdvd : (n : ℤ) ∣ t'.sum := by have := htd 0; rwa [sum_apply_aux] at this
    have hcard : Multiset.card t' = n := by simp [ht', htc]
    have hsplit := Multiset.filter_add_not (fun x : ℤ => x = 0) t'
    have hA : Multiset.card (t'.filter (fun x : ℤ => x = 0)) ≤ k := by
      have := Multiset.card_le_card (Multiset.filter_le_filter (fun x : ℤ => x = 0) hle)
      simpa [Multiset.filter_add, Multiset.filter_eq', Multiset.count_replicate] using this
    have hB : Multiset.card (t'.filter (fun x : ℤ => ¬ x = 0)) ≤ m - k := by
      have := Multiset.card_le_card (Multiset.filter_le_filter (fun x : ℤ => ¬ x = 0) hle)
      rw [Multiset.filter_add, Multiset.card_add] at this
      have e1 : (Multiset.replicate k (0 : ℤ)).filter (fun x => ¬ x = 0) = 0 :=
        Multiset.filter_eq_nil.2 (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; simp)
      have e2 := Multiset.card_le_card
        (Multiset.filter_le (fun x : ℤ => ¬ x = 0) (Multiset.replicate (m - k) (1 : ℤ)))
      rw [e1] at this
      simp only [Multiset.card_replicate, Multiset.card_zero, zero_add] at this e2
      omega
    have hB1 : t'.filter (fun x : ℤ => ¬ x = 0) =
        Multiset.replicate (Multiset.card (t'.filter (fun x : ℤ => ¬ x = 0))) 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun b hb => ?_⟩
      rw [Multiset.mem_filter] at hb
      have := Multiset.mem_of_le hle hb.1
      simp only [Multiset.mem_add, Multiset.mem_replicate] at this
      rcases this with h | h
      · exact absurd h.2 hb.2
      · exact h.2
    have hA0 : (t'.filter (fun x : ℤ => x = 0)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      exact (Multiset.mem_filter.1 hx).2
    have hsum : t'.sum = (Multiset.card (t'.filter (fun x : ℤ => ¬ x = 0)) : ℤ) := by
      have h3 : t'.sum = (t'.filter (fun x : ℤ => x = 0)).sum +
          (t'.filter (fun x : ℤ => ¬ x = 0)).sum := by
        rw [← Multiset.sum_add, hsplit]
      rw [h3, hA0, zero_add]
      conv_lhs => rw [hB1]
      simp
    have hc : Multiset.card (t'.filter (fun x : ℤ => x = 0)) +
        Multiset.card (t'.filter (fun x : ℤ => ¬ x = 0)) = n := by
      rw [← Multiset.card_add, hsplit, hcard]
    rw [hsum] at hdvd
    have hdvd' : n ∣ Multiset.card (t'.filter (fun x : ℤ => ¬ x = 0)) := by exact_mod_cast hdvd
    obtain ⟨q, hq⟩ := hdvd'
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · have : n ≤ n * q := Nat.le_mul_of_pos_right n h
      omega
