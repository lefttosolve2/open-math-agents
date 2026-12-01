import OMAStatements.S_arxiv_2507_21505
import Mathlib

open OMA.S_arxiv_2507_21505

private abbrev g (i : Fin 3) : G := PresentedGroup.of i

private lemma relA : g 1 * g 0 * (g 1)⁻¹ = g 0 ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 2)⁻¹) (by simp [rels])
  apply mul_inv_eq_one.mp
  simpa only [g, PresentedGroup.of, map_mul, map_inv, map_pow] using h

private lemma relB : g 2 * g 0 * (g 2)⁻¹ = g 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹) (by simp [rels])
  apply mul_inv_eq_one.mp
  simpa only [g, PresentedGroup.of, map_mul, map_inv] using h

private lemma con (n : ℕ) : g 1 ^ n * g 0 * (g 1 ^ n)⁻¹ = g 0 ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = g 1 * (g 1 ^ n * g 0 * (g 1 ^ n)⁻¹) * (g 1)⁻¹ := by rw [pow_succ']; group
      _ = (g 1 * g 0 * (g 1)⁻¹) ^ (2 ^ n) := by rw [ih, conj_pow]
      _ = _ := by rw [relA, ← pow_mul, pow_succ']

private lemma invword (w : List (Fin 3 × Bool)) : ∃ v : List (Fin 3 × Bool), v.length = w.length ∧ (v.map letter).prod = (w.map letter).prod⁻¹ := by
  induction w with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons p w ih =>
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨v ++ [(p.1, !p.2)], by simp [hv], ?_⟩
    obtain ⟨i,f⟩ := p
    cases f <;> simp [letter, he]

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_21505.main := by
  intro m
  induction m with
  | zero => exact ⟨[(0,true)], by decide, by simp [letter, tower]⟩
  | succ m ih =>
    obtain ⟨w, hw, he⟩ := ih
    let c : List (Fin 3 × Bool) := [(2,true)] ++ w ++ [(2,false)]
    have hc : (c.map letter).prod = g 1 ^ tower m := by
      calc
        _ = g 2 * g 0 ^ tower m * (g 2)⁻¹ := by simp [c, he, letter, g, mul_assoc]
        _ = _ := by rw [← conj_pow, relB]
    obtain ⟨v, hv, hve⟩ := invword c
    refine ⟨c ++ [(0,true)] ++ v, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, hv, c] at *
      rw [pow_succ]
      omega
    · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hve, hc]
      exact con (tower m)
