import OMAStatements.S_mo_487408

namespace OMA.P487408

open OMA.S_mo_487408

lemma absdev (a b : ℝ) : abs (abs (a+b) - abs a) ≤ |b| := by
  simpa using abs_abs_sub_abs_le (a+b) a

abbrev W := Fin 2 → ℝ
abbrev U := (Set.univ : Set W)
def pt (x y : ℝ) : U := ⟨![x,y], Set.mem_univ _⟩
def target (p : U) : ℝ := max 0 (max ((p : W) 0) ((p : W) 1))
def forms (i : Fin 3) (p : U) : ℝ := if i = 0 then 0 else if i = 1 then (p : W) 0 else (p : W) 1

lemma target_mem : target ∈ maxAffine (Set.univ : Set W) 3 (by omega) := by
  refine ⟨forms, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨0, 0, by intro x; simp [forms, affine, dotProduct]⟩
    · exact ⟨![1,0], 0, by intro x; simp [forms, affine, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨![0,1], 0, by intro x; simp [forms, affine, dotProduct, Fin.sum_univ_two]⟩
  · intro x
    apply le_antisymm
    · apply max_le
      · exact Finset.le_sup' (fun k => forms k x) (Finset.mem_univ (0 : Fin 3))
      · apply max_le
        · exact Finset.le_sup' (fun k => forms k x) (Finset.mem_univ (1 : Fin 3))
        · exact Finset.le_sup' (fun k => forms k x) (Finset.mem_univ (2 : Fin 3))
    · apply Finset.sup'_le
      intro i hi
      fin_cases i <;> simp [forms, target]

end OMA.P487408

open OMA.S_mo_487408 OMA.P487408

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487408.main) := by
  intro h
  have hf := h 2 Set.univ isClosed_univ 3 (by omega) target_mem
  obtain ⟨g, hg, hclose⟩ := hf 1 (by norm_num)
  obtain ⟨m, hm, L, hL, u, b, hu⟩ := hg
  choose v c hc using hL
  have hgform (x : U) : g x = (u ⬝ᵥ (x : W) + b) + ∑ i, |v i ⬝ᵥ (x : W) + c i| := by
    have h0 := hu x
    simp only [hc] at h0
    linarith
  let E : ℝ := ∑ i : Fin m, |c i|
  have herr (x : U) :
      |g x - ((u ⬝ᵥ (x : W) + b) + ∑ i, |v i ⬝ᵥ (x : W)|)| ≤ E := by
    rw [hgform]
    have heq : ((u ⬝ᵥ (x : W) + b) + ∑ i, |v i ⬝ᵥ (x : W) + c i|) -
        ((u ⬝ᵥ (x : W) + b) + ∑ i, |v i ⬝ᵥ (x : W)|) =
        ∑ i, (|v i ⬝ᵥ (x : W) + c i| - |v i ⬝ᵥ (x : W)|) := by rw [Finset.sum_sub_distrib]; ring
    rw [heq]
    calc
      _ ≤ ∑ i : Fin m, abs (abs (v i ⬝ᵥ (x : W) + c i) - abs (v i ⬝ᵥ (x : W))) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ E := Finset.sum_le_sum (fun i _ => absdev _ _)
  have hE : 0 ≤ E := Finset.sum_nonneg (by intro i hi; positivity)
  let t : ℝ := 10 * (E + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have c1 := abs_lt.mp (hclose (pt t 0))
  have c2 := abs_lt.mp (hclose (pt (-t) 0))
  have c3 := abs_lt.mp (hclose (pt 0 t))
  have c4 := abs_lt.mp (hclose (pt 0 (-t)))
  have c5 := abs_lt.mp (hclose (pt t t))
  have c6 := abs_lt.mp (hclose (pt (-t) (-t)))
  have e1 := abs_le.mp (herr (pt t 0))
  have e2 := abs_le.mp (herr (pt (-t) 0))
  have e3 := abs_le.mp (herr (pt 0 t))
  have e4 := abs_le.mp (herr (pt 0 (-t)))
  have e5 := abs_le.mp (herr (pt t t))
  have e6 := abs_le.mp (herr (pt (-t) (-t)))
  simp [target, pt, max_eq_left_of_lt ht, max_eq_right_of_lt ht, le_of_lt ht] at c1 c2 c3 c4 c5 c6
  simp [pt, dotProduct, Fin.sum_univ_two, abs_neg, mul_neg, add_neg] at e1 e2 e3 e4 e5 e6
  simp only [← neg_add, abs_neg] at e6
  rcases c1 with ⟨c1a,c1b⟩
  rcases c2 with ⟨c2a,c2b⟩
  rcases c3 with ⟨c3a,c3b⟩
  rcases c4 with ⟨c4a,c4b⟩
  rcases c5 with ⟨c5a,c5b⟩
  rcases c6 with ⟨c6a,c6b⟩
  rcases e1 with ⟨e1a,e1b⟩
  rcases e2 with ⟨e2a,e2b⟩
  rcases e3 with ⟨e3a,e3b⟩
  rcases e4 with ⟨e4a,e4b⟩
  rcases e5 with ⟨e5a,e5b⟩
  rcases e6 with ⟨e6a,e6b⟩
  dsimp [t] at *
  linarith

