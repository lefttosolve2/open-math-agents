import OMAStatements.S_arxiv_2303_10711

namespace DiagonalProperty
open OMA.S_arxiv_2303_10711 FirstOrder Filter
open scoped Topology Classical
noncomputable section

private abbrev a : Fin 1 → ℕ := fun _ => 2
private def R : (signature a).Relations 2 := ⟨0, rfl⟩
private def diagonal : (signature a).Formula Unit :=
  Language.Relations.formula R (fun _ => .var ())

private def flip (n : ℕ) : Table a n ≃ Table a n where
  toFun M i v := !(M i v)
  invFun M i v := !(M i v)
  left_inv M := by funext i v; simp
  right_inv M := by funext i v; simp

private theorem count_diag {n} (M : Table a n) :
    extent diagonal M = ∑ x : Fin n, if M 0 (fun _ => x) = true then 1 else 0 := by
  letI := interpretation M
  have hr (x : Fin n) : diagonal.Realize (fun _ => x) ↔ M 0 (fun _ => x) = true :=
    @Language.Formula.realize_rel (signature a) (Fin n) (interpretation M) Unit
      (fun _ => x) 2 R (fun _ => .var ())
  simp only [extent, hr]

private theorem counts {n} (M : Table a n) :
    extent diagonal M + extent diagonal (flip n M) = n := by
  rw [count_diag, count_diag, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro x _
      change (if M 0 (fun _ => x) = true then 1 else 0) +
        (if (!(M 0 (fun _ => x))) = true then 1 else 0) = 1
      cases M 0 (fun _ => x) <;> decide
    _ = n := by simp

private theorem odd_degree (m : ℕ) : degree diagonal (2*m+1) = (1/2:ℝ) := by
  let n := 2*m+1
  let w (M : Table a n) : ℝ := if n < 2 * extent diagonal M then 1 else 0
  have hm (M : Table a n) : w M + w (flip n M) = 1 := by
    have h := counts M
    dsimp [w,n] at *
    split_ifs <;> norm_num <;> omega
  have perm : (∑ M, w M) = ∑ M, w (flip n M) :=
    Fintype.sum_equiv (flip n).symm w (w ∘ flip n) (by intro M; simp)
  have dbl : (∑ M, w M) + ∑ M, w (flip n M) = (Fintype.card (Table a n) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [hm]
  have hn : (Fintype.card (Table a n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Table a n) ≠ 0)
  change (∑ M, w M) / (Fintype.card (Table a n) : ℝ) = 1/2
  apply (div_eq_iff hn).mpr
  linarith

theorem negative : ¬ (type_of% @OMA.S_arxiv_2303_10711.main) := by
  intro law
  have ht : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (fun x => by change x ≤ 2*x+1; omega) tendsto_id
  have hh : Tendsto (degree diagonal ∘ (fun m : ℕ => 2*m+1)) atTop (𝓝 (1/2:ℝ)) := by
    simpa only [Function.comp_def,odd_degree] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1/2:ℝ)) atTop (𝓝 (1/2:ℝ)))
  rcases law 1 a (by decide) diagonal with h | h <;>
    have he := tendsto_nhds_unique (h.comp ht) hh <;> norm_num at he

end
end DiagonalProperty

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_10711.main) := DiagonalProperty.negative

