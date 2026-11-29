import OMAReductions.R_OeisA255916_conjecture_1_R2

/-!
# Proof of `OeisA255916.conjecture_1.R2.H1`

Exhibits an explicit representation `G_7(k) + P_8(x) + P_9(y) = n` for every
`n ≤ 40`, showing `0 < OeisA255916.a n`.
-/

section

private def wits41 : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 0), (2, 0, 1), (3, 1, 1), (5, 1, 1), (4, 0, 0), (5, 0, 1), (6, 1, 1),
   (10, 0, 0), (9, 2, 0), (10, 0, 2), (11, 1, 2), (13, 1, 2), (12, 2, 0),
   (12, 0, 0), (13, 0, 1), (14, 1, 1), (19, 0, 2), (18, 2, 2), (20, 2, 2),
   (23, 0, 1), (24, 1, 1), (20, 2, 0), (21, 0, 2), (22, 1, 2), (25, 0, 3),
   (25, 3, 0), (26, 3, 1), (25, 0, 0), (26, 0, 1), (27, 1, 1), (29, 2, 2),
   (33, 3, 2), (33, 2, 3), (35, 2, 3), (33, 3, 0), (33, 2, 0), (34, 0, 2),
   (35, 1, 2), (37, 1, 3), (42, 2, 3), (41, 4, 0)]

private lemma wits41_ok :
    ∀ n : Fin 41,
      let w := wits41[n.val]!
      w.1 < 2 * n.val + 3 ∧ w.2.1 < n.val + 1 ∧ w.2.2 < n.val + 1 ∧
      Nat.generalizedPolygonalNumber 7 ((w.1 : ℤ) - (n.val + 1 : ℤ)) +
        Nat.polygonalNumber 8 w.2.1 + Nat.polygonalNumber 9 w.2.2 = n.val := by decide

private lemma a_pos_of_witness (n i x y : ℕ)
    (hi : i < 2 * n + 3) (hx : x < n + 1) (hy : y < n + 1)
    (heq : Nat.generalizedPolygonalNumber 7 ((i : ℤ) - (n + 1 : ℤ)) +
      Nat.polygonalNumber 8 x + Nat.polygonalNumber 9 y = n) :
    0 < OeisA255916.a n := by
  unfold OeisA255916.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_range.mpr hi, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_range.mpr hx, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.mpr hy, ?_⟩
  simp [heq]

theorem OMA.solution : OMA.R_OeisA255916_conjecture_1_R2.H1 := by
  intro n hn
  obtain ⟨hi, hx, hy, heq⟩ := wits41_ok ⟨n, by omega⟩
  exact a_pos_of_witness n _ _ _ hi hx hy heq

end
