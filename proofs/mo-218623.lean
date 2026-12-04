import OMAStatements.S_mo_218623

namespace OMA.X_mo_218623
open OMA.S_mo_218623

theorem key : ∀ (xs : List ℕ) (φ : ℕ → ℚ),
    (lcmTable xs).sum (fun d c => (c : ℚ) * φ d) =
      (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * φ (ys.foldr Nat.lcm 1)).sum := by
  intro xs
  induction xs with
  | nil => intro φ; simp [lcmTable]
  | cons a xs ih =>
    intro φ
    have h1 : lcmTable (a :: xs) = lcmTable xs - (lcmTable xs).mapDomain (Nat.lcm a) := rfl
    rw [h1, Finsupp.sum_sub_index (by intro d b c; push_cast; ring),
      Finsupp.sum_mapDomain_index (by intro d; simp) (by intro d b c; push_cast; ring)]
    rw [ih φ, ih (fun d => φ (Nat.lcm a d)), List.sublists'_cons]
    simp only [List.map_append, List.sum_append, List.map_map]
    have e : ∀ l : List (List ℕ), (l.map fun ys => (-1 : ℚ) ^ (a :: ys).length * φ ((a :: ys).foldr Nat.lcm 1)).sum
        = - (l.map fun ys => (-1 : ℚ) ^ ys.length * φ (Nat.lcm a (ys.foldr Nat.lcm 1))).sum := by
      intro l; induction l with
      | nil => simp
      | cons y l ihl =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihl]
        simp only [List.length_cons, List.foldr_cons, pow_succ]; ring
    simp only [Function.comp_def]
    rw [e, sub_eq_add_neg]

end OMA.X_mo_218623

open OMA.S_mo_218623 in
theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro xs
  have := OMA.X_mo_218623.key xs (fun d => 1 / (d : ℚ))
  simp only [mul_one_div] at this
  rw [density, this]
