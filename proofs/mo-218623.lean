import OMAStatements.S_mo_218623
import Mathlib

namespace OMA.S_mo_218623

lemma lcmTable_cons (a : ℕ) (xs : List ℕ) :
    lcmTable (a :: xs) = lcmTable xs - (lcmTable xs).mapDomain (Nat.lcm a) := rfl

lemma list_sum_map_neg' {α : Type} (l : List α) (g : α → (ℕ →₀ ℤ)) :
    (l.map (fun y => - g y)).sum = - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

lemma mapDomain_list_sum {α : Type} (f : ℕ → ℕ) (l : List α) (g : α → (ℕ →₀ ℤ)) :
    Finsupp.mapDomain f (l.map g).sum = (l.map (fun y => Finsupp.mapDomain f (g y))).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.mapDomain_add, ih]

lemma lcmTable_eq (xs : List ℕ) :
    lcmTable xs = (xs.sublists'.map
      (fun ys => Finsupp.single (ys.foldr Nat.lcm 1) ((-1 : ℤ) ^ ys.length))).sum := by
  induction xs with
  | nil => simp [lcmTable]
  | cons a xs ih =>
    have key : (lcmTable xs).mapDomain (Nat.lcm a) =
        - ((xs.sublists'.map (List.cons a)).map
          (fun ys => Finsupp.single (ys.foldr Nat.lcm 1) ((-1 : ℤ) ^ ys.length))).sum := by
      rw [ih, mapDomain_list_sum, List.map_map, ← list_sum_map_neg']
      congr 1
      apply List.map_congr_left
      intro ys _
      simp [Finsupp.mapDomain_single, pow_succ]
    rw [lcmTable_cons, List.sublists'_cons, List.map_append, List.sum_append, key, ← ih]
    abel

noncomputable def phi : (ℕ →₀ ℤ) →+ ℚ :=
  Finsupp.liftAddHom
    (fun d : ℕ => (AddMonoidHom.mulRight ((d : ℚ)⁻¹)).comp (Int.castAddHom ℚ))

lemma phi_apply (T : ℕ →₀ ℤ) : phi T = T.sum (fun d c => (c : ℚ) / d) := by
  rw [phi, Finsupp.liftAddHom_apply]
  apply Finsupp.sum_congr
  intro d _
  simp [div_eq_mul_inv]

lemma phi_single (d : ℕ) (c : ℤ) : phi (Finsupp.single d c) = (c : ℚ) / d := by
  simp [phi, div_eq_mul_inv]

end OMA.S_mo_218623

open OMA.S_mo_218623 in
theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro xs
  unfold density
  congr 1
  rw [← phi_apply, lcmTable_eq, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ys _
  simp [phi_single]
