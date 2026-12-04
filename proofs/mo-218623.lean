import OMAStatements.S_mo_218623

-- Problem: mo-218623, the lcm-indexed signed table computes the inclusion-exclusion sum
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: induction on the list, for an arbitrary weight g of the lcm instead of 1 / lcm.

open OMA.S_mo_218623

theorem OMAAux218623_lcmTable_cons (a : ℕ) (xs : List ℕ) :
    lcmTable (a :: xs) = lcmTable xs - (lcmTable xs).mapDomain (Nat.lcm a) := rfl

theorem OMAAux218623_sum_neg (l : List (List ℕ)) (f h : List ℕ → ℚ)
    (hfh : ∀ ys, h ys = - f ys) : (l.map h).sum = - (l.map f).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, ih, hfh]
    ring

theorem OMAAux218623_key (xs : List ℕ) : ∀ g : ℕ → ℚ,
    (lcmTable xs).sum (fun d c => (c : ℚ) * g d) =
      (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * g (ys.foldr Nat.lcm 1)).sum := by
  induction xs with
  | nil =>
    intro g
    have h0 : lcmTable [] = Finsupp.single 1 1 := rfl
    rw [h0, Finsupp.sum_single_index (h := fun (d : ℕ) (c : ℤ) => (c : ℚ) * g d) (by simp)]
    simp
  | cons a xs ih =>
    intro g
    have h1 := ih g
    have h2 : (lcmTable xs).sum (fun d c => (c : ℚ) * g (Nat.lcm a d)) =
        (xs.sublists'.map fun ys =>
          (-1 : ℚ) ^ ys.length * g (Nat.lcm a (ys.foldr Nat.lcm 1))).sum :=
      ih (fun d => g (Nat.lcm a d))
    have h3 : ((xs.sublists'.map (List.cons a)).map fun ys =>
          (-1 : ℚ) ^ ys.length * g (ys.foldr Nat.lcm 1)).sum =
        - (xs.sublists'.map fun ys =>
          (-1 : ℚ) ^ ys.length * g (Nat.lcm a (ys.foldr Nat.lcm 1))).sum := by
      rw [List.map_map]
      apply OMAAux218623_sum_neg
      intro ys
      simp only [Function.comp_apply, List.length_cons, List.foldr_cons]
      ring
    have h4 : (lcmTable xs - (lcmTable xs).mapDomain (Nat.lcm a)).sum
          (fun d c => (c : ℚ) * g d) =
        (lcmTable xs).sum (fun d c => (c : ℚ) * g d) -
          ((lcmTable xs).mapDomain (Nat.lcm a)).sum (fun d c => (c : ℚ) * g d) :=
      Finsupp.sum_sub_index (h := fun (d : ℕ) (c : ℤ) => (c : ℚ) * g d)
        (fun d b₁ b₂ => by push_cast; ring)
    have h5 : ((lcmTable xs).mapDomain (Nat.lcm a)).sum (fun d c => (c : ℚ) * g d) =
        (lcmTable xs).sum (fun d c => (c : ℚ) * g (Nat.lcm a d)) :=
      Finsupp.sum_mapDomain_index (h := fun (d : ℕ) (c : ℤ) => (c : ℚ) * g d)
        (fun b => by simp) (fun b m₁ m₂ => by push_cast; ring)
    rw [OMAAux218623_lcmTable_cons, h4, h5, h1, h2, List.sublists'_cons, List.map_append,
      List.sum_append, h3]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro xs
  have h := OMAAux218623_key xs (fun d => 1 / (d : ℚ))
  simp only [mul_one_div] at h
  unfold density
  exact congrArg (fun t : ℚ => 1 - t) h
