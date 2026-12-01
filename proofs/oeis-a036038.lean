import OMAStatements.S_oeis_a036038

open OMA.S_oeis_a036038

private theorem parts_sum (f n m : ℕ) (l : List ℕ)
    (h : l ∈ partsAux f n m) : l.sum = n := by
  induction f generalizing n m l with
  | zero =>
    by_cases hn : n = 0
    · simp [partsAux, hn] at h ⊢
      simp [h]
    · simp [partsAux, hn] at h
  | succ f ih =>
    by_cases hn : n = 0
    · simp [partsAux, hn] at h ⊢
      simp [h]
    · simp only [partsAux, hn, if_false, List.mem_flatMap, List.mem_reverse,
        List.mem_map] at h
      obtain ⟨j, hj, r, hr, rfl⟩ := h
      have hjn : j ≤ n := by
        have h := (List.mem_range').mp hj
        omega
      simp only [List.sum_cons, ih _ _ _ hr]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a036038.main := by
  intro n _ k _ l h
  have hl : l ∈ asParts n := List.mem_of_getElem? h
  have hs : l.sum = n := parts_sum n n n l (by
    simpa only [asParts, List.mem_mergeSort] using hl)
  have hr : (asRow n)[k - 1]? = some (n.factorial / (l.map Nat.factorial).prod) := by
    simp [asRow, h]
  have hT : T n k = n.factorial / (l.map Nat.factorial).prod := by
    unfold T
    simpa [List.getD, hr]
  let d : Fin l.length →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => l[i])
  change T n k = MvPolynomial.coeff d ((∑ i : Fin l.length, MvPolynomial.X i) ^ n)
  have hd (i : Fin l.length) : d i = l[i] := by simp [d]
  have hsum : (d.sum fun _ m => m) = n := by
    rw [Finsupp.sum_fintype]
    · calc
        ∑ i : Fin l.length, d i = ∑ i : Fin l.length, l[i] :=
          Finset.sum_congr rfl (fun i _ => hd i)
        _ = l.sum := Fin.sum_univ_getElem l
        _ = n := hs
    · simp
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype, if_pos hsum, hT]
  change _ = d.multinomial
  unfold Finsupp.multinomial
  rw [show (d.sum fun _ m => id m) = n from hsum, Finsupp.prod_fintype]
  · congr 1
    calc
      (l.map Nat.factorial).prod = ∏ i : Fin l.length, (l[i]).factorial :=
        (Fin.prod_univ_fun_getElem l Nat.factorial).symm
      _ = ∏ i : Fin l.length, (d i).factorial :=
        Finset.prod_congr rfl (fun i _ => congrArg Nat.factorial (hd i).symm)
  · simp
