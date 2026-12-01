import OMAStatements.S_mo_428578

open OMA.S_mo_428578

private def form {n : ℕ} (b : Fin n → ℝ) : (Fin n → ℤ) →+ ℝ where
  toFun z := ∑ j, b j * (z j : ℝ)
  map_zero' := by simp
  map_add' x y := by
    simp [Int.cast_add, mul_add, Finset.sum_add_distrib]

 theorem OMA.solution : type_of% @OMA.S_mo_428578.main := by
  classical
  intro m n a hn hpos hat
  obtain ⟨ell, hell⟩ := hpos
  let A := fun i => form (a i)
  have hmem (x : Fin n → ℤ) : x ∈ H a ↔ ∀ i, 0 ≤ A i x := Iff.rfl
  let w : (Fin n → ℤ) →+ ℝ := ∑ i, A i
  have hw (x : Fin n → ℤ) : w x = ∑ i, A i x := by
    simp [w]
  have hle (x : Fin n → ℤ) (hx : x ∈ H a) (i : Fin m) : A i x ≤ w x := by
    rw [hw]
    exact Finset.single_le_sum (fun j _ => (hmem x).mp hx j) (Finset.mem_univ i)
  have hrow (x : Fin n → ℤ) (hx : x ∈ H a) (hnz : x ≠ 0) : ∃ i, 0 < A i x := by
    by_contra! h
    have hz (i : Fin m) : A i x = 0 := le_antisymm (h i) ((hmem x).mp hx i)
    have hm : -x ∈ H a := (hmem _).mpr fun i => by rw [map_neg, hz, neg_zero]
    have hp : 0 < form ell x := hell x hx hnz
    have hn : 0 < form ell (-x) := hell (-x) hm (neg_ne_zero.mpr hnz)
    rw [map_neg] at hn
    linarith
  let support (x : Fin n → ℤ) : Finset (Fin m) := Finset.univ.filter (fun i => 0 < A i x)
  have hs (x : Fin n → ℤ) (i : Fin m) : i ∈ support x ↔ 0 < A i x := by simp [support]
  let rep (s : Finset (Fin m)) : Fin n → ℤ :=
    if h : ∃ p, IsAtom a p ∧ support p = s then h.choose else 0
  have hr (s : Finset (Fin m)) (h : ∃ p, IsAtom a p ∧ support p = s) :
      IsAtom a (rep s) ∧ support (rep s) = s := by
    simpa [rep, dif_pos h] using h.choose_spec
  let values (s : Finset (Fin m)) : Finset ℝ :=
    (support (rep s)).image (fun i => A i (rep s))
  let allValues : Finset ℝ := insert 1 (Finset.univ.biUnion values)
  have hne : allValues.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := allValues.min' hne
  have hd : 0 < d := by
    have h : d ∈ allValues := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; norm_num
    · obtain ⟨s, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact (hs _ _).mp hi
  have hdrow (s : Finset (Fin m)) (i : Fin m) (hi : 0 < A i (rep s)) :
      d ≤ A i (rep s) := by
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, (hs _ _).mpr hi, rfl⟩⟩
  have hb (x : Fin n → ℤ) (hx : IsAtom a x) : d ≤ w x := by
    by_contra! hsmall
    let s := support x
    let p := rep s
    have hp := hr s ⟨x, hx, rfl⟩
    have hp' : IsAtom a p := hp.1
    have hc (i : Fin m) : A i x ≤ A i p := by
      by_cases hi : i ∈ s
      · have hip : i ∈ support p := by rw [show support p = s from hp.2]; exact hi
        exact ((hle x hx.1 i).trans_lt (hsmall.trans_le (hdrow s i ((hs _ _).mp hip)))).le
      · have hix : ¬ 0 < A i x := fun hxpos => hi ((hs _ _).mpr hxpos)
        exact (le_of_not_gt hix).trans ((hmem p).mp hp'.1 i)
    have hdiff : p - x ∈ H a := (hmem _).mpr fun i => by
      rw [map_sub]
      exact sub_nonneg.mpr (hc i)
    have hdecomp : p = x + (p - x) := by abel
    have heq : p = x := sub_eq_zero.mp ((hp'.2.2 x hx.1 (p - x) hdiff hdecomp).resolve_left hx.2.1)
    obtain ⟨i, hi⟩ := hrow p hp'.1 hp'.2.1
    exact (not_lt_of_ge ((hdrow s i hi).trans ((hle x hx.1 i).trans' (by rw [← heq])))) hsmall
  refine ⟨hat, ?_⟩
  intro z hz
  obtain ⟨N, hN⟩ := exists_nat_gt (w z / d)
  refine ⟨N, ?_⟩
  intro l hl he
  have hc : (l.length : ℝ) * d ≤ w z := by
    have hh := List.sum_le_sum (l := l) (f := Function.const _ d) (g := w) (fun x hx => hb x (hl x hx))
    simpa [List.map_const, List.sum_replicate, nsmul_eq_mul, ← map_list_sum, he] using hh
  have hlen := (le_div_iff₀ hd).mpr hc
  exact_mod_cast (hlen.trans hN.le)
