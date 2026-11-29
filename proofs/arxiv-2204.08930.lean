import OMAStatements.S_arxiv_2204_08930

open OMA.S_arxiv_2204_08930 Finset
open scoped BigOperators Classical

private abbrev Vec (r : ℕ) := Fin r → ZMod 2

private theorem daisyFree {n r : ℕ} (v : Fin n → Vec r) :
    ¬ HasDaisy 2 r (((univ : Finset (Fin n)).powersetCard r).filter
      (fun s => LinearIndepOn (ZMod 2) v (s : Set (Fin n)))) := by
  classical
  rintro ⟨s, u, hs, hdis, hedges⟩
  let W := Submodule.span (ZMod 2) (v '' (s : Set (Fin n)))
  let q := W.mkQ ∘ v
  have pair (i j : Fin 4) (hij : i ≠ j) :
      LinearIndepOn (ZMod 2) v (s : Set (Fin n)) ∧
      LinearIndepOn (ZMod 2) q {u i, u j} := by
    have h := (Finset.mem_filter.mp (hedges {i,j} (by simp [hij]))).2
    have hd : Disjoint (s : Set (Fin n)) {u i,u j} := by
      rw [Set.disjoint_left]
      intro x hx h
      rcases h with h | h
      · exact hdis i (h ▸ hx)
      · exact hdis j ((Set.mem_singleton_iff.mp h) ▸ hx)
    apply (linearIndepOn_union_iff_quotient hd).mp
    simpa using h
  have dimW : Module.finrank (ZMod 2) W = s.card := by
    have h := (pair 0 1 (by decide)).1
    have e : v '' (s : Set (Fin n)) = Set.range (fun x : s => v x) := by
      ext x
      simp
    unfold W
    rw [e]
    exact (finrank_span_eq_card h).trans (show Fintype.card s = s.card from Fintype.card_coe _)
  let Q := Vec r ⧸ W
  letI : Fintype Q := Fintype.ofFinite Q
  have dimQ : Module.finrank (ZMod 2) Q = 2 := by
    have h := Submodule.finrank_quotient_add_finrank W
    change Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) W = _ at h
    rw [dimW] at h
    have amb : Module.finrank (ZMod 2) (Vec r) = r := by simp [Vec]
    rw [amb] at h
    omega
  have cQ : Fintype.card Q = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dimQ]
    decide
  have nz (i : Fin 4) : q (u i) ≠ 0 := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact (pair i j (Ne.symm hj)).2.ne_zero (by simp)
  let g (i : Fin 4) : {x : Q // x ≠ 0} := ⟨q (u i), nz i⟩
  have inj : Function.Injective g := by
    intro i j he
    by_contra hij
    have h := (pair i j hij).2.injOn (by simp : u i ∈ ({u i,u j} : Set (Fin n)))
      (by simp : u j ∈ ({u i,u j} : Set (Fin n))) (congrArg Subtype.val he)
    exact hij (u.injective h)
  have bound := Fintype.card_le_of_injective g inj
  simp [Fintype.card_subtype_compl, cQ] at bound

private theorem initialProduct (r k : ℕ) (hk : k ≤ r) :
    1 - ((2 : ℚ)^k - 1)/2^r ≤ ∏ i ∈ range k, (1 - (2 : ℚ)^i/2^r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (Nat.le_of_succ_le hk)
    have d : (0 : ℚ) < 2^r := by positivity
    have b : (2 : ℚ)^k ≤ 2^r := pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hk)
    have l := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ((div_le_one d).mpr b))
    rw [prod_range_succ]
    refine le_trans ?_ l
    have h1 : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0 : ℚ) ≤ 2^k by positivity)]

private theorem basisCount (r : ℕ) :
    Fintype.card (Fin r → Vec r) ≤ 4 * Nat.card {f : Fin r → Vec r // LinearIndependent (ZMod 2) f} := by
  classical
  have hc := card_linearIndependent (K := ZMod 2) (V := Vec r) (k := r) (by simp [Vec])
  simp only [Vec, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ZMod.card] at hc
  rw [hc]
  simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h (k : ℕ) : k ≤ r → (2:ℕ)^k ≤ 2^r := fun h => Nat.pow_le_pow_right (by decide) h
  have prod_bound : (1:ℚ)/4 ≤ ∏ i ∈ range r, (1 - (2:ℚ)^i/2^r) := by
    cases r with
    | zero => norm_num
    | succ k =>
      rw [prod_range_succ]
      have hd : (0:ℚ) < 2^k := by positivity
      have b := initialProduct (k+1) k (by omega)
      rw [pow_succ] at b ⊢
      have e : (2:ℚ)^k / (2^k * 2) = 1/2 := by field_simp
      rw [e]
      have hi : (1:ℚ)/2 ≤ 1 - (2^k - 1)/(2^k*2) := by
        field_simp
        linarith
      linarith
  rw [← Fin.prod_univ_eq_prod_range] at prod_bound
  have d : (0:ℚ) < ((2:ℚ)^r)^r := by positivity
  have rewriteProd :
      (∏ i : Fin r, (1 - (2:ℚ)^i.val/2^r)) =
        (∏ i : Fin r, ((2:ℚ)^r - 2^i.val)) / ((2:ℚ)^r)^r := by
    have c : ((2:ℚ)^r)^r = ∏ _i : Fin r, (2:ℚ)^r := by simp
    rw [c]
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun _ _ => by field_simp
  rw [rewriteProd, le_div_iff₀ d] at prod_bound
  have b : ((2:ℚ)^r)^r ≤ 4 * ∏ i : Fin r, ((2:ℚ)^r-2^i.val) := by linarith
  have castProd : (↑(∏ i : Fin r, (2^r - 2^i.val : ℕ)) : ℚ) =
      ∏ i : Fin r, ((2:ℚ)^r - 2^i.val) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_sub (h _ i.isLt.le)]
    push_cast
    rfl
  rw [← castProd] at b
  exact_mod_cast b

set_option maxHeartbeats 600000 in
private theorem labelCount {r n : ℕ} (s : Finset (Fin n)) (hs : s.card = r) :
    Fintype.card (Fin n → Vec r) ≤ 4 *
      (univ.filter (fun f : Fin n → Vec r => LinearIndepOn (ZMod 2) f (s : Set (Fin n)))).card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ s) (fun _ => Vec r)
  let B := {v : s → Vec r // LinearIndependent (ZMod 2) v}
  let C := {x : Fin n // x ∉ s} → Vec r
  let good : {f : Fin n → Vec r // LinearIndepOn (ZMod 2) f (s : Set (Fin n))} ≃ B × C := {
    toFun f := (⟨(e f.val).1, f.property⟩, (e f.val).2)
    invFun z := ⟨e.symm (z.1.val, z.2), by
      change LinearIndependent (ZMod 2) (e (e.symm (z.1.val, z.2))).1
      rw [e.apply_symm_apply]
      exact z.1.property⟩
    left_inv f := Subtype.ext (Equiv.symm_apply_apply e f.val)
    right_inv z := by
      apply Prod.ext
      · apply Subtype.ext
        change (e (e.symm (z.1.val,z.2))).1 = z.1.val
        rw [e.apply_symm_apply]
      · change (e (e.symm (z.1.val,z.2))).2 = z.2
        rw [e.apply_symm_apply] }
  let j : s ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using hs)
  let a := j.arrowCongr (Equiv.refl (Vec r))
  let b : B ≃ {f : Fin r → Vec r // LinearIndependent (ZMod 2) f} :=
    a.subtypeEquiv fun _ => (linearIndependent_equiv j.symm).symm
  have h := basisCount r
  rw [← Fintype.card_congr a, ← Nat.card_congr b] at h
  rw [Fintype.card_congr e, Fintype.card_prod, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card (α := {f : Fin n → Vec r // LinearIndepOn (ZMod 2) f (s : Set (Fin n))}),
    Nat.card_congr good, Nat.card_prod, Nat.card_eq_fintype_card (α := C)]
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (Fintype.card C) h

private theorem boundFinite (r n : ℕ) : n.choose r ≤ 4 * extremal 2 r n := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard r
  let A := (univ : Finset (Fin n → Vec r))
  let R (s : Finset (Fin n)) (v : Fin n → Vec r) := LinearIndepOn (ZMod 2) v (s : Set (Fin n))
  have hm (s) (hs : s ∈ S) : (A.card : ℚ) / 4 ≤ (A.bipartiteAbove R s).card := by
    have h := labelCount s (Finset.mem_powersetCard.mp hs).2
    have b : (A.card : ℚ) ≤ 4 * ((A.bipartiteAbove R s).card : ℚ) := by
      exact_mod_cast (show A.card ≤ 4 * (A.bipartiteAbove R s).card by simpa [A,R,bipartiteAbove] using h)
    linarith
  have hn (v) (_ : v ∈ A) : ((S.bipartiteBelow R v).card : ℚ) ≤ extremal 2 r n := by
    apply Nat.cast_le.mpr
    apply Finset.le_sup (f := Finset.card)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, daisyFree v⟩
    intro s hs
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  have h := Finset.card_nsmul_le_card_nsmul R hm hn
  have hpos : (0:ℚ) < A.card := by exact_mod_cast (show 0 < A.card by simp [A, Fintype.card_pos])
  simp only [nsmul_eq_mul] at h
  have h' : (S.card : ℚ) ≤ 4 * extremal 2 r n :=
    (le_of_mul_le_mul_right (a := (A.card : ℚ)) (by linarith [h]) hpos)
  simpa [S] using (show S.card ≤ 4 * extremal 2 r n by exact_mod_cast h')

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2204_08930.main) := by
  intro h
  have lb (r : ℕ) : (1:ℝ)/4 ≤ density 2 r := by
    letI : Nonempty {k : ℕ // r ≤ k} := ⟨⟨r, le_rfl⟩⟩
    apply le_ciInf
    intro n
    have hpos : 0 < (n.val.choose r : ℝ) := by exact_mod_cast Nat.choose_pos n.property
    rw [le_div_iff₀ hpos]
    have b : (n.val.choose r : ℝ) ≤ 4 * extremal 2 r n.val := by exact_mod_cast boundFinite r n.val
    linarith
  have absurd : (1:ℝ)/4 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds (h 2 le_rfl) lb
  norm_num at absurd
