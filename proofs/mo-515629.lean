import OMAStatements.S_mo_515629
open OMA.S_mo_515629
namespace VBlocks
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : ℤ → E ≃ₗᵢ[ℂ] E} {A : Series E} {C : ℝ}
noncomputable section

lemma col (h : Bounds D A C) (T : Finset ℤ) (x : E) :
    (∑ j ∈ T, ‖A j (D j x)‖ ^ 2) ≤ C * ‖x‖ ^ 2 := by
  simpa using h.2 {0} T (fun _ => x)

lemma diag (h : Bounds D A C) (n : ℤ) : Bounds D (termAt (A n) 0) C := by
  refine ⟨h.1, fun S T x => ?_⟩
  have cell (v : E) : ‖A n v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    simpa using col h {n} ((D n).symm v)
  have localSum (j : ℤ) :
      (∑ k ∈ S, termAt (A n) 0 (j-k) (D (j-k) (x k))) =
      if j ∈ S then A n (D 0 (x j)) else 0 := by
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simp [hj, termAt]
      · intro k _ hk
        simp [termAt, sub_ne_zero.mpr (Ne.symm hk)]
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro k hk
      have hne : j ≠ k := fun h' => hj (h'.symm ▸ hk)
      simp [termAt, sub_ne_zero.mpr hne]
  simp_rw [localSum]
  calc
    _ = ∑ j ∈ T ∩ S, ‖A n (D 0 (x j))‖ ^ 2 := by
      rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [hj]
    _ ≤ ∑ j ∈ S, ‖A n (D 0 (x j))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by simpa using cell (D 0 (x j))

lemma diffBound {B : Series E} (ha : Bounds D A C) (hb : Bounds D B C) :
    Bounds D (A-B) (4*C) := by
  refine ⟨mul_nonneg (by norm_num) ha.1, fun S T x => ?_⟩
  let f := fun (P : Series E) (j : ℤ) => ∑ k ∈ S, P (j-k) (D (j-k) (x k))
  change (∑ j ∈ T, ‖f (A-B) j‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ j ∈ T, (2*‖f A j‖^2 + 2*‖f B j‖^2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [show f (A-B) j = f A j - f B j by simp [f, Finset.sum_sub_distrib]]
      have t := norm_sub_le (f A j) (f B j)
      nlinarith [sq_nonneg (‖f A j‖ - ‖f B j‖), norm_nonneg (f A j - f B j)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      unfold f
      linarith [ha.2 S T x, hb.2 S T x]

lemma step (hD : ∀ i j x, D (i+j) x = D i (D j x))
    (h : Bounds D A C) : Bounds D (divStep A) (4*C) := by
  have hh := diffBound h (diag h 0)
  refine ⟨hh.1, fun S T x => ?_⟩
  have he := hh.2 S (T.image (fun j => j+1)) (fun k => D (-1) (x k))
  rw [Finset.sum_image (by intro a _ b _ h'; dsimp at h'; omega)] at he
  simp only [← hD, LinearIsometryEquiv.norm_map,
    show ∀ j k : ℤ, j+1-k = j-k+1 from fun _ _ => by omega,
    show ∀ j : ℤ, j+1+ -1 = j from fun _ => by omega] at he
  exact he

lemma poly_eq (B : ℕ → E →L[ℂ] E) (N : ℕ) (j : ℤ) :
    poly B N j = if 0 ≤ j ∧ j < (N:ℤ) then B j.toNat else 0 := by
  rw [poly, Finset.sum_apply]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem j.toNat (Finset.mem_range.mpr (by omega))]
    · simp only [termAt, if_pos (show j = (j.toNat : ℤ) by omega)]
    · intro n _ hn
      exact if_neg (by omega)
  next h =>
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_range] at hn
    exact if_neg (by omega)

end
end VBlocks

open VBlocks

theorem OMA.solution : type_of% @OMA.S_mo_515629.main := by
  intro E iE ip e D _h0 hD A C h ha
  let B := fun n : ℕ => A (n:ℤ)
  let g := fun n : ℕ => fun j : ℤ => if j < 0 then (0 : E →L[ℂ] E) else A (j + n)
  have gz : g 0 = A := by
    funext j
    by_cases hj : j < 0
    · simp [g,hj,ha.1 j hj]
    · simp [g,hj]
  have gs (n : ℕ) : g (n+1) = divStep (g n) := by
    funext j
    by_cases hj : j < 0
    · by_cases hq : j + 1 = 0
      · simp [divStep, termAt, g, hj, hq]
      · simp [divStep, termAt, g, hj, hq, show j+1 < 0 by omega]
    · simp [divStep, termAt, g, hj, show ¬ j+1 < 0 by omega, show j+1 ≠ 0 by omega,
        show j+1+(n:ℤ) = j+(n+1) by omega]
  refine ⟨B, g, gz, gs, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨⟨?_, ?_⟩, ?_, ?_, rfl, ⟨?_, ?_⟩, diag h n⟩
    · intro j hj
      exact if_pos hj
    · intro j k l
      by_cases hj : j < 0
      · simp [g,hj]
      · simpa [g,hj] using ha.2 (j+n) k l
    · induction n with
      | zero => rw [gz]; exact ⟨C,h⟩
      | succ n ih =>
        obtain ⟨c,hc⟩ := ih
        rw [gs]
        exact ⟨_,step hD hc⟩
    · simp [g,B]
    · intro j hj
      simp [termAt,hj.ne]
    · intro j k l
      by_cases hj : j = 0
      · simpa [termAt,hj,B] using ha.2 (n:ℤ) k l
      · simp [termAt,hj]
  · intro N j
    rw [poly_eq]
    by_cases hj : j < 0
    · simp [hj.not_ge, g, show j-(N:ℤ) < 0 by omega, ha.1 j hj]
    · by_cases hN : j < (N:ℤ)
      · simp [le_of_not_gt hj, hN, g, B, show j-(N:ℤ) < 0 by omega,
          Int.toNat_of_nonneg (le_of_not_gt hj)]
      · simp [hN, g, show ¬ j-(N:ℤ) < 0 by omega]
  · intro b hb
    funext n
    simpa [poly_eq,B] using hb n
  · intro x ε hε
    have hs : Summable (fun j : ℤ => ‖A j (D j x)‖ ^ 2) :=
      summable_of_sum_le (fun _ => sq_nonneg _) (fun T => col h T x)
    obtain ⟨W,hW⟩ := summable_iff_vanishing_norm.mp hs ε hε
    refine ⟨W.sup Int.toNat + 1, ?_⟩
    intro M hM T
    let L := T.filter fun j => (M:ℤ) ≤ j
    have hd : Disjoint L W := by
      rw [Finset.disjoint_left]
      intro j hj hw
      have hj' := (Finset.mem_filter.mp hj).2
      have hu := Finset.le_sup (f := Int.toNat) hw
      omega
    have he := hW L hd
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at he
    apply lt_of_eq_of_lt _ he
    dsimp only [L]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.sub_apply,poly_eq]
    by_cases hj : j < 0
    · simp [hj.not_ge, ha.1 j hj, show ¬ (M:ℤ) ≤ j by omega]
    · by_cases hN : j < (M:ℤ)
      · simp [le_of_not_gt hj, hN, B, hN.not_ge, Int.toNat_of_nonneg (le_of_not_gt hj)]
      · simp [hN, le_of_not_gt hN]
