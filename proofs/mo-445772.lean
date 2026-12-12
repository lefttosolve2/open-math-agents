import OMAStatements.S_mo_445772

open OMA.S_mo_445772
open scoped BigOperators

namespace OMA.P_mo_445772

def accum (d : ℤ → ℂ) (c : ℂ) (i : ℤ) : ℂ :=
  i.inductionOn' 0 c (fun k _ a => a + d (k+1)) (fun k _ a => a - d k)

lemma accum_zero (d : ℤ → ℂ) (c : ℂ) : accum d c 0 = c := by
  simp [accum, Int.inductionOn'_self]

lemma accum_diff (d : ℤ → ℂ) (c : ℂ) (i : ℤ) :
    accum d c i - accum d c (i-1) = d i := by
  by_cases h : i ≤ 0
  · unfold accum
    rw [Int.inductionOn'_sub_one h]
    ring
  · have h' : 0 ≤ i-1 := by omega
    conv_lhs => arg 1; rw [show i = (i-1)+1 by omega]
    unfold accum
    rw [Int.inductionOn'_add_one h']
    ring

def mapL : CompletedKacMoody →ₗ[ℂ] AInfinity where
  toFun x := (rootAndCartanMatrix x, x.2 0)
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      change (rootAndCartanMatrix (x+y)).val i j =
        (rootAndCartanMatrix x).val i j + (rootAndCartanMatrix y).val i j
      by_cases h : i = j <;> simp [rootAndCartanMatrix, h] <;> ring
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      change (rootAndCartanMatrix (c • x)).val i j = c * (rootAndCartanMatrix x).val i j
      by_cases h : i = j <;> simp [rootAndCartanMatrix, h] <;> ring
    · rfl

lemma mapL_bij : Function.Bijective mapL := by
  constructor
  · intro x y h
    have hm (i j : ℤ) := congrArg (fun a : AInfinity => a.1.val i j) h
    have hc := congrArg Prod.snd h
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext i j
      by_cases hij : i = j
      · subst j
        exact (x.1.property i).trans (y.1.property i).symm
      · simpa [mapL, rootAndCartanMatrix, hij] using hm i j
    · have hd (i : ℤ) : x.2 i - x.2 (i-1) = y.2 i - y.2 (i-1) := by
        simpa [mapL, rootAndCartanMatrix] using hm i i
      funext i
      induction i using Int.induction_on with
      | zero => exact hc
      | succ i ih =>
        have hh := hd ((i : ℤ)+1)
        rw [show (i : ℤ)+1-1 = i by omega, ih] at hh
        exact sub_left_inj.mp hh
      | pred i ih =>
        have hh := hd (-(i : ℤ))
        rw [ih] at hh
        exact sub_right_inj.mp hh
  · rintro ⟨M,c⟩
    refine ⟨(offDiagonalPart M, accum (fun i => M.val i i) c), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      by_cases hij : i = j
      · subst j
        simpa [mapL, rootAndCartanMatrix] using accum_diff (fun i => M.val i i) c i
      · simp [mapL, rootAndCartanMatrix, offDiagonalPart, hij]
    · exact accum_zero (fun i => M.val i i) c

def Q (x y : CompletedKacMoody) (p : ℤ × ℤ) : ℂ :=
  x.1.val.val p.1 p.2 * y.1.val.val p.2 p.1

def F (x y : CompletedKacMoody) (p : ℤ × ℤ) : ℂ :=
  Q x y p - Q x y p.swap

lemma F_swap (x y : CompletedKacMoody) (p : ℤ × ℤ) :
    F x y p.swap = - F x y p := by
  rcases p with ⟨i,j⟩
  simp [F]

lemma Q_band (x y : CompletedKacMoody) (n : ℕ)
    (h : ∀ i j : ℤ, (n : ℤ) < |i-j| → x.1.val.val i j = 0)
    (p : ℤ × ℤ) (hp : (n : ℤ) < |p.1-p.2|) :
    Q x y p = 0 ∧ Q x y p.swap = 0 := by
  have hs : (n : ℤ) < |p.2-p.1| := by rwa [abs_sub_comm]
  simp [Q, h _ _ hp, h _ _ hs]

lemma finite_box (f : ℤ × ℤ → ℂ) (k b : ℤ)
    (h : ∀ p, f p ≠ 0 → k-b ≤ p.1 ∧ p.1 ≤ k+b ∧ k-b ≤ p.2 ∧ p.2 ≤ k+b) :
    f.HasFiniteSupport := by
  apply ((Set.finite_Icc (k-b) (k+b)).prod (Set.finite_Icc (k-b) (k+b))).subset
  intro p hp
  obtain ⟨h1,h2,h3,h4⟩ := h p hp
  exact ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩

def H (x y : CompletedKacMoody) (k : ℤ) (p : ℤ × ℤ) : ℂ :=
  if p.1 ≤ k ∧ k < p.2 then F x y p else 0

lemma finite_H (x y : CompletedKacMoody) (k : ℤ) : (H x y k).HasFiniteSupport := by
  obtain ⟨n,hn⟩ := x.1.val.property
  apply finite_box _ k (n : ℤ)
  intro p hp
  have hc : p.1 ≤ k ∧ k < p.2 := by
    by_contra hn
    exact hp (if_neg hn)
  have hb : |p.1-p.2| ≤ (n : ℤ) := by
    by_contra hn'
    have hh := Q_band x y n hn p (by omega)
    exact hp (by simp [H, hc, F, hh.1, hh.2])
  have := (abs_le.mp hb)
  omega

lemma coroot (x y : CompletedKacMoody) (k : ℤ) :
    (completedBracket x y).2 k = ∑ᶠ p, H x y k p := by
  apply finsum_congr
  intro p
  simp [H, F, Q, mul_comm]

lemma finite_row (x y : CompletedKacMoody) (k : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    (fun p : ℤ × ℤ => if p.1 = k ∧ P p.2 then F x y p else 0).HasFiniteSupport := by
  obtain ⟨n,hn⟩ := x.1.val.property
  apply finite_box _ k (n : ℤ)
  intro p hp
  have hc : p.1 = k ∧ P p.2 := by
    by_contra hn'
    exact hp (if_neg hn')
  have hb : |p.1-p.2| ≤ (n : ℤ) := by
    by_contra hn'
    have hh := Q_band x y n hn p (by omega)
    exact hp (by simp [hc, F, hh.1, hh.2])
  have := abs_le.mp hb
  omega

lemma finite_swap (f : ℤ × ℤ → ℂ) (h : f.HasFiniteSupport) :
    (fun p : ℤ × ℤ => f p.swap).HasFiniteSupport := by
  exact h.preimage (Equiv.prodComm ℤ ℤ).injective.injOn

lemma diag (x y : CompletedKacMoody) (k : ℤ) :
    (∑ᶠ p, H x y k p) - (∑ᶠ p, H x y (k-1) p) =
    (matrixBracket (rootAndCartanMatrix x) (rootAndCartanMatrix y)).val k k := by
  let A := fun p : ℤ × ℤ => if p.1 = k ∧ k < p.2 then F x y p else 0
  let B := fun p : ℤ × ℤ => if p.1 = k ∧ p.2 < k then F x y p else 0
  have ha : A.HasFiniteSupport := finite_row x y k (fun i => k < i)
  have hb : B.HasFiniteSupport := finite_row x y k (fun i => i < k)
  rw [← finsum_sub_distrib (finite_H x y k) (finite_H x y (k-1))]
  calc
    _ = ∑ᶠ p : ℤ × ℤ, (A p + B p.swap) := by
      apply finsum_congr
      rintro ⟨i,j⟩
      simp only [A, B, H, Prod.swap_prod_mk, Prod.fst, Prod.snd]
      have hs : F x y (j,i) = - F x y (i,j) := F_swap x y (i,j)
      rw [hs]
      split_ifs
      all_goals first | omega | ring
    _ = (∑ᶠ p, A p) + ∑ᶠ p, B p := by
      rw [finsum_add_distrib ha (finite_swap B hb)]
      have hs : (∑ᶠ p : ℤ × ℤ, B p.swap) = (∑ᶠ p, B p) := finsum_comp_equiv (Equiv.prodComm ℤ ℤ)
      rw [hs]
    _ = ∑ᶠ p : ℤ × ℤ, (A p + B p) := (finsum_add_distrib ha hb).symm
    _ = ∑ᶠ j : ℤ, F x y (k,j) := by
      have hab : (fun p => A p + B p).HasFiniteSupport := ha.add hb
      rw [finsum_curry _ hab]
      rw [finsum_eq_single _ k]
      · apply finsum_congr
        intro j
        simp only [A, B, Prod.fst, Prod.snd, true_and]
        rcases lt_trichotomy j k with h|rfl|h
        · simp [h, h.not_gt]
        · simp [F, Q]
        · simp [h, h.not_gt] 
      · intro i hi
        apply finsum_eq_zero_of_forall_eq_zero
        intro j
        simp [A, B, hi]
    _ = _ := by
      apply finsum_congr
      intro j
      by_cases hj : k=j
      · subst j
        simp [F, Q, rootAndCartanMatrix, mul_comm]
      · simp [F, Q, rootAndCartanMatrix, hj, Ne.symm hj, mul_comm]

lemma finite_cross (x y : CompletedKacMoody) (k : ℤ) (P : ℤ × ℤ → Prop)
    [DecidablePred P] (hp : ∀ p, P p → p.1 ≤ k ∧ k ≤ p.2) (swap : Bool) :
    (fun p : ℤ × ℤ => if P p then (if swap then Q x y p.swap else Q x y p) else 0).HasFiniteSupport := by
  obtain ⟨n,hn⟩ := x.1.val.property
  apply finite_box _ k (n : ℤ)
  intro p h
  have hc : P p := by
    by_contra h'
    exact h (if_neg h')
  have hb : |p.1-p.2| ≤ (n : ℤ) := by
    by_contra hn'
    have hh := Q_band x y n hn p (by omega)
    exact h (by simp [hc, hh.1, hh.2])
  have := abs_le.mp hb
  obtain ⟨_,_⟩ := hp p hc
  omega

lemma cocycle (x y : CompletedKacMoody) :
    (∑ᶠ p, H x y 0 p) = kacCocycle (rootAndCartanMatrix x) (rootAndCartanMatrix y) := by
  let P := fun p : ℤ × ℤ => p.1 ≤ 0 ∧ 0 < p.2
  let A := fun p : ℤ × ℤ => if P p then Q x y p else 0
  let B := fun p : ℤ × ℤ => if P p then Q x y p.swap else 0
  have ha : A.HasFiniteSupport := finite_cross x y 0 P (fun p h => ⟨h.1, h.2.le⟩) false
  have hb : B.HasFiniteSupport := finite_cross x y 0 P (fun p h => ⟨h.1, h.2.le⟩) true
  calc
    _ = ∑ᶠ p, (A p - B p) := by
      apply finsum_congr
      intro p
      simp only [A, B, H, F, P]
      split_ifs <;> simp
    _ = (∑ᶠ p, A p) - ∑ᶠ p, B p := finsum_sub_distrib ha hb
    _ = ∑ᶠ p, (A p - B p.swap) := by
      rw [finsum_sub_distrib ha (finite_swap B hb)]
      have hs : (∑ᶠ p : ℤ × ℤ, B p.swap) = (∑ᶠ p, B p) := finsum_comp_equiv (Equiv.prodComm ℤ ℤ)
      rw [hs]
    _ = _ := by
      apply finsum_congr
      rintro ⟨i,j⟩
      simp only [A, B, P, Q, cutoff, Prod.swap_prod_mk, Prod.fst, Prod.snd]
      by_cases hi : i ≤ 0 <;> by_cases hj : j ≤ 0
      · simp [hi, hj, not_lt.mpr hi, not_lt.mpr hj]
      · have hne : i ≠ j := by omega
        simp [hi, hj, hne, Ne.symm hne, rootAndCartanMatrix, not_lt.mpr (show i ≤ 0 by omega)]
      · have hne : i ≠ j := by omega
        simp [hi, hj, hne, Ne.symm hne, rootAndCartanMatrix, not_lt.mpr hj]
      · simp [hi, hj]

end OMA.P_mo_445772

open OMA.P_mo_445772

theorem OMA.solution : type_of% @OMA.S_mo_445772.main := by
  refine ⟨LinearEquiv.ofBijective mapL mapL_bij, ?_⟩
  intro x y
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    change (rootAndCartanMatrix (completedBracket x y)).val i j =
      (matrixBracket (rootAndCartanMatrix x) (rootAndCartanMatrix y)).val i j
    by_cases hij : i=j
    · subst j
      have h : (rootAndCartanMatrix (completedBracket x y)).val i i =
          (completedBracket x y).2 i - (completedBracket x y).2 (i-1) := if_pos rfl
      rw [h, coroot, coroot]
      exact diag x y i
    · change (rootAndCartanMatrix (completedBracket x y)).val i j = _
      simp [rootAndCartanMatrix, completedBracket, offDiagonalPart, hij]
  · change (completedBracket x y).2 0 = _
    rw [coroot]
    exact cocycle x y
