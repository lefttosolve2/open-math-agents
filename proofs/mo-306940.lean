import OMAStatements.S_mo_306940

open Finset Finsupp OMA.S_mo_306940

namespace Mo306940Proof

variable {R : Type} [CommRing R] (D : AddMonoid.End R)

private lemma mono_zero_left (i j : ℕ) (y : R) :
    monomialComp D i j 0 y = 0 := by simp [monomialComp]

private lemma mono_zero_right (i j : ℕ) (x : R) :
    monomialComp D i j x 0 = 0 := by simp [monomialComp]

private lemma mono_add_left (i j : ℕ) (x y z : R) :
    monomialComp D i j (x+y) z = monomialComp D i j x z + monomialComp D i j y z := by
  simp [monomialComp, mul_add, add_mul, single_add, sum_add_distrib]

private lemma mono_add_right (i j : ℕ) (x y z : R) :
    monomialComp D i j x (y+z) = monomialComp D i j x y + monomialComp D i j x z := by
  simp [monomialComp, mul_add, single_add, sum_add_distrib]

private lemma comp_add_left (a b c : Operator R) :
    compose D (a+b) c = compose D a c + compose D b c := by
  unfold compose
  apply Finsupp.sum_add_index'
  · intro i
    simp [Finsupp.sum, mono_zero_left]
  · intro i x y
    simp [Finsupp.sum, mono_add_left, sum_add_distrib]

private lemma comp_add_right (a b c : Operator R) :
    compose D a (b+c) = compose D a b + compose D a c := by
  unfold compose
  have h (i : ℕ) (x : R) :
      (b+c).sum (fun j y ↦ monomialComp D i j x y) =
      b.sum (fun j y ↦ monomialComp D i j x y) + c.sum (fun j y ↦ monomialComp D i j x y) :=
    Finsupp.sum_add_index' (fun j ↦ mono_zero_right D i j x) (fun j y z ↦ mono_add_right D i j x y z)
  simp_rw [h]
  simp only [Finsupp.sum, sum_add_distrib]

private def Bounded (a : Operator R) (n : ℕ) : Prop :=
  ∀ i ∈ a.support, i ≤ n

private lemma coeff_zero_of_gt {a : Operator R} {n i : ℕ} (ha : Bounded a n) (hi : n < i) :
    a i = 0 :=
  Finsupp.notMem_support_iff.mp (fun h ↦ not_lt_of_ge (ha i h) hi)

private lemma degree_exists {a : Operator R} (ha : a ≠ 0) :
    ∃ n : ℕ, Bounded a n ∧ a n ≠ 0 := by
  have hs : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha
  exact ⟨a.support.max' hs, fun i hi ↦ Finset.le_max' _ _ hi,
    Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)⟩

private lemma mono_above (i j k : ℕ) (x y : R) (hk : i+j < k) :
    monomialComp D i j x y k = 0 := by
  unfold monomialComp
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro r _
  exact Finsupp.single_eq_of_ne (by omega)

private lemma mono_top (i j : ℕ) (x y : R) :
    monomialComp D i j x y (i+j) = x*y := by
  unfold monomialComp
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro r hr hr0
    rw [mem_range] at hr
    exact Finsupp.single_eq_of_ne (by omega)

private lemma comp_bound {a b : Operator R} {n m : ℕ} (ha : Bounded a n) (hb : Bounded b m) :
    Bounded (compose D a b) (n+m) := by
  intro k hk
  by_contra! h
  apply (Finsupp.mem_support_iff.mp hk)
  simp only [compose, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  exact mono_above D i j k _ _ (by have := ha i hi; have := hb j hj; omega)

private lemma comp_top {a b : Operator R} {n m : ℕ} (ha : Bounded a n) (hb : Bounded b m) :
    compose D a b (n+m) = a n * b m := by
  simp only [compose, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · exact mono_top D n m _ _
    · intro j hj hne
      exact mono_above D n j (n+m) _ _ (by have := hb j hj; omega)
    · intro h
      have hzero := Finsupp.notMem_support_iff.mp h
      simp [hzero, mono_zero_right]
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    exact mono_above D i j (n+m) _ _ (by have := ha i hi; have := hb j hj; omega)
  · intro h
    have hzero := Finsupp.notMem_support_iff.mp h
    simp [hzero, mono_zero_left]

private lemma triple_bound {a b c : Operator R} {i j k : ℕ}
    (ha : Bounded a i) (hb : Bounded b j) (hc : Bounded c k) :
    Bounded (compose D (compose D a b) c) (i+j+k) :=
  comp_bound D (comp_bound D ha hb) hc

private lemma triple_top {a b c : Operator R} {i j k : ℕ}
    (ha : Bounded a i) (hb : Bounded b j) (hc : Bounded c k) :
    compose D (compose D a b) c (i+j+k) = a i * b j * c k := by
  rw [comp_top D (comp_bound D ha hb) hc, comp_top D ha hb]

theorem no_distinct_braid [IsDomain R] {a b : Operator R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : compose D (compose D a b) a = compose D (compose D b a) b) : a = b := by
  obtain ⟨n, hn, hna⟩ := degree_exists ha
  obtain ⟨m, hm, hmb⟩ := degree_exists hb
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | he | hgt
    · have hz := coeff_zero_of_gt (triple_bound D hn hm hn) (show n+m+n < m+n+m by omega)
      rw [h, triple_top D hm hn hm] at hz
      exact (mul_ne_zero (mul_ne_zero hmb hna) hmb hz).elim
    · exact he
    · have hz := coeff_zero_of_gt (triple_bound D hm hn hm) (show m+n+m < n+m+n by omega)
      rw [← h, triple_top D hn hm hn] at hz
      exact (mul_ne_zero (mul_ne_zero hna hmb) hna hz).elim
  subst m
  have he := congrArg (fun x : Operator R ↦ x (n+n+n)) h
  simp only [triple_top D hn hm hn, triple_top D hm hn hm] at he
  have hlead : a n = b n := by
    apply mul_left_cancel₀ (mul_ne_zero hna hmb)
    simpa only [mul_comm (b n) (a n)] using he
  by_contra hab
  let Δ := b-a
  have hΔ : Δ ≠ 0 := fun hz ↦ hab (sub_eq_zero.mp hz).symm
  obtain ⟨k, hk, hkΔ⟩ := degree_exists hΔ
  have hlt : k < n := by
    by_contra! hnle
    rcases eq_or_lt_of_le hnle with rfl | hng
    · exact hkΔ (by simp [Δ, hlead])
    · exact hkΔ (by simp [Δ, coeff_zero_of_gt hn hng, coeff_zero_of_gt hm hng])
  have hb' : b = a+Δ := by simp [Δ]
  have hrel :
      compose D (compose D a Δ) a =
      compose D (compose D a a) Δ + compose D (compose D Δ a) a +
        compose D (compose D Δ a) Δ := by
    have hh := h
    rw [hb'] at hh
    simp only [comp_add_left, comp_add_right] at hh
    apply add_left_cancel (a := compose D (compose D a a) a)
    simpa [add_assoc, add_left_comm] using hh
  have hcoef := congrArg (fun x : Operator R ↦ x (n+n+k)) hrel
  have hzero := coeff_zero_of_gt (triple_bound D hk hn hk) (show k+n+k < n+n+k by omega)
  have hidx₁ : n+n+k = n+k+n := by omega
  have hidx₂ : n+n+k = k+n+n := by omega
  have h₁ : compose D (compose D a Δ) a (n+n+k) = a n * Δ k * a n := by
    rw [hidx₁, triple_top D hn hk hn]
  have h₂ : compose D (compose D Δ a) a (n+n+k) = Δ k * a n * a n := by
    rw [hidx₂, triple_top D hk hn hn]
  simp only [Finsupp.add_apply, h₁, h₂, triple_top D hn hn hk, hzero, add_zero] at hcoef
  have hc : a n * a n * Δ k = 0 := by linear_combination -hcoef
  exact mul_ne_zero (mul_ne_zero hna hna) hkΔ hc

end Mo306940Proof

theorem OMA.solution : type_of% @OMA.S_mo_306940.main := by
  intro R _ _ D a b ha hb h
  exact Mo306940Proof.no_distinct_braid D ha hb h
