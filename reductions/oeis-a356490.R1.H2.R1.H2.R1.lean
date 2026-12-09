import OMAReductions.R_oeis_a356490_R1_H2_R1

/-!
# Modulo-8 obstruction for the antisymmetric half-size prime Toeplitz-Hankel block `D_m`

For every `m ≥ 3`, the antisymmetric half-size block `D_m = M m - rev(M m)` has entries
`D_m(i, j) = p_{|i - j|} - p_{2m - 1 - i - j}` (with `p_0 = 2`).
* Its diagonal entries `2 - p_{2m - 1 - 2i}` are odd (since `2m - 1 - 2i ≥ 1`).
* Its off-diagonal entries `p_{|i - j|} - p_{2m - 1 - i - j}` (`i ≠ j`) are even, being the
  difference of two odd primes.
* It is symmetric: `D_m(i, j) = D_m(j, i)`.

By expanding `det (D_m)` via `Matrix.det_apply'`, every permutation moving at least three indices
contributes a multiple of `8`, and each transposition `(i, j)` contributes `4 (mod 8)` iff
`D_m(i, j) ≡ 2 (mod 4)` (i.e. `p_{|i - j|} ≢ p_{2m - 1 - i - j} (mod 4)`).
This yields the exact closed-form congruence

  `det (D_m) % 8 = (∏ i, (2 - p_{2m - 1 - 2i}) + 4 * #{i < j : D_m(i, j) % 4 = 2}) % 8`,

unconditionally eliminating all `m ≥ 3` whose residue lies in `{3, 5}` (such as
`m = 4, 5, 8, 9, 12, 13, 14, 17`) from having `|det (D_m)| = 1`. The remaining cases are split
into `H1` (`residue = 1`) and `H2` (`residue = 7`).

Credit: @kili1 (building on `@jingmikun`'s `R1` and `@i-qedaudit`'s mod-8 observation `#941865`).
-/

namespace OMA.R_oeis_a356490_R1_H2_R1_H2_R1

open OMA.S_oeis_a356490 Matrix Finset
open scoped BigOperators

private noncomputable def pInt (r : ℕ) : ℤ := (Nat.nth Nat.Prime r : ℤ)

private noncomputable def diffHalf (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  M m - Matrix.of (fun i j : Fin m => pInt (m + m - 1 - i.val - j.val))

private noncomputable def diffHalfMod8 (m : ℕ) : ℤ :=
  ((∏ i : Fin m, (2 - pInt (m + m - 1 - i.val - i.val))) +
    4 * ((((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun ij => ij.1 < ij.2 ∧ diffHalf m ij.1 ij.2 % 4 = 2)).card : ℕ) : ℤ)) % 8

private lemma odd_pInt_pos {r : ℕ} (hr : 0 < r) : Odd (pInt r) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r
  have ht := Nat.nth_strictMono Nat.infinite_setOfPred_prime hr
  rw [Nat.nth_prime_zero_eq_two] at ht
  obtain ⟨q, hq⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨(q : ℤ), by unfold pInt; exact_mod_cast hq⟩

private lemma pInt_zero : pInt 0 = 2 := by
  simp [pInt, Nat.nth_prime_zero_eq_two]

private lemma diffHalf_symm (m : ℕ) (i j : Fin m) : diffHalf m i j = diffHalf m j i := by
  have h1 : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by
    rw [← Int.natAbs_neg, neg_sub]
  have h2 : m + m - 1 - i.val - j.val = m + m - 1 - j.val - i.val := by omega
  simp only [diffHalf, Matrix.sub_apply, M, Matrix.of_apply, pInt, h1, h2]

private lemma diffHalf_diag_odd (m : ℕ) (i : Fin m) : Odd (diffHalf m i i) := by
  have hpos : 0 < m + m - 1 - i.val - i.val := by omega
  obtain ⟨q, hq⟩ := odd_pInt_pos hpos
  refine ⟨-q, ?_⟩
  simp only [diffHalf, Matrix.sub_apply, M, Matrix.of_apply, sub_self, Int.natAbs_zero]
  change pInt 0 - pInt (m + m - 1 - i.val - i.val) = _
  rw [pInt_zero, hq]
  ring

private lemma diffHalf_off_even (m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    2 ∣ diffHalf m i j := by
  have hpos1 : 0 < Int.natAbs ((i : ℤ) - j) := by
    have hne : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hij
    exact Nat.pos_of_ne_zero (fun h => hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)))
  have hpos2 : 0 < m + m - 1 - i.val - j.val := by omega
  obtain ⟨q1, hq1⟩ := odd_pInt_pos hpos1
  obtain ⟨q2, hq2⟩ := odd_pInt_pos hpos2
  refine ⟨q1 - q2, ?_⟩
  simp only [diffHalf, Matrix.sub_apply, M, Matrix.of_apply]
  change pInt (Int.natAbs ((i : ℤ) - j)) - pInt (m + m - 1 - i.val - j.val) = _
  rw [hq1, hq2]
  ring

private lemma prod_odd_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : ∀ x ∈ s, Odd (f x)) : Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact odd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma eight_dvd_prod_of_three_moved {m : ℕ} (σ : Equiv.Perm (Fin m))
    (h3 : 3 ≤ (Finset.univ.filter fun i : Fin m => σ i ≠ i).card) :
    8 ∣ ∏ i : Fin m, diffHalf m (σ i) i := by
  obtain ⟨t, htS, ht3⟩ := Finset.exists_subset_card_eq h3
  have hsplit : ∏ i : Fin m, diffHalf m (σ i) i =
      (∏ i ∈ t, diffHalf m (σ i) i) * (∏ i ∈ Finset.univ \ t, diffHalf m (σ i) i) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ t)]
  rw [hsplit]
  apply dvd_mul_of_dvd_left
  have h2t : (∏ _i ∈ t, (2 : ℤ)) ∣ ∏ i ∈ t, diffHalf m (σ i) i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    exact diffHalf_off_even m (Finset.mem_filter.mp (htS hi)).2
  simpa [Finset.prod_const, ht3] using h2t

private lemma moved_card_ne_one {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun i : Fin m => σ i ≠ i).card ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have ha_mem : a ∈ Finset.univ.filter (fun i : Fin m => σ i ≠ i) := ha ▸ Finset.mem_singleton_self a
  have hne : σ a ≠ a := (Finset.mem_filter.mp ha_mem).2
  have hne2 : σ (σ a) ≠ σ a := fun h => hne (σ.injective h)
  have hsa_mem : σ a ∈ Finset.univ.filter (fun i : Fin m => σ i ≠ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2⟩
  rw [ha, Finset.mem_singleton] at hsa_mem
  exact hne hsa_mem

private lemma perm_eq_swap_of_moved_card_two {m : ℕ} (σ : Equiv.Perm (Fin m))
    (h2 : (Finset.univ.filter fun i : Fin m => σ i ≠ i).card = 2) :
    ∃ i j : Fin m, i < j ∧ σ = Equiv.swap i j := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h2
  have hmem (x : Fin m) : σ x ≠ x ↔ x = a ∨ x = b := by
    have : x ∈ Finset.univ.filter (fun i : Fin m => σ i ≠ i) ↔ x ∈ ({a, b} : Finset (Fin m)) := by
      rw [hset]
    simpa using this
  have hσa_ne : σ a ≠ a := (hmem a).mpr (Or.inl rfl)
  have hσb_ne : σ b ≠ b := (hmem b).mpr (Or.inr rfl)
  have hσa_moved : σ (σ a) ≠ σ a := fun h => hσa_ne (σ.injective h)
  have hσa_eq : σ a = b := ((hmem (σ a)).mp hσa_moved).resolve_left hσa_ne
  have hσb_moved : σ (σ b) ≠ σ b := fun h => hσb_ne (σ.injective h)
  have hσb_eq : σ b = a := ((hmem (σ b)).mp hσb_moved).resolve_right hσb_ne
  have hswap : σ = Equiv.swap a b := by
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [hσa_eq]
    · by_cases hxb : x = b
      · subst hxb; simp [hσb_eq]
      · have hfix : σ x = x := by
          by_contra hn
          rcases (hmem x).mp hn with rfl | rfl <;> contradiction
        rw [hfix, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, hswap⟩
  · exact ⟨b, a, hgt, hswap.trans (Equiv.swap_comm a b)⟩

private lemma det_diffHalf_mod8 (m : ℕ) : (diffHalf m).det % 8 = diffHalfMod8 m := by
  let A := diffHalf m
  let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 < ij.2)
  let swaps := pairs.image (fun ij => Equiv.swap ij.1 ij.2)
  let T : Finset (Equiv.Perm (Fin m)) := insert 1 swaps
  have h1_not_swaps : (1 : Equiv.Perm (Fin m)) ∉ swaps := by
    intro h
    obtain ⟨⟨i, j⟩, hij, hEq⟩ := Finset.mem_image.mp h
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    have := congrArg (fun f : Equiv.Perm (Fin m) => f i) hEq
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
    exact hlt.ne' this
  have hswaps_inj : Set.InjOn (fun ij : Fin m × Fin m => Equiv.swap ij.1 ij.2) (pairs : Set (Fin m × Fin m)) := by
    intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hEq
    have hlt1 : i1 < j1 := (Finset.mem_filter.mp h1).2
    have hlt2 : i2 < j2 := (Finset.mem_filter.mp h2).2
    have hmv (a b : Fin m) (hlt : a < b) :
        Finset.univ.filter (fun x => Equiv.swap a b x ≠ x) = {a, b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; by_contra h; push Not at h
        exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
      · rintro (rfl | rfl)
        · simpa using hlt.ne'
        · simpa using hlt.ne
    have hset : ({i1, j1} : Finset (Fin m)) = {i2, j2} := by
      dsimp only at hEq
      rw [← hmv i1 j1 hlt1, hEq, hmv i2 j2 hlt2]
    have hi1 : i1 ∈ ({i2, j2} : Finset (Fin m)) := hset ▸ Finset.mem_insert_self i1 {j1}
    have hj1 : j1 ∈ ({i2, j2} : Finset (Fin m)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1
    rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl <;> first | rfl | omega
  have hrest_dvd : 8 ∣ ∑ σ ∈ Finset.univ \ T, (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, A (σ i) i := by
    apply Finset.dvd_sum
    intro σ hσ
    have hnotT : σ ∉ T := (Finset.mem_sdiff.mp hσ).2
    have hne1 : σ ≠ 1 := fun h => hnotT (h ▸ Finset.mem_insert_self _ _)
    have hcard0 : (Finset.univ.filter fun i : Fin m => σ i ≠ i).card ≠ 0 := by
      intro h0
      apply hne1
      apply Equiv.ext
      intro i
      by_contra hne
      simp only [Equiv.Perm.one_apply] at hne
      have : i ∈ Finset.univ.filter (fun i : Fin m => σ i ≠ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact Finset.notMem_empty _ this
    have hcard1 := moved_card_ne_one σ
    have hcard2 : (Finset.univ.filter fun i : Fin m => σ i ≠ i).card ≠ 2 := by
      intro h2
      obtain ⟨i, j, hlt, rfl⟩ := perm_eq_swap_of_moved_card_two σ h2
      exact hnotT (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩))
    exact dvd_mul_of_dvd_right (eight_dvd_prod_of_three_moved σ (by omega)) _
  have hdet_split : A.det = (∏ i : Fin m, A i i) +
      (∑ ij ∈ pairs, -(∏ i : Fin m, A (Equiv.swap ij.1 ij.2 i) i)) +
      (∑ σ ∈ Finset.univ \ T, (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, A (σ i) i) := by
    rw [Matrix.det_apply']
    simp only [Int.cast_id]
    have hU : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
    rw [show (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, A (σ i) i) =
        (∑ σ ∈ T, (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, A (σ i) i) +
        (∑ σ ∈ Finset.univ \ T, (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, A (σ i) i) by
      rw [← Finset.sum_union disjoint_sdiff_self_right, hU]]
    congr 1
    rw [show T = insert 1 swaps from rfl, Finset.sum_insert h1_not_swaps]
    congr 1
    · simp only [Equiv.Perm.sign_one, Equiv.Perm.one_apply, Units.val_one, one_mul]
    · rw [Finset.sum_image hswaps_inj]
      apply Finset.sum_congr rfl
      intro ⟨i, j⟩ hij
      have hne : i ≠ j := (Finset.mem_filter.mp hij).2.ne
      rw [Equiv.Perm.sign_swap hne]
      simp
  have hterm_mod8 : ∀ ij ∈ pairs,
      (-(∏ x : Fin m, A (Equiv.swap ij.1 ij.2 x) x)) % 8 =
        (if A ij.1 ij.2 % 4 = 2 then 4 else 0) % 8 := by
    intro ⟨i, j⟩ hij
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    have hne : i ≠ j := hlt.ne
    let rest := (Finset.univ.erase i).erase j
    have hrest_eq : ∏ x : Fin m, A (Equiv.swap i j x) x =
        A i j * A i j * ∏ x ∈ rest, A x x := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      have hsym : A j i = A i j := diffHalf_symm m j i
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hsym, ← mul_assoc]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
      have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    rw [hrest_eq]
    have hodd : Odd (∏ x ∈ rest, A x x) := prod_odd_of_forall rest (fun x => A x x) fun x _ => diffHalf_diag_odd m x
    obtain ⟨q, hq⟩ := hodd
    obtain ⟨t, ht⟩ := diffHalf_off_even m hne
    change A i j = 2 * t at ht
    dsimp only
    rw [hq, ht]
    by_cases hte : t % 2 = 1
    · have h4 : (2 * t) % 4 = 2 := by omega
      simp only [h4, ↓reduceIte]
      have : 8 ∣ (-(2 * t * (2 * t) * (2 * q + 1))) - 4 := by
        obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
        exact ⟨-(2 * u + 1) ^ 2 * q - 2 * u * (u + 1) - 1, by ring⟩
      omega
    · have h4 : (2 * t) % 4 ≠ 2 := by omega
      simp only [h4, ↓reduceIte]
      have : 8 ∣ -(2 * t * (2 * t) * (2 * q + 1)) := by
        obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
        refine ⟨-(2 * u * u * (2 * q + 1)), by ring⟩
      omega
  have hsum_mod8 : (∑ ij ∈ pairs, -(∏ x : Fin m, A (Equiv.swap ij.1 ij.2 x) x)) % 8 =
      (4 * ((((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun ij => ij.1 < ij.2 ∧ A ij.1 ij.2 % 4 = 2)).card : ℕ) : ℤ)) % 8 := by
    have h1 : (∑ ij ∈ pairs, -(∏ x : Fin m, A (Equiv.swap ij.1 ij.2 x) x)) % 8 =
        (∑ ij ∈ pairs, if A ij.1 ij.2 % 4 = 2 then (4 : ℤ) else 0) % 8 := by
      have aux : ∀ (f1 f2 : Fin m × Fin m → ℤ) (s : Finset (Fin m × Fin m)),
          (∀ x ∈ s, f1 x % 8 = f2 x % 8) →
          (∑ x ∈ s, f1 x) % 8 = (∑ x ∈ s, f2 x) % 8 := fun f1 f2 s h => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have h1 := h a (Finset.mem_insert_self _ _)
          have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
          omega
      exact aux _ _ pairs hterm_mod8
    rw [h1]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_eq : (pairs.filter (fun ij => A ij.1 ij.2 % 4 = 2)).card =
        ((Finset.univ : Finset (Fin m × Fin m)).filter
          (fun ij => ij.1 < ij.2 ∧ A ij.1 ij.2 % 4 = 2)).card := by
      congr 1
      ext ij
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcard_eq]
  have hdiag_eq : (∏ i : Fin m, A i i) = ∏ i : Fin m, (2 - pInt (m + m - 1 - i.val - i.val)) := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [A, diffHalf, Matrix.sub_apply, M, Matrix.of_apply, sub_self, Int.natAbs_zero]
    change pInt 0 - pInt (m + m - 1 - i.val - i.val) = _
    rw [pInt_zero]
  obtain ⟨q, hq⟩ := hrest_dvd
  rw [hdet_split, hdiag_eq, hq]
  unfold diffHalfMod8
  dsimp only [A] at hsum_mod8 ⊢
  omega

/-- Residual `diffHalf m` orders with `det (diffHalf m) ≡ 1 (mod 8)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → diffHalfMod8 m = 1 → (diffHalf m).det.natAbs ≠ 1

/-- Residual `diffHalf m` orders with `det (diffHalf m) ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → diffHalfMod8 m = 7 → (diffHalf m).det.natAbs ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a356490_R1_H2_R1.H2 := by
  intro h1 h2 m hm hdet1
  have hmod : diffHalfMod8 m = 1 ∨ diffHalfMod8 m = 7 := by
    rw [← det_diffHalf_mod8 m]
    rcases Int.natAbs_eq_iff.mp hdet1 with h | h <;> simp [diffHalf, pInt, h]
  rcases hmod with hm1 | hm7
  · exact h1 m hm hm1 hdet1
  · exact h2 m hm hm7 hdet1

end OMA.R_oeis_a356490_R1_H2_R1_H2_R1
