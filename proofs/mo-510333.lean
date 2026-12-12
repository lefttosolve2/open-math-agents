import OMAStatements.S_mo_510333

namespace OMA

open OMA.S_mo_510333

private lemma nested_maxBuildingSet_iff {L : Type*} [SemilatticeSup L] [OrderBot L] (S : Set L) :
    isNested (maxBuildingSet L) S ↔ S ⊆ maxBuildingSet L ∧ isChain S := by
  unfold isNested isChain maxBuildingSet
  constructor
  · rintro ⟨hsub, hnest⟩
    refine ⟨hsub, ?_⟩
    intro x hx y hy
    apply hnest x hx y hy
    intro hsup
    have hxbot : x = ⊥ := le_bot_iff.mp (hsup ▸ le_sup_left)
    exact hsub hx hxbot
  · rintro ⟨hsub, hch⟩
    refine ⟨hsub, ?_⟩
    intro x hx y hy _
    exact hch x hx y hy

private lemma drinfeld_iff_dpComplement {F K : Type*} [CommRing F] [CommRing K]
    (ι : F → K) {n : ℕ} (v : Fin n → K) :
    inDrinfeldSpace ι v ↔ inDPComplement ι v := by
  unfold inDrinfeldSpace inDPComplement
  constructor
  · intro hdr W ⟨w, hwW, hw0⟩
    exact ⟨w, hwW, hdr w hw0⟩
  · intro hdp w hw0
    rcases hdp {w} ⟨w, rfl, hw0⟩ with ⟨w', hw', hne⟩
    have heq : w' = w := hw'
    rw [← heq]
    exact hne

private lemma bl0Map_eq_zero_iff {K : Type*} [Field K] {n : ℕ} (i : Fin n)
    (t : K) (y : Fin n → K) (hyi : y i = 1) :
    bl0Map t y = 0 ↔ t = 0 := by
  unfold bl0Map
  constructor
  · intro h0
    have hi : t * y i = 0 := congrFun h0 i
    rw [hyi, mul_one] at hi
    exact hi
  · intro ht
    funext j
    rw [ht, zero_mul]
    rfl

private lemma dotProd_bl0Map {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (t : K) (y : Fin n → K) :
    dotProd c (bl0Map t y) = t * dotProd c y := by
  unfold dotProd bl0Map
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

private lemma bl0Transition_gluing {K : Type*} [Field K] {n : ℕ} (j : Fin n)
    (t : K) (y : Fin n → K) (hyj : y j ≠ 0) :
    let tr := bl0Transition j t y
    tr.2 j = 1 ∧ bl0Map tr.1 tr.2 = bl0Map t y := by
  dsimp only [bl0Transition]
  refine ⟨div_self hyj, ?_⟩
  unfold bl0Map
  funext k
  calc (t * y j) * (y k / y j) = t * (y k / y j * y j) := by ring
    _ = t * y k := by rw [div_mul_cancel₀ _ hyj]

private lemma reesMap_injective {R : Type*} [CommRing R] [IsDomain R]
    (h : R) (hh : h ≠ 0) (k : ℕ) :
    Function.Injective (reesMap h k) := by
  intro r s hrs
  unfold reesMap at hrs
  exact mul_right_cancel₀ (pow_ne_zero k hh) hrs

private lemma reesMap_mul {R : Type*} [CommRing R] (h : R) (k m : ℕ) (r s : R) :
    reesMap h k r * reesMap h m s = reesMap h (k + m) (r * s) := by
  unfold reesMap
  rw [pow_add]
  ring

private lemma qBinom_one (q : ℕ) : ∀ n : ℕ,
    qBinom q (n + 1) 1 = ∑ i : Fin (n + 1), q ^ i.val
  | 0 => by
    simp [qBinom]
  | n + 1 => by
    have ih := qBinom_one q n
    rw [qBinom, pow_one, qBinom, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
    rw [Finset.mul_sum, add_comm]

private lemma qBinom_self (q : ℕ) : ∀ n : ℕ, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ m d : ℕ, m < d → qBinom q m d = 0 := by
      intro m
      induction m with
      | zero =>
        intro d hd
        cases d with
        | zero => omega
        | succ d' => rfl
      | succ m ih =>
        intro d hd
        cases d with
        | zero => omega
        | succ d' =>
          simp only [qBinom]
          have h1 : m < d' + 1 := by omega
          have h2 : m < d' := by omega
          rw [ih (d' + 1) h1, ih d' h2]
          ring
    simp only [qBinom]
    rw [hgt n (n + 1) (Nat.lt_succ_self n), qBinom_self q n]
    ring

private lemma boundaryDivisorCount_two (q : ℕ) : boundaryDivisorCount q 2 = q + 1 := by
  unfold boundaryDivisorCount
  rw [Fin.sum_univ_one]
  simp only [zero_add, qBinom]
  ring

private lemma boundaryDivisorCount_three (q : ℕ) :
    boundaryDivisorCount q 3 = 2 * (q ^ 2 + q + 1) := by
  unfold boundaryDivisorCount
  rw [Fin.sum_univ_two]
  simp only [zero_add, Nat.reduceAdd, qBinom]
  ring

end OMA

open OMA OMA.S_mo_510333 in
theorem OMA.solution : type_of% @OMA.S_mo_510333.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _ _ S
    exact nested_maxBuildingSet_iff S
  · intro F K _ _ ι n v
    exact drinfeld_iff_dpComplement ι v
  · refine ⟨?_, ?_, ?_⟩
    · intro K _ n i t y hyi
      exact bl0Map_eq_zero_iff i t y hyi
    · intro K _ n c t y
      exact dotProd_bl0Map c t y
    · intro K _ n j t y hyj
      exact bl0Transition_gluing j t y hyj
  · refine ⟨?_, qBinom_one, boundaryDivisorCount_two, boundaryDivisorCount_three, qBinom_self⟩
    intro R _ _ h hh
    exact ⟨reesMap_injective h hh, reesMap_mul h⟩
