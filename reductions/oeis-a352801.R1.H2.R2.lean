import OMAReductions.R_oeis_a352801_R1

/-! Symmetric witnesses from the Kyoto catalog of Jeremy Tan (Parcly Taxel),
commit 3acbc6109ce64388370627c7c3016bd519c7fefa, with new column permutations.
Restricted row counting follows the path-counting method of Dybizbanski, Dzido and Radziszowski. -/
open Finset OMA.S_oeis_a352801
namespace OMA.R_oeis_a352801_R1_H2_R2

theorem rowsWitness {n w : ℕ} (r : Fin n → Finset (Fin n))
    (hs : ∀ i j, j ∈ r i ↔ i ∈ r j)
    (hr : ∀ i k, i ≠ k → (r i ∩ r k).card ≤ 1)
    (hc : ∑ i, (r i).card = w) :
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ T.card = w := by
  let T : Finset (Fin n × Fin n) := univ.filter fun p => p.2 ∈ r p.1
  have memT (i j : Fin n) : (i,j) ∈ T ↔ j ∈ r i := by simp [T]
  refine ⟨T, fun i j => (memT i j).trans ((hs i j).trans (memT j i).symm), ?_, ?_⟩
  · intro i k j l hik hjl h
    apply hjl
    apply (card_le_one.mp (hr i k hik)) j _ l _
    · exact mem_inter.mpr ⟨(memT _ _).mp h.1,(memT _ _).mp h.2.2.1⟩
    · exact mem_inter.mpr ⟨(memT _ _).mp h.2.1,(memT _ _).mp h.2.2.2⟩
  · rw [← OMA.R_oeis_a352801_R1.rowCount]
    convert hc using 1
    apply sum_congr rfl
    intro i _
    congr 1
    ext j
    simp [T]

theorem restrictedBound {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : RectFree S)
    (I : Finset (Fin n)) (q : ℕ) :
    2*q*(∑ i ∈ I, (univ.filter (fun j : Fin n => (i,j) ∈ S)).card) ≤
      I.card*I.card-I.card+n*(q*(q+1)) := by
  classical
  let col (j : Fin n) := I.filter fun i => (i,j) ∈ S
  have hp : ∑ j, (col j).offDiag.card ≤ I.offDiag.card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro x hx
      have h := mem_offDiag.mp (mem_sigma.mp hx).2
      exact mem_offDiag.mpr ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.2.1).1,h.2.2⟩
    · rintro ⟨j,i,k⟩ hx ⟨l,a,b⟩ hy he
      change (i,k) = (a,b) at he
      cases he
      have h := mem_offDiag.mp (mem_sigma.mp hx).2
      have g := mem_offDiag.mp (mem_sigma.mp hy).2
      have eq : j = l := by
        by_contra hjl
        exact hS i k j l h.2.2 hjl ⟨(mem_filter.mp h.1).2,(mem_filter.mp g.1).2,
          (mem_filter.mp h.2.1).2,(mem_filter.mp g.2.1).2⟩
      subst l
      rfl
  have hcount : (∑ j, (col j).card) = ∑ i ∈ I, (univ.filter (fun j : Fin n => (i,j) ∈ S)).card := by
    simp only [col, card_filter]
    rw [sum_comm]
  have ht := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun j _ => OMA.R_oeis_a352801_R1.tangent (col j).card q)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hcount] at ht
  simp only [offDiag_card] at hp
  rw [show q*(n*q+n*1) = n*(q*(q+1)) by ring] at ht
  exact ht.trans (Nat.add_le_add_right hp _)

theorem trim {n r b t : ℕ} {S : Finset (Fin n × Fin n)} (hr : r ≤ n)
    (hlt : b < r*(t+1))
    (hbound : ∀ I : Finset (Fin n), I.card = r →
      (∑ i ∈ I, (univ.filter (fun j : Fin n => (i,j) ∈ S)).card) ≤ b) :
    S.card ≤ b+(n-r)*t := by
  classical
  let deg (i : Fin n) := (univ.filter (fun j : Fin n => (i,j) ∈ S)).card
  let high := univ.filter (fun i => t < deg i)
  have hsmall : high.card ≤ r := by
    by_contra! h
    obtain ⟨I, hI, hc⟩ := exists_subset_card_eq h.le
    have hsum : (∑ _i ∈ I, (t+1)) ≤ ∑ i ∈ I, deg i :=
      sum_le_sum (g := deg) (f := fun _ => t+1) fun i hi => Nat.succ_le_of_lt (mem_filter.mp (hI hi)).2
    simp only [sum_const, smul_eq_mul, hc] at hsum
    exact (Nat.not_le_of_lt hlt) (hsum.trans (hbound I hc))
  obtain ⟨I, hsub, _, hc⟩ := exists_subsuperset_card_eq (subset_univ high) hsmall
    (show r ≤ (univ : Finset (Fin n)).card by simpa using hr)
  have hrest : (∑ i ∈ univ \ I, deg i) ≤ ∑ _i ∈ univ \ I, t := by
    apply sum_le_sum
    intro i hi
    by_contra! h
    exact (mem_sdiff.mp hi).2 (hsub (mem_filter.mpr ⟨mem_univ _, h⟩))
  simp only [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc] at hrest
  have hs := Nat.add_le_add (hbound I hc) hrest
  rw [← OMA.R_oeis_a352801_R1.rowCount]
  change (∑ i, deg i) ≤ _
  rw [← sum_sdiff (f := deg) (subset_univ I)]
  simpa only [add_comm] using hs

theorem witness6 : ∃ T : Finset (Fin 6 × Fin 6), Symm T ∧ RectFree T ∧ T.card = 16 := by
  apply rowsWitness (![{0,1,4},{0,2,5},{1,3,5},{2,3,4},{0,3},{1,2}] : Fin 6 → Finset (Fin 6))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness8 : ∃ T : Finset (Fin 8 × Fin 8), Symm T ∧ RectFree T ∧ T.card = 24 := by
  apply rowsWitness (![{0,1,2},{0,3,4},{0,5,6},{1,4,7},{1,3,5},{2,4,6},{2,5,7},{3,6,7}] : Fin 8 → Finset (Fin 8))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness9 : ∃ T : Finset (Fin 9 × Fin 9), Symm T ∧ RectFree T ∧ T.card = 29 := by
  apply rowsWitness (![{2,3,4,5},{2,6,7,8},{0,1,2},{0,3,6},{0,5,8},{0,4,7},{1,3,7},{1,5,6},{1,4,8}] : Fin 9 → Finset (Fin 9))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness10 : ∃ T : Finset (Fin 10 × Fin 10), Symm T ∧ RectFree T ∧ T.card = 34 := by
  apply rowsWitness (![{0,4,5,6},{1,4,7,8},{2,5,7,9},{3,6,8,9},{0,1,9},{0,2,8},{0,3,7},{1,2,6},{1,3,5},{2,3,4}] : Fin 10 → Finset (Fin 10))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness11 : ∃ T : Finset (Fin 11 × Fin 11), Symm T ∧ RectFree T ∧ T.card = 39 := by
  apply rowsWitness (![{0,1,6,7},{0,2,8,9},{1,3,8,10},{2,4,6,10},{3,5,6,9},{4,5,7,8},{0,3,4},{0,5,10},{1,2,5},{1,4,9},{2,3,7}] : Fin 11 → Finset (Fin 11))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness12 : ∃ T : Finset (Fin 12 × Fin 12), Symm T ∧ RectFree T ∧ T.card = 45 := by
  apply rowsWitness (![{0,1,2,9},{0,3,4,10},{0,5,6,11},{1,3,7,11},{1,5,8,10},{2,4,8,11},{2,6,7,10},{3,6,8,9},{4,5,7,9},{0,7,8},{1,4,6},{2,3,5}] : Fin 12 → Finset (Fin 12))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness14 : ∃ T : Finset (Fin 14 × Fin 14), Symm T ∧ RectFree T ∧ T.card = 56 := by
  apply rowsWitness (![{0,1,2,3},{0,4,5,6},{0,7,8,9},{0,10,11,12},{1,4,7,10},{1,6,9,11},{1,5,8,13},{2,4,11,13},{2,6,8,10},{2,5,9,12},{3,4,8,12},{3,5,7,11},{3,9,10,13},{6,7,12,13}] : Fin 14 → Finset (Fin 14))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness15 : ∃ T : Finset (Fin 15 × Fin 15), Symm T ∧ RectFree T ∧ T.card = 61 := by
  apply rowsWitness (![{2,3,4,5,14},{6,7,8,9,14},{0,2,6,10},{0,5,9,13},{0,4,8,12},{0,3,7,11},{1,2,8,11},{1,5,7,10},{1,4,6,13},{1,3,9,12},{2,7,12,13},{5,6,11,12},{4,9,10,11},{3,8,10,13},{0,1,14}] : Fin 15 → Finset (Fin 15))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness16 : ∃ T : Finset (Fin 16 × Fin 16), Symm T ∧ RectFree T ∧ T.card = 67 := by
  apply rowsWitness (![{3,4,5,6,7},{4,8,12,13,14},{3,8,9,10,11},{0,2,3,12},{0,1,5,8},{0,4,9,15},{0,7,11,14},{0,6,10,13},{1,2,4,11},{2,5,10,14},{2,7,9,13},{2,6,8,15},{1,3,13,15},{1,7,10,12},{1,6,9,14},{5,11,12,15}] : Fin 16 → Finset (Fin 16))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness17 : ∃ T : Finset (Fin 17 × Fin 17), Symm T ∧ RectFree T ∧ T.card = 74 := by
  apply rowsWitness (![{0,6,7,8,9},{1,6,10,11,12},{2,7,10,13,14},{3,8,11,13,15},{4,9,12,13,16},{5,6,14,15,16},{0,1,5,13},{0,2,12,15},{0,3,10,16},{0,4,11,14},{1,2,8,16},{1,3,9,14},{1,4,7,15},{2,3,4,6},{2,5,9,11},{3,5,7,12},{4,5,8,10}] : Fin 17 → Finset (Fin 17))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness18 : ∃ T : Finset (Fin 18 × Fin 18), Symm T ∧ RectFree T ∧ T.card = 81 := by
  apply rowsWitness (![{0,1,9,10,11},{0,2,12,13,14},{1,2,15,16,17},{3,4,9,12,15},{3,5,10,13,16},{4,5,11,14,17},{6,8,10,14,15},{7,8,11,12,16},{6,7,9,13,17},{0,3,8,17},{0,4,6,16},{0,5,7,15},{1,3,7,14},{1,4,8,13},{1,5,6,12},{2,3,6,11},{2,4,7,10},{2,5,8,9}] : Fin 18 → Finset (Fin 18))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness19 : ∃ T : Finset (Fin 19 × Fin 19), Symm T ∧ RectFree T ∧ T.card = 88 := by
  apply rowsWitness (![{0,1,2,12,13},{0,3,4,14,15},{0,5,6,16,17},{1,5,7,14,18},{1,8,9,15,16},{2,3,10,16,18},{2,8,11,14,17},{3,7,9,12,17},{4,6,8,12,18},{4,7,11,13,16},{5,10,11,12,15},{6,9,10,13,14},{0,7,8,10},{0,9,11,18},{1,3,6,11},{1,4,10,17},{2,4,5,9},{2,6,7,15},{3,5,8,13}] : Fin 19 → Finset (Fin 19))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness20 : ∃ T : Finset (Fin 20 × Fin 20), Symm T ∧ RectFree T ∧ T.card = 96 := by
  apply rowsWitness (![{0,1,2,3,16},{0,4,5,6,17},{0,7,8,9,18},{0,10,11,12,19},{1,4,7,13,19},{1,5,10,14,18},{1,8,11,15,17},{2,4,12,15,18},{2,6,8,14,19},{2,9,10,13,17},{3,5,9,15,19},{3,6,11,13,18},{3,7,12,14,17},{4,9,11,14,16},{5,8,12,13,16},{6,7,10,15,16},{0,13,14,15},{1,6,9,12},{2,5,7,11},{3,4,8,10}] : Fin 20 → Finset (Fin 20))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness22 : ∃ T : Finset (Fin 22 × Fin 22), Symm T ∧ RectFree T ∧ T.card = 108 := by
  apply rowsWitness (![{1,2,3,4,5,6},{0,1},{0,2,7,8,9},{0,3,10,11,12},{0,4,13,14,15},{0,6,19,20,21},{0,5,16,17,18},{2,10,13,16,19},{2,11,14,17,20},{2,12,15,18,21},{3,7,13,18,20},{3,8,14,16,21},{3,9,15,17,19},{4,7,10,17,21},{4,8,11,18,19},{4,9,12,16,20},{6,7,11,15,16},{6,8,12,13,17},{6,9,10,14,18},{5,7,12,14,19},{5,8,10,15,20},{5,9,11,13,21}] : Fin 22 → Finset (Fin 22))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness23 : ∃ T : Finset (Fin 23 × Fin 23), Symm T ∧ RectFree T ∧ T.card = 115 := by
  apply rowsWitness (![{0,9,15,20,22},{8,14,19,21,22},{7,13,18,20,21},{6,12,17,19,20},{5,11,16,18,19},{4,10,15,17,18},{3,9,14,16,17},{2,8,13,15,16},{1,7,12,14,15},{0,6,11,13,14},{5,10,12,13,22},{4,9,11,12,21},{3,8,10,11,20},{2,7,9,10,19},{1,6,8,9,18},{0,5,7,8,17},{4,6,7,16,22},{3,5,6,15,21},{2,4,5,14,20},{1,3,4,13,19},{0,2,3,12,18},{1,2,11,17,22},{0,1,10,16,21}] : Fin 23 → Finset (Fin 23))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witness24 : ∃ T : Finset (Fin 24 × Fin 24), Symm T ∧ RectFree T ∧ T.card = 122 := by
  apply rowsWitness (![{4,5,6,7,8,22},{4,9,10,11,12,23},{5,13,14,15,16,23},{9,13,17,18,19,22},{0,1,10,14,22},{0,2,6,17,23},{0,5,11,18,20},{0,8,9,16,21},{0,7,12,15,19},{1,3,7,18,23},{1,4,15,17,21},{1,6,11,16,19},{1,8,12,13,20},{2,3,12,16,22},{2,4,14,19,20},{2,8,10,15,18},{2,7,11,13,21},{3,5,10,19,21},{3,6,9,15,20},{3,8,11,14,17},{6,12,14,18,21},{7,10,16,17,20},{0,3,4,13},{1,2,5,9}] : Fin 24 → Finset (Fin 24))
  · decide +kernel
  · decide +kernel
  · decide +kernel

def H1 : Prop := ∀ n w : ℕ, (n,w) ∈ ([(8,24),(9,29),(14,56),(15,61),(16,67),(17,74),(22,108),(23,115),(24,122)] : List (ℕ × ℕ)) →
  ∀ S : Finset (Fin n × Fin n), RectFree S → S.card ≤ w

def H2 : Prop := ∀ n : ℕ, 25 ≤ n → (∀ q : ℕ, IsPrimePow q → n ≠ q*(q+1)+1) →
  ∀ S : Finset (Fin n × Fin n), RectFree S →
  ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card ≤ T.card

theorem main : H1 → H2 → OMA.R_oeis_a352801_R1.H2 := by
  intro small large n hn hplane S hs
  by_cases h : 25 ≤ n
  · exact large _ h hplane _ hs
  have hn' : n ≤ 24 := by omega
  interval_cases n
  · obtain ⟨T,hT,hR,hc⟩ := witness6
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    apply (trim (S := S) (r := 5) (b := 14) (t := 2) (by decide) (by decide) ?_)
    intro I hI
    have hb := restrictedBound hs I 2
    rw [hI] at hb
    omega
  · exact (hplane 2 (by exact Nat.Prime.isPrimePow (by decide)) (by decide)).elim
  · obtain ⟨T,hT,hR,hc⟩ := witness8
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 8 24 (by decide) S hs
  · obtain ⟨T,hT,hR,hc⟩ := witness9
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 9 29 (by decide) S hs
  · obtain ⟨T,hT,hR,hc⟩ := witness10
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    apply (trim (S := S) (r := 6) (b := 22) (t := 3) (by decide) (by decide) ?_)
    intro I hI
    have hb := restrictedBound hs I 2
    rw [hI] at hb
    omega
  · obtain ⟨T,hT,hR,hc⟩ := witness11
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    apply (trim (S := S) (r := 7) (b := 27) (t := 3) (by decide) (by decide) ?_)
    intro I hI
    have hb := restrictedBound hs I 2
    rw [hI] at hb
    omega
  · obtain ⟨T,hT,hR,hc⟩ := witness12
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    apply (trim (S := S) (r := 10) (b := 39) (t := 3) (by decide) (by decide) ?_)
    intro I hI
    have hb := restrictedBound hs I 3
    rw [hI] at hb
    omega
  · exact (hplane 3 (by exact Nat.Prime.isPrimePow (by decide)) (by decide)).elim
  · obtain ⟨T,hT,hR,hc⟩ := witness14
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 14 56 (by decide) S hs
  · obtain ⟨T,hT,hR,hc⟩ := witness15
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 15 61 (by decide) S hs
  · obtain ⟨T,hT,hR,hc⟩ := witness16
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 16 67 (by decide) S hs
  · obtain ⟨T,hT,hR,hc⟩ := witness17
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 17 74 (by decide) S hs
  · obtain ⟨T,hT,hR,hc⟩ := witness18
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    apply (trim (S := S) (r := 10) (b := 49) (t := 4) (by decide) (by decide) ?_)
    intro I hI
    have hb := restrictedBound hs I 2
    rw [hI] at hb
    omega
  · obtain ⟨T,hT,hR,hc⟩ := witness19
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    apply (trim (S := S) (r := 13) (b := 64) (t := 4) (by decide) (by decide) ?_)
    intro I hI
    have hb := restrictedBound hs I 3
    rw [hI] at hb
    omega
  · obtain ⟨T,hT,hR,hc⟩ := witness20
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    apply (trim (S := S) (r := 17) (b := 84) (t := 4) (by decide) (by decide) ?_)
    intro I hI
    have hb := restrictedBound hs I 4
    rw [hI] at hb
    omega
  · exact (hplane 4 (by exact (isPrimePow_nat_iff _).mpr ⟨2, 2, by decide, by decide, by decide⟩) (by decide)).elim
  · obtain ⟨T,hT,hR,hc⟩ := witness22
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 22 108 (by decide) S hs
  · obtain ⟨T,hT,hR,hc⟩ := witness23
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 23 115 (by decide) S hs
  · obtain ⟨T,hT,hR,hc⟩ := witness24
    refine ⟨T,hT,hR,?_⟩
    rw [hc]
    exact small 24 122 (by decide) S hs

end OMA.R_oeis_a352801_R1_H2_R2
