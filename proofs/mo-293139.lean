import OMAStatements.S_mo_293139
import Mathlib
open OMA.S_mo_293139 Finset
private lemma intervalCard (R : ℕ) : (Icc (-(R : ℤ)) R).card = 2*R+1 := by
  rw [Int.card_Icc]; omega

private theorem exceptionalBound : ∀ s : ℕ, 3 ≤ s → ∀ Y R : ℕ, 1 ≤ Y → 1 ≤ R →
    (exceptional s Y R).card ≤ (2 * R + 1)^s * (2 * Y + 1)^(s-1) := by
  classical
  intro s hs Y R hY hR
  let B := (box s R).erase 0
  let F := fun x : Vec s => (box s Y).filter fun y => ∑ i, x i * y i ^ 3 = 0
  have sub : exceptional s Y R ⊆ B.biUnion F := by
    intro y hy
    obtain ⟨hyY, _, x, hx, hn, he⟩ := mem_filter.mp (show y ∈ (box s Y).filter _ from hy)
    exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hn,hx⟩, mem_filter.mpr ⟨hyY,he⟩⟩
  have single (x) (hx : x ∈ B) : (F x).card ≤ (2*Y+1)^(s-1) := by
    have hn := (mem_erase.mp hx).1
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    let T := Fintype.piFinset fun i : Fin s => if i = j then ({0} : Finset ℤ) else Icc (-(Y : ℤ)) Y
    let p := fun y : Vec s => Function.update y j 0
    have inj : (F x).card ≤ T.card := by
      apply card_le_card_of_injOn p
      · intro y hy
        apply Fintype.mem_piFinset.mpr
        intro i
        by_cases h : i = j
        · simp [p,h]
        · simpa [p,h] using Fintype.mem_piFinset.mp (mem_filter.mp hy).1 i
      · intro y hy z hz he
        have eqv (i) (h : i ≠ j) : y i = z i := by simpa [p,h] using congrFun he i
        have oth : (∑ i ∈ univ.erase j, x i * y i ^ 3) = ∑ i ∈ univ.erase j, x i * z i ^ 3 := by
          apply sum_congr rfl
          intro i hi
          rw [eqv i (mem_erase.mp hi).1]
        have a := sum_erase_add univ (fun i => x i * y i ^ 3) (mem_univ j)
        have b := sum_erase_add univ (fun i => x i * z i ^ 3) (mem_univ j)
        rw [(mem_filter.mp hy).2, oth] at a
        rw [(mem_filter.mp hz).2] at b
        have c : y j ^ 3 = z j ^ 3 := mul_left_cancel₀ hj (by linarith [a,b] : x j * y j ^ 3 = x j * z j ^ 3)
        funext i
        by_cases h : i = j
        · subst i; exact (show Odd 3 by decide).strictMono_pow.injective c
        · exact eqv i h
    apply inj.trans_eq
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_singleton, intervalCard]
    have hcard : (Finset.univ.filter (fun i : Fin s => i ≠ j)).card = s - 1 := by
      have he : Finset.univ.filter (fun i : Fin s => i ≠ j) = Finset.univ.erase j := by
        ext i
        simp
      rw [he, Finset.card_erase_of_mem (Finset.mem_univ j)]
      simp
    simp [Finset.prod_ite, Finset.card_erase_of_mem, hcard]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _x ∈ B, (2*Y+1)^(s-1) := sum_le_sum single
    _ ≤ _ := by
      have hh : B.card ≤ (box s R).card := card_le_card (erase_subset _ _)
      have hbox : (box s R).card = (2 * R + 1)^s := by
        rw [OMA.S_mo_293139.box, Fintype.card_piFinset]
        simp only [intervalCard, Finset.prod_const, Finset.card_univ]
        aesop
      rw [hbox] at hh
      simpa [Finset.sum_const, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_right ((2*Y+1)^(s-1)) hh

private lemma boxCard (s Y : ℕ) : (box s Y).card = (2*Y+1)^s := by
  simp [OMA.S_mo_293139.box, Fintype.card_piFinset, intervalCard]
  grind

theorem OMA.solution : type_of% @OMA.S_mo_293139.main := by
  classical
  intro s hs X Y R hXY hY hR
  let P := (box s Y).filter primitive
  let E := exceptional s Y R
  let w := fun y : Vec s => ∏ i ∈ range (s-2), invMinimum y (i+1)
  have posR : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have upper (y : Vec s) (hy : y ∈ P) (k : ℕ) : invMinimum y (k+1) ≤ (if y ∈ E then 1 else 1/(R:ℝ)) := by
    apply csSup_le (Set.insert_nonempty ..)
    intro a ha
    rcases ha with he | ⟨r,hr,rfl,v,hv,hv'⟩
    · subst a; split <;> positivity
    · split
      · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
      · rename_i hn
        apply one_div_le_one_div_of_le posR
        apply Nat.cast_le.mpr
        by_contra! lt
        let i : Fin (k+1) := 0
        apply hn
        apply mem_filter.mpr
        refine ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,v i,?_,hv.ne_zero i,(hv' i).2⟩
        apply Fintype.mem_piFinset.mpr
        intro j
        have t := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hv' i).1 j)
        apply Finset.mem_Icc.mpr
        constructor <;> omega
  have nn (y : Vec s) (k : ℕ) : 0 ≤ invMinimum y k := by
    apply le_csSup _ (Set.mem_insert ..)
    refine ⟨1, ?_⟩
    intro a ha
    rcases ha with he | ⟨r,hr,rfl,_⟩
    · subst a; norm_num
    · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
  have hweight (y) (hy : y ∈ P) : w y ≤ (if y ∈ E then 1 else 0) + (1/(R:ℝ))^(s-2) := by
    have hh := Finset.prod_le_prod (s := range (s-2)) (fun i _ => nn y (i+1)) (fun i _ => upper y hy i)
    by_cases he : y ∈ E
    · simp [he] at hh ⊢; exact hh.trans (le_add_of_nonneg_right (by positivity))
    · simpa [he,w] using hh
  have pcard : (P.card : ℝ) ≤ (2*(Y:ℝ)+1)^s := by
    exact_mod_cast ((card_filter_le ..).trans_eq (boxCard s Y) : P.card ≤ _)
  have ecard : (E.card : ℝ) ≤ (2*(R:ℝ)+1)^s*(2*(Y:ℝ)+1)^(s-1) := by exact_mod_cast exceptionalBound s hs Y R hY hR
  have hw := sum_le_sum hweight
  rw [sum_add_distrib] at hw
  have ci : (∑ y ∈ P, (if y ∈ E then (1:ℝ) else 0)) ≤ E.card := by
    simp only [sum_boole]; exact_mod_cast card_le_card (show P.filter (· ∈ E) ⊆ E from fun y hy => (mem_filter.mp hy).2)
  simp only [sum_const, nsmul_eq_mul] at hw
  change (∑ y ∈ P, (1 + (X:ℝ)^(s-2)*w y)) ≤ _
  rw [sum_add_distrib, ← mul_sum]; simp only [sum_const, nsmul_eq_mul, mul_one]
  exact add_le_add pcard (mul_le_mul_of_nonneg_left (hw.trans (add_le_add (ci.trans ecard) (mul_le_mul_of_nonneg_right pcard (by positivity)))) (by positivity))
