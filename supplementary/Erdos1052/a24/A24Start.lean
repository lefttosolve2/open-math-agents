import A24Moves

/-! The actual exponent profile supplies a realizable starting remainder. -/
namespace Erdos1052.Fifth73.Search
open Finset
set_option maxRecDepth 8192

def firstRemaining (n : ℕ) := (remaining n).erase 29

private theorem valuation_prod (T : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (pos : ∀ p ∈ T, 0<f p) :
    (T.prod f).factorization q = ∑ p ∈ T, (f p).factorization q := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T out ih =>
    have rest : ∀ p ∈ T, 0 < f p := fun p hp => pos p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert out,Finset.sum_insert out,
      Nat.factorization_mul (pos _ (Finset.mem_insert_self _ _)).ne' (Finset.prod_pos rest).ne',
      Finsupp.add_apply,ih rest]

private theorem seed_credit (q : ℕ) (t : Profile) (prime : q.Prime) :
    get (initial t).supplied q ≤ (numCore*842).factorization q := by
  let keys : List ℕ := [3,7,37,421,97,257,673]
  have table : ∀ q ∈ keys, q ∣ numCore*842 := by decide +kernel
  by_cases included : q ∈ keys
  · have supp := Nat.mem_primeFactors.mpr ⟨prime,table q included,
      (by decide +kernel : numCore*842 ≠ 0)⟩
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at supp
    have one : get (initial t).supplied q=1 := by
      simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at included
      rcases included with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    omega
  · have notIn : q≠3 ∧ q≠7 ∧ q≠37 ∧ q≠421 ∧ q≠97 ∧ q≠257 ∧ q≠673 := by
      simpa [keys] using included
    rcases notIn with ⟨a,b,c,d,e,f,g⟩
    simp [initial,get,List.lookup_cons,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,
      beq_eq_false_iff_ne.mpr c,beq_eq_false_iff_ne.mpr d,beq_eq_false_iff_ne.mpr e,
      beq_eq_false_iff_ne.mpr f,beq_eq_false_iff_ne.mpr g]

theorem first_supply {n : ℕ} (c : Case n) (t : Profile) :
    supplyInvariant n (firstRemaining n) (initial t) := by
  intro q prime odd
  have e := (compulsory_squares c).1
  have mem : 29 ∈ remaining n := by
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,by decide⟩
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,e]; decide
  have y : powerAt n 29=841 := by rw [powerAt,e]; decide
  let f := fun p => powerAt n p+1
  have eq : 2*n = (numCore*842)*(firstRemaining n).prod f := by
    have src := (residual_products c).2
    simp only [Nat.add_comm 1] at src
    rw [←Finset.prod_erase_mul _ _ mem,y] at src
    simpa only [f,firstRemaining,mul_assoc,mul_left_comm,mul_comm] using src
  have info := congrArg (fun v : ℕ => v.factorization q) eq
  have two : (2:ℕ).factorization q=0 := by
    rw [Nat.Prime.factorization (by decide),Finsupp.single_eq_of_ne odd]
  have pos (p) (_ : p ∈ firstRemaining n) : 0<f p := Nat.succ_pos _
  simp only [Nat.factorization_mul (by decide : (2:ℕ)≠0) c.perfect.2.ne',
    Nat.factorization_mul (by decide +kernel : numCore*842≠0) (Finset.prod_pos pos).ne',
    Finsupp.add_apply,two,zero_add,valuation_prod _ _ _ pos] at info
  rw [info]
  exact Nat.add_le_add_right (seed_credit q t prime) _

private theorem actual_at (n : ℕ) (i : Fin 5) :
    profileAt (actualProfile n) i=exponentClass (n.factorization (seed i)) := by fin_cases i <;> rfl

theorem first_minima {n p : ℕ} (c : Case n) (hp : p ∈ firstRemaining n) :
    get (initial (actualProfile n)).minima p ≤ n.factorization p := by
  let t := actualProfile n
  have coordinate (i : Fin 5) (eq : p=seed i) :
      get (initial t).minima p ≤ n.factorization p := by
    have lookup : get (initial t).minima (seed i) = 2^((profileAt t i).val+1) := by fin_cases i <;> rfl
    rw [eq,lookup]
    have pos := factor_positive (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2).1
    by_cases high : profileAt t i=4
    · have even := (remaining_spec c (Finset.mem_erase.mp hp).2).2.1
      have raw : exponentClass (n.factorization (seed i))=4 := (actual_at n i).symm.trans high
      rw [eq] at pos even
      have hd := high_exponent _ even raw
      rw [high]; exact Nat.le_of_dvd pos hd
    · obtain ⟨m,odd,he⟩ := actual_fits n i high
      have mpos : 0 < m := by obtain ⟨k,hk⟩ := odd; omega
      rw [he]
      exact Nat.le_mul_of_pos_right _ mpos
  by_cases mem : ∃ i : Fin 5, p=seed i
  · obtain ⟨i,eq⟩ := mem; exact coordinate i eq
  · have all (i : Fin 5) : p ≠ seed i := fun e => mem ⟨i,e⟩
    have a : p≠37 := all 0
    have b : p≠97 := all 1
    have c' : p≠257 := all 2
    have d : p≠673 := all 3
    have e : p≠421 := all 4
    change get [(37,_),(97,_),(257,_),(673,_),(421,_)] p ≤ _
    simp [get,List.lookup_cons,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,
      beq_eq_false_iff_ne.mpr c',beq_eq_false_iff_ne.mpr d,beq_eq_false_iff_ne.mpr e]

theorem first_remainder {n : ℕ} (c : Case n) :
    Remainder n (initial (actualProfile n)) (firstRemaining n) := by
  refine ⟨fun _ hp => (Finset.mem_erase.mp hp).2,?_,
    fun _ hp => first_minima c hp,first_residual c _,first_supply c _⟩
  intro p hp
  exact Nat.pow_pos (remaining_spec c (Finset.mem_erase.mp hp).2).1.pos

end Erdos1052.Fifth73.Search
