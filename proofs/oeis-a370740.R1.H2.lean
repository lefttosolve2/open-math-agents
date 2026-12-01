import OMAReductions.R_oeis_a370740_R1

/-! The missing primorial is itself an admissible next term. This gives a bound on the greedy choice and ensures that every new entry is positive and fresh. -/
namespace GreedyPrimorial
open OMA.S_oeis_a370740

private noncomputable def missing (L : List ℕ) := sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}
private def admissible (L : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∉ L ∧ rad (x * L.getLastD 1) = missing L

private theorem missing_spec (L : List ℕ) : IsPrimorial (missing L) ∧ missing L ∉ L := by
  apply Nat.sInf_mem (s := {q : ℕ | IsPrimorial q ∧ q ∉ L})
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (L.sum+1)
  refine ⟨primorial p, ⟨p,rfl⟩, ?_⟩
  intro mem
  have large : p ≤ primorial p := Nat.le_of_dvd (primorial_pos _) <|
    (Nat.mem_primeFactors.mp (primeFactors_primorial p ▸
      (Nat.mem_primesLE.mpr ⟨le_rfl,pr⟩ : p ∈ Nat.primesLE p))).2.1
  have small := List.le_sum_of_mem mem
  omega

private theorem rad_prim {P : ℕ} (h : IsPrimorial P) : rad P = P := by
  obtain ⟨m,rfl⟩ := h
  rw [rad,primeFactors_primorial,primorial_eq_prod_primesLE]

private theorem prim_dvd {P Q : ℕ} (hp : IsPrimorial P) (hq : IsPrimorial Q) (h : P ≤ Q) : P ∣ Q := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  rcases le_total i j with le | le
  · exact primorial_dvd_primorial le
  · rw [le_antisymm h (primorial_mono le)]

private theorem step_spec (L : List ℕ) (last : 0 < L.getLastD 1)
    (support : (L.getLastD 1).primeFactors ⊆ (missing L).primeFactors) :
    admissible L (next L) := by
  obtain ⟨hP,fresh⟩ := missing_spec L
  have pos : 0 < missing L := by obtain ⟨m,hm⟩ := hP; rw [hm]; exact primorial_pos _
  apply Nat.sInf_mem (s := {x : ℕ | admissible L x})
  refine ⟨missing L,pos,fresh,?_⟩
  simpa only [rad, Nat.primeFactors_mul pos.ne' last.ne', Finset.union_eq_left.mpr support]
    using rad_prim hP

private theorem state (n : ℕ) : 0 < (terms n).getLastD 1 ∧
    ((terms n).getLastD 1).primeFactors ⊆ (missing (terms n)).primeFactors := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    let L := terms n
    have st := step_spec L ih.1 ih.2
    have inc : missing L ≤ missing (L ++ [next L]) := by
      obtain ⟨hp,hf⟩ := missing_spec (L ++ [next L])
      exact Nat.sInf_le ⟨hp,fun h => hf (List.mem_append_left _ h)⟩
    have dv := prim_dvd (missing_spec L).1 (missing_spec (L ++ [next L])).1 inc
    obtain ⟨m,hm⟩ := (missing_spec (L ++ [next L])).1
    have nz : missing (L ++ [next L]) ≠ 0 := hm ▸ primorial_ne_zero _
    have sup : (next L).primeFactors ⊆ (missing L).primeFactors := by
      rw [← st.2.2,rad,Nat.primeFactors_prod_primeFactors,Nat.primeFactors_mul st.1.ne' ih.1.ne']
      exact Finset.subset_union_left
    simpa only [terms,List.getLastD_concat,L] using And.intro st.1 (sup.trans (Nat.primeFactors_mono dv nz))

private theorem next_spec (n : ℕ) : admissible (terms n) (next (terms n)) :=
  step_spec _ (state n).1 (state n).2

private theorem length_terms (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

private theorem first : a 1 = 1 := rfl

private theorem atNext (n : ℕ) : a (n+2) = next (terms n) := by
  unfold a
  simp only [terms]
  rw [List.getD_append _ _ _ _ (by simp [length_terms])]
  rw [List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

private theorem prefixMem {n m : ℕ} (hle : n ≤ m) : ∀ x ∈ terms n, x ∈ terms m := by
  induction m, hle using Nat.le_induction with
  | base => simp
  | succ m h ih => intro x hx; exact List.mem_append_left _ (ih x hx)

private theorem occurrence (n : ℕ) : a (n+1) ∈ terms n := by
  cases n with
  | zero => decide
  | succ k =>
    rw [atNext]
    simp [terms]

private theorem laterFresh {j t : ℕ} (h : t+1 < j) : a j ∉ terms t := by
  obtain ⟨r, rfl⟩ : ∃ r, j=r+2 := ⟨j-2,by omega⟩
  rw [atNext]
  exact fun hm => (next_spec r).2.1 (prefixMem (by omega : t ≤ r) _ hm)

private theorem distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨t,rfl⟩ : ∃ t,i=t+1 := ⟨i-1,by omega⟩
  exact fun h => laterFresh hij (h ▸ occurrence t)

private theorem positive {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  rcases eq_or_lt_of_le hi with rfl | gt
  · rw [first]; decide
  · obtain ⟨t,rfl⟩ : ∃ t,i=t+2 := ⟨i-2,by omega⟩
    exact atNext t ▸ (next_spec t).1

theorem primorialOrder : OMA.R_oeis_a370740_R1.H2 := by
  intro i j hi hij pi pj
  apply lt_of_le_of_ne _ (distinct hi hij)
  rcases eq_or_lt_of_le hi with rfl | gt
  · rw [first]; exact positive (by omega)
  obtain ⟨t,rfl⟩ : ∃ t,i=t+2 := ⟨i-2,by omega⟩
  rw [atNext] at pi ⊢
  have fresh := laterFresh (by omega : t+1 < j)
  have bound : missing (terms t) ≤ a j := Nat.sInf_le ⟨pj,fresh⟩
  have hP := (missing_spec (terms t)).1
  have nz : 0 < missing (terms t) := by
    obtain ⟨m,hm⟩ := hP; rw [hm]; exact primorial_pos _
  have mem : admissible (terms t) (missing (terms t)) := by
    refine ⟨nz,(missing_spec _).2,?_⟩
    simpa only [rad,Nat.primeFactors_mul nz.ne' (state t).1.ne',
      Finset.union_eq_left.mpr (state t).2] using rad_prim hP
  exact (Nat.sInf_le (s := {x | admissible (terms t) x}) mem).trans bound

end GreedyPrimorial

theorem OMA.solution : OMA.R_oeis_a370740_R1.H2 := GreedyPrimorial.primorialOrder
