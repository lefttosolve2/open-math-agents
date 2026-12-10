import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R2

open Finset Erdos142

private theorem size_in_interval {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) : A.card ≤ N := by
  simpa using Finset.card_le_card hA

private theorem size_le_extremum {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (free : (A : Set ℕ).IsAPOfLengthFree 4) : A.card ≤ r 4 N := by
  apply le_csSup (a := A.card) (s := {Finset.card s | (s : Finset ℕ) (_ : s ⊆ Icc 1 N)
    (_ : (s : Set ℕ).IsAPOfLengthFree 4)})
  · refine ⟨N, ?_⟩
    rintro _ ⟨s, hs, _, rfl⟩
    exact size_in_interval hs
  · exact ⟨A, hA, free, rfl⟩

private theorem ap_shift {P : Set ℕ} (hP : P.IsAPOfLength 4) (m : ℕ) :
    ((fun x => m + x) '' P).IsAPOfLength 4 := by
  obtain ⟨a, d, card, form⟩ := hP
  refine ⟨m + a, d, ?_, ?_⟩
  · rw [ENat.card_image_of_injective _ _ (by intro x y h; exact Nat.add_left_cancel h)]
    exact card
  · rw [form]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, Nat.add_assoc _ _ _⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, (Nat.add_assoc _ _ _).symm⟩

private theorem extremum_add (m n : ℕ) : r 4 (m + n) ≤ r 4 m + r 4 n := by
  classical
  apply csSup_le'
  rintro _ ⟨A, hA, free, rfl⟩
  let L := A.filter (fun x => x ≤ m)
  let U := A.filter (fun x => ¬ x ≤ m)
  let T := (Icc 1 n).filter (fun i => m + i ∈ A)
  have hL : L.card ≤ r 4 m := by
    apply size_le_extremum
    · intro x hx
      obtain ⟨ha, hxm⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hA ha)).1, hxm⟩
    · intro P hp
      exact free P (fun x hx => (mem_filter.mp (hp hx)).1)
  have hT : T.card ≤ r 4 n := by
    apply size_le_extremum (filter_subset _ _)
    intro P hp hprog
    apply free ((fun x => m + x) '' P) _ (ap_shift hprog m)
    rintro _ ⟨i, hi, rfl⟩
    exact (mem_filter.mp (hp hi)).2
  have bij : T.card = U.card := by
    apply Finset.card_bij (fun i _ => m + i)
    · intro i hi
      obtain ⟨hI, ha⟩ := mem_filter.mp hi
      have hlo := (mem_Icc.mp hI).1
      exact mem_filter.mpr ⟨ha, by omega⟩
    · intro i _ j _ h
      exact Nat.add_left_cancel h
    · intro x hx
      obtain ⟨ha, hxm⟩ := mem_filter.mp hx
      have hhi := (mem_Icc.mp (hA ha)).2
      have eqn : m + (x - m) = x := by omega
      exact ⟨x - m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, eqn.symm ▸ ha⟩, eqn⟩
  have parts : L.card + U.card = A.card := Finset.card_filter_add_card_filter_not (s := A) _
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R2.H1 := by
  have upper (N : ℕ) : r 4 N ≤ N := by
    apply csSup_le'
    rintro _ ⟨A, hA, _, rfl⟩
    exact size_in_interval hA
  refine ⟨upper, ?_⟩
  intro q N _
  induction q with
  | zero => simpa using upper 0
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (extremum_add (q * N) N).trans (Nat.add_le_add_right ih _)

