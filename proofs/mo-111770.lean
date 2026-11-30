import OMAStatements.S_mo_111770

open OMA.S_mo_111770
open Equiv.Perm

private theorem mem_shapes_iff {n : ℕ} {m : Multiset ℕ} :
    m ∈ shapes n ↔ m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a := by
  classical
  simp only [shapes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, p, hp, rfl⟩
    exact ⟨by rw [p.parts_sum]; omega, hp⟩
  · rintro ⟨hm, hparts⟩
    let p : Nat.Partition m.sum := ⟨m, fun ha => zero_lt_two.trans_le (hparts _ ha), rfl⟩
    exact ⟨m.sum, by omega, p, hparts, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_111770.main := by
  classical
  intro n z
  let weight (m : Multiset ℕ) : ℂ :=
    ((((-1 : ℤˣ) ^ (m.sum + m.card) : ℤˣ) : ℤ) : ℂ) *
      (z + Real.eulerMascheroniConstant) ^ (n - m.sum) *
      (m.map fun j => riemannZeta (j : ℂ)).prod
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      σ.cycleType ∈ shapes n := by
    intro σ _
    apply mem_shapes_iff.mpr
    exact ⟨by simpa using σ.sum_cycleType_le, fun _ => two_le_of_mem_cycleType⟩
  have hsum :
      (∑ σ : Equiv.Perm (Fin n), weight σ.cycleType) =
        ∑ m ∈ shapes n,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.cycleType = m).card : ℂ) *
            weight m := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps weight]
    simp only [Finset.sum_const, nsmul_eq_mul]
  simp_rw [sign_of_cycleType, card_fixedPoints, Fintype.card_fin]
  change appell n z = ∑ σ : Equiv.Perm (Fin n), weight σ.cycleType
  rw [hsum, appell]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hs, hp⟩ := mem_shapes_iff.mp hm
  have hpositive : 0 < m.prod := Multiset.prod_pos fun a ha => zero_lt_two.trans_le (hp a ha)
  have hcount := card_of_cycleType_mul_eq (Fin n) m
  rw [Fintype.card_fin, if_pos ⟨hs, hp⟩] at hcount
  have hdenom : 0 < (n - m.sum).factorial * m.prod *
      (∏ j ∈ m.toFinset, (m.count j).factorial) := by positivity
  have hcoef := congrArg (fun r : ℕ => (r : ℂ)) hcount
  simp only [Nat.cast_mul] at hcoef
  have hdivision :
      ((n.factorial : ℂ) /
        (((n - m.sum).factorial * m.prod *
          (∏ j ∈ m.toFinset, (m.count j).factorial) : ℕ) : ℂ)) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.cycleType = m).card : ℂ) := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr hdenom.ne')).mpr
    simpa only [Nat.cast_mul] using hcoef.symm
  rw [hdivision]
  dsimp [weight]
  ring
