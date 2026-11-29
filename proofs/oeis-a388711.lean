import OMAStatements.S_oeis_a388711

/-!
# Proof of A388711: Choosable initial intervals vs. superdiagonal reversed partitions

For any monotone sequence y : Fin k → ℕ, we prove Choosable y ↔ Superdiagonal y.
- (←) Given y i ≥ i + 1, choose c i = i + 1; this is injective with 1 ≤ c i ≤ y i.
- (→) Given injective c with 1 ≤ c j ≤ y j, for any i : Fin k the i + 1 indices j ≤ i
  map injectively into {1, ..., y i}, forcing i + 1 ≤ y i.
Consequently T n k = S n k for all n, k : ℕ.
-/

namespace OMA.A388711Proof

open OMA.S_oeis_a388711

lemma choosable_iff_superdiagonal {k : ℕ} {y : Fin k → ℕ} (hy : Monotone y) :
    Choosable y ↔ Superdiagonal y := by
  constructor
  · rintro ⟨c, hc_inj, hc⟩ i
    let A : Finset (Fin k) := Finset.univ.filter fun j => j.val ≤ i.val
    have hA_card : A.card = i.val + 1 := by
      have hbij : A.card = (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          have hm' : m ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          refine ⟨⟨m, lt_of_le_of_lt hm' i.isLt⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩
      rw [hbij, Finset.card_range]
    have hsub : A.image c ⊆ Finset.Icc 1 (y i) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjle : j ≤ i := hj
      exact Finset.mem_Icc.mpr ⟨(hc j).1, le_trans (hc j).2 (hy hjle)⟩
    have hcard_le : (A.image c).card ≤ (Finset.Icc 1 (y i)).card :=
      Finset.card_le_card hsub
    rw [Finset.card_image_of_injective A hc_inj, hA_card, Nat.card_Icc] at hcard_le
    omega
  · intro h
    refine ⟨fun i => i.val + 1, ?_, fun i => ⟨Nat.succ_pos _, h i⟩⟩
    intro i j hij
    exact Fin.ext (Nat.succ.inj hij)

lemma main_proof : ∀ n k : ℕ, T n k = S n k := by
  intro n k
  unfold T S
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun y =>
    ⟨fun ⟨hp, hc⟩ => ⟨hp, (choosable_iff_superdiagonal hp.1).mp hc⟩,
     fun ⟨hp, hs⟩ => ⟨hp, (choosable_iff_superdiagonal hp.1).mpr hs⟩⟩

end OMA.A388711Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a388711.main :=
  OMA.A388711Proof.main_proof
