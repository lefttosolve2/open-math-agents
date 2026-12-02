import OMAStatements.S_mo_215062
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Lattice

open Finset OMA.S_mo_215062

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := by
  classical
  intro T S N k
  let U := Fin T ⊕ Fin S
  let D := {u : Finset U // u.card = N}
  let B (i : Fin T) : Finset (Fin k → D) :=
    univ.filter (fun d => ∀ j, Sum.inl i ∉ (d j).val)
  let G := (univ : Finset (Fin T)).inf fun i => (B i)ᶜ
  have hG (d : Fin k → D) : d ∈ G ↔ ∀ i : Fin T, ∃ j, Sum.inl i ∈ (d j).val := by
    simp [G, B, Finset.mem_inf, not_forall]
  let eg : {x : Fin k → Finset U // Good T S N k x} ≃ G := {
    toFun x := ⟨fun i => ⟨x.val i, x.property.1 i⟩, (hG _).mpr x.property.2⟩
    invFun d := ⟨fun i => (d.val i).val, fun i => (d.val i).property, (hG _).mp d.property⟩
    left_inv _ := rfl
    right_inv d := by
      apply Subtype.ext
      funext i
      rfl }
  have hg : Nat.card {x : Fin k → Finset U // Good T S N k x} = G.card := by
    rw [Nat.card_congr eg, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (Nat.card {x : Fin k → Finset U // Good T S N k x} : ℤ) = _
  rw [hg, inclusion_exclusion_card_inf_compl (univ : Finset (Fin T)) B]
  have hcount (M : Finset (Fin T)) : (M.inf B).card = ((T - M.card + S).choose N)^k := by
    let A : Finset U := univ \ M.map (Function.Embedding.inl : Fin T ↪ U)
    have hcard : A.card = T-M.card+S := by
      have hm : M.card ≤ T := by
        simpa using Finset.card_le_card (Finset.subset_univ M)
      simp [A, U, Finset.card_sdiff_of_subset (Finset.subset_univ _), Fintype.card_sum]
      omega
    have hM (d : Fin k → D) :
        d ∈ M.inf B ↔ ∀ j, (d j).val ∈ A.powersetCard N := by
      simp only [Finset.mem_inf, B, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard]
      constructor
      · intro hd j
        refine ⟨?_, (d j).property⟩
        intro u hu
        apply Finset.mem_sdiff.mpr
        refine ⟨mem_univ _, ?_⟩
        rintro hm
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
        exact hd i hi j hu
      · intro hd i hi j hj
        have hm := (hd j).1 hj
        exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_map_of_mem _ hi)
    let e : ((M.inf B : Finset (Fin k → D)) : Type) ≃ (Fin k → (A.powersetCard N : Type)) := {
      toFun d j := ⟨(d.val j).val, (hM _).mp d.property j⟩
      invFun z := ⟨fun j => ⟨(z j).val, (Finset.mem_powersetCard.mp (z j).property).2⟩,
        (hM _).mpr fun j => (z j).property⟩
      left_inv d := by
        apply Subtype.ext
        funext i
        rfl
      right_inv d := by
        funext i
        rfl }
    calc
      _ = Fintype.card ((M.inf B : Finset (Fin k → D)) : Type) := (Fintype.card_coe _).symm
      _ = Fintype.card (Fin k → (A.powersetCard N : Type)) := Fintype.card_congr e
      _ = _ := by rw [Fintype.card_fun, Fintype.card_coe, Finset.card_powersetCard, Fintype.card_fin, hcard]
  simp only [hcount, Nat.cast_pow]
  rw [show
      (∑ t ∈ (univ : Finset (Fin T)).powerset, (-1 : ℤ)^t.card * (((T-t.card+S).choose N : ℕ) : ℤ)^k) =
        ∑ i ∈ range (T+1), T.choose i • ((-1 : ℤ)^i * (((T-i+S).choose N : ℕ) : ℤ)^k) by
      simpa using (sum_powerset_apply_card (x := (univ : Finset (Fin T)))
        (fun i => (-1 : ℤ)^i * (((T-i+S).choose N : ℕ) : ℤ)^k))]
  simp_rw [nsmul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring
