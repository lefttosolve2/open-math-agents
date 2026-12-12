import OMAReductions.R_mo_233319_R1

namespace UnionClosedThreshold
open Finset OMA.S_mo_233319
abbrev Family := Finset (Finset ℕ)

private theorem upper_card {F : Family} {c k : ℕ}
    (avoid : ∀ T ⊆ F, T.card = c → ∀ S : Finset ℕ, k ≤ S.card → ¬ ∀ A ∈ T, S ⊆ A)
    {A : Finset ℕ} (large : k ≤ A.card) :
    (F.filter (fun B => A ⊆ B)).card < c := by
  by_contra! bound
  obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq bound
  exact avoid T (hT.trans (filter_subset _ _)) hc A large (fun B hB => (mem_filter.mp (hT hB)).2)

private theorem shatter_bound {F : Family} {c k : ℕ}
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : ∀ A ∈ F, k ≤ A.card)
    (avoid : ∀ T ⊆ F, T.card = c → ∀ S : Finset ℕ, k ≤ S.card → ¬ ∀ A ∈ T, S ⊆ A)
    {V : Finset ℕ} (sh : F.Shatters V) : V.card ≤ Nat.log 2 (c-1) := by
  classical
  obtain ⟨A,hA,h0⟩ := sh (empty_subset V)
  let up := F.filter (fun B => A ⊆ B)
  have image : V.powerset ⊆ up.image (fun B => V ∩ B) := by
    intro D hD
    obtain ⟨B,hB,htr⟩ := sh (mem_powerset.mp hD)
    refine mem_image.mpr ⟨A ∪ B, mem_filter.mpr ⟨closed A hA B hB, subset_union_left⟩, ?_⟩
    simp [inter_union_distrib_left,h0,htr]
  have small := upper_card avoid (large A hA)
  have hpow := (card_le_card image).trans card_image_le
  rw [card_powerset] at hpow
  change up.card < c at small
  have pos := Nat.two_pow_pos V.card
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : c-1 ≠ 0)).2 (by omega)

theorem local_trace_bound {F : Family} {c k : ℕ}
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : ∀ A ∈ F, k ≤ A.card)
    (avoid : ∀ T ⊆ F, T.card = c → ∀ S : Finset ℕ, k ≤ S.card → ¬ ∀ A ∈ T, S ⊆ A)
    (C : Finset ℕ) :
    (F.image (fun B => C ∩ B)).card ≤ ∑ i ∈ range (Nat.log 2 (c-1)+1), C.card.choose i := by
  classical
  let tr := F.image (fun B => C ∩ B)
  let d := Nat.log 2 (c-1)
  have inc : tr.shatterer ⊆ (range (d+1)).biUnion (fun i => C.powersetCard i) := by
    intro V hV
    have sh := mem_shatterer.mp hV
    obtain ⟨B,hB,sub⟩ := sh.exists_superset
    obtain ⟨U,_,rfl⟩ := mem_image.mp hB
    have vc : V ⊆ C := sub.trans inter_subset_left
    have lift : F.Shatters V := by
      intro t ht
      obtain ⟨D,hD,eq⟩ := sh ht
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
      exact ⟨A,hA,by rwa [← inter_assoc, inter_eq_left.mpr vc] at eq⟩
    have dim := shatter_bound closed large avoid lift
    exact mem_biUnion.mpr ⟨V.card, mem_range.mpr (by dsimp [d]; omega),mem_powersetCard.mpr ⟨vc,rfl⟩⟩
  exact (tr.card_le_card_shatterer.trans (card_le_card inc)).trans
    (card_biUnion_le.trans_eq (by simp [d]))

/-- A counterexample family is encoded by its trace on a small core and
one upper-set choice per anchor. -/
theorem avoiding_bound {F : Family} {c k : ℕ}
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : ∀ A ∈ F, k ≤ A.card)
    (avoid : ∀ T ⊆ F, T.card = c → ∀ S : Finset ℕ, k ≤ S.card → ¬ ∀ A ∈ T, S ⊆ A)
    (many : c ≤ F.card) (hc : 0 < c) :
    F.card ≤ (∑ i ∈ range (Nat.log 2 (c-1)+1), k.choose i) * (c-1)^c := by
  classical
  obtain ⟨T,hT,hcount⟩ := exists_subset_card_eq many
  let C := (F.biUnion id).filter (fun x => ∀ A ∈ T, x ∈ A)
  have core_small : C.card < k := by
    by_contra! big
    exact avoid T hT hcount C big (fun A hA x hx => (mem_filter.mp hx).2 A hA)
  let tr := F.image (fun B => C ∩ B)
  let up (A : ↥T) := F.filter (fun B => A.val ⊆ B)
  let encode (B : ↥F) : ↥tr × ((A : ↥T) → ↥(up A)) :=
    (⟨_,mem_image_of_mem _ B.property⟩,
      fun A => ⟨A.val ∪ B.val,mem_filter.mpr ⟨closed _ (hT A.property) _ B.property, subset_union_left⟩⟩)
  have inj : Function.Injective encode := by
    intro B D eq
    have tr_eq : C ∩ B.val = C ∩ D.val :=
      congrArg (fun z => (z.1 : Finset ℕ)) eq
    have unions (A : ↥T) : A.val ∪ B.val = A.val ∪ D.val :=
      congrArg (fun z => (z.2 A : Finset ℕ)) eq
    apply Subtype.ext
    ext x
    by_cases all : ∀ A ∈ T, x ∈ A
    · have Tne : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨A,hA⟩ := Tne
      have xc : x ∈ C := mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,hT hA,all A hA⟩,all⟩
      simpa [xc] using (Finset.ext_iff.mp tr_eq x)
    · push Not at all
      obtain ⟨A,hA,hx⟩ := all
      simpa [hx] using (Finset.ext_iff.mp (unions ⟨A,hA⟩) x)
  have enc := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi] at enc
  have upper (A : ↥T) : (up A).card ≤ c-1 := by
    have h := upper_card avoid (large A (hT A.property))
    change (up A).card < c at h
    omega
  have prod_bound : (∏ A : ↥T, (up A).card) ≤ (c-1)^c := by
    calc
      _ ≤ ∏ _A : ↥T, (c-1) := Finset.prod_le_prod' (fun a _ => upper a)
      _ = _ := by simp [hcount]
  have trace_bound := local_trace_bound closed large avoid C
  exact enc.trans (Nat.mul_le_mul (trace_bound.trans (sum_le_sum (fun i _ => Nat.choose_le_choose i core_small.le))) prod_bound)

theorem threshold_exists (c k : ℕ) (hc : 0 < c) :
    ∃ s, IsLeast {s | Works c k s} s ∧
      s ≤ c + 1 + (∑ i ∈ range (Nat.log 2 (c-1)+1), k.choose i) * (c-1)^c := by
  classical
  let bound := (∑ i ∈ range (Nat.log 2 (c-1)+1), k.choose i) * (c-1)^c
  have good : Works c k (c+1+bound) := by
    intro F hclosed hsize
    let G := F.filter (fun A => k ≤ A.card)
    change c+1+bound ≤ G.card at hsize
    by_contra! fail
    have cls : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G := by
      intro A ha B hb
      exact mem_filter.mpr ⟨hclosed A (mem_filter.mp ha).1 B (mem_filter.mp hb).1,
        (mem_filter.mp ha).2.trans (card_le_card subset_union_left)⟩
    have av : ∀ T ⊆ G, T.card = c → ∀ S : Finset ℕ, k ≤ S.card → ¬ ∀ A ∈ T, S ⊆ A := by
      intro T ht he S hs hall
      obtain ⟨A,hA,hno⟩ := fail T (ht.trans (filter_subset _ _)) he S hs
      exact hno (hall A hA)
    have h := avoiding_bound cls (fun _ ha => (mem_filter.mp ha).2) av (by omega) hc
    change G.card ≤ bound at h
    omega
  let exists_good : ∃ s, Works c k s := ⟨_,good⟩
  exact ⟨Nat.find exists_good, ⟨Nat.find_spec exists_good, fun _ h => Nat.find_min' exists_good h⟩,
    Nat.find_min' exists_good good⟩

end UnionClosedThreshold

theorem OMA.solution : OMA.R_mo_233319_R1.H1 := UnionClosedThreshold.threshold_exists
