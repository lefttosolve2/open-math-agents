import OMAStatements.S_mo_259265

-- Problem: Sheaf Cohomology as Glueing of Local Data
-- Upstream: formal-conjectures statements/mo-259265.lean:0 (declaration OMA.S_mo_259265.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_259265.main := by
  intro X _ F Q p hp ι U hcover q s hlift K B d
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change p (U i ⊓ U j) (F.res inf_le_right (s j) - F.res inf_le_left (s i)) = 0
    rw [map_sub, ← hp, ← hp, hlift j, hlift i, Q.comp_res, Q.comp_res, sub_self]
  · intro i j k
    abel
  · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      let s' : ∀ i, F.A (U i) := fun i => s i - (a i).val
      have hcompat : ∀ i j,
          F.res (inf_le_left : U i ⊓ U j ≤ U i) (s' i) =
          F.res (inf_le_right : U i ⊓ U j ≤ U j) (s' j) := by
        intro i j
        have hij := congrFun (congrFun ha i) j
        change F.res inf_le_right (a j).val - F.res inf_le_left (a i).val =
          F.res inf_le_right (s j) - F.res inf_le_left (s i) at hij
        dsimp only [s']
        rw [map_sub, map_sub]
        have hsub :
            F.res (inf_le_right : U i ⊓ U j ≤ U j) (s j) -
            F.res (inf_le_right : U i ⊓ U j ≤ U j) (a j).val -
            (F.res (inf_le_left : U i ⊓ U j ≤ U i) (s i) -
            F.res (inf_le_left : U i ⊓ U j ≤ U i) (a i).val) = 0 := by
          calc
            F.res (inf_le_right : U i ⊓ U j ≤ U j) (s j) -
                F.res (inf_le_right : U i ⊓ U j ≤ U j) (a j).val -
                (F.res (inf_le_left : U i ⊓ U j ≤ U i) (s i) -
                F.res (inf_le_left : U i ⊓ U j ≤ U i) (a i).val)
                = (F.res inf_le_right (s j) - F.res inf_le_left (s i)) -
                  (F.res inf_le_right (a j).val - F.res inf_le_left (a i).val) := by abel
            _ = 0 := by rw [hij, sub_self]
        exact (sub_eq_zero.mp hsub).symm
      obtain ⟨t, ht, _⟩ := F.glue ⊤ U (fun _ => le_top) hcover s' hcompat
      refine ⟨t, ?_⟩
      have hq_compat : ∀ i j,
          Q.res (inf_le_left : U i ⊓ U j ≤ U i) (Q.res le_top q) =
          Q.res (inf_le_right : U i ⊓ U j ≤ U j) (Q.res le_top q) := by
        intro i j
        rw [Q.comp_res, Q.comp_res]
      obtain ⟨_, _, huniq⟩ := Q.glue ⊤ U (fun _ => le_top) hcover (fun i => Q.res le_top q) hq_compat
      have hpt : ∀ i : ι, Q.res (le_top : U i ≤ ⊤) (p ⊤ t) = Q.res (le_top : U i ≤ ⊤) q := by
        intro i
        rw [hp, ht i]
        dsimp only [s']
        have hai : p (U i) (a i).val = 0 := (a i).property
        rw [map_sub, hlift i, hai, sub_zero]
      exact (huniq (p ⊤ t) hpt).trans (huniq q (fun _ => rfl)).symm
    · rintro ⟨t, ht⟩
      refine ⟨fun i => ⟨s i - F.res le_top t, ?_⟩, ?_⟩
      · change p (U i) (s i - F.res le_top t) = 0
        rw [map_sub, hlift i, ← hp, ht, sub_self]
      · ext i j
        change F.res inf_le_right (s j - F.res le_top t) -
            F.res inf_le_left (s i - F.res le_top t) =
          F.res inf_le_right (s j) - F.res inf_le_left (s i)
        rw [map_sub, map_sub, F.comp_res, F.comp_res]
        abel
