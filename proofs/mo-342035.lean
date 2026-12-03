import OMAStatements.S_mo_342035
open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  classical
  intro G _ _ H _ _
  letI := Fintype.ofFinite G
  let A : Finset (Finset G) :=
    Finset.univ.filter (fun S => 2 ^ S.card ≤ Nat.card (closure (↑S : Set G)))
  have ha : A.Nonempty := ⟨∅, by simp [A]⟩
  obtain ⟨S, hS, hmax⟩ := A.exists_max_image Finset.card ha
  let K := closure (↑S : Set G)
  have hs : 2 ^ S.card ≤ Nat.card K := (Finset.mem_filter.mp hS).2
  have ht : K = ⊤ := by
    by_contra hproper
    obtain ⟨g,hg⟩ := not_forall.mp (mt (Subgroup.eq_top_iff' K).mpr hproper)
    let T := insert g S
    let L := closure (↑T : Set G)
    have hgS : g ∉ S := fun h => hg (subset_closure h)
    have hTL : K ≤ L := closure_mono (by
      intro x hx
      exact Finset.mem_insert_of_mem hx)
    have hgL : g ∈ L := subset_closure (Finset.mem_insert_self _ _)
    have hindex : 2 ≤ K.relIndex L := by
      have hz : K.relIndex L ≠ 0 := (K.subgroupOf L).index_ne_zero_of_finite
      have ho : K.relIndex L ≠ 1 := fun h => hg (relIndex_eq_one.mp h hgL)
      omega
    have hd : Nat.card K * K.relIndex L = Nat.card L := by
      rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTL).toEquiv]
      exact (K.subgroupOf L).card_mul_index
    have hT : T ∈ A := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change 2 ^ (insert g S).card ≤ Nat.card L
      rw [Finset.card_insert_of_notMem hgS, pow_succ, ← hd]
      exact Nat.mul_le_mul hs hindex
    have hcard := hmax T hT
    change (insert g S).card ≤ S.card at hcard
    rw [Finset.card_insert_of_notMem hgS] at hcard
    omega
  refine ⟨S,Nat.le_log_of_pow_le (by decide) ?_,?_⟩
  · rwa [ht, Subgroup.card_top] at hs
  intro f
  constructor
  · intro hf
    refine ⟨?_,fun x s _ => hf x s⟩
    have h := hf 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  · rintro ⟨h1,hS⟩
    let P : Subgroup G :=
      { carrier := {y | ∀ x, f (x*y) = f x*f y}
        one_mem' := by intro x; simp [h1]
        mul_mem' := by
          intro a b ha hb x
          change f (x*(a*b)) = f x*f (a*b)
          rw [← mul_assoc, hb (x*a), ha x, hb a, mul_assoc]
        inv_mem' := by
          intro a ha x
          change f (x*a⁻¹) = f x*f a⁻¹
          apply mul_right_cancel (b := f a)
          have e := ha (a⁻¹)
          rw [inv_mul_cancel,h1] at e
          rw [← ha (x*a⁻¹),mul_assoc,inv_mul_cancel,mul_one,mul_assoc,← e,mul_one] }
    have hKP : K ≤ P := (closure_le (K := P)).mpr (fun s hs x => hS x s hs)
    rw [ht] at hKP
    intro x y
    exact hKP (mem_top y) x
