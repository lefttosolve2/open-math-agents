import OMAStatements.S_mo_427492
import Mathlib

theorem spec_427492 {d : ℕ} (w : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) :
    OMA.S_mo_427492.Attains w x (OMA.S_mo_427492.shortest w x) := by
  classical
  unfold OMA.S_mo_427492.shortest
  exact Nat.find_spec _

theorem le_427492 {d : ℕ} (w : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) (n : ℕ)
    (h : OMA.S_mo_427492.Attains w x n) : OMA.S_mo_427492.shortest w x ≤ n := by
  classical
  unfold OMA.S_mo_427492.shortest
  exact Nat.find_min' _ h

theorem cost_append_427492 {d : ℕ} (w : (Fin d → ℤ) → ℕ) (v₁ v₂ : List (Fin d → ℤ)) :
    OMA.S_mo_427492.Cost w (v₁ ++ v₂) = OMA.S_mo_427492.Cost w v₁ + OMA.S_mo_427492.Cost w v₂ := by
  simp [OMA.S_mo_427492.Cost]

theorem len_le_cost_427492 {d : ℕ} (ℓ : (Fin d → ℤ) → ℕ) (h0 : ℓ 0 = 0)
    (hs : ∀ x y, ℓ (x + y) ≤ ℓ x + ℓ y) (v : List (Fin d → ℤ)) :
    ℓ v.sum ≤ OMA.S_mo_427492.Cost ℓ v := by
  induction v with
  | nil => simp [OMA.S_mo_427492.Cost, h0]
  | cons a v ih =>
    simp only [List.sum_cons, OMA.S_mo_427492.Cost, List.map_cons] at ih ⊢
    exact le_trans (hs a v.sum) (by omega)

theorem lift_list_427492 {α : Type} (F : Set α) :
    ∀ l : List α, (∀ a ∈ l, a ∈ F) → ∃ l' : List F, l'.map Subtype.val = l ∧ l'.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨l', h1, h2⟩ := lift_list_427492 F l (fun b hb => h b (List.mem_cons_of_mem a hb))
    exact ⟨⟨a, h a (List.mem_cons_self)⟩ :: l', by simp [h1], by simp [h2]⟩

theorem finite_lists_427492 {α : Type} (F : Set α) (hF : F.Finite) (n : ℕ) :
    {l : List α | l.length ≤ n ∧ ∀ a ∈ l, a ∈ F}.Finite := by
  haveI := hF.to_subtype
  refine ((List.finite_length_le F n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hF'⟩
  obtain ⟨l', h1, h2⟩ := lift_list_427492 F l hF'
  exact ⟨l', by simp only [Set.mem_setOf_eq]; omega, h1⟩

theorem OMA.solution : type_of% @OMA.S_mo_427492.main := by
  intro d
  refine ⟨fun ℓ => ⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · rintro ⟨h0, hneg, hs⟩
    refine ⟨ℓ, hneg, ?_⟩
    funext x
    apply le_antisymm
    · obtain ⟨v, hv, hc⟩ := spec_427492 ℓ x
      rw [← hc, ← hv]
      exact len_le_cost_427492 ℓ h0 hs v
    · exact le_427492 ℓ x (ℓ x) ⟨[x], by simp, by simp [OMA.S_mo_427492.Cost]⟩
  · rintro ⟨w, hw, rfl⟩
    have hneg1 : ∀ x, OMA.S_mo_427492.shortest w (-x) ≤ OMA.S_mo_427492.shortest w x := by
      intro x
      obtain ⟨v, hv, hc⟩ := spec_427492 w x
      refine le_427492 w (-x) _ ⟨v.map (fun a => -a), ?_, ?_⟩
      · have hl : ∀ l : List (Fin d → ℤ), (l.map (fun a => -a)).sum = -l.sum := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            abel
        rw [hl, hv]
      · rw [← hc]
        simp only [OMA.S_mo_427492.Cost, List.map_map]
        congr 1
        apply List.map_congr_left
        intro a _
        exact hw a
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.le_zero.mp (le_427492 w 0 0 ⟨[], by simp, by simp [OMA.S_mo_427492.Cost]⟩)
    · intro x
      apply le_antisymm (hneg1 x)
      have := hneg1 (-x)
      rwa [neg_neg] at this
    · intro x y
      obtain ⟨v₁, hv₁, hc₁⟩ := spec_427492 w x
      obtain ⟨v₂, hv₂, hc₂⟩ := spec_427492 w y
      refine le_427492 w (x + y) _ ⟨v₁ ++ v₂, ?_, ?_⟩
      · rw [List.sum_append, hv₁, hv₂]
      · rw [cost_append_427492, hc₁, hc₂]
  · intro hP
    refine ⟨?_, ?_⟩
    · intro x hx
      by_contra hcon
      have hw0 : w x = 0 := by omega
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hx (funext h)
      have hzero : ∀ k : ℕ, OMA.S_mo_427492.shortest w (k • x) = 0 := by
        intro k
        apply Nat.le_zero.mp
        refine le_427492 w _ 0 ⟨List.replicate k x, ?_, ?_⟩
        · simp
        · simp [OMA.S_mo_427492.Cost, hw0]
      have hinj : Function.Injective (fun k : ℕ => k • x) := by
        intro k m hkm
        have := congrFun hkm i
        simp only [Pi.smul_apply, nsmul_eq_mul] at this
        have h2 := mul_right_cancel₀ hi this
        exact_mod_cast h2
      have hinf := Set.infinite_range_of_injective hinj
      apply hinf
      refine (hP 0).subset ?_
      rintro y ⟨k, rfl⟩
      exact hzero k
    · intro n
      refine ((Set.finite_le_nat n).biUnion (fun m _ => hP m)).subset ?_
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      refine ⟨OMA.S_mo_427492.shortest w x, ?_, rfl⟩
      exact le_trans (le_427492 w x (w x) ⟨[x], by simp, by simp [OMA.S_mo_427492.Cost]⟩) hx
  · rintro ⟨hpos, hfin⟩ n
    refine ((finite_lists_427492 {x | w x ≤ n} (hfin n) n).image List.sum).subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨v, hv, hc⟩ := spec_427492 w x
    rw [hx] at hc
    refine ⟨v.filter (fun a => a ≠ 0), ⟨?_, ?_⟩, ?_⟩
    · have hsub : (v.filter (fun a => a ≠ 0)).Sublist v := List.filter_sublist
      have hcost : OMA.S_mo_427492.Cost w (v.filter (fun a => a ≠ 0)) ≤ n := by
        rw [← hc]
        exact (hsub.map w).sum_le_sum (fun _ _ => Nat.zero_le _)
      have hlen : (v.filter (fun a => a ≠ 0)).length ≤
          OMA.S_mo_427492.Cost w (v.filter (fun a => a ≠ 0)) := by
        have key : ∀ l : List (Fin d → ℤ), (∀ a ∈ l, a ≠ 0) → l.length ≤ OMA.S_mo_427492.Cost w l := by
          intro l
          induction l with
          | nil => simp [OMA.S_mo_427492.Cost]
          | cons a l ih =>
            intro h
            have ha := hpos a (h a List.mem_cons_self)
            have := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
            simp only [List.length_cons, OMA.S_mo_427492.Cost, List.map_cons, List.sum_cons] at this ⊢
            omega
        apply key
        intro a ha
        simpa using (List.mem_filter.mp ha).2
      omega
    · intro a ha
      simp only [Set.mem_setOf_eq]
      rw [← hc]
      have ha' := (List.mem_filter.mp ha).1
      exact List.le_sum_of_mem (List.mem_map_of_mem ha')
    · rw [← hv]
      have hl : ∀ l : List (Fin d → ℤ), (l.filter (fun a => a ≠ 0)).sum = l.sum := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.filter_cons]
          split_ifs with h
          · simp only [List.sum_cons, ih]
          · simp only [decide_eq_true_eq, not_not] at h
            simp only [List.sum_cons, ih, h, zero_add]
      exact hl v
