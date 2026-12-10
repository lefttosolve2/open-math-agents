import OMAStatements.S_mo_431330
import Mathlib

/-!
Upper bound: a basis set is the range of `i ↦ e (of i)` for an automorphism `e`, so it is determined
by a map from `Fin (n+1)` to the elements of norm at most `r+1`; such an element is determined by the
length of its reduced word and its first `r+1` letters, which gives the count.
Lower bound: for every word `v` of length `r` in the generators `1..n`, the automorphism sending
`x0` to `x0 * v` and fixing the other generators gives a basis of norm at most `r+1`; the reduced
word of `x0 * v` is `x0` followed by `v`, so distinct words give distinct basis sets.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431330.main := by
  intro n r
  let T := {g : FreeGroup (Fin (n + 1)) // FreeGroup.norm g ≤ r + 1}
  let enc : T → Fin (r + 2) × (Fin (r + 1) → Fin (n + 1) × Bool) := fun g =>
    (⟨g.1.toWord.length, Nat.lt_succ_of_le g.2⟩, fun k => g.1.toWord.getD k (0, true))
  have henc : Function.Injective enc := by
    intro g h hgh
    simp only [enc, Prod.mk.injEq, Fin.mk.injEq] at hgh
    obtain ⟨hl, hf⟩ := hgh
    apply Subtype.ext
    apply FreeGroup.toWord_injective
    apply List.ext_getElem hl
    intro k h1 h2
    have hk : k < r + 1 := lt_of_lt_of_le h1 g.2
    have := congrFun hf ⟨k, hk⟩
    exact (List.getD_eq_getElem _ (0, true) h1).symm.trans
      (this.trans (List.getD_eq_getElem _ (0, true) h2))
  have hTfin : Finite T := Finite.of_injective enc henc
  have hTcard : Nat.card T ≤ (r + 2) * ((n + 1) * 2) ^ (r + 1) := by
    have hc : Nat.card (Fin (r + 2) × (Fin (r + 1) → Fin (n + 1) × Bool)) =
        (r + 2) * ((n + 1) * 2) ^ (r + 1) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_prod]
      simp
    rw [← hc]
    exact Nat.card_le_card_of_injective enc henc
  let F : OMA.S_mo_431330.BasisSets n (r + 1) → (Fin (n + 1) → T) := fun S i =>
    ⟨(Classical.choose S.2.1) (FreeGroup.of i),
      S.2.2 _ (by
        have hS := Classical.choose_spec S.2.1
        rw [Set.ext_iff] at hS
        exact (hS _).2 ⟨i, rfl⟩)⟩
  have key : ∀ S : OMA.S_mo_431330.BasisSets n (r + 1),
      S.1 = Set.range (fun i => (F S i).1) := fun S => Classical.choose_spec S.2.1
  have hF : Function.Injective F := by
    intro S S' h
    apply Subtype.ext
    rw [key S, key S', h]
  have hBfin : Finite (OMA.S_mo_431330.BasisSets n (r + 1)) := Finite.of_injective F hF
  have hup : Nat.card (OMA.S_mo_431330.BasisSets n (r + 1)) ≤
      ((r + 2) * ((n + 1) * 2) ^ (r + 1)) ^ (n + 1) :=
    calc Nat.card (OMA.S_mo_431330.BasisSets n (r + 1)) ≤ Nat.card (Fin (n + 1) → T) :=
          Nat.card_le_card_of_injective F hF
      _ = Nat.card T ^ (n + 1) := by rw [Nat.card_fun, Nat.card_fin]
      _ ≤ _ := Nat.pow_le_pow_left hTcard _
  -- lower bound
  have hred : ∀ L : List (Fin (n + 1) × Bool), (∀ p ∈ L, p.2 = true) → FreeGroup.IsReduced L := by
    intro L hL
    induction L with
    | nil => exact FreeGroup.IsReduced.nil
    | cons a t ih =>
      cases t with
      | nil => exact FreeGroup.IsReduced.singleton
      | cons b t' =>
        rw [FreeGroup.isReduced_cons_cons]
        refine ⟨fun _ => ?_, ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))⟩
        rw [hL a (by simp), hL b (by simp)]
  have hprod : ∀ L : List (Fin n), (L.map (fun i => FreeGroup.of (α := Fin (n + 1)) i.succ)).prod =
      FreeGroup.mk (L.map (fun i => (i.succ, true))) := by
    intro L
    induction L with
    | nil => exact FreeGroup.one_eq_mk
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ih]
      exact FreeGroup.mul_mk
  have hfix : ∀ (L : List (Fin n)) (h : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1))),
      (∀ i : Fin n, h (FreeGroup.of i.succ) = FreeGroup.of i.succ) →
      h ((L.map (fun i => FreeGroup.of (α := Fin (n + 1)) i.succ)).prod) =
        (L.map (fun i => FreeGroup.of (α := Fin (n + 1)) i.succ)).prod := by
    intro L h hh
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left (fun i _ => hh i)
  have htw : ∀ v : Fin r → Fin n,
      (FreeGroup.of (0 : Fin (n + 1)) *
        ((List.ofFn v).map (fun j => FreeGroup.of (α := Fin (n + 1)) j.succ)).prod).toWord =
        ((0 : Fin (n + 1)), true) :: (List.ofFn v).map (fun j => (j.succ, true)) := by
    intro v
    rw [hprod]
    have e : FreeGroup.of (0 : Fin (n + 1)) *
        FreeGroup.mk ((List.ofFn v).map (fun j : Fin n => (j.succ, true))) =
        FreeGroup.mk (((0 : Fin (n + 1)), true) :: (List.ofFn v).map (fun j => (j.succ, true))) :=
      FreeGroup.mul_mk
    rw [e, FreeGroup.toWord_mk]
    exact (hred _ (by simp)).reduce_eq
  have hG : ∀ v : Fin r → Fin n, ∃ S : OMA.S_mo_431330.BasisSets n (r + 1),
      S.1 = Set.range (fun i : Fin (n + 1) => if i = 0 then
        FreeGroup.of 0 * ((List.ofFn v).map (fun j => FreeGroup.of (α := Fin (n + 1)) j.succ)).prod
        else FreeGroup.of i) := by
    intro v
    obtain ⟨W, hW⟩ : ∃ W : FreeGroup (Fin (n + 1)),
        W = ((List.ofFn v).map (fun j => FreeGroup.of (α := Fin (n + 1)) j.succ)).prod := ⟨_, rfl⟩
    rw [← hW]
    obtain ⟨φ, hφ⟩ : ∃ φ : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)),
        ∀ i, φ (FreeGroup.of i) = if i = 0 then FreeGroup.of 0 * W else FreeGroup.of i :=
      ⟨FreeGroup.lift (fun i => if i = 0 then FreeGroup.of 0 * W else FreeGroup.of i),
        fun _ => FreeGroup.lift_apply_of⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)),
        ∀ i, ψ (FreeGroup.of i) = if i = 0 then FreeGroup.of 0 * W⁻¹ else FreeGroup.of i :=
      ⟨FreeGroup.lift (fun i => if i = 0 then FreeGroup.of 0 * W⁻¹ else FreeGroup.of i),
        fun _ => FreeGroup.lift_apply_of⟩
    have hφW : φ W = W := by
      rw [hW]
      exact hfix _ φ (fun i => by rw [hφ, if_neg (Fin.succ_ne_zero i)])
    have hψW : ψ W = W := by
      rw [hW]
      exact hfix _ ψ (fun i => by rw [hψ, if_neg (Fin.succ_ne_zero i)])
    have h1 : ψ.comp φ = MonoidHom.id _ := FreeGroup.ext_hom _ _ (fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hφ]
      by_cases ha : a = 0
      · rw [if_pos ha, map_mul, hψ, if_pos rfl, hψW, ha]
        exact inv_mul_cancel_right _ _
      · rw [if_neg ha, hψ, if_neg ha])
    have h2 : φ.comp ψ = MonoidHom.id _ := FreeGroup.ext_hom _ _ (fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hψ]
      by_cases ha : a = 0
      · rw [if_pos ha, map_mul, map_inv, hφ, if_pos rfl, hφW, ha]
        exact mul_inv_cancel_right _ _
      · rw [if_neg ha, hφ, if_neg ha])
    let e := MonoidHom.toMulEquiv φ ψ h1 h2
    have hWn : FreeGroup.norm W ≤ r := by
      rw [hW, hprod]
      exact FreeGroup.norm_mk_le.trans (le_of_eq (by simp))
    refine ⟨⟨Set.range (fun i => e (FreeGroup.of i)), ⟨e, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      show FreeGroup.norm (φ (FreeGroup.of i)) ≤ r + 1
      rw [hφ]
      split_ifs
      · calc FreeGroup.norm (FreeGroup.of 0 * W)
            ≤ FreeGroup.norm (FreeGroup.of (0 : Fin (n + 1))) + FreeGroup.norm W :=
              FreeGroup.norm_mul_le _ _
          _ ≤ r + 1 := by rw [FreeGroup.norm_of]; omega
      · rw [FreeGroup.norm_of]
        omega
    · show Set.range (fun i => φ (FreeGroup.of i)) = _
      congr 1
      funext i
      exact hφ i
  choose G hGs using hG
  have hinj : Function.Injective (fun j : Fin n => (j.succ, true)) := fun a b h =>
    Fin.succ_injective _ (congrArg Prod.fst h)
  have hGinj : Function.Injective G := by
    intro v v' hvv
    have h1 := hGs v
    have h2 := hGs v'
    rw [hvv] at h1
    have hmem : FreeGroup.of 0 * ((List.ofFn v).map
        (fun j => FreeGroup.of (α := Fin (n + 1)) j.succ)).prod ∈
        Set.range (fun i : Fin (n + 1) => if i = 0 then FreeGroup.of 0 * ((List.ofFn v').map
          (fun j => FreeGroup.of (α := Fin (n + 1)) j.succ)).prod else FreeGroup.of i) := by
      rw [← h2, h1]
      exact ⟨0, if_pos rfl⟩
    obtain ⟨i, hi⟩ := hmem
    dsimp only at hi
    by_cases hi0 : i = 0
    · rw [if_pos hi0] at hi
      have := congrArg FreeGroup.toWord hi
      rw [htw, htw, List.cons.injEq] at this
      exact (List.ofFn_injective (List.map_injective_iff.mpr hinj this.2)).symm
    · rw [if_neg hi0] at hi
      have := congrArg FreeGroup.toWord hi
      rw [htw, FreeGroup.toWord_of, List.cons.injEq] at this
      exact absurd (congrArg Prod.fst this.1) hi0
  have hlow : n ^ r ≤ Nat.card (OMA.S_mo_431330.BasisSets n (r + 1)) :=
    calc n ^ r = Nat.card (Fin r → Fin n) := by simp
      _ ≤ _ := Nat.card_le_card_of_injective G hGinj
  exact ⟨hlow, hup⟩
