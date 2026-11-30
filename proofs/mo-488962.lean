import OMAStatements.S_mo_488962

namespace OMA.P_mo_488962

open OMA.S_mo_488962 Finset

private abbrev Cube := Fin 3 → Bool

private def toInterior (v : Cube) : Voxel :=
  fun i => if v i then 2 else 1

private def toFace (v : Cube) (d : Fin 3) : Voxel :=
  Function.update (toInterior v) d (if v d then 3 else 0)

private def flipCube (v : Cube) (d : Fin 3) : Cube :=
  Function.update v d (!(v d))

private def isCore (x : Voxel) : Bool :=
  decide (((if x 0 = 0 ∨ x 0 = 3 then 1 else 0) +
           (if x 1 = 0 ∨ x 1 = 3 then 1 else 0) +
           (if x 2 = 0 ∨ x 2 = 3 then 1 else 0)) ≤ 1)

private def coreToVoxel : Cube ⊕ (Cube × Fin 3) → {x : Voxel // isCore x = true}
  | Sum.inl v => ⟨toInterior v, by
      have : ∀ w : Cube, isCore (toInterior w) = true := by decide
      exact this v⟩
  | Sum.inr (v, d) => ⟨toFace v d, by
      have : ∀ (w : Cube) (i : Fin 3), isCore (toFace w i) = true := by decide
      exact this v d⟩

private def voxelToCore (x : {x : Voxel // isCore x = true}) : Cube ⊕ (Cube × Fin 3) :=
  let v : Cube := fun i => decide (x.1 i = 2 ∨ x.1 i = 3)
  if x.1 0 = 0 ∨ x.1 0 = 3 then Sum.inr (v, 0)
  else if x.1 1 = 0 ∨ x.1 1 = 3 then Sum.inr (v, 1)
  else if x.1 2 = 0 ∨ x.1 2 = 3 then Sum.inr (v, 2)
  else Sum.inl v

private lemma core_left_inv_inl (v : Cube) : voxelToCore (coreToVoxel (Sum.inl v)) = Sum.inl v := by
  dsimp only [voxelToCore, coreToVoxel]
  have h0 : ¬ (toInterior v 0 = 0 ∨ toInterior v 0 = 3) := by
    dsimp [toInterior]; cases v 0 <;> decide
  have h1 : ¬ (toInterior v 1 = 0 ∨ toInterior v 1 = 3) := by
    dsimp [toInterior]; cases v 1 <;> decide
  have h2 : ¬ (toInterior v 2 = 0 ∨ toInterior v 2 = 3) := by
    dsimp [toInterior]; cases v 2 <;> decide
  rw [if_neg h0, if_neg h1, if_neg h2]
  congr 1; funext i; simp [toInterior]; cases v i <;> decide

private lemma core_left_inv_inr (v : Cube) (d : Fin 3) :
    voxelToCore (coreToVoxel (Sum.inr (v, d))) = Sum.inr (v, d) := by
  have hnot : ∀ b : Bool, ¬ ((if b then (2 : Fin 4) else 1) = 0 ∨ (if b then (2 : Fin 4) else 1) = 3) := by
    decide
  have hyes : ∀ b : Bool, (if b then (3 : Fin 4) else 0) = 0 ∨ (if b then (3 : Fin 4) else 0) = 3 := by
    decide
  match d with
  | 0 =>
    dsimp only [voxelToCore, coreToVoxel, toFace]
    have h0 : Function.update (toInterior v) 0 (if v 0 then 3 else 0) 0 =
        if v 0 then 3 else 0 := Function.update_self _ _ _
    rw [if_pos (by rw [h0]; exact hyes (v 0))]
    congr 1; apply Prod.ext
    · funext i
      match i with
      | 0 => simp [Function.update, toInterior]; cases v 0 <;> decide
      | 1 => simp [Function.update, toInterior]; cases v 1 <;> decide
      | 2 => simp [Function.update, toInterior]; cases v 2 <;> decide
    · rfl
  | 1 =>
    dsimp only [voxelToCore, coreToVoxel, toFace]
    have h0 : Function.update (toInterior v) 1 (if v 1 then 3 else 0) 0 =
        if v 0 then 2 else 1 := Function.update_of_ne (by decide) _ _
    have h1 : Function.update (toInterior v) 1 (if v 1 then 3 else 0) 1 =
        if v 1 then 3 else 0 := Function.update_self _ _ _
    rw [if_neg (by rw [h0]; exact hnot (v 0)), if_pos (by rw [h1]; exact hyes (v 1))]
    congr 1; apply Prod.ext
    · funext i
      match i with
      | 0 => simp [Function.update, toInterior]; cases v 0 <;> decide
      | 1 => simp [Function.update, toInterior]; cases v 1 <;> decide
      | 2 => simp [Function.update, toInterior]; cases v 2 <;> decide
    · rfl
  | 2 =>
    dsimp only [voxelToCore, coreToVoxel, toFace]
    have h0 : Function.update (toInterior v) 2 (if v 2 then 3 else 0) 0 =
        if v 0 then 2 else 1 := Function.update_of_ne (by decide) _ _
    have h1 : Function.update (toInterior v) 2 (if v 2 then 3 else 0) 1 =
        if v 1 then 2 else 1 := Function.update_of_ne (by decide) _ _
    have h2 : Function.update (toInterior v) 2 (if v 2 then 3 else 0) 2 =
        if v 2 then 3 else 0 := Function.update_self _ _ _
    rw [if_neg (by rw [h0]; exact hnot (v 0)), if_neg (by rw [h1]; exact hnot (v 1)),
        if_pos (by rw [h2]; exact hyes (v 2))]
    congr 1; apply Prod.ext
    · funext i
      match i with
      | 0 => simp [Function.update, toInterior]; cases v 0 <;> decide
      | 1 => simp [Function.update, toInterior]; cases v 1 <;> decide
      | 2 => simp [Function.update, toInterior]; cases v 2 <;> decide
    · rfl

private lemma core_right_inv_val : ∀ (x : Voxel) (hx : isCore x = true),
    (coreToVoxel (voxelToCore ⟨x, hx⟩)).1 = x := by
  decide

private def coreEquiv : Cube ⊕ (Cube × Fin 3) ≃ {x : Voxel // isCore x = true} where
  toFun := coreToVoxel
  invFun := voxelToCore
  left_inv x := by
    rcases x with v | ⟨v, d⟩
    · exact core_left_inv_inl v
    · exact core_left_inv_inr v d
  right_inv x := Subtype.ext (core_right_inv_val x.1 x.2)

private def fillingEquiv :
    Filling ≃ ({x : Voxel // isCore x = false} → Bool) × (Cube → Bool × (Fin 3 → Bool)) where
  toFun f := (fun x => f x.1, fun v => (f (toInterior v), fun d => f (toFace v d)))
  invFun p x :=
    if h : isCore x = true then
      match coreEquiv.symm ⟨x, h⟩ with
      | Sum.inl v => (p.2 v).1
      | Sum.inr (v, d) => (p.2 v).2 d
    else
      p.1 ⟨x, Bool.eq_false_iff.mpr h⟩
  left_inv f := by
    funext x
    by_cases h : isCore x = true
    · simp only [h, ↓reduceDIte]
      have hre : coreEquiv (coreEquiv.symm ⟨x, h⟩) = ⟨x, h⟩ := coreEquiv.apply_symm_apply ⟨x, h⟩
      cases hc : coreEquiv.symm ⟨x, h⟩ with
      | inl v =>
        rw [hc] at hre
        exact congrArg f (congrArg Subtype.val hre)
      | inr vd =>
        rcases vd with ⟨v, d⟩
        rw [hc] at hre
        exact congrArg f (congrArg Subtype.val hre)
    · dsimp only; rw [dif_neg h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨x, hx⟩
      have hne : ¬ (isCore x = true) := by simp [hx]
      simp [hne]
    · funext v
      apply Prod.ext
      · have hi : isCore (toInterior v) = true := (coreToVoxel (Sum.inl v)).2
        have hsym : coreEquiv.symm ⟨toInterior v, hi⟩ = Sum.inl v :=
          coreEquiv.symm_apply_apply (Sum.inl v)
        simp [hi, hsym]
      · funext d
        have hf : isCore (toFace v d) = true := (coreToVoxel (Sum.inr (v, d))).2
        have hsym : coreEquiv.symm ⟨toFace v d, hf⟩ = Sum.inr (v, d) :=
          coreEquiv.symm_apply_apply (Sum.inr (v, d))
        simp [hf, hsym]

private lemma surface_le (f : Filling) (x : Voxel) (h : surface f x = true) : f x = true := by
  classical
  unfold surface at h
  rw [decide_eq_true_eq] at h
  exact h.1

private lemma surface_idemp (f : Filling) : surface (surface f) = surface f := by
  classical
  funext x
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact surface_le (surface f) x
  · intro hx
    have hx' := hx
    unfold surface at hx' ⊢
    rw [decide_eq_true_eq] at hx' ⊢
    refine ⟨hx, ?_⟩
    obtain ⟨_, i, high, hcl⟩ := hx'
    refine ⟨i, high, fun a ha => ?_⟩
    by_contra hne
    have ht : surface f (Function.update x i a) = true := Bool.eq_true_of_not_eq_false hne
    have hft := surface_le f _ ht
    rw [hcl a ha] at hft
    exact Bool.noConfusion hft

private lemma range_surface_eq : Set.range surface = {g : Filling | surface g = g} := by
  ext g
  constructor
  · rintro ⟨f, rfl⟩; exact surface_idemp f
  · intro hg; exact ⟨g, hg⟩

private def blocked (c : Cube → Bool × (Fin 3 → Bool)) (v : Cube) : Prop :=
  (c v).1 = true ∧
  ∀ i : Fin 3, (c v).2 i = true ∧ ((c (flipCube v i)).1 = false → (c (flipCube v i)).2 i = true)

private instance (c : Cube → Bool × (Fin 3 → Bool)) (v : Cube) : Decidable (blocked c v) := by
  unfold blocked; infer_instance

private lemma clear_boundary (g : Filling) (x : Voxel) (i : Fin 3) (hb : x i = 0 ∨ x i = 3) :
    ∃ high : Bool, Clear g x i high := by
  rcases hb with h0 | h3
  · refine ⟨false, fun a ha => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, h0] at ha
    omega
  · refine ⟨true, fun a ha => ?_⟩
    simp only [↓reduceIte, h3] at ha
    have := a.2; omega

private lemma clear_interior_near (g : Filling) (v : Cube) (i : Fin 3) :
    Clear g (toInterior v) i (v i) ↔ g (toFace v i) = false := by
  unfold Clear
  cases hvi : v i
  · simp only [Bool.false_eq_true, ↓reduceIte, toInterior, hvi, toFace]
    constructor
    · intro h; exact h 0 (by decide)
    · intro h a ha
      have ha0 : a = 0 := by fin_cases a <;> simp_all
      subst ha0; exact h
  · simp only [↓reduceIte, toInterior, hvi, toFace]
    constructor
    · intro h; exact h 3 (by decide)
    · intro h a ha
      have ha3 : a = 3 := by fin_cases a <;> simp_all
      subst ha3; exact h

private lemma update_toInterior_flip (v : Cube) (i : Fin 3) :
    Function.update (toInterior v) i (if v i then 1 else 2) = toInterior (flipCube v i) := by
  funext j
  by_cases hj : j = i
  · subst hj; cases h : v j <;> simp [toInterior, flipCube, h]
  · simp [toInterior, flipCube, hj]

private lemma update_toInterior_farFace (v : Cube) (i : Fin 3) :
    Function.update (toInterior v) i (if v i then 0 else 3) = toFace (flipCube v i) i := by
  funext j
  by_cases hj : j = i
  · subst hj; cases h : v j <;> simp [toFace, toInterior, flipCube, h]
  · simp [toFace, toInterior, flipCube, hj]

private lemma clear_interior_far (g : Filling) (v : Cube) (i : Fin 3) :
    Clear g (toInterior v) i (!(v i)) ↔
      g (toInterior (flipCube v i)) = false ∧ g (toFace (flipCube v i) i) = false := by
  unfold Clear
  have h1 := update_toInterior_flip v i
  have h2 := update_toInterior_farFace v i
  cases hvi : v i
  · simp only [hvi, Bool.not_false, ↓reduceIte, toInterior] at h1 h2 ⊢
    constructor
    · intro h; exact ⟨h1 ▸ h 2 (by decide), h2 ▸ h 3 (by decide)⟩
    · rintro ⟨ha2, ha3⟩ a ha
      fin_cases a
      · exact absurd ha (by decide)
      · exact absurd ha (by decide)
      · exact h1.symm ▸ ha2
      · exact h2.symm ▸ ha3
  · simp only [hvi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toInterior] at h1 h2 ⊢
    constructor
    · intro h; exact ⟨h1 ▸ h 1 (by decide), h2 ▸ h 0 (by decide)⟩
    · rintro ⟨ha1, ha0⟩ a ha
      fin_cases a
      · exact h2.symm ▸ ha0
      · exact h1.symm ▸ ha1
      · exact absurd ha (by decide)
      · exact absurd ha (by decide)

private lemma surface_eq_self_iff (g : Filling) :
    surface g = g ↔ ∀ v : Cube, ¬ blocked (fillingEquiv g).2 v := by
  classical
  constructor
  · intro hg v ⟨hv1, hvi⟩
    have hs := congrFun hg (toInterior v)
    dsimp [fillingEquiv] at hv1 hvi
    rw [hv1] at hs
    unfold surface at hs
    rw [decide_eq_true_eq] at hs
    obtain ⟨_, i, high, hcl⟩ := hs
    have hi := hvi i
    by_cases hhigh : high = v i
    · subst hhigh
      have hf := (clear_interior_near g v i).mp hcl
      rw [hi.1] at hf; exact Bool.noConfusion hf
    · have hhigh' : high = !(v i) := by cases high <;> cases h : v i <;> simp_all
      subst hhigh'
      obtain ⟨hfar1, hfar2⟩ := (clear_interior_far g v i).mp hcl
      have hf := hi.2 hfar1
      rw [hf] at hfar2; exact Bool.noConfusion hfar2
  · intro hnb
    funext x
    by_cases hbd : ∃ i : Fin 3, x i = 0 ∨ x i = 3
    · obtain ⟨i, hi⟩ := hbd
      obtain ⟨high, hcl⟩ := clear_boundary g x i hi
      unfold surface
      cases hgx : g x
      · simp
      · simp only [decide_eq_true_eq, true_and]
        exact ⟨i, high, hcl⟩
    · push_neg at hbd
      let v : Cube := fun i => decide (x i = 2)
      have hx_eq : x = toInterior v := by
        funext i
        have hi := hbd i
        dsimp only [toInterior, v]
        have hxi : x i = 1 ∨ x i = 2 := by
          rcases h : x i with ⟨n, hn⟩
          have h1 : n ≠ 0 := fun h0 => hi.1 (by rw [h]; exact Fin.ext h0)
          have h2 : n ≠ 3 := fun h3 => hi.2 (by rw [h]; exact Fin.ext h3)
          have : n = 1 ∨ n = 2 := by omega
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hxi with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hx_eq]
      unfold surface
      cases hgx : g (toInterior v)
      · simp
      · simp only [decide_eq_true_eq, true_and]
        by_contra hnoclear
        push_neg at hnoclear
        refine hnb v ⟨hgx, fun i => ⟨?_, fun hfar => ?_⟩⟩
        · have hnc := hnoclear i (v i)
          rw [clear_interior_near] at hnc
          exact Bool.eq_true_of_not_eq_false hnc
        · have hnc := hnoclear i (!(v i))
          rw [clear_interior_far] at hnc
          exact Bool.eq_true_of_not_eq_false (fun h => hnc ⟨hfar, h⟩)

private def vCond (mem : Bool) (nbr : Fin 3 → Bool) (p : Bool × (Fin 3 → Bool)) : Bool :=
  if mem then p.1 && p.2 0 && p.2 1 && p.2 2
  else (!nbr 0 || p.1 || p.2 0) && (!nbr 1 || p.1 || p.2 1) && (!nbr 2 || p.1 || p.2 2)

private def vWeight (mem : Bool) (nbr : Fin 3 → Bool) : ℕ :=
  if mem then 1
  else 8 + 2 ^ (3 - (Finset.univ.filter (fun i : Fin 3 => nbr i = true)).card)

private lemma card_vCond (mem : Bool) (nbr : Fin 3 → Bool) :
    (Finset.univ.filter (fun p : Bool × (Fin 3 → Bool) => vCond mem nbr p = true)).card =
      vWeight mem nbr := by
  revert mem nbr
  decide

private lemma flipCube_invol (v : Cube) (i : Fin 3) : flipCube (flipCube v i) i = v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipCube]
  · simp [flipCube, hj]

private lemma blocked_forall_iff (S : Finset Cube) (c : Cube → Bool × (Fin 3 → Bool)) :
    (∀ v ∈ S, blocked c v) ↔
      ∀ u : Cube, vCond (decide (u ∈ S)) (fun i => decide (flipCube u i ∈ S)) (c u) = true := by
  constructor
  · intro h u
    by_cases hu : u ∈ S
    · obtain ⟨h1, h2⟩ := h u hu
      simp [vCond, hu, h1, (h2 0).1, (h2 1).1, (h2 2).1]
    · simp only [vCond, hu, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases hn : flipCube u 0 ∈ S
        · by_cases h1 : (c u).1 = true
          · exact Or.inl (Or.inr h1)
          · right
            have h0 := ((h (flipCube u 0) hn).2 0).2
            rw [flipCube_invol] at h0
            exact h0 (Bool.eq_false_iff.mpr h1)
        · exact Or.inl (Or.inl hn)
      · by_cases hn : flipCube u 1 ∈ S
        · by_cases h1 : (c u).1 = true
          · exact Or.inl (Or.inr h1)
          · right
            have h0 := ((h (flipCube u 1) hn).2 1).2
            rw [flipCube_invol] at h0
            exact h0 (Bool.eq_false_iff.mpr h1)
        · exact Or.inl (Or.inl hn)
      · by_cases hn : flipCube u 2 ∈ S
        · by_cases h1 : (c u).1 = true
          · exact Or.inl (Or.inr h1)
          · right
            have h0 := ((h (flipCube u 2) hn).2 2).2
            rw [flipCube_invol] at h0
            exact h0 (Bool.eq_false_iff.mpr h1)
        · exact Or.inl (Or.inl hn)
  · intro h v hv
    have hv' := h v
    simp only [vCond, hv, decide_true, ↓reduceIte, Bool.and_eq_true] at hv'
    refine ⟨hv'.1.1.1, fun i => ⟨by fin_cases i <;> simp_all, fun hfar => ?_⟩⟩
    have hw := h (flipCube v i)
    by_cases hwm : flipCube v i ∈ S
    · simp only [vCond, hwm, decide_true, ↓reduceIte, Bool.and_eq_true] at hw
      rw [hw.1.1.1] at hfar; exact Bool.noConfusion hfar
    · simp only [vCond, hwm, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hw
      have hfi : flipCube (flipCube v i) i = v := flipCube_invol v i
      fin_cases i
      · rcases hw.1.1 with (hno | ht) | hres
        · rw [← hfi] at hv; exact absurd hv hno
        · rw [ht] at hfar; exact Bool.noConfusion hfar
        · exact hres
      · rcases hw.1.2 with (hno | ht) | hres
        · rw [← hfi] at hv; exact absurd hv hno
        · rw [ht] at hfar; exact Bool.noConfusion hfar
        · exact hres
      · rcases hw.2 with (hno | ht) | hres
        · rw [← hfi] at hv; exact absurd hv hno
        · rw [ht] at hfar; exact Bool.noConfusion hfar
        · exact hres

private lemma card_blocked_subset (S : Finset Cube) :
    (Finset.univ.filter (fun c : Cube → Bool × (Fin 3 → Bool) => ∀ v ∈ S, blocked c v)).card =
      ∏ u : Cube, vWeight (decide (u ∈ S)) (fun i => decide (flipCube u i ∈ S)) := by
  have heq : Finset.univ.filter (fun c : Cube → Bool × (Fin 3 → Bool) => ∀ v ∈ S, blocked c v) =
      Fintype.piFinset (fun u : Cube => Finset.univ.filter
        (fun p : Bool × (Fin 3 → Bool) =>
          vCond (decide (u ∈ S)) (fun i => decide (flipCube u i ∈ S)) p = true)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact blocked_forall_iff S c
  rw [heq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun u _ => card_vCond _ _

private lemma incl_excl_cube :
    ((Finset.univ.filter (fun c : Cube → Bool × (Fin 3 → Bool) => ∀ v : Cube, ¬ blocked c v)).card : ℤ) =
      ∑ S : Finset Cube, (-1 : ℤ) ^ S.card *
        ((∏ u : Cube, vWeight (decide (u ∈ S)) (fun i => decide (flipCube u i ∈ S)) : ℕ) : ℤ) := by
  have hpoint : ∀ c : Cube → Bool × (Fin 3 → Bool),
      (if ∀ v : Cube, ¬ blocked c v then (1 : ℤ) else 0) =
        ∑ S : Finset Cube, (-1 : ℤ) ^ S.card * (if ∀ v ∈ S, blocked c v then (1 : ℤ) else 0) := by
    intro c
    let B : Finset Cube := Finset.univ.filter (fun v => blocked c v)
    have hsum_eq : ∑ S : Finset Cube, (-1 : ℤ) ^ S.card * (if ∀ v ∈ S, blocked c v then (1 : ℤ) else 0) =
        ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun S _ => rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_iff, B]
    rw [hsum_eq]
    have hpow : ∀ T : Finset Cube, ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card = (1 + (-1 : ℤ)) ^ T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, ih, Finset.sum_image, Finset.card_insert_of_notMem ha]
        · have : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card = (-1 : ℤ) * ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
            rw [Finset.card_insert_of_notMem hax, pow_succ, mul_comm]
          rw [this, ih, pow_succ]; ring
        · intro x hx y hy hxy
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
          have := congrArg (fun t => t.erase a) hxy
          simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
        · rw [Finset.disjoint_left]
          intro t ht hti
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hti
          exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a x))
    rw [hpow B, add_neg_cancel]
    by_cases hB : B = ∅
    · have hall : ∀ v : Cube, ¬ blocked c v := by
        intro v hv
        have : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hB] at this; exact Finset.notMem_empty v this
      simp [hB, hall]
    · have hne : ¬ (∀ v : Cube, ¬ blocked c v) := by
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hB
        exact fun h => h v (Finset.mem_filter.mp hv).2
      have hpos : B.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
      simp [hne, zero_pow hpos]
  calc ((Finset.univ.filter (fun c : Cube → Bool × (Fin 3 → Bool) => ∀ v : Cube, ¬ blocked c v)).card : ℤ)
      = ∑ c : Cube → Bool × (Fin 3 → Bool), (if ∀ v : Cube, ¬ blocked c v then (1 : ℤ) else 0) := by
          rw [Finset.card_filter]; simp
    _ = ∑ c : Cube → Bool × (Fin 3 → Bool),
          ∑ S : Finset Cube, (-1 : ℤ) ^ S.card * (if ∀ v ∈ S, blocked c v then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun c _ => hpoint c
    _ = ∑ S : Finset Cube,
          ∑ c : Cube → Bool × (Fin 3 → Bool), (-1 : ℤ) ^ S.card * (if ∀ v ∈ S, blocked c v then (1 : ℤ) else 0) :=
          Finset.sum_comm
    _ = ∑ S : Finset Cube, (-1 : ℤ) ^ S.card *
          ((∏ u : Cube, vWeight (decide (u ∈ S)) (fun i => decide (flipCube u i ∈ S)) : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.mul_sum, ← card_blocked_subset S, Finset.card_filter]
          simp

private def cubeIdx (v : Cube) : Fin 8 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0), by
    cases v 0 <;> cases v 1 <;> cases v 2 <;> simp⟩

private def idxCube (k : Fin 8) : Cube :=
  fun i => match i with
    | ⟨0, _⟩ => decide (k.1 % 2 = 1)
    | ⟨1, _⟩ => decide ((k.1 / 2) % 2 = 1)
    | ⟨2, _⟩ => decide ((k.1 / 4) % 2 = 1)

private def cubeEquivFin8 : Cube ≃ Fin 8 where
  toFun := cubeIdx
  invFun := idxCube
  left_inv := by decide
  right_inv := by decide

private def maskToFinset (m : Fin 256) : Finset Cube :=
  Finset.univ.filter (fun u : Cube => (m.1 / (2 ^ (cubeIdx u).1)) % 2 = 1)

private def finsetToMask (S : Finset Cube) : Fin 256 :=
  ⟨∑ u ∈ S, 2 ^ (cubeIdx u).1, by
    have hle : ∑ u ∈ S, 2 ^ (cubeIdx u).1 ≤ ∑ u : Cube, 2 ^ (cubeIdx u).1 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have htot : ∑ u : Cube, 2 ^ (cubeIdx u).1 = 255 := by decide
    omega⟩

private lemma finsetToMask_maskToFinset (m : Fin 256) : finsetToMask (maskToFinset m) = m := by
  apply Fin.ext
  change ∑ u ∈ maskToFinset m, 2 ^ (cubeIdx u).1 = m.1
  rw [maskToFinset, Finset.sum_filter, ← cubeEquivFin8.symm.sum_comp]
  have hci : ∀ k : Fin 8, cubeIdx (cubeEquivFin8.symm k) = k := cubeEquivFin8.apply_symm_apply
  simp_rw [hci]
  rw [Fin.sum_univ_eight]
  have hm : m.1 < 256 := m.2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if m.1 / 2 ^ 0 % 2 = 1 then 2 ^ 0 else 0) +
         (if m.1 / 2 ^ 1 % 2 = 1 then 2 ^ 1 else 0) +
         (if m.1 / 2 ^ 2 % 2 = 1 then 2 ^ 2 else 0) +
         (if m.1 / 2 ^ 3 % 2 = 1 then 2 ^ 3 else 0) +
         (if m.1 / 2 ^ 4 % 2 = 1 then 2 ^ 4 else 0) +
         (if m.1 / 2 ^ 5 % 2 = 1 then 2 ^ 5 else 0) +
         (if m.1 / 2 ^ 6 % 2 = 1 then 2 ^ 6 else 0) +
         (if m.1 / 2 ^ 7 % 2 = 1 then 2 ^ 7 else 0) = m.1
  have hbit : ∀ (k p : ℕ), (if k % 2 = 1 then p else 0) = p * (k % 2) := fun k p => by
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  simp only [show (2 : ℕ) ^ 0 = 1 by rfl, show (2 : ℕ) ^ 1 = 2 by rfl,
    show (2 : ℕ) ^ 2 = 4 by rfl, show (2 : ℕ) ^ 3 = 8 by rfl,
    show (2 : ℕ) ^ 4 = 16 by rfl, show (2 : ℕ) ^ 5 = 32 by rfl,
    show (2 : ℕ) ^ 6 = 64 by rfl, show (2 : ℕ) ^ 7 = 128 by rfl, Nat.div_one]
  simp_rw [hbit]
  omega

private lemma maskToFinset_finsetToMask (S : Finset Cube) : maskToFinset (finsetToMask S) = S := by
  ext u
  have hbit : ∀ (T : Finset (Fin 8)) (k : Fin 8),
      ((∑ j ∈ T, 2 ^ j.1) / 2 ^ k.1) % 2 = 1 ↔ k ∈ T := by
    intro T k
    have h1 : ∑ j ∈ T, 2 ^ j.1 =
        (∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1) +
        (if k ∈ T then 2 ^ k.1 else 0) +
        (∑ j ∈ T.filter (fun j => k.1 < j.1), 2 ^ j.1) := by
      have hpart : T = (T.filter (fun j => j.1 < k.1)) ∪
          (T.filter (fun j => j = k)) ∪ (T.filter (fun j => k.1 < j.1)) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hj
          rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
          · exact Or.inl (Or.inl ⟨hj, hlt⟩)
          · exact Or.inl (Or.inr ⟨hj, Fin.ext heq⟩)
          · exact Or.inr ⟨hj, hgt⟩
        · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
      have hd1 : Disjoint (T.filter (fun j => j.1 < k.1)) (T.filter (fun j => j = k)) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 => by subst h2; omega
      have hd2 : Disjoint ((T.filter (fun j => j.1 < k.1)) ∪ (T.filter (fun j => j = k)))
          (T.filter (fun j => k.1 < j.1)) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun j _ h1 h2 => by omega,
               Finset.disjoint_filter.mpr fun j _ h1 h2 => by subst h1; omega⟩
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
      congr 2
      by_cases hk : k ∈ T
      · rw [if_pos hk, Finset.filter_eq', if_pos hk, Finset.sum_singleton]
      · rw [if_neg hk, Finset.filter_eq', if_neg hk, Finset.sum_empty]
    have hlow : ∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1 < 2 ^ k.1 := by
      have hsub : T.filter (fun j => j.1 < k.1) ⊆ Finset.univ.filter (fun j : Fin 8 => j.1 < k.1) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hsumlt : ∀ k' : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.1 < k'.1), 2 ^ j.1 < 2 ^ k'.1 := by
        decide
      calc ∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.1 < k.1), 2 ^ j.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ < 2 ^ k.1 := hsumlt k
    have hhigh : 2 ^ (k.1 + 1) ∣ ∑ j ∈ T.filter (fun j => k.1 < j.1), 2 ^ j.1 :=
      Finset.dvd_sum fun j hj => by
        have hlt := (Finset.mem_filter.mp hj).2
        exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hhigh
    rw [h1, hq]
    have hpow : 2 ^ (k.1 + 1) = 2 * 2 ^ k.1 := by rw [pow_succ, mul_comm]
    have hpos : 0 < 2 ^ k.1 := Nat.two_pow_pos k.1
    by_cases hk : k ∈ T
    · simp only [hk, ↓reduceIte, iff_true]
      have hdiv : ((∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1) + 2 ^ k.1 + 2 ^ (k.1 + 1) * q) / 2 ^ k.1 =
          1 + 2 * q := by
        rw [hpow]
        have : (∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1) + 2 ^ k.1 + 2 * 2 ^ k.1 * q =
            (∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1) + 2 ^ k.1 * (1 + 2 * q) := by ring
        rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
      rw [hdiv]; omega
    · simp only [hk, ↓reduceIte, add_zero, iff_false]
      have hdiv : ((∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1) + 2 ^ (k.1 + 1) * q) / 2 ^ k.1 = 2 * q := by
        rw [hpow]
        have : (∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1) + 2 * 2 ^ k.1 * q =
            (∑ j ∈ T.filter (fun j => j.1 < k.1), 2 ^ j.1) + 2 ^ k.1 * (2 * q) := by ring
        rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
      rw [hdiv]; omega
  rw [maskToFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change (∑ v ∈ S, 2 ^ (cubeIdx v).1) / 2 ^ (cubeIdx u).1 % 2 = 1 ↔ u ∈ S
  have himg : ∑ v ∈ S, 2 ^ (cubeIdx v).1 = ∑ j ∈ S.image cubeIdx, 2 ^ j.1 := by
    rw [Finset.sum_image (f := fun j : Fin 8 => 2 ^ j.1) (g := cubeIdx)
      (fun a _ b _ h => cubeEquivFin8.injective h)]
  rw [himg, hbit (S.image cubeIdx) (cubeIdx u)]
  exact ⟨fun h => by
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp h
    rwa [← cubeEquivFin8.injective heq], fun h => Finset.mem_image_of_mem _ h⟩

private def maskEquivFinset : Fin 256 ≃ Finset Cube where
  toFun := maskToFinset
  invFun := finsetToMask
  left_inv := finsetToMask_maskToFinset
  right_inv := maskToFinset_finsetToMask

private def bitOn (m : ℕ) (k : ℕ) : Bool := decide ((m / 2 ^ k) % 2 = 1)

private def fastTerm (m : Fin 256) : ℤ :=
  let pop : ℕ :=
    (if bitOn m.1 0 then 1 else 0) + (if bitOn m.1 1 then 1 else 0) +
    (if bitOn m.1 2 then 1 else 0) + (if bitOn m.1 3 then 1 else 0) +
    (if bitOn m.1 4 then 1 else 0) + (if bitOn m.1 5 then 1 else 0) +
    (if bitOn m.1 6 then 1 else 0) + (if bitOn m.1 7 then 1 else 0)
  let prod : ℕ :=
    ∏ k : Fin 8,
      if bitOn m.1 k.1 then 1
      else
        let d := (if bitOn m.1 (k.1 ^^^ 1) then 1 else 0) +
                 (if bitOn m.1 (k.1 ^^^ 2) then 1 else 0) +
                 (if bitOn m.1 (k.1 ^^^ 4) then 1 else 0)
        8 + 2 ^ (3 - d)
  if pop % 2 = 0 then (prod : ℤ) else -(prod : ℤ)

private lemma mask_term_eq (m : Fin 256) :
    (-1 : ℤ) ^ (maskToFinset m).card *
      ((∏ u : Cube, vWeight (decide (u ∈ maskToFinset m))
          (fun i => decide (flipCube u i ∈ maskToFinset m)) : ℕ) : ℤ) =
    fastTerm m := by
  have hpop : (maskToFinset m).card =
      (if bitOn m.1 0 then 1 else 0) + (if bitOn m.1 1 then 1 else 0) +
      (if bitOn m.1 2 then 1 else 0) + (if bitOn m.1 3 then 1 else 0) +
      (if bitOn m.1 4 then 1 else 0) + (if bitOn m.1 5 then 1 else 0) +
      (if bitOn m.1 6 then 1 else 0) + (if bitOn m.1 7 then 1 else 0) := by
    have heq : (maskToFinset m).card =
        (Finset.univ.filter (fun k : Fin 8 => bitOn m.1 k.1 = true)).card := by
      rw [← Finset.card_image_of_injective (maskToFinset m) cubeEquivFin8.injective]
      congr 1; ext k
      simp only [Finset.mem_image, maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        bitOn, cubeEquivFin8, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨u, hu, rfl⟩; simp [hu]
      · intro hk
        refine ⟨cubeEquivFin8.symm k, ?_, cubeEquivFin8.apply_symm_apply k⟩
        have heq' : cubeIdx (cubeEquivFin8.symm k) = k := cubeEquivFin8.apply_symm_apply k
        rw [heq']; exact of_decide_eq_true (Finset.mem_filter.mp hk).2
    rw [heq, Finset.card_filter, Fin.sum_univ_eight]
    simp [add_assoc]
  have hprod : (∏ u : Cube, vWeight (decide (u ∈ maskToFinset m))
        (fun i => decide (flipCube u i ∈ maskToFinset m))) =
      ∏ k : Fin 8,
        if bitOn m.1 k.1 then 1
        else
          let d := (if bitOn m.1 (k.1 ^^^ 1) then 1 else 0) +
                   (if bitOn m.1 (k.1 ^^^ 2) then 1 else 0) +
                   (if bitOn m.1 (k.1 ^^^ 4) then 1 else 0)
          8 + 2 ^ (3 - d) := by
    rw [← cubeEquivFin8.symm.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hidx : ∀ (k : Fin 8),
        cubeIdx (idxCube k) = k ∧
        (cubeIdx (flipCube (idxCube k) 0)).1 = k.1 ^^^ 1 ∧
        (cubeIdx (flipCube (idxCube k) 1)).1 = k.1 ^^^ 2 ∧
        (cubeIdx (flipCube (idxCube k) 2)).1 = k.1 ^^^ 4 := by decide
    obtain ⟨h0, hf0, hf1, hf2⟩ := hidx k
    have hmem_k : decide (cubeEquivFin8.symm k ∈ maskToFinset m) = bitOn m.1 k.1 := by
      simp [cubeEquivFin8, maskToFinset, bitOn, h0]
    have hmem_0 : decide (flipCube (cubeEquivFin8.symm k) 0 ∈ maskToFinset m) = bitOn m.1 (k.1 ^^^ 1) := by
      simp [cubeEquivFin8, maskToFinset, bitOn, hf0]
    have hmem_1 : decide (flipCube (cubeEquivFin8.symm k) 1 ∈ maskToFinset m) = bitOn m.1 (k.1 ^^^ 2) := by
      simp [cubeEquivFin8, maskToFinset, bitOn, hf1]
    have hmem_2 : decide (flipCube (cubeEquivFin8.symm k) 2 ∈ maskToFinset m) = bitOn m.1 (k.1 ^^^ 4) := by
      simp [cubeEquivFin8, maskToFinset, bitOn, hf2]
    dsimp only [vWeight]
    rw [hmem_k]
    cases bitOn m.1 k.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun i : Fin 3 =>
          decide (flipCube (cubeEquivFin8.symm k) i ∈ maskToFinset m) = true)).card =
          (if bitOn m.1 (k.1 ^^^ 1) then 1 else 0) +
          (if bitOn m.1 (k.1 ^^^ 2) then 1 else 0) +
          (if bitOn m.1 (k.1 ^^^ 4) then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_three, hmem_0, hmem_1, hmem_2]
      rw [hcard]
    · simp
  rw [hpop, hprod]
  dsimp only [fastTerm]
  rcases Nat.even_or_odd ((if bitOn m.1 0 then 1 else 0) + (if bitOn m.1 1 then 1 else 0) +
      (if bitOn m.1 2 then 1 else 0) + (if bitOn m.1 3 then 1 else 0) +
      (if bitOn m.1 4 then 1 else 0) + (if bitOn m.1 5 then 1 else 0) +
      (if bitOn m.1 6 then 1 else 0) + (if bitOn m.1 7 then 1 else 0)) with he | ho
  · rw [he.neg_one_pow, one_mul, if_pos (Nat.even_iff.mp he)]
  · rw [ho.neg_one_pow, neg_one_mul, if_neg (by have := Nat.odd_iff.mp ho; omega)]

private def rowSum (a : Fin 16) : ℤ :=
  ∑ b : Fin 16, fastTerm ⟨16 * a.1 + b.1, by have := a.2; have := b.2; omega⟩

private lemma fastSum_eq : (∑ m : Fin 256, fastTerm m) = 3497821171 := by
  have heq : (∑ m : Fin 256, fastTerm m) = ∑ a : Fin 16, rowSum a := by
    let e : Fin 16 × Fin 16 ≃ Fin 256 := finProdFinEquiv
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    apply Fin.ext
    simp [e, finProdFinEquiv, add_comm]
  rw [heq, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  have r0 : rowSum 0 = 3869503744 := by decide
  have r1 : rowSum 1 = -98739968 := by decide
  have r2 : rowSum 2 = -98739968 := by decide
  have r3 : rowSum 3 = 4486892 := by decide
  have r4 : rowSum 4 = -98739968 := by decide
  have r5 : rowSum 5 = 4486892 := by decide
  have r6 : rowSum 6 = 3109384 := by decide
  have r7 : rowSum 7 = -226375 := by decide
  have r8 : rowSum 8 = -98739968 := by decide
  have r9 : rowSum 9 = 3109384 := by decide
  have r10 : rowSum 10 = 4486892 := by decide
  have r11 : rowSum 11 = -226375 := by decide
  have r12 : rowSum 12 = 4486892 := by decide
  have r13 : rowSum 13 = -226375 := by decide
  have r14 : rowSum 14 = -226375 := by decide
  have r15 : rowSum 15 = 16463 := by decide
  change rowSum 0 + (rowSum 1 + (rowSum 2 + (rowSum 3 + (rowSum 4 + (rowSum 5 +
    (rowSum 6 + (rowSum 7 + (rowSum 8 + (rowSum 9 + (rowSum 10 + (rowSum 11 +
    (rowSum 12 + (rowSum 13 + (rowSum 14 + rowSum 15)))))))))))))) = 3497821171
  rw [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
  norm_num

private lemma card_free_voxels :
    Fintype.card {x : Voxel // isCore x = false} = 32 := by
  decide

end OMA.P_mo_488962

theorem OMA.solution : type_of% @OMA.S_mo_488962.main := by
  rw [OMA.P_mo_488962.range_surface_eq]
  let e : {g : OMA.S_mo_488962.Filling // OMA.S_mo_488962.surface g = g} ≃
      ({x : OMA.S_mo_488962.Voxel // OMA.P_mo_488962.isCore x = false} → Bool) ×
      {c : OMA.P_mo_488962.Cube → Bool × (Fin 3 → Bool) // ∀ v, ¬ OMA.P_mo_488962.blocked c v} :=
    { toFun := fun ⟨g, hg⟩ =>
        ⟨(OMA.P_mo_488962.fillingEquiv g).1,
         ⟨(OMA.P_mo_488962.fillingEquiv g).2, (OMA.P_mo_488962.surface_eq_self_iff g).mp hg⟩⟩
      invFun := fun ⟨p1, ⟨c, hc⟩⟩ =>
        ⟨OMA.P_mo_488962.fillingEquiv.symm (p1, c),
         (OMA.P_mo_488962.surface_eq_self_iff _).mpr (by
           simpa [OMA.P_mo_488962.fillingEquiv.apply_symm_apply] using hc)⟩
      left_inv := fun ⟨g, _⟩ => Subtype.ext (OMA.P_mo_488962.fillingEquiv.symm_apply_apply g)
      right_inv := fun ⟨p1, ⟨c, _⟩⟩ => by
        dsimp only
        have h := OMA.P_mo_488962.fillingEquiv.apply_symm_apply (p1, c)
        simp [h] }
  change Nat.card {g : OMA.S_mo_488962.Filling // OMA.S_mo_488962.surface g = g} = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, OMA.P_mo_488962.card_free_voxels]
  have hcore_card :
      Fintype.card {c : OMA.P_mo_488962.Cube → Bool × (Fin 3 → Bool) // ∀ v, ¬ OMA.P_mo_488962.blocked c v} =
        3497821171 := by
    rw [Fintype.card_subtype]
    have hZ : ((Finset.univ.filter (fun c : OMA.P_mo_488962.Cube → Bool × (Fin 3 → Bool) =>
        ∀ v, ¬ OMA.P_mo_488962.blocked c v)).card : ℤ) = 3497821171 := by
      rw [OMA.P_mo_488962.incl_excl_cube]
      rw [← OMA.P_mo_488962.maskEquivFinset.sum_comp]
      have hcongr : ∑ m : Fin 256,
          (-1 : ℤ) ^ (OMA.P_mo_488962.maskToFinset m).card *
            ((∏ u : OMA.P_mo_488962.Cube,
              OMA.P_mo_488962.vWeight (decide (u ∈ OMA.P_mo_488962.maskToFinset m))
                (fun i => decide (OMA.P_mo_488962.flipCube u i ∈ OMA.P_mo_488962.maskToFinset m)) : ℕ) : ℤ) =
          ∑ m : Fin 256, OMA.P_mo_488962.fastTerm m :=
        Finset.sum_congr rfl fun m _ => OMA.P_mo_488962.mask_term_eq m
      exact hcongr.trans OMA.P_mo_488962.fastSum_eq
    exact_mod_cast hZ
  rw [hcore_card]
  norm_num
