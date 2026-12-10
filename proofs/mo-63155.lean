import OMAStatements.S_mo_63155

open OMA.S_mo_63155

private lemma rel_loc_universal (M : RelCat) (S : ∀ {X Y}, M.Hom X Y → Prop) :
    (∀ {X Y} (s : M.Hom X Y), S s → (relLoc M S).IsWeq ((relLocFunctor M S).map s)) ∧
    (∀ (N : RelCat) (q : RelFunctor M N),
      (∀ {X Y} (s : M.Hom X Y), S s → N.IsWeq (q.map s)) →
      ∃ qbar : RelFunctor (relLoc M S) N,
        RelFunctor.comp qbar (relLocFunctor M S) = q ∧
        ∀ qbar' : RelFunctor (relLoc M S) N,
          RelFunctor.comp qbar' (relLocFunctor M S) = q → qbar' = qbar) := by
  constructor
  · intro X Y s hs
    exact TwoOfThreeClosure.of_S hs
  · intro N q hq
    have hweq : ∀ {X Y} (f : M.Hom X Y), TwoOfThreeClosure M S f → N.IsWeq (q.map f) := by
      intro X Y f hf
      induction hf with
      | of_weq h => exact q.map_weq _ h
      | of_S h => exact hq _ h
      | comp _ _ ihf ihg =>
        rw [q.map_comp]
        exact N.weq_comp ihf ihg
      | of_comp_left _ _ ihg ihgf =>
        rw [q.map_comp] at ihgf
        exact N.weq_of_comp_left ihg ihgf
      | of_comp_right _ _ ihf ihgf =>
        rw [q.map_comp] at ihgf
        exact N.weq_of_comp_right ihf ihgf
    let qbar : RelFunctor (relLoc M S) N :=
      { obj := q.obj
        map := q.map
        map_id := q.map_id
        map_comp := q.map_comp
        map_weq := fun f h => hweq f h }
    refine ⟨qbar, ?_, ?_⟩
    · cases q; rfl
    · intro qbar' hcomp
      cases qbar' with | mk o m _ _ _ =>
      cases q with | mk oq mq _ _ _ =>
      cases hcomp
      rfl

private lemma poset_loc_universal (P : PosetCat) (S : P.Obj → P.Obj → Prop) :
    (∀ x y, P.le x y → S x y → (posetLocFun P S).toFun x = (posetLocFun P S).toFun y) ∧
    (∀ (Q : PosetCat) (q : PosetFun P Q),
      (∀ x y, P.le x y → S x y → q.toFun x = q.toFun y) →
      ∃ qbar : PosetFun (posetLoc P S) Q,
        (∀ x, qbar.toFun ((posetLocFun P S).toFun x) = q.toFun x) ∧
        (∀ qbar' : PosetFun (posetLoc P S) Q,
          (∀ x, qbar'.toFun ((posetLocFun P S).toFun x) = q.toFun x) →
          ∀ a, qbar'.toFun a = qbar.toFun a)) := by
  constructor
  · intro x y hle hS
    exact Quot.sound ⟨PreorderClosure.of_le hle, PreorderClosure.of_inv hle hS⟩
  · intro Q q hq
    have hpre : ∀ {x y}, PreorderClosure P S x y → Q.le (q.toFun x) (q.toFun y) := by
      intro x y h
      induction h with
      | of_le hle => exact q.mono hle
      | of_inv hle hS =>
        rw [hq _ _ hle hS]
        exact Q.le_refl _
      | trans _ _ ih1 ih2 => exact Q.le_trans ih1 ih2
    let qbar : PosetFun (posetLoc P S) Q :=
      { toFun := Quot.lift q.toFun fun _ _ ⟨h12, h21⟩ => Q.le_antisymm (hpre h12) (hpre h21)
        mono := by
          intro a b
          induction a using Quot.ind with | _ x =>
          induction b using Quot.ind with | _ y =>
          exact hpre }
    refine ⟨qbar, fun _ => rfl, ?_⟩
    intro qbar' hcomp a
    induction a using Quot.ind with | _ x =>
    exact hcomp x

private lemma fin3_val_le_two (x : Fin 3) : x.val ≤ 2 :=
  Nat.le_of_lt_succ x.isLt

private lemma wBad_is_2of3 : PosetIs2of3 fin3Poset wBad := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_, ?_⟩
  · intro x y z _ _ h1 h2
    rcases h1 with rfl | ⟨hx, hy⟩
    · exact h2
    · rcases h2 with rfl | ⟨hy', _⟩
      · exact Or.inr ⟨hx, hy⟩
      · rw [hy] at hy'; cases hy'
  · intro x y z hxy hyz h1 h2
    rcases h1 with rfl | ⟨hy, _⟩
    · exact h2
    · rcases h2 with rfl | ⟨hx, _⟩
      · exact Or.inl (fin3Poset.le_antisymm hxy hyz)
      · exact Or.inl (Fin.ext (hx.trans hy.symm))
  · intro x y z hxy hyz h1 h2
    rcases h1 with rfl | ⟨_, hy⟩
    · exact h2
    · rcases h2 with rfl | ⟨_, hz⟩
      · exact Or.inl (fin3Poset.le_antisymm hyz hxy)
      · exact Or.inl (Fin.ext (hy.trans hz.symm))

private lemma wBad_no_bousfield_fact : ¬ HasPosetTrivCofibFibFact fin3Poset wBad := by
  intro hfact
  rcases hfact ⟨1, by decide⟩ ⟨2, by decide⟩ (Nat.le_succ_of_le (Nat.le_refl 1)) with
    ⟨⟨zv, hzv⟩, h1z, hz2, hW, hRLP⟩
  dsimp only [fin3Poset] at h1z hz2
  match zv with
  | 0 => cases h1z
  | 1 =>
    have hllp := hRLP.2 ⟨0, by decide⟩ ⟨2, by decide⟩
      (Nat.zero_le 2) (Or.inr ⟨rfl, rfl⟩) (Nat.zero_le 1) (Nat.le_refl 2)
    dsimp only [fin3Poset] at hllp
    cases hllp with | step h => cases h
  | 2 =>
    rcases hW with heq | ⟨h10, _⟩
    · have hval : (1 : Nat) = 2 := congrArg Fin.val heq
      cases hval
    · cases h10
  | n + 3 =>
    have hlt : n + 3 < 3 := hzv
    have h3 : 3 ≤ n + 3 := Nat.le_add_left 3 n
    exact Nat.not_lt.mpr h3 hlt

private lemma posetLoc_sBad_collapses (a b : (posetLoc fin3Poset sBad).Obj) : a = b := by
  have hall : ∀ x : Fin 3,
      Quot.mk (PosetLocRel fin3Poset sBad) x =
      Quot.mk (PosetLocRel fin3Poset sBad) ⟨0, by decide⟩ := by
    intro x
    have h0x : PreorderClosure fin3Poset sBad ⟨0, by decide⟩ x :=
      PreorderClosure.of_le (Nat.zero_le x.val)
    have hx2 : PreorderClosure fin3Poset sBad x ⟨2, by decide⟩ :=
      PreorderClosure.of_le (fin3_val_le_two x)
    have h20 : PreorderClosure fin3Poset sBad ⟨2, by decide⟩ ⟨0, by decide⟩ :=
      PreorderClosure.of_inv (Nat.zero_le 2) ⟨rfl, rfl⟩
    exact Quot.sound ⟨PreorderClosure.trans hx2 h20, h0x⟩
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  exact (hall x).trans (hall y).symm

private lemma wGood_is_2of3 : PosetIs2of3 fin3Poset wGood := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_, ?_⟩
  · intro x y z _ _ h1 h2
    rcases h1 with rfl | ⟨hx, hy⟩
    · exact h2
    · rcases h2 with rfl | ⟨hy', _⟩
      · exact Or.inr ⟨hx, hy⟩
      · rw [hy] at hy'; cases hy'
  · intro x y z hxy hyz h1 h2
    rcases h1 with rfl | ⟨hy, _⟩
    · exact h2
    · rcases h2 with rfl | ⟨hx, _⟩
      · exact Or.inl (fin3Poset.le_antisymm hxy hyz)
      · exact Or.inl (Fin.ext (hx.trans hy.symm))
  · intro x y z hxy hyz h1 h2
    rcases h1 with rfl | ⟨_, hy⟩
    · exact h2
    · rcases h2 with rfl | ⟨_, hz⟩
      · exact Or.inl (fin3Poset.le_antisymm hyz hxy)
      · exact Or.inl (Fin.ext (hy.trans hz.symm))

private lemma wGood_has_bousfield_fact : HasPosetTrivCofibFibFact fin3Poset wGood := by
  intro x y hxy
  dsimp only [fin3Poset] at hxy
  have hrlp_refl : ∀ u : Fin 3, PosetRLP fin3Poset wGood u u := by
    intro u
    refine ⟨Nat.le_refl u.val, fun a b _ _ _ hbu => hbu⟩
  have hrlp_12 : PosetRLP fin3Poset wGood ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    refine ⟨Nat.le_succ_of_le (Nat.le_refl 1), fun a b _ hW ha1 _ => ?_⟩
    rcases hW with rfl | ⟨_, hb1⟩
    · exact ha1
    · change b.val ≤ 1; rw [hb1]; exact Nat.le_refl 1
  rcases x with ⟨xv, hxv⟩
  rcases y with ⟨yv, hyv⟩
  dsimp only at hxy
  match xv, yv with
  | 0, 0 => exact ⟨⟨0, by decide⟩, Nat.le_refl 0, Nat.le_refl 0, Or.inl rfl, hrlp_refl _⟩
  | 0, 1 => exact ⟨⟨1, by decide⟩, Nat.zero_le 1, Nat.le_refl 1, Or.inr ⟨rfl, rfl⟩, hrlp_refl _⟩
  | 0, 2 => exact ⟨⟨1, by decide⟩, Nat.zero_le 1, Nat.le_succ_of_le (Nat.le_refl 1), Or.inr ⟨rfl, rfl⟩, hrlp_12⟩
  | 1, 0 => cases hxy
  | 1, 1 => exact ⟨⟨1, by decide⟩, Nat.le_refl 1, Nat.le_refl 1, Or.inl rfl, hrlp_refl _⟩
  | 1, 2 => exact ⟨⟨1, by decide⟩, Nat.le_refl 1, Nat.le_succ_of_le (Nat.le_refl 1), Or.inl rfl, hrlp_12⟩
  | 2, 0 => cases hxy
  | 2, 1 => cases hxy with | step h => cases h
  | 2, 2 => exact ⟨⟨2, by decide⟩, Nat.le_refl 2, Nat.le_refl 2, Or.inl rfl, hrlp_refl _⟩
  | n + 3, _ => exact absurd hxv (Nat.not_lt.mpr (Nat.le_add_left 3 n))
  | _, n + 3 => exact absurd hyv (Nat.not_lt.mpr (Nat.le_add_left 3 n))

private def boolPoset : PosetCat where
  Obj := Bool
  le a b := a = false ∨ b = true
  le_refl a := by cases a with | false => exact Or.inl rfl | true => exact Or.inr rfl
  le_trans {a b c} h1 h2 := by
    cases a with
    | false => exact Or.inl rfl
    | true =>
      cases b with
      | false => rcases h1 with h | h <;> cases h
      | true =>
        cases c with
        | false => rcases h2 with h | h <;> cases h
        | true => exact Or.inr rfl
  le_antisymm {a b} h1 h2 := by
    cases a with
    | false =>
      cases b with
      | false => rfl
      | true => rcases h2 with h | h <;> cases h
    | true =>
      cases b with
      | false => rcases h1 with h | h <;> cases h
      | true => rfl

private lemma posetLoc_sGood_0_ne_2 :
    (posetLocFun fin3Poset sGood).toFun ⟨0, by decide⟩ ≠
    (posetLocFun fin3Poset sGood).toFun ⟨2, by decide⟩ := by
  intro heq
  let q : PosetFun fin3Poset boolPoset :=
    { toFun := fun x => decide (x.val = 2)
      mono := by
        intro x y hxy
        cases hx : decide (x.val = 2) with
        | false => exact Or.inl rfl
        | true =>
          have hx2 : x.val = 2 := of_decide_eq_true hx
          have h2y : 2 ≤ y.val := hx2 ▸ hxy
          have hy2 : y.val = 2 := Nat.le_antisymm (fin3_val_le_two y) h2y
          exact Or.inr (decide_eq_true hy2) }
  have hqS : ∀ x y, fin3Poset.le x y → sGood x y → q.toFun x = q.toFun y := by
    intro x y _ ⟨hx0, hy1⟩
    dsimp only [q]
    rw [hx0, hy1]
    rfl
  rcases (poset_loc_universal fin3Poset sGood).2 boolPoset q hqS with ⟨qbar, hcomm, _⟩
  have h0 : qbar.toFun ((posetLocFun fin3Poset sGood).toFun ⟨0, by decide⟩) = false := hcomm ⟨0, by decide⟩
  have h2 : qbar.toFun ((posetLocFun fin3Poset sGood).toFun ⟨2, by decide⟩) = true := hcomm ⟨2, by decide⟩
  rw [heq] at h0
  rw [h0] at h2
  cases h2

theorem OMA.solution : type_of% @OMA.S_mo_63155.main := by
  refine ⟨rel_loc_universal, poset_loc_universal, ?_, ?_⟩
  · exact ⟨wBad_is_2of3, wBad_no_bousfield_fact, posetLoc_sBad_collapses⟩
  · exact ⟨wGood_is_2of3, wGood_has_bousfield_fact,
           (poset_loc_universal fin3Poset sGood).1 ⟨0, by decide⟩ ⟨1, by decide⟩
             (Nat.zero_le 1) ⟨rfl, rfl⟩,
           posetLoc_sGood_0_ne_2⟩
