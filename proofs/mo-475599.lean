import OMAStatements.S_mo_475599

open OMA.S_mo_475599

namespace OMA.P_mo_475599

/-! ### Helper Lemmas on Lists and `SatCofinite` -/

private theorem mem_append_iff {α : Type} (x : α) (L₁ L₂ : List α) :
    x ∈ L₁ ++ L₂ ↔ x ∈ L₁ ∨ x ∈ L₂ := by
  induction L₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.mem_cons]
    rw [ih]
    exact ⟨fun h => by
             rcases h with rfl | h1 | h2
             · exact Or.inl (Or.inl rfl)
             · exact Or.inl (Or.inr h1)
             · exact Or.inr h2,
           fun h => by
             rcases h with (rfl | h1) | h2
             · exact Or.inl rfl
             · exact Or.inr (Or.inl h1)
             · exact Or.inr (Or.inr h2)⟩

private theorem satCofinite_of_almostSub {α : Type} {F₁ F₂ : α → Bool} {P : α → Prop}
    (hsub : AlmostSub F₁ F₂) (h : SatCofinite F₂ P) : SatCofinite F₁ P := by
  obtain ⟨Ld, hLd⟩ := hsub
  obtain ⟨L, hL⟩ := h
  refine ⟨L ++ Ld, fun x hx1 hnx => ?_⟩
  have hnxL : x ∉ L := fun hxL => hnx ((mem_append_iff x L Ld).mpr (Or.inl hxL))
  have hnxLd : x ∉ Ld := fun hxLd => hnx ((mem_append_iff x L Ld).mpr (Or.inr hxLd))
  exact hL x (hLd x hx1 hnxLd) hnxL

private theorem satCofinite_mono {α : Type} {F' F : α → Bool} {P : α → Prop}
    (hsub : SubSet F' F) (h : SatCofinite F P) : SatCofinite F' P := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun x hx hnx => hL x (hsub x hx) hnx⟩

/-! ### Part 1: Finite-Modification Invariance & Vacuity of Finite `F` -/

private theorem part1_finite_mod {M Eq : Type} (sat : M → Eq → Prop)
    (E F₁ F₂ : Eq → Bool) (h12 : AlmostSub F₁ F₂) (h21 : AlmostSub F₂ F₁) :
    ClassEq (ModES sat E F₁) (ModES sat E F₂) := by
  intro m
  constructor
  · rintro ⟨hE, hF1⟩
    exact ⟨hE, satCofinite_of_almostSub h21 hF1⟩
  · rintro ⟨hE, hF2⟩
    exact ⟨hE, satCofinite_of_almostSub h12 hF2⟩

private theorem part1_finite_vacuous {M Eq : Type} (sat : M → Eq → Prop)
    (E F : Eq → Bool) (hfin : IsFinite F) :
    ClassEq (ModES sat E F) (ModES sat E emptySet) := by
  obtain ⟨L, hL⟩ := hfin
  apply part1_finite_mod sat E F emptySet
  · exact ⟨L, fun x hx hnx => False.elim (hnx (hL x hx))⟩
  · exact ⟨[], fun _ hx _ => Bool.noConfusion hx⟩

/-! ### Part 2: Finite-`F` Sufficiency & General Necessity -/

private theorem part2_finite_suff {M Eq : Type} [DecidableEq Eq] (sat : M → Eq → Prop)
    (V : M → Prop) (E F : Eq → Bool)
    (hfin : IsFinite F)
    (heq : ClassEq (ModES sat E F) V)
    (hirred : ∀ e, E e = true → ∃ m, ¬ V m ∧ ∀ x, E x = true → x ≠ e → sat m x) :
    IsMinimalES sat V E F := by
  refine ⟨heq, fun E' F' hE' hF' hV' => ⟨?_, ?_⟩⟩
  · intro e
    cases hEe : E e
    · cases hE'e : E' e
      · rfl
      · exact absurd (hE' e hE'e) (by rw [hEe]; decide)
    · cases hE'e : E' e
      · exfalso
        obtain ⟨m, hmNotV, hmSat⟩ := hirred e hEe
        have hmMod : ModES sat E' F' m := by
          refine ⟨fun x hx => ?_, ?_⟩
          · have hEx : E x = true := hE' x hx
            have hne : x ≠ e := fun hxe => by
              rw [hxe] at hx
              rw [hE'e] at hx
              exact Bool.noConfusion hx
            exact hmSat x hEx hne
          · obtain ⟨L, hL⟩ := hfin
            exact ⟨L, fun x hx hnx => False.elim (hnx (hL x (hF' x hx)))⟩
        exact hmNotV ((hV' m).mp hmMod)
      · rfl
  · obtain ⟨L, hL⟩ := hfin
    exact ⟨L, fun x hx hnx => False.elim (hnx (hL x hx))⟩

private theorem part2_necessity {M Eq : Type} [DecidableEq Eq] (sat : M → Eq → Prop)
    (V : M → Prop) (E F : Eq → Bool) (hmin : IsMinimalES sat V E F) :
    (∀ e, E e = true → ¬ ClassEq (ModES sat (eraseSet E e) F) V) ∧
    (∀ D : Eq → Bool, SubSet D F → IsInfinite D →
      ¬ ClassEq (ModES sat E (diffSet F D)) V) := by
  constructor
  · intro e hEe heq
    have hsubE : SubSet (eraseSet E e) E := by
      intro x hx
      unfold eraseSet at hx
      cases hEx : E x <;> simp [hEx] at hx ⊢
    have ⟨hEqE, _⟩ := hmin.2 (eraseSet E e) F hsubE (fun _ h => h) heq
    have h1 := hEqE e
    rw [hEe] at h1
    unfold eraseSet at h1
    simp [hEe] at h1
  · intro D hDF hDinf heq
    have hsubF : SubSet (diffSet F D) F := by
      intro x hx
      unfold diffSet at hx
      cases hFx : F x <;> simp [hFx] at hx ⊢
    have ⟨_, ⟨L, hL⟩⟩ := hmin.2 E (diffSet F D) (fun _ h => h) hsubF heq
    obtain ⟨x, hxD, hnxL⟩ := hDinf L
    have hxF : F x = true := hDF x hxD
    have hxDiff := hL x hxF hnxL
    unfold diffSet at hxDiff
    simp [hxF, hxD] at hxDiff

/-! ### Part 3: Upward-Stable Sequence Obstruction (Steinberg's Criterion) -/

private def listMax (L : List Nat) : Nat :=
  L.foldl Nat.max 0

private theorem le_foldl_max (init : Nat) (L : List Nat) :
    init ≤ L.foldl Nat.max init := by
  induction L generalizing init with
  | nil => exact Nat.le_refl init
  | cons a t ih =>
    exact Nat.le_trans (Nat.le_max_left init a) (ih (Nat.max init a))

private theorem mem_le_foldl_max {x init : Nat} {L : List Nat} (hx : x ∈ L) :
    x ≤ L.foldl Nat.max init := by
  induction L generalizing init with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact Nat.le_trans (Nat.le_max_right init x) (le_foldl_max (Nat.max init x) t)
    · exact ih hxt

private theorem mem_list_le_max {x : Nat} {L : List Nat} (hx : x ∈ L) : x ≤ listMax L :=
  mem_le_foldl_max hx

private theorem mem_map_of_mem {α β : Type} (f : α → β) {a : α} {L : List α} (h : a ∈ L) :
    f a ∈ L.map f := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons x t ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ht)

private theorem upward_stable_le {M Eq : Type} (sat : M → Eq → Prop) (seq : Nat → Eq)
    (hup : ∀ m n, sat m (seq n) → sat m (seq (n + 1))) (m : M) {a b : Nat}
    (hab : a ≤ b) (ha : sat m (seq a)) : sat m (seq b) := by
  induction hab with
  | refl => exact ha
  | step _ ih => exact hup m _ ih

private theorem mem_range_iff (k n : Nat) : k ∈ List.range n ↔ k < n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, mem_append_iff, ih]
    simp only [List.mem_singleton]
    exact ⟨fun h => by rcases h with h | rfl; exact Nat.lt_succ_of_lt h; exact Nat.lt_succ_self _,
           fun h => by
             rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
             · exact Or.inl hlt
             · exact Or.inr heq⟩

private theorem part3_steinberg_obstruction {M Eq : Type} [DecidableEq Eq]
    (sat : M → Eq → Prop) (E : Eq → Bool)
    (seq : Nat → Eq) (idx : Eq → Nat)
    (hidx : ∀ n, idx (seq n) = n)
    (hup : ∀ m n, sat m (seq n) → sat m (seq (n + 1))) :
    let F : Eq → Bool := fun e => decide (seq (idx e) = e)
    let Feven : Eq → Bool := fun e => decide (seq (idx e) = e ∧ idx e % 2 = 0)
    SubSet Feven F ∧
    IsInfinite (diffSet F Feven) ∧
    ClassEq (ModES sat E Feven) (ModES sat E F) ∧
    ¬ IsMinimalES sat (ModES sat E F) E F := by
  intro F Feven
  have hsub : SubSet Feven F := by
    intro e he
    have h1 : seq (idx e) = e ∧ idx e % 2 = 0 := of_decide_eq_true he
    exact decide_eq_true h1.1
  have hinf : IsInfinite (diffSet F Feven) := by
    intro L
    let k := listMax (L.map idx) + 1
    let x := seq (2 * k + 1)
    refine ⟨x, ?_, ?_⟩
    · unfold diffSet F Feven
      have h1 : seq (idx x) = x := by rw [hidx]
      have h2 : ¬ (seq (idx x) = x ∧ idx x % 2 = 0) := by
        intro ⟨_, hmod⟩
        rw [hidx] at hmod
        omega
      rw [decide_eq_true h1, decide_eq_false h2]; rfl
    · intro hxL
      have hmem : idx x ∈ L.map idx := mem_map_of_mem idx hxL
      have hle : idx x ≤ listMax (L.map idx) := mem_list_le_max hmem
      rw [hidx] at hle
      omega
  have heq : ClassEq (ModES sat E Feven) (ModES sat E F) := by
    intro m
    constructor
    · rintro ⟨hE, ⟨L, hL⟩⟩
      refine ⟨hE, ?_⟩
      let k := listMax (L.map idx) + 1
      let x0 := seq (2 * k)
      have hx0Feven : Feven x0 = true := by
        unfold Feven
        have h1 : seq (idx x0) = x0 := by rw [hidx]
        have h2 : idx x0 % 2 = 0 := by rw [hidx]; omega
        exact decide_eq_true ⟨h1, h2⟩
      have hx0NotL : x0 ∉ L := by
        intro hxL
        have hle : idx x0 ≤ listMax (L.map idx) := mem_list_le_max (mem_map_of_mem idx hxL)
        rw [hidx] at hle
        omega
      have hsat0 : sat m (seq (2 * k)) := hL x0 hx0Feven hx0NotL
      refine ⟨(List.range (2 * k)).map seq, fun e heF hne => ?_⟩
      have hseqe : seq (idx e) = e := of_decide_eq_true heF
      have hge : 2 * k ≤ idx e := by
        if h : 2 * k ≤ idx e then exact h
        else
          exfalso
          apply hne
          rw [← hseqe]
          exact mem_map_of_mem seq ((mem_range_iff (idx e) (2 * k)).mpr (by omega))
      rw [← hseqe]
      exact upward_stable_le sat seq hup m hge hsat0
    · rintro ⟨hE, hF⟩
      exact ⟨hE, satCofinite_mono hsub hF⟩
  refine ⟨hsub, hinf, heq, ?_⟩
  intro hmin
  have ⟨_, ⟨L, hL⟩⟩ := hmin.2 E Feven (fun _ h => h) hsub heq
  obtain ⟨x, hxDiff, hnxL⟩ := hinf L
  unfold diffSet at hxDiff
  cases hFx : F x
  · simp [hFx] at hxDiff
  · cases hEv : Feven x
    · have hEv' := hL x hFx hnxL
      rw [hEv] at hEv'
      exact Bool.noConfusion hEv'
    · simp [hFx, hEv] at hxDiff

/-! ### Part 4: Concrete Witnesses in `FinSemigroup` -/

private theorem natFact_pos : ∀ n, 0 < natFact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

private theorem powSucc_add (S : FinSemigroup) (x : Fin S.size) (a : Nat) :
    ∀ b, S.powSucc x (a + b + 1) = S.mul (S.powSucc x a) (S.powSucc x b)
  | 0 => rfl
  | b + 1 => by
    change S.mul (S.powSucc x (a + b + 1)) x = S.mul (S.powSucc x a) (S.mul (S.powSucc x b) x)
    rw [powSucc_add S x a b, S.mul_assoc]

private theorem powSucc_mul_idemp (S : FinSemigroup) (x : Fin S.size) (a : Nat)
    (he : ∀ y, S.mul (S.powSucc x a) y = y) :
    ∀ k, S.powSucc x ((k + 1) * (a + 1) - 1) = S.powSucc x a
  | 0 => by simp
  | k + 1 => by
    have hidx : (k + 2) * (a + 1) - 1 = ((k + 1) * (a + 1) - 1) + a + 1 := by
      have hpos : 1 ≤ (k + 1) * (a + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos a)
      rw [Nat.succ_mul (k + 1) (a + 1)]
      omega
    rw [hidx, powSucc_add, powSucc_mul_idemp S x a he k, he]

private theorem eqGroup_upward_stable (S : FinSemigroup) (n : Nat)
    (h : sgSat S (SemigroupEq.eqGroup n)) :
    sgSat S (SemigroupEq.eqGroup (n + 1)) := by
  intro x y
  have h1 : ∀ z, S.mul (S.powSucc x (natFact (n + 1) - 1)) z = z := fun z => (h x z).1
  have hfact : natFact (n + 2) = (n + 2) * natFact (n + 1) := rfl
  have hpos : 1 ≤ natFact (n + 1) := natFact_pos (n + 1)
  have hpow : S.powSucc x (natFact (n + 2) - 1) = S.powSucc x (natFact (n + 1) - 1) := by
    rw [hfact]
    have hrewrite : (n + 2) * natFact (n + 1) - 1 =
        (n + 1 + 1) * ((natFact (n + 1) - 1) + 1) - 1 := by
      rw [Nat.sub_add_cancel hpos]
    rw [hrewrite]
    exact powSucc_mul_idemp S x (natFact (n + 1) - 1) h1 (n + 1)
  rw [hpow]
  exact h x y

private theorem sgZ2_powSucc_val (x : Fin sgZ2.size) :
    ∀ k, (sgZ2.powSucc x k).val = ((k + 1) * x.val) % 2
  | 0 => by change x.val = (1 * x.val) % 2; rw [Nat.one_mul, Nat.mod_eq_of_lt (show x.val < 2 from x.isLt)]
  | k + 1 => by
    change ((sgZ2.powSucc x k).val + x.val) % 2 = ((k + 2) * x.val) % 2
    rw [sgZ2_powSucc_val x k, Nat.mod_add_mod, ← Nat.succ_mul (k + 1) x.val]

private theorem natFact_even : ∀ n, natFact (n + 2) % 2 = 0
  | 0 => rfl
  | n + 1 => by
    change ((n + 3) * natFact (n + 2)) % 2 = 0
    rw [Nat.mul_mod, natFact_even n, Nat.mul_zero]

private theorem sgZ2_sat_eqGroup (n : Nat) (hn : 1 ≤ n) :
    sgSat sgZ2 (SemigroupEq.eqGroup n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro x y
  have hpos : 1 ≤ natFact (k + 2) := natFact_pos (k + 2)
  have hpow0 : sgZ2.powSucc x (natFact (k + 2) - 1) = ⟨0, by decide⟩ := by
    apply Fin.ext
    rw [sgZ2_powSucc_val, Nat.sub_add_cancel hpos, Nat.mul_mod, natFact_even k, Nat.zero_mul]
  change sgZ2.mul (sgZ2.powSucc x (natFact (k + 2) - 1)) y = y ∧
         sgZ2.mul y (sgZ2.powSucc x (natFact (k + 2) - 1)) = y
  rw [hpow0]
  constructor
  · apply Fin.ext; change (0 + y.val) % 2 = y.val; rw [Nat.zero_add, Nat.mod_eq_of_lt (show y.val < 2 from y.isLt)]
  · apply Fin.ext; change (y.val + 0) % 2 = y.val; rw [Nat.add_zero, Nat.mod_eq_of_lt (show y.val < 2 from y.isLt)]

private theorem sgL2_powSucc (x : Fin sgL2.size) : ∀ k, sgL2.powSucc x k = x
  | 0 => rfl
  | k + 1 => by
    change sgL2.mul (sgL2.powSucc x k) x = x
    exact sgL2_powSucc x k

private theorem sgL2_not_eqGroup (n : Nat) : ¬ sgSat sgL2 (SemigroupEq.eqGroup n) := by
  intro h
  have h01 : sgL2.mul (sgL2.powSucc ⟨0, by decide⟩ (natFact (n + 1) - 1)) ⟨1, by decide⟩ = ⟨1, by decide⟩ :=
    (h ⟨0, by decide⟩ ⟨1, by decide⟩).1
  rw [sgL2_powSucc] at h01
  exact Nat.noConfusion (congrArg Fin.val h01)

private theorem part4_witnesses :
    ModES sgSat eqSetComm emptySet sgZ2 ∧
    ¬ ModES sgSat eqSetComm emptySet sgL2 ∧
    IsMinimalES sgSat (ModES sgSat eqSetComm emptySet) eqSetComm emptySet ∧
    (∀ (S : FinSemigroup) (n : Nat),
      sgSat S (SemigroupEq.eqGroup n) → sgSat S (SemigroupEq.eqGroup (n + 1))) ∧
    ModES sgSat emptySet eqSetGroupSeq sgZ2 ∧
    ¬ ModES sgSat emptySet eqSetGroupSeq sgL2 ∧
    ¬ IsMinimalES sgSat (ModES sgSat emptySet eqSetGroupSeq) emptySet eqSetGroupSeq := by
  have hZ2comm : ModES sgSat eqSetComm emptySet sgZ2 := by
    refine ⟨fun e he => ?_, ⟨[], fun _ hx _ => Bool.noConfusion hx⟩⟩
    cases e with
    | eqComm =>
      intro x y
      apply Fin.ext
      simp [sgZ2, Nat.add_comm]
    | eqGroup _ => exact Bool.noConfusion he
  have hL2ncomm : ¬ ModES sgSat eqSetComm emptySet sgL2 := by
    rintro ⟨hE, _⟩
    have hcomm := hE SemigroupEq.eqComm rfl ⟨0, by decide⟩ ⟨1, by decide⟩
    exact Nat.noConfusion (congrArg Fin.val hcomm)
  have hMinComm : IsMinimalES sgSat (ModES sgSat eqSetComm emptySet) eqSetComm emptySet := by
    apply part2_finite_suff sgSat (ModES sgSat eqSetComm emptySet) eqSetComm emptySet
    · exact ⟨[], fun _ h => Bool.noConfusion h⟩
    · exact fun _ => Iff.rfl
    · intro e he
      cases e with
      | eqComm =>
        refine ⟨sgL2, hL2ncomm, fun x hx hne => ?_⟩
        cases x with
        | eqComm => exact absurd rfl hne
        | eqGroup _ => exact Bool.noConfusion hx
      | eqGroup _ => exact Bool.noConfusion he
  have hZ2grp : ModES sgSat emptySet eqSetGroupSeq sgZ2 := by
    refine ⟨fun _ h => Bool.noConfusion h, ⟨[SemigroupEq.eqGroup 0], fun e he hne => ?_⟩⟩
    cases e with
    | eqComm => exact Bool.noConfusion he
    | eqGroup n =>
      match n with
      | 0 => exact absurd List.mem_cons_self hne
      | k + 1 => exact sgZ2_sat_eqGroup (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hL2ngrp : ¬ ModES sgSat emptySet eqSetGroupSeq sgL2 := by
    rintro ⟨_, ⟨L, hL⟩⟩
    let idx : SemigroupEq → Nat
      | SemigroupEq.eqComm => 0
      | SemigroupEq.eqGroup n => n
    let n := listMax (L.map idx) + 1
    have hne : SemigroupEq.eqGroup n ∉ L := by
      intro hmem
      have hle : n ≤ listMax (L.map idx) := mem_list_le_max (mem_map_of_mem idx hmem)
      omega
    exact sgL2_not_eqGroup n (hL (SemigroupEq.eqGroup n) rfl hne)
  have hNotMinGrp : ¬ IsMinimalES sgSat (ModES sgSat emptySet eqSetGroupSeq) emptySet eqSetGroupSeq := by
    let idx : SemigroupEq → Nat
      | SemigroupEq.eqComm => 0
      | SemigroupEq.eqGroup n => n
    have hst := part3_steinberg_obstruction sgSat emptySet SemigroupEq.eqGroup idx
      (fun _ => rfl) eqGroup_upward_stable
    have hFeq : (fun e : SemigroupEq => decide (SemigroupEq.eqGroup (idx e) = e)) = eqSetGroupSeq := by
      funext e
      cases e <;> simp [idx, eqSetGroupSeq]
    rw [hFeq] at hst
    exact hst.2.2.2
  exact ⟨hZ2comm, hL2ncomm, hMinComm, eqGroup_upward_stable, hZ2grp, hL2ngrp, hNotMinGrp⟩

end OMA.P_mo_475599

theorem OMA.solution : type_of% @OMA.S_mo_475599.main :=
  ⟨@OMA.P_mo_475599.part1_finite_mod,
   @OMA.P_mo_475599.part1_finite_vacuous,
   @OMA.P_mo_475599.part2_finite_suff,
   @OMA.P_mo_475599.part2_necessity,
   @OMA.P_mo_475599.part3_steinberg_obstruction,
   OMA.P_mo_475599.part4_witnesses⟩
