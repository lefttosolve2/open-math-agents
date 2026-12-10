import OMAStatements.S_mo_208338

namespace OMA.S_mo_208338.Proof

open OMA.S_mo_208338

/-! ## Section 1: Basic BL-Algebra Lemmas -/

private theorem imp_eq_top_iff (L : BLAlgebra) (a b : L.carrier) :
    L.imp a b = L.top ↔ L.le a b := by
  constructor
  · intro h
    have h1 : L.le L.top (L.imp a b) := by rw [h]; exact L.le_refl L.top
    have h2 : L.le (L.mul L.top a) b := (L.residuation L.top a b).mpr h1
    rw [L.mul_comm, L.mul_top] at h2
    exact h2
  · intro h
    apply L.le_antisymm (L.le_top _)
    apply (L.residuation L.top a b).mp
    rw [L.mul_comm, L.mul_top]
    exact h

private theorem mul_le_right (L : BLAlgebra) (a b : L.carrier) :
    L.le (L.mul a b) b := by
  apply (L.residuation a b b).mpr
  have h : L.imp b b = L.top := (imp_eq_top_iff L b b).mpr (L.le_refl b)
  rw [h]
  exact L.le_top a

private theorem mul_le_left (L : BLAlgebra) (a b : L.carrier) :
    L.le (L.mul a b) a := by
  rw [L.mul_comm]
  exact mul_le_right L b a

private theorem mul_mono_left (L : BLAlgebra) {a b : L.carrier} (h : L.le a b) (c : L.carrier) :
    L.le (L.mul a c) (L.mul b c) := by
  apply (L.residuation a c (L.mul b c)).mpr
  exact L.le_trans h ((L.residuation b c (L.mul b c)).mp (L.le_refl _))

private theorem mul_mono_right (L : BLAlgebra) (c : L.carrier) {a b : L.carrier} (h : L.le a b) :
    L.le (L.mul c a) (L.mul c b) := by
  rw [L.mul_comm c a, L.mul_comm c b]
  exact mul_mono_left L h c

private theorem mul_join_distrib (L : BLAlgebra) (a b c : L.carrier) :
    L.mul a (L.join b c) = L.join (L.mul a b) (L.mul a c) := by
  apply L.le_antisymm
  · rw [L.mul_comm]
    apply (L.residuation (L.join b c) a _).mpr
    apply L.join_le
    · apply (L.residuation b a _).mp
      rw [L.mul_comm]
      exact L.le_join_left _ _
    · apply (L.residuation c a _).mp
      rw [L.mul_comm]
      exact L.le_join_right _ _
  · apply L.join_le
    · exact mul_mono_right L a (L.le_join_left b c)
    · exact mul_mono_right L a (L.le_join_right b c)

private theorem neg_top (L : BLAlgebra) : L.neg L.top = L.bot := by
  apply L.le_antisymm _ (L.bot_le _)
  have h := (L.residuation (L.imp L.top L.bot) L.top L.bot).mpr (L.le_refl _)
  rw [L.mul_top] at h
  exact h

private theorem neg_bot (L : BLAlgebra) : L.neg L.bot = L.top :=
  (imp_eq_top_iff L L.bot L.bot).mpr (L.le_refl L.bot)

private theorem neg_antimono (L : BLAlgebra) {a b : L.carrier} (h : L.le a b) :
    L.le (L.neg b) (L.neg a) := by
  apply (L.residuation (L.neg b) a L.bot).mp
  have h1 : L.le (L.mul (L.neg b) a) (L.mul (L.neg b) b) := mul_mono_right L (L.neg b) h
  have h2 : L.le (L.mul (L.neg b) b) L.bot := (L.residuation (L.neg b) b L.bot).mpr (L.le_refl _)
  exact L.le_trans h1 h2

private theorem mul_neg_eq_bot (L : BLAlgebra) (x : L.carrier) :
    L.mul x (L.neg x) = L.bot := by
  apply L.le_antisymm _ (L.bot_le _)
  rw [L.mul_comm]
  exact (L.residuation (L.neg x) x L.bot).mpr (L.le_refl _)

private theorem le_imp_imp_self (L : BLAlgebra) (a b : L.carrier) :
    L.le a (L.imp (L.imp a b) b) := by
  apply (L.residuation a (L.imp a b) b).mp
  rw [← L.divisibility]
  exact L.meet_le_right a b

private theorem join_eq_meet_imp (L : BLAlgebra) (a b : L.carrier) :
    L.join a b = L.meet (L.imp (L.imp a b) b) (L.imp (L.imp b a) a) := by
  apply L.le_antisymm
  · apply L.le_meet
    · apply L.join_le (le_imp_imp_self L a b)
      apply (L.residuation b (L.imp a b) b).mp
      exact mul_le_left L b (L.imp a b)
    · apply L.join_le
      · apply (L.residuation a (L.imp b a) a).mp
        exact mul_le_left L a (L.imp b a)
      · exact le_imp_imp_self L b a
  · let c := L.meet (L.imp (L.imp a b) b) (L.imp (L.imp b a) a)
    change L.le c (L.join a b)
    have h1 : c = L.mul c L.top := (L.mul_top c).symm
    rw [h1, ← L.prelinearity a b, mul_join_distrib]
    apply L.join_le
    · have hc1 : L.le (L.mul c (L.imp a b)) (L.mul (L.imp (L.imp a b) b) (L.imp a b)) :=
        mul_mono_left L (L.meet_le_left _ _) _
      have hc2 : L.le (L.mul (L.imp (L.imp a b) b) (L.imp a b)) b :=
        (L.residuation _ (L.imp a b) b).mpr (L.le_refl _)
      exact L.le_trans (L.le_trans hc1 hc2) (L.le_join_right a b)
    · have hc1 : L.le (L.mul c (L.imp b a)) (L.mul (L.imp (L.imp b a) a) (L.imp b a)) :=
        mul_mono_left L (L.meet_le_right _ _) _
      have hc2 : L.le (L.mul (L.imp (L.imp b a) a) (L.imp b a)) a :=
        (L.residuation _ (L.imp b a) a).mpr (L.le_refl _)
      exact L.le_trans (L.le_trans hc1 hc2) (L.le_join_left a b)

/-! ## Section 2: Formula Helpers (maxVar and agreement) -/

private def maxVar : BLForm → Nat
  | BLForm.var k => k + 1
  | BLForm.bot => 0
  | BLForm.mul φ ψ => Nat.max (maxVar φ) (maxVar ψ)
  | BLForm.imp φ ψ => Nat.max (maxVar φ) (maxVar ψ)

private theorem evalBL_agree (L : BLAlgebra) (v w : Nat → L.carrier) (φ : BLForm)
    (h : ∀ k, k < maxVar φ → v k = w k) :
    evalBL L v φ = evalBL L w φ := by
  induction φ with
  | var k => exact h k (Nat.lt_succ_self k)
  | bot => rfl
  | mul φ ψ ih1 ih2 =>
    simp only [evalBL]
    rw [ih1 (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))]
    rw [ih2 (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))]
  | imp φ ψ ih1 ih2 =>
    simp only [evalBL]
    rw [ih1 (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))]
    rw [ih2 (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))]

/-! ## Section 3: Part 1 — Compactness of ALL Finite BL-Algebras (König's Lemma) -/

private def extendFin {α : Type} {k : Nat} (p : Fin k → α) (a : α) : Fin (k + 1) → α :=
  fun i => if h : i.val < k then p ⟨i.val, h⟩ else a

private theorem extendFin_lt {α : Type} {k : Nat} (p : Fin k → α) (a : α) (i : Fin k) :
    extendFin p a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = p i := by
  unfold extendFin
  simp [i.isLt]

private theorem extendFin_last {α : Type} {k : Nat} (p : Fin k → α) (a : α) :
    extendFin p a ⟨k, Nat.lt_succ_self k⟩ = a := by
  unfold extendFin
  simp

private def GoodPartial (L : BLAlgebra) (Γ : BLForm → Prop) (φ : BLForm)
    (k : Nat) (p : Fin k → L.carrier) : Prop :=
  ∀ Δ : List BLForm, (∀ ψ, ψ ∈ Δ → Γ ψ) →
    ∃ v : Nat → L.carrier,
      (∀ i : Fin k, v i.val = p i) ∧
      (∀ ψ, ψ ∈ Δ → evalBL L v ψ = L.top) ∧
      evalBL L v φ ≠ L.top

private theorem collect_fin_lists {n : Nat} (Γ : BLForm → Prop) (f : Fin n → List BLForm)
    (hf : ∀ j : Fin n, ∀ ψ, ψ ∈ f j → Γ ψ) :
    ∃ Δ : List BLForm, (∀ ψ, ψ ∈ Δ → Γ ψ) ∧ ∀ j : Fin n, ∀ ψ, ψ ∈ f j → ψ ∈ Δ := by
  induction n with
  | zero => exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨Δ', hsub', hΔ'⟩ := ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (fun j => hf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    refine ⟨f ⟨n, Nat.lt_succ_self n⟩ ++ Δ', ?_, ?_⟩
    · intro ψ hψ
      rcases List.mem_append.mp hψ with h1 | h2
      · exact hf ⟨n, Nat.lt_succ_self n⟩ ψ h1
      · exact hsub' ψ h2
    · intro j ψ hψ
      rcases Decidable.em (j.val < n) with hlt | hge
      · exact List.mem_append_right _ (hΔ' ⟨j.val, hlt⟩ ψ hψ)
      · have hj : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        subst hj
        exact List.mem_append_left _ hψ

private theorem goodPartial_step (L : BLAlgebra) (n : Nat) (e : Fin n ≃ L.carrier)
    (Γ : BLForm → Prop) (φ : BLForm) (k : Nat) (p : Fin k → L.carrier)
    (hp : GoodPartial L Γ φ k p) :
    ∃ a : L.carrier, GoodPartial L Γ φ (k + 1) (extendFin p a) := by
  apply Classical.byContradiction
  intro hno
  have hbad : ∀ j : Fin n, ∃ Δ : List BLForm,
      (∀ ψ, ψ ∈ Δ → Γ ψ) ∧
      ∀ v : Nat → L.carrier,
        (∀ i : Fin (k + 1), v i.val = extendFin p (e j) i) →
        (∀ ψ, ψ ∈ Δ → evalBL L v ψ = L.top) →
        evalBL L v φ = L.top := by
    intro j
    have hnot : ¬ GoodPartial L Γ φ (k + 1) (extendFin p (e j)) := fun hg => hno ⟨e j, hg⟩
    unfold GoodPartial at hnot
    apply Classical.byContradiction
    intro hcontra
    apply hnot
    intro Δ hΔ
    apply Classical.byContradiction
    intro hnov
    apply hcontra
    refine ⟨Δ, hΔ, fun v hv hsat => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact hnov ⟨v, hv, hsat, hne⟩
  let fΔ : Fin n → List BLForm := fun j => Classical.choose (hbad j)
  have hfΔ_sub : ∀ j : Fin n, ∀ ψ, ψ ∈ fΔ j → Γ ψ := fun j => (Classical.choose_spec (hbad j)).1
  have hfΔ_ent : ∀ j : Fin n, ∀ v : Nat → L.carrier,
      (∀ i : Fin (k + 1), v i.val = extendFin p (e j) i) →
      (∀ ψ, ψ ∈ fΔ j → evalBL L v ψ = L.top) →
      evalBL L v φ = L.top := fun j => (Classical.choose_spec (hbad j)).2
  obtain ⟨Δall, hΔall_sub, hΔall_mem⟩ := collect_fin_lists Γ fΔ hfΔ_sub
  obtain ⟨v, hv_ext, hv_sat, hv_ne⟩ := hp Δall hΔall_sub
  let j0 : Fin n := e.symm (v k)
  have hj0 : e j0 = v k := e.apply_symm_apply (v k)
  have hv_ext' : ∀ i : Fin (k + 1), v i.val = extendFin p (e j0) i := by
    intro i
    rcases Decidable.em (i.val < k) with hlt | hge
    · have hi : i = ⟨i.val, Nat.lt_succ_of_lt hlt⟩ := rfl
      rw [hi, extendFin_lt p (e j0) ⟨i.val, hlt⟩]
      exact hv_ext ⟨i.val, hlt⟩
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      subst hi
      rw [extendFin_last, hj0]
  have hv_sat' : ∀ ψ, ψ ∈ fΔ j0 → evalBL L v ψ = L.top :=
    fun ψ hψ => hv_sat ψ (hΔall_mem j0 ψ hψ)
  exact hv_ne (hfΔ_ent j0 v hv_ext' hv_sat')

private theorem part1 :
    ∀ (L : BLAlgebra) (n : Nat), 1 ≤ n → (Fin n ≃ L.carrier) → IsCompactBL L := by
  intro L n _ e Γ φ hent
  apply Classical.byContradiction
  intro hno
  have hgood0 : GoodPartial L Γ φ 0 Fin.elim0 := by
    intro Δ hΔ
    have hne : ¬ EntailsBL L (fun ψ => ψ ∈ Δ) φ := fun h => hno ⟨Δ, hΔ, h⟩
    unfold EntailsBL at hne
    apply Classical.byContradiction
    intro hnov
    apply hne
    intro v hv
    apply Classical.byContradiction
    intro hphi
    exact hnov ⟨v, fun i => Fin.elim0 i, hv, hphi⟩
  -- Build coherent chain of good partial valuations
  let chain : ∀ k : Nat, { p : Fin k → L.carrier // GoodPartial L Γ φ k p } :=
    Nat.rec ⟨Fin.elim0, hgood0⟩ fun k prev =>
      let hex := goodPartial_step L n e Γ φ k prev.1 prev.2
      ⟨extendFin prev.1 (Classical.choose hex), Classical.choose_spec hex⟩
  have hchain_agree : ∀ (k m : Nat) (hkm : k ≤ m) (i : Fin k),
      (chain m).1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩ = (chain k).1 i := by
    intro k m hkm
    induction m with
    | zero =>
      intro i
      have hk : k = 0 := by omega
      subst hk
      exact Fin.elim0 i
    | succ m ih =>
      intro i
      rcases Decidable.em (k ≤ m) with hle | hgt
      · have hstep : (chain (m + 1)).1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩ =
            (chain m).1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ :=
          extendFin_lt (chain m).1 _ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
        rw [hstep, ih hle i]
      · have hmk : m + 1 = k := by omega
        subst hmk
        rfl
  let v : Nat → L.carrier := fun k => (chain (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  have hv_match : ∀ (K : Nat) (i : Fin K), v i.val = (chain K).1 i := by
    intro K i
    exact (hchain_agree (i.val + 1) K (Nat.succ_le_of_lt i.isLt) ⟨i.val, Nat.lt_succ_self i.val⟩).symm
  have hv_sat : ∀ ψ, Γ ψ → evalBL L v ψ = L.top := by
    intro ψ hψ
    let K := maxVar ψ
    obtain ⟨w, hw_ext, hw_sat, _⟩ := (chain K).2 [ψ] (fun x hx => by
      simp at hx; subst hx; exact hψ)
    have heq : evalBL L v ψ = evalBL L w ψ := by
      apply evalBL_agree L v w ψ
      intro k hk
      rw [hv_match K ⟨k, hk⟩, hw_ext ⟨k, hk⟩]
    rw [heq]
    exact hw_sat ψ (by simp)
  have hv_phi : evalBL L v φ ≠ L.top := by
    let K := maxVar φ
    obtain ⟨w, hw_ext, _, hw_ne⟩ := (chain K).2 [] (fun _ h => False.elim (List.not_mem_nil h))
    have heq : evalBL L v φ = evalBL L w φ := by
      apply evalBL_agree L v w φ
      intro k hk
      rw [hv_match K ⟨k, hk⟩, hw_ext ⟨k, hk⟩]
    rw [heq]
    exact hw_ne
  exact hv_phi (hent v hv_sat)

/-! ## Section 4: Part 2 — Compactness of ALL Nontrivial Boolean BL-Algebras -/

private theorem bool_embed_eval (L : BLAlgebra) (v : Nat → Bool) (φ : BLForm) :
    evalBL L (fun k => cond (v k) L.top L.bot) φ =
      cond (evalBL boolBL v φ) L.top L.bot := by
  induction φ with
  | var k => rfl
  | bot => rfl
  | mul φ ψ ih1 ih2 =>
    simp only [evalBL, ih1, ih2]
    cases evalBL boolBL v φ <;> cases evalBL boolBL v ψ <;> dsimp only [boolBL, cond]
    · exact L.le_antisymm (mul_le_left L L.bot L.bot) (L.bot_le _)
    · exact L.le_antisymm (mul_le_left L L.bot L.top) (L.bot_le _)
    · exact L.le_antisymm (mul_le_right L L.top L.bot) (L.bot_le _)
    · exact L.mul_top L.top
  | imp φ ψ ih1 ih2 =>
    simp only [evalBL, ih1, ih2]
    cases evalBL boolBL v φ <;> cases evalBL boolBL v ψ <;> dsimp only [boolBL, cond]
    · exact (imp_eq_top_iff L L.bot L.bot).mpr (L.le_refl _)
    · exact (imp_eq_top_iff L L.bot L.top).mpr (L.bot_le _)
    · exact neg_top L
    · exact (imp_eq_top_iff L L.top L.top).mpr (L.le_refl _)

private theorem entails_to_boolBL (L : BLAlgebra) (hnt : L.bot ≠ L.top)
    (Γ : BLForm → Prop) (φ : BLForm) (h : EntailsBL L Γ φ) :
    EntailsBL boolBL Γ φ := by
  intro v hv
  let vB : Nat → Bool := v
  let vL : Nat → L.carrier := fun k => cond (vB k) L.top L.bot
  have hvL : ∀ ψ, Γ ψ → evalBL L vL ψ = L.top := by
    intro ψ hψ
    have he := bool_embed_eval L vB ψ
    have htv : evalBL boolBL vB ψ = true := hv ψ hψ
    rw [htv] at he
    exact he
  have hphi : evalBL L vL φ = L.top := h vL hvL
  have he := bool_embed_eval L vB φ
  rw [he] at hphi
  cases hval : evalBL boolBL vB φ with
  | true => rfl
  | false =>
    rw [hval] at hphi
    exact False.elim (hnt hphi)

private theorem booleanBL_mul_self (L : BLAlgebra) (hB : IsBooleanBL L) (x : L.carrier) :
    L.mul x x = x := by
  calc L.mul x x
      = L.join (L.mul x x) L.bot :=
          L.le_antisymm (L.le_join_left _ _) (L.join_le (L.le_refl _) (L.bot_le _))
    _ = L.join (L.mul x x) (L.mul x (L.neg x)) := by rw [mul_neg_eq_bot]
    _ = L.mul x (L.join x (L.neg x)) := (mul_join_distrib L x x (L.neg x)).symm
    _ = L.mul x L.top := by rw [hB x]
    _ = x := L.mul_top x

private theorem booleanBL_mul_eq_meet (L : BLAlgebra) (hB : IsBooleanBL L) (x y : L.carrier) :
    L.mul x y = L.meet x y := by
  apply L.le_antisymm
  · exact L.le_meet (mul_le_left L x y) (mul_le_right L x y)
  · have h1 := booleanBL_mul_self L hB (L.meet x y)
    rw [← h1]
    exact L.le_trans (mul_mono_left L (L.meet_le_left x y) _) (mul_mono_right L x (L.meet_le_right x y))

private theorem booleanBL_neg_neg (L : BLAlgebra) (hB : IsBooleanBL L) (x : L.carrier) :
    L.neg (L.neg x) = x := by
  apply L.le_antisymm
  · have h1 : L.neg (L.neg x) = L.mul (L.neg (L.neg x)) L.top := (L.mul_top _).symm
    rw [h1, ← hB x, mul_join_distrib]
    apply L.join_le (mul_le_right L _ x)
    rw [L.mul_comm, mul_neg_eq_bot]
    exact L.bot_le x
  · apply (L.residuation x (L.neg x) L.bot).mp
    rw [mul_neg_eq_bot]
    exact L.le_refl _

private theorem booleanBL_imp_eq_join (L : BLAlgebra) (hB : IsBooleanBL L) (x y : L.carrier) :
    L.imp x y = L.join (L.neg x) y := by
  apply L.le_antisymm
  · have h1 : L.imp x y = L.mul (L.imp x y) L.top := (L.mul_top _).symm
    rw [h1, ← hB x, mul_join_distrib]
    apply L.join_le
    · exact L.le_trans ((L.residuation (L.imp x y) x y).mpr (L.le_refl _)) (L.le_join_right _ _)
    · exact L.le_trans (mul_le_right L _ _) (L.le_join_left _ _)
  · apply (L.residuation (L.join (L.neg x) y) x y).mp
    rw [L.mul_comm, mul_join_distrib, mul_neg_eq_bot]
    exact L.join_le (L.bot_le y) (mul_le_right L x y)

private theorem booleanBL_neg_mul (L : BLAlgebra) (hB : IsBooleanBL L) (x y : L.carrier) :
    L.neg (L.mul x y) = L.join (L.neg x) (L.neg y) := by
  apply L.le_antisymm
  · have h1 : L.neg (L.mul x y) = L.mul (L.neg (L.mul x y)) L.top := (L.mul_top _).symm
    rw [h1, ← hB x, mul_join_distrib]
    apply L.join_le
    · have h2 : L.mul (L.neg (L.mul x y)) x = L.mul (L.mul (L.neg (L.mul x y)) x) L.top :=
        (L.mul_top _).symm
      rw [h2, ← hB y, mul_join_distrib]
      apply L.join_le
      · rw [L.mul_assoc, L.mul_comm (L.neg (L.mul x y)), mul_neg_eq_bot]
        exact L.bot_le _
      · exact L.le_trans (mul_le_right L _ _) (L.le_join_right _ _)
    · exact L.le_trans (mul_le_right L _ _) (L.le_join_left _ _)
  · apply L.join_le
    · exact neg_antimono L (mul_le_left L x y)
    · exact neg_antimono L (mul_le_right L x y)

private theorem booleanBL_neg_join (L : BLAlgebra) (hB : IsBooleanBL L) (x y : L.carrier) :
    L.neg (L.join x y) = L.mul (L.neg x) (L.neg y) := by
  rw [booleanBL_mul_eq_meet L hB]
  apply L.le_antisymm
  · exact L.le_meet (neg_antimono L (L.le_join_left x y)) (neg_antimono L (L.le_join_right x y))
  · apply (L.residuation (L.meet (L.neg x) (L.neg y)) (L.join x y) L.bot).mp
    rw [mul_join_distrib]
    apply L.join_le
    · have h1 := mul_mono_left L (L.meet_le_left (L.neg x) (L.neg y)) x
      rw [L.mul_comm (L.neg x) x, mul_neg_eq_bot] at h1
      exact h1
    · have h1 := mul_mono_left L (L.meet_le_right (L.neg x) (L.neg y)) y
      rw [L.mul_comm (L.neg y) y, mul_neg_eq_bot] at h1
      exact h1

/-- Stone atom for a partial Boolean assignment `σ : Nat → Bool` on variables `< k`. -/
private def stoneAtom (L : BLAlgebra) (v : Nat → L.carrier) (σ : Nat → Bool) : Nat → L.carrier
  | 0 => L.top
  | k + 1 => L.mul (stoneAtom L v σ k) (if σ k then v k else L.neg (v k))

private theorem stoneAtom_le_var (L : BLAlgebra) (v : Nat → L.carrier) (σ : Nat → Bool)
    (k j : Nat) (hjk : j < k) :
    L.le (stoneAtom L v σ k) (if σ j then v j else L.neg (v j)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Decidable.em (j < k) with hlt | hge
    · exact L.le_trans (mul_le_left L _ _) (ih hlt)
    · have hj : j = k := by omega
      subst hj
      exact mul_le_right L _ _

private theorem stoneAtom_eval (L : BLAlgebra) (hB : IsBooleanBL L)
    (v : Nat → L.carrier) (σ : Nat → Bool) (K : Nat) (φ : BLForm) (hK : maxVar φ ≤ K) :
    L.le (stoneAtom L v σ K)
      (cond (evalBL boolBL σ φ) (evalBL L v φ) (L.neg (evalBL L v φ))) := by
  induction φ with
  | var j =>
    have hv := stoneAtom_le_var L v σ K j hK
    cases hσ : σ j <;> simp [hσ, evalBL, cond] at hv ⊢ <;> exact hv
  | bot =>
    simp only [evalBL, boolBL, cond, neg_bot]
    exact L.le_top _
  | mul φ ψ ih1 ih2 =>
    have h1 := ih1 (Nat.le_trans (Nat.le_max_left _ _) hK)
    have h2 := ih2 (Nat.le_trans (Nat.le_max_right _ _) hK)
    simp only [evalBL]
    cases hφ : evalBL boolBL σ φ <;> cases hψ : evalBL boolBL σ ψ <;> dsimp only [boolBL]
    · rw [hφ] at h1; simp only [cond, Bool.and_false] at h1 ⊢
      rw [booleanBL_neg_mul L hB]
      exact L.le_trans h1 (L.le_join_left _ _)
    · rw [hφ] at h1; simp only [cond, Bool.false_and] at h1 ⊢
      rw [booleanBL_neg_mul L hB]
      exact L.le_trans h1 (L.le_join_left _ _)
    · rw [hψ] at h2; simp only [cond, Bool.and_false] at h2 ⊢
      rw [booleanBL_neg_mul L hB]
      exact L.le_trans h2 (L.le_join_right _ _)
    · rw [hφ] at h1; rw [hψ] at h2; simp only [cond, Bool.and_self] at h1 h2 ⊢
      rw [booleanBL_mul_eq_meet L hB]
      exact L.le_meet h1 h2
  | imp φ ψ ih1 ih2 =>
    have h1 := ih1 (Nat.le_trans (Nat.le_max_left _ _) hK)
    have h2 := ih2 (Nat.le_trans (Nat.le_max_right _ _) hK)
    simp only [evalBL]
    cases hφ : evalBL boolBL σ φ <;> cases hψ : evalBL boolBL σ ψ <;> dsimp only [boolBL]
    · rw [hφ] at h1; simp only [cond, Bool.not_false, Bool.true_or] at h1 ⊢
      rw [booleanBL_imp_eq_join L hB]
      exact L.le_trans h1 (L.le_join_left _ _)
    · rw [hφ] at h1; simp only [cond, Bool.not_false, Bool.true_or] at h1 ⊢
      rw [booleanBL_imp_eq_join L hB]
      exact L.le_trans h1 (L.le_join_left _ _)
    · rw [hφ] at h1; rw [hψ] at h2
      simp only [cond, Bool.not_true, Bool.false_or] at h1 h2 ⊢
      rw [booleanBL_imp_eq_join L hB, booleanBL_neg_join L hB, booleanBL_neg_neg L hB,
          booleanBL_mul_eq_meet L hB]
      exact L.le_meet h1 h2
    · rw [hψ] at h2; simp only [cond, Bool.not_true, Bool.false_or] at h2 ⊢
      rw [booleanBL_imp_eq_join L hB]
      exact L.le_trans h2 (L.le_join_right _ _)

private theorem stone_partition_le (L : BLAlgebra) (hB : IsBooleanBL L)
    (v : Nat → L.carrier) (t : L.carrier) :
    ∀ K : Nat, (∀ σ : Nat → Bool, L.le (stoneAtom L v σ K) t) → L.le L.top t := by
  intro K
  induction K with
  | zero =>
    intro h
    exact h (fun _ => false)
  | succ K ih =>
    intro h
    apply ih
    intro σ
    let σT : Nat → Bool := fun j => if j = K then true else σ j
    let σF : Nat → Bool := fun j => if j = K then false else σ j
    have haT : stoneAtom L v σT K = stoneAtom L v σ K := by
      have aux : ∀ m : Nat, m ≤ K → stoneAtom L v σT m = stoneAtom L v σ m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [stoneAtom]
          rw [ihm (Nat.le_of_succ_le hm)]
          have hne : m ≠ K := by omega
          simp [σT, hne]
      exact aux K (Nat.le_refl K)
    have haF : stoneAtom L v σF K = stoneAtom L v σ K := by
      have aux : ∀ m : Nat, m ≤ K → stoneAtom L v σF m = stoneAtom L v σ m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [stoneAtom]
          rw [ihm (Nat.le_of_succ_le hm)]
          have hne : m ≠ K := by omega
          simp [σF, hne]
      exact aux K (Nat.le_refl K)
    have hT := h σT
    have hF := h σF
    simp only [stoneAtom, haT, haF, σT, σF, ↓reduceIte, Bool.false_eq_true] at hT hF
    have htop : stoneAtom L v σ K = L.mul (stoneAtom L v σ K) L.top := (L.mul_top _).symm
    rw [htop, ← hB (v K), mul_join_distrib]
    exact L.join_le hT hF

private def listMaxVar : List BLForm → Nat
  | [] => 0
  | ψ :: rest => Nat.max (maxVar ψ) (listMaxVar rest)

private theorem mem_le_listMaxVar {ψ : BLForm} {Δ : List BLForm} (h : ψ ∈ Δ) :
    maxVar ψ ≤ listMaxVar Δ := by
  induction Δ with
  | nil => cases h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

private theorem boolBL_finite_entails_to_booleanBL (L : BLAlgebra) (hB : IsBooleanBL L)
    (Δ : List BLForm) (φ : BLForm)
    (h : EntailsBL boolBL (fun ψ => ψ ∈ Δ) φ) :
    EntailsBL L (fun ψ => ψ ∈ Δ) φ := by
  intro v hv
  let K := Nat.max (maxVar φ) (listMaxVar Δ)
  apply L.le_antisymm (L.le_top _)
  apply stone_partition_le L hB v (evalBL L v φ) K
  intro σ
  rcases Classical.em (∀ ψ, ψ ∈ Δ → evalBL boolBL σ ψ = true) with hall | hnot
  · have hphi : evalBL boolBL σ φ = true := h σ hall
    have ha := stoneAtom_eval L hB v σ K φ (Nat.le_max_left _ _)
    rw [hphi] at ha
    exact ha
  · have hex : ∃ ψ, ψ ∈ Δ ∧ evalBL boolBL σ ψ = false := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      intro ψ hψ
      cases hval : evalBL boolBL σ ψ with
      | true => rfl
      | false => exact False.elim (hno ⟨ψ, hψ, hval⟩)
    obtain ⟨ψ, hψ_mem, hψ_false⟩ := hex
    have ha := stoneAtom_eval L hB v σ K ψ
      (Nat.le_trans (mem_le_listMaxVar hψ_mem) (Nat.le_max_right _ _))
    rw [hψ_false] at ha
    dsimp only [cond] at ha
    rw [hv ψ hψ_mem, neg_top L] at ha
    exact L.le_trans ha (L.bot_le _)

private def boolFin2Equiv : Fin 2 ≃ boolBL.carrier where
  toFun := fun i => if i.val = 0 then false else true
  invFun := fun b => cond b ⟨1, by decide⟩ ⟨0, by decide⟩
  left_inv := fun i => by
    rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  right_inv := fun b => by cases b <;> rfl

private theorem part2 :
    ∀ (L : BLAlgebra),
      L.bot ≠ L.top →
      IsBooleanBL L →
      (∀ Γ φ, EntailsBL L Γ φ ↔ EntailsBL boolBL Γ φ) ∧ IsCompactBL L := by
  intro L hnt hB
  have hbool_compact : IsCompactBL boolBL := part1 boolBL 2 (by decide) boolFin2Equiv
  have hiff : ∀ Γ φ, EntailsBL L Γ φ ↔ EntailsBL boolBL Γ φ := by
    intro Γ φ
    constructor
    · exact entails_to_boolBL L hnt Γ φ
    · intro hbool
      obtain ⟨Δ, hΔ_sub, hΔ_bool⟩ := hbool_compact Γ φ hbool
      have hΔ_L := boolBL_finite_entails_to_booleanBL L hB Δ φ hΔ_bool
      intro v hv
      exact hΔ_L v (fun ψ hψ => hv ψ (hΔ_sub ψ hψ))
  refine ⟨hiff, fun Γ φ hent => ?_⟩
  have hbool := (hiff Γ φ).mp hent
  obtain ⟨Δ, hΔ_sub, hΔ_bool⟩ := hbool_compact Γ φ hbool
  exact ⟨Δ, hΔ_sub, boolBL_finite_entails_to_booleanBL L hB Δ φ hΔ_bool⟩

/-! ## Section 5: Part 3 — Well-Founded Infinite Gödel BL-Chains Fail Compactness -/

private theorem godel_linear_imp_gt (L : BLAlgebra) (hG : IsGodelBL L) (hLin : IsLinearBL L)
    {a b : L.carrier} (hba : L.le b a) (hne : b ≠ a) :
    L.imp a b = b := by
  apply L.le_antisymm
  · rcases hLin a (L.imp a b) with hab | hba'
    · have h1 : L.le (L.mul a a) (L.mul a (L.imp a b)) := mul_mono_right L a hab
      rw [hG a, ← L.divisibility] at h1
      have h2 := L.le_trans h1 (L.meet_le_right a b)
      exact False.elim (hne (L.le_antisymm hba h2))
    · have h1 : L.le (L.mul (L.imp a b) (L.imp a b)) (L.mul (L.imp a b) a) :=
        mul_mono_right L (L.imp a b) hba'
      rw [hG (L.imp a b)] at h1
      exact L.le_trans h1 ((L.residuation (L.imp a b) a b).mpr (L.le_refl _))
  · apply (L.residuation b a b).mp
    exact mul_le_left L b a

private def godelStep1 (n : Nat) : BLForm :=
  BLForm.imp (BLForm.var (n + 1)) (BLForm.var n)

private def godelStep2 (n : Nat) : BLForm :=
  BLForm.imp (BLForm.imp (BLForm.var n) (BLForm.var (n + 1))) (BLForm.var (n + 1))

private def godelDescTheory (ψ : BLForm) : Prop :=
  ∃ n : Nat, ψ = godelStep1 n ∨ ψ = godelStep2 n

private theorem part3_general :
    ∀ (L : BLAlgebra),
      IsGodelBL L → IsLinearBL L → NoInfDescBelowTop L → HasArbLongDescBelowTop L →
      ¬ IsCompactBL L := by
  intro L hG hLin hNoInf hArb hComp
  have hent : EntailsBL L godelDescTheory (BLForm.var 0) := by
    intro v hv
    apply Classical.byContradiction
    intro hv0
    have hle : ∀ n : Nat, L.le (v (n + 1)) (v n) := by
      intro n
      have h1 := hv (godelStep1 n) ⟨n, Or.inl rfl⟩
      exact (imp_eq_top_iff L (v (n + 1)) (v n)).mp h1
    have hne_top : ∀ n : Nat, v n ≠ L.top := by
      intro n
      induction n with
      | zero => exact hv0
      | succ n ih =>
        intro htop
        apply ih
        apply L.le_antisymm (L.le_top _)
        rw [← htop]
        exact hle n
    have hstrict : ∀ n : Nat, L.le (v (n + 1)) (v n) ∧ v (n + 1) ≠ v n := by
      intro n
      refine ⟨hle n, fun heq => ?_⟩
      have h2 := hv (godelStep2 n) ⟨n, Or.inr rfl⟩
      simp only [godelStep2, evalBL] at h2
      have himp : L.imp (v n) (v (n + 1)) = L.top :=
        (imp_eq_top_iff L _ _).mpr (by rw [heq]; exact L.le_refl _)
      rw [himp] at h2
      have htop : L.le L.top (v (n + 1)) := (imp_eq_top_iff L _ _).mp h2
      exact hne_top (n + 1) (L.le_antisymm (L.le_top _) htop)
    exact hNoInf v hv0 hstrict
  obtain ⟨Δ, hΔ_sub, hΔ_ent⟩ := hComp godelDescTheory (BLForm.var 0) hent
  let N := listMaxVar Δ
  obtain ⟨f, hf0, hfle, hfstrict⟩ := hArb N
  have hsat : ∀ ψ, ψ ∈ Δ → evalBL L f ψ = L.top := by
    intro ψ hψ
    have hmax : maxVar ψ ≤ N := mem_le_listMaxVar hψ
    obtain ⟨n, rfl | rfl⟩ := hΔ_sub ψ hψ
    · simp only [godelStep1, evalBL]
      exact (imp_eq_top_iff L _ _).mpr (hfle n)
    · have hn : n < N := by
        have h2 : n + 2 ≤ maxVar (godelStep2 n) := Nat.le_max_right _ _
        omega
      simp only [godelStep2, evalBL]
      rw [godel_linear_imp_gt L hG hLin (hfle n) (hfstrict n hn)]
      exact (imp_eq_top_iff L _ _).mpr (L.le_refl _)
  exact hf0 (hΔ_ent f hsat)

/-- Concrete infinite well-founded Gödel BL-chain `G_ω = Option Nat` (`some n < none = top`). -/
private def optLe : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

private def optMeet : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

private def optJoin : Option Nat → Option Nat → Option Nat
  | none, _ => none
  | _, none => none
  | some a, some b => some (Nat.max a b)

private def optImp : Option Nat → Option Nat → Option Nat
  | _, none => none
  | none, some b => some b
  | some a, some b => if a ≤ b then none else some b

private def godelOmegaBL : BLAlgebra where
  carrier := Option Nat
  le := optLe
  meet := optMeet
  join := optJoin
  mul := optMeet
  imp := optImp
  bot := some 0
  top := none
  le_refl := fun x => by cases x <;> simp [optLe]
  le_trans := fun {x y z} h1 h2 => by
    cases x <;> cases y <;> cases z <;> simp [optLe] at h1 h2 ⊢; omega
  le_antisymm := fun {x y} h1 h2 => by
    cases x <;> cases y <;> simp [optLe] at h1 h2 ⊢; omega
  bot_le := fun x => by cases x <;> simp [optLe]
  le_top := fun x => by cases x <;> simp [optLe]
  meet_le_left := fun x y => by
    cases x <;> cases y <;> simp [optMeet, optLe]; exact Nat.min_le_left _ _
  meet_le_right := fun x y => by
    cases x <;> cases y <;> simp [optMeet, optLe]; exact Nat.min_le_right _ _
  le_meet := fun {x y z} h1 h2 => by
    cases x <;> cases y <;> cases z <;> simp [optMeet, optLe] at h1 h2 ⊢
    · exact h2
    · exact h1
    · exact Nat.le_min.mpr ⟨h1, h2⟩
  le_join_left := fun x y => by
    cases x <;> cases y <;> simp [optJoin, optLe]; exact Nat.le_max_left _ _
  le_join_right := fun x y => by
    cases x <;> cases y <;> simp [optJoin, optLe]; exact Nat.le_max_right _ _
  join_le := fun {x y z} h1 h2 => by
    cases x <;> cases y <;> cases z <;> simp [optJoin, optLe] at h1 h2 ⊢
    exact Nat.max_le.mpr ⟨h1, h2⟩
  mul_assoc := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [optMeet, Nat.min_assoc]
  mul_comm := fun x y => by
    cases x <;> cases y <;> simp [optMeet, Nat.min_comm]
  mul_top := fun x => by cases x <;> rfl
  residuation := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [optMeet, optImp, optLe]
    · rename_i a b
      by_cases h : a ≤ b <;> simp [h]
    · rename_i a b c
      by_cases h1 : b ≤ c <;> by_cases h2 : a ≤ b <;> simp [h1, h2, Nat.min_def] <;> omega
  divisibility := fun x y => by
    cases x <;> cases y <;> simp [optMeet, optImp]
    rename_i a b
    by_cases h : a ≤ b <;> simp [h, Nat.min_def]
  prelinearity := fun x y => by
    cases x <;> cases y <;> simp [optJoin, optImp]
    rename_i a b
    rcases Decidable.em (a ≤ b) with h1 | h1
    · simp [h1]
    · have h2 : b ≤ a := by omega
      simp [h1, h2]

private theorem part3_witness :
    ∃ L : BLAlgebra,
      IsGodelBL L ∧ IsLinearBL L ∧ NoInfDescBelowTop L ∧ HasArbLongDescBelowTop L ∧
      ¬ IsCompactBL L := by
  have hG : IsGodelBL godelOmegaBL := fun x => by
    cases x <;> simp [godelOmegaBL, optMeet]
  have hLin : IsLinearBL godelOmegaBL := fun x y => by
    cases x <;> cases y <;> simp [godelOmegaBL, optLe]; omega
  have hNoInf : NoInfDescBelowTop godelOmegaBL := by
    intro f hf0 hdesc
    have haux : ∀ m : Nat, ∀ g : Nat → Option Nat,
        g 0 = some m →
        (∀ n, optLe (g (n + 1)) (g n) ∧ g (n + 1) ≠ g n) → False := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro g hg0 hgdesc
        obtain ⟨hle, hne⟩ := hgdesc 0
        rw [hg0] at hle hne
        cases hg1 : g 1 with
        | none => rw [hg1] at hle; exact hle
        | some k =>
          rw [hg1] at hle hne
          have hlt : k < m := by
            have : k ≤ m := hle
            have : k ≠ m := fun h => hne (congrArg some h)
            omega
          exact ih k hlt (fun n => g (n + 1)) hg1 (fun n => hgdesc (n + 1))
    cases h0 : f 0 with
    | none => exact hf0 h0
    | some m => exact haux m f h0 hdesc
  have hArb : HasArbLongDescBelowTop godelOmegaBL := by
    intro N
    refine ⟨fun k => some (N - k), (fun h => by cases h), fun k => ?_, fun k hk => ?_⟩
    · show N - (k + 1) ≤ N - k; omega
    · intro h; injection h with h'; omega
  exact ⟨godelOmegaBL, hG, hLin, hNoInf, hArb, part3_general godelOmegaBL hG hLin hNoInf hArb⟩

/-! ## Section 6: Part 4 — Archimedean MV & Product BL-Algebras Fail Compactness -/

private def formNeg (φ : BLForm) : BLForm := BLForm.imp φ BLForm.bot

private def formOplus (φ ψ : BLForm) : BLForm :=
  formNeg (BLForm.mul (formNeg φ) (formNeg ψ))

private def formIterOplus : Nat → BLForm → BLForm
  | 0, _ => BLForm.bot
  | n + 1, φ => formOplus φ (formIterOplus n φ)

private theorem eval_formIterOplus (L : BLAlgebra) (v : Nat → L.carrier) (n : Nat) (φ : BLForm) :
    evalBL L v (formIterOplus n φ) = L.iterOplus n (evalBL L v φ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [formIterOplus, formOplus, formNeg, evalBL, BLAlgebra.iterOplus, BLAlgebra.oplus,
      BLAlgebra.neg, ih]

private def mvTheory (ψ : BLForm) : Prop :=
  ∃ n : Nat, ψ = BLForm.imp (BLForm.var 0) (formNeg (formIterOplus n (BLForm.var 0)))

private theorem iterOplus_mono_steps (L : BLAlgebra) (hInv : IsInvolutiveBL L) (x : L.carrier) :
    ∀ {k m : Nat}, k ≤ m → L.le (L.iterOplus k x) (L.iterOplus m x) := by
  intro k m hkm
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    exact L.le_refl _
  | succ m ih =>
    rcases Decidable.em (k ≤ m) with hle | hgt
    · have hstep : L.le (L.iterOplus m x) (L.iterOplus (m + 1) x) := by
        have h1 := neg_antimono L (mul_le_right L (L.neg x) (L.neg (L.iterOplus m x)))
        rw [hInv] at h1
        exact h1
      exact L.le_trans (ih hle) hstep
    · have hk : k = m + 1 := by omega
      subst hk
      exact L.le_refl _

private theorem part4_mv_general :
    ∀ (L : BLAlgebra),
      IsInvolutiveBL L → IsArchimedeanMV L → HasArbSmallMV L → ¬ IsCompactBL L := by
  intro L hInv hArch hSmall hComp
  have hent : EntailsBL L mvTheory (formNeg (BLForm.var 0)) := by
    intro v hv
    have hv0 : v 0 = L.bot := by
      apply Classical.byContradiction
      intro hne
      obtain ⟨n, hn⟩ := hArch (v 0) hne
      have h1 := hv _ ⟨n, rfl⟩
      simp only [formNeg, evalBL, eval_formIterOplus] at h1
      have h2 : L.le (v 0) (L.neg (L.iterOplus n (v 0))) := (imp_eq_top_iff L _ _).mp h1
      rw [hn, neg_top L] at h2
      exact hne (L.le_antisymm h2 (L.bot_le _))
    simp only [formNeg, evalBL, hv0]
    exact neg_bot L
  obtain ⟨Δ, hΔ_sub, hΔ_ent⟩ := hComp mvTheory (formNeg (BLForm.var 0)) hent
  -- Extract a bound N >= all indices n occurring in Δ
  have hbound : ∃ N : Nat, ∀ ψ, ψ ∈ Δ → ∃ n, n ≤ N ∧
      ψ = BLForm.imp (BLForm.var 0) (formNeg (formIterOplus n (BLForm.var 0))) := by
    clear hΔ_ent
    induction Δ with
    | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons a rest ih =>
      obtain ⟨na, hna⟩ := hΔ_sub a (List.mem_cons_self)
      obtain ⟨N', hN'⟩ := ih (fun ψ hψ => hΔ_sub ψ (List.mem_cons_of_mem a hψ))
      refine ⟨Nat.max na N', fun ψ hψ => ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact ⟨na, Nat.le_max_left _ _, hna⟩
      · obtain ⟨n, hn, heq⟩ := hN' ψ hrest
        exact ⟨n, Nat.le_trans hn (Nat.le_max_right _ _), heq⟩
  obtain ⟨N, hN⟩ := hbound
  obtain ⟨x, hx_ne, hx_le⟩ := hSmall N
  let v : Nat → L.carrier := fun _ => x
  have hsat : ∀ ψ, ψ ∈ Δ → evalBL L v ψ = L.top := by
    intro ψ hψ
    obtain ⟨n, hn, rfl⟩ := hN ψ hψ
    simp only [formNeg, evalBL, eval_formIterOplus, v]
    apply (imp_eq_top_iff L _ _).mpr
    exact L.le_trans hx_le (neg_antimono L (iterOplus_mono_steps L hInv x hn))
  have hphi := hΔ_ent v hsat
  simp only [formNeg, evalBL, v] at hphi
  have hbot : x = L.bot := by
    rw [← hInv x]
    show L.neg (L.imp x L.bot) = L.bot
    rw [hphi]
    exact neg_top L
  exact hx_ne hbot

private def formTop : BLForm := BLForm.imp BLForm.bot BLForm.bot

private def formMeet (φ ψ : BLForm) : BLForm := BLForm.mul φ (BLForm.imp φ ψ)

private def formJoin (φ ψ : BLForm) : BLForm :=
  formMeet (BLForm.imp (BLForm.imp φ ψ) ψ) (BLForm.imp (BLForm.imp ψ φ) φ)

private def formIterMul : Nat → BLForm → BLForm
  | 0, _ => formTop
  | n + 1, φ => BLForm.mul φ (formIterMul n φ)

private theorem eval_formIterMul (L : BLAlgebra) (v : Nat → L.carrier) (n : Nat) (φ : BLForm) :
    evalBL L v (formIterMul n φ) = L.iterMul n (evalBL L v φ) := by
  induction n with
  | zero =>
    simp only [formIterMul, formTop, evalBL, BLAlgebra.iterMul]
    exact (imp_eq_top_iff L L.bot L.bot).mpr (L.le_refl _)
  | succ n ih =>
    simp only [formIterMul, evalBL, BLAlgebra.iterMul, ih]

private theorem eval_formJoin (L : BLAlgebra) (v : Nat → L.carrier) (φ ψ : BLForm) :
    evalBL L v (formJoin φ ψ) = L.join (evalBL L v φ) (evalBL L v ψ) := by
  simp only [formJoin, formMeet, evalBL, ← L.divisibility]
  exact (join_eq_meet_imp L (evalBL L v φ) (evalBL L v ψ)).symm

private def prodTheory (ψ : BLForm) : Prop :=
  ∃ n : Nat, ψ = BLForm.imp (BLForm.var 1) (formIterMul n (BLForm.var 0))

private theorem iterMul_antimono_steps (L : BLAlgebra) (x : L.carrier) :
    ∀ {k m : Nat}, k ≤ m → L.le (L.iterMul m x) (L.iterMul k x) := by
  intro k m hkm
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    exact L.le_refl _
  | succ m ih =>
    rcases Decidable.em (k ≤ m) with hle | hgt
    · exact L.le_trans (mul_le_right L x (L.iterMul m x)) (ih hle)
    · have hk : k = m + 1 := by omega
      subst hk
      exact L.le_refl _

private theorem part4_prod_general :
    ∀ (L : BLAlgebra),
      IsArchimedeanProd L → HasNonNilpSubTop L → ¬ IsCompactBL L := by
  intro L hArch hNonNilp hComp
  let goal := formJoin (BLForm.var 0) (formNeg (BLForm.var 1))
  have hent : EntailsBL L prodTheory goal := by
    intro v hv
    rw [eval_formJoin]
    rcases Classical.em (v 0 = L.top) with htop | hne
    · simp only [evalBL, htop]
      exact L.le_antisymm (L.le_top _) (L.le_join_left _ _)
    · have hall : ∀ n : Nat, L.le (v 1) (L.iterMul n (v 0)) := by
        intro n
        have h1 := hv _ ⟨n, rfl⟩
        simp only [evalBL, eval_formIterMul] at h1
        exact (imp_eq_top_iff L _ _).mp h1
      have hv1 : v 1 = L.bot := hArch (v 0) (v 1) hne hall
      simp only [formNeg, evalBL, hv1]
      have hnb : L.imp L.bot L.bot = L.top := neg_bot L
      rw [hnb]
      exact L.le_antisymm (L.le_top _) (L.le_join_right _ _)
  obtain ⟨Δ, hΔ_sub, hΔ_ent⟩ := hComp prodTheory goal hent
  have hbound : ∃ N : Nat, ∀ ψ, ψ ∈ Δ → ∃ n, n ≤ N ∧
      ψ = BLForm.imp (BLForm.var 1) (formIterMul n (BLForm.var 0)) := by
    clear hΔ_ent
    induction Δ with
    | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons a rest ih =>
      obtain ⟨na, hna⟩ := hΔ_sub a (List.mem_cons_self)
      obtain ⟨N', hN'⟩ := ih (fun ψ hψ => hΔ_sub ψ (List.mem_cons_of_mem a hψ))
      refine ⟨Nat.max na N', fun ψ hψ => ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact ⟨na, Nat.le_max_left _ _, hna⟩
      · obtain ⟨n, hn, heq⟩ := hN' ψ hrest
        exact ⟨n, Nat.le_trans hn (Nat.le_max_right _ _), heq⟩
  obtain ⟨N, hN⟩ := hbound
  obtain ⟨x, y, hx_ne, hy_neg, hy_le⟩ := hNonNilp N
  let v : Nat → L.carrier := fun k => if k = 0 then x else if k = 1 then y else L.bot
  have hsat : ∀ ψ, ψ ∈ Δ → evalBL L v ψ = L.top := by
    intro ψ hψ
    obtain ⟨n, hn, rfl⟩ := hN ψ hψ
    simp only [evalBL, eval_formIterMul, v, ↓reduceIte]
    have h10 : (1 : Nat) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    apply (imp_eq_top_iff L _ _).mpr
    exact L.le_trans hy_le (iterMul_antimono_steps L x hn)
  have hphi := hΔ_ent v hsat
  rw [eval_formJoin] at hphi
  simp only [formNeg, evalBL, v, ↓reduceIte] at hphi
  have h10 : (1 : Nat) ≠ 0 := by decide
  simp only [h10, ↓reduceIte] at hphi
  change L.join x (L.neg y) = L.top at hphi
  rw [hy_neg] at hphi
  have hj : L.join x L.bot = x := L.le_antisymm (L.join_le (L.le_refl _) (L.bot_le _)) (L.le_join_left _ _)
  rw [hj] at hphi
  exact hx_ne hphi

/-! ## Section 7: Rational Unit Interval `Rat01 = ℚ ∩ [0, 1]` and Standard Witnesses -/

private structure Rat01Rep where
  num : Nat
  den : Nat
  den_pos : 0 < den
  num_le_den : num ≤ den

private def rat01Eq (a b : Rat01Rep) : Prop :=
  a.num * b.den = b.num * a.den

private theorem rat01Eq_refl (a : Rat01Rep) : rat01Eq a a := rfl

private theorem rat01Eq_symm {a b : Rat01Rep} (h : rat01Eq a b) : rat01Eq b a := h.symm

private theorem rat01Eq_trans {a b c : Rat01Rep} (h1 : rat01Eq a b) (h2 : rat01Eq b c) :
    rat01Eq a c := by
  unfold rat01Eq at h1 h2 ⊢
  have h3 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.den_pos h3

private def rat01Setoid : Setoid Rat01Rep where
  r := rat01Eq
  iseqv := ⟨rat01Eq_refl, rat01Eq_symm, rat01Eq_trans⟩

private def Rat01 : Type := Quotient rat01Setoid

private def mkR (p q : Nat) (hq : 0 < q) (hpq : p ≤ q) : Rat01 :=
  Quotient.mk rat01Setoid ⟨p, q, hq, hpq⟩

private theorem mkR_eq_iff (a b : Rat01Rep) :
    Quotient.mk rat01Setoid a = Quotient.mk rat01Setoid b ↔ a.num * b.den = b.num * a.den :=
  Quotient.eq (r := rat01Setoid)

private theorem nat_mul4_swap (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d) = a * (b * (c * d)) := Nat.mul_assoc _ _ _
    _ = a * (c * (b * d)) := by rw [Nat.mul_left_comm b c d]
    _ = (a * c) * (b * d) := (Nat.mul_assoc _ _ _).symm

private theorem rat01_cross1 {a1 a2 b1 b2 : Rat01Rep} (ha : rat01Eq a1 a2) :
    (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
  calc (a1.num * b1.den) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.den * b2.den) := nat_mul4_swap _ _ _ _
    _ = (a2.num * a1.den) * (b2.den * b1.den) := by rw [ha, Nat.mul_comm b1.den b2.den]
    _ = (a2.num * b2.den) * (a1.den * b1.den) := nat_mul4_swap _ _ _ _

private theorem rat01_cross2 {a1 a2 b1 b2 : Rat01Rep} (hb : rat01Eq b1 b2) :
    (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
  calc (b1.num * a1.den) * (a2.den * b2.den)
      = (b1.num * a1.den) * (b2.den * a2.den) := by rw [Nat.mul_comm a2.den b2.den]
    _ = (b1.num * b2.den) * (a1.den * a2.den) := nat_mul4_swap _ _ _ _
    _ = (b2.num * b1.den) * (a2.den * a1.den) := by rw [hb, Nat.mul_comm a1.den a2.den]
    _ = (b2.num * a2.den) * (b1.den * a1.den) := nat_mul4_swap _ _ _ _
    _ = (b2.num * a2.den) * (a1.den * b1.den) := by rw [Nat.mul_comm b1.den a1.den]

private theorem rat01Le_wd {a1 a2 b1 b2 : Rat01Rep}
    (ha : rat01Eq a1 a2) (hb : rat01Eq b1 b2) :
    (a1.num * b1.den ≤ b1.num * a1.den) = (a2.num * b2.den ≤ b2.num * a2.den) := by
  apply propext
  constructor
  · intro h
    have h1 : (a2.num * b2.den) * (a1.den * b1.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) := by
      rw [← rat01_cross1 ha, ← rat01_cross2 hb]
      exact Nat.mul_le_mul_right _ h
    exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos a1.den_pos b1.den_pos)
  · intro h
    have h1 : (a1.num * b1.den) * (a2.den * b2.den) ≤ (b1.num * a1.den) * (a2.den * b2.den) := by
      rw [rat01_cross1 ha, rat01_cross2 hb]
      exact Nat.mul_le_mul_right _ h
    exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos a2.den_pos b2.den_pos)

private def rat01Le : Rat01 → Rat01 → Prop :=
  Quotient.lift₂ (fun a b => a.num * b.den ≤ b.num * a.den) (fun _ _ _ _ ha hb => rat01Le_wd ha hb)

private def rat01Bot : Rat01 := mkR 0 1 (by decide) (by decide)
private def rat01Top : Rat01 := mkR 1 1 (by decide) (by decide)

private def rat01MinRep (a b : Rat01Rep) : Rat01Rep :=
  if a.num * b.den ≤ b.num * a.den then a else b

private def rat01MaxRep (a b : Rat01Rep) : Rat01Rep :=
  if a.num * b.den ≤ b.num * a.den then b else a

private def rat01Meet : Rat01 → Rat01 → Rat01 :=
  Quotient.lift₂ (fun a b => Quotient.mk rat01Setoid (rat01MinRep a b)) fun a1 b1 a2 b2 ha hb => by
    have hiff : (a1.num * b1.den ≤ b1.num * a1.den) ↔ (a2.num * b2.den ≤ b2.num * a2.den) := by
      rw [rat01Le_wd ha hb]
    unfold rat01MinRep
    rcases Decidable.em (a1.num * b1.den ≤ b1.num * a1.den) with h1 | h1
    · have h2 := hiff.mp h1
      simp only [h1, h2, ↓reduceIte]
      exact Quotient.sound ha
    · have h2 : ¬ (a2.num * b2.den ≤ b2.num * a2.den) := fun h => h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceIte]
      exact Quotient.sound hb

private def rat01Join : Rat01 → Rat01 → Rat01 :=
  Quotient.lift₂ (fun a b => Quotient.mk rat01Setoid (rat01MaxRep a b)) fun a1 b1 a2 b2 ha hb => by
    have hiff : (a1.num * b1.den ≤ b1.num * a1.den) ↔ (a2.num * b2.den ≤ b2.num * a2.den) := by
      rw [rat01Le_wd ha hb]
    unfold rat01MaxRep
    rcases Decidable.em (a1.num * b1.den ≤ b1.num * a1.den) with h1 | h1
    · have h2 := hiff.mp h1
      simp only [h1, h2, ↓reduceIte]
      exact Quotient.sound hb
    · have h2 : ¬ (a2.num * b2.den ≤ b2.num * a2.den) := fun h => h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceIte]
      exact Quotient.sound ha

-- Basic lattice properties of Rat01
private theorem rat01_le_refl (x : Rat01) : rat01Le x x := by
  induction x using Quotient.ind with | _ a => exact Nat.le_refl _

private theorem rat01_le_trans {x y z : Rat01} (h1 : rat01Le x y) (h2 : rat01Le y z) :
    rat01Le x z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right _ h1
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right _ h2
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h3 b.den_pos

private theorem rat01_le_antisymm {x y : Rat01} (h1 : rat01Le x y) (h2 : rat01Le y x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Quotient.sound (Nat.le_antisymm h1 h2)

private theorem rat01_bot_le (x : Rat01) : rat01Le rat01Bot x :=
  Quotient.ind (fun a => by show 0 * a.den ≤ a.num * 1; omega) x

private theorem rat01_le_top (x : Rat01) : rat01Le x rat01Top :=
  Quotient.ind (fun a => by show a.num * 1 ≤ 1 * a.den; have := a.num_le_den; omega) x

private theorem rat01_meet_le_left (x y : Rat01) : rat01Le (rat01Meet x y) x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  show (rat01MinRep a b).num * a.den ≤ a.num * (rat01MinRep a b).den
  unfold rat01MinRep
  rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with h | h
  · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  · simp only [h, ↓reduceIte]; omega

private theorem rat01_meet_le_right (x y : Rat01) : rat01Le (rat01Meet x y) y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  show (rat01MinRep a b).num * b.den ≤ b.num * (rat01MinRep a b).den
  unfold rat01MinRep
  rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with h | h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact Nat.le_refl _

private theorem rat01_le_meet {x y z : Rat01} (h1 : rat01Le z x) (h2 : rat01Le z y) :
    rat01Le z (rat01Meet x y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  show c.num * (rat01MinRep a b).den ≤ (rat01MinRep a b).num * c.den
  unfold rat01MinRep
  rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with h | h
  · simp only [h, ↓reduceIte]; exact h1
  · simp only [h, ↓reduceIte]; exact h2

private theorem rat01_le_join_left (x y : Rat01) : rat01Le x (rat01Join x y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  show a.num * (rat01MaxRep a b).den ≤ (rat01MaxRep a b).num * a.den
  unfold rat01MaxRep
  rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with h | h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact Nat.le_refl _

private theorem rat01_le_join_right (x y : Rat01) : rat01Le y (rat01Join x y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  show b.num * (rat01MaxRep a b).den ≤ (rat01MaxRep a b).num * b.den
  unfold rat01MaxRep
  rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with h | h
  · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  · simp only [h, ↓reduceIte]; omega

private theorem rat01_join_le {x y z : Rat01} (h1 : rat01Le x z) (h2 : rat01Le y z) :
    rat01Le (rat01Join x y) z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  show (rat01MaxRep a b).num * c.den ≤ c.num * (rat01MaxRep a b).den
  unfold rat01MaxRep
  rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with h | h
  · simp only [h, ↓reduceIte]; exact h2
  · simp only [h, ↓reduceIte]; exact h1

/-! ### 7A. Rational Łukasiewicz MV/BL-algebra on `Rat01` -/

private def lukMulRep (a b : Rat01Rep) : Rat01Rep where
  num := a.num * b.den + b.num * a.den - a.den * b.den
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos
  num_le_den := by
    have h1 : a.num * b.den ≤ a.den * b.den := Nat.mul_le_mul_right _ a.num_le_den
    have h2 : b.num * a.den ≤ b.den * a.den := Nat.mul_le_mul_right _ b.num_le_den
    rw [Nat.mul_comm b.den a.den] at h2
    omega

private def lukImpRep (a b : Rat01Rep) : Rat01Rep where
  num := if a.num * b.den ≤ b.num * a.den then a.den * b.den
         else a.den * b.den + b.num * a.den - a.num * b.den
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos
  num_le_den := by
    split
    · exact Nat.le_refl _
    · omega

private theorem lukMul_wd {a1 b1 a2 b2 : Rat01Rep} (ha : rat01Eq a1 a2) (hb : rat01Eq b1 b2) :
    rat01Eq (lukMulRep a1 b1) (lukMulRep a2 b2) := by
  unfold rat01Eq at ha hb ⊢
  unfold lukMulRep
  dsimp only
  have hsum : (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
      (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
    rw [Nat.add_mul, Nat.add_mul]
    have t1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) :=
      rat01_cross1 ha
    have t2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) :=
      rat01_cross2 hb
    rw [t1, t2]
  have hden : a1.den * b1.den * (a2.den * b2.den) = a2.den * b2.den * (a1.den * b1.den) :=
    Nat.mul_comm _ _
  rw [Nat.sub_mul, Nat.sub_mul, hsum, hden]

private theorem lukImp_wd {a1 b1 a2 b2 : Rat01Rep} (ha : rat01Eq a1 a2) (hb : rat01Eq b1 b2) :
    rat01Eq (lukImpRep a1 b1) (lukImpRep a2 b2) := by
  have hiff : (a1.num * b1.den ≤ b1.num * a1.den) ↔ (a2.num * b2.den ≤ b2.num * a2.den) := by
    rw [rat01Le_wd ha hb]
  unfold rat01Eq lukImpRep
  dsimp only
  rcases Decidable.em (a1.num * b1.den ≤ b1.num * a1.den) with h1 | h1
  · have h2 := hiff.mp h1
    simp only [h1, h2, ↓reduceIte]
    exact Nat.mul_comm _ _
  · have h2 : ¬ (a2.num * b2.den ≤ b2.num * a2.den) := fun h => h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte]
    have t1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) :=
      rat01_cross1 ha
    have t2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) :=
      rat01_cross2 hb
    have hden : a1.den * b1.den * (a2.den * b2.den) = a2.den * b2.den * (a1.den * b1.den) :=
      Nat.mul_comm _ _
    rw [Nat.sub_mul, Nat.sub_mul, Nat.add_mul, Nat.add_mul, hden, t1, t2]

private def lukMul : Rat01 → Rat01 → Rat01 :=
  Quotient.lift₂ (fun a b => Quotient.mk rat01Setoid (lukMulRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (lukMul_wd ha hb))

private def lukImp : Rat01 → Rat01 → Rat01 :=
  Quotient.lift₂ (fun a b => Quotient.mk rat01Setoid (lukImpRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (lukImp_wd ha hb))

private def lukasiewiczRatBL : BLAlgebra where
  carrier := Rat01
  le := rat01Le
  meet := rat01Meet
  join := rat01Join
  mul := lukMul
  imp := lukImp
  bot := rat01Bot
  top := rat01Top
  le_refl := rat01_le_refl
  le_trans := rat01_le_trans
  le_antisymm := rat01_le_antisymm
  bot_le := rat01_bot_le
  le_top := rat01_le_top
  meet_le_left := rat01_meet_le_left
  meet_le_right := rat01_meet_le_right
  le_meet := rat01_le_meet
  le_join_left := rat01_le_join_left
  le_join_right := rat01_le_join_right
  join_le := rat01_join_le
  mul_assoc := fun x y z => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    apply Quotient.sound
    show ((a.num * b.den + b.num * a.den - a.den * b.den) * c.den + c.num * (a.den * b.den) -
            a.den * b.den * c.den) * (a.den * (b.den * c.den)) =
          (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den - b.den * c.den) * a.den -
            a.den * (b.den * c.den)) * (a.den * b.den * c.den)
    have hd : a.den * (b.den * c.den) = a.den * b.den * c.den := (Nat.mul_assoc _ _ _).symm
    rw [hd]
    congr 1
    have hA : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
    have hB : b.num * a.den * c.den = b.num * c.den * a.den := Nat.mul_right_comm _ _ _
    have hC : c.num * (a.den * b.den) = c.num * b.den * a.den := by
      rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
    have hD : a.den * b.den * c.den = b.den * c.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den]
    have ha_le : a.num * (b.den * c.den) ≤ a.den * b.den * c.den := by
      rw [← hA]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.num_le_den)
    have hc_le : c.num * (a.den * b.den) ≤ a.den * b.den * c.den := by
      rw [Nat.mul_comm (a.den * b.den) c.den]
      exact Nat.mul_le_mul_right _ c.num_le_den
    rw [Nat.sub_mul, Nat.add_mul, Nat.sub_mul, Nat.add_mul, hA, hB, hC, ← hD]
    omega
  mul_comm := fun x y => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    apply Quotient.sound
    show (a.num * b.den + b.num * a.den - a.den * b.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den - b.den * a.den) * (a.den * b.den)
    rw [Nat.mul_comm b.den a.den, Nat.add_comm (a.num * b.den)]
  mul_top := fun x => by
    induction x using Quotient.ind with | _ a =>
    apply Quotient.sound
    show (a.num * 1 + 1 * a.den - a.den * 1) * a.den = a.num * (a.den * 1)
    have h : a.num * 1 + 1 * a.den - a.den * 1 = a.num := by omega
    rw [h, Nat.mul_one]
  residuation := fun x y z => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    show (a.num * b.den + b.num * a.den - a.den * b.den) * c.den ≤ c.num * (a.den * b.den) ↔
         a.num * (b.den * c.den) ≤
           (if b.num * c.den ≤ c.num * b.den then b.den * c.den
            else b.den * c.den + c.num * b.den - b.num * c.den) * a.den
    have hA : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
    have hB : b.num * a.den * c.den = b.num * c.den * a.den := Nat.mul_right_comm _ _ _
    have hC : c.num * (a.den * b.den) = c.num * b.den * a.den := by
      rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
    have hD : a.den * b.den * c.den = b.den * c.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den]
    have ha_le : a.num * (b.den * c.den) ≤ b.den * c.den * a.den := by
      rw [← hA, ← hD]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.num_le_den)
    rw [Nat.sub_mul, Nat.add_mul, hA, hB, hC, hD]
    rcases Decidable.em (b.num * c.den ≤ c.num * b.den) with hbc | hbc
    · simp only [hbc, ↓reduceIte]
      have hbc' : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right _ hbc
      constructor
      · intro _; exact ha_le
      · intro _; omega
    · simp only [hbc, ↓reduceIte, Nat.sub_mul, Nat.add_mul]
      have hbc' : c.num * b.den * a.den < b.num * c.den * a.den := by
        have : c.num * b.den < b.num * c.den := by omega
        exact Nat.mul_lt_mul_of_pos_right this a.den_pos
      have hb_le : b.num * c.den * a.den ≤ b.den * c.den * a.den :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b.num_le_den)
      omega
  divisibility := fun x y => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    apply Quotient.sound
    show (rat01MinRep a b).num * (a.den * (a.den * b.den)) =
         (a.num * (a.den * b.den) +
          (if a.num * b.den ≤ b.num * a.den then a.den * b.den
           else a.den * b.den + b.num * a.den - a.num * b.den) * a.den -
          a.den * (a.den * b.den)) * (rat01MinRep a b).den
    unfold rat01MinRep
    rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with hab | hab
    · simp only [hab, ↓reduceIte]
      have h1 : a.den * b.den * a.den = a.den * (a.den * b.den) :=
        Nat.mul_comm (a.den * b.den) a.den
      rw [h1, Nat.add_sub_cancel]
      calc a.num * (a.den * (a.den * b.den))
          = a.num * a.den * (a.den * b.den) := by rw [← Nat.mul_assoc]
        _ = a.den * a.num * (a.den * b.den) := by rw [Nat.mul_comm a.num a.den]
        _ = a.den * (a.num * (a.den * b.den)) := by rw [Nat.mul_assoc]
        _ = a.num * (a.den * b.den) * a.den := by rw [Nat.mul_comm a.den]
    · simp only [hab, ↓reduceIte]
      have h1 : a.den * b.den * a.den = a.den * (a.den * b.den) :=
        Nat.mul_comm (a.den * b.den) a.den
      have h2 : a.num * (a.den * b.den) = a.num * b.den * a.den := by
        rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
      have hsub : a.num * (a.den * b.den) + (a.den * b.den + b.num * a.den - a.num * b.den) * a.den -
          a.den * (a.den * b.den) = b.num * a.den * a.den := by
        rw [Nat.sub_mul, Nat.add_mul, h1, h2]
        have hlt : b.num * a.den * a.den < a.num * b.den * a.den :=
          Nat.mul_lt_mul_of_pos_right (by omega) a.den_pos
        have hle : a.num * b.den * a.den ≤ a.den * (a.den * b.den) := by
          rw [← h1]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.num_le_den)
        omega
      rw [hsub, ← Nat.mul_assoc, ← Nat.mul_assoc]
  prelinearity := fun x y => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with hab | hab
    · have h1 : lukImp (Quotient.mk rat01Setoid a) (Quotient.mk rat01Setoid b) = rat01Top := by
        apply Quotient.sound
        show (if a.num * b.den ≤ b.num * a.den then a.den * b.den
              else a.den * b.den + b.num * a.den - a.num * b.den) * 1 = 1 * (a.den * b.den)
        simp [hab]
      rw [h1]
      exact rat01_le_antisymm (rat01_le_top _) (rat01_le_join_left _ _)
    · have hba : b.num * a.den ≤ a.num * b.den := by omega
      have h2 : lukImp (Quotient.mk rat01Setoid b) (Quotient.mk rat01Setoid a) = rat01Top := by
        apply Quotient.sound
        show (if b.num * a.den ≤ a.num * b.den then b.den * a.den
              else b.den * a.den + a.num * b.den - b.num * a.den) * 1 = 1 * (b.den * a.den)
        simp [hba]
      rw [h2]
      exact rat01_le_antisymm (rat01_le_top _) (rat01_le_join_right _ _)

private theorem luk_neg_mk (a : Rat01Rep) :
    lukasiewiczRatBL.neg (Quotient.mk rat01Setoid a) =
      mkR (a.den - a.num) a.den a.den_pos (Nat.sub_le _ _) := by
  apply Quotient.sound
  show (if a.num * 1 ≤ 0 * a.den then a.den * 1
        else a.den * 1 + 0 * a.den - a.num * 1) * a.den =
       (a.den - a.num) * (a.den * 1)
  have h1 : (if a.num * 1 ≤ 0 * a.den then a.den * 1
             else a.den * 1 + 0 * a.den - a.num * 1) = a.den - a.num := by
    split <;> omega
  rw [h1, Nat.mul_one]

private theorem luk_oplus_mk (a b : Rat01Rep) :
    lukasiewiczRatBL.oplus (Quotient.mk rat01Setoid a) (Quotient.mk rat01Setoid b) =
      mkR (Nat.min (a.den * b.den) (a.num * b.den + b.num * a.den)) (a.den * b.den)
        (Nat.mul_pos a.den_pos b.den_pos) (Nat.min_le_left _ _) := by
  unfold BLAlgebra.oplus
  rw [luk_neg_mk a, luk_neg_mk b]
  change lukasiewiczRatBL.neg (Quotient.mk rat01Setoid (lukMulRep ⟨a.den - a.num, a.den, a.den_pos, Nat.sub_le _ _⟩
    ⟨b.den - b.num, b.den, b.den_pos, Nat.sub_le _ _⟩)) = _
  rw [luk_neg_mk]
  apply Quotient.sound
  show (a.den * b.den - ((a.den - a.num) * b.den + (b.den - b.num) * a.den - a.den * b.den)) * (a.den * b.den) =
       Nat.min (a.den * b.den) (a.num * b.den + b.num * a.den) * (a.den * b.den)
  congr 1
  have h1 : (a.den - a.num) * b.den = a.den * b.den - a.num * b.den := Nat.sub_mul _ _ _
  have h2 : (b.den - b.num) * a.den = a.den * b.den - b.num * a.den := by
    rw [Nat.sub_mul, Nat.mul_comm b.den a.den]
  have ha : a.num * b.den ≤ a.den * b.den := Nat.mul_le_mul_right _ a.num_le_den
  have hb : b.num * a.den ≤ a.den * b.den := by
    rw [Nat.mul_comm a.den b.den]; exact Nat.mul_le_mul_right _ b.num_le_den
  rw [h1, h2]
  simp only [Nat.min, Nat.min_def]
  split <;> omega

private theorem luk_iterOplus_mk (k : Nat) (a : Rat01Rep) :
    lukasiewiczRatBL.iterOplus k (Quotient.mk rat01Setoid a) =
      mkR (Nat.min a.den (k * a.num)) a.den a.den_pos (Nat.min_le_left _ _) := by
  induction k with
  | zero =>
    apply Quotient.sound
    show 0 * a.den = Nat.min a.den (0 * a.num) * 1
    simp
  | succ k ih =>
    simp only [BLAlgebra.iterOplus, ih]
    refine Eq.trans (luk_oplus_mk a ⟨Nat.min a.den (k * a.num), a.den, a.den_pos, Nat.min_le_left _ _⟩) ?_
    apply Quotient.sound
    show Nat.min (a.den * a.den) (a.num * a.den + Nat.min a.den (k * a.num) * a.den) * a.den =
         Nat.min a.den ((k + 1) * a.num) * (a.den * a.den)
    have hmul : (k + 1) * a.num = a.num + k * a.num := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul, ← Nat.add_mul, ← Nat.mul_assoc]
    have hmin1 : Nat.min (a.den * a.den) ((a.num + Nat.min a.den (k * a.num)) * a.den) =
        Nat.min a.den (a.num + Nat.min a.den (k * a.num)) * a.den := by
      rcases Decidable.em (a.den ≤ a.num + Nat.min a.den (k * a.num)) with h | h
      · have h' : a.den * a.den ≤ (a.num + Nat.min a.den (k * a.num)) * a.den :=
          Nat.mul_le_mul_right _ h
        simp [Nat.min_eq_left h, Nat.min_eq_left h']
      · have hlt : a.num + Nat.min a.den (k * a.num) ≤ a.den := by omega
        have h' : (a.num + Nat.min a.den (k * a.num)) * a.den ≤ a.den * a.den :=
          Nat.mul_le_mul_right _ hlt
        simp [Nat.min_eq_right hlt, Nat.min_eq_right h']
    rw [hmin1]
    congr 1
    congr 1
    simp only [Nat.min, Nat.min_def]
    by_cases h1 : a.den ≤ k * a.num <;> simp only [h1, ↓reduceIte] <;>
      by_cases h2 : a.den ≤ a.num + k * a.num <;> simp only [h2, ↓reduceIte] <;>
      split <;> omega

private theorem part4_mv_witness :
    ∃ L : BLAlgebra,
      IsInvolutiveBL L ∧ IsArchimedeanMV L ∧ HasArbSmallMV L ∧ ¬ IsCompactBL L := by
  have hInv : IsInvolutiveBL lukasiewiczRatBL := by
    intro x
    induction x using Quotient.ind with | _ a =>
    have h1 := luk_neg_mk a
    have h2 := luk_neg_mk ⟨a.den - a.num, a.den, a.den_pos, Nat.sub_le _ _⟩
    refine Eq.trans (congrArg lukasiewiczRatBL.neg h1) (Eq.trans h2 ?_)
    apply Quotient.sound
    show (a.den - (a.den - a.num)) * a.den = a.num * a.den
    have := a.num_le_den
    congr 1; omega
  have hArch : IsArchimedeanMV lukasiewiczRatBL := by
    intro x hne
    induction x using Quotient.ind with | _ a =>
    have hpos : 0 < a.num := by
      apply Classical.byContradiction
      intro h0
      have ha0 : a.num = 0 := by omega
      apply hne
      apply Quotient.sound
      show a.num * 1 = 0 * a.den
      omega
    refine ⟨a.den, ?_⟩
    rw [luk_iterOplus_mk a.den a]
    apply Quotient.sound
    show Nat.min a.den (a.den * a.num) * 1 = 1 * a.den
    have hle : a.den ≤ a.den * a.num := by
      calc a.den = a.den * 1 := (Nat.mul_one a.den).symm
        _ ≤ a.den * a.num := Nat.mul_le_mul_left _ hpos
    simp [Nat.min_eq_left hle]
  have hSmall : HasArbSmallMV lukasiewiczRatBL := by
    intro n
    let x := mkR 1 (n + 2) (by omega) (by omega)
    refine ⟨x, ?_, ?_⟩
    · intro h
      have h1 := (mkR_eq_iff ⟨1, n + 2, by omega, by omega⟩ ⟨0, 1, by decide, by decide⟩).mp h
      dsimp only at h1; omega
    · have h1 := luk_iterOplus_mk n ⟨1, n + 2, by omega, by omega⟩
      have h2 := luk_neg_mk ⟨Nat.min (n + 2) (n * 1), n + 2, by omega, Nat.min_le_left _ _⟩
      have h3 : lukasiewiczRatBL.neg (lukasiewiczRatBL.iterOplus n x) =
          mkR (n + 2 - Nat.min (n + 2) (n * 1)) (n + 2) (by omega) (Nat.sub_le _ _) :=
        Eq.trans (congrArg lukasiewiczRatBL.neg h1) h2
      rw [h3]
      show 1 * (n + 2) ≤ (n + 2 - Nat.min (n + 2) (n * 1)) * (n + 2)
      have h1 : Nat.min (n + 2) (n * 1) = n := by simp only [Nat.min, Nat.min_def]; split <;> omega
      rw [h1]
      exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨lukasiewiczRatBL, hInv, hArch, hSmall,
    part4_mv_general lukasiewiczRatBL hInv hArch hSmall⟩

/-! ### 7B. Rational Product BL-algebra on `Rat01` -/

private def prodMulRep (a b : Rat01Rep) : Rat01Rep where
  num := a.num * b.num
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos
  num_le_den := Nat.mul_le_mul a.num_le_den b.num_le_den

private def prodImpRep (a b : Rat01Rep) : Rat01Rep :=
  if h : a.num * b.den ≤ b.num * a.den then
    ⟨1, 1, by decide, by decide⟩
  else
    ⟨b.num * a.den, a.num * b.den, by omega, by omega⟩

private theorem prodMul_wd {a1 b1 a2 b2 : Rat01Rep} (ha : rat01Eq a1 a2) (hb : rat01Eq b1 b2) :
    rat01Eq (prodMulRep a1 b1) (prodMulRep a2 b2) := by
  unfold rat01Eq at ha hb ⊢
  unfold prodMulRep
  dsimp only
  calc a1.num * b1.num * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm b1.num, ← Nat.mul_assoc]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm a1.den, ← Nat.mul_assoc]

private theorem prodImp_wd {a1 b1 a2 b2 : Rat01Rep} (ha : rat01Eq a1 a2) (hb : rat01Eq b1 b2) :
    rat01Eq (prodImpRep a1 b1) (prodImpRep a2 b2) := by
  have hiff : (a1.num * b1.den ≤ b1.num * a1.den) ↔ (a2.num * b2.den ≤ b2.num * a2.den) := by
    rw [rat01Le_wd ha hb]
  unfold prodImpRep
  rcases Decidable.em (a1.num * b1.den ≤ b1.num * a1.den) with h1 | h1
  · have h2 := hiff.mp h1
    simp only [h1, h2, ↓reduceDIte]
    rfl
  · have h2 : ¬ (a2.num * b2.den ≤ b2.num * a2.den) := fun h => h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceDIte]
    unfold rat01Eq at ha hb ⊢
    dsimp only
    calc (b1.num * a1.den) * (a2.num * b2.den)
        = (b1.num * a1.den) * (b2.den * a2.num) := by rw [Nat.mul_comm a2.num b2.den]
      _ = (b1.num * b2.den) * (a1.den * a2.num) := nat_mul4_swap _ _ _ _
      _ = (b2.num * b1.den) * (a2.den * a1.num) := by rw [hb, Nat.mul_comm a1.den a2.num, ← ha, Nat.mul_comm a1.num a2.den]
      _ = (b2.num * a2.den) * (b1.den * a1.num) := nat_mul4_swap _ _ _ _
      _ = (b2.num * a2.den) * (a1.num * b1.den) := by rw [Nat.mul_comm b1.den a1.num]

private def prodMul : Rat01 → Rat01 → Rat01 :=
  Quotient.lift₂ (fun a b => Quotient.mk rat01Setoid (prodMulRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (prodMul_wd ha hb))

private def prodImp : Rat01 → Rat01 → Rat01 :=
  Quotient.lift₂ (fun a b => Quotient.mk rat01Setoid (prodImpRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (prodImp_wd ha hb))

private def productRatBL : BLAlgebra where
  carrier := Rat01
  le := rat01Le
  meet := rat01Meet
  join := rat01Join
  mul := prodMul
  imp := prodImp
  bot := rat01Bot
  top := rat01Top
  le_refl := rat01_le_refl
  le_trans := rat01_le_trans
  le_antisymm := rat01_le_antisymm
  bot_le := rat01_bot_le
  le_top := rat01_le_top
  meet_le_left := rat01_meet_le_left
  meet_le_right := rat01_meet_le_right
  le_meet := rat01_le_meet
  le_join_left := rat01_le_join_left
  le_join_right := rat01_le_join_right
  join_le := rat01_join_le
  mul_assoc := fun x y z => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    apply Quotient.sound
    show a.num * b.num * c.num * (a.den * (b.den * c.den)) =
         a.num * (b.num * c.num) * (a.den * b.den * c.den)
    rw [Nat.mul_assoc a.num, Nat.mul_assoc a.den]
  mul_comm := fun x y => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    apply Quotient.sound
    show a.num * b.num * (b.den * a.den) = b.num * a.num * (a.den * b.den)
    rw [Nat.mul_comm a.num b.num, Nat.mul_comm b.den a.den]
  mul_top := fun x => by
    induction x using Quotient.ind with | _ a =>
    apply Quotient.sound
    show a.num * 1 * a.den = a.num * (a.den * 1)
    rw [Nat.mul_one, Nat.mul_one]
  residuation := fun x y z => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    show a.num * b.num * c.den ≤ c.num * (a.den * b.den) ↔
         a.num * (prodImpRep b c).den ≤ (prodImpRep b c).num * a.den
    unfold prodImpRep
    rcases Decidable.em (b.num * c.den ≤ c.num * b.den) with hbc | hbc
    · simp only [hbc, ↓reduceDIte]
      constructor
      · intro _; have := a.num_le_den; omega
      · intro _
        calc a.num * b.num * c.den
            = a.num * (b.num * c.den) := Nat.mul_assoc _ _ _
          _ ≤ a.den * (c.num * b.den) := Nat.mul_le_mul a.num_le_den hbc
          _ = c.num * (a.den * b.den) := by rw [Nat.mul_left_comm]
    · simp only [hbc, ↓reduceDIte]
      have h1 : a.num * b.num * c.den = a.num * (b.num * c.den) := Nat.mul_assoc _ _ _
      have h2 : c.num * (a.den * b.den) = c.num * b.den * a.den := by
        rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
      rw [h1, h2]
  divisibility := fun x y => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    apply Quotient.sound
    show (rat01MinRep a b).num * (a.den * (prodImpRep a b).den) =
         a.num * (prodImpRep a b).num * (rat01MinRep a b).den
    unfold rat01MinRep prodImpRep
    rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with hab | hab
    · simp only [hab, ↓reduceIte, ↓reduceDIte, Nat.mul_one]
    · simp only [hab, ↓reduceIte, ↓reduceDIte]
      calc b.num * (a.den * (a.num * b.den))
          = b.num * (a.num * a.den * b.den) := by rw [← Nat.mul_assoc a.den, Nat.mul_comm a.den a.num]
        _ = (b.num * (a.num * a.den)) * b.den := by rw [← Nat.mul_assoc]
        _ = (a.num * (b.num * a.den)) * b.den := by rw [Nat.mul_left_comm b.num a.num a.den]
  prelinearity := fun x y => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with hab | hab
    · have h1 : prodImp (Quotient.mk rat01Setoid a) (Quotient.mk rat01Setoid b) = rat01Top := by
        apply Quotient.sound
        unfold prodImpRep
        simp only [hab, ↓reduceDIte]
        rfl
      rw [h1]
      exact rat01_le_antisymm (rat01_le_top _) (rat01_le_join_left _ _)
    · have hba : b.num * a.den ≤ a.num * b.den := by omega
      have h2 : prodImp (Quotient.mk rat01Setoid b) (Quotient.mk rat01Setoid a) = rat01Top := by
        apply Quotient.sound
        unfold prodImpRep
        simp only [hba, ↓reduceDIte]
        rfl
      rw [h2]
      exact rat01_le_antisymm (rat01_le_top _) (rat01_le_join_right _ _)

private theorem prod_iterMul_mk (n : Nat) (a : Rat01Rep) :
    productRatBL.iterMul n (Quotient.mk rat01Setoid a) =
      mkR (a.num ^ n) (a.den ^ n) (Nat.pow_pos a.den_pos) (Nat.pow_le_pow_left a.num_le_den n) := by
  induction n with
  | zero =>
    apply Quotient.sound
    show 1 * 1 = 1 * 1
    rfl
  | succ n ih =>
    simp only [BLAlgebra.iterMul, ih]
    apply Quotient.sound
    show a.num * a.num ^ n * a.den ^ (n + 1) = a.num ^ (n + 1) * (a.den * a.den ^ n)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (a.num ^ n) a.num, Nat.mul_comm (a.den ^ n) a.den]

private theorem pow_gap_ineq (p q : Nat) (hpq : p + 1 ≤ q) :
    ∀ k : Nat, p ^ k * (p + k) ≤ q ^ k * p := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : p * (p + (k + 1)) ≤ (p + 1) * (p + k) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
    calc p ^ (k + 1) * (p + (k + 1))
        = p ^ k * (p * (p + (k + 1))) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ p ^ k * ((p + 1) * (p + k)) := Nat.mul_le_mul_left _ hstep
      _ = (p ^ k * (p + k)) * (p + 1) := by
            rw [Nat.mul_comm (p + 1) (p + k), ← Nat.mul_assoc]
      _ ≤ (q ^ k * p) * q := Nat.mul_le_mul ih hpq
      _ = q ^ (k + 1) * p := by
            rw [Nat.pow_succ, Nat.mul_right_comm]

private theorem part4_prod_witness :
    ∃ L : BLAlgebra,
      IsArchimedeanProd L ∧ HasNonNilpSubTop L ∧ ¬ IsCompactBL L := by
  have hArch : IsArchimedeanProd productRatBL := by
    intro x y hx hall
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    have hlt : a.num + 1 ≤ a.den := by
      have hle := a.num_le_den
      have hne : a.num ≠ a.den := by
        intro heq
        apply hx
        apply Quotient.sound
        show a.num * 1 = 1 * a.den
        omega
      omega
    apply Quotient.sound
    show b.num * 1 = 0 * b.den
    rw [Nat.mul_one, Nat.zero_mul]
    rcases Decidable.em (a.num = 0) with ha0 | ha0
    · have h1 := hall 1
      rw [prod_iterMul_mk 1 a] at h1
      have h2 : b.num * a.den ^ 1 ≤ a.num ^ 1 * b.den := h1
      rw [ha0] at h2
      simp only [Nat.pow_one, Nat.zero_mul] at h2
      have h3 : b.num * a.den = 0 := Nat.eq_zero_of_le_zero h2
      rcases Nat.mul_eq_zero.mp h3 with hb0 | hd0
      · exact hb0
      · exact False.elim (Nat.ne_of_gt a.den_pos hd0)
    · have hapos : 0 < a.num := by omega
      apply Classical.byContradiction
      intro hb0
      have hbpos : 0 < b.num := by omega
      let k := b.den * a.num
      have hk := hall k
      rw [prod_iterMul_mk k a] at hk
      have hle : b.num * a.den ^ k ≤ a.num ^ k * b.den := hk
      have hgap := pow_gap_ineq a.num a.den hlt k
      have hstrict : a.num ^ k * (b.den * a.num) < a.num ^ k * (a.num + k) := by
        have hpk : 0 < a.num ^ k := Nat.pow_pos hapos
        have hlt2 : b.den * a.num < a.num + b.den * a.num := by omega
        exact Nat.mul_lt_mul_of_pos_left hlt2 hpk
      have h1 : a.num ^ k * b.den * a.num < a.den ^ k * a.num := by
        rw [Nat.mul_assoc]
        exact Nat.lt_of_lt_of_le hstrict hgap
      have h2 : a.num ^ k * b.den < a.den ^ k := Nat.lt_of_mul_lt_mul_right h1
      have h3 : a.den ^ k ≤ b.num * a.den ^ k := by
        calc a.den ^ k = 1 * a.den ^ k := (Nat.one_mul _).symm
          _ ≤ b.num * a.den ^ k := Nat.mul_le_mul_right _ hbpos
      omega
  have hNonNilp : HasNonNilpSubTop productRatBL := by
    intro n
    let x := mkR 1 2 (by decide) (by decide)
    let y := mkR 1 (2 ^ n) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    refine ⟨x, y, ?_, ?_, ?_⟩
    · intro h
      have h1 := (mkR_eq_iff ⟨1, 2, by decide, by decide⟩ ⟨1, 1, by decide, by decide⟩).mp h
      dsimp only at h1; omega
    · apply Quotient.sound
      unfold prodImpRep
      have hnot : ¬ (1 * 1 ≤ 0 * 2 ^ n) := by omega
      simp only [hnot, ↓reduceDIte]
      show 0 * 2 ^ n * 1 = 0 * (1 * 1)
      simp
    · have hpow : productRatBL.iterMul n x =
          mkR (1 ^ n) (2 ^ n) (Nat.pow_pos (by decide)) (Nat.pow_le_pow_left (by decide) n) :=
        prod_iterMul_mk n ⟨1, 2, by decide, by decide⟩
      rw [hpow]
      show 1 * 2 ^ n ≤ 1 ^ n * 2 ^ n
      simp
  exact ⟨productRatBL, hArch, hNonNilp, part4_prod_general productRatBL hArch hNonNilp⟩

/-! ## Section 8: Part 5 — Non-Degenerate Separating Witnesses -/

private def powersetNatBL : BLAlgebra where
  carrier := Nat → Bool
  le := fun f g => ∀ k, f k = false ∨ g k = true
  meet := fun f g k => f k && g k
  join := fun f g k => f k || g k
  mul := fun f g k => f k && g k
  imp := fun f g k => !(f k) || g k
  bot := fun _ => false
  top := fun _ => true
  le_refl := fun f k => by cases hf : f k <;> simp
  le_trans := fun {f g h} h1 h2 k => by
    have a := h1 k; have b := h2 k
    cases hf : f k <;> cases hg : g k <;> cases hh : h k <;> simp [hf, hg, hh] at a b ⊢
  le_antisymm := fun {f g} h1 h2 => by
    funext k
    have a := h1 k; have b := h2 k
    cases hf : f k <;> cases hg : g k <;> simp [hf, hg] at a b ⊢
  bot_le := fun _ _ => Or.inl rfl
  le_top := fun _ _ => Or.inr rfl
  meet_le_left := fun f g k => by cases hf : f k <;> cases hg : g k <;> simp [hf, hg]
  meet_le_right := fun f g k => by cases hf : f k <;> cases hg : g k <;> simp [hf, hg]
  le_meet := fun {f g h} h1 h2 k => by
    have a := h1 k; have b := h2 k
    cases hf : f k <;> cases hg : g k <;> cases hh : h k <;> simp [hf, hg, hh] at a b ⊢
  le_join_left := fun f g k => by cases hf : f k <;> cases hg : g k <;> simp [hf, hg]
  le_join_right := fun f g k => by cases hf : f k <;> cases hg : g k <;> simp [hf, hg]
  join_le := fun {f g h} h1 h2 k => by
    have a := h1 k; have b := h2 k
    cases hf : f k <;> cases hg : g k <;> cases hh : h k <;> simp [hf, hg, hh] at a b ⊢
  mul_assoc := fun f g h => by funext k; dsimp only; cases f k <;> cases g k <;> cases h k <;> rfl
  mul_comm := fun f g => by funext k; cases f k <;> cases g k <;> rfl
  mul_top := fun f => by funext k; cases f k <;> rfl
  residuation := fun f g h => by
    constructor
    · intro h1 k
      have a := h1 k
      cases hf : f k <;> cases hg : g k <;> cases hh : h k <;> simp [hf, hg, hh] at a ⊢
    · intro h1 k
      have a := h1 k
      cases hf : f k <;> cases hg : g k <;> cases hh : h k <;> simp [hf, hg, hh] at a ⊢
  divisibility := fun f g => by funext k; dsimp only; cases f k <;> cases g k <;> rfl
  prelinearity := fun f g => by funext k; dsimp only; cases f k <;> cases g k <;> rfl

private def godel3BL : BLAlgebra where
  carrier := Fin 3
  le := fun a b => a.val ≤ b.val
  meet := fun a b => if a.val ≤ b.val then a else b
  join := fun a b => if a.val ≤ b.val then b else a
  mul := fun a b => if a.val ≤ b.val then a else b
  imp := fun a b => if a.val ≤ b.val then ⟨2, by decide⟩ else b
  bot := ⟨0, by decide⟩
  top := ⟨2, by decide⟩
  le_refl := fun _ => Nat.le_refl _
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  le_antisymm := fun h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)
  bot_le := fun _ => Nat.zero_le _
  le_top := fun a => by show a.val ≤ 2; have := a.isLt; omega
  meet_le_left := fun a b => by show (if a.val ≤ b.val then a else b).val ≤ a.val; split <;> omega
  meet_le_right := fun a b => by show (if a.val ≤ b.val then a else b).val ≤ b.val; split <;> omega
  le_meet := fun {a b c} h1 h2 => by show c.val ≤ (if a.val ≤ b.val then a else b).val; split <;> assumption
  le_join_left := fun a b => by show a.val ≤ (if a.val ≤ b.val then b else a).val; split <;> omega
  le_join_right := fun a b => by show b.val ≤ (if a.val ≤ b.val then b else a).val; split <;> omega
  join_le := fun {a b c} h1 h2 => by show (if a.val ≤ b.val then b else a).val ≤ c.val; split <;> assumption
  mul_assoc := by decide
  mul_comm := by decide
  mul_top := by decide
  residuation := by decide
  divisibility := by decide
  prelinearity := by decide

private theorem part5 :
    (∃ (L : BLAlgebra) (inj : Nat → L.carrier),
      Function.Injective inj ∧ L.bot ≠ L.top ∧ IsBooleanBL L ∧ IsCompactBL L) ∧
    (∃ (L : BLAlgebra) (n : Nat) (_ : 1 ≤ n) (_ : Fin n ≃ L.carrier),
      ¬ IsBooleanBL L ∧ IsCompactBL L) := by
  constructor
  · let inj : Nat → powersetNatBL.carrier := fun n k => decide (k = n)
    have hinj : Function.Injective inj := by
      intro m n heq
      have h := congrFun heq m
      simp [inj] at h
      exact h
    have hnt : powersetNatBL.bot ≠ powersetNatBL.top := by
      intro h
      have h0 := congrFun h 0
      simp [powersetNatBL] at h0
    have hB : IsBooleanBL powersetNatBL := by
      intro f
      funext k
      show (f k || (!f k || false)) = true
      cases f k <;> rfl
    exact ⟨powersetNatBL, inj, hinj, hnt, hB, (part2 powersetNatBL hnt hB).2⟩
  · have hnotB : ¬ IsBooleanBL godel3BL := by
      intro hB
      have h1 := hB ⟨1, by decide⟩
      have hval := congrArg Fin.val h1
      simp [godel3BL, BLAlgebra.neg] at hval
    exact ⟨godel3BL, 3, by decide, Equiv.refl (Fin 3), hnotB,
      part1 godel3BL 3 (by decide) (Equiv.refl (Fin 3))⟩

end OMA.S_mo_208338.Proof

theorem OMA.solution : type_of% @OMA.S_mo_208338.main :=
  ⟨OMA.S_mo_208338.Proof.part1,
   OMA.S_mo_208338.Proof.part2,
   ⟨OMA.S_mo_208338.Proof.part3_general, OMA.S_mo_208338.Proof.part3_witness⟩,
   ⟨OMA.S_mo_208338.Proof.part4_mv_general,
    OMA.S_mo_208338.Proof.part4_mv_witness,
    OMA.S_mo_208338.Proof.part4_prod_general,
    OMA.S_mo_208338.Proof.part4_prod_witness⟩,
   OMA.S_mo_208338.Proof.part5⟩
