import OMAStatements.S_mo_228113

namespace OMA.P_mo_228113

open OMA.S_mo_228113

private lemma holds_tr_iff {X S : Type} [Semigroup S] (r : X → X → Prop) (t e : S)
    (ι : X → S) (hι_inj : Function.Injective ι)
    (hι_mem : ∀ s : S, s * t = e ↔ ∃ x : X, ι x = s)
    (hι_rel : ∀ x y : X, ι x * ι y = e ↔ r x y) :
    ∀ {n : ℕ} (p : F MemAt n) (v : Fin n → X),
      Holds (mi r) p v ↔ Holds (si t e) (tr p) (ι ∘ v) := by
  intro n p
  induction p with
  | a atom =>
    intro v
    cases atom with
    | eq i j =>
      simp only [tr, Holds, mi, si, Function.comp_apply, hι_inj.eq_iff]
    | mem i j =>
      simp only [tr, Holds, mi, si, Function.comp_apply, hι_rel]
  | bot =>
    intro _
    simp [tr, Holds]
  | imp p q ihp ihq =>
    intro v
    simp only [tr, Holds, ihp v, ihq v]
  | all p ih =>
    intro v
    simp only [tr, Holds, si, Fin.cons_zero]
    constructor
    · intro h s hs
      obtain ⟨x, rfl⟩ := (hι_mem s).mp hs
      have hcomp : Fin.cons (ι x) (ι ∘ v) = ι ∘ Fin.cons x v := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
      rw [hcomp]
      exact (ih (Fin.cons x v)).mp (h x)
    · intro h x
      have hx : ι x * t = e := (hι_mem (ι x)).mpr ⟨x, rfl⟩
      have h1 := h (ι x) hx
      have hcomp : Fin.cons (ι x) (ι ∘ v) = ι ∘ Fin.cons x v := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
      rw [hcomp] at h1
      exact (ih (Fin.cons x v)).mpr h1

theorem solution : type_of% @OMA.S_mo_228113.main := by
  intro T
  constructor
  · rintro ⟨X, ⟨x₀⟩, r, hT⟩
    classical
    let S : Type := X ⊕ Fin 3
    let t : S := Sum.inr 0
    let e : S := Sum.inr 1
    let z : S := Sum.inr 2
    let mul : S → S → S := fun a b =>
      match a, b with
      | Sum.inl x, Sum.inl y => if r x y then e else z
      | Sum.inl _, Sum.inr 0 => e
      | _, _ => z
    have hmul_inr : ∀ a b : S, ∃ k : Fin 3, k ≠ 0 ∧ mul a b = Sum.inr k := by
      intro a b
      cases a with
      | inl x =>
        cases b with
        | inl y =>
          dsimp only [mul]
          split_ifs
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
        | inr k =>
          fin_cases k
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
      | inr k =>
        exact ⟨2, by decide, rfl⟩
    have hmul_left_inr : ∀ (k : Fin 3) (c : S), mul (Sum.inr k) c = z := fun _ _ => rfl
    have hmul_right_ne0 : ∀ (a : S) (k : Fin 3), k ≠ 0 → mul a (Sum.inr k) = z := by
      intro a k hk
      cases a with
      | inl _ =>
        fin_cases k
        · exact (hk rfl).elim
        · rfl
        · rfl
      | inr _ => rfl
    let sg : Semigroup S :=
      { mul := mul
        mul_assoc := fun a b c => by
          obtain ⟨k1, _, hk1⟩ := hmul_inr a b
          obtain ⟨k2, hk2_ne, hk2⟩ := hmul_inr b c
          change mul (mul a b) c = mul a (mul b c)
          rw [hk1, hk2, hmul_left_inr k1 c, hmul_right_ne0 a k2 hk2_ne] }
    let _ : Semigroup S := sg
    refine ⟨S, sg, t, e, ⟨Sum.inl x₀, rfl⟩, ?_⟩
    intro p hp
    have heqv := holds_tr_iff (S := S) r t e Sum.inl Sum.inl_injective
      (fun s => by
        cases s with
        | inl x =>
          exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
        | inr k =>
          constructor
          · intro h
            change z = e at h
            have : (2 : Fin 3) = 1 := Sum.inr.inj h
            exact (by decide : (2 : Fin 3) ≠ 1) this |>.elim
          · rintro ⟨_, h⟩
            exact (Sum.inl_ne_inr h).elim)
      (fun x y => by
        change (if r x y then e else z) = e ↔ r x y
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => rfl⟩
        · exact ⟨fun heq => by
            have : (2 : Fin 3) = 1 := Sum.inr.inj heq
            exact (by decide : (2 : Fin 3) ≠ 1) this |>.elim,
            fun h' => (h h').elim⟩)
      p Fin.elim0
    have hcomp : Sum.inl ∘ (Fin.elim0 : Fin 0 → X) = (Fin.elim0 : Fin 0 → S) := by
      funext i; exact Fin.elim0 i
    rw [hcomp] at heqv
    exact heqv.mp (hT p hp)
  · rintro ⟨S, _, t, e, ⟨x₀, hx₀⟩, hT⟩
    let X : Type := {x : S // x * t = e}
    let r : X → X → Prop := fun a b => a.1 * b.1 = e
    refine ⟨X, ⟨⟨x₀, hx₀⟩⟩, r, ?_⟩
    intro p hp
    have heqv := holds_tr_iff r t e (Subtype.val : X → S) Subtype.val_injective
      (fun s => ⟨fun hs => ⟨⟨s, hs⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩)
      (fun _ _ => Iff.rfl) p Fin.elim0
    have hcomp : (Subtype.val : X → S) ∘ (Fin.elim0 : Fin 0 → X) = (Fin.elim0 : Fin 0 → S) := by
      funext i; exact Fin.elim0 i
    rw [hcomp] at heqv
    exact heqv.mpr (hT p hp)

end OMA.P_mo_228113

theorem OMA.solution : type_of% @OMA.S_mo_228113.main :=
  OMA.P_mo_228113.solution
