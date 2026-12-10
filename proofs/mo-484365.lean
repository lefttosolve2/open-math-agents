import OMAStatements.S_mo_484365

/-!
# Proof of MathOverflow #484365

For any Artinian local ring `(R, m)` with `m^(n+1) = 0`, we prove that:
1. `soc(R) = m^n` if and only if `m^n` is an essential ideal of `R`;
2. `soc(R) = m^n` if and only if every minimal non-zero ideal of `R` is contained in `m^n`.
-/

namespace OMA.Proof_mo_484365

open OMA.S_mo_484365

universe u v

section RingAndIdealBasics

variable {R : CommRing1.{u}}

private lemma add_zero (a : R.α) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma add_right_neg (a : R.α) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private lemma add_left_cancel {a b c : R.α} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private lemma right_distrib (a b c : R.α) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma mul_zero (a : R.α) : R.mul a R.zero = R.zero := by
  apply add_left_cancel (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, add_zero]

private lemma zero_mul (a : R.α) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private lemma ideal_ext {I J : Ideal R} (h : ∀ x, I.carrier x ↔ J.carrier x) : I = J := by
  cases I with
  | mk cI _ _ _ =>
    cases J with
    | mk cJ _ _ _ =>
      have hc : cI = cJ := funext (fun x => propext (h x))
      subst hc
      rfl

private lemma ideal_le_refl (I : Ideal R) : I.le I := fun _ h => h

private lemma ideal_le_trans {I J K : Ideal R} (h1 : I.le J) (h2 : J.le K) : I.le K :=
  fun x hx => h2 x (h1 x hx)

private lemma ideal_le_antisymm {I J : Ideal R} (h1 : I.le J) (h2 : J.le I) : I = J :=
  ideal_ext (fun x => ⟨h1 x, h2 x⟩)

/-- The principal ideal `(a) = R * a`. -/
private def principal (a : R.α) : Ideal R where
  carrier x := ∃ r, x = R.mul r a
  zero_mem := ⟨R.zero, (zero_mul a).symm⟩
  add_mem := by
    intro x y ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨R.add r s, ?_⟩
    rw [hr, hs, right_distrib]
  smul_mem := by
    intro s x ⟨r, hr⟩
    refine ⟨R.mul s r, ?_⟩
    rw [hr, R.mul_assoc]

private lemma mem_principal_self (a : R.α) : (principal a).carrier a :=
  ⟨R.one, (R.one_mul a).symm⟩

private lemma principal_le {J : Ideal R} {a : R.α} (ha : J.carrier a) : (principal a).le J := by
  intro x ⟨r, hr⟩
  rw [hr]
  exact J.smul_mem r ha

private lemma mul_le_right (I J : Ideal R) : (I.mul J).le J := by
  intro x hx
  induction hx with
  | zero => exact J.zero_mem
  | gen _ hb => exact J.smul_mem _ hb
  | add _ _ ihx ihy => exact J.add_mem ihx ihy
  | smul r _ ih => exact J.smul_mem r ih

private lemma mul_le_left (I J : Ideal R) : (I.mul J).le I := by
  intro x hx
  induction hx with
  | zero => exact I.zero_mem
  | gen ha _ =>
    rw [R.mul_comm]
    exact I.smul_mem _ ha
  | add _ _ ihx ihy => exact I.add_mem ihx ihy
  | smul r _ ih => exact I.smul_mem r ih

private lemma mul_assoc_le (A B C : Ideal R) : (A.mul (B.mul C)).le ((A.mul B).mul C) := by
  intro x hx
  induction hx with
  | zero => exact Ideal.ProdMem.zero
  | add _ _ ihx ihy => exact Ideal.ProdMem.add ihx ihy
  | smul r _ ih => exact Ideal.ProdMem.smul r ih
  | gen ha hbc =>
    induction hbc with
    | zero =>
      rw [mul_zero]
      exact Ideal.ProdMem.zero
    | gen hb hc =>
      rw [← R.mul_assoc]
      exact Ideal.ProdMem.gen (Ideal.ProdMem.gen ha hb) hc
    | add _ _ ih1 ih2 =>
      rw [R.left_distrib]
      exact Ideal.ProdMem.add ih1 ih2
    | smul s _ ih =>
      rw [← R.mul_assoc, R.mul_comm _ s, R.mul_assoc]
      exact Ideal.ProdMem.smul s ih

private lemma eq_zeroIdeal_of_not_nonZero {I : Ideal R} (h : ¬ I.IsNonZero) :
    I = Ideal.zeroIdeal R := by
  apply ideal_ext
  intro x
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hne
    exact h ⟨x, hx, hne⟩
  · intro hx
    change x = R.zero at hx
    rw [hx]
    exact I.zero_mem

end RingAndIdealBasics

section ZornLemma

/-- Lewin's (1991) self-contained proof of Zorn's Lemma from `Classical.choice`. -/
private theorem zorn_partialOrder {P : Type v} (le : P → P → Prop)
    (le_refl : ∀ x, le x x)
    (le_trans : ∀ {x y z}, le x y → le y z → le x z)
    (le_antisymm : ∀ {x y}, le x y → le y x → x = y)
    (hchain : ∀ C : P → Prop, (∀ x y, C x → C y → le x y ∨ le y x) → ∃ u, ∀ x, C x → le x u) :
    ∃ m : P, ∀ x, le m x → x = m := by
  let lt : P → P → Prop := fun x y => le x y ∧ x ≠ y
  have lt_irrefl : ∀ x, ¬ lt x x := fun x h => h.2 rfl
  have lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z := fun h1 h2 =>
    ⟨le_trans h1.1 h2.1, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2.1))⟩
  let IsChain : (P → Prop) → Prop := fun C => ∀ x y, C x → C y → le x y ∨ le y x
  apply Classical.byContradiction
  intro hno
  have hstrict : ∀ C : P → Prop, IsChain C → ∃ v : P, ∀ x, C x → lt x v := by
    intro C hC
    rcases hchain C hC with ⟨u, hu⟩
    have hnotmax : ¬ ∀ x, le u x → x = u := fun hm => hno ⟨u, hm⟩
    have hex : ∃ v, lt u v := by
      apply Classical.byContradiction
      intro hnv
      apply hnotmax
      intro x hux
      apply Classical.byContradiction
      intro hne
      exact hnv ⟨x, hux, fun heq => hne heq.symm⟩
    rcases hex with ⟨v, huv⟩
    refine ⟨v, fun x hx => ?_⟩
    have hxv : le x v := le_trans (hu x hx) huv.1
    refine ⟨hxv, fun heq => huv.2 (le_antisymm huv.1 (heq ▸ hu x hx))⟩
  let f : (P → Prop) → P := fun C =>
    @dite P (IsChain C) (Classical.propDecidable _)
      (fun h => Classical.choose (hstrict C h))
      (fun _ => Classical.choose (hchain (fun _ => False) (fun _ _ h => False.elim h)))
  have hf : ∀ C (hC : IsChain C), ∀ x, C x → lt x (f C) := by
    intro C hC
    dsimp [f]
    rw [dif_pos hC]
    exact Classical.choose_spec (hstrict C hC)
  let Conforming : (P → Prop) → Prop := fun C =>
    IsChain C ∧
    (∀ S : P → Prop, (∀ x, S x → C x) → (∃ x, S x) → ∃ m, S m ∧ ∀ x, S x → le m x) ∧
    (∀ x, C x → x = f (fun y => C y ∧ lt y x))
  let IsInitSeg : (P → Prop) → (P → Prop) → Prop := fun A B =>
    (∀ x, A x → B x) ∧ (∀ x y, B x → A y → lt x y → A x)
  have hcomp : ∀ A B, Conforming A → Conforming B → IsInitSeg A B ∨ IsInitSeg B A := by
    intro A B hA hB
    let I : P → Prop := fun x => A x ∧ B x ∧ ∀ z, (A z ∧ lt z x ↔ B z ∧ lt z x)
    have hI_down_A : ∀ x y, I x → A y → lt y x → I y := by
      intro x y hx hyA hyx
      have hyB : B y := ((hx.2.2 y).mp ⟨hyA, hyx⟩).1
      refine ⟨hyA, hyB, fun z => ⟨fun ⟨hzA, hzy⟩ => ?_, fun ⟨hzB, hzy⟩ => ?_⟩⟩
      · exact ⟨((hx.2.2 z).mp ⟨hzA, lt_trans hzy hyx⟩).1, hzy⟩
      · exact ⟨((hx.2.2 z).mpr ⟨hzB, lt_trans hzy hyx⟩).1, hzy⟩
    have hI_down_B : ∀ x y, I x → B y → lt y x → I y := by
      intro x y hx hyB hyx
      have hyA : A y := ((hx.2.2 y).mpr ⟨hyB, hyx⟩).1
      exact hI_down_A x y hx hyA hyx
    by_cases hAI : ∀ x, A x → I x
    · left
      refine ⟨fun x hx => (hAI x hx).2.1, fun x y hxB hyA hxy => ?_⟩
      exact (((hAI y hyA).2.2 x).mpr ⟨hxB, hxy⟩).1
    · by_cases hBI : ∀ y, B y → I y
      · right
        refine ⟨fun y hy => (hBI y hy).1, fun x y hxA hyB hxy => ?_⟩
        exact (((hBI y hyB).2.2 x).mp ⟨hxA, hxy⟩).1
      · exfalso
        have hexA : ∃ x, A x ∧ ¬ I x := by
          apply Classical.byContradiction
          intro h; apply hAI; intro x hx; apply Classical.byContradiction; intro hni; exact h ⟨x, hx, hni⟩
        have hexB : ∃ y, B y ∧ ¬ I y := by
          apply Classical.byContradiction
          intro h; apply hBI; intro y hy; apply Classical.byContradiction; intro hni; exact h ⟨y, hy, hni⟩
        rcases hA.2.1 (fun x => A x ∧ ¬ I x) (fun _ h => h.1) hexA with ⟨a, ⟨haA, haNI⟩, hamin⟩
        rcases hB.2.1 (fun y => B y ∧ ¬ I y) (fun _ h => h.1) hexB with ⟨b, ⟨hbB, hbNI⟩, hbmin⟩
        have hsegA : (fun z => A z ∧ lt z a) = I := by
          funext z; apply propext; constructor
          · intro ⟨hzA, hza⟩
            apply Classical.byContradiction
            intro hzNI
            have hle := hamin z ⟨hzA, hzNI⟩
            exact hza.2 (le_antisymm hza.1 hle)
          · intro hzI
            refine ⟨hzI.1, ?_⟩
            rcases hA.1 z a hzI.1 haA with hza | haz
            · refine ⟨hza, fun heq => haNI (heq ▸ hzI)⟩
            · exfalso
              have hne : a ≠ z := fun heq => haNI (heq ▸ hzI)
              exact haNI (hI_down_A z a hzI haA ⟨haz, hne⟩)
        have hsegB : (fun z => B z ∧ lt z b) = I := by
          funext z; apply propext; constructor
          · intro ⟨hzB, hzb⟩
            apply Classical.byContradiction
            intro hzNI
            have hle := hbmin z ⟨hzB, hzNI⟩
            exact hzb.2 (le_antisymm hzb.1 hle)
          · intro hzI
            refine ⟨hzI.2.1, ?_⟩
            rcases hB.1 z b hzI.2.1 hbB with hzb | hbz
            · refine ⟨hzb, fun heq => hbNI (heq ▸ hzI)⟩
            · exfalso
              have hne : b ≠ z := fun heq => hbNI (heq ▸ hzI)
              exact hbNI (hI_down_B z b hzI hbB ⟨hbz, hne⟩)
        have hab : a = b := by
          have ha_eq := hA.2.2 a haA
          have hb_eq := hB.2.2 b hbB
          rw [hsegA] at ha_eq
          rw [hsegB] at hb_eq
          exact ha_eq.trans hb_eq.symm
        have haI : I a := by
          refine ⟨haA, hab ▸ hbB, fun z => ?_⟩
          have h1 : (A z ∧ lt z a) = I z := congrFun hsegA z
          have h2 : (B z ∧ lt z a) = I z := hab ▸ congrFun hsegB z
          rw [h1, h2]
        exact haNI haI
  let U : P → Prop := fun x => ∃ C, Conforming C ∧ C x
  have hU_chain : IsChain U := by
    intro x y ⟨C₁, hC₁, hx⟩ ⟨C₂, hC₂, hy⟩
    rcases hcomp C₁ C₂ hC₁ hC₂ with ⟨hsub, _⟩ | ⟨hsub, _⟩
    · exact hC₂.1 x y (hsub x hx) hy
    · exact hC₁.1 x y hx (hsub y hy)
  have hU_wf : ∀ S : P → Prop, (∀ x, S x → U x) → (∃ x, S x) → ∃ m, S m ∧ ∀ x, S x → le m x := by
    intro S hSU ⟨x₀, hx₀⟩
    rcases hSU x₀ hx₀ with ⟨C₀, hC₀, hx₀C₀⟩
    rcases hC₀.2.1 (fun x => S x ∧ C₀ x) (fun _ h => h.2) ⟨x₀, hx₀, hx₀C₀⟩ with ⟨m, ⟨hmS, hmC₀⟩, hmmin⟩
    refine ⟨m, hmS, fun y hyS => ?_⟩
    rcases hSU y hyS with ⟨C₁, hC₁, hyC₁⟩
    rcases hcomp C₀ C₁ hC₀ hC₁ with ⟨hsub, hinit⟩ | ⟨hsub, _⟩
    · rcases hC₁.1 m y (hsub m hmC₀) hyC₁ with hmy | hym
      · exact hmy
      · by_cases heq : y = m
        · rw [heq]; exact le_refl m
        · exact hmmin y ⟨hyS, hinit y m hyC₁ hmC₀ ⟨hym, heq⟩⟩
    · exact hmmin y ⟨hyS, hsub y hyC₁⟩
  have hU_gen : ∀ x, U x → x = f (fun y => U y ∧ lt y x) := by
    intro x ⟨C, hC, hxC⟩
    have hseg : (fun y => U y ∧ lt y x) = (fun y => C y ∧ lt y x) := by
      funext y; apply propext; constructor
      · intro ⟨⟨C', hC', hyC'⟩, hyx⟩
        rcases hcomp C C' hC hC' with ⟨_, hinit⟩ | ⟨hsub, _⟩
        · exact ⟨hinit y x hyC' hxC hyx, hyx⟩
        · exact ⟨hsub y hyC', hyx⟩
      · intro ⟨hyC, hyx⟩
        exact ⟨⟨C, hC, hyC⟩, hyx⟩
    rw [hseg]
    exact hC.2.2 x hxC
  have hU_conf : Conforming U := ⟨hU_chain, hU_wf, hU_gen⟩
  let u := f U
  have hu_gt : ∀ x, U x → lt x u := hf U hU_chain
  let U' : P → Prop := fun x => U x ∨ x = u
  have hU'_chain : IsChain U' := by
    intro x y hx hy
    rcases hx with hxU | rfl
    · rcases hy with hyU | rfl
      · exact hU_chain x y hxU hyU
      · exact Or.inl (hu_gt x hxU).1
    · rcases hy with hyU | rfl
      · exact Or.inr (hu_gt y hyU).1
      · exact Or.inl (le_refl u)
  have hU'_wf : ∀ S : P → Prop, (∀ x, S x → U' x) → (∃ x, S x) → ∃ m, S m ∧ ∀ x, S x → le m x := by
    intro S hSU' ⟨x₀, hx₀⟩
    by_cases hexU : ∃ x, S x ∧ U x
    · rcases hU_wf (fun x => S x ∧ U x) (fun _ h => h.2) hexU with ⟨m, ⟨hmS, hmU⟩, hmmin⟩
      refine ⟨m, hmS, fun y hyS => ?_⟩
      rcases hSU' y hyS with hyU | rfl
      · exact hmmin y ⟨hyS, hyU⟩
      · exact (hu_gt m hmU).1
    · refine ⟨u, ?_, ?_⟩
      · rcases hSU' x₀ hx₀ with hx₀U | rfl
        · exact False.elim (hexU ⟨x₀, hx₀, hx₀U⟩)
        · exact hx₀
      · intro y hyS
        rcases hSU' y hyS with hyU | rfl
        · exact False.elim (hexU ⟨y, hyS, hyU⟩)
        · exact le_refl u
  have hU'_gen : ∀ x, U' x → x = f (fun y => U' y ∧ lt y x) := by
    intro x hx
    rcases hx with hxU | rfl
    · have hseg : (fun y => U' y ∧ lt y x) = (fun y => U y ∧ lt y x) := by
        funext y; apply propext; constructor
        · intro ⟨hyU', hyx⟩
          rcases hyU' with hyU | rfl
          · exact ⟨hyU, hyx⟩
          · exact False.elim (lt_irrefl u (lt_trans hyx (hu_gt x hxU)))
        · intro ⟨hyU, hyx⟩
          exact ⟨Or.inl hyU, hyx⟩
      rw [hseg]
      exact hU_gen x hxU
    · have hseg : (fun y => U' y ∧ lt y u) = U := by
        funext y; apply propext; constructor
        · intro ⟨hyU', hyu⟩
          rcases hyU' with hyU | rfl
          · exact hyU
          · exact False.elim (lt_irrefl u hyu)
        · intro hyU
          exact ⟨Or.inl hyU, hu_gt y hyU⟩
      rw [hseg]
  have hU'_conf : Conforming U' := ⟨hU'_chain, hU'_wf, hU'_gen⟩
  have huU : U u := ⟨U', hU'_conf, Or.inr rfl⟩
  exact lt_irrefl u (hu_gt u huU)

/-- Union of a nonempty chain of ideals is an ideal. -/
private def chainUnion {R : CommRing1.{u}} (C : Ideal R → Prop)
    (hne : ∃ J, C J)
    (hch : ∀ J₁ J₂, C J₁ → C J₂ → J₁.le J₂ ∨ J₂.le J₁) : Ideal R where
  carrier x := ∃ J, C J ∧ J.carrier x
  zero_mem := by
    rcases hne with ⟨J, hJ⟩
    exact ⟨J, hJ, J.zero_mem⟩
  add_mem := by
    intro x y ⟨J₁, hJ₁, hx⟩ ⟨J₂, hJ₂, hy⟩
    rcases hch J₁ J₂ hJ₁ hJ₂ with h12 | h21
    · exact ⟨J₂, hJ₂, J₂.add_mem (h12 x hx) hy⟩
    · exact ⟨J₁, hJ₁, J₁.add_mem hx (h21 y hy)⟩
  smul_mem := fun r _ ⟨J, hJ, hx⟩ => ⟨J, hJ, J.smul_mem r hx⟩

/-- Every proper ideal of a commutative ring with `1` is contained in a maximal ideal. -/
private theorem exists_maximal_ge {R : CommRing1.{u}} {base : Ideal R}
    (hproper : ¬ base.carrier R.one) :
    ∃ M : Ideal R, base.le M ∧ M.IsMaximal := by
  let P := { J : Ideal R // base.le J ∧ ¬ J.carrier R.one }
  let leP : P → P → Prop := fun x y => x.val.le y.val
  have hchain : ∀ C : P → Prop, (∀ x y, C x → C y → leP x y ∨ leP y x) → ∃ u : P, ∀ x, C x → leP x u := by
    intro C hC
    by_cases hne : ∃ x, C x
    · let C' : Ideal R → Prop := fun J => ∃ h : base.le J ∧ ¬ J.carrier R.one, C ⟨J, h⟩
      have hne' : ∃ J, C' J := by
        rcases hne with ⟨x, hx⟩
        exact ⟨x.val, x.property, hx⟩
      have hch' : ∀ J₁ J₂, C' J₁ → C' J₂ → J₁.le J₂ ∨ J₂.le J₁ := by
        intro J₁ J₂ ⟨h1, hc1⟩ ⟨h2, hc2⟩
        exact hC ⟨J₁, h1⟩ ⟨J₂, h2⟩ hc1 hc2
      let U := chainUnion C' hne' hch'
      have hbU : base.le U := by
        rcases hne with ⟨x, hx⟩
        intro z hz
        exact ⟨x.val, ⟨x.property, hx⟩, x.property.1 z hz⟩
      have hU1 : ¬ U.carrier R.one := by
        intro h1
        rcases h1 with ⟨J, hCJ, h1J⟩
        rcases hCJ with ⟨hJ, _⟩
        exact hJ.2 h1J
      refine ⟨⟨U, hbU, hU1⟩, fun x hx z hz => ⟨x.val, ⟨x.property, hx⟩, hz⟩⟩
    · refine ⟨⟨base, ideal_le_refl base, hproper⟩, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  rcases zorn_partialOrder leP
    (fun x => ideal_le_refl x.val)
    (fun h1 h2 => ideal_le_trans h1 h2)
    (fun h1 h2 => Subtype.ext (ideal_le_antisymm h1 h2))
    hchain with ⟨⟨M, hbM, hM1⟩, hmax⟩
  refine ⟨M, hbM, hM1, fun J hMJ hJ1 => ?_⟩
  have heq := hmax ⟨J, ideal_le_trans hbM hMJ, hJ1⟩ hMJ
  exact congrArg Subtype.val heq

/-- In a local ring `(R, m)`, every element outside `m` is a unit. -/
private theorem unit_of_not_mem_local {R : CommRing1.{u}} {m : Ideal R}
    (hloc : Ideal.IsLocal R m) {r : R.α} (hr : ¬ m.carrier r) :
    ∃ u : R.α, R.mul u r = R.one := by
  have h1 : (principal r).carrier R.one := by
    apply Classical.byContradiction
    intro hnot1
    rcases exists_maximal_ge hnot1 with ⟨M, hle, hMmax⟩
    have hMm : M = m := hloc.2 M hMmax
    apply hr
    rw [← hMm]
    exact hle r (mem_principal_self r)
  rcases h1 with ⟨u, hu⟩
  exact ⟨u, hu.symm⟩

end ZornLemma

section SocleCharacterization

variable {R : CommRing1.{u}}

private lemma pow_n_le_socle {m : Ideal R} {n : Nat}
    (hn : m.pow (n + 1) = Ideal.zeroIdeal R) :
    ∀ x, (m.pow n).carrier x → Ideal.IsSocleMem m x := by
  intro x hx y hy
  have hyx : (m.pow (n + 1)).carrier (R.mul y x) := Ideal.ProdMem.gen hy hx
  rw [hn] at hyx
  exact hyx

private lemma exists_socle_mem_aux {m I : Ideal R} :
    ∀ d k : Nat, ((m.pow k).mul I).IsNonZero → m.pow (k + d + 1) = Ideal.zeroIdeal R →
      ∃ x, I.carrier x ∧ Ideal.IsSocleMem m x ∧ x ≠ R.zero := by
  intro d
  induction d with
  | zero =>
    intro k hne hzero
    rcases hne with ⟨x, hx, hx0⟩
    refine ⟨x, mul_le_right (m.pow k) I x hx, ?_, hx0⟩
    intro y hy
    have h1 : (m.mul ((m.pow k).mul I)).carrier (R.mul y x) := Ideal.ProdMem.gen hy hx
    have h2 : ((m.pow (k + 1)).mul I).carrier (R.mul y x) := mul_assoc_le m (m.pow k) I _ h1
    have h3 : (m.pow (k + 1)).carrier (R.mul y x) := mul_le_left (m.pow (k + 1)) I _ h2
    rw [hzero] at h3
    exact h3
  | succ d ih =>
    intro k hne hzero
    by_cases hnext : ((m.pow (k + 1)).mul I).IsNonZero
    · have hzero' : m.pow ((k + 1) + d + 1) = Ideal.zeroIdeal R := by
        have hidx : (k + 1) + d + 1 = k + (d + 1) + 1 := by
          rw [Nat.add_assoc k 1 d, Nat.add_comm 1 d]
        rw [hidx]
        exact hzero
      exact ih (k + 1) hnext hzero'
    · rcases hne with ⟨x, hx, hx0⟩
      refine ⟨x, mul_le_right (m.pow k) I x hx, ?_, hx0⟩
      intro y hy
      have h1 : (m.mul ((m.pow k).mul I)).carrier (R.mul y x) := Ideal.ProdMem.gen hy hx
      have h2 : ((m.pow (k + 1)).mul I).carrier (R.mul y x) := mul_assoc_le m (m.pow k) I _ h1
      rw [eq_zeroIdeal_of_not_nonZero hnext] at h2
      exact h2

/-- If `m^(n+1) = 0`, then every non-zero ideal `I` contains a non-zero element of `soc(R)`. -/
private theorem exists_socle_mem_of_nonZero {m I : Ideal R} {n : Nat}
    (hn : m.pow (n + 1) = Ideal.zeroIdeal R) (hI : I.IsNonZero) :
    ∃ x, I.carrier x ∧ Ideal.IsSocleMem m x ∧ x ≠ R.zero := by
  have h0 : ((m.pow 0).mul I).IsNonZero := by
    rcases hI with ⟨a, ha, ha0⟩
    refine ⟨a, ?_, ha0⟩
    have h1a : ((m.pow 0).mul I).carrier (R.mul R.one a) := Ideal.ProdMem.gen trivial ha
    rw [R.one_mul] at h1a
    exact h1a
  have hzero : m.pow (0 + n + 1) = Ideal.zeroIdeal R := by
    rw [Nat.zero_add]
    exact hn
  exact exists_socle_mem_aux n 0 h0 hzero

/-- In a local ring `(R, m)`, any non-zero element of `soc(R)` generates a minimal non-zero ideal. -/
private theorem principal_isMinimalNonZero_of_socle {m : Ideal R}
    (hloc : Ideal.IsLocal R m) {x : R.α} (hx : Ideal.IsSocleMem m x) (hne : x ≠ R.zero) :
    (principal x).IsMinimalNonZero := by
  refine ⟨⟨x, mem_principal_self x, hne⟩, fun K hK => ?_⟩
  by_cases hKnz : K.IsNonZero
  · right
    apply ideal_le_antisymm hK
    rcases hKnz with ⟨z, hzK, hz0⟩
    rcases hK z hzK with ⟨r, hz_eq⟩
    have hrn : ¬ m.carrier r := by
      intro hr
      apply hz0
      rw [hz_eq]
      exact hx r hr
    rcases unit_of_not_mem_local hloc hrn with ⟨u, hur⟩
    have hxK : K.carrier x := by
      have huz : K.carrier (R.mul u z) := K.smul_mem u hzK
      rw [hz_eq, ← R.mul_assoc, hur, R.one_mul] at huz
      exact huz
    exact principal_le hxK
  · left
    exact eq_zeroIdeal_of_not_nonZero hKnz

/-- If `m^(n+1) = 0`, then every minimal non-zero ideal is contained in `soc(R)`. -/
private theorem minimalNonZero_le_socle {m J : Ideal R} {n : Nat}
    (hn : m.pow (n + 1) = Ideal.zeroIdeal R) (hJ : J.IsMinimalNonZero) :
    ∀ x, J.carrier x → Ideal.IsSocleMem m x := by
  rcases exists_socle_mem_of_nonZero hn hJ.1 with ⟨x₀, hx₀J, hx₀soc, hx₀ne⟩
  have hK_eq_J : principal x₀ = J := by
    rcases hJ.2 (principal x₀) (principal_le hx₀J) with hzero | heq
    · exfalso
      have hmem : (principal x₀).carrier x₀ := mem_principal_self x₀
      rw [hzero] at hmem
      exact hx₀ne hmem
    · exact heq
  intro x hxJ y hy
  rw [← hK_eq_J] at hxJ
  rcases hxJ with ⟨r, hx_eq⟩
  rw [hx_eq, ← R.mul_assoc, R.mul_comm y r, R.mul_assoc, hx₀soc y hy, mul_zero]

private theorem main_proof :
    ∀ (R : CommRing1.{u}) (m : Ideal R) (n : Nat),
      Ideal.IsArtinian R →
      Ideal.IsLocal R m →
      m.pow (n + 1) = Ideal.zeroIdeal R →
      (((∀ x, Ideal.IsSocleMem m x ↔ (m.pow n).carrier x) ↔ (m.pow n).IsEssential) ∧
       ((∀ x, Ideal.IsSocleMem m x ↔ (m.pow n).carrier x) ↔
         ∀ J : Ideal R, J.IsMinimalNonZero → J.le (m.pow n))) := by
  intro R m n _ hloc hn
  constructor
  · constructor
    · intro hsoc I hI
      rcases exists_socle_mem_of_nonZero hn hI with ⟨x, hxI, hxsoc, hx0⟩
      exact ⟨x, hxI, (hsoc x).mp hxsoc, hx0⟩
    · intro hess x
      constructor
      · intro hxsoc
        by_cases hx0 : x = R.zero
        · rw [hx0]
          exact (m.pow n).zero_mem
        · rcases hess (principal x) ⟨x, mem_principal_self x, hx0⟩ with ⟨z, ⟨r, hz_eq⟩, hzmn, hz0⟩
          have hrn : ¬ m.carrier r := by
            intro hr
            apply hz0
            rw [hz_eq]
            exact hxsoc r hr
          rcases unit_of_not_mem_local hloc hrn with ⟨u, hur⟩
          have huz : (m.pow n).carrier (R.mul u z) := (m.pow n).smul_mem u hzmn
          rw [hz_eq, ← R.mul_assoc, hur, R.one_mul] at huz
          exact huz
      · exact pow_n_le_socle hn x
  · constructor
    · intro hsoc J hJ x hxJ
      exact (hsoc x).mp (minimalNonZero_le_socle hn hJ x hxJ)
    · intro hmin x
      constructor
      · intro hxsoc
        by_cases hx0 : x = R.zero
        · rw [hx0]
          exact (m.pow n).zero_mem
        · exact hmin (principal x) (principal_isMinimalNonZero_of_socle hloc hxsoc hx0) x
            (mem_principal_self x)
      · exact pow_n_le_socle hn x

end SocleCharacterization

end OMA.Proof_mo_484365

theorem OMA.solution : type_of% @OMA.S_mo_484365.main :=
  OMA.Proof_mo_484365.main_proof
